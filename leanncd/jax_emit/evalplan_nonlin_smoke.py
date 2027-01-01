"""Pointwise/axiswise differential verifier (JAX pointwise slice, tolerance-compared).

Loads the Lean-generated module (`EvalPlanNonlinSmoke.lean`): per fixture the static plan data
(`renderAffinePlanNamed`, `.pointwise`/`.axiswise` nodes included) and the Lean reference worker's
own result bits (`runPreparedDense` / `runPreparedDense32`). Runs every fixture through the committed
runtime (`evalplan_affine_runtime.py`) eagerly and under `jax.jit` and requires every output to agree
with Lean WITHIN (RTOL, ATOL) — the only expected difference is the libm-vs-XLA implementation of
`exp`/`tanh`/`pow`/`sqrt`, since every sum and the softmax row maximum are sequential left folds in
both. Beside the tolerance gate it requires: the exact-zero pattern (masked, all-masked and zero-sum
entries are exactly 0 in BOTH), relu bit-exact (it is a selection, `relu(-0) = -0`), and a pinned
reduction-order fixture. Bit-exactness elsewhere is printed as an observation only.

Usage: evalplan_nonlin_smoke.py float64|float32 GENERATED_MODULE
float64 runs with x64 enabled; float32 with x64 DISABLED (no float64 can arise at all).
"""
from __future__ import annotations

import copy
import importlib.util
import json
import sys
from pathlib import Path

import jax

_DT = sys.argv[1] if len(sys.argv) == 3 else ""
if _DT not in ("float64", "float32"):
    raise SystemExit(f"usage: {Path(sys.argv[0]).name} float64|float32 GENERATED_MODULE")
jax.config.update("jax_enable_x64", _DT == "float64")
import jax.numpy as jnp  # noqa: E402
import numpy as np  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent))
import evalplan_affine_runtime as rt  # noqa: E402
import ctc_reference as ctc  # noqa: E402  (numpy oracles and the frozen torch `ctc_loss` constants; torch itself is not imported)
from verifier_checks import require_asserts, require_outputs  # noqa: E402

require_asserts()

# Chosen from the MEASURED differences below (see README): each is a stated margin over the worst
# observed relative / absolute difference of any function, eager or jit, over this corpus.
RTOL = {"float64": 1e-12, "float32": 1e-5}
ATOL = {"float64": 1e-14, "float32": 1e-6}

JDT = jnp.float64 if _DT == "float64" else jnp.float32
NDT = np.float64 if _DT == "float64" else np.float32
UDT = np.uint64 if _DT == "float64" else np.uint32

# fn -> [max_rel, max_abs, bit_exact_entries, total_entries], accumulated over every fixture/mode.
STATS: dict[str, list] = {}
# Transformer fixture only: output name -> [max_rel, max_abs, bit_exact_entries, total_entries].
OUT_STATS: dict[tuple[str, str], list] = {}  # (fixture, output name) -> stats; one table per transformer fixture
TRANSFORMER_FIXTURES = {"transformer", "transformer32", "transformer_rms", "transformer_rms32",
                        "transformer_scan", "transformer_scan32",
                        "transformer_head", "transformer_head32", "scan_postrole", "scan_postrole32",
                        "transformer_unrolled", "transformer_unrolled32",
                        "kv_hist", "kv_hist32", "kv_nat", "kv_nat32", "kv_nat_inl", "kv_nat_inl32", "kv_nat_win", "kv_nat_win32",
                        "kv_nat_inl_win", "kv_nat_inl_win32", "kv_nat_qinl", "kv_nat_qinl32", "kv_nat_empty", "kv_nat_empty32",
                        "kv_mh_inl", "kv_mh_inl32",
                        "kv_mh", "kv_mh32", "kv_mh_dep", "kv_mh_dep32",
                        "transformer_window", "transformer_window32", "transformer_strict", "transformer_strict32",
                        "transformer_sink", "transformer_sink32", "transformer_mqa", "transformer_mqa32",
                        "transformer_gqa", "transformer_gqa32", "transformer_gqa_split", "transformer_gqa_split32",
                        "transformer_gqa_mha", "transformer_gqa_mha32",
                        "transformer_cross", "transformer_cross32", "transformer_cross_hoisted", "transformer_cross_hoisted32",
                        "transformer_cross_wide", "transformer_cross_wide32",
                        "conv1d_cnn", "conv1d_cnn32", "conv1d_causal", "conv1d_causal32", "vit_patch", "vit_patch32",
                        "unet1d_add", "unet1d_add32", "unet1d_cat", "unet1d_cat32",
                        "unet2d_add", "unet2d_add32", "unet2d_cat", "unet2d_cat32",
                        "unet1d_add_scan", "unet1d_add_scan32", "unet1d_cat_scan", "unet1d_cat_scan32",
                        "unet2d_add_scan", "unet2d_add_scan32", "unet2d_cat_scan", "unet2d_cat_scan32",
                        "scan_scratch_collide", "scan_scratch_collide32", "scan_scratch_diag", "scan_scratch_diag32", "scan_scratch_stride", "scan_scratch_stride32",
                        "state_scatter_up", "state_scatter_up32", "state_scatter_up2d", "state_scatter_up2d32",
                        "state_scatter_group", "state_scatter_group32",
                        "ctc_shift", "ctc_shift32", "ctc_k", "ctc_k32", "ctc_bshift", "ctc_bshift32", "ctc_bk", "ctc_bk32",
                        "rnn_gru", "rnn_gru32", "rnn_lstm", "rnn_lstm32", "rnn_bi", "rnn_bi32", "rnn_stack", "rnn_stack32",
                        "kv_cache", "kv_cache32", "time_layer", "time_layer32",
                        "kv_window", "kv_window32", "kv_lag", "kv_lag32",
                        "kv_where", "kv_where32", "kv_slide", "kv_slide32",
                        "rnn_skew", "rnn_skew32", "layer_skew", "layer_skew32",
                        "rnn_layers_skew", "rnn_layers_skew32", "rnn_layers_native", "rnn_layers_native32",
                        "grid_dp", "grid_dp32",
                        "ssm_diag", "ssm_diag32", "gnn_dense", "gnn_dense32", "gnn_edges", "gnn_edges32", "moe_dense", "moe_dense32"}
# Exported pre-scan tables stacked over the layer axis (`Kc[t, h, j, l]`, `Vc[t, h, j, l]` of the cross-attention fixture): built from the NaN
# layer-2 weight slice, so their layer-2 slice is NaN by construction. `require_close` and `record_output` compare layers 0 and 1 only and
# require that EXACTLY layer 2 is NaN (in Lean, eager and jit alike); every other output must be finite.
NAN_LAYER_OUTPUTS = {(f"transformer_cross{kind}{sfx}", n) for kind in ("", "_wide") for sfx in ("", "32") for n in ("Kc", "Vc")}
# Explicit-time tables materialize X's NaN spare row; only row 5 may be non-finite.
NAN_TIME_OUTPUTS = {(f"{fixture}{sfx}", n) for fixture, names in
                    (("kv_cache", ("Kn", "Vn", "Qr")), ("layer_skew", ("Ix",)))
                    for sfx in ("", "32") for n in names}
# Predicate-mask scan fixtures (`transformer_<kind>`, q = s = 5): kind -> the perturbed position of the
# receptive-field pin (chosen so the reachable and the unreachable row sets are both non-empty).
MASK_FIXTURES = {"window": 0, "strict": 4, "sink": 3}
# Scan-vs-unrolled oracle (both JAX results, no Lean): (rtol, atol) per precision. MEASURED: scan and
# unrolled are bit-identical in float64 (eager and jit) and in float32 jit (24/24 entries each), so
# the tolerance is exactly zero (value equality; the observed bit-identical count is printed).
ORACLE_TOL = {"float64": (0.0, 0.0), "float32": (0.0, 0.0)}
# EXCEPTION, MEASURED on the standard pre-norm model: binary32 EAGER differs by one ulp in layer 2 (2 of 12 entries,
# max abs 2.4e-7 at |H| ~ 2-5): the eager scan body is one compiled `lax.scan` while the eager unrolled oracle
# runs op by op. Every other combination (binary64 eager and jit, binary32 jit) stays bit-identical (tolerance 0).
# 2.4e-7 relative is between 2 and 4 binary32 ulps (2 at the bottom of a binade, 4 at the top), against the observed
# 1 ulp; it is applied to layer 2 only (layer 1 stays exact). A swapped layer (gap ~1) or a wrong gain (~0.6) is
# ~6 orders larger.
ORACLE_EAGER_TOL32 = (2.4e-7, 0.0)
# fixture name -> {"eager": outputs, "jit": outputs}, kept for the scan fixtures and the unrolled oracle.
EAGER: dict[str, dict] = {}


# Head pins (transformer_head): row-sum deviation of the vocabulary softmax and Logits-vs-numpy max abs, per
# precision. MEASURED (Lean, eager, jit): float64 2.2e-16 / 2.2e-16, float32 3.0e-8 / 1.9e-7; the tolerances
# leave ~3.7 orders (float64) / ~0.7 order (float32, Logits) of headroom and are far below any wrong-head effect (~1e-1).
HEAD_ROWSUM_TOL = {"float64": 1e-12, "float32": 1e-6}
HEAD_LOGITS_TOL = {"float64": 1e-12, "float32": 1e-6}
# P vs the float64 row-wise softmax of the numpy Logits (pin (a')). MEASURED (Lean, eager, jit): float64
# 2.8e-17 (Lean) / 5.6e-17, float32 3.0e-8 (Lean) / 2.0e-8; headroom ~5 orders (float64) / ~1.5 orders (float32).
HEAD_SOFTMAX_TOL = {"float64": 1e-12, "float32": 1e-6}
# Post-scan role pins (scan_postrole): max over entries of |view - numpy| / max(1, |numpy|) (the outputs reach
# ~5e4, so a float32 absolute bound would be meaningless), numpy float64 from the inputs only. MEASURED (Lean,
# eager, jit): float64 0 for every output except Lean's Sm 3.5e-18, float32 0 except Sm 2.8e-8; the tolerances leave
# ~6 orders (float64) / ~1.5 orders (float32) of headroom and are far below any wrong-reading effect (>= 3e-2 relative).
POSTROLE_TOL = {"float64": 1e-12, "float32": 1e-6}
# Standard pre-norm transformer pins (scan, head, unrolled oracle): max over entries of |view - numpy| /
# max(1, |numpy|), numpy float64 from the exported INPUTS only (`np_transformer`); the observed maxima per output
# and precision are printed under each fixture's summary line.
# MEASURED worst case (state H layer 2 / unrolled H2, all views): float64 6.7e-16, float32 9.4e-7 (the binary32
# headroom is thin, <10%: the residual stream reaches |H| ~ 5 after two layers, so binary32 rounding is ~3e-7 per op).
MODEL_TOL = {"float64": 1e-12, "float32": 1e-6}
# Per-fixture binary32 override, consulted only by `check_np`, `print_np_stats` and `print_conv_stats` (the numpy-model pin and its statistics). The 2-D U-Net's 3 x 3 convolutions sum 36 to 90 products with Lean's
# sequential binary32 accumulation: MEASURED worst scaled difference vs the float64 numpy model 2.2e-6 (`unet2d_add32`, at `Y3`) and 2.8e-6
# (`unet2d_cat32`, at `Y3`); even the first convolution alone (36 terms) reaches 9.9e-7. 1e-5 keeps a 3.5x margin; every wrong model the
# 2-D pins use differs by more than 1e-2, so the pin stays 1000x tighter than any bug it must catch. Binary64 keeps `MODEL_TOL`.
# The 1-D U-Net SCAN fixtures run two applied steps with a residual state: MEASURED worst scaled difference vs the numpy model 9.3e-7 (`unet1d_add_scan32`, headroom 1.1x) and 5.4e-7 (`unet1d_cat_scan32`, 1.9x; max abs 1.1e-6), the rounding of step 1 feeding step 2. 1e-5 gives 10x / 19x; every wrong model their pins use differs by more than 0.5 (smallest: the odd-phase upsample 0.97, the collision last-writer-wins 0.55).
MODEL_TOL_FIXTURE = {"unet2d_add32": 1e-5, "unet2d_cat32": 1e-5, "unet1d_add_scan32": 1e-5, "unet1d_cat_scan32": 1e-5,
                    "unet2d_add_scan32": 1e-5, "unet2d_cat_scan32": 1e-5}


def model_tol(fixture: str) -> float:
    return MODEL_TOL_FIXTURE.get(fixture, MODEL_TOL[_DT])


# Gradient pins (`grad_fixture_pins`): max over entries of |grad - reference| / max(1, |reference|) for the scan plan's `jax.grad`
# against the unrolled plan's and a pure-JAX model's (carrier dtype), MEASURED (eager and jit, max over inputs): float64 1.2e-15 (pure-JAX
# model) / 2.1e-15 (unrolled), float32 1.3e-6 / 1.5e-6; a wrong gradient entry is O(1e-1) or more. `GRAD_FD_TOL` bounds the directional
# derivative against float64 central differences of the numpy model (float64: the finite-difference error ~1e-9).
GRAD_TOL = {"float64": 1e-12, "float32": 1e-4}
GRAD_FD_TOL = {"float64": 1e-7, "float32": 1e-4}
# (fixture, output) -> [max scaled error, max abs error] over the Lean, eager and jit views
NUM_STATS: dict[tuple[str, str], list] = {}


def np_gelu(x):
    """gelu, tanh approximation, exactly the formula the model states (float64)."""
    return 0.5 * x * (1.0 + np.tanh(0.7978845608028654 * (x + 0.044715 * x ** 3)))


def np_softmax_last(z):
    e = np.exp(z - z.max(axis=-1, keepdims=True))
    return e / e.sum(axis=-1, keepdims=True)


def np_masked_softmax(lg, allow):
    """Softmax over the last axis of `lg[h, q, s]` restricted to the entries `allow[q][s]`; a query row that
    allows nothing is all ZERO (not uniform, not NaN), as the standalone all-masked fixtures pin."""
    out = np.zeros_like(lg)
    for h in range(lg.shape[0]):
        for q in range(lg.shape[1]):
            cols = [s for s in range(lg.shape[2]) if allow[q][s]]
            if cols:
                z = lg[h, q, cols]
                e = np.exp(z - z.max())
                out[h, q, cols] = e / e.sum()
    return out


def mask_allow(kind: str, n: int) -> np.ndarray:
    """`allow[q][s]` of each predicate mask, written from its English definition with plain loops:
    window = attend to the current and the previous position; strict = attend to strictly earlier positions only;
    sink = the causal window of width 2 plus position 0 (the attention sink)."""
    allow = np.zeros((n, n), dtype=bool)
    for q in range(n):
        for s in range(n):
            if kind == "window":
                allow[q][s] = (s <= q and q - s < 2)
            elif kind == "strict":
                allow[q][s] = (s < q)
            else:
                allow[q][s] = (s <= q and (s == 0 or q - s < 2))
    return allow


def np_transformer(inp: dict, n_layers: int = 2, unit_gains: bool = False, allow=None, mqa: bool = False) -> list:
    """Independent float64 numpy model of the standard pre-norm transformer, from the inputs only: per layer
    N1 = H/sqrt(msq(H)+Eps) * G1[l]; Q,K,V from N1; S = causal softmax_s(Q.K * Sc) (or over `allow[q][s]` when given: an all-masked query row is zero); Attn = W_O . (S.V);
    R1 = H + Attn; N2 = R1/sqrt(msq(R1)+Eps) * G2[l]; F = gelu(W_in . N2); Y = W_out . F; H' = R1 + Y,
    msq(x) = sum_m x^2 * Inv[m]. With `mqa` the key and value projections have no head axis (`W_K[l, k, m]`,
    `W_V[l, k, m]`, `K[s, k]`, `V[s, k]`, shared by every query head). Returns one dict per layer keyed like the unrolled oracle's outputs
    (Ssa, Vea, Sda, Na, Q, K, V, S, AO, At, Ra, Ssb, Veb, Sdb, Nb, F, Y, H); `H` is the layer's OUTPUT."""
    f = {k: np.asarray(v, dtype=np.float64) for k, v in inp.items()}
    h, layers = f["X"], []
    tril = np.tril(np.ones((h.shape[0], h.shape[0]), dtype=bool))  # [q, s]: s <= q
    for l in range(n_layers):
        g1 = np.ones_like(f["G1"][l]) if unit_gains else f["G1"][l]
        g2 = np.ones_like(f["G2"][l]) if unit_gains else f["G2"][l]
        o = {}
        o["Ssa"] = np.einsum("qm,qm,m->q", h, h, f["Inv"])
        o["Vea"] = o["Ssa"] + f["Eps"]
        o["Sda"] = np.sqrt(o["Vea"])
        o["Na"] = h / o["Sda"][:, None] * g1
        o["Q"] = np.einsum("hkm,qm->qhk", f["W_Q"][l], o["Na"])
        if mqa:
            o["K"] = np.einsum("km,sm->sk", f["W_K"][l], o["Na"])
            o["V"] = np.einsum("km,sm->sk", f["W_V"][l], o["Na"])
            lg = np.einsum("qhk,sk->hqs", o["Q"], o["K"]) * f["Sc"]
        else:
            o["K"] = np.einsum("hkm,sm->shk", f["W_K"][l], o["Na"])
            o["V"] = np.einsum("hkm,sm->shk", f["W_V"][l], o["Na"])
            lg = np.einsum("qhk,shk->hqs", o["Q"], o["K"]) * f["Sc"]
        o["S"] = (np_softmax_last(np.where(tril[None], lg, -np.inf)) if allow is None
                  else np_masked_softmax(lg, allow))
        o["AO"] = (np.einsum("hqs,sk->qhk", o["S"], o["V"]) if mqa
                   else np.einsum("hqs,shk->qhk", o["S"], o["V"]))
        o["At"] = np.einsum("mhk,qhk->qm", f["W_O"][l], o["AO"])
        o["Ra"] = h + o["At"]
        o["Ssb"] = np.einsum("qm,qm,m->q", o["Ra"], o["Ra"], f["Inv"])
        o["Veb"] = o["Ssb"] + f["Eps"]
        o["Sdb"] = np.sqrt(o["Veb"])
        o["Nb"] = o["Ra"] / o["Sdb"][:, None] * g2
        o["F"] = np_gelu(np.einsum("dm,qm->qd", f["W_in"][l], o["Nb"]))
        o["Y"] = np.einsum("md,qd->qm", f["W_out"][l], o["F"])
        o["H"] = o["Ra"] + o["Y"]
        layers.append(o)
        h = o["H"]
    return layers


def np_cross_transformer(inp: dict, n_layers: int = 2, cross: bool = True, memory=None, hoisted: bool = False) -> list:
    """Independent float64 numpy model of one decoder layer, from the inputs only, per layer: causal self-attention exactly as
    `np_transformer` (N1 = RMSNorm(H) * G1[l], Q, K, V from N1, softmax_s(Q.K * Sc) over s <= q, R1 = H + W_O . (S.V)), then the
    CROSS-ATTENTION block (when `cross`): Nc = RMSNorm(R1) * Gc[l], Qc = W_Qc[l] . Nc, keys and values from an EXTERNAL memory
    `Mem[t, m]` (Kc = W_Kc[l] . Mem, Vc = W_Vc[l] . Mem; t != q), Sx = UNMASKED softmax_t(Qc.Kc * Scx), R2 = R1 + W_Oc[l] . (Sx.Vc);
    then the MLP on R2 (N2 = RMSNorm(R2) * G2[l], H' = R2 + W_out . gelu(W_in . N2)), msq(x) = sum_m x^2 * Inv[m].
    `memory` replaces `Mem` as the source of the cross keys and values (a wrong-source model; the string "state" takes the layer's own
    normalised state `Na` instead, per layer); `hoisted` takes the cross keys and values
    from the weights SUMMED over every layer, `einsum("lhjm,tm->thj", W_Kc, Mem)` (the pre-scan table of the naive program).
    Returns one dict per layer (the self-attention and MLP entries of `np_transformer`, plus Nc, Qc, Kc, Vc, Sx, Ac, Ax, R2)."""
    f = {k: np.asarray(v, dtype=np.float64) for k, v in inp.items()}
    h, layers = f["X"], []
    tril = np.tril(np.ones((h.shape[0], h.shape[0]), dtype=bool))
    mem = f["Mem"] if memory is None or isinstance(memory, str) else np.asarray(memory, dtype=np.float64)
    for l in range(n_layers):
        o = {}
        o["Ssa"] = np.einsum("qm,qm,m->q", h, h, f["Inv"])
        o["Na"] = h / np.sqrt(o["Ssa"] + f["Eps"])[:, None] * f["G1"][l]
        o["Q"] = np.einsum("hkm,qm->qhk", f["W_Q"][l], o["Na"])
        o["K"] = np.einsum("hkm,sm->shk", f["W_K"][l], o["Na"])
        o["V"] = np.einsum("hkm,sm->shk", f["W_V"][l], o["Na"])
        lg = np.einsum("qhk,shk->hqs", o["Q"], o["K"]) * f["Sc"]
        o["S"] = np_softmax_last(np.where(tril[None], lg, -np.inf))
        o["Ra"] = h + np.einsum("mhk,qhk->qm", f["W_O"][l], np.einsum("hqs,shk->qhk", o["S"], o["V"]))
        r2 = o["Ra"]
        if cross:
            o["Nc"] = o["Ra"] / np.sqrt(np.einsum("qm,qm,m->q", o["Ra"], o["Ra"], f["Inv"]) + f["Eps"])[:, None] * f["Gc"][l]
            o["Qc"] = np.einsum("hjm,qm->qhj", f["W_Qc"][l], o["Nc"])
            src = o["Na"] if memory == "state" else mem
            if hoisted:
                o["Kc"] = np.einsum("lhjm,tm->thj", f["W_Kc"], src)
                o["Vc"] = np.einsum("lhjm,tm->thj", f["W_Vc"], src)
            else:
                o["Kc"] = np.einsum("hjm,tm->thj", f["W_Kc"][l], src)
                o["Vc"] = np.einsum("hjm,tm->thj", f["W_Vc"][l], src)
            o["Sx"] = np_softmax_last(np.einsum("qhj,thj->hqt", o["Qc"], o["Kc"]) * f["Scx"])
            o["Ac"] = np.einsum("hqt,thj->qhj", o["Sx"], o["Vc"])
            o["Ax"] = np.einsum("mhj,qhj->qm", f["W_Oc"][l], o["Ac"])
            o["R2"] = r2 = o["Ra"] + o["Ax"]
        o["Nb"] = r2 / np.sqrt(np.einsum("qm,qm,m->q", r2, r2, f["Inv"]) + f["Eps"])[:, None] * f["G2"][l]
        o["F"] = np_gelu(np.einsum("dm,qm->qd", f["W_in"][l], o["Nb"]))
        o["H"] = r2 + np.einsum("md,qd->qm", f["W_out"][l], o["F"])
        layers.append(o)
        h = o["H"]
    return layers


def np_state(inp: dict, layers: list) -> np.ndarray:
    """The scan state H[q, m, l] from the numpy model: layer 0 is X, layer l+1 the output of layer l."""
    return np.stack([np.asarray(inp["X"], dtype=np.float64)] + [o["H"] for o in layers], axis=2)


def np_head(inp: dict, h_last: np.ndarray) -> dict:
    """Final RMSNorm with gain Gf, unembedding over the vocabulary and row softmax, from the last residual."""
    f = {k: np.asarray(v, dtype=np.float64) for k, v in inp.items()}
    o = {"Ssf": np.einsum("qm,qm,m->q", h_last, h_last, f["Inv"])}
    o["Vef"] = o["Ssf"] + f["Eps"]
    o["Sdf"] = np.sqrt(o["Vef"])
    o["Hf"] = h_last / o["Sdf"][:, None] * f["Gf"]
    o["Logits"] = np.einsum("vm,qm->qv", f["W_U"], o["Hf"])
    o["P"] = np_softmax_last(o["Logits"])
    return o


def bits(a: np.ndarray) -> np.ndarray:
    """The raw bit pattern of a float array (uint64 / uint32 view), for bitwise equality."""
    return np.ascontiguousarray(a).view(UDT)


def check_np(fixture: str, who: str, name: str, got, want) -> None:
    """Pin one exported output against the numpy model within MODEL_TOL; record the observed maxima."""
    g, w = np.asarray(got).astype(np.float64), np.asarray(want, dtype=np.float64)
    assert g.shape == w.shape, (fixture, who, name, g.shape, w.shape)
    assert np.all(np.isfinite(g)), (fixture, who, name, "non-finite")
    err = float(np.max(np.abs(g - w) / np.maximum(1.0, np.abs(w))))
    s = NUM_STATS.setdefault((fixture, name), [0.0, 0.0])
    s[0], s[1] = max(s[0], err), max(s[1], float(np.max(np.abs(g - w))))
    assert err < model_tol(fixture), (f"pin numpy model: {fixture} {who} {name}", err, g.tolist(), w.tolist())


def print_np_stats(fixture: str) -> None:
    for n in sorted(n for fx, n in NUM_STATS if fx == fixture):
        sc_err, ab = NUM_STATS[(fixture, n)]
        print(f"  {n:8s} vs numpy: max scaled {sc_err:.3e}  max abs {ab:.3e}  (tol {model_tol(fixture):.0e})")


def flat_nodes(nodes):
    """Plan nodes with every scan record replaced by the nodes of its base then step block (the counts in
    the generated header, like Lean's `flatSteps`, are over those inner nodes)."""
    for n in nodes:
        if n.get("kind") == "scan":
            yield from flat_nodes(n["base"]["nodes"])
            yield from flat_nodes(n["step"]["nodes"])
        else:
            yield n


def is_transformer(name: str) -> bool:
    return name in TRANSFORMER_FIXTURES


def reconstruct(entry: dict) -> jax.Array:
    arr = np.array(entry["bits"], dtype=UDT).view(NDT)
    return jnp.asarray(arr.reshape(tuple(entry["shape"])))


def lean_array(entry: dict) -> np.ndarray:
    return np.array(entry["bits"], dtype=UDT).view(NDT).reshape(tuple(entry["shape"]))


def out_fns(plan: dict) -> dict[str, str]:
    """Materialized output name -> the function of the node that wrote its slot."""
    by_slot = {n["dest"]: n["fn"] for n in plan["nodes"] if n.get("kind") in ("pointwise", "axiswise")}
    return {name: by_slot[slot] for name, slot in plan["materialized"] if slot in by_slot}


def within(g: np.ndarray, w: np.ndarray) -> bool:
    gg, ww = g.astype(np.float64), w.astype(np.float64)
    return bool(np.all(np.abs(gg - ww) <= ATOL[_DT] + RTOL[_DT] * np.abs(ww)))


def trim_nan_layer(a: np.ndarray, label: str) -> np.ndarray:
    """Drop the layer-2 slice (last axis, index 2) of a pre-scan table stacked over the layer axis: it is built from the
    NaN layer-2 weight slice, so it is NaN by construction, and EXACTLY that slice must be NaN (the rest finite)."""
    assert a.shape[-1] == 3 and np.all(np.isnan(a[..., 2])) and np.all(np.isfinite(a[..., :2])), (label, "layer-2 slice is not the only NaN slice")
    return np.ascontiguousarray(a[..., :2])


def trim_nan_time(a: np.ndarray, label: str) -> np.ndarray:
    assert a.shape[0] == 6 and np.all(np.isnan(a[5])) and np.all(np.isfinite(a[:5])), (label, "time-5 row is not the only NaN row")
    return np.ascontiguousarray(a[:5])


NEG_INF_FIXTURES = {"dp_segment", "dp_segment32", "dp_empty", "dp_empty32"}  # max-plus DP: `-inf` cells are legitimate outputs


POS_INF_FIXTURES = {"dp_min_segment", "dp_min_segment32", "dp_min_empty", "dp_min_empty32"}  # min-plus DP: `+inf` cells are legitimate outputs


def require_close(got, entry: dict, label: str, fn: str | None, nan_layer: bool = False, nan_time: bool = False) -> None:
    g, w = np.asarray(got), lean_array(entry)
    if g.dtype != NDT:
        raise AssertionError(f"{label}: expected {NDT.__name__}, got {g.dtype}")
    if g.shape != w.shape:
        raise AssertionError(f"{label}: shape {g.shape} != {w.shape}")
    if nan_layer:
        g, w = trim_nan_layer(g, label), trim_nan_layer(w, label)
    if nan_time:
        g, w = trim_nan_time(g, label), trim_nan_time(w, label)
    if label.split()[0] in NEG_INF_FIXTURES:  # max-plus: exactly the same -inf cells, no NaN, no +inf; compare the rest
        if np.any(np.isnan(g)) or np.any(np.isposinf(g)) or not np.array_equal(np.isneginf(g), np.isneginf(w)):
            raise AssertionError(f"{label}: -inf pattern differs from Lean: {g.tolist()} vs {w.tolist()}")
        g, w = np.where(np.isneginf(g), 0, g), np.where(np.isneginf(w), 0, w)
    if label.split()[0] in POS_INF_FIXTURES:  # min-plus: exactly the same +inf cells, no NaN, no -inf; compare the rest
        if np.any(np.isnan(g)) or np.any(np.isneginf(g)) or not np.array_equal(np.isposinf(g), np.isposinf(w)):
            raise AssertionError(f"{label}: +inf pattern differs from Lean: {g.tolist()} vs {w.tolist()}")
        g, w = np.where(np.isposinf(g), 0, g), np.where(np.isposinf(w), 0, w)
    if not np.all(np.isfinite(g)) or not np.all(np.isfinite(w)):
        raise AssertionError(f"{label}: non-finite value: {g.tolist()} vs {w.tolist()}")
    if not np.array_equal(g == 0, w == 0):
        raise AssertionError(f"{label}: exact-zero pattern differs from Lean: {g.tolist()} vs {w.tolist()}")
    if not within(g, w):
        raise AssertionError(f"{label}: not within rtol {RTOL[_DT]} / atol {ATOL[_DT]}: {g.tolist()} vs {w.tolist()}")
    if fn is not None and g.size:
        diff = np.abs(g.astype(np.float64) - w.astype(np.float64))
        nz = w != 0
        rel = float(np.max(diff[nz] / np.abs(w.astype(np.float64))[nz])) if nz.any() else 0.0
        s = STATS.setdefault(fn, [0.0, 0.0, 0, 0])
        s[0], s[1] = max(s[0], rel), max(s[1], float(np.max(diff)))
        s[2] += int(np.sum(g.reshape(-1).view(UDT) == w.reshape(-1).view(UDT)))
        s[3] += g.size
        # jit may flip the sign of a zero only: the assign step feeding relu starts from `+0` and XLA drops
        # that seed under jit (AGENTS pitfall), so the jit run compares by value, the eager run by bits.
        if fn == "relu" and " jit " not in label and not np.array_equal(g.reshape(-1).view(UDT), w.reshape(-1).view(UDT)):
            raise AssertionError(f"{label}: relu is a selection and must be bit-exact: {g.tolist()} vs {w.tolist()}")


def record_output(fixture: str, key: str, got, entry: dict) -> None:
    """Per-output measurement for a transformer fixture (every materialized output, incl. assignments)."""
    g, w = np.asarray(got), lean_array(entry)
    if (fixture, key) in NAN_LAYER_OUTPUTS:
        g, w = trim_nan_layer(g, f"{fixture} {key}"), trim_nan_layer(w, f"{fixture} {key}")
    if (fixture, key) in NAN_TIME_OUTPUTS:
        g, w = trim_nan_time(g, f"{fixture} {key}"), trim_nan_time(w, f"{fixture} {key}")
    diff = np.abs(g.astype(np.float64) - w.astype(np.float64))
    nz = w != 0
    rel = float(np.max(diff[nz] / np.abs(w.astype(np.float64))[nz])) if nz.any() else 0.0
    s = OUT_STATS.setdefault((fixture, key), [0.0, 0.0, 0, 0])
    s[0], s[1] = max(s[0], rel), max(s[1], float(np.max(diff)))
    s[2] += int(np.sum(g.reshape(-1).view(UDT) == w.reshape(-1).view(UDT)))
    s[3] += g.size


def run_fixture(f: dict) -> None:
    plan = f["plan"]
    kinds = [n.get("kind", "assign") for n in flat_nodes(plan["nodes"])]
    if kinds.count("pointwise") != f["n_pointwise"] or kinds.count("axiswise") != f["n_axiswise"]:
        raise AssertionError(f"{f['name']}: plan nodes {kinds} vs counts {f['n_pointwise']}/{f['n_axiswise']}")
    n_unary_keys = sum("unary" in fac for n in flat_nodes(plan["nodes"]) for t in n.get("terms", []) for fac in t["factors"])
    if n_unary_keys != f["n_unary"]:
        raise AssertionError(f"{f['name']}: plan has {n_unary_keys} unary factors vs count {f['n_unary']}")
    if f["n_pointwise"] + f["n_axiswise"] + f["n_unary"] < 1 and not f.get("linear_ok"):
        raise AssertionError(f"{f['name']}: fixture exercises no nonlinearity")
    # Transformer: relu's INPUT already carries the upstream exp/normalize libm-vs-XLA difference (~1 ulp),
    # so "relu is bit-exact" does not apply; its outputs get the tolerance gate and `record_output` only.
    fns = {} if is_transformer(f["name"]) else out_fns(plan)
    inputs = {n: reconstruct(e) for n, e in f["inputs"].items()}
    eager = rt.run_named(plan, inputs, JDT)
    jitted = jax.jit(lambda i: rt.run_named(plan, i, JDT))(inputs)
    if any(n.get("kind") == "scan" for n in plan["nodes"]) or f["name"].startswith(("transformer_unrolled", "conv1d_", "unet1d_", "unet2d_", "gnn_", "moe_")):
        EAGER[f["name"]] = {"eager": eager, "jit": jitted}
    require_outputs(eager, f["expected"], f"{f['name']} eager")
    require_outputs(jitted, f["expected"], f"{f['name']} jit")
    for name, exp in f["expected"].items():
        nan_layer = (f["name"], name) in NAN_LAYER_OUTPUTS
        nan_time = (f["name"], name) in NAN_TIME_OUTPUTS
        require_close(eager[name], exp, f"{f['name']} eager {name}", fns.get(name), nan_layer, nan_time)
        require_close(jitted[name], exp, f"{f['name']} jit {name}", fns.get(name), nan_layer, nan_time)
        if is_transformer(f["name"]):
            record_output(f["name"], name, eager[name], exp)
            record_output(f["name"], name, jitted[name], exp)


def reachable_rows(allow, p: int, steps: int) -> set:
    """Rows that depend on position p after `steps` layers: a row keeps itself (residual) and gains every row
    that attends to a row already reached (`allow[q][s]`: query q attends to position s)."""
    rows = {p}
    for _ in range(steps):
        rows = rows | {q for q in range(len(allow)) if any(allow[q][s] for s in rows)}
    return rows


def mask_fixture_pins(by: dict, kind: str, sfx: str) -> None:
    """Pins of one predicate-mask scan fixture (`transformer_<kind>`): value pin against the numpy model whose mask
    is written from the English definition, non-vacuity against the causal model and the other masks, and the
    receptive-field pin on the eager runtime (rows unreachable from the perturbed position stay BITWISE equal)."""
    name = f"transformer_{kind}{sfx}"
    fx = by[name]
    scans = [n for n in fx["plan"]["nodes"] if n.get("kind") == "scan"]
    assert len(fx["plan"]["nodes"]) == 1 and len(scans) == 1 and scans[0]["step_count"] == 2, fx["plan"]["nodes"]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    n_pos = fin["X"].shape[0]
    assert fin["X"].shape == (5, 4) and fin["Eps"].shape == (5,) and n_pos == 5, (fin["X"].shape, fin["Eps"].shape)
    # the model's own layer-2 slice is NaN in the weight stacks, as in the standard scan fixture
    for w in ("W_Q", "W_K", "W_V", "W_O", "W_in", "W_out", "G1", "G2"):
        assert fin[w].shape[0] == 3 and np.all(np.isnan(fin[w][2])) and np.all(np.isfinite(fin[w][:2])), w
    allow = mask_allow(kind, n_pos)
    layers = np_transformer(fin, allow=allow)
    want = np_state(fin, layers)
    # non-vacuity: the pin tells this mask apart from the causal one and from the other two masks
    causal_gap = float(np.max(np.abs(want - np_state(fin, np_transformer(fin)))))
    assert causal_gap > 1e-2, (name, "mask is indistinguishable from the causal mask", causal_gap)
    other_gaps = {}
    for other in MASK_FIXTURES:
        if other != kind:
            other_gaps[other] = float(np.max(np.abs(
                want - np_state(fin, np_transformer(fin, allow=mask_allow(other, n_pos))))))
            assert other_gaps[other] > 1e-2, (name, "mask is indistinguishable from", other, other_gaps[other])
    views = {"lean": {n: lean_array(e) for n, e in fx["expected"].items()},
             "eager": {n: np.asarray(v) for n, v in EAGER[name]["eager"].items()},
             "jit": {n: np.asarray(v) for n, v in EAGER[name]["jit"].items()}}
    for who, outs in views.items():
        assert "H" in outs and all(np.all(np.isfinite(v)) for v in outs.values()), (name, who, sorted(outs))
        assert outs["H"].shape == (n_pos, 4, 3), (name, who, outs["H"].shape)
        check_np(name, who, "H", outs["H"], want)
    extra = ""
    if kind == "strict":
        # query row 0 attends nothing: the numpy attention row is exactly zero (not uniform, not NaN) and so is the
        # attention-weighted value, in every layer; a uniform row 0 would give a clearly different state
        for l, o in enumerate(layers):
            assert not allow[0].any() and np.all(o["S"][:, 0, :] == 0.0) and np.all(o["AO"][0] == 0.0), (name, l)
            assert np.all(o["At"][0] == 0.0) and np.all(o["Ra"][0] == (want[0, :, l])), (name, l)
        uniform = allow.copy()
        uniform[0, :] = True
        uni_gap = float(np.max(np.abs(want[0] - np_state(fin, np_transformer(fin, allow=uniform))[0])))
        assert uni_gap > 1e-3, (name, "a uniform row 0 is indistinguishable from the zero row", uni_gap)
        extra = f"; row 0 attends nothing (zero attention row in numpy, uniform row 0 would move H row 0 by {uni_gap:.3f})"
    # receptive field: perturb X at position p, rerun on the eager runtime. Rows that the mask's two-step reachability
    # (from `allow`, two layers) cannot reach from p are bitwise unchanged in every layer of H; some reachable row moves.
    p = MASK_FIXTURES[kind]
    reach = reachable_rows(allow, p, 2)
    unreach = sorted(set(range(n_pos)) - reach)
    assert reach and unreach and p in reach, (name, p, sorted(reach), unreach)
    X_pert = fin["X"].copy()
    X_pert[p, :] += NDT(0.5)
    run_pert = rt.run_named(fx["plan"], {n: jnp.asarray(a) for n, a in dict(fin, X=X_pert).items()}, JDT)
    b, pt = np.asarray(EAGER[name]["eager"]["H"]), np.asarray(run_pert["H"])
    assert b.dtype == pt.dtype == NDT and b.shape == pt.shape, (name, b.dtype, pt.dtype)
    assert np.array_equal(bits(b[unreach]), bits(pt[unreach])), (name, "rows", unreach, "changed under a perturbation of position", p)
    moved = float(np.max(np.abs(b[sorted(reach)].astype(np.float64) - pt[sorted(reach)].astype(np.float64))))
    assert moved > 1e-3, (name, "reachable rows did not respond to the perturbation", sorted(reach), moved)
    # the perturbed row moves trivially (H[p, :, 0] is X[p]); the perturbation must also PROPAGATE through attention
    # to every other reachable row's final state (none exists for strict: nothing attends to the last position)
    for r in sorted(reach - {p}):
        prop = float(np.max(np.abs(b[r, :, 2].astype(np.float64) - pt[r, :, 2].astype(np.float64))))
        assert prop > 1e-3, (name, "perturbation did not propagate to reachable row", r, prop)
    # the numpy model has the same receptive field (sanity of the pin's own reference)
    want_pert = np_state(dict(fin, X=X_pert), np_transformer(dict(fin, X=X_pert), allow=allow))
    assert np.array_equal(want[unreach], want_pert[unreach]), (name, "numpy receptive field")
    assert float(np.max(np.abs(want[sorted(reach)] - want_pert[sorted(reach)]))) > 1e-3, name
    print(f"{name}: allow rows {[''.join('1' if a else '0' for a in r) for r in allow]}; one scan record, 2 steps; "
          f"H layers 0, 1, 2 == numpy model with the English-definition mask on Lean, eager and jit; differs from the "
          f"causal model by {causal_gap:.3f} and from {', '.join(f'{k} by {v:.3f}' for k, v in other_gaps.items())}; "
          f"receptive field of X[{p}]: rows {sorted(reach)} respond (max abs {moved:.3e}), rows {unreach} bitwise "
          f"unchanged on the eager runtime{extra}; per-output measured difference vs numpy and vs Lean:")
    print_np_stats(name)
    sc_err = NUM_STATS[(name, "H")][0]
    print(f"  H headroom to MODEL_TOL: {MODEL_TOL[_DT] / max(sc_err, 1e-300):.1f}x (observed {sc_err:.3e} of {MODEL_TOL[_DT]:.0e})")
    for n in sorted(n for fx_, n in OUT_STATS if fx_ == name):
        rel, ab, ex, tot = OUT_STATS[(name, n)]
        print(f"  {n:8s} max rel {rel:.3e}  max abs {ab:.3e}  bit-identical {ex}/{tot}")


def mqa_fixture_pins(by: dict, sfx: str) -> None:
    """Pins of the multi-query scan fixture (`transformer_mqa`): `K[s, k]` and `V[s, k]` carry no head axis (weights
    `W_K[l, k, m]`, `W_V[l, k, m]`), `Q[q, h, k]` does. Value pin against the numpy model with head-free K and V,
    non-vacuity against the multi-head model and between the two query heads, equivalence to the STANDARD multi-head
    plan run on head-replicated weights (eager runtime, no Lean value involved), NaN layer-2 slices."""
    name = f"transformer_mqa{sfx}"
    std_name = f"transformer_scan{sfx}"
    fx, std = by[name], by[std_name]
    scans = [n for n in fx["plan"]["nodes"] if n.get("kind") == "scan"]
    assert len(fx["plan"]["nodes"]) == 1 and len(scans) == 1 and scans[0]["step_count"] == 2, fx["plan"]["nodes"]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    sin = {n: lean_array(e) for n, e in std["inputs"].items()}
    assert sorted(fin) == sorted(sin), (sorted(fin), sorted(sin))
    n_heads, n_k = sin["W_Q"].shape[1], sin["W_Q"].shape[2]
    # the head axis is gone from the key and value weights (and only from those), the query weights keep it
    assert fin["W_Q"].shape == sin["W_Q"].shape and fin["W_O"].shape == sin["W_O"].shape, name
    assert fin["W_K"].shape == fin["W_V"].shape == (3, n_k, 4) and sin["W_K"].shape == (3, n_heads, n_k, 4), (name, fin["W_K"].shape)
    # every other input is the standard fixture's, bit for bit; layer 0 of the head-free stacks is head 1's slice of
    # the standard weights (not head 0: head 0's slices are binary32 ill-conditioned, see `mqaWK` in the Lean file; no new
    # magic numbers), layer 1 differs from layer 0 and layer 2 is NaN
    for n in sin:
        if n not in ("W_K", "W_V"):
            assert np.array_equal(bits(fin[n]), bits(sin[n])), (name, "input differs from the standard fixture", n)
    for w in ("W_K", "W_V"):
        assert np.array_equal(bits(fin[w][0]), bits(sin[w][0, 1])), (name, w)
        assert np.all(np.isnan(fin[w][2])) and np.all(np.isfinite(fin[w][:2])), (name, w)
        assert not np.array_equal(fin[w][0], fin[w][1]), (name, w)
    for w in ("W_Q", "W_O", "W_in", "W_out", "G1", "G2"):
        assert fin[w].shape[0] == 3 and np.all(np.isnan(fin[w][2])) and np.all(np.isfinite(fin[w][:2])), (name, w)
    layers = np_transformer(fin, mqa=True)
    want = np_state(fin, layers)
    # non-vacuity (a): the pin tells MQA apart from the multi-head model on the standard head-carrying weights
    mh_gap = float(np.max(np.abs(want - np_state(sin, np_transformer(sin)))))
    assert mh_gap > 1e-2, (name, "MQA is indistinguishable from the multi-head model", mh_gap)
    # non-vacuity (b): the two query heads attend differently (a model where every head had the same attention would
    # pass a broadcast test vacuously), in every layer
    head_gaps = [float(np.max(np.abs(o["S"][0] - o["S"][1]))) for o in layers]
    assert all(g > 1e-2 for g in head_gaps), (name, "heads attend alike", head_gaps)
    views = {"lean": {n: lean_array(e) for n, e in fx["expected"].items()},
             "eager": {n: np.asarray(v) for n, v in EAGER[name]["eager"].items()},
             "jit": {n: np.asarray(v) for n, v in EAGER[name]["jit"].items()}}
    for who, outs in views.items():
        # exactly the state is exported, and it is finite (a step reading layer 2 would turn it NaN)
        assert sorted(outs) == ["H"] and np.all(np.isfinite(outs["H"])), (name, who, sorted(outs))
        assert outs["H"].shape == (3, 4, 3), (name, who, outs["H"].shape)
        check_np(name, who, "H", outs["H"], want)
    # equivalence: the STANDARD multi-head plan on weights with the head-free K and V replicated over h computes the
    # same state as the MQA plan (eager runtime on both sides; a wrong K or V slice, or a broadcast over the wrong axis
    # in the MQA plan, breaks it). The standard plan on its own, head-distinct weights does NOT (non-vacuity).
    mh_in = dict(fin)
    for w in ("W_K", "W_V"):
        mh_in[w] = np.repeat(fin[w][:, None], n_heads, axis=1)
    assert mh_in["W_K"].shape == sin["W_K"].shape, (name, mh_in["W_K"].shape)
    run_mh = rt.run_named(std["plan"], {n: jnp.asarray(a) for n, a in mh_in.items()}, JDT)
    h_mqa, h_mh = np.asarray(EAGER[name]["eager"]["H"]), np.asarray(run_mh["H"])
    assert h_mqa.dtype == h_mh.dtype == NDT and h_mqa.shape == h_mh.shape, (name, h_mqa.dtype, h_mh.dtype)
    equal_bits = int(np.sum(bits(h_mqa) == bits(h_mh)))
    equiv_gap = float(np.max(np.abs(h_mqa.astype(np.float64) - h_mh.astype(np.float64))))
    assert equal_bits == h_mqa.size, (name, "MQA H is not bitwise the multi-head plan's H on head-replicated weights",
                                      equal_bits, h_mqa.size, equiv_gap)
    std_gap = float(np.max(np.abs(np.asarray(EAGER[std_name]["eager"]["H"]).astype(np.float64) - h_mqa.astype(np.float64))))
    assert std_gap > 1e-2, (name, "the equivalence pin cannot tell head-distinct weights apart", std_gap)
    print(f"{name}: one scan record, 2 steps; K[s, k], V[s, k] head-free (W_K, W_V {fin['W_K'].shape} = [l, k, m]), every other "
          f"input bitwise the standard fixture's, layer-2 slices NaN and H finite; H layers 0, 1, 2 == numpy MQA model on "
          f"Lean, eager and jit; differs from the numpy multi-head model by {mh_gap:.3f}; the two query heads' attention "
          f"differs by {', '.join(f'{g:.3f}' for g in head_gaps)} (layers 0, 1); eager H == the STANDARD plan on "
          f"head-replicated weights bitwise ({equal_bits}/{h_mqa.size} entries, max abs {equiv_gap:.1e}), and the standard "
          f"plan on its head-distinct weights differs by {std_gap:.3f}; per-output measured difference vs numpy and vs Lean:")
    print_np_stats(name)
    sc_err = NUM_STATS[(name, "H")][0]
    print(f"  H headroom to MODEL_TOL: {MODEL_TOL[_DT] / max(sc_err, 1e-300):.1f}x (observed {sc_err:.3e} of {MODEL_TOL[_DT]:.0e})")
    for n in sorted(n for fx_, n in OUT_STATS if fx_ == name):
        rel, ab, ex, tot = OUT_STATS[(name, n)]
        print(f"  {n:8s} max rel {rel:.3e}  max abs {ab:.3e}  bit-identical {ex}/{tot}")


def gqa_fixture_pins(by: dict, sfx: str) -> None:
    """Pins of the three grouped-query scan fixtures (G key/value groups, R query heads per group, query head
    `h = R * g + r` reads group `g`): `transformer_gqa` (flat head axis, affine read `Q[q, R * g + r, k]`),
    `transformer_gqa_split` (head axis split into `(g, r)`, no index arithmetic) and `transformer_gqa_mha` (the standard
    multi-head statements on key/value weights replicated per head). The reference is `np_transformer` on multi-head inputs
    whose key/value weights are `W_K[:, h // R]`: the division is the English definition of the map, exactly what the
    language lacks. Value pin on Lean, eager and jit; non-vacuity against three wrong models; flat == split on the eager
    and jit runtimes; flat == multi-head plan on weights replicated HERE in Python (no Lean value involved)."""
    names = {"flat": f"transformer_gqa{sfx}", "split": f"transformer_gqa_split{sfx}", "mha": f"transformer_gqa_mha{sfx}"}
    fxs = {k: by[n] for k, n in names.items()}
    ref = {n: lean_array(e) for n, e in by[f"transformer_window{sfx}"]["inputs"].items()}  # the mask fixtures' inputs
    fins = {k: {n: lean_array(e) for n, e in fx["inputs"].items()} for k, fx in fxs.items()}
    for k, fx in fxs.items():
        scans = [n for n in fx["plan"]["nodes"] if n.get("kind") == "scan"]
        assert len(fx["plan"]["nodes"]) == 1 and len(scans) == 1 and scans[0]["step_count"] == 2, (names[k], fx["plan"]["nodes"])
        assert sorted(fins[k]) == sorted(ref), (names[k], sorted(fins[k]), sorted(ref))
    fin = fins["flat"]
    n_g, n_k, n_m = fin["W_K"].shape[1], fin["W_K"].shape[2], fin["W_K"].shape[3]
    n_h, n_pos = fin["W_Q"].shape[1], fin["X"].shape[0]
    assert n_h % n_g == 0, (n_h, n_g)
    R = n_h // n_g
    # g, r, k and q (= s) are pairwise distinct, so no axis-order bug can hide behind equal extents on S, K, Q, AttnOut or W_O
    assert len({n_g, R, n_k, n_pos}) == 4 and n_pos == 5 and n_m == 4, (n_g, R, n_k, n_pos, n_m)
    # shapes: the same bytes in three layouts (flat head, split head, replicated K and V)
    assert fin["W_Q"].shape == (3, n_h, n_k, n_m) and fin["W_O"].shape == (3, n_m, n_h, n_k), (fin["W_Q"].shape, fin["W_O"].shape)
    assert fin["W_K"].shape == fin["W_V"].shape == (3, n_g, n_k, n_m)
    sp = fins["split"]
    assert sp["W_Q"].shape == (3, n_g, R, n_k, n_m) and sp["W_O"].shape == (3, n_m, n_g, R, n_k), (sp["W_Q"].shape, sp["W_O"].shape)
    assert sp["W_K"].shape == sp["W_V"].shape == (3, n_g, n_k, n_m)
    mh = fins["mha"]
    assert mh["W_Q"].shape == fin["W_Q"].shape and mh["W_K"].shape == mh["W_V"].shape == (3, n_h, n_k, n_m), mh["W_K"].shape
    # every input is the mask fixtures' bit for bit, except Sc and the four head-specific weights; the two grouped programs
    # read the very same arrays (`h = R * g + r` makes [g, r, k, m] and [h, k, m] one storage order); the multi-head
    # program's key/value weights are the grouped ones replicated per head (`np.repeat`, i.e. `W_K[:, h // R]`, built here)
    head_weights = ("W_Q", "W_K", "W_V", "W_O", "Sc")
    for k in fins:
        for n in ref:
            if n not in head_weights:
                assert np.array_equal(bits(fins[k][n]), bits(ref[n])), (names[k], "input differs from the mask fixtures'", n)
    for n in ("W_Q", "W_K", "W_V", "W_O", "Sc"):
        assert np.array_equal(bits(fin[n]).ravel(), bits(sp[n]).ravel()), (n, "flat and split programs read different data")
    for n in ("W_Q", "W_O", "Sc"):
        assert np.array_equal(bits(fin[n]), bits(mh[n])), (n, "multi-head program reads different data")
    for n in ("W_K", "W_V"):
        assert np.array_equal(bits(mh[n]), bits(np.repeat(fin[n], R, axis=1))), (n, "replication is not W[:, h // R]")
    # layer-2 slices are NaN in every weight stack (a step reading past layer 1 would turn every output NaN); layers 0, 1 differ
    for k in fins:
        for w in ("W_Q", "W_K", "W_V", "W_O", "W_in", "W_out", "G1", "G2"):
            a = fins[k][w]
            assert a.shape[0] == 3 and np.all(np.isnan(a[2])) and np.all(np.isfinite(a[:2])), (names[k], w)
            assert not np.array_equal(a[0], a[1]), (names[k], w)
    # Sc is 1 / sqrt(k) for the head width of W_Q itself
    assert fin["Sc"].shape == () and np.isclose(float(fin["Sc"]), 1.0 / np.sqrt(fin["W_Q"].shape[2]),
                                                 rtol=1e-6 if _DT == "float32" else 1e-14), fin["Sc"]
    group = [h // R for h in range(n_h)]  # the English definition of the head-to-group map
    gh = dict(fin, W_K=fin["W_K"][:, group], W_V=fin["W_V"][:, group])
    layers = np_transformer(gh)
    want = np_state(gh, layers)

    def gap(other):  # max |H_gqa - H_other| over the state
        return float(np.max(np.abs(want - np_state(other, np_transformer(other)))))

    # non-vacuity: GQA is none of (a) multi-head with distinct K/V per head (generated here from a different formula),
    # (b) one shared group (multi-query), (c) the wrong group map h % G (= the transposed head map `G * r + g` of mutant A)
    distinct = np.array([0.6 * np.sin(5.0 + 1.7 * i) for i in range(3 * n_h * n_k * n_m)]).reshape(3, n_h, n_k, n_m)
    gaps = {"distinct K/V per head": gap(dict(fin, W_K=distinct, W_V=distinct[::-1])),
            "one shared group": gap(dict(fin, W_K=fin["W_K"][:, [0] * n_h], W_V=fin["W_V"][:, [0] * n_h])),
            "wrong map h % G": gap(dict(fin, W_K=fin["W_K"][:, [h % n_g for h in range(n_h)]],
                                        W_V=fin["W_V"][:, [h % n_g for h in range(n_h)]]))}
    for what, g in gaps.items():
        assert g > 1e-2, (names["flat"], "GQA is indistinguishable from", what, g)
    # the R heads of one group attend differently from each other, and the groups differ, in layers 0 and 1
    r_gaps, g_gaps = [], []
    for o in layers:
        r_gaps.append(min(float(np.max(np.abs(o["S"][R * g + r] - o["S"][R * g + r2])))
                          for g in range(n_g) for r in range(R) for r2 in range(r + 1, R)))
        g_gaps.append(min(float(np.max(np.abs(o["S"][R * g] - o["S"][R * g2]))) for g in range(n_g) for g2 in range(g + 1, n_g)))
    assert all(x > 1e-2 for x in r_gaps + g_gaps), (names["flat"], "heads or groups attend alike", r_gaps, g_gaps)
    # value pin: exactly the state is exported, finite, on Lean, eager and jit, for all three programs
    for k, name in names.items():
        views = {"lean": {n: lean_array(e) for n, e in fxs[k]["expected"].items()},
                 "eager": {n: np.asarray(v) for n, v in EAGER[name]["eager"].items()},
                 "jit": {n: np.asarray(v) for n, v in EAGER[name]["jit"].items()}}
        for who, outs in views.items():
            assert sorted(outs) == ["H"] and np.all(np.isfinite(outs["H"])), (name, who, sorted(outs))
            assert outs["H"].shape == (n_pos, n_m, 3), (name, who, outs["H"].shape)
            check_np(name, who, "H", outs["H"], want)
    # flat read == split heads: the affine read `Q[q, R * g + r, k]` and the axis split are the same computation
    h_of = {k: {"lean": lean_array(fxs[k]["expected"]["H"]), "eager": np.asarray(EAGER[n]["eager"]["H"]),
                "jit": np.asarray(EAGER[n]["jit"]["H"])} for k, n in names.items()}
    flat_split = {v: int(np.sum(bits(h_of["flat"][v]) == bits(h_of["split"][v]))) for v in ("lean", "eager", "jit")}
    total = h_of["flat"]["eager"].size
    for v in ("eager", "jit"):
        assert flat_split[v] == total, (names["flat"], names["split"], "flat and split heads differ on", v, flat_split[v], total)
    # equivalence: the flat plan == the standard multi-head plan run on key/value weights replicated HERE (eager runtime
    # both sides); the multi-head plan on the head-DISTINCT weights does not agree (non-vacuity)
    run_mh = rt.run_named(fxs["mha"]["plan"], {n: jnp.asarray(a) for n, a in dict(mh, W_K=np.repeat(fin["W_K"], R, axis=1),
                                                                                   W_V=np.repeat(fin["W_V"], R, axis=1)).items()}, JDT)
    h_flat, h_mh = h_of["flat"]["eager"], np.asarray(run_mh["H"])
    assert h_flat.dtype == h_mh.dtype == NDT and h_flat.shape == h_mh.shape, (h_flat.dtype, h_mh.dtype)
    equal_bits = int(np.sum(bits(h_flat) == bits(h_mh)))
    equiv_gap = float(np.max(np.abs(h_flat.astype(np.float64) - h_mh.astype(np.float64))))
    assert equal_bits == h_flat.size, (names["flat"], "GQA H is not bitwise the multi-head plan's H on replicated weights",
                                       equal_bits, h_flat.size, equiv_gap)
    run_dist = rt.run_named(fxs["mha"]["plan"], {n: jnp.asarray(a) for n, a in dict(
        mh, W_K=distinct.astype(NDT), W_V=distinct[::-1].astype(NDT)).items()}, JDT)
    dist_gap = float(np.max(np.abs(np.asarray(run_dist["H"]).astype(np.float64) - h_flat.astype(np.float64))))
    assert dist_gap > 1e-2, (names["flat"], "the equivalence pin cannot tell head-distinct weights apart", dist_gap)
    print(f"gqa{sfx}: G={n_g} groups x R={R} heads (h={n_h}), k={n_k}, q=s={n_pos}: distinct extents; three programs, each ONE scan "
          f"record with 2 steps; inputs bitwise the mask fixtures' except Sc and the head weights; flat and split read the same "
          f"bytes, mha K/V = W[:, h // R]; layer-2 slices NaN, H finite; H layers 0, 1, 2 == numpy model (K/V = W[:, h // R]) on "
          f"Lean, eager and jit for all three; the numpy GQA H differs from "
          f"{', '.join(f'{w} by {g:.3f}' for w, g in gaps.items())}; heads of one group attend differently (min gap per layer "
          f"{', '.join(f'{x:.3f}' for x in r_gaps)}), groups differ (min gap {', '.join(f'{x:.3f}' for x in g_gaps)}); "
          f"flat == split H bitwise on eager {flat_split['eager']}/{total}, jit {flat_split['jit']}/{total}, "
          f"Lean {flat_split['lean']}/{total}; eager flat H == multi-head plan on replicated weights bitwise "
          f"({equal_bits}/{h_flat.size}, max abs {equiv_gap:.1e}); multi-head plan on distinct weights differs by {dist_gap:.3f}")
    for k, name in names.items():
        print(f"{name}: per-output measured difference vs numpy and vs Lean:")
        print_np_stats(name)
        sc_err = NUM_STATS[(name, "H")][0]
        print(f"  H headroom to MODEL_TOL: {MODEL_TOL[_DT] / max(sc_err, 1e-300):.1f}x (observed {sc_err:.3e} of {MODEL_TOL[_DT]:.0e})")
        for n in sorted(n for fx_, n in OUT_STATS if fx_ == name):
            rel, ab, ex, tot = OUT_STATS[(name, n)]
            print(f"  {n:8s} max rel {rel:.3e}  max abs {ab:.3e}  bit-identical {ex}/{tot}")


CROSS_STACKS = ("W_Q", "W_K", "W_V", "W_O", "W_Qc", "W_Kc", "W_Vc", "W_Oc", "W_in", "W_out", "G1", "G2", "Gc")


def cross_fixture_pins(by: dict, sfx: str) -> None:
    """Pins of the cross-attention scan fixtures: `transformer_cross` (decoder layer = causal self-attention, then UNMASKED
    cross-attention to an external memory `Mem[t, m]` with t != q, then the MLP; the cross keys and values carry an explicit layer
    axis, `Kc[t, h, j, l]`) and `transformer_cross_hoisted` (the naive `Kc[t, h, j]`: a statement reading no scan state runs ONCE before
    the scan with `l` an ordinary axis and is SUMMED over every layer). The reference is `np_cross_transformer`, written from the English
    definition from the exported inputs only. Value pins on Lean, eager and jit; non-vacuity against wrong models (no cross block, every
    or any single memory row perturbed, memory taken from the layer state); the exported stacked tables against numpy; the hoisting trap
    pinned as the semantics it is."""
    name, hname = f"transformer_cross{sfx}", f"transformer_cross_hoisted{sfx}"
    ref = {n: lean_array(e) for n, e in by[f"transformer_window{sfx}"]["inputs"].items()}  # the mask fixtures' inputs
    fx, hx = by[name], by[hname]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    hin = {n: lean_array(e) for n, e in hx["inputs"].items()}
    new_inputs = {"W_Qc", "W_Kc", "W_Vc", "W_Oc", "Mem", "Gc", "Scx"}
    assert sorted(fin) == sorted(set(ref) | new_inputs) and sorted(hin) == sorted(fin), (sorted(fin), sorted(hin), sorted(ref))
    # plan: the cross keys and values are two plain pre-scan tables, then ONE scan record with 2 steps; exactly H, Kc, Vc are exported
    for n_, f_ in ((name, fx), (hname, hx)):
        kinds = [n.get("kind", "assign") for n in f_["plan"]["nodes"]]
        scans = [n for n in f_["plan"]["nodes"] if n.get("kind") == "scan"]
        assert kinds == ["assign", "assign", "scan"] and scans[0]["step_count"] == 2, (n_, kinds)
        assert sorted(m for m, _ in f_["plan"]["materialized"]) == ["H", "Kc", "Vc"], (n_, f_["plan"]["materialized"])
    # every input other than the head weights, the memory, the cross gains and the scales is bitwise the mask fixtures'
    for n in ref:
        if n not in ("W_Q", "W_K", "W_V", "W_O", "Sc"):
            assert np.array_equal(bits(fin[n]), bits(ref[n])) and np.array_equal(bits(hin[n]), bits(ref[n])), (name, "input differs from the mask fixtures'", n)
    n_q, n_t, n_m = fin["X"].shape[0], fin["Mem"].shape[0], fin["X"].shape[1]
    n_h, n_k, n_j = fin["W_Q"].shape[1], fin["W_Q"].shape[2], fin["W_Qc"].shape[2]
    # q (= s), t, h, k, j, m are pairwise distinct, so no axis-order bug can hide behind equal extents on S, Sx, K, Kc, W_O, W_Oc, Ac
    assert len({n_q, n_t, n_h, n_k, n_j, n_m}) == 6 and fin["Mem"].shape == (n_t, n_m), (n_q, n_t, n_h, n_k, n_j, n_m)
    shapes = {"W_Q": (3, n_h, n_k, n_m), "W_K": (3, n_h, n_k, n_m), "W_V": (3, n_h, n_k, n_m), "W_O": (3, n_m, n_h, n_k),
              "W_Qc": (3, n_h, n_j, n_m), "W_Kc": (3, n_h, n_j, n_m), "W_Vc": (3, n_h, n_j, n_m), "W_Oc": (3, n_m, n_h, n_j), "Gc": (3, n_m)}
    for w, shp in shapes.items():
        assert fin[w].shape == hin[w].shape == shp, (w, fin[w].shape, shp)
    # the scales are 1 / sqrt(head width), from the input shapes (not from the numpy model that reads the exported value)
    tol = 1e-6 if _DT == "float32" else 1e-14
    assert fin["Sc"].shape == () and np.isclose(float(fin["Sc"]), n_k ** -0.5, rtol=tol), fin["Sc"]
    assert fin["Scx"].shape == () and np.isclose(float(fin["Scx"]), n_j ** -0.5, rtol=tol), fin["Scx"]
    assert np.array_equal(bits(fin["Sc"]), bits(hin["Sc"])) and np.array_equal(bits(fin["Scx"]), bits(hin["Scx"]))
    # layer-2 slices are NaN in every stack of the cross fixture (a step reading past layer 1 would turn every output NaN), layers 0, 1
    # finite and distinct; the hoisted fixture has the same stacks except FINITE layer-2 key and value cross weights (layers 0, 1 bitwise equal)
    for w in CROSS_STACKS:
        a = fin[w]
        assert a.shape[0] == 3 and np.all(np.isnan(a[2])) and np.all(np.isfinite(a[:2])) and not np.array_equal(a[0], a[1]), (name, w)
        if w in ("W_Kc", "W_Vc"):
            b = hin[w]
            assert np.all(np.isfinite(b)) and np.array_equal(bits(b[:2]), bits(a[:2])), (hname, w)
            assert not np.array_equal(b[2], b[0]) and not np.array_equal(b[2], b[1]), (hname, w, "layer 2 repeats a layer")
        else:
            assert np.array_equal(bits(hin[w]), bits(a)), (hname, w, "differs from the cross fixture's")
    # ---- transformer_cross: value pin on Lean, eager and jit
    layers = np_cross_transformer(fin)
    want = np_state(fin, layers)
    kc_want = np.einsum("lhjm,tm->thjl", fin["W_Kc"], fin["Mem"])  # NaN in layer 2 (from the NaN weight slice)
    vc_want = np.einsum("lhjm,tm->thjl", fin["W_Vc"], fin["Mem"])
    assert kc_want.shape == (n_t, n_h, n_j, 3) and np.all(np.isnan(kc_want[..., 2])) and np.all(np.isfinite(kc_want[..., :2]))
    # the cross block is real: the two layers' cross attention is not uniform (a uniform Sx would make the memory's keys irrelevant)
    unif = [float(np.max(np.abs(o["Sx"] - 1.0 / n_t))) for o in layers]
    assert all(u > 0.05 for u in unif), (name, "cross attention is near uniform", unif)

    def gap(**kw):  # max |H - H of the model with the given change| over the state
        inp = kw.pop("inp", fin)
        return float(np.max(np.abs(want - np_state(inp, np_cross_transformer(inp, **kw)))))

    # non-vacuity: the pin tells the cross block, EVERY memory row and each SINGLE memory row apart (permutation-invariance in t makes a
    # reversal useless), and the external memory from the layer state
    rng = np.random.default_rng(11)
    gaps = {"no cross block": gap(cross=False),
            "every memory row perturbed": gap(inp=dict(fin, Mem=fin["Mem"] + 0.5 * rng.standard_normal(fin["Mem"].shape))),
            "cross K and V from the layer state": gap(memory="state")}
    for what, g in gaps.items():
        assert g > 1e-2, (name, "the cross-attention pin is indistinguishable from", what, g)
    row_gaps = []
    for t in range(n_t):
        m_t = fin["Mem"].copy()
        m_t[t] += 0.5
        row_gaps.append(gap(inp=dict(fin, Mem=m_t)))
    assert min(row_gaps) > 1e-3, (name, "a memory row is ignored", row_gaps)
    views = {"lean": {n: lean_array(e) for n, e in fx["expected"].items()},
             "eager": {n: np.asarray(v) for n, v in EAGER[name]["eager"].items()},
             "jit": {n: np.asarray(v) for n, v in EAGER[name]["jit"].items()}}
    for who, outs in views.items():
        # exactly H, Kc, Vc are exported; H is finite (a step reading layer 2 would turn it NaN); the tables are NaN in layer 2 only
        assert sorted(outs) == ["H", "Kc", "Vc"] and np.all(np.isfinite(outs["H"])), (name, who, sorted(outs))
        assert outs["H"].shape == (n_q, n_m, 3) and outs["Kc"].shape == outs["Vc"].shape == (n_t, n_h, n_j, 3), (name, who)
        check_np(name, who, "H", outs["H"], want)
        check_np(name, who, "Kc", trim_nan_layer(outs["Kc"], name), kc_want[..., :2])
        check_np(name, who, "Vc", trim_nan_layer(outs["Vc"], name), vc_want[..., :2])
    # ---- transformer_cross_hoisted: the trap, pinned as the semantics it is
    hviews = {"lean": {n: lean_array(e) for n, e in hx["expected"].items()},
              "eager": {n: np.asarray(v) for n, v in EAGER[hname]["eager"].items()},
              "jit": {n: np.asarray(v) for n, v in EAGER[hname]["jit"].items()}}
    h_want = np_state(hin, np_cross_transformer(hin, hoisted=True))
    per_layer_gap = float(np.max(np.abs(h_want - np_state(hin, np_cross_transformer(hin)))))
    assert per_layer_gap > 1e-2, (hname, "hoisted cross-attention is indistinguishable from per-layer cross-attention", per_layer_gap)
    kc_sum = np.einsum("lhjm,tm->thj", hin["W_Kc"], hin["Mem"])  # summed over ALL THREE layers, layer 2 included
    vc_sum = np.einsum("lhjm,tm->thj", hin["W_Vc"], hin["Mem"])
    kc_l01 = np.einsum("lhjm,tm->thj", hin["W_Kc"][:2], hin["Mem"])  # the per-layer reading's sum over layers 0, 1 only
    assert float(np.max(np.abs(kc_sum - kc_l01))) > 1e-2, (hname, "layer 2 does not contribute to the summed table")
    for who, outs in hviews.items():
        assert sorted(outs) == ["H", "Kc", "Vc"] and all(np.all(np.isfinite(v)) for v in outs.values()), (hname, who, sorted(outs))
        assert outs["H"].shape == (n_q, n_m, 3) and outs["Kc"].shape == outs["Vc"].shape == (n_t, n_h, n_j), (hname, who, outs["Kc"].shape)
        check_np(hname, who, "H", outs["H"], h_want)
        check_np(hname, who, "Kc", outs["Kc"], kc_sum)
        check_np(hname, who, "Vc", outs["Vc"], vc_sum)
    print(f"cross{sfx}: q=s={n_q}, t={n_t}, h={n_h}, k={n_k}, j={n_j}, m={n_m} pairwise distinct; each plan = 2 plain pre-scan tables then ONE scan "
          f"record with 2 steps, exactly H, Kc, Vc exported; inputs bitwise the mask fixtures' except the head weights, Mem, Gc, Scx and the "
          f"scale; layer-2 slices NaN in all 13 stacks; H layers 0, 1, 2 and Kc, Vc layers 0, 1 == numpy decoder-layer model (English "
          f"definition) on Lean, eager and jit, Kc and Vc NaN in layer 2 only; numpy H differs from "
          f"{', '.join(f'{w} by {g:.3f}' for w, g in gaps.items())}; a single memory row moves H by {min(row_gaps):.3f} to {max(row_gaps):.3f}; "
          f"cross attention is not uniform (max deviation per layer {', '.join(f'{u:.3f}' for u in unif)}); HOISTED form (Kc[t, h, j], no "
          f"layer axis): Kc, Vc have no layer axis and equal the weights SUMMED over all three layers, H == numpy model with those tables and "
          f"differs from per-layer cross-attention by {per_layer_gap:.3f}")
    for n_ in (name, hname):
        print(f"{n_}: per-output measured difference vs numpy and vs Lean:")
        print_np_stats(n_)
        sc_err = NUM_STATS[(n_, "H")][0]
        print(f"  H headroom to MODEL_TOL: {MODEL_TOL[_DT] / max(sc_err, 1e-300):.1f}x (observed {sc_err:.3e} of {MODEL_TOL[_DT]:.0e})")
        for n in sorted(n for fx_, n in OUT_STATS if fx_ == n_):
            rel, ab, ex, tot = OUT_STATS[(n_, n)]
            print(f"  {n:8s} max rel {rel:.3e}  max abs {ab:.3e}  bit-identical {ex}/{tot}")


def cross_wide_pins(by: dict, sfx: str) -> None:
    """Pins of `transformer_cross_wide`: `transformer_cross` with the memory `Mem[t, e]` and the cross key/value weights `W_Kc[l, h, j, e]`,
    `W_Vc[l, h, j, e]` over a memory width e that is NOT the model width m (and differs from q, t, h, k, j). In `transformer_cross` the memory
    shares the axis `m` with the layer state, so an axis mix-up between the state's width and the memory's width could not show. Same
    reference model (`np_cross_transformer`, whose einsums contract the memory's width axis under whatever extent it has), same plan shape and
    exports, and the inputs are the cross fixture's bit for bit except `W_Kc`, `W_Vc`, `Mem`."""
    name, base = f"transformer_cross_wide{sfx}", f"transformer_cross{sfx}"
    fx = by[name]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    bin_ = {n: lean_array(e) for n, e in by[base]["inputs"].items()}
    assert sorted(fin) == sorted(bin_), (sorted(fin), sorted(bin_))
    kinds = [n.get("kind", "assign") for n in fx["plan"]["nodes"]]
    scans = [n for n in fx["plan"]["nodes"] if n.get("kind") == "scan"]
    assert kinds == ["assign", "assign", "scan"] and scans[0]["step_count"] == 2, (name, kinds)
    assert sorted(m for m, _ in fx["plan"]["materialized"]) == ["H", "Kc", "Vc"], (name, fx["plan"]["materialized"])
    for n in bin_:
        if n not in ("W_Kc", "W_Vc", "Mem"):
            assert np.array_equal(bits(fin[n]), bits(bin_[n])), (name, "input differs from the cross fixture's", n)
    n_q, n_m = fin["X"].shape
    n_t, n_e = fin["Mem"].shape
    n_h, n_k, n_j = fin["W_Q"].shape[1], fin["W_Q"].shape[2], fin["W_Qc"].shape[2]
    # the memory width e is a seventh extent, distinct from every other one (the model width m in particular)
    assert len({n_q, n_t, n_h, n_k, n_j, n_m, n_e}) == 7, (n_q, n_t, n_h, n_k, n_j, n_m, n_e)
    assert fin["W_Kc"].shape == fin["W_Vc"].shape == (3, n_h, n_j, n_e) and bin_["Mem"].shape == (n_t, n_m), (name, fin["W_Kc"].shape)
    for w in ("W_Kc", "W_Vc"):
        a = fin[w]
        assert np.all(np.isnan(a[2])) and np.all(np.isfinite(a[:2])) and not np.array_equal(a[0], a[1]), (name, w)
    layers = np_cross_transformer(fin)
    want = np_state(fin, layers)
    kc_want = np.einsum("lhje,te->thjl", fin["W_Kc"], fin["Mem"])
    vc_want = np.einsum("lhje,te->thjl", fin["W_Vc"], fin["Mem"])
    assert kc_want.shape == (n_t, n_h, n_j, 3) and np.all(np.isnan(kc_want[..., 2])) and np.all(np.isfinite(kc_want[..., :2]))
    unif = [float(np.max(np.abs(o["Sx"] - 1.0 / n_t))) for o in layers]
    assert all(u > 0.05 for u in unif), (name, "cross attention is near uniform", unif)

    def gap(inp=fin, **kw):
        return float(np.max(np.abs(want - np_state(inp, np_cross_transformer(inp, **kw)))))

    rng = np.random.default_rng(13)
    gaps = {"no cross block": gap(cross=False),
            "every memory entry perturbed": gap(dict(fin, Mem=fin["Mem"] + 0.5 * rng.standard_normal(fin["Mem"].shape))),
            # only the first m of the e width units (key/value weights and memory truncated): the extra width is real
            f"the memory truncated to its first {n_m} width units": gap(dict(
                fin, Mem=fin["Mem"][:, :n_m], W_Kc=fin["W_Kc"][..., :n_m], W_Vc=fin["W_Vc"][..., :n_m]))}
    for what, g in gaps.items():
        assert g > 1e-2, (name, "the wide-memory pin is indistinguishable from", what, g)
    row_gaps, col_gaps = [], []
    for t in range(n_t):
        m_ = fin["Mem"].copy()
        m_[t] += 0.5
        row_gaps.append(gap(dict(fin, Mem=m_)))
    for e in range(n_e):  # each memory WIDTH unit matters: none is ignored (an axis mix-up with m would ignore some)
        m_ = fin["Mem"].copy()
        m_[:, e] += 0.5
        col_gaps.append(gap(dict(fin, Mem=m_)))
    assert min(row_gaps) > 1e-3 and min(col_gaps) > 1e-3, (name, "a memory row or width unit is ignored", row_gaps, col_gaps)
    views = {"lean": {n: lean_array(e) for n, e in fx["expected"].items()},
             "eager": {n: np.asarray(v) for n, v in EAGER[name]["eager"].items()},
             "jit": {n: np.asarray(v) for n, v in EAGER[name]["jit"].items()}}
    for who, outs in views.items():
        assert sorted(outs) == ["H", "Kc", "Vc"] and np.all(np.isfinite(outs["H"])), (name, who, sorted(outs))
        assert outs["H"].shape == (n_q, n_m, 3) and outs["Kc"].shape == outs["Vc"].shape == (n_t, n_h, n_j, 3), (name, who)
        check_np(name, who, "H", outs["H"], want)
        check_np(name, who, "Kc", trim_nan_layer(outs["Kc"], name), kc_want[..., :2])
        check_np(name, who, "Vc", trim_nan_layer(outs["Vc"], name), vc_want[..., :2])
    print(f"cross_wide{sfx}: memory width e={n_e} != model width m={n_m}; q={n_q}, t={n_t}, h={n_h}, k={n_k}, j={n_j}, m={n_m}, e={n_e} pairwise distinct; "
          f"one scan record with 2 steps after 2 plain pre-scan tables, exactly H, Kc, Vc exported; inputs bitwise the cross fixture's except W_Kc, "
          f"W_Vc, Mem; H layers 0, 1, 2 and Kc, Vc layers 0, 1 == numpy decoder-layer model on Lean, eager and jit (Kc, Vc NaN in layer 2 only); numpy H "
          f"differs from {', '.join(f'{w} by {g:.3f}' for w, g in gaps.items())}; a single memory row moves H by {min(row_gaps):.3f} to "
          f"{max(row_gaps):.3f}, a single width unit by {min(col_gaps):.3f} to {max(col_gaps):.3f}")
    print(f"{name}: per-output measured difference vs numpy and vs Lean:")
    print_np_stats(name)
    sc_err = NUM_STATS[(name, "H")][0]
    print(f"  H headroom to MODEL_TOL: {MODEL_TOL[_DT] / max(sc_err, 1e-300):.1f}x (observed {sc_err:.3e} of {MODEL_TOL[_DT]:.0e})")
    for n in sorted(n for fx_, n in OUT_STATS if fx_ == name):
        rel, ab, ex, tot = OUT_STATS[(name, n)]
        print(f"  {n:8s} max rel {rel:.3e}  max abs {ab:.3e}  bit-identical {ex}/{tot}")


def cross_grad_pins(by: dict, sfx: str) -> None:
    """Gradient pins of `transformer_cross` (the cross-attention scan): `jax.grad` of `L = sum(C * H[:, :, 2])` through the emitted plan
    (two pre-scan tables, then the `lax.scan`), over EVERY float input INCLUDING the external memory `Mem`, eager and jit, against (b) the
    autodiff of a pure-JAX decoder layer written from the definition (no plan, no scan, carrier dtype) and (c) central finite differences of
    `np_cross_transformer` along random directions. Layer-2 weight slices (never read) get exactly zero gradient; the `Mem` gradient is finite,
    non-trivial and nonzero in every memory row. The inputs are the cross fixture's with the layer-2 key/value cross weights taken FINITE
    from the hoisted fixture (layers 0, 1 bitwise the same): on the NaN-stack inputs the `Mem` gradient is NaN in every entry, because
    `dMem = sum_l dKc[..., l] . W_Kc[l]` multiplies the exactly-zero layer-2 cotangent by the NaN layer-2 weights (0 * NaN); that is pinned
    below as what it is (a property of the NaN-sentinel stacks, not of the plan) and the finite-layer-2 inputs are what the pins differentiate."""
    name = f"transformer_cross{sfx}"
    fx, hx = by[name], by[f"transformer_cross_hoisted{sfx}"]
    nan_in = {n: lean_array(e) for n, e in fx["inputs"].items()}
    hin = {n: lean_array(e) for n, e in hx["inputs"].items()}
    sin = dict(nan_in, W_Kc=hin["W_Kc"], W_Vc=hin["W_Vc"])
    n_q = sin["X"].shape[0]
    C = np.sin(1.0 + np.arange(n_q * 4)).reshape(n_q, 4).astype(NDT)

    def loss_plan(inp):
        return jnp.sum(C * rt.run_named(fx["plan"], inp, JDT)["H"][:, :, 2])

    def loss_hand(inp):
        h, tril = inp["X"], jnp.tril(jnp.ones((n_q, n_q), dtype=bool))
        rms = lambda x: x / jnp.sqrt(jnp.einsum("qm,qm,m->q", x, x, inp["Inv"]) + inp["Eps"])[:, None]
        for l in range(2):
            n1 = rms(h) * inp["G1"][l]
            q = jnp.einsum("hkm,qm->qhk", inp["W_Q"][l], n1)
            k = jnp.einsum("hkm,sm->shk", inp["W_K"][l], n1)
            v = jnp.einsum("hkm,sm->shk", inp["W_V"][l], n1)
            s = jax.nn.softmax(jnp.where(tril[None], jnp.einsum("qhk,shk->hqs", q, k) * inp["Sc"], -jnp.inf), axis=-1)
            r1 = h + jnp.einsum("mhk,qhk->qm", inp["W_O"][l], jnp.einsum("hqs,shk->qhk", s, v))
            qc = jnp.einsum("hjm,qm->qhj", inp["W_Qc"][l], rms(r1) * inp["Gc"][l])
            kc = jnp.einsum("hjm,tm->thj", inp["W_Kc"][l], inp["Mem"])
            vc = jnp.einsum("hjm,tm->thj", inp["W_Vc"][l], inp["Mem"])
            sx = jax.nn.softmax(jnp.einsum("qhj,thj->hqt", qc, kc) * inp["Scx"], axis=-1)  # UNMASKED: every memory row is attended
            r2 = r1 + jnp.einsum("mhj,qhj->qm", inp["W_Oc"][l], jnp.einsum("hqt,thj->qhj", sx, vc))
            x = jnp.einsum("dm,qm->qd", inp["W_in"][l], rms(r2) * inp["G2"][l])
            f = 0.5 * x * (1.0 + jnp.tanh(0.7978845608028654 * (x + 0.044715 * x ** 3)))
            h = r2 + jnp.einsum("md,qd->qm", inp["W_out"][l], f)
        return jnp.sum(C * h)

    def scaled(a, b):
        a, b = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
        return float(np.max(np.abs(a - b) / np.maximum(1.0, np.abs(b))))

    jin = {n: jnp.asarray(a) for n, a in sin.items()}
    grads = {"eager": jax.grad(loss_plan)(jin), "jit": jax.jit(jax.grad(loss_plan))(jin)}
    g_hand = jax.grad(loss_hand)(jin)
    err = {}
    for who, g in grads.items():
        assert sorted(g) == sorted(sin) and "Mem" in g, (name, who, sorted(g))
        assert all(np.all(np.isfinite(np.asarray(v))) and np.asarray(v).dtype == NDT for v in g.values()), (name, who, "gradient not finite")
        for w in CROSS_STACKS:
            gw = np.asarray(g[w])
            if w in ("W_Kc", "W_Vc"):  # layer 2 is finite in these inputs, but never read: still exactly zero
                assert sin[w].shape[0] == 3 and np.all(np.isfinite(sin[w]))
            assert np.all(gw[2] == 0), (name, "layer-2 weight slice received gradient", who, w)
            assert all(float(np.max(np.abs(gw[l]))) > 1e-3 for l in (0, 1)), (name, "trivial gradient", who, w)
            assert float(np.max(np.abs(gw[0] - gw[1]))) > 1e-2, (name, "layers 0 and 1 have alike gradients", who, w)
        gm = np.asarray(g["Mem"])  # the external memory: a real gradient in EVERY row (no memory position is ignored)
        assert float(np.max(np.abs(gm))) > 1e-3 and np.all(np.max(np.abs(gm), axis=1) > 0), (name, "memory gradient is trivial", who, gm.tolist())
        for n in sin:
            e_ref = scaled(g[n], g_hand[n])
            assert e_ref < GRAD_TOL[_DT], (f"gradient pin: {name} vs pure-JAX model", who, n, e_ref)
            err[n] = max(err.get(n, 0.0), e_ref)
    gq = np.asarray(grads["eager"]["W_Qc"])
    assert scaled(gq * NDT(1.001), gq) >= GRAD_TOL[_DT], (name, "gradient tolerance accepts a 1e-3 perturbation: vacuous")
    # the NaN-sentinel stacks: with the fixture's own NaN layer-2 key/value weights the Mem gradient is NaN everywhere (0 * NaN) while
    # every WEIGHT gradient stays finite with an exactly-zero layer-2 slice; finite layer-2 weights (above) remove it
    nan_g = jax.grad(loss_plan)({n: jnp.asarray(a) for n, a in nan_in.items()})
    assert np.all(np.isnan(np.asarray(nan_g["Mem"]))), (name, "Mem gradient on the NaN-stack inputs is expected NaN everywhere")
    assert all(np.all(np.isfinite(np.asarray(v))) for n, v in nan_g.items() if n != "Mem"), (name, "a non-Mem gradient is non-finite")
    # (c) directional derivatives against central differences of the numpy model (3 fixed directions over all inputs incl. Mem; zero on layer 2)
    base = {n: a.astype(np.float64) for n, a in sin.items()}
    rng = np.random.default_rng(7)
    fd_err, dots = 0.0, []
    loss_np = lambda inp: float(np.sum(C.astype(np.float64) * np_state(inp, np_cross_transformer(inp))[:, :, 2]))
    for _ in range(3):
        d = {n: rng.standard_normal(a.shape) for n, a in base.items()}
        for w in CROSS_STACKS:
            d[w][2] = 0.0
        eps = 1e-6
        fd = (loss_np({n: base[n] + eps * d[n] for n in base}) - loss_np({n: base[n] - eps * d[n] for n in base})) / (2 * eps)
        for who, g in grads.items():
            dot = float(sum(np.sum(np.asarray(g[n], dtype=np.float64) * d[n]) for n in base))
            assert abs(dot) > 1e-2, (name, "finite-difference direction is trivial", dot)
            fd_err = max(fd_err, abs(fd - dot) / max(1.0, abs(dot)))
        dots.append(dot)
    assert fd_err < GRAD_FD_TOL[_DT], (f"gradient pin: {name} directional derivative vs finite differences of the numpy model", fd_err)
    gm = np.asarray(grads["eager"]["Mem"])
    print(f"gradients of {name} (eager and jit, all {len(sin)} float inputs incl. Mem, layer-2 K/V cross weights finite): finite, layer-2 weight "
          f"slices exactly zero, layers 0 and 1 non-trivial and distinct; Mem gradient nonzero in every row (max abs {float(np.max(np.abs(gm))):.3f}, "
          f"min row max {float(np.min(np.max(np.abs(gm), axis=1))):.3f}); == autodiff of a pure-JAX decoder layer (max scaled {max(err.values()):.3e}, "
          f"headroom {GRAD_TOL[_DT] / max(max(err.values()), 1e-300):.1f}x) and directional derivatives == central differences of the float64 numpy "
          f"model (|dot| {min(abs(x) for x in dots):.2f} to {max(abs(x) for x in dots):.2f}, max scaled {fd_err:.3e}, headroom "
          f"{GRAD_FD_TOL[_DT] / max(fd_err, 1e-300):.1f}x); on the NaN-stack inputs the Mem gradient is NaN in every entry (0 * NaN), the weight gradients finite")


def grad_fixture_pins(by: dict, sfx: str) -> None:
    """Gradient pins of the standard two-layer scan (`transformer_scan`): `jax.grad` of the scalar loss
    `L = sum(C * H[:, :, 2])` (a fixed, distinct-entried cotangent `C`) through the emitted `lax.scan` plan, over EVERY float input,
    against (a) the same loss through the hand-copied unrolled plan (`transformer_unrolled`, stacked per layer), (b) the autodiff of a
    pure-JAX transformer written from the definition (no plan, no scan, carrier dtype) and (c) central finite differences of the
    float64 numpy model (`np_transformer`) along random directions (no autodiff on the reference side at all). The layer-2 weight
    slices are NaN in the inputs and never read, so their gradient must be exactly zero and finite."""
    scan, unr = by["transformer_scan" + sfx], by["transformer_unrolled" + sfx]
    sin = {n: lean_array(e) for n, e in scan["inputs"].items()}
    uin = {n: lean_array(e) for n, e in unr["inputs"].items()}
    stacked = ("W_Q", "W_K", "W_V", "W_O", "W_in", "W_out", "G1", "G2")
    C = np.sin(1.0 + np.arange(12)).reshape(3, 4).astype(NDT)

    def loss_scan(inp):
        return jnp.sum(C * rt.run_named(scan["plan"], inp, JDT)["H"][:, :, 2])

    def loss_unrolled(inp):
        return jnp.sum(C * rt.run_named(unr["plan"], inp, JDT)["H2"])

    def loss_hand(inp):
        h, tril = inp["X"], jnp.tril(jnp.ones((3, 3), dtype=bool))
        for l in range(2):
            n1 = h / jnp.sqrt(jnp.einsum("qm,qm,m->q", h, h, inp["Inv"]) + inp["Eps"])[:, None] * inp["G1"][l]
            q = jnp.einsum("hkm,qm->qhk", inp["W_Q"][l], n1)
            k = jnp.einsum("hkm,sm->shk", inp["W_K"][l], n1)
            v = jnp.einsum("hkm,sm->shk", inp["W_V"][l], n1)
            lg = jnp.einsum("qhk,shk->hqs", q, k) * inp["Sc"]
            s = jax.nn.softmax(jnp.where(tril[None], lg, -jnp.inf), axis=-1)
            r1 = h + jnp.einsum("mhk,qhk->qm", inp["W_O"][l], jnp.einsum("hqs,shk->qhk", s, v))
            n2 = r1 / jnp.sqrt(jnp.einsum("qm,qm,m->q", r1, r1, inp["Inv"]) + inp["Eps"])[:, None] * inp["G2"][l]
            x = jnp.einsum("dm,qm->qd", inp["W_in"][l], n2)
            f = 0.5 * x * (1.0 + jnp.tanh(0.7978845608028654 * (x + 0.044715 * x ** 3)))
            h = r1 + jnp.einsum("md,qd->qm", inp["W_out"][l], f)
        return jnp.sum(C * h)

    def scaled(a, b):
        a, b = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
        return float(np.max(np.abs(a - b) / np.maximum(1.0, np.abs(b))))

    jin = {n: jnp.asarray(a) for n, a in sin.items()}
    grads = {"eager": jax.grad(loss_scan)(jin), "jit": jax.jit(jax.grad(loss_scan))(jin)}
    g_hand = jax.grad(loss_hand)(jin)
    g_unr = jax.grad(loss_unrolled)({n: jnp.asarray(a) for n, a in uin.items()})
    ref_err, unr_err = {}, {}
    for who, g in grads.items():
        assert sorted(g) == sorted(sin), (who, sorted(g))
        assert all(np.all(np.isfinite(np.asarray(v))) and np.asarray(v).dtype == NDT for v in g.values()), (who, "gradient not finite")
        for w in stacked:
            gw = np.asarray(g[w])
            # the NaN layer-2 slice is never read, so it gets exactly zero gradient; layers 0 and 1 carry real gradient
            assert np.all(gw[2] == 0), ("layer-2 weight slice received gradient", who, w)
            assert all(float(np.max(np.abs(gw[l]))) > 1e-3 for l in (0, 1)), ("trivial gradient", who, w)
            # the two layers' gradients differ: a gradient that mixed layers up would not be seen otherwise
            assert float(np.max(np.abs(gw[0] - gw[1]))) > 1e-2, ("layers 0 and 1 have alike gradients", who, w)
        for n in sin:
            e_ref = scaled(g[n], g_hand[n])
            assert e_ref < GRAD_TOL[_DT], ("gradient pin: scan vs pure-JAX model", who, n, e_ref)
            ref_err[n] = max(ref_err.get(n, 0.0), e_ref)
            if n in stacked:
                e_unr = scaled(np.asarray(g[n])[:2], np.stack([np.asarray(g_unr[f"{n}1"]), np.asarray(g_unr[f"{n}2"])]))
            else:
                e_unr = scaled(g[n], g_unr[n])
            assert e_unr < GRAD_TOL[_DT], ("gradient pin: scan vs unrolled plan", who, n, e_unr)
            unr_err[n] = max(unr_err.get(n, 0.0), e_unr)
    # (c) directional derivatives against central differences of the independent numpy model; 3 fixed random directions
    # over all inputs (zero on the NaN layer-2 slices, which the model never reads), `|dot| > 1e-2` so none is trivial
    base = {n: a.astype(np.float64) for n, a in sin.items()}
    rng = np.random.default_rng(7)
    fd_err, dots = 0.0, []
    for _ in range(3):
        d = {n: rng.standard_normal(a.shape) for n, a in base.items()}
        for w in stacked:
            d[w][2] = 0.0
        eps = 1e-6
        loss = lambda inp: float(np.sum(C.astype(np.float64) * np_state(inp, np_transformer(inp))[:, :, 2]))
        fd = (loss({n: base[n] + eps * d[n] for n in base}) - loss({n: base[n] - eps * d[n] for n in base})) / (2 * eps)
        for who, g in grads.items():
            dot = float(sum(np.sum(np.asarray(g[n], dtype=np.float64) * d[n]) for n in base))
            assert abs(dot) > 1e-2, ("finite-difference direction is trivial", dot)
            fd_err = max(fd_err, abs(fd - dot) / max(1.0, abs(dot)))
        dots.append(dot)
    assert fd_err < GRAD_FD_TOL[_DT], ("gradient pin: directional derivative vs finite differences of the numpy model", fd_err)
    print(f"gradients: jax.grad of sum(C * H[:, :, 2]) through the transformer_scan plan (eager and jit), all {len(sin)} inputs "
          f"finite, layer-2 weight slices exactly zero, layers 0 and 1 non-trivial and distinct; scan == hand-copied unrolled plan "
          f"(max scaled {max(unr_err.values()):.3e}), == pure-JAX model autodiff (max scaled {max(ref_err.values()):.3e}, tol "
          f"{GRAD_TOL[_DT]:.0e}), directional derivatives == central differences of the float64 numpy model (3 directions, "
          f"|dot| {min(abs(x) for x in dots):.2f} to {max(abs(x) for x in dots):.2f}, max scaled {fd_err:.3e}, tol {GRAD_FD_TOL[_DT]:.0e}); "
          f"per-input scaled error vs the pure-JAX model: " + ", ".join(f"{n} {ref_err[n]:.1e}" for n in sorted(ref_err)))
    print(f"  headroom to GRAD_TOL: {GRAD_TOL[_DT] / max(max(ref_err.values()), 1e-300):.1f}x (vs pure-JAX model), "
          f"{GRAD_TOL[_DT] / max(max(unr_err.values()), 1e-300):.1f}x (vs unrolled); to GRAD_FD_TOL: {GRAD_FD_TOL[_DT] / max(fd_err, 1e-300):.1f}x")


# Scan fixtures that get gradient pins beyond the standard `transformer_scan`: name stem -> predicate-mask kind (None = causal).
GRAD_FIXTURES = {"mqa": None, "window": "window", "strict": "strict", "sink": "sink",
                 "gqa": None, "gqa_split": None, "gqa_mha": None}
# Query row of the receptive-field gradient pin per mask: its two-layer backward reach leaves some position outside it.
GRAD_ROW = {"window": 4, "strict": 1, "sink": 4}


def canon_heads(inp: dict, xp) -> dict:
    """Multi-head view of any scan fixture's inputs (`xp` is `np` or `jnp`, so the same view feeds the numpy and the autodiff model):
    split heads `W_Q[l, g, r, k, m]`, `W_O[l, m, g, r, k]` are flattened to `h = R * g + r`; head-free (`W_K[l, k, m]`) or grouped
    (`W_K[l, g, k, m]`) key and value weights are expanded to one slice per query head (`h // R`, written in Python)."""
    f = dict(inp)
    if f["W_Q"].ndim == 5:
        _, n_g, n_r, n_k, n_m = f["W_Q"].shape
        f["W_Q"] = xp.reshape(f["W_Q"], (3, n_g * n_r, n_k, n_m))
        f["W_O"] = xp.reshape(f["W_O"], (3, n_m, n_g * n_r, n_k))
    n_h = f["W_Q"].shape[1]
    for w in ("W_K", "W_V"):
        if f[w].ndim == 3:
            f[w] = xp.broadcast_to(f[w][:, None], (3, n_h) + tuple(f[w].shape[1:]))
        elif f[w].shape[1] != n_h:
            f[w] = f[w][:, [h // (n_h // f[w].shape[1]) for h in range(n_h)]]
    return f


def fixture_grad_pins(by: dict, sfx: str) -> None:
    """Gradient pins of the other scan fixtures (`transformer_mqa`, the three mask fixtures, the three GQA programs): `jax.grad` of
    `L = sum(C * H[:, :, 2])` through the emitted plan, over EVERY float input, eager and jit, against (b) the autodiff of a pure-JAX
    transformer written from the definition (heads canonicalised by `canon_heads`, mask `allow[q][s]` from its English definition;
    no plan, no scan) and (c) central finite differences of the float64 numpy model along random directions. Layer-2 weight slices
    (NaN, never read) get exactly zero gradient. Mask fixtures: a loss on ONE query row has exactly zero gradient at every position
    outside that row's two-layer backward reach and a real one inside (the mask in the backward pass). GQA: the three programs'
    gradients agree (flat == split on the same bytes; flat == multi-head with the replicated key/value gradients summed per group)."""
    stacked = ("W_Q", "W_K", "W_V", "W_O", "W_in", "W_out", "G1", "G2")

    def scaled(a, b):
        a, b = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
        return float(np.max(np.abs(a - b) / np.maximum(1.0, np.abs(b))))

    def hand_loss(inp, C, allow):
        c = canon_heads(inp, jnp)
        am = jnp.asarray(allow)[None]
        h = c["X"]
        for l in range(2):
            n1 = h / jnp.sqrt(jnp.einsum("qm,qm,m->q", h, h, c["Inv"]) + c["Eps"])[:, None] * c["G1"][l]
            q = jnp.einsum("hkm,qm->qhk", c["W_Q"][l], n1)
            k = jnp.einsum("hkm,sm->shk", c["W_K"][l], n1)
            v = jnp.einsum("hkm,sm->shk", c["W_V"][l], n1)
            lg = jnp.einsum("qhk,shk->hqs", q, k) * c["Sc"]
            mx = jnp.max(jnp.where(am, lg, -1e30), axis=-1, keepdims=True)
            e = jnp.where(am, jnp.exp(jnp.where(am, lg - mx, 0.0)), 0.0)  # an all-masked row is exactly zero
            den = jnp.sum(e, axis=-1, keepdims=True)
            s = e / jnp.where(den == 0, 1.0, den)
            r1 = h + jnp.einsum("mhk,qhk->qm", c["W_O"][l], jnp.einsum("hqs,shk->qhk", s, v))
            n2 = r1 / jnp.sqrt(jnp.einsum("qm,qm,m->q", r1, r1, c["Inv"]) + c["Eps"])[:, None] * c["G2"][l]
            x = jnp.einsum("dm,qm->qd", c["W_in"][l], n2)
            f = 0.5 * x * (1.0 + jnp.tanh(0.7978845608028654 * (x + 0.044715 * x ** 3)))
            h = r1 + jnp.einsum("md,qd->qm", c["W_out"][l], f)
        return jnp.sum(C * h)

    all_grads: dict[str, dict] = {}
    lines = []
    for stem, kind in GRAD_FIXTURES.items():
        name = f"transformer_{stem}{sfx}"
        fx = by[name]
        sin = {n: lean_array(e) for n, e in fx["inputs"].items()}
        n_pos = sin["X"].shape[0]
        allow = mask_allow(kind, n_pos) if kind else np.tril(np.ones((n_pos, n_pos), dtype=bool))
        C = np.sin(1.0 + np.arange(n_pos * 4)).reshape(n_pos, 4).astype(NDT)
        jin = {n: jnp.asarray(a) for n, a in sin.items()}

        def loss_plan(inp, C=C, fx=fx):
            return jnp.sum(C * rt.run_named(fx["plan"], inp, JDT)["H"][:, :, 2])

        grads = {"eager": jax.grad(loss_plan)(jin), "jit": jax.jit(jax.grad(loss_plan))(jin)}
        g_hand = jax.grad(lambda inp: hand_loss(inp, C, allow))(jin)
        all_grads[stem] = grads["eager"]
        err = {}
        for who, g in grads.items():
            assert sorted(g) == sorted(sin), (name, who, sorted(g))
            assert all(np.all(np.isfinite(np.asarray(v))) and np.asarray(v).dtype == NDT for v in g.values()), (name, who, "gradient not finite")
            for w in stacked:
                gw = np.asarray(g[w])
                assert np.all(gw[2] == 0), (name, "layer-2 weight slice received gradient", who, w)
                assert all(float(np.max(np.abs(gw[l]))) > 1e-3 for l in (0, 1)), (name, "trivial gradient", who, w)
                assert float(np.max(np.abs(gw[0] - gw[1]))) > 1e-2, (name, "layers 0 and 1 have alike gradients", who, w)
            for n in sin:
                e_ref = scaled(g[n], g_hand[n])
                assert e_ref < GRAD_TOL[_DT], (f"gradient pin: {name} vs pure-JAX model", who, n, e_ref)
                err[n] = max(err.get(n, 0.0), e_ref)
        # tolerance self-test: a 1e-3 relative perturbation of a real gradient is rejected
        gq = np.asarray(grads["eager"]["W_Q"])
        assert scaled(gq * NDT(1.001), gq) >= GRAD_TOL[_DT], (name, "gradient tolerance accepts a 1e-3 perturbation: vacuous")
        # (c) directional derivatives against central differences of the numpy model (3 fixed directions, zero on the NaN slices)
        base = {n: a.astype(np.float64) for n, a in sin.items()}
        rng = np.random.default_rng(7)
        fd_err, dots = 0.0, []
        loss_np = lambda inp: float(np.sum(C.astype(np.float64) * np_state(
            canon_heads(inp, np), np_transformer(canon_heads(inp, np), allow=allow))[:, :, 2]))
        for _ in range(3):
            d = {n: rng.standard_normal(a.shape) for n, a in base.items()}
            for w in stacked:
                d[w][2] = 0.0
            eps = 1e-6
            fd = (loss_np({n: base[n] + eps * d[n] for n in base}) - loss_np({n: base[n] - eps * d[n] for n in base})) / (2 * eps)
            for who, g in grads.items():
                dot = float(sum(np.sum(np.asarray(g[n], dtype=np.float64) * d[n]) for n in base))
                assert abs(dot) > 1e-2, (name, "finite-difference direction is trivial", dot)
                fd_err = max(fd_err, abs(fd - dot) / max(1.0, abs(dot)))
            dots.append(dot)
        assert fd_err < GRAD_FD_TOL[_DT], (f"gradient pin: {name} directional derivative vs finite differences of the numpy model", fd_err)
        extra = ""
        if kind:
            # receptive field in the backward pass: a loss on ONE query row; positions outside that row's two-layer reach get
            # EXACTLY zero gradient (the masked entries contribute nothing), positions inside get a real one
            r = GRAD_ROW[kind]
            reach = {p for p in range(n_pos) if r in reachable_rows(allow, p, 2)}
            unreach = sorted(set(range(n_pos)) - reach)
            assert r in reach and unreach and len(reach) > 1, (name, r, sorted(reach), unreach)
            Cr = np.zeros((n_pos, 4), dtype=NDT)
            Cr[r] = np.sin(1.0 + np.arange(4)).astype(NDT)
            row_plan = lambda inp: jnp.sum(Cr * rt.run_named(fx["plan"], inp, JDT)["H"][:, :, 2])
            row_hand = jax.grad(lambda inp: hand_loss(inp, Cr, allow))(jin)
            for who, gr in (("eager", jax.grad(row_plan)(jin)), ("jit", jax.jit(jax.grad(row_plan))(jin))):
                gx = np.asarray(gr["X"])
                assert np.all(gx[unreach] == 0), (name, "gradient reaches a position outside the backward receptive field", who, r, unreach)
                assert all(float(np.max(np.abs(gx[p]))) > 1e-3 for p in sorted(reach)), (name, "no gradient inside the receptive field", who, r, sorted(reach))
                for n in sin:
                    assert scaled(gr[n], row_hand[n]) < GRAD_TOL[_DT], (f"gradient pin: {name} row loss vs pure-JAX model", who, n)
            extra = f"; row-{r} loss: X rows {unreach} exactly zero gradient, rows {sorted(reach)} real"
        lines.append(f"  {name}: vs pure-JAX model max scaled {max(err.values()):.3e} (headroom {GRAD_TOL[_DT] / max(max(err.values()), 1e-300):.1f}x), "
                     f"finite differences {fd_err:.3e} (|dot| {min(abs(x) for x in dots):.2f} to {max(abs(x) for x in dots):.2f}, "
                     f"headroom {GRAD_FD_TOL[_DT] / max(fd_err, 1e-300):.1f}x){extra}")
    # GQA: the three programs differentiate to the same thing
    gf, gs, gm = all_grads["gqa"], all_grads["gqa_split"], all_grads["gqa_mha"]
    n_g = gf["W_K"].shape[1]
    n_h = gm["W_K"].shape[1]
    R = n_h // n_g
    assert gf["W_Q"].shape == (3, n_h) + gf["W_Q"].shape[2:] and gs["W_Q"].shape == (3, n_g, R) + gf["W_Q"].shape[2:], (gf["W_Q"].shape, gs["W_Q"].shape)
    same_bits = {}
    for n in gf:
        assert scaled(np.asarray(gf[n]).reshape(-1), np.asarray(gs[n]).reshape(-1)) < GRAD_TOL[_DT], ("gradient pin: flat vs split heads", n)
        same_bits[n] = bool(np.array_equal(bits(np.asarray(gf[n]).reshape(-1)), bits(np.asarray(gs[n]).reshape(-1))))
        want = gf[n]
        got = gm[n]
        if n in ("W_K", "W_V"):  # chain rule through the replication: the replicas' gradients sum per group
            got = np.asarray(gm[n]).reshape((3, n_g, R) + tuple(gm[n].shape[2:])).sum(axis=2)
        assert scaled(got, want) < GRAD_TOL[_DT], ("gradient pin: flat vs multi-head (replicated K/V summed per group)", n)
    # non-vacuity of the group fold: replicas of one group receive DIFFERENT gradients (so a sum is not a copy) and groups differ
    rep_gap = min(float(np.max(np.abs(np.asarray(gm[w])[:, R * g] - np.asarray(gm[w])[:, R * g + 1]))) for w in ("W_K", "W_V") for g in range(n_g))
    grp_gap = min(float(np.max(np.abs(np.asarray(gf[w])[:, 0] - np.asarray(gf[w])[:, g]))) for w in ("W_K", "W_V") for g in range(1, n_g))
    assert rep_gap > 1e-2 and grp_gap > 1e-2, ("GQA gradient fold is vacuous", rep_gap, grp_gap)
    print(f"gradients of the other scan fixtures ({', '.join(f'transformer_{s}' for s in GRAD_FIXTURES)}; eager and jit, every float input): "
          f"finite, layer-2 weight slices exactly zero, layers 0 and 1 non-trivial and distinct; == autodiff of a pure-JAX model "
          f"(tol {GRAD_TOL[_DT]:.0e}) and directional derivatives == central differences of the float64 numpy model (tol {GRAD_FD_TOL[_DT]:.0e}); "
          f"GQA flat == split heads (bitwise inputs: {sum(same_bits.values())}/{len(same_bits)}) and == multi-head with replicated K/V "
          f"gradients summed per group (replicas of a group differ by {rep_gap:.3f}, groups by {grp_gap:.3f}):")
    for line in lines:
        print(line)


def np_conv(X, W, n_out, stride=1, dilation=1, bias=0, wrap=False):
    """1-D convolution written from the ENGLISH definition (no `np.convolve`, no windowing helpers, nothing shared with the plan):
    `Y[o, d] = sum over taps i and channels c of W[d, i, c] * X[stride * o + dilation * i + bias, c]`, with a zero for an index outside
    `[0, L)` (or, with `wrap`, the index taken modulo L: a circular model, used only as a wrong-model alternative)."""
    f_x, f_w = np.asarray(X, dtype=np.float64), np.asarray(W, dtype=np.float64)
    length, chans = f_x.shape
    n_d, n_k, n_c = f_w.shape
    assert n_c == chans, (f_w.shape, f_x.shape)
    y = np.zeros((n_out, n_d))
    for o in range(n_out):
        for d in range(n_d):
            acc = 0.0
            for i in range(n_k):
                t = stride * o + dilation * i + bias
                if wrap:
                    t %= length
                elif t < 0 or t >= length:
                    continue
                for c in range(chans):
                    acc += f_w[d, i, c] * f_x[t, c]
            y[o, d] = acc
    return y


def np_cnn(inp: dict, dilation2: int = 2, stride2: int = 2, flip: bool = False, bias: bool = True, relu: bool = True,
           pool: float | None = None) -> dict:
    """Float64 model of `conv1d_cnn` from the inputs only: Y1 = valid stride-1 convolution of X with W1 plus B1; A1 = relu; Y2 = convolution of A1
    with W2 (stride 2, dilation 2) plus B2; A2 = relu; Gp = mean over positions (divisor = the extent of Y2's position axis); Zc = Wc . Gp + Bc;
    Pr = softmax(Zc). The keyword arguments build the wrong models the non-vacuity pins compare against (the second layer keeps its output extent)."""
    f = {k: np.asarray(v, dtype=np.float64) for k, v in inp.items()}
    n_o = f["X"].shape[0] - f["W1"].shape[1] + 1
    n_p = (n_o - 1 - 2 * (f["W2"].shape[1] - 1)) // 2 + 1  # the canonical extent of Y2's position axis (stride 2, dilation 2)
    y1 = np_conv(f["X"], f["W1"][:, ::-1, :] if flip else f["W1"], n_o) + (f["B1"] if bias else 0.0)
    a1 = np.maximum(y1, 0.0) if relu else y1
    y2 = np_conv(a1, f["W2"], n_p, stride2, dilation2) + (f["B2"] if bias else 0.0)
    a2 = np.maximum(y2, 0.0) if relu else y2
    gp = a2.sum(axis=0) / (pool if pool is not None else n_p)
    zc = np.einsum("ne,e->n", f["Wc"], gp) + (f["Bc"] if bias else 0.0)
    return {"Y1": y1, "A1": a1, "Y2": y2, "A2": a2, "Gp": gp, "Zc": zc, "Pr": np_softmax_last(zc)}


def np_tcn(inp: dict, wrap: bool = False, centred: bool = False, skip: bool = True, dil1: int = 2, dil2: int = 4) -> dict:
    """Float64 model of `conv1d_causal` (a TCN residual block) from the inputs only: Y1 = causal dilated (dilation `dil1`) convolution of X with
    W1 plus B1 (left zero padding: tap i reads `X[o + dil1 * i - dil1 * (K - 1)]`, a negative index is zero); A1 = relu; Y2 = the same with W2,
    dilation `dil2`, plus B2; A2 = relu; Rs = 1x1 convolution of X with Wr; Out = A2 + Rs. `wrap` pads circularly, `centred` centres the window
    instead of making it causal, `skip=False` drops the residual path (the wrong models of the non-vacuity pins)."""
    f = {k: np.asarray(v, dtype=np.float64) for k, v in inp.items()}
    length, k = f["X"].shape[0], f["W1"].shape[1]
    shift = (lambda d: -(d * (k - 1)) // 2) if centred else (lambda d: -(d * (k - 1)))
    y1 = np_conv(f["X"], f["W1"], length, 1, dil1, shift(dil1), wrap) + f["B1"]
    a1 = np.maximum(y1, 0.0)
    y2 = np_conv(a1, f["W2"], length, 1, dil2, shift(dil2), wrap) + f["B2"]
    a2 = np.maximum(y2, 0.0)
    rs = np_conv(f["X"], f["Wr"][:, None, :], length)
    return {"Y1": y1, "A1": a1, "Y2": y2, "A2": a2, "Rs": rs, "Out": a2 + rs if skip else a2}


def np_vit(inp: dict, no_pos: bool = False, stride: int = 6, permute: bool = False):
    """Float64 model of `vit_patch` from the inputs only: the patch embedding Pe[q, m] = sum over window taps i and channels c of
    Wp[m, i, c] * Img[stride * q + i, c], plus Pos[q, m], is the scan's base state, then the two-layer standard pre-norm model `np_transformer`
    (unchanged) on `X = Pe`. Returns `(Pe, H[q, m, 3])`. `no_pos`, `stride` and `permute` (the window taps reversed) build the wrong models."""
    f = {k: np.asarray(v, dtype=np.float64) for k, v in inp.items()}
    n_q = f["Pos"].shape[0]
    pe = np_conv(f["Img"], f["Wp"][:, ::-1, :] if permute else f["Wp"], n_q, stride) + (0.0 if no_pos else f["Pos"])
    full = dict(f, X=pe)
    return pe, np_state(full, np_transformer(full))


def dict_gap(a: dict, b: dict) -> float:
    """Largest absolute difference over the entries (tensors) the two models share, which must all have equal shapes."""
    assert sorted(a) == sorted(b) and all(a[n].shape == b[n].shape for n in a), (sorted(a), sorted(b))
    return max(float(np.max(np.abs(a[n] - b[n]))) for n in a)


def conv_views(by: dict, name: str) -> dict:
    """The three views of a fixture's exported tensors: Lean's own result, the eager runtime and `jax.jit`."""
    return {"lean": {n: lean_array(e) for n, e in by[name]["expected"].items()},
            "eager": {n: np.asarray(v) for n, v in EAGER[name]["eager"].items()},
            "jit": {n: np.asarray(v) for n, v in EAGER[name]["jit"].items()}}


def print_conv_stats(name: str) -> None:
    print(f"{name}: per-output measured difference vs numpy and vs Lean:")
    print_np_stats(name)
    worst = max(NUM_STATS[(name, n)][0] for fx_, n in NUM_STATS if fx_ == name)
    room = "unbounded (bit-identical to numpy)" if worst == 0.0 else f"{model_tol(name) / worst:.1f}x"
    print(f"  worst scaled difference vs numpy {worst:.3e}: headroom to MODEL_TOL {room} (tol {model_tol(name):.0e})")
    for n in sorted(n for fx_, n in OUT_STATS if fx_ == name):
        rel, ab, ex, tot = OUT_STATS[(name, n)]
        print(f"  {n:8s} max rel {rel:.3e}  max abs {ab:.3e}  bit-identical {ex}/{tot}")


def conv_cnn_pins(by: dict, sfx: str) -> None:
    """Pins of `conv1d_cnn` (a 1-D CNN classifier): a valid stride-1 convolution with bias and relu, then a stride-2 dilation-2 convolution that
    READS AN INTERMEDIATE through an affine slot (`A1[2 * p + 2 * j, d]`), bias, relu, a global mean pool (a sum times the scalar input
    `Ip = 1 / p`), a linear head and a softmax over the classes. The reference is `np_cnn` (explicit loops, from the exported inputs only).
    Value pins on Lean, eager and jit for EVERY exported tensor (the linear intermediates `Y1`, `Y2` included); non-vacuity against wrong
    models (dilation 1, stride 1, flipped kernel, no bias, no relu, a wrong pool divisor); relu clamps some entries and passes others;
    structure (shapes from the inputs, probabilities positive and summing to 1, nine pairwise distinct extents)."""
    name = f"conv1d_cnn{sfx}"
    fx = by[name]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    assert sorted(fin) == ["B1", "B2", "Bc", "Ip", "W1", "W2", "Wc", "X"], sorted(fin)
    kinds = [n.get("kind", "assign") for n in fx["plan"]["nodes"]]
    assert kinds == ["assign", "assign", "pointwise", "assign", "assign", "pointwise", "assign", "assign", "assign", "axiswise"], kinds  # conv, bias, relu, conv, bias, relu, pool, head conv, head bias, softmax
    assert sorted(m for m, _ in fx["plan"]["materialized"]) == ["A1", "A2", "Gp", "Pr", "Y1", "Y2", "Zc"], fx["plan"]["materialized"]
    n_l, n_c = fin["X"].shape
    (n_d, n_k1, c1), (n_e, n_k2, d2), (n_cls, e3) = fin["W1"].shape, fin["W2"].shape, fin["Wc"].shape
    n_o = n_l - n_k1 + 1
    n_p = (n_o - 1 - 2 * (n_k2 - 1)) // 2 + 1
    ext = {"l": n_l, "c": n_c, "i": n_k1, "d": n_d, "o": n_o, "j": n_k2, "e": n_e, "p": n_p, "n": n_cls}
    # nine pairwise distinct extents: no axis-order bug can hide behind equal extents on any weight, intermediate or output
    assert len(set(ext.values())) == len(ext) and (c1, d2, e3) == (n_c, n_d, n_e), ext
    assert fin["B1"].shape == (n_d,) and fin["B2"].shape == (n_e,) and fin["Bc"].shape == (n_cls,), (fin["B1"].shape, fin["B2"].shape, fin["Bc"].shape)
    tol = 1e-6 if _DT == "float32" else 1e-14
    assert fin["Ip"].shape == () and np.isclose(float(fin["Ip"]), 1.0 / n_p, rtol=tol), fin["Ip"]  # the pool scale from the shapes
    want = np_cnn(fin)
    for n, shp in {"Y1": (n_o, n_d), "A1": (n_o, n_d), "Y2": (n_p, n_e), "A2": (n_p, n_e), "Gp": (n_e,), "Zc": (n_cls,), "Pr": (n_cls,)}.items():
        assert want[n].shape == shp, (n, want[n].shape, shp)
    # relu is real: it clamps some entries and passes others (a pass-through or an all-zero relu would be caught here)
    for y, a in (("Y1", "A1"), ("Y2", "A2")):
        assert np.array_equal(want[a], np.maximum(want[y], 0.0)) and np.any(want[y] < 0) and np.any(want[a] > 0) and np.any(want[a] == 0), (name, a)
    wrong = {"second-layer dilation 1": np_cnn(fin, dilation2=1), "second-layer stride 1": np_cnn(fin, stride2=1),
             "kernel flipped": np_cnn(fin, flip=True), "no bias": np_cnn(fin, bias=False), "no relu": np_cnn(fin, relu=False),
             "pool divisor 7": np_cnn(fin, pool=float(n_p - 1))}
    gaps = {what: dict_gap(want, m) for what, m in wrong.items()}
    for what, g in gaps.items():
        assert g > 1e-2, (name, "the CNN pin is indistinguishable from", what, g)
    for who, outs in conv_views(by, name).items():
        assert sorted(outs) == sorted(want), (name, who, sorted(outs))
        assert outs["Y1"].shape == (n_o, n_d) and outs["Y2"].shape == (n_p, n_e), (name, who)
        for n in sorted(want):
            check_np(name, who, n, outs[n], want[n])
        pr = outs["Pr"].astype(np.float64)
        assert np.all(pr > 0) and abs(float(pr.sum()) - 1.0) < HEAD_ROWSUM_TOL[_DT], (name, who, "Pr is not a probability vector", pr.tolist())
    print(f"conv1d_cnn{sfx}: extents l={n_l}, c={n_c}, i={n_k1}, d={n_d}, o={n_o}, j={n_k2}, e={n_e}, p={n_p}, n={n_cls} pairwise distinct; plan = 7 assign, "
          f"2 relu, 1 softmax, exactly Y1, A1, Y2, A2, Gp, Zc, Pr exported; Ip = 1/p from the shapes; every export == numpy explicit-loop model "
          f"(English definition) on Lean, eager and jit; relu clamps {int(np.sum(want['A1'] == 0))}/{want['A1'].size} of A1 and "
          f"{int(np.sum(want['A2'] == 0))}/{want['A2'].size} of A2; Pr positive, sums to 1; numpy differs from "
          f"{', '.join(f'{w} by {g:.3f}' for w, g in gaps.items())}")
    print_conv_stats(name)


def conv_causal_pins(by: dict, sfx: str) -> None:
    """Pins of `conv1d_causal` (a TCN residual block): two dilated CAUSAL convolutions (dilations 2 and 4; left zero padding by a negative index
    bias, output extent = input extent) with a relu after each, a 1x1 convolution on the skip path and the residual add. Reference `np_tcn`
    (explicit loops, zero outside `[0, L)`). Value pins on Lean, eager and jit for every export; non-vacuity (circular padding, a centred window,
    no skip, dilation 1; the skip weights and each bias must matter); CAUSALITY on the eager runtime: perturbing `X[t]` leaves every output
    `o < t` and every output beyond the receptive field `t + 12` BITWISE unchanged (a non-causal model of the same extent fails it), and the
    outputs that move are exactly at the offsets the two dilations reach (`o - t` even, `0 <= o - t <= 12`); the first output row is the
    zero-padded value (a wrapping runtime would read the end of the sequence)."""
    name = f"conv1d_causal{sfx}"
    fx = by[name]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    assert sorted(fin) == ["B1", "B2", "W1", "W2", "Wr", "X"], sorted(fin)
    kinds = [n.get("kind", "assign") for n in fx["plan"]["nodes"]]
    assert kinds == ["assign", "assign", "pointwise", "assign", "assign", "pointwise", "assign", "assign"], kinds  # conv, bias, relu, conv, bias, relu, skip, add
    assert sorted(m for m, _ in fx["plan"]["materialized"]) == ["A1", "A2", "Out", "Rs", "Y1", "Y2"], fx["plan"]["materialized"]
    n_l, n_c = fin["X"].shape
    (n_d, n_k1, c1), (n_e, n_k2, d2), (e3, c3) = fin["W1"].shape, fin["W2"].shape, fin["Wr"].shape
    # l, c, k, d, e pairwise distinct (the two kernel widths are both k = 3: separate axes of separate tensors, the only equal pair)
    assert n_k1 == n_k2 and len({n_l, n_c, n_k1, n_d, n_e}) == 5 and (c1, d2, e3, c3) == (n_c, n_d, n_e, n_c), (n_l, n_c, n_k1, n_d, n_e)
    assert n_l == 17 and n_k1 == 3, (n_l, n_k1)
    reach = 2 * (n_k1 - 1) + 4 * (n_k1 - 1)  # receptive field: dilation 2 then dilation 4, K = 3 each, X[o - 12 .. o]
    assert reach == 12 and n_l > reach + 1, reach
    want = np_tcn(fin)
    wrong = {"circular padding": np_tcn(fin, wrap=True), "centred (non-causal) window": np_tcn(fin, centred=True),
             "no skip path": np_tcn(fin, skip=False), "first-layer dilation 1": np_tcn(fin, dil1=1)}
    gaps = {what: dict_gap(want, m) for what, m in wrong.items()}
    for what, g in gaps.items():
        assert g > 1e-2, (name, "the TCN pin is indistinguishable from", what, g)
    # the 1x1 skip and each bias are not ignorable
    moved = {"Wr": dict_gap(want, np_tcn(dict(fin, Wr=fin["Wr"] + 0.05))), "B1": dict_gap(want, np_tcn(dict(fin, B1=fin["B1"] + 0.05))),
             "B2": dict_gap(want, np_tcn(dict(fin, B2=fin["B2"] + 0.05)))}
    assert min(moved.values()) > 1e-3, (name, "the skip weights or a bias are ignorable", moved)
    # the first row is the zero-padded value: the layer-1 taps at X[-4], X[-2] are zero, only tap 2 reads X[0]
    f64 = {n: a.astype(np.float64) for n, a in fin.items()}
    y1_row0 = f64["B1"] + np.einsum("dc,c->d", f64["W1"][:, 2, :], f64["X"][0])
    assert np.allclose(want["Y1"][0], y1_row0, rtol=1e-12), (want["Y1"][0], y1_row0)
    views = conv_views(by, name)
    for who, outs in views.items():
        assert sorted(outs) == sorted(want), (name, who, sorted(outs))
        for n in sorted(want):
            assert outs[n].shape == (n_l, n_d if n in ("Y1", "A1") else n_e), (name, who, n, outs[n].shape)
            check_np(name, who, n, outs[n], want[n])
        row0 = float(np.max(np.abs(outs["Y1"][0].astype(np.float64) - y1_row0)))
        assert row0 < MODEL_TOL[_DT], (name, who, "the first output row is not the zero-padded value", row0)
    # CAUSALITY on the eager runtime (the pin does not read Lean): perturb X[t]; compare every export bitwise
    plan = fx["plan"]
    inputs = {n: reconstruct(e) for n, e in fx["inputs"].items()}
    base = EAGER[name]["eager"]
    hit, sizes = set(), {}
    # each export's own receptive field: layer 1 reaches back 2 * (K - 1) = 4, the 1x1 skip 0, everything after layer 2 the full 12
    reach_of = {"Y1": 2 * (n_k1 - 1), "A1": 2 * (n_k1 - 1), "Rs": 0, "Y2": reach, "A2": reach, "Out": reach}
    for t in range(n_l):
        x_p = np.array(fin["X"], dtype=NDT)
        x_p[t] += NDT(0.5)
        pert = rt.run_named(plan, dict(inputs, X=jnp.asarray(x_p)), JDT)
        for n in sorted(want):
            b, p = np.asarray(base[n]), np.asarray(pert[n])
            assert b.dtype == p.dtype == NDT and b.shape == p.shape, (name, n)
            for o in range(n_l):
                same = np.array_equal(bits(b[o]), bits(p[o]))
                if o < t or o > t + reach_of[n] or (o - t) % 2 == 1:
                    assert same, (f"causality: {n}[{o}] changed under a perturbation of X[{t}]", o - t)
                elif not same:
                    hit.add((n, o - t))
                    sizes[(n, o - t)] = max(sizes.get((n, o - t), 0.0), float(np.max(np.abs(b[o].astype(np.float64) - p[o].astype(np.float64)))))
        assert (("Out", 0)) in hit and ("Rs", 0) in hit, (name, "the skip path does not respond to its own position", t)
    # every even offset 0, 2, ..., 12 of the receptive field is reached by SOME perturbation in the output (a smaller or a dilation-1 field would not)
    for off in range(0, reach + 1, 2):
        assert ("Out", off) in hit and sizes[("Out", off)] > 1e-3, (name, "output offset never moves", off)
    print(f"conv1d_causal{sfx}: extents l={n_l}, c={n_c}, k={n_k1} (both layers), d={n_d}, e={n_e}; plan = 6 assign, 2 relu, exactly Y1, A1, Y2, A2, Rs, Out "
          f"exported; every export == numpy zero-padded explicit-loop model (English definition) on Lean, eager and jit; first row == zero-padded "
          f"value; numpy differs from {', '.join(f'{w} by {g:.3f}' for w, g in gaps.items())}; Wr/B1/B2 perturbed by 0.05 move Out by "
          f"{min(moved.values()):.3f} to {max(moved.values()):.3f}; CAUSALITY on the eager runtime for all {n_l} positions: perturbing X[t] leaves "
          f"every export row o < t, o > t + {reach} and (o - t) odd BITWISE unchanged, Out responds at every even offset 0..{reach} "
          f"(smallest max response {min(sizes[('Out', o)] for o in range(0, reach + 1, 2)):.3e})")
    print_conv_stats(name)


def vit_patch_pins(by: dict, sfx: str) -> None:
    """Pins of `vit_patch`: a patch embedding (windows of width 6, stride 6, plus a positional embedding) computed BEFORE the layer scan and used as
    its base state. Reference `np_vit`: the explicit-loop patch embedding feeding the unchanged `np_transformer`. Value pins on Lean, eager and jit
    (`Pe`, `H`); non-vacuity (no positional embedding, overlapping patches, a permuted window); PATCH LOCALITY on the eager runtime (perturbing
    `Img[u]` changes only patch `u // 6` of `Pe`, every other row BITWISE unchanged); plan shape (one pre-scan statement, ONE scan record with 2
    steps, exactly `Pe` and `H` exported); every other input bitwise the mask fixtures'."""
    name = f"vit_patch{sfx}"
    fx = by[name]
    ref = {n: lean_array(e) for n, e in by[f"transformer_window{sfx}"]["inputs"].items()}  # the mask fixtures' inputs
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    new_inputs = {"Img", "Wp", "Pos"}
    assert sorted(fin) == sorted((set(ref) - {"X"}) | new_inputs), (sorted(fin), sorted(ref))
    for n in ref:
        if n != "X":
            assert np.array_equal(bits(fin[n]), bits(ref[n])), (name, "input differs from the mask fixtures'", n)
    nodes = fx["plan"]["nodes"]
    scans = [n for n in nodes if n.get("kind") == "scan"]
    assert [n.get("kind", "assign") for n in nodes] == ["assign", "scan"] and scans[0]["step_count"] == 2, [n.get("kind", "assign") for n in nodes]
    assert sorted(m for m, _ in fx["plan"]["materialized"]) == ["H", "Pe"], fx["plan"]["materialized"]
    n_l, n_c = fin["Img"].shape
    n_m, n_w, c1 = fin["Wp"].shape
    n_q = fin["Pos"].shape[0]
    assert fin["Pos"].shape == (n_q, n_m) and c1 == n_c and n_w == 6 and n_l == n_w * n_q and n_q == fin["Eps"].shape[0], (fin["Pos"].shape, fin["Wp"].shape, n_l, n_q)
    assert len({n_l, n_c, n_w, n_q, n_m}) == 5, (n_l, n_c, n_w, n_q, n_m)  # l, c, window, q, m pairwise distinct
    for w in ("W_Q", "W_K", "W_V", "W_O", "W_in", "W_out", "G1", "G2"):  # the standard NaN layer-2 stacks
        a = fin[w]
        assert a.shape[0] == 3 and np.all(np.isnan(a[2])) and np.all(np.isfinite(a[:2])) and not np.array_equal(a[0], a[1]), (name, w)
    pe_want, h_want = np_vit(fin)
    assert pe_want.shape == (n_q, n_m) and h_want.shape == (n_q, n_m, 3), (pe_want.shape, h_want.shape)
    gaps = {"no positional embedding": float(np.max(np.abs(h_want - np_vit(fin, no_pos=True)[1]))),
            "overlapping patches (stride 3)": float(np.max(np.abs(h_want - np_vit(fin, stride=3)[1]))),
            "permuted window": float(np.max(np.abs(h_want - np_vit(fin, permute=True)[1])))}
    pe_gaps = {"no positional embedding": float(np.max(np.abs(pe_want - np_vit(fin, no_pos=True)[0]))),
               "overlapping patches (stride 3)": float(np.max(np.abs(pe_want - np_vit(fin, stride=3)[0]))),
               "permuted window": float(np.max(np.abs(pe_want - np_vit(fin, permute=True)[0])))}
    for what in gaps:
        assert gaps[what] > 1e-2 and pe_gaps[what] > 1e-2, (name, "the ViT pin is indistinguishable from", what, gaps[what], pe_gaps[what])
    for who, outs in conv_views(by, name).items():
        assert sorted(outs) == ["H", "Pe"] and np.all(np.isfinite(outs["H"])), (name, who, sorted(outs))
        assert outs["Pe"].shape == (n_q, n_m) and outs["H"].shape == (n_q, n_m, 3), (name, who)
        check_np(name, who, "Pe", outs["Pe"], pe_want)
        check_np(name, who, "H", outs["H"], h_want)
    # PATCH LOCALITY on the eager runtime: perturb Img[u]; only patch u // window of Pe changes, the other rows are bitwise unchanged
    inputs = {n: reconstruct(e) for n, e in fx["inputs"].items()}
    base = np.asarray(EAGER[name]["eager"]["Pe"])
    moves = []
    for u in range(n_l):
        img = np.array(fin["Img"], dtype=NDT)
        img[u] += NDT(0.5)
        p = np.asarray(rt.run_named(fx["plan"], dict(inputs, Img=jnp.asarray(img)), JDT)["Pe"])
        assert p.dtype == NDT and p.shape == base.shape
        for q in range(n_q):
            same = np.array_equal(bits(base[q]), bits(p[q]))
            if q != u // n_w:
                assert same, (f"patch locality: Pe[{q}] changed under a perturbation of Img[{u}]", u // n_w)
            else:
                assert not same, (name, "the patch does not respond to its own position", u, q)
                moves.append(float(np.max(np.abs(base[q].astype(np.float64) - p[q].astype(np.float64)))))
    assert min(moves) > 1e-3, (name, "a patch responds only weakly to a position", min(moves))
    print(f"vit_patch{sfx}: extents l={n_l}, c={n_c}, window={n_w}, q={n_q}, m={n_m} pairwise distinct; plan = 1 pre-scan statement then ONE scan record "
          f"with 2 steps, exactly Pe and H exported; inputs bitwise the mask fixtures' except Img, Wp, Pos (X replaced); layer-2 slices NaN in all 8 stacks; "
          f"Pe and H layers 0, 1, 2 == numpy explicit-loop patch embedding feeding np_transformer on Lean, eager and jit; numpy H differs from "
          f"{', '.join(f'{w} by {g:.3f}' for w, g in gaps.items())} (Pe by {', '.join(f'{g:.3f}' for g in pe_gaps.values())}); PATCH LOCALITY for all "
          f"{n_l} positions: perturbing Img[u] changes only Pe row u // {n_w} (by {min(moves):.3f} to {max(moves):.3f}), every other row bitwise unchanged")
    print_conv_stats(name)


def conv_grad_pins(by: dict, sfx: str) -> None:
    """Gradient pins of the three convolution fixtures: `jax.grad` of `L = sum(C * out)` through the emitted plan over EVERY float input (eager and
    jit) for the CNN (`out` = the logits `Zc`, not the softmax: a softmax loss is nearly degenerate), the TCN (`Out`) and the ViT (`H[:, :, 2]`),
    against (b) the autodiff of a pure-JAX model written from the definition WITHOUT the plan or the scan (`jax.lax.conv_general_dilated` for every
    strided, dilated or causally padded layer: nothing shared with the plan's gather) and (c) central finite differences of the float64 numpy models
    (explicit loops) along random directions. TCN: a loss on outputs `0 .. t` has EXACTLY zero gradient on `X` rows `> t` and a real one on every
    row `<= t`. ViT: layer-2 weight slices exactly zero, `Img` gradient real at every position, `Wp` and `Pos` real."""

    def scaled(a, b):
        a, b = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
        return float(np.max(np.abs(a - b) / np.maximum(1.0, np.abs(b))))

    def lax_conv(x, w, stride=1, dilation=1, pad=(0, 0)):
        """x[L, C], w[D, K, C] -> y[n_out, D]: cross-correlation (no flip) with explicit (left, right) zero padding."""
        y = jax.lax.conv_general_dilated(x.T[None], jnp.transpose(w, (0, 2, 1)), (stride,), [pad], rhs_dilation=(dilation,),
                                         dimension_numbers=("NCH", "OIH", "NCH"))
        return y[0].T

    def cnn_hand(i):
        a1 = jnp.maximum(lax_conv(i["X"], i["W1"]) + i["B1"], 0.0)
        a2 = jnp.maximum(lax_conv(a1, i["W2"], 2, 2) + i["B2"], 0.0)
        return i["Wc"] @ (i["Ip"] * jnp.sum(a2, axis=0)) + i["Bc"]

    def tcn_hand(i):
        k = i["W1"].shape[1]
        a1 = jnp.maximum(lax_conv(i["X"], i["W1"], 1, 2, (2 * (k - 1), 0)) + i["B1"], 0.0)
        a2 = jnp.maximum(lax_conv(a1, i["W2"], 1, 4, (4 * (k - 1), 0)) + i["B2"], 0.0)
        return a2 + i["X"] @ i["Wr"].T

    def vit_hand(i):
        h = lax_conv(i["Img"], i["Wp"], 6) + i["Pos"]
        tril = jnp.tril(jnp.ones((h.shape[0], h.shape[0]), dtype=bool))
        rms = lambda x: x / jnp.sqrt(jnp.einsum("qm,qm,m->q", x, x, i["Inv"]) + i["Eps"])[:, None]
        for l in range(2):
            n1 = rms(h) * i["G1"][l]
            q = jnp.einsum("hkm,qm->qhk", i["W_Q"][l], n1)
            k = jnp.einsum("hkm,sm->shk", i["W_K"][l], n1)
            v = jnp.einsum("hkm,sm->shk", i["W_V"][l], n1)
            s = jax.nn.softmax(jnp.where(tril[None], jnp.einsum("qhk,shk->hqs", q, k) * i["Sc"], -jnp.inf), axis=-1)
            r1 = h + jnp.einsum("mhk,qhk->qm", i["W_O"][l], jnp.einsum("hqs,shk->qhk", s, v))
            x = jnp.einsum("dm,qm->qd", i["W_in"][l], rms(r1) * i["G2"][l])
            f = 0.5 * x * (1.0 + jnp.tanh(0.7978845608028654 * (x + 0.044715 * x ** 3)))
            h = r1 + jnp.einsum("md,qd->qm", i["W_out"][l], f)
        return h

    stacks = ("W_Q", "W_K", "W_V", "W_O", "W_in", "W_out", "G1", "G2")
    # name -> (plan output, hand model, loss cotangent shape, numpy model of the SAME scalar output, stacked weights)
    specs = {
        f"conv1d_cnn{sfx}": ("Zc", cnn_hand, (7,), lambda i: np_cnn(i)["Zc"], ()),  # np_cnn pools by the shape-derived 1 / p, not by `Ip`
        f"conv1d_causal{sfx}": ("Out", tcn_hand, (17, 6), lambda i: np_tcn(i)["Out"], ()),
        f"vit_patch{sfx}": ("H", lambda i: vit_hand(i), (5, 4), lambda i: np_vit(i)[1][:, :, 2], stacks),
    }
    lines = []
    for name, (out, hand, c_shape, np_model, stacked) in specs.items():
        fx = by[name]
        sin = {n: lean_array(e) for n, e in fx["inputs"].items()}
        C = np.sin(1.0 + np.arange(int(np.prod(c_shape)))).reshape(c_shape).astype(NDT)
        jin = {n: jnp.asarray(a) for n, a in sin.items()}
        take = (lambda o: o[:, :, 2]) if out == "H" else (lambda o: o)

        def loss_plan(inp, C=C, fx=fx, out=out, take=take):
            return jnp.sum(C * take(rt.run_named(fx["plan"], inp, JDT)[out]))

        def loss_hand(inp, C=C, hand=hand):
            return jnp.sum(C * hand(inp))

        grads = {"eager": jax.grad(loss_plan)(jin), "jit": jax.jit(jax.grad(loss_plan))(jin)}
        g_hand = jax.grad(loss_hand)(jin)
        err = {}
        for who, g in grads.items():
            assert sorted(g) == sorted(sin), (name, who, sorted(g))
            assert all(np.all(np.isfinite(np.asarray(v))) and np.asarray(v).dtype == NDT for v in g.values()), (name, who, "gradient not finite")
            for n, v in g.items():
                if n in stacked:
                    gw = np.asarray(v)
                    assert np.all(gw[2] == 0), (name, "layer-2 weight slice received gradient", who, n)
                    assert all(float(np.max(np.abs(gw[l]))) > 1e-3 for l in (0, 1)), (name, "trivial gradient", who, n)
                else:
                    assert float(np.max(np.abs(np.asarray(v)))) > 1e-3, (name, "trivial gradient", who, n)
                e_ref = scaled(v, g_hand[n])
                assert e_ref < GRAD_TOL[_DT], (f"gradient pin: {name} vs pure-JAX lax.conv model", who, n, e_ref)
                err[n] = max(err.get(n, 0.0), e_ref)
        gx = np.array(grads["eager"]["X" if "Img" not in sin else "Img"])
        gp = gx.copy()
        gp.flat[int(np.argmax(np.abs(gx)))] += NDT(1e-3)  # these gradients are O(0.1), so the test is an ABSOLUTE 1e-3 perturbation
        assert scaled(gp, gx) >= GRAD_TOL[_DT], (name, "gradient tolerance accepts a 1e-3 perturbation: vacuous")
        extra = ""
        if name.startswith("vit_patch"):  # every image position reaches the loss through its patch
            for who, g in grads.items():
                assert np.all(np.max(np.abs(np.asarray(g["Img"])), axis=1) > 0), (name, who, "an Img position has no gradient")
            extra = f"; Img gradient nonzero at all {sin['Img'].shape[0]} positions"
        if name.startswith("conv1d_causal"):  # a loss on outputs 0 .. t: X rows > t get EXACTLY zero gradient, every row <= t a real one
            t, n_l = 8, sin["X"].shape[0]
            c_t = jnp.asarray(C * (np.arange(n_l)[:, None] <= t).astype(NDT))
            rows = {}
            for who, fn in (("eager", lambda i: jnp.sum(c_t * rt.run_named(fx["plan"], i, JDT)["Out"])),
                            ("jit", jax.jit(lambda i: jnp.sum(c_t * rt.run_named(fx["plan"], i, JDT)["Out"])))):
                gxt = np.asarray(jax.grad(fn)(jin)["X"])
                assert np.all(gxt[t + 1:] == 0), (name, who, "X rows after the last loss row received gradient")
                assert np.all(np.max(np.abs(gxt[:t + 1]), axis=1) > 1e-3), (name, who, "an X row up to t has no real gradient", gxt.tolist())
                rows[who] = float(np.min(np.max(np.abs(gxt[:t + 1]), axis=1)))
            g_h = np.asarray(jax.grad(lambda i: jnp.sum(c_t * hand(i)))(jin)["X"])
            assert scaled(gxt, g_h) < GRAD_TOL[_DT] and np.all(g_h[t + 1:] == 0), (name, "causal-prefix gradient differs from the pure-JAX model")
            extra = (f"; loss on outputs 0..{t}: X rows {t + 1}..{n_l - 1} EXACTLY zero gradient (eager and jit and the pure-JAX model), "
                     f"every row 0..{t} real (smallest row max {min(rows.values()):.3f})")
        # (c) directional derivatives against central differences of the float64 numpy model (3 fixed directions over every input)
        base = {n: a.astype(np.float64) for n, a in sin.items()}
        rng = np.random.default_rng(7)
        loss_np = lambda inp, C=C, np_model=np_model: float(np.sum(C.astype(np.float64) * np_model(inp)))
        fd_err, dots = 0.0, []
        for _ in range(3):
            d = {n: rng.standard_normal(a.shape) for n, a in base.items()}
            for w in stacked:
                d[w][2] = 0.0
            if "Ip" in d:  # the numpy model reads no `Ip` (it divides by the shape-derived p): its gradient is pinned against the pure-JAX model only
                d["Ip"] = np.zeros_like(d["Ip"])
            eps = 1e-6
            fd = (loss_np({n: base[n] + eps * d[n] for n in base}) - loss_np({n: base[n] - eps * d[n] for n in base})) / (2 * eps)
            for who, g in grads.items():
                dot = float(sum(np.sum(np.asarray(g[n], dtype=np.float64) * d[n]) for n in base))
                assert abs(dot) > 1e-3, (name, "finite-difference direction is trivial", dot)
                fd_err = max(fd_err, abs(fd - dot) / max(1.0, abs(dot)))
            dots.append(dot)
        assert fd_err < GRAD_FD_TOL[_DT], (f"gradient pin: {name} directional derivative vs finite differences of the numpy model", fd_err)
        lines.append(f"  {name}: all {len(sin)} float inputs, eager and jit, finite and non-trivial; vs pure-JAX lax.conv model max scaled "
                     f"{max(err.values()):.3e} (headroom {GRAD_TOL[_DT] / max(max(err.values()), 1e-300):.1f}x); directional derivatives vs central "
                     f"differences of the numpy model (|dot| {min(abs(x) for x in dots):.2f} to {max(abs(x) for x in dots):.2f}) max scaled {fd_err:.3e} "
                     f"(headroom {GRAD_FD_TOL[_DT] / max(fd_err, 1e-300):.1f}x){extra}")
    print(f"gradients of the convolution fixtures (CNN logits, TCN output, ViT H[:, :, 2]; every float input, tol {GRAD_TOL[_DT]:.0e} vs pure-JAX "
          f"lax.conv models, {GRAD_FD_TOL[_DT]:.0e} vs finite differences):")
    for line in lines:
        print(line)


# Node kinds of the U-Net fixtures in plan order (observed; scatters are their own node kind). add: Y1 conv, Y1 bias, E1 relu, P (max pool),
# Y2 conv, Y2 bias, E2 relu, Up (scatter), Sk (skip add), Y3 conv, Y3 bias, E3 relu, Out. cat: Y1 conv, Y1 bias, E1 relu, P (mean pool), Y2 conv, Y2 bias, E2 relu, Q (one assign), Up (scatter, scatter, finalising assign),
# Cat (scatter, scatter, finalising assign), Y3 conv, Y3 bias, E3 relu, Out.
UNET_KINDS = {
    "unet1d_add": ["assign", "assign", "pointwise", "assign", "assign", "assign", "pointwise", "scatter", "assign", "assign", "assign", "pointwise", "assign"],
    "unet1d_cat": ["assign", "assign", "pointwise", "assign", "assign", "assign", "pointwise", "assign", "scatter", "scatter", "assign", "scatter",
                   "scatter", "assign", "assign", "assign", "pointwise", "assign"],
}


def np_unet(inp: dict, cat: bool = False, pool: str | None = None, up: str | None = None, skip: bool = True, swap_cat: bool = False,
            bias: bool = True, flip_up: bool = False, relu1: bool = True) -> dict:
    """Float64 model of `unet1d_add` (`cat=False`: max pool, transposed-convolution upsample, sum skip) and `unet1d_cat` (`cat=True`: mean pool by the
    scalar input `Hf`, nearest-neighbour upsample of a 1x1 convolution, channel-concatenated skip) from the inputs only, written from the ENGLISH
    definition (`np_conv` loops; the pool pairs are `E1[2p]`, `E1[2p + 1]`; the upsample puts `E2[p]`'s image at rows `2p`, `2p + 1`).
    Every convolution is causal: tap `i` of output `o` reads input row `o + i - pad` (zero outside), pads 2 / 3 / 2 for the encoder, the bottleneck
    and the decoder. The keyword arguments build WRONG models for the non-vacuity pins: `pool` ("mean" / "max" / "first") overrides the pool,
    `up` ("one-phase" / "shifted" / "odd-at-even") the nearest-neighbour upsample, `skip=False` drops the encoder path, `swap_cat` orders the concatenation
    upsample-first, `bias=False` drops every bias, `flip_up` reverses the transposed-convolution taps, `relu1=False` removes the encoder relu."""
    f = {n: np.asarray(a, dtype=np.float64) for n, a in inp.items()}
    b = (lambda n: f[n]) if bias else (lambda n: np.zeros_like(f[n]))
    relu = lambda a: np.maximum(a, 0.0)
    n_o, n_p = f["X"].shape[0], f["X"].shape[0] // 2
    y1 = np_conv(f["X"], f["W1"], n_o, bias=-2) + b("B1")
    e1 = relu(y1) if relu1 else y1
    pairs = e1.reshape(n_p, 2, -1)  # pairs[p, k] = E1[2 * p + k]
    kind = pool or ("mean" if cat else "max")
    p_ = {"max": pairs.max(axis=1), "mean": pairs.sum(axis=1) * (f["Hf"] if cat else 0.5), "first": pairs[:, 0]}[kind]
    y2 = np_conv(p_, f["W2"], n_p, bias=-3) + b("B2")
    e2 = relu(y2)
    out = {"Y1": y1, "E1": e1, "P": p_, "Y2": y2, "E2": e2}
    if cat:
        q = e2 @ f["Wn"].T + b("Bn")
        upm = np.zeros((n_o, q.shape[1]))
        if up == "one-phase":
            upm[1::2] = q
        elif up == "shifted":  # row 2p + 1 and 2p + 2 instead of 2p and 2p + 1
            upm[1::2] = q
            upm[2::2] = q[:-1]
        elif up == "odd-at-even":  # the k = 1 phase written to row 2p instead of 2p + 1: under the sum fold rows 2p get Q[p] twice, rows 2p + 1 stay empty
            upm[0::2] = 2.0 * q
        else:
            upm[0::2], upm[1::2] = q, q
        skip_in = e1 if skip else np.zeros_like(e1)
        catm = np.concatenate([upm, skip_in] if swap_cat else [skip_in, upm], axis=1)
        y3 = np_conv(catm, f["W3"], n_o, bias=-2) + b("B3")
        out.update(Q=q, Up=upm, Cat=catm)
    else:
        wt = f["Wt"][:, ::-1, :] if flip_up else f["Wt"]
        upm = np.einsum("dkf,pf->pkd", wt, e2).reshape(n_o, -1)  # Up[2p + k, d] = sum_f Wt[d, k, f] E2[p, f]
        sk = (e1 if skip else 0.0) + upm
        y3 = np_conv(sk, f["W3"], n_o, bias=-2) + b("B3")
        out.update(Up=upm, Sk=sk)
    e3 = relu(y3)
    out.update(Y3=y3, E3=e3, Out=e3 @ f["Wo"].T + b("Bo"))
    return out


def unet_pins(by: dict, sfx: str) -> None:
    """Pins of the two 1-D U-Net fixtures (`unet1d_add`, `unet1d_cat`; see the Lean comment for the programs). Reference `np_unet` (explicit loops,
    from the exported inputs only). Value pins on Lean, eager and jit for EVERY export; structure (input names, node kinds, exports, per-tensor
    pairwise distinct extents, `Hf = 1 / 2`); non-vacuity against wrong models (each pool, each upsample variant, no skip, swapped concatenation,
    no bias, reversed transposed-convolution taps, no encoder relu); the pool picks BOTH phases of the pair; the upsample and the concatenation are
    pure placements (nearest-neighbour rows equal, `Cat` = `E1` beside `Up` bitwise); LOCALITY on the eager runtime: perturbing `X[t]` moves exactly
    the rows of each export that the numpy model moves, and the U-Net is NOT causal (the pool pairs a row with its successor)."""
    cases = {
        "unet1d_add": (False, ["B1", "B2", "B3", "Bo", "W1", "W2", "W3", "Wo", "Wt", "X"],
                       ["Y1", "E1", "P", "Y2", "E2", "Up", "Sk", "Y3", "E3", "Out"]),
        "unet1d_cat": (True, ["B1", "B2", "B3", "Bn", "Bo", "Hf", "W1", "W2", "W3", "Wn", "Wo", "X"],
                       ["Y1", "E1", "P", "Y2", "E2", "Q", "Up", "Cat", "Y3", "E3", "Out"]),
    }
    for stem, (cat, in_names, out_names) in cases.items():
        name = f"{stem}{sfx}"
        fx = by[name]
        fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
        assert sorted(fin) == in_names, (name, sorted(fin))
        assert sorted(m for m, _ in fx["plan"]["materialized"]) == sorted(out_names), (name, fx["plan"]["materialized"])
        kinds = [n.get("kind", "assign") for n in fx["plan"]["nodes"]]
        assert kinds == UNET_KINDS[stem], (name, kinds)
        n_l, n_c = fin["X"].shape
        (n_d, n_i, c1), (n_f, n_j, d2) = fin["W1"].shape, fin["W2"].shape
        n_g, n_t, z3 = fin["W3"].shape
        n_p, n_k = n_l // 2, 2
        assert (n_l, n_c, n_i, n_j, n_d, n_f, n_g, n_t) == (16, 4, 3, 4, 5, 6, 7, 3) and (c1, d2) == (n_c, n_d), (name, fin["W1"].shape)
        # no two axes of one tensor share an extent (the decoder taps l and the encoder taps i are separate axes of separate tensors)
        for n, shp in {k_: v.shape for k_, v in fin.items() if k_.startswith("W") or k_ == "X"}.items():
            assert len(set(shp)) == len(shp), (name, n, shp)
        assert fin["Wo"].shape == (n_c, n_g) and fin["B1"].shape == (n_d,) and fin["B2"].shape == (n_f,) and fin["B3"].shape == (n_g,), name
        assert fin["Bo"].shape == (n_c,), name
        if cat:
            assert z3 == 2 * n_d and fin["Wn"].shape == (n_d, n_f) and fin["Bn"].shape == (n_d,), (name, z3)
            assert fin["Hf"].shape == () and float(fin["Hf"]) == 1.0 / n_k, (name, fin["Hf"])  # the pool scale from the window
        else:
            assert z3 == n_d and fin["Wt"].shape == (n_d, n_k, n_f), (name, z3, fin["Wt"].shape)
        want = np_unet(fin, cat=cat)
        assert sorted(want) == sorted(out_names), (name, sorted(want))
        shapes = {"Y1": (n_l, n_d), "E1": (n_l, n_d), "P": (n_p, n_d), "Y2": (n_p, n_f), "E2": (n_p, n_f), "Up": (n_l, n_d), "Sk": (n_l, n_d),
                  "Q": (n_p, n_d), "Cat": (n_l, 2 * n_d), "Y3": (n_l, n_g), "E3": (n_l, n_g), "Out": (n_l, n_c)}
        for n in out_names:
            assert want[n].shape == shapes[n], (name, n, want[n].shape)
        # every relu is real: it clamps some entries and passes others
        for y, a in (("Y1", "E1"), ("Y2", "E2"), ("Y3", "E3")):
            assert np.array_equal(want[a], np.maximum(want[y], 0.0)) and np.any(want[y] < 0) and np.any(want[a] > 0) and np.any(want[a] == 0), (name, a)
        # the pool is real: both phases of a pair win somewhere (max pool); the pooled map is not the first or the second row alone
        pairs = want["E1"].reshape(n_p, 2, n_d)
        first, second = int(np.sum(pairs[:, 0] > pairs[:, 1])), int(np.sum(pairs[:, 1] > pairs[:, 0]))
        assert first > 0 and second > 0, (name, "one phase of the pool never wins", first, second)
        wrong = {"no skip path": np_unet(fin, cat=cat, skip=False), "no bias": np_unet(fin, cat=cat, bias=False),
                 "no encoder relu": np_unet(fin, cat=cat, relu1=False), "pool = first row of each pair": np_unet(fin, cat=cat, pool="first")}
        if cat:
            wrong.update({"max pool": np_unet(fin, cat=True, pool="max"), "upsample at odd rows only": np_unet(fin, cat=True, up="one-phase"),
                          "upsample shifted by one row": np_unet(fin, cat=True, up="shifted"), "concatenation order swapped": np_unet(fin, cat=True, swap_cat=True)})
        else:
            wrong.update({"mean pool": np_unet(fin, pool="mean"), "transposed-convolution taps reversed": np_unet(fin, flip_up=True)})
        gaps = {what: dict_gap(want, m) for what, m in wrong.items()}
        for what, g in gaps.items():
            assert g > 1e-2, (name, "the U-Net pin is indistinguishable from", what, g)
        views = conv_views(by, name)
        for who, outs in views.items():
            assert sorted(outs) == sorted(want), (name, who, sorted(outs))
            for n in sorted(want):
                check_np(name, who, n, outs[n], want[n])
            # placement is exact: the pool-free paths copy values bit for bit
            if cat:
                assert np.array_equal(bits(outs["Cat"][:, :n_d]), bits(outs["E1"])) and np.array_equal(bits(outs["Cat"][:, n_d:]), bits(outs["Up"])), (name, who, "Cat is not E1 beside Up")
                assert np.array_equal(bits(outs["Up"][0::2]), bits(outs["Up"][1::2])) and np.array_equal(bits(outs["Up"][0::2]), bits(outs["Q"])), (name, who, "nearest-neighbour rows differ")
            else:
                assert np.array_equal(bits(outs["P"]), bits(np.maximum(outs["E1"][0::2], outs["E1"][1::2]))), (name, who, "P is not the max of each pair (bitwise)")
        # LOCALITY on the eager runtime: perturb X[t]; each export's moved rows == the numpy model's moved rows
        inputs = {n: reconstruct(e) for n, e in fx["inputs"].items()}
        base, moved_offsets, backward = EAGER[name]["eager"], set(), 0
        for t in range(n_l):
            x_p = np.array(fin["X"], dtype=NDT)
            x_p[t] += NDT(0.5)
            pert = rt.run_named(fx["plan"], dict(inputs, X=jnp.asarray(x_p)), JDT)
            want_p = np_unet(dict(fin, X=x_p), cat=cat)
            for n in out_names:
                b, p = np.asarray(base[n]), np.asarray(pert[n])
                got_rows = {o for o in range(b.shape[0]) if not np.array_equal(bits(b[o]), bits(p[o]))}
                ref_rows = {o for o in range(b.shape[0]) if np.max(np.abs(want_p[n][o] - want[n][o])) > 1e-6}
                # the numpy model is float64 from float32 inputs in the binary32 run: compare only rows clearly moved by the numpy model
                assert ref_rows <= got_rows, (name, n, f"X[{t}]: numpy moves rows the runtime leaves bitwise unchanged", sorted(ref_rows - got_rows))
                assert got_rows <= {o for o in range(b.shape[0]) if np.max(np.abs(want_p[n][o] - want[n][o])) > 0.0}, (name, n, t, "runtime moves rows the model does not")
                if n == "Out":
                    moved_offsets |= {o - t for o in got_rows}
                    backward += int(any(o < t for o in got_rows))
        assert min(moved_offsets) < 0 and max(moved_offsets) >= 6, (name, sorted(moved_offsets))  # not causal; the two-level reach is real
        print(f"{name}: extents o={n_l}, c={n_c}, i={n_i}, j={n_j}, l={n_t}, d={n_d}, f={n_f}, g={n_g}, p={n_p}, k={n_k}"
              f"{', z=' + str(z3) if cat else ''}; no two axes of one tensor share an extent; plan = {UNET_KINDS[stem].count('assign')} assign, "
              f"{UNET_KINDS[stem].count('scatter')} scatter, {UNET_KINDS[stem].count('pointwise')} relu, exactly {', '.join(out_names)} exported; every export == numpy explicit-loop model on Lean, "
              f"eager and jit; relus clamp some and pass some; the pool pair is won by its first row {first}x and its second {second}x; "
              f"{'Cat = E1 beside Up and nearest-neighbour rows equal Q, all bitwise' if cat else 'P = max of each pair bitwise'}; numpy differs from "
              f"{', '.join(f'{w} by {g:.3f}' for w, g in gaps.items())}; LOCALITY for all {n_l} positions: moved export rows match the numpy model; "
              f"Out is non-causal (X[t] reaches a row before t for {backward}/{n_l} positions; offsets {min(moved_offsets)}..{max(moved_offsets)})")
        print_conv_stats(name)


def lax_conv_1d(x, w, pad_left, n_out):
    """Pure-JAX causal cross-correlation `y[o, d] = sum x[o + i - pad_left, c] w[d, i, c]` (zero outside) with `n_out` rows: `jax.lax.conv_general_dilated`
    with explicit zero padding, nothing shared with the plan's gather."""
    pad_right = n_out - x.shape[0] - pad_left + w.shape[1] - 1
    y = jax.lax.conv_general_dilated(x.T[None], jnp.transpose(w, (0, 2, 1)), (1,), [(pad_left, pad_right)], dimension_numbers=("NCH", "OIH", "NCH"))
    return y[0].T


def unet_hand(i: dict, cat: bool):
    """Pure-JAX model of the U-Net fixtures (autodiff reference for the gradient pins): `lax.conv_general_dilated` convolutions, reshape-based pool and
    upsample, no plan and no scatter."""
    relu = lambda a: jnp.maximum(a, 0.0)
    n_o, n_p = i["X"].shape[0], i["X"].shape[0] // 2
    a1 = relu(lax_conv_1d(i["X"], i["W1"], 2, n_o) + i["B1"])
    pairs = a1.reshape(n_p, 2, -1)
    p = i["Hf"] * pairs.sum(axis=1) if cat else pairs.max(axis=1)
    a2 = relu(lax_conv_1d(p, i["W2"], 3, n_p) + i["B2"])
    if cat:
        up = jnp.repeat(a2 @ i["Wn"].T + i["Bn"], 2, axis=0)
        dec_in = jnp.concatenate([a1, up], axis=1)
    else:
        up = jnp.einsum("dkf,pf->pkd", i["Wt"], a2).reshape(n_o, -1)
        dec_in = a1 + up
    a3 = relu(lax_conv_1d(dec_in, i["W3"], 2, n_o) + i["B3"])
    return a3 @ i["Wo"].T + i["Bo"]


def unet_grad_pins(by: dict, sfx: str) -> None:
    """Gradient pins of the two U-Net fixtures: `jax.grad` of `L = sum(C * Out)` through the emitted plan over EVERY float input (eager and jit),
    against (b) the autodiff of `unet_hand` (pure JAX, no plan) and (c) central finite differences of `np_unet` along random directions. Every input
    gradient is finite and non-trivial, including the pool scale `Hf` and the biases."""
    lines = []
    for stem, cat in (("unet1d_add", False), ("unet1d_cat", True)):
        name = f"{stem}{sfx}"
        fx = by[name]
        sin = {n: lean_array(e) for n, e in fx["inputs"].items()}
        C = np.sin(1.0 + np.arange(16 * 4)).reshape(16, 4).astype(NDT)
        jin = {n: jnp.asarray(a) for n, a in sin.items()}
        loss_plan = lambda inp, fx=fx, C=C: jnp.sum(C * rt.run_named(fx["plan"], inp, JDT)["Out"])
        loss_hand = lambda inp, C=C, cat=cat: jnp.sum(C * unet_hand(inp, cat))
        grads = {"eager": jax.grad(loss_plan)(jin), "jit": jax.jit(jax.grad(loss_plan))(jin)}
        g_hand = jax.grad(loss_hand)(jin)
        scaled = lambda a, b: float(np.max(np.abs(np.asarray(a, dtype=np.float64) - np.asarray(b, dtype=np.float64)) / np.maximum(1.0, np.abs(np.asarray(b, dtype=np.float64)))))
        err = {}
        for who, g in grads.items():
            assert sorted(g) == sorted(sin), (name, who, sorted(g))
            for n, v in g.items():
                assert np.all(np.isfinite(np.asarray(v))) and np.asarray(v).dtype == NDT, (name, who, n, "gradient not finite")
                assert float(np.max(np.abs(np.asarray(v)))) > 1e-3, (name, who, n, "trivial gradient")
                e_ref = scaled(v, g_hand[n])
                assert e_ref < GRAD_TOL[_DT], (f"gradient pin: {name} vs pure-JAX lax.conv model", who, n, e_ref)
                err[n] = max(err.get(n, 0.0), e_ref)
        gx = np.array(grads["eager"]["X"])
        gp = gx.copy()
        gp.flat[int(np.argmax(np.abs(gx)))] += NDT(1e-3)
        assert scaled(gp, gx) >= GRAD_TOL[_DT], (name, "gradient tolerance accepts a 1e-3 perturbation: vacuous")
        base = {n: a.astype(np.float64) for n, a in sin.items()}
        rng = np.random.default_rng(11)
        loss_np = lambda inp, C=C, cat=cat: float(np.sum(C.astype(np.float64) * np_unet(inp, cat=cat)["Out"]))
        fd_err, dots = 0.0, []
        for _ in range(3):
            d = {n: rng.standard_normal(a.shape) for n, a in base.items()}
            eps = 1e-6
            fd = (loss_np({n: base[n] + eps * d[n] for n in base}) - loss_np({n: base[n] - eps * d[n] for n in base})) / (2 * eps)
            for who, g in grads.items():
                dot = float(sum(np.sum(np.asarray(g[n], dtype=np.float64) * d[n]) for n in base))
                assert abs(dot) > 1e-3, (name, "finite-difference direction is trivial", dot)
                fd_err = max(fd_err, abs(fd - dot) / max(1.0, abs(dot)))
            dots.append(dot)
        assert fd_err < GRAD_FD_TOL[_DT], (f"gradient pin: {name} directional derivative vs finite differences of the numpy model", fd_err)
        lines.append(f"  {name}: all {len(sin)} float inputs, eager and jit, finite and non-trivial; vs pure-JAX lax.conv model max scaled "
                     f"{max(err.values()):.3e} (headroom {GRAD_TOL[_DT] / max(max(err.values()), 1e-300):.1f}x); directional derivatives vs central "
                     f"differences of the numpy model (|dot| {min(abs(x) for x in dots):.2f} to {max(abs(x) for x in dots):.2f}) max scaled {fd_err:.3e} "
                     f"(headroom {GRAD_FD_TOL[_DT] / max(fd_err, 1e-300):.1f}x)")
    print(f"gradients of the U-Net fixtures (Out; every float input, tol {GRAD_TOL[_DT]:.0e} vs the pure-JAX model, {GRAD_FD_TOL[_DT]:.0e} vs finite differences):")
    for line in lines:
        print(line)


# Node kinds of the 2-D U-Net fixtures in plan order (observed): the 1-D sequences with one scatter per window cell (add: 1 transposed-convolution
# scatter; cat: FOUR nearest-neighbour scatters + finalising assign, then the two concatenation scatters + finalising assign).
UNET2D_KINDS = {
    "unet2d_add": UNET_KINDS["unet1d_add"],
    "unet2d_cat": ["assign", "assign", "pointwise", "assign", "assign", "assign", "pointwise", "assign", "scatter", "scatter", "scatter", "scatter",
                   "assign", "scatter", "scatter", "assign", "assign", "assign", "pointwise", "assign"],
}


def np_conv2d(X, W, n_o, n_s, pad=2, swap_taps=False):
    """2-D convolution written from the ENGLISH definition (explicit loops, nothing shared with the plan):
    `Y[o, s, d] = sum over taps (i, a) and channels c of W[d, i, a, c] * X[o + i - pad, s + a - pad, c]`, with a zero outside the image
    (top-left zero padding, extent `n_o x n_s` preserved). `swap_taps` applies the kernel TRANSPOSED (tap `(a, i)` for `(i, a)`): a wrong model."""
    f_x, f_w = np.asarray(X, dtype=np.float64), np.asarray(W, dtype=np.float64)
    n_h, n_w, chans = f_x.shape
    n_d, n_i, n_a, n_c = f_w.shape
    assert n_c == chans, (f_w.shape, f_x.shape)
    y = np.zeros((n_o, n_s, n_d))
    for o in range(n_o):
        for s in range(n_s):
            for d in range(n_d):
                acc = 0.0
                for i in range(n_i):
                    for a in range(n_a):
                        t, u = o + i - pad, s + a - pad
                        if t < 0 or t >= n_h or u < 0 or u >= n_w:
                            continue
                        w_tap = f_w[d, a, i] if swap_taps else f_w[d, i, a]
                        for c in range(chans):
                            acc += w_tap[c] * f_x[t, u, c]
                y[o, s, d] = acc
    return y


def np_unet2d(inp: dict, cat: bool = False, pool: str | None = None, up: str | None = None, skip: bool = True, swap_cat: bool = False,
              bias: bool = True, swap_up: bool = False, relu1: bool = True, swap_taps: bool = False) -> dict:
    """Float64 model of `unet2d_add` (`cat=False`: 2 x 2 max pool, transposed-convolution upsample, sum skip) and `unet2d_cat` (`cat=True`: 2 x 2 mean
    pool by the scalar input `Hf`, nearest-neighbour upsample of a 1x1 convolution, channel-concatenated skip) from the inputs only, written from the
    ENGLISH definition (`np_conv2d` loops; the pool windows are `E1[2p + k, 2r + m]`; the upsample puts `E2[p, r]`'s image at the 2 x 2 block of
    `(2p, 2r)`). Every convolution is causal (top-left zero padding): output `(o, s)` tap `(i, a)` reads input `(o + i - 2, s + a - 2)`. The keyword
    arguments build WRONG models for the non-vacuity pins: `pool` ("mean" / "max" / "first") overrides the pool, `up` ("odd-odd" / "rows-only") the
    nearest-neighbour upsample, `skip=False` drops the encoder path, `swap_cat` orders the concatenation upsample-first, `bias=False` drops every bias,
    `swap_up` exchanges the two window axes of the transposed convolution, `relu1=False` removes the encoder relu, `swap_taps` transposes the encoder kernel."""
    f = {n: np.asarray(a, dtype=np.float64) for n, a in inp.items()}
    b = (lambda n: f[n]) if bias else (lambda n: np.zeros_like(f[n]))
    relu = lambda a: np.maximum(a, 0.0)
    n_o, n_s = f["X"].shape[:2]
    n_p, n_r = n_o // 2, n_s // 2
    y1 = np_conv2d(f["X"], f["W1"], n_o, n_s, swap_taps=swap_taps) + b("B1")
    e1 = relu(y1) if relu1 else y1
    win = e1.reshape(n_p, 2, n_r, 2, -1)  # win[p, k, r, m, d] = E1[2p + k, 2r + m, d]
    kind = pool or ("mean" if cat else "max")
    p_ = {"max": win.max(axis=(1, 3)), "mean": win.sum(axis=(1, 3)) * (f["Hf"] if cat else 0.25), "first": win[:, 0, :, 0]}[kind]
    y2 = np_conv2d(p_, f["W2"], n_p, n_r) + b("B2")
    e2 = relu(y2)
    out = {"Y1": y1, "E1": e1, "P": p_, "Y2": y2, "E2": e2}
    if cat:
        q = e2 @ f["Wn"].T + b("Bn")
        upm = np.zeros((n_o, n_s, q.shape[2]))
        if up == "odd-odd":  # only the (2p + 1, 2r + 1) cell of each block
            upm[1::2, 1::2] = q
        elif up == "rows-only":  # the block's two columns are not both written: only column 2r
            upm[0::2, 0::2], upm[1::2, 0::2] = q, q
        else:
            for k in (0, 1):
                for m in (0, 1):
                    upm[k::2, m::2] = q
        skip_in = e1 if skip else np.zeros_like(e1)
        catm = np.concatenate([upm, skip_in] if swap_cat else [skip_in, upm], axis=2)
        y3 = np_conv2d(catm, f["W3"], n_o, n_s) + b("B3")
        out.update(Q=q, Up=upm, Cat=catm)
    else:
        wt = f["Wt"].transpose(0, 2, 1, 3) if swap_up else f["Wt"]
        upm = np.einsum("dkmf,prf->pkrmd", wt, e2).reshape(n_o, n_s, -1)  # Up[2p + k, 2r + m, d] = sum_f Wt[d, k, m, f] E2[p, r, f]
        sk = (e1 if skip else 0.0) + upm
        y3 = np_conv2d(sk, f["W3"], n_o, n_s) + b("B3")
        out.update(Up=upm, Sk=sk)
    e3 = relu(y3)
    out.update(Y3=y3, E3=e3, Out=e3 @ f["Wo"].T + b("Bo"))
    return out


def unet2d_pins(by: dict, sfx: str) -> None:
    """Pins of the two 2-D U-Net fixtures (`unet2d_add`, `unet2d_cat`; see the Lean comment for the programs). Reference `np_unet2d` (explicit loops,
    from the exported inputs only). Value pins on Lean, eager and jit for EVERY export; structure (input names, node kinds, exports, extents,
    `Hf = 1 / 4`); non-vacuity against wrong models (each pool, each upsample variant, no skip, swapped concatenation, no bias, the transposed
    convolution's window axes exchanged, the encoder kernel transposed, no encoder relu); every 2 x 2 pool window is won by each of its four cells
    somewhere; the upsample and the concatenation are pure placements; LOCALITY on the jit runtime: perturbing the pixel `X[t, u]` moves exactly
    the pixels of each export that the numpy model moves, and the U-Net is NOT causal (the pool windows pair a pixel with its successors)."""
    cases = {
        "unet2d_add": (False, ["B1", "B2", "B3", "Bo", "W1", "W2", "W3", "Wo", "Wt", "X"],
                       ["Y1", "E1", "P", "Y2", "E2", "Up", "Sk", "Y3", "E3", "Out"]),
        "unet2d_cat": (True, ["B1", "B2", "B3", "Bn", "Bo", "Hf", "W1", "W2", "W3", "Wn", "Wo", "X"],
                       ["Y1", "E1", "P", "Y2", "E2", "Q", "Up", "Cat", "Y3", "E3", "Out"]),
    }
    for stem, (cat, in_names, out_names) in cases.items():
        name = f"{stem}{sfx}"
        fx = by[name]
        fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
        assert sorted(fin) == in_names, (name, sorted(fin))
        assert sorted(m for m, _ in fx["plan"]["materialized"]) == sorted(out_names), (name, fx["plan"]["materialized"])
        kinds = [n.get("kind", "assign") for n in fx["plan"]["nodes"]]
        assert kinds == UNET2D_KINDS[stem], (name, kinds)
        n_o, n_s, n_c = fin["X"].shape
        (n_d, n_i, n_a, c1), (n_f, n_j, n_b, d2) = fin["W1"].shape, fin["W2"].shape
        n_g, n_l, n_e, z3 = fin["W3"].shape
        n_p, n_r, n_k = n_o // 2, n_s // 2, 2
        assert (n_o, n_s, n_c, n_i, n_a, n_j, n_b, n_l, n_e) == (8, 12, 4, 3, 3, 3, 3, 3, 3) and (n_d, n_f, n_g) == (5, 6, 7) and (c1, d2) == (n_c, n_d), (name, fin["W1"].shape)
        assert fin["Wo"].shape == (n_c, n_g) and fin["B1"].shape == (n_d,) and fin["B2"].shape == (n_f,) and fin["B3"].shape == (n_g,), name
        assert fin["Bo"].shape == (n_c,), name
        if cat:
            assert z3 == 2 * n_d and fin["Wn"].shape == (n_d, n_f) and fin["Bn"].shape == (n_d,), (name, z3)
            assert fin["Hf"].shape == () and float(fin["Hf"]) == 1.0 / (n_k * n_k), (name, fin["Hf"])  # the pool scale from the 2 x 2 window
        else:
            assert z3 == n_d and fin["Wt"].shape == (n_d, n_k, n_k, n_f), (name, z3, fin["Wt"].shape)
        want = np_unet2d(fin, cat=cat)
        assert sorted(want) == sorted(out_names), (name, sorted(want))
        shapes = {"Y1": (n_o, n_s, n_d), "E1": (n_o, n_s, n_d), "P": (n_p, n_r, n_d), "Y2": (n_p, n_r, n_f), "E2": (n_p, n_r, n_f), "Up": (n_o, n_s, n_d),
                  "Sk": (n_o, n_s, n_d), "Q": (n_p, n_r, n_d), "Cat": (n_o, n_s, 2 * n_d), "Y3": (n_o, n_s, n_g), "E3": (n_o, n_s, n_g),
                  "Out": (n_o, n_s, n_c)}
        for n in out_names:
            assert want[n].shape == shapes[n], (name, n, want[n].shape)
        # every relu is real: it clamps some entries and passes others
        for y, a in (("Y1", "E1"), ("Y2", "E2"), ("Y3", "E3")):
            assert np.array_equal(want[a], np.maximum(want[y], 0.0)) and np.any(want[y] < 0) and np.any(want[a] > 0) and np.any(want[a] == 0), (name, a)
        # the pool is real: each of the four cells of a 2 x 2 window wins somewhere (max pool); the pooled map is not any single cell alone
        win = want["E1"].reshape(n_p, 2, n_r, 2, n_d)
        cells =win.transpose(0, 2, 1, 3, 4).reshape(n_p, n_r, 4, n_d)  # cells[p, r, 2k + m, d]
        # STRICT wins: the cell is the unique maximum of its window (an all-zero relu window is a tie and counts for no cell)
        wins = [int(np.sum(cells[:, :, c] > np.delete(cells, c, axis=2).max(axis=2))) for c in range(4)]
        n_ties = int(np.sum(np.sort(cells, axis=2)[:, :, -1] == np.sort(cells, axis=2)[:, :, -2]))
        assert min(wins) > 0, (name, "a cell of the pool window never wins outright", wins)
        wrong = {"no skip path": np_unet2d(fin, cat=cat, skip=False), "no bias": np_unet2d(fin, cat=cat, bias=False),
                 "no encoder relu": np_unet2d(fin, cat=cat, relu1=False), "pool = top-left cell of each window": np_unet2d(fin, cat=cat, pool="first"),
                 "encoder kernel transposed": np_unet2d(fin, cat=cat, swap_taps=True)}
        if cat:
            wrong.update({"max pool": np_unet2d(fin, cat=True, pool="max"), "upsample at the bottom-right cell only": np_unet2d(fin, cat=True, up="odd-odd"),
                          "upsample missing the odd columns": np_unet2d(fin, cat=True, up="rows-only"),
                          "concatenation order swapped": np_unet2d(fin, cat=True, swap_cat=True)})
        else:
            wrong.update({"mean pool": np_unet2d(fin, pool="mean"), "transposed-convolution window axes exchanged": np_unet2d(fin, swap_up=True)})
        gaps = {what: dict_gap(want, m) for what, m in wrong.items()}
        for what, g in gaps.items():
            assert g > 1e-2, (name, "the 2-D U-Net pin is indistinguishable from", what, g)
        views = conv_views(by, name)
        for who, outs in views.items():
            assert sorted(outs) == sorted(want), (name, who, sorted(outs))
            for n in sorted(want):
                check_np(name, who, n, outs[n], want[n])
            # placement is exact: the pool-free paths copy values bit for bit
            if cat:
                assert np.array_equal(bits(outs["Cat"][..., :n_d]), bits(outs["E1"])) and np.array_equal(bits(outs["Cat"][..., n_d:]), bits(outs["Up"])), (name, who, "Cat is not E1 beside Up")
                for k in (0, 1):
                    for m in (0, 1):
                        assert np.array_equal(bits(outs["Up"][k::2, m::2]), bits(outs["Q"])), (name, who, "nearest-neighbour block cell differs from Q", k, m)
            else:
                assert np.array_equal(bits(outs["P"]), bits(np.maximum(np.maximum(outs["E1"][0::2, 0::2], outs["E1"][0::2, 1::2]),
                                                                       np.maximum(outs["E1"][1::2, 0::2], outs["E1"][1::2, 1::2])))), (name, who, "P is not the max of each 2 x 2 window (bitwise)")
        # LOCALITY on the jit runtime (compiled once: 96 eager perturbation runs per fixture were minutes): perturb X[t, u]; each export's moved
        # pixels == the numpy model's moved pixels; base and perturbed runs go through the same compiled function, so bit comparisons are like for like
        inputs = {n: reconstruct(e) for n, e in fx["inputs"].items()}
        run_jit = jax.jit(lambda i: rt.run_named(fx["plan"], i, JDT))
        base, row_offsets, col_offsets, backward = run_jit(inputs), set(), set(), 0
        for t in range(n_o):
            for u in range(n_s):
                x_p = np.array(fin["X"], dtype=NDT)
                x_p[t, u] += NDT(0.5)
                pert = run_jit(dict(inputs, X=jnp.asarray(x_p)))
                want_p = np_unet2d(dict(fin, X=x_p), cat=cat)
                for n in out_names:
                    bb, pp = np.asarray(base[n]), np.asarray(pert[n])
                    shape2 = bb.shape[:2]
                    got_px = {(a, c) for a in range(shape2[0]) for c in range(shape2[1]) if not np.array_equal(bits(bb[a, c]), bits(pp[a, c]))}
                    ref_px = {(a, c) for a in range(shape2[0]) for c in range(shape2[1]) if np.max(np.abs(want_p[n][a, c] - want[n][a, c])) > 1e-6}
                    # the numpy model is float64 from float32 inputs in the binary32 run: compare only pixels clearly moved by the numpy model
                    assert ref_px <= got_px, (name, n, f"X[{t}, {u}]: numpy moves pixels the runtime leaves bitwise unchanged", sorted(ref_px - got_px))
                    assert got_px <= {(a, c) for a in range(shape2[0]) for c in range(shape2[1]) if np.max(np.abs(want_p[n][a, c] - want[n][a, c])) > 0.0}, (name, n, t, u, "runtime moves pixels the model does not")
                    if n == "Out":
                        row_offsets |= {a - t for a, _ in got_px}
                        col_offsets |= {c - u for _, c in got_px}
                        backward += int(any(a < t or c < u for a, c in got_px))
        assert min(row_offsets) < 0 and min(col_offsets) < 0, (name, sorted(row_offsets), sorted(col_offsets))  # not causal in either axis
        assert max(row_offsets) >= 6 and max(col_offsets) >= 8, (name, sorted(row_offsets), sorted(col_offsets))  # the two-level reach is real (observed 7 / 9)
        print(f"{name}: extents o={n_o}, s={n_s}, c={n_c}, i=a=j=b=l=e=3, d={n_d}, f={n_f}, g={n_g}, p={n_p}, r={n_r}, k=m={n_k}"
              f"{', z=' + str(z3) if cat else ''}; plan = {UNET2D_KINDS[stem].count('assign')} assign, "
              f"{UNET2D_KINDS[stem].count('scatter')} scatter, {UNET2D_KINDS[stem].count('pointwise')} relu, exactly {', '.join(out_names)} exported; every export == numpy explicit-loop model on Lean, "
              f"eager and jit; relus clamp some and pass some; the pool window cells win outright {wins} times of {n_p * n_r * n_d} windows ({n_ties} ties, all-zero relu windows); "
              f"{'Cat = E1 beside Up and all four nearest-neighbour block cells equal Q, bitwise' if cat else 'P = max of each 2 x 2 window bitwise'}; numpy differs from "
              f"{', '.join(f'{w} by {g:.3f}' for w, g in gaps.items())}; LOCALITY for all {n_o * n_s} pixels: moved export pixels match the numpy model; "
              f"Out is non-causal (X[t, u] reaches a pixel above or left of it for {backward}/{n_o * n_s} positions; row offsets {min(row_offsets)}..{max(row_offsets)}, "
              f"column offsets {min(col_offsets)}..{max(col_offsets)})")
        print_conv_stats(name)


def lax_conv_2d(x, w, pad, n_out):
    """Pure-JAX causal 2-D cross-correlation `y[o, s, d] = sum x[o + i - pad, s + a - pad, c] w[d, i, a, c]` (zero outside) with `n_out = (rows, columns)`:
    `jax.lax.conv_general_dilated` with explicit zero padding, nothing shared with the plan's gather."""
    pads = [(pad, n_out[k] - x.shape[k] - pad + w.shape[1 + k] - 1) for k in (0, 1)]
    y = jax.lax.conv_general_dilated(x[None], w, (1, 1), pads, dimension_numbers=("NHWC", "OHWI", "NHWC"))
    return y[0]


def unet2d_hand(i: dict, cat: bool):
    """Pure-JAX model of the 2-D U-Net fixtures (autodiff reference for the gradient pins): `lax.conv_general_dilated` convolutions, reshape-based pool and
    upsample, no plan and no scatter."""
    relu = lambda a: jnp.maximum(a, 0.0)
    n_o, n_s = i["X"].shape[:2]
    n_p, n_r = n_o // 2, n_s // 2
    a1 = relu(lax_conv_2d(i["X"], i["W1"], 2, (n_o, n_s)) + i["B1"])
    win = a1.reshape(n_p, 2, n_r, 2, -1)
    p = i["Hf"] * win.sum(axis=(1, 3)) if cat else win.max(axis=(1, 3))
    a2 = relu(lax_conv_2d(p, i["W2"], 2, (n_p, n_r)) + i["B2"])
    if cat:
        up = jnp.repeat(jnp.repeat(a2 @ i["Wn"].T + i["Bn"], 2, axis=0), 2, axis=1)
        dec_in = jnp.concatenate([a1, up], axis=2)
    else:
        up = jnp.einsum("dkmf,prf->pkrmd", i["Wt"], a2).reshape(n_o, n_s, -1)
        dec_in = a1 + up
    a3 = relu(lax_conv_2d(dec_in, i["W3"], 2, (n_o, n_s)) + i["B3"])
    return a3 @ i["Wo"].T + i["Bo"]


def unet2d_grad_pins(by: dict, sfx: str) -> None:
    """Gradient pins of the two 2-D U-Net fixtures: `jax.grad` of `L = sum(C * Out)` through the emitted plan over EVERY float input (eager and jit),
    against (b) the autodiff of `unet2d_hand` (pure JAX, no plan) and (c) central finite differences of `np_unet2d` along random directions. Every input
    gradient is finite and non-trivial, including the pool scale `Hf` and the biases."""
    lines = []
    for stem, cat in (("unet2d_add", False), ("unet2d_cat", True)):
        name = f"{stem}{sfx}"
        fx = by[name]
        sin = {n: lean_array(e) for n, e in fx["inputs"].items()}
        C = np.sin(1.0 + np.arange(8 * 12 * 4)).reshape(8, 12, 4).astype(NDT)
        jin = {n: jnp.asarray(a) for n, a in sin.items()}
        loss_plan = lambda inp, fx=fx, C=C: jnp.sum(C * rt.run_named(fx["plan"], inp, JDT)["Out"])
        loss_hand = lambda inp, C=C, cat=cat: jnp.sum(C * unet2d_hand(inp, cat))
        grads = {"eager": jax.grad(loss_plan)(jin), "jit": jax.jit(jax.grad(loss_plan))(jin)}
        g_hand = jax.grad(loss_hand)(jin)
        scaled = lambda a, b: float(np.max(np.abs(np.asarray(a, dtype=np.float64) - np.asarray(b, dtype=np.float64)) / np.maximum(1.0, np.abs(np.asarray(b, dtype=np.float64)))))
        err = {}
        for who, g in grads.items():
            assert sorted(g) == sorted(sin), (name, who, sorted(g))
            for n, v in g.items():
                assert np.all(np.isfinite(np.asarray(v))) and np.asarray(v).dtype == NDT, (name, who, n, "gradient not finite")
                assert float(np.max(np.abs(np.asarray(v)))) > 1e-3, (name, who, n, "trivial gradient")
                e_ref = scaled(v, g_hand[n])
                assert e_ref < GRAD_TOL[_DT], (f"gradient pin: {name} vs pure-JAX lax.conv model", who, n, e_ref)
                err[n] = max(err.get(n, 0.0), e_ref)
        gx = np.array(grads["eager"]["X"])
        gp = gx.copy()
        gp.flat[int(np.argmax(np.abs(gx)))] += NDT(1e-3)
        assert scaled(gp, gx) >= GRAD_TOL[_DT], (name, "gradient tolerance accepts a 1e-3 perturbation: vacuous")
        base = {n: a.astype(np.float64) for n, a in sin.items()}
        rng = np.random.default_rng(11)
        loss_np = lambda inp, C=C, cat=cat: float(np.sum(C.astype(np.float64) * np_unet2d(inp, cat=cat)["Out"]))
        fd_err, dots = 0.0, []
        for _ in range(3):
            d = {n: rng.standard_normal(a.shape) for n, a in base.items()}
            eps = 1e-6
            fd = (loss_np({n: base[n] + eps * d[n] for n in base}) - loss_np({n: base[n] - eps * d[n] for n in base})) / (2 * eps)
            for who, g in grads.items():
                dot = float(sum(np.sum(np.asarray(g[n], dtype=np.float64) * d[n]) for n in base))
                assert abs(dot) > 1e-3, (name, "finite-difference direction is trivial", dot)
                fd_err = max(fd_err, abs(fd - dot) / max(1.0, abs(dot)))
            dots.append(dot)
        assert fd_err < GRAD_FD_TOL[_DT], (f"gradient pin: {name} directional derivative vs finite differences of the numpy model", fd_err)
        lines.append(f"  {name}: all {len(sin)} float inputs, eager and jit, finite and non-trivial; vs pure-JAX lax.conv model max scaled "
                     f"{max(err.values()):.3e} (headroom {GRAD_TOL[_DT] / max(max(err.values()), 1e-300):.1f}x); directional derivatives vs central "
                     f"differences of the numpy model (|dot| {min(abs(x) for x in dots):.2f} to {max(abs(x) for x in dots):.2f}) max scaled {fd_err:.3e} "
                     f"(headroom {GRAD_FD_TOL[_DT] / max(fd_err, 1e-300):.1f}x)")
    print(f"gradients of the 2-D U-Net fixtures (Out; every float input, tol {GRAD_TOL[_DT]:.0e} vs the pure-JAX model, {GRAD_FD_TOL[_DT]:.0e} vs finite differences):")
    for line in lines:
        print(line)


def np_sigmoid(x):
    return 1.0 / (1.0 + np.exp(-x))


def np_gru(inp: dict, no_update=False, no_reset=False, swap_gate=False, no_recur=False, head_step=6) -> tuple:
    """Float64 model of `rnn_gru` from the exported inputs only, explicit loop over the six time steps (English definition):
    z = sigmoid(Wz x + Uz h + bz), r = sigmoid(Wr x + Ur h + br), n = tanh(Wn x + r * (Un h) + bn), h' = (1 - z) * n + z * h (the minus is
    hard-coded here: the program writes it through the scalar input `Neg`); the head reads the state after `head_step` steps. Returns
    (the exports H [d, 7], Lg [v], Pr [v], the gate values z and r per step)."""
    f = {k: np.asarray(v, dtype=np.float64) for k, v in inp.items()}
    h = f["H0"].copy()
    hist, zs, rs = [h], [], []
    for t in range(6):
        x = f["X"][t]
        zero = np.zeros_like(h)
        z = np_sigmoid(f["Wz"] @ x + (zero if no_recur else f["Uz"] @ h) + f["Bz"])
        r = np_sigmoid(f["Wr"] @ x + (zero if no_recur else f["Ur"] @ h) + f["Br"])
        n = np.tanh(f["Wn"] @ x + (1.0 if no_reset else r) * (zero if no_recur else f["Un"] @ h) + f["Bn"])
        h = n if no_update else (z * n + (1.0 - z) * h if swap_gate else (1.0 - z) * n + z * h)
        hist.append(h)
        zs.append(z)
        rs.append(r)
    lg = f["Wy"] @ hist[head_step]
    return {"H": np.stack(hist, axis=1), "Lg": lg, "Pr": np_softmax_last(lg)}, {"z": np.array(zs), "r": np.array(rs)}


def np_lstm(inp: dict, no_forget=False, no_out=False, old_cell=False, no_cell=False, readout="same") -> tuple:
    """Float64 model of `rnn_lstm` from the exported inputs only, explicit loop over the six steps (English definition): i, f, o = sigmoid(W x + U h + b),
    g = tanh(Wg x + Ug h + bg), c' = f * c + i * g, h' = o * tanh(c'), and the readout Yt[t] = Wy h_t at EVERY t = 0 .. 6. Returns (the exports
    H [d, 7], Cc [d, 7], Yt [7, v], the gate values i, f, o per step)."""
    f = {k: np.asarray(v, dtype=np.float64) for k, v in inp.items()}
    h, c = f["H0"].copy(), f["C0"].copy()
    hs, cs, gates = [h], [c], {"i": [], "f": [], "o": []}
    for t in range(6):
        x = f["X"][t]
        ig = np_sigmoid(f["Wi"] @ x + f["Ui"] @ h + f["Bi"])
        fg = np_sigmoid(f["Wf"] @ x + f["Uf"] @ h + f["Bf"])
        og = np_sigmoid(f["Wo"] @ x + f["Uo"] @ h + f["Bo"])
        gg = np.tanh(f["Wg"] @ x + f["Ug"] @ h + f["Bg"])
        c_new = ig * gg if no_cell else (1.0 if no_forget else fg) * c + ig * gg
        h = (1.0 if no_out else og) * np.tanh(c if old_cell else c_new)
        c = c_new
        hs.append(h)
        cs.append(c)
        gates["i"].append(ig)
        gates["f"].append(fg)
        gates["o"].append(og)
    step = {"same": lambda t: t, "fixed": lambda t: 3, "next": lambda t: min(t + 1, 6)}[readout]
    yt = np.stack([f["Wy"] @ hs[step(t)] for t in range(7)])
    return {"H": np.stack(hs, axis=1), "Cc": np.stack(cs, axis=1), "Yt": yt}, {k: np.array(v) for k, v in gates.items()}


def np_birnn(inp: dict, forward_only=False, backward_only=False, no_reverse=False, swap_final=False, no_back_recur=False) -> dict:
    """Float64 model of `rnn_bi` from the exported inputs only, explicit loop over the six steps (English definition): forward hf' = tanh(Wf x_t + Uf hf)
    over x_0 .. x_5, backward hb' = tanh(Wb x_{5 - t} + Ub hb) (the sequence read from its end), Lg = Wo hf_6 + Wp hb_6. Returns the exports
    Hf [d, 7], Hb [d, 7], Lg [v], Pr [v]."""
    f = {k: np.asarray(v, dtype=np.float64) for k, v in inp.items()}
    hf, hb = f["Hf0"].copy(), f["Hb0"].copy()
    hfs, hbs = [hf], [hb]
    for t in range(6):
        hf = np.tanh(f["Wf"] @ f["X"][t] + f["Uf"] @ hf)
        hb = np.tanh(f["Wb"] @ f["X"][t if no_reverse else 5 - t] + (0.0 if no_back_recur else f["Ub"] @ hb))
        hfs.append(hf)
        hbs.append(hb)
    a, b = (hbs[6], hfs[6]) if swap_final else (hfs[6], hbs[6])
    lg = (0.0 if backward_only else f["Wo"] @ a) + (0.0 if forward_only else f["Wp"] @ b)
    return {"Hf": np.stack(hfs, axis=1), "Hb": np.stack(hbs, axis=1), "Lg": lg, "Pr": np_softmax_last(lg)}


def np_stack(inp: dict, old_state=False, no_recur2=False, no_input2=False, no_recur1=False, swap_out=False) -> dict:
    """Float64 model of `rnn_stack` from the exported inputs only, explicit loop over the six steps (English definition): n1 = tanh(W1 x_t + U1 h1),
    n2 = tanh(W2 n1 + U2 h2), h1' = n1, h2' = n2: layer 2 reads layer 1's NEW state n1 of the SAME step. Returns the exports H1, H2 [d, 7]
    (slot 0 = the initial state). The flags are the wrong models of the non-vacuity gaps."""
    f = {k: np.asarray(v, dtype=np.float64) for k, v in inp.items()}
    h1, h2 = f["H10"].copy(), f["H20"].copy()
    h1s, h2s = [h1], [h2]
    for t in range(6):
        n1 = np.tanh(f["W1"] @ f["X"][t] + (0.0 if no_recur1 else f["U1"] @ h1))
        n2 = np.tanh((0.0 if no_input2 else f["W2"] @ (h1 if old_state else n1)) + (0.0 if no_recur2 else f["U2"] @ h2))
        h1, h2 = n1, n2
        h1s.append(h1)
        h2s.append(h2)
    out = {"H1": np.stack(h1s, axis=1), "H2": np.stack(h2s, axis=1)}
    return {"H1": out["H2"], "H2": out["H1"]} if swap_out else out


def np_kv_cache(inp: dict, mode="causal") -> dict:
    """Float64 additive-cache reference, reading only exported inputs."""
    f = {n: np.asarray(v, dtype=np.float64) for n, v in inp.items()}
    n_t = f["X"].shape[0]
    n_s, n_k = f["Kz"].shape
    n_v = f["Y0"].size
    kc, vc, yh = np.zeros((n_s, n_k, n_t)), np.zeros((n_s, n_v, n_t)), np.zeros((n_v, n_t))
    kc[:, :, 0], vc[:, :, 0], yh[:, 0] = f["Kz"], f["Vz"], f["Y0"]
    kn, vn, qr = (np.empty((n_t, d)) for d in (n_k, n_v, n_k))
    for t in range(n_t):
        kn[t], vn[t], qr[t] = f["Wk"] @ f["X"][t], f["Wv"] @ f["X"][t], f["Wq"] @ f["X"][t]
    for t in range(n_t - 1):
        kc[:, :, t + 1], vc[:, :, t + 1] = kc[:, :, t], vc[:, :, t]
        write = t - 1 if mode == "one-step-late write" else t
        if write >= 0 and mode != "never written":
            kc[:, :, t + 1] += f["Oh"][:, write, None] * kn[write]
            vc[:, :, t + 1] += f["Oh"][:, write, None] * vn[write]
        mask = f["Mk"][:, t]
        if mode == "unmasked":
            mask = np.zeros(n_s)
        elif mode == "strict mask (s < t)":
            mask = np.where(np.arange(n_s) < t, 0.0, -1e9)
        p = np_softmax_last(kc[:, :, t + 1] @ qr[t] + mask)
        yh[:, t + 1] = p @ vc[:, :, t if mode == "values before write" else t + 1]
    return dict(Kc=kc, Vc=vc, Yh=yh, Kn=kn, Vn=vn, Qr=qr)


def np_kv_history(inp: dict, mode="causal", slot_order="window") -> dict:
    """Attention over prior keys and values, independent of the plan and its data mask."""
    f = {n: np.asarray(inp[n], dtype=np.float64) for n in ("X", "Wq", "Wk", "Wv", "K0", "V0", "Y0")}
    n_t = f["X"].shape[0]
    keys, vals = [f["K0"].copy()], [f["V0"].copy()]
    if mode == "zero K0":
        keys[0] = np.zeros_like(keys[0])
    kh, vh, yh = (np.empty((f[n].size, n_t)) for n in ("K0", "V0", "Y0"))
    kh[:, 0], vh[:, 0], yh[:, 0] = f["K0"], f["V0"], f["Y0"]
    kn, vn, qr = (np.empty((n_t, f[n].shape[0])) for n in ("Wk", "Wv", "Wq"))
    for t in range(n_t):
        kn[t], vn[t], qr[t] = (f[n] @ f["X"][t] for n in ("Wk", "Wv", "Wq"))
    for t in range(n_t - 1):
        q = f["Wq"] @ f["X"][t]
        key, val = f["Wk"] @ f["X"][t], f["Wv"] @ f["X"][t]
        visible_keys, visible_vals = list(keys), list(vals)
        if mode == "unmasked":
            # Every negative window cell participates with a zero key AND a zero value.
            slots = range(t - 4, t + 1) if slot_order == "window" else range(t, t - 5, -1)
            visible_keys = [keys[s] if s >= 0 else np.zeros_like(key) for s in slots]
            visible_vals = [vals[s] if s >= 0 else np.zeros_like(val) for s in slots]
        elif mode == "shorter window":
            visible_keys, visible_vals = keys[-4:], vals[-4:]
        elif mode == "current key included":
            visible_keys, visible_vals = keys[1:] + [key], vals[1:] + [val]
        elif mode == "values shifted":
            visible_vals = [np.zeros_like(val)] + vals[:-1]
        probs = np_softmax_last(np.array([np.dot(k, q) for k in visible_keys]))
        yh[:, t + 1] = sum((p * v for p, v in zip(probs, visible_vals)), np.zeros_like(val))
        kh[:, t + 1], vh[:, t + 1] = key, val
        keys.append(key)
        vals.append(val)
    return dict(Kn=kn, Vn=vn, Qr=qr, Kh=kh, Vh=vh, Yh=yh)


def np_time_layer(inp: dict, shared=False, layers_first=False) -> dict:
    """Float64 time recurrence, then a layer loop at every history slot."""
    f = {n: np.asarray(v, dtype=np.float64) for n, v in inp.items()}
    n_t = f["X"].shape[0]
    n_l, n_d, _ = f["Wl"].shape
    hs, zz = np.empty((n_d, n_t)), np.empty((n_t, n_d, n_l))
    hs[:, 0] = f["H0"]
    for t in range(n_t - 1):
        hs[:, t + 1] = np.tanh(f["Wx"] @ f["X"][t] + f["U"] @ hs[:, t])
    for t in range(n_t):
        zz[t, :, 0] = hs[:, t]
        for l in range(n_l - 1):
            zz[t, :, l + 1] = np.tanh(f["Wl"][0 if shared else l] @ zz[t, :, l])
    if layers_first:
        # Reverse L(F(p)) to F(L(p)): p[0]=H0, p[t+1]=Wx x_t; F is the time recurrence.
        projected = [f["H0"].copy()] + [f["Wx"] @ f["X"][t] for t in range(n_t - 1)]
        for l in range(n_l):
            if l:
                projected = [np.tanh(f["Wl"][l - 1] @ p) for p in projected]
            zz[0, :, l] = projected[0]
            for t in range(n_t - 1):
                zz[t + 1, :, l] = np.tanh(projected[t + 1] + f["U"] @ zz[t, :, l])
    return dict(Hs=hs, Zz=zz)


def np_rnn_skew(inp: dict, new_state=False, no_recur2=False, swapped=False) -> dict:
    """Float64 skewed recurrence: layer 2 consumes the OLD layer-1 state."""
    f = {n: np.asarray(v, dtype=np.float64) for n, v in inp.items()}
    n_t, n_d = f["X"].shape[0], f["H10"].size
    h1, h2 = np.empty((n_d, n_t)), np.empty((n_d, n_t))
    h1[:, 0], h2[:, 0] = f["H10"], f["H20"]
    for t in range(n_t - 1):
        h1[:, t + 1] = np.tanh(f["W1"] @ f["X"][t] + f["U1"] @ h1[:, t])
        old = h1[:, t + 1] if new_state else h1[:, t]
        h2[:, t + 1] = np.tanh(f["W2"] @ old + (0.0 if no_recur2 else f["U2"] @ h2[:, t]))
    return dict(H1=h2, H2=h1) if swapped else dict(H1=h1, H2=h2)


def np_layer_skew(inp: dict, shift=None, new_state=False) -> dict:
    """Float64 ordinary layer axis with shifted OLD states in a time loop."""
    f = {n: np.asarray(v, dtype=np.float64) for n, v in inp.items()}
    n_t = f["X"].shape[0]
    n_l, n_d = f["H0"].shape
    sh = f["Sh"] if shift is None else shift
    hl, ix = np.empty((n_l, n_d, n_t)), np.empty((n_t, n_l, n_d))
    hl[:, :, 0] = f["H0"]
    for t in range(n_t):
        projected = f["Wx"] @ f["X"][t]
        for l in range(n_l):
            ix[t, l] = f["E0"][l] * projected
    for t in range(n_t - 1):
        for l in range(n_l):
            incoming = ix[t, l].copy()
            for m in range(n_l):
                incoming += sh[l, m] * hl[m, :, t + 1 if new_state and m < l else t]
            hl[l, :, t + 1] = np.tanh(f["Wp"][l] @ incoming + f["Up"][l] @ hl[l, :, t])
    return dict(Hl=hl, Ix=ix)


def kv_cache_pins(by: dict, sfx: str) -> None:
    """Incremental additive caches versus an independent full-prefix causal recomputation."""
    name = f"kv_cache{sfx}"
    fx = by[name]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    n_t, n_i = fin["X"].shape
    n_s, n_k = fin["Kz"].shape
    n_v = fin["Y0"].size
    ext = (n_t, n_s, n_k, n_i, n_v)
    assert ext == (6, 5, 4, 3, 2) and len(set(ext)) == len(ext), (name, ext)
    shapes = {"X": (n_t, n_i), "Wq": (n_k, n_i), "Wk": (n_k, n_i), "Wv": (n_v, n_i),
              "Kz": (n_s, n_k), "Vz": (n_s, n_v), "Y0": (n_v,), "Oh": (n_s, n_t), "Mk": (n_s, n_t)}
    assert {n: v.shape for n, v in fin.items()} == shapes, (name, shapes)
    nodes = fx["plan"]["nodes"]
    assert [n.get("kind", "assign") for n in nodes] == ["assign"] * 3 + ["scan"], (name, nodes)
    assert [n["step_count"] for n in nodes if n.get("kind") == "scan"] == [n_t - 1], name
    counts = tuple(sum(n.get("kind", "assign") == k for n in flat_nodes(nodes)) for k in ("assign", "pointwise", "axiswise"))
    assert counts == (14, 0, 1), (name, counts)
    exports = ["Kc", "Kn", "Qr", "Vc", "Vn", "Yh"]
    assert sorted(fx["expected"]) == sorted(n for n, _ in fx["plan"]["materialized"]) == exports, name
    f = {n: v.astype(np.float64) for n, v in fin.items()}

    def incremental(mode="causal"):
        return np_kv_cache(f, mode)

    want = incremental()
    causal = np.empty((n_v, n_t))
    causal[:, 0] = f["Y0"]
    for t in range(n_t - 1):
        q = f["Wq"] @ f["X"][t]
        scores, values = [], []
        for s in range(t + 1):
            scores.append(q @ (f["Wk"] @ f["X"][s]))
            values.append(f["Wv"] @ f["X"][s])
        causal[:, t + 1] = np_softmax_last(np.array(scores)) @ np.array(values)
    # Yh columns 2: are steps 1..4. At step 0 (column 1) the strict mask hides every slot (== unmasked) and the
    # three cache-write variants all output 0, so a gap over the whole history would be decided by step 0 alone.
    gaps = {mode: dict_gap({"Yh": want["Yh"][:, 2:]}, {"Yh": incremental(mode)["Yh"][:, 2:]})
            for mode in ("unmasked", "strict mask (s < t)", "never written", "one-step-late write", "values before write")}
    for mode, gap in gaps.items():
        assert gap > 1e-2, (name, "vacuous cache reference", mode, gap)

    for n in ("Kz", "Vz", "Y0"):
        assert np.all(fin[n] == 0), (name, n)
    assert np.array_equal(fin["Oh"][:, :n_s], np.eye(n_s, dtype=NDT)), name
    assert np.array_equal(fin["Mk"][:, :n_s], np.where(np.arange(n_s)[:, None] <= np.arange(n_s), 0.0, -1e9).astype(NDT)), name
    for n, seed in (("X", 1.0), ("Wq", 2.0), ("Wk", 3.0), ("Wv", 4.0)):
        a = fin[n][:-1] if n == "X" else fin[n]
        definition = np.array([0.6 * np.sin(seed + 1.7 * j) for j in range(a.size)]).reshape(a.shape).astype(NDT)
        assert np.allclose(a, definition, rtol=0, atol=np.finfo(NDT).eps), (name, n, "input definition")
    for n, a in fin.items():
        finite = a[:-1] if n == "X" else a[:, :-1] if n in ("Oh", "Mk") else a
        assert np.all(np.isfinite(finite)), (name, n)
        if n in ("X", "Oh", "Mk"):
            assert np.all(np.isnan(a[-1] if n == "X" else a[:, -1])), (name, n, "spare slot")
    views = conv_views(by, name)
    for who, out in views.items():
        assert sorted(out) == exports, (name, who)
        for n in exports:
            assert out[n].shape == want[n].shape, (name, who, n)
            if n in ("Kn", "Vn", "Qr"):
                check_np(name, who, n, out[n][:-1], want[n][:-1])
                assert np.all(np.isnan(out[n][-1])), (name, who, n, "spare table row")
            else:
                check_np(name, who, n, out[n], want[n])
        check_np(name, who, "Yh_full_causal", out["Yh"], causal)
        for n, init in (("Kc", "Kz"), ("Vc", "Vz"), ("Yh", "Y0")):
            assert np.array_equal(bits(out[n][..., 0]), bits(fin[init])), (name, who, n, "initial state")
        for s in range(n_s):
            for tau in range(n_t):
                for n, w in (("Kc", "Wk"), ("Vc", "Wv")):
                    if tau <= s:
                        assert np.all(out[n][s, :, tau] == 0), (name, who, n, s, tau)
                    else:
                        check_np(name, who, f"{n}_slot", out[n][s, :, tau], f[w] @ f["X"][s])
    jin = {n: reconstruct(e) for n, e in fx["inputs"].items()}
    base = views["eager"]
    spare = {n: v.copy() for n, v in fin.items()}
    spare["X"][-1] = NDT(0.5)
    spare["Oh"][:, -1], spare["Mk"][:, -1] = NDT(0.75), NDT(-0.25)
    run = rt.run_named(fx["plan"], {n: jnp.asarray(v) for n, v in spare.items()}, JDT)
    for n, b in base.items():
        p = np.asarray(run[n])
        if n in ("Kn", "Vn", "Qr"):
            assert np.all(np.isfinite(p[-1])), (name, n, "finite spare table")
            b, p = b[:-1], p[:-1]
        assert np.array_equal(bits(b), bits(p)), (name, n, "spare input was read")
    moved = []
    for t in range(n_t - 1):
        xp = fin["X"].copy()
        xp[t] += NDT(0.5)
        p = np.asarray(rt.run_named(fx["plan"], dict(jin, X=jnp.asarray(xp)), JDT)["Yh"])
        assert np.array_equal(bits(base["Yh"][:, :t + 1]), bits(p[:, :t + 1])), (name, t, "noncausal")
        gap = float(np.max(np.abs(p[:, t + 1].astype(np.float64) - base["Yh"][:, t + 1].astype(np.float64))))
        assert gap > 1e-4, (name, t, "causality perturbation not live", gap)
        moved.append(gap)
    kz, vz = fin["Kz"].copy(), fin["Vz"].copy()
    kz[-1], vz[-1] = NDT(1e3), NDT(1e3)
    future = rt.run_named(fx["plan"], dict(jin, Kz=jnp.asarray(kz), Vz=jnp.asarray(vz)), JDT)
    fy = np.asarray(future["Yh"])
    assert np.array_equal(bits(base["Yh"][:, 1:5]), bits(fy[:, 1:5])), (name, "future cache not masked bitwise")
    future_gap = float(np.max(np.abs(fy[:, -1].astype(np.float64) - base["Yh"][:, -1].astype(np.float64))))
    assert future_gap > 1e-4, (name, "future cache perturbation not live", future_gap)
    # the last step is where slot 4 is written, so the 1e3 initial rows ARE live there: pin its VALUE too
    check_np(name, "future eager", "Yh_last_step", fy[:, -1],
             np_kv_cache(dict(f, Kz=kz.astype(np.float64), Vz=vz.astype(np.float64)))["Yh"][:, -1])
    for n, initial, w in (("Kc", kz, "Wk"), ("Vc", vz, "Wv")):
        p = np.asarray(future[n])
        assert np.array_equal(bits(p[-1, :, :-1]), bits(np.repeat(initial[-1, :, None], n_t - 1, axis=1))), (name, n, "future slot retention")
        check_np(name, "future eager", f"{n}_additive", p[-1, :, -1], initial[-1].astype(np.float64) + f[w] @ f["X"][-2])
    print(f"{name}: extents t={n_t}, s={n_s}, k={n_k}, i={n_i}, v={n_v}; kinds={counts}, scans=[5]; exactly {exports} exported; "
          f"all histories/finite tables == incremental numpy, every Yh step == independent full causal recompute (Lean/eager/jit); "
          f"all inputs/initial states pinned; NaN spare rows/columns replaced by finite sentinels without changing live outputs; "
          f"all cache slots pinned, including additive update; causality bitwise, minimum response {min(moved):.3e}; "
          f"future Kz[4]=Vz[4]=1e3 bitwise masked for first four outputs, final response {future_gap:.3e}; "
          f"numpy gaps {', '.join(f'{m}={g:.6f}' for m, g in gaps.items())}")
    print_conv_stats(name)


def kv_history_pins(by: dict, sfx: str) -> None:
    """Full prior-history attention: both affine slot orders versus an input-only model."""
    for stem, slot_order in (("kv_window", "window"), ("kv_lag", "lag")):
        name = f"{stem}{sfx}"
        fx = by[name]
        fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
        n_t, n_i = fin["X"].shape
        n_u, mask_t = fin["Mk"].shape
        n_k, n_v = fin["K0"].size, fin["V0"].size
        ext = (n_t, n_u, n_k, n_i, n_v)
        assert ext == (6, 5, 4, 3, 2) and len(set(ext)) == len(ext), (name, ext)
        shapes = {"X": (n_t, n_i), "Wq": (n_k, n_i), "Wk": (n_k, n_i), "Wv": (n_v, n_i),
                  "K0": (n_k,), "V0": (n_v,), "Y0": (n_v,), "Mk": (n_u, n_t)}
        assert mask_t == n_t and {n: a.shape for n, a in fin.items()} == shapes, (name, shapes)
        nodes = fx["plan"]["nodes"]
        assert [n.get("kind", "assign") for n in nodes] == ["assign"] * 3 + ["scan"], (name, nodes)
        scans = [n for n in nodes if n.get("kind") == "scan"]
        assert len(scans) == 1 and scans[0]["step_count"] == 5, name
        counts = tuple(sum(n.get("kind", "assign") == k for n in flat_nodes(nodes))
                       for k in ("assign", "pointwise", "axiswise"))
        assert counts == (12, 0, 1), (name, counts)
        exports = ["Kh", "Kn", "Qr", "Vh", "Vn", "Yh"]
        assert sorted(fx["expected"]) == sorted(n for n, _ in fx["plan"]["materialized"]) == exports, name
        for n, a in fin.items():
            assert np.all(np.isfinite(a)), (name, n, "all inputs, including padding, must be finite")
        u, t = np.arange(n_u)[:, None], np.arange(n_t)[None, :]
        exists = t + u >= 4 if slot_order == "window" else t >= u
        assert np.array_equal(fin["Mk"], np.where(exists, 0.0, -1e9).astype(NDT)), (name, "mask formula")
        assert np.array_equal(fin["X"][5], np.zeros(n_i, dtype=NDT)), (name, "finite spare X row")
        assert np.array_equal(fin["Y0"], np.zeros(n_v, dtype=NDT)), (name, "Y0")
        for n, seed in (("X", 1.0), ("Wq", 2.0), ("Wk", 3.0), ("Wv", 4.0), ("K0", 5.0), ("V0", 6.0)):
            a = fin[n][:-1] if n == "X" else fin[n]
            definition = np.array([0.6 * np.sin(seed + 1.7 * j) for j in range(a.size)]).reshape(a.shape).astype(NDT)
            assert np.allclose(a, definition, rtol=0, atol=np.finfo(NDT).eps), (name, n, "input definition")
        sibling = by[f"{'kv_lag' if stem == 'kv_window' else 'kv_window'}{sfx}"]
        for n in fin:
            if n != "Mk":
                assert np.array_equal(bits(fin[n]), bits(lean_array(sibling["inputs"][n]))), (name, n, "shared input")
        f = {n: a.astype(np.float64) for n, a in fin.items()}
        want = np_kv_history(f)
        gaps = {}
        for mode in ("unmasked", "shorter window", "current key included", "values shifted", "zero K0"):
            domain = slice(5, 6) if mode == "shorter window" else slice(2, 6)
            variant = np_kv_history(f, mode, slot_order)
            gap = dict_gap({"Yh": want["Yh"][:, domain]}, {"Yh": variant["Yh"][:, domain]})
            assert gap > 1e-2, (name, mode, "vacuous history reference", gap)
            gaps[mode] = gap
        views = conv_views(by, name)
        for who, out in views.items():
            assert sorted(out) == exports, (name, who)
            for n in exports:
                check_np(name, who, n, out[n], want[n])
            check_np(name, who, "Yh_first_is_V0", out["Yh"][:, 1], f["V0"])
            for n, init in (("Kh", "K0"), ("Vh", "V0"), ("Yh", "Y0")):
                assert np.array_equal(bits(out[n][:, 0]), bits(fin[init])), (name, who, n, "initial state")
        jin = {n: reconstruct(e) for n, e in fx["inputs"].items()}
        base = views["eager"]
        xp = fin["X"].copy()
        xp[5] = NDT(0.5)
        padded = rt.run_named(fx["plan"], dict(jin, X=jnp.asarray(xp)), JDT)
        padding = {}
        for n in exports:
            p = np.asarray(padded[n])
            if n in ("Kn", "Vn", "Qr"):
                assert np.array_equal(bits(p[:5]), bits(base[n][:5])), (name, n, "padding changed live tables")
                gap = float(np.max(np.abs(p[5].astype(np.float64) - base[n][5].astype(np.float64))))
                assert gap > 1e-4, (name, n, "padding perturbation not live", gap)
                check_np(name, "padding eager", f"{n}_row5", p[5], f[{"Kn": "Wk", "Vn": "Wv", "Qr": "Wq"}[n]] @ xp[5])
                padding[n] = gap
            else:
                assert np.array_equal(bits(p), bits(base[n])), (name, n, "padding was read")
        moved = []
        first_columns = []
        for t in range(n_t - 1):
            xp = fin["X"].copy()
            xp[t] += NDT(0.37)
            p = np.asarray(rt.run_named(fx["plan"], dict(jin, X=jnp.asarray(xp)), JDT)["Yh"])
            end = max(t, 1) + 1
            assert np.array_equal(bits(p[:, :end]), bits(base["Yh"][:, :end])), (name, t, "noncausal")
            columns = [c for c in range(n_t) if not np.array_equal(bits(p[:, c]), bits(base["Yh"][:, c]))]
            first = (2, 2, 3, 4, 5)[t]
            assert columns and columns[0] == first, (name, t, "first moved column", columns)
            gap = float(np.max(np.abs(p[:, first].astype(np.float64) - base["Yh"][:, first].astype(np.float64))))
            assert gap > 1e-4, (name, t, "causality perturbation not live", gap)
            moved.append(gap)
            first_columns.append(columns[0])
        history = {}
        for initial in ("K0", "V0"):
            ip = fin[initial].copy() + NDT(0.37)
            p = np.asarray(rt.run_named(fx["plan"], dict(jin, **{initial: jnp.asarray(ip)}), JDT)["Yh"])
            assert np.array_equal(bits(p[:, :1]), bits(base["Yh"][:, :1])), (name, initial, "Y0 changed")
            if initial == "K0":
                assert np.array_equal(bits(p[:, :2]), bits(base["Yh"][:, :2])), (name, "K0 affected singleton attention")
            else:
                check_np(name, "V0 perturbation eager", "Yh_first_response",
                         p[:, 1].astype(np.float64) - base["Yh"][:, 1].astype(np.float64),
                         ip.astype(np.float64) - f["V0"])
            response = np.max(np.abs(p[:, 2:].astype(np.float64) - base["Yh"][:, 2:].astype(np.float64)), axis=0)
            assert np.all(response > 1e-4), (name, initial, "history influence not live in every column 2..5", response)
            check_np(name, f"{initial} perturbation eager", f"Yh_{initial}_live", p,
                     np_kv_history(dict(f, **{initial: ip.astype(np.float64)}))["Yh"])
            history[initial] = response.tolist()
        print(f"{name}: extents t={n_t}, u={n_u}, k={n_k}, i={n_i}, v={n_v}; kinds={counts}, scans=[5]; "
              f"exports={exports}; all six full finite exports == numpy (Lean/eager/jit); Yh[:,1] == V0; "
              f"input/mask formulas and shared inputs pinned; padding histories/live table rows bitwise unchanged, row5 moves={padding}; "
              f"causality unchanged prefixes bitwise, first moved columns={first_columns}, responses={moved}, "
              f"t1 margin above 1e-4={moved[1] - 1e-4:.9e} ({moved[1] / 1e-4:.3f}x); "
              f"history responses on columns2..5={history}, K0 columns0..1 bitwise unchanged, V0 column1 response exact within MODEL_TOL; "
              f"numpy non-vacuity domain Yh[:,2:6], shorter window only Yh[:,5:6]: {gaps}")
        print_conv_stats(name)


def time_layer_pins(by: dict, sfx: str) -> None:
    """A time recurrence followed by independent layer transforms of every history slot."""
    name = f"time_layer{sfx}"
    fx = by[name]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    n_t, n_i = fin["X"].shape
    n_l, n_d, n_e = fin["Wl"].shape
    ext = (n_t, n_l, n_d, n_i)
    assert ext == (6, 3, 4, 5) and len(set(ext)) == len(ext) and n_e == n_d, (name, ext)
    shapes = {"X": (n_t, n_i), "H0": (n_d,), "Wx": (n_d, n_i), "U": (n_d, n_d), "Wl": (n_l, n_d, n_d)}
    assert {n: v.shape for n, v in fin.items()} == shapes, name
    nodes = fx["plan"]["nodes"]
    assert [n.get("kind", "assign") for n in nodes] == ["scan", "scan"], name
    assert [n["step_count"] for n in nodes] == [n_t - 1, n_l - 1], name
    counts = tuple(sum(n.get("kind", "assign") == k for n in flat_nodes(nodes)) for k in ("assign", "pointwise", "axiswise"))
    assert counts == (6, 2, 0), (name, counts)
    assert sorted(fx["expected"]) == sorted(n for n, _ in fx["plan"]["materialized"]) == ["Hs", "Zz"], name
    f = {n: v.astype(np.float64) for n, v in fin.items()}

    def model(shared=False, layers_first=False):
        return np_time_layer(f, shared, layers_first)

    want = model()
    wrong = {"shared Wl[0]": model(shared=True), "layers before time": model(layers_first=True)}
    for n, seed in (("X", 1.0), ("H0", 13.0), ("Wx", 14.0), ("U", 15.0), ("Wl", 16.0)):
        a = fin[n][:-1] if n in ("X", "Wl") else fin[n]
        definition = np.array([0.6 * np.sin(seed + 1.7 * j) for j in range(a.size)]).reshape(a.shape).astype(NDT)
        assert np.all(np.isfinite(a)) and np.allclose(a, definition, rtol=0, atol=np.finfo(NDT).eps), (name, n, "input definition")
        if n in ("X", "Wl"):
            assert np.all(np.isnan(fin[n][-1])), (name, n, "spare slice")
    gaps = rnn_value_pins(by, name, want, wrong)
    views = conv_views(by, name)
    for who, out in views.items():
        assert out["Hs"].shape == (n_d, n_t) and out["Zz"].shape == (n_t, n_d, n_l), (name, who)
        assert np.array_equal(bits(out["Hs"][:, 0]), bits(fin["H0"])), (name, who, "H0")
        assert np.array_equal(bits(out["Zz"][:, :, 0]), bits(out["Hs"].T)), (name, who, "layer initial state")
    jin = {n: reconstruct(e) for n, e in fx["inputs"].items()}
    base = views["eager"]
    for spare_name in ("X", "Wl"):
        spare = fin[spare_name].copy()
        spare[-1] = NDT(0.5)
        run = rt.run_named(fx["plan"], dict(jin, **{spare_name: jnp.asarray(spare)}), JDT)
        for n, b in base.items():
            assert np.array_equal(bits(b), bits(np.asarray(run[n]))), (name, n, spare_name, "spare slice read")
    moved = []
    for t in range(n_t - 1):
        xp = fin["X"].copy()
        xp[t] += NDT(0.5)
        run = rt.run_named(fx["plan"], dict(jin, X=jnp.asarray(xp)), JDT)
        for n, prefix, target in (("Hs", (slice(None), slice(t + 1)), (slice(None), t + 1)),
                                   ("Zz", (slice(t + 1), slice(None), slice(None)), (t + 1, slice(None), -1))):
            p = np.asarray(run[n])
            assert np.array_equal(bits(base[n][prefix]), bits(p[prefix])), (name, n, t, "noncausal")
            gap = float(np.max(np.abs(p[target].astype(np.float64) - base[n][target].astype(np.float64))))
            assert gap > 1e-4, (name, n, t, "causality perturbation not live", gap)
            moved.append(gap)
    print(f"{name}: extents t={n_t}, l={n_l}, d={n_d}, i={n_i}; kinds={counts}, scans=[5,2]; exactly Hs,Zz exported; "
          f"all inputs/initial states pinned; all history slots == independent time-then-layer numpy (Lean/eager/jit); "
          f"X[5] and Wl[2] finite sentinels independently leave every export bitwise unchanged; causality bitwise on Hs and Zz, "
          f"minimum first response {min(moved):.3e}; numpy gaps {', '.join(f'{m}={g:.6f}' for m, g in gaps.items())}")
    print_conv_stats(name)


def rnn_skew_pins(by: dict, sfx: str) -> None:
    """Two recurrent layers, with layer 2 reading layer 1's OLD state."""
    name = f"rnn_skew{sfx}"
    fx = by[name]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    n_t, n_i = fin["X"].shape
    n_d = fin["H10"].size
    ext = (n_t, n_d, n_i)
    assert ext == (6, 4, 3) and len(set(ext)) == len(ext), (name, ext)
    shapes = {"X": (n_t, n_i), "H10": (n_d,), "H20": (n_d,), "W1": (n_d, n_i),
              "U1": (n_d, n_d), "W2": (n_d, n_d), "U2": (n_d, n_d)}
    assert {n: v.shape for n, v in fin.items()} == shapes, name
    nodes = fx["plan"]["nodes"]
    assert [n.get("kind", "assign") for n in nodes] == ["scan"] and nodes[0]["step_count"] == n_t - 1, name
    counts = tuple(sum(n.get("kind", "assign") == k for n in flat_nodes(nodes)) for k in ("assign", "pointwise", "axiswise"))
    assert counts == (8, 2, 0), (name, counts)
    assert sorted(fx["expected"]) == sorted(n for n, _ in fx["plan"]["materialized"]) == ["H1", "H2"], name
    f = {n: v.astype(np.float64) for n, v in fin.items()}

    def model(new_state=False, no_recur2=False, swapped=False):
        return np_rnn_skew(f, new_state, no_recur2, swapped)

    want = model()
    wrong = {"NEW layer-1 state": model(new_state=True), "U2=0": model(no_recur2=True), "layer histories swapped": model(swapped=True)}
    # Exclude slot 0 from non-vacuity: distinct initial states alone must not witness a layer swap.
    gaps = {mode: dict_gap({n: v[:, 1:] for n, v in want.items()}, {n: v[:, 1:] for n, v in out.items()}) for mode, out in wrong.items()}
    for mode, gap in gaps.items():
        assert gap > 1e-2, (name, "vacuous skew reference", mode, gap)
    for n, seed in (("X", 1.0), ("H10", 7.0), ("H20", 8.0), ("W1", 9.0), ("U1", 10.0), ("W2", 11.0), ("U2", 12.0)):
        a = fin[n][:-1] if n == "X" else fin[n]
        definition = np.array([0.6 * np.sin(seed + 1.7 * j) for j in range(a.size)]).reshape(a.shape).astype(NDT)
        assert np.all(np.isfinite(a)) and np.allclose(a, definition, rtol=0, atol=np.finfo(NDT).eps), (name, n, "input definition")
    assert np.all(np.isnan(fin["X"][-1])), (name, "NaN spare row")
    rnn_value_pins(by, name, want, wrong)
    views = conv_views(by, name)
    for who, out in views.items():
        assert out["H1"].shape == out["H2"].shape == (n_d, n_t), (name, who)
    jin = {n: reconstruct(e) for n, e in fx["inputs"].items()}
    base = views["eager"]
    xs = fin["X"].copy()
    xs[-1] = NDT(0.5)
    run = rt.run_named(fx["plan"], dict(jin, X=jnp.asarray(xs)), JDT)
    for n, b in base.items():
        assert np.array_equal(bits(b), bits(np.asarray(run[n]))), (name, n, "spare row read")
    moved = []
    for t in range(n_t - 1):
        xp = fin["X"].copy()
        xp[t] += NDT(0.5)
        run = rt.run_named(fx["plan"], dict(jin, X=jnp.asarray(xp)), JDT)
        for n, lag in (("H1", 1), ("H2", 2)):
            p = np.asarray(run[n])
            first = t + lag
            assert np.array_equal(bits(base[n][:, :first]), bits(p[:, :first])), (name, n, t, "wrong time dependency")
            if first < n_t:
                gap = float(np.max(np.abs(p[:, first].astype(np.float64) - base[n][:, first].astype(np.float64))))
                assert gap > 1e-4, (name, n, t, "causality perturbation not live", gap)
                moved.append(gap)
            else:
                assert np.array_equal(bits(base[n]), bits(p)), (name, "X[4] must not affect any H2 slot")
    print(f"{name}: extents t={n_t}, d={n_d}, i={n_i}; kinds={counts}, scans=[5]; exactly H1,H2 exported; "
          f"all inputs/initial states pinned; every slot == old-state numpy (Lean/eager/jit); finite spare sentinel leaves all outputs bitwise unchanged; "
          f"causality bitwise, H1 first moves at t+1, H2 at t+2 (X[4] leaves ALL H2 unchanged), minimum response {min(moved):.3e}; "
          f"numpy successor-slot gaps {', '.join(f'{m}={g:.6f}' for m, g in gaps.items())}")
    print_conv_stats(name)


def layer_skew_pins(by: dict, sfx: str) -> None:
    """An ordinary layer axis inside one time scan: shifted OLD states, not a stacked RNN."""
    name = f"layer_skew{sfx}"
    fx = by[name]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    n_t, n_i = fin["X"].shape
    n_l, n_d = fin["H0"].shape
    ext = (n_t, n_l, n_d, n_i)
    assert ext == (6, 3, 4, 5) and len(set(ext)) == len(ext), (name, ext)
    shapes = {"X": (n_t, n_i), "Wx": (n_d, n_i), "E0": (n_l,), "Sh": (n_l, n_l),
              "H0": (n_l, n_d), "Wp": (n_l, n_d, n_d), "Up": (n_l, n_d, n_d)}
    assert {n: v.shape for n, v in fin.items()} == shapes, name
    nodes = fx["plan"]["nodes"]
    assert [n.get("kind", "assign") for n in nodes] == ["assign", "scan"] and nodes[1]["step_count"] == n_t - 1, name
    counts = tuple(sum(n.get("kind", "assign") == k for n in flat_nodes(nodes)) for k in ("assign", "pointwise", "axiswise"))
    assert counts == (6, 1, 0), (name, counts)
    assert sorted(fx["expected"]) == sorted(n for n, _ in fx["plan"]["materialized"]) == ["Hl", "Ix"], name
    f = {n: v.astype(np.float64) for n, v in fin.items()}

    def model(shift=None, new_state=False):
        return np_layer_skew(f, shift, new_state)

    want = model()
    gaps = {mode: dict_gap({"Hl": want["Hl"]}, {"Hl": out["Hl"]}) for mode, out in
            (("Sh=0", model(shift=np.zeros((n_l, n_l)))), ("upward shift", model(shift=f["Sh"].T)))}
    gaps["layer 2 vs NEW-state stack"] = dict_gap({"layer2": want["Hl"][-1]}, {"layer2": model(new_state=True)["Hl"][-1]})
    for mode, gap in gaps.items():
        assert gap > 1e-2, (name, "vacuous layer-skew reference", mode, gap)
    assert np.array_equal(fin["E0"], np.array([1, 0, 0], dtype=NDT)), name
    assert np.array_equal(fin["Sh"], np.eye(n_l, k=-1, dtype=NDT)), name
    for n, seed in (("X", 21.0), ("Wx", 22.0), ("H0", 23.0), ("Wp", 24.0), ("Up", 25.0)):
        a = fin[n][:-1] if n == "X" else fin[n]
        definition = np.array([0.6 * np.sin(seed + 1.7 * j) for j in range(a.size)]).reshape(a.shape).astype(NDT)
        assert np.all(np.isfinite(a)) and np.allclose(a, definition, rtol=0, atol=np.finfo(NDT).eps), (name, n, "input definition")
    assert np.all(np.isnan(fin["X"][-1])), (name, "NaN spare row")
    views = conv_views(by, name)
    for who, out in views.items():
        assert sorted(out) == ["Hl", "Ix"], (name, who)
        assert out["Hl"].shape == (n_l, n_d, n_t) and out["Ix"].shape == (n_t, n_l, n_d), (name, who)
        check_np(name, who, "Hl", out["Hl"], want["Hl"])
        check_np(name, who, "Ix", out["Ix"][:-1], want["Ix"][:-1])
        assert np.all(np.isnan(out["Ix"][-1])), (name, who, "spare table row")
        assert np.array_equal(bits(out["Hl"][:, :, 0]), bits(fin["H0"])), (name, who, "initial state")
    jin = {n: reconstruct(e) for n, e in fx["inputs"].items()}
    base = views["eager"]
    xs = fin["X"].copy()
    xs[-1] = NDT(0.5)
    run = rt.run_named(fx["plan"], dict(jin, X=jnp.asarray(xs)), JDT)
    for n, b in base.items():
        p = np.asarray(run[n])
        if n == "Ix":
            assert np.all(np.isfinite(p[-1])), (name, "finite spare table")
            b, p = b[:-1], p[:-1]
        assert np.array_equal(bits(b), bits(p)), (name, n, "spare row read")
    print(f"{name}: extents t={n_t}, l={n_l}, d={n_d}, i={n_i}; kinds={counts}, scans=[5]; exactly Hl,Ix exported; "
          f"all inputs/initial states pinned; every history/finite Ix row == independent old-layer numpy (Lean/eager/jit); "
          f"Sh is the downward shift, E0 selects layer 0; NOT a true stacked RNN; Ix[5] exactly NaN; "
          f"finite X[5] makes Ix[5] finite, leaves every live output bitwise unchanged; "
          f"numpy gaps {', '.join(f'{m}={g:.6f}' for m, g in gaps.items())}")
    print_conv_stats(name)


def np_stacked_layers(inp: dict):
    """TRUE new-state stack, in unskewed time/layer order; no scheduling-table inputs."""
    f = {n: np.asarray(inp[n], dtype=np.float64) for n in ("X", "Wx", "Wp", "Up", "H0")}
    h = f["H0"].copy()
    out, preact = np.empty((3, 4, 5)), np.empty((3, 4, 5))
    for t in range(5):
        for l in range(3):
            incoming = f["Wx"] @ f["X"][t] if l == 0 else h[l - 1]
            preact[l, :, t] = f["Wp"][l] @ incoming + f["Up"][l] @ h[l]
            h[l] = np.tanh(preact[l, :, t])
            out[l, :, t] = h[l]
    return out, preact


def np_stacked_skew_variant(inp: dict, mode: str) -> np.ndarray:
    """Wrong skew semantics for gaps only, with independently defined scheduling data."""
    f = {n: np.asarray(inp[n], dtype=np.float64) for n in ("X", "Wx", "Wp", "Up", "H0")}
    g = np.empty((3, 4, 8))
    g[:, :, 0] = f["H0"]
    for k in range(7):
        for l in range(3):
            incoming = f["Wx"] @ f["X"][k] if l == 0 else np.zeros(4)
            if mode == "reversed link":
                if l < 2:
                    incoming = incoming + g[l + 1, :, k]
            elif mode != "no link" and l > 0:
                p = max(0, k - 2) if mode == "below two skew steps late" else k
                incoming = incoming + g[l - 1, :, p]
            candidate = np.tanh(f["Wp"][l] @ incoming + f["Up"][l] @ g[l, :, k])
            active = l <= k <= l + 4
            if active or mode == "mask removed":
                g[l, :, k + 1] = candidate
            else:
                g[l, :, k + 1] = 0.0 if mode == "Hold=0 only" else g[l, :, k]
    return g


def rnn_layers_skew_pins(by: dict, sfx: str) -> None:
    _rnn_layers_pins(by, f"rnn_layers_skew{sfx}", True)


def rnn_layers_native_pins(by: dict, sfx: str) -> None:
    _rnn_layers_pins(by, f"rnn_layers_native{sfx}", False)


def _rnn_layers_pins(by: dict, name: str, unskew: bool) -> None:
    """Identical stack pins, differing only in topology, shift input and Out export."""
    fx = by[name]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    shapes = {"X": (8, 2), "Wx": (4, 2), "Wp": (3, 4, 4), "Up": (3, 4, 4),
              "H0": (3, 4), "E0": (3,), "Act": (8, 3), "Hold": (8, 3)}
    if unskew:
        shapes["Sh"] = (3, 3)
    assert {n: a.shape for n, a in fin.items()} == shapes, (name, "input shapes")
    for n, a in fin.items():
        assert np.all(np.isfinite(a)), (name, n, "finite padding required: 0 * NaN poisons inactive steps")
    nodes = fx["plan"]["nodes"]
    order = ["assign", "scan", "assign"] if unskew else ["assign", "scan"]
    assert [n.get("kind", "assign") for n in nodes] == order, (name, "node order")
    assert [n["step_count"] for n in nodes if n.get("kind") == "scan"] == [7], (name, "one seven-step scan")
    counts = tuple(sum(n.get("kind", "assign") == k for n in flat_nodes(nodes))
                   for k in ("assign", "pointwise", "axiswise"))
    assert counts == (7 if unskew else 6, 1, 0), (name, counts)
    exports = {"G": (3, 4, 8), "Ix": (8, 3, 4)}
    if unskew:
        exports["Out"] = (3, 4, 5)
    assert sorted(fx["expected"]) == sorted(n for n, _ in fx["plan"]["materialized"]) == sorted(exports), name
    out, preact = np_stacked_layers(fin)
    g = np.empty((3, 4, 8))
    for l in range(3):
        for p in range(8):
            g[l, :, p] = fin["H0"][l] if p <= l else out[l, :, min(p - l - 1, 4)]
    ix = np.zeros((8, 3, 4))
    for k in range(8):
        ix[k, 0] = np.asarray(fin["Wx"], dtype=np.float64) @ np.asarray(fin["X"][k], dtype=np.float64)
    want = dict(G=g, Ix=ix)
    if unskew:
        want["Out"] = out
    views = conv_views(by, name)
    errors = {}
    for who, values in views.items():
        assert {n: a.shape for n, a in values.items()} == exports, (name, who, "export shapes")
        errors[who] = {}
        for n in exports:
            check_np(name, who, n, values[n], want[n])
            errors[who][n] = float(np.max(np.abs(values[n].astype(np.float64) - want[n])))

    k, l = np.arange(8)[:, None], np.arange(3)[None, :]
    activity = ((l <= k) & (k <= l + 4)).astype(NDT)
    assert np.array_equal(fin["Act"], activity), (name, "Act definition")
    assert np.array_equal(fin["Hold"], 1 - activity), (name, "Hold definition")
    assert np.array_equal(fin["E0"], np.array([1, 0, 0], dtype=NDT)), (name, "E0 definition")
    if unskew:
        assert np.array_equal(fin["Sh"], np.eye(3, k=-1, dtype=NDT)), (name, "Sh definition")
    for n, seed in (("X", 1.0), ("Wx", 22.0), ("H0", 23.0), ("Wp", 24.0), ("Up", 25.0)):
        a = fin[n][:5] if n == "X" else fin[n]
        definition = np.array([0.6 * np.sin(seed + 1.7 * j) for j in range(a.size)]).reshape(a.shape).astype(NDT)
        assert np.allclose(a, definition, rtol=0, atol=np.finfo(NDT).eps), (name, n, "gqaGen definition")
    assert np.array_equal(fin["X"][5:], np.zeros((3, 2), dtype=NDT)), (name, "finite zero padding")

    gaps = {}
    for mode in ("mask removed", "no link", "reversed link", "below two skew steps late", "Hold=0 only"):
        variant = np_stacked_skew_variant(fin, mode)
        if mode in ("mask removed", "Hold=0 only"):
            cells = [(l, p) for l in range(2) for p in range(l + 6, 8)]
            domain = "post-live held G: (l,p)=(0,6),(0,7),(1,7); not initial/startup slots"
        else:
            layers = range(3) if mode == "reversed link" else range(1, 3)
            cells = [(l, t + l + 1) for l in layers for t in range(1, 5)]
            domain = f"live G, layers={list(layers)}, TRUE times=1..4 (exclude first step)"
        gap = max(float(np.max(np.abs(g[l, :, p] - variant[l, :, p]))) for l, p in cells)
        gaps[mode] = {"gap": gap, "domain": domain}
    no_recur, _ = np_stacked_layers(dict(fin, Up=np.zeros((3, 4, 4))))
    gaps["Up=0"] = {"gap": float(np.max(np.abs(out[:, :, 1:] - no_recur[:, :, 1:]))),
                    "domain": "layers=0..2, TRUE times=1..4 (exclude first step)"}
    old_inputs = dict(fin, X=fin["X"][:6], Sh=np.eye(3, k=-1), E0=np.array([1.0, 0.0, 0.0]))
    old = np_layer_skew(old_inputs)["Hl"][:, :, 1:6]
    gaps["old-state np_layer_skew"] = {"gap": float(np.max(np.abs(out[1:, :, 1:] - old[1:, :, 1:]))),
                                     "domain": "align Hl positions=1..5 to TRUE times=0..4; gap layers=1..2, times=1..4"}
    for mode, measurement in gaps.items():
        print(f"{name}: gap {mode}: domain={measurement['domain']}; gap={measurement['gap']:.6f}")
        assert measurement["gap"] > 1e-2, (name, "vacuous stack reference", mode, measurement)

    base = views["eager"]
    for l in range(3):
        for p in range(8):
            if p <= l:
                expected = fin["H0"][l]
            elif p > l + 5:
                expected = base["G"][l, :, l + 5]
            else:
                continue
            assert np.array_equal(bits(base["G"][l, :, p]), bits(expected)), (name, l, p, "held slot not bitwise")
    jin = {n: reconstruct(e) for n, e in fx["inputs"].items()}

    def run(changes):
        return {n: np.asarray(a) for n, a in rt.run_named(
            fx["plan"], dict(jin, **{n: jnp.asarray(a) for n, a in changes.items()}), JDT).items()}

    def live(values):
        return values["Out"] if unskew else np.stack([values["G"][l, :, l + 1:l + 6] for l in range(3)])

    xp = fin["X"].copy()
    xp[5:] = NDT(0.5)
    padded = run(dict(X=xp))
    for n in ("G", "Out") if unskew else ("G",):
        assert np.array_equal(bits(base[n]), bits(padded[n])), (name, n, "finite padding was read")
    assert np.array_equal(bits(base["Ix"][:5]), bits(padded["Ix"][:5])), (name, "live Ix changed")
    padding_moves = [float(np.max(np.abs(padded["Ix"][k] - base["Ix"][k]))) for k in range(5, 8)]
    assert min(padding_moves) > 1e-4, (name, "padded Ix perturbation not live", padding_moves)
    baseline = live(base)
    time_moves = []
    for t in range(5):
        xp = fin["X"].copy()
        xp[t] += NDT(0.5)
        perturbed = live(run(dict(X=xp)))
        assert np.array_equal(bits(baseline[:, :, :t]), bits(perturbed[:, :, :t])), (name, t, "noncausal TRUE time")
        moves = np.max(np.abs(perturbed[:, :, t].astype(np.float64) - baseline[:, :, t]), axis=1).tolist()
        assert min(moves) > 1e-4, (name, t, "NEW state must move EACH layer at SAME time", moves)
        time_moves.append(moves)
    for n in ("Wp", "Up", "H0"):
        a = fin[n].copy()
        a[2] += NDT(0.5)
        perturbed = run({n: a})
        assert np.array_equal(bits(base["G"][:2]), bits(perturbed["G"][:2])), (name, n, "top layer affects lower layers")
        assert float(np.max(np.abs(perturbed["G"][2] - base["G"][2]))) > 1e-4, (name, n, "top perturbation not live")
    wp = fin["Wp"].copy()
    wp[0] += NDT(0.5)
    perturbed = live(run(dict(Wp=wp)))
    layer_moves = np.max(np.abs(perturbed.astype(np.float64) - baseline), axis=(1, 2)).tolist()
    assert min(layer_moves) > 1e-4, (name, "Wp[0] must affect all three layers", layer_moves)
    maximum = float(np.max(np.abs(preact)))
    assert maximum < 2.0, (name, "tanh live preactivation lacks headroom", maximum)
    worst = max(NUM_STATS[(name, n)][0] for n in exports)
    print(f"{name}: extents k=8,l=3,d=4,i=2,t=5; kinds={counts}, scans=[7]; all exports/inputs pinned; "
          "eager initial/held slots, finite padding, prior TRUE times and lower-layer direction BITWISE; SAME-time all-layer movement")
    print("skew Part A measurements: " + json.dumps(dict(
        fixture=name, precision=_DT, errors=errors, max_scaled=worst, headroom=MODEL_TOL[_DT] / worst if worst else None,
        max_live_preactivation=maximum, min_tanh_slope=float(1 / np.cosh(maximum) ** 2), gaps=gaps,
        bitwise={"held": True, "padding_G_Out_live_Ix": True, "prior_times_all_layers": True, "top_to_lower": True},
        padding_Ix_moves=padding_moves, same_time_layer_moves=time_moves, Wp0_layer_moves=layer_moves)))
    print_conv_stats(name)


def np_grid(north=0.7, west=0.5, northwest=0.4, boundary=0.0):
    """TRUE coordinatewise grid loops, fixed seed-31 weights; no skew-input tables."""
    weights = np.array([0.6 * np.sin(31.0 + 1.7 * j) for j in range(16)]).reshape(4, 4)
    cells, preact = np.empty((4, 4)), np.empty((4, 4))
    for i in range(4):
        for j in range(4):
            n = cells[i - 1, j] if i else boundary
            w = cells[i, j - 1] if j else boundary
            nw = cells[i - 1, j - 1] if i and j else boundary
            preact[i, j] = north * n + west * w + northwest * nw + weights[i, j]
            cells[i, j] = np.tanh(preact[i, j])
    return cells, preact


def grid_dp_pins(by: dict, sfx: str) -> None:
    name = f"grid_dp{sfx}"
    fx = by[name]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    shapes = {"Wk": (8, 4), "Act": (8, 4), "Hold": (8, 4),
              "Ma": (4, 4), "Mb": (4, 4), "Mc": (4, 4), "Gz": (4,)}
    assert {n: a.shape for n, a in fin.items()} == shapes, (name, "input shapes")
    for n, a in fin.items():
        assert np.all(np.isfinite(a)), (name, n, "finite padding required: 0 * NaN poisons inactive steps")
    nodes = fx["plan"]["nodes"]
    assert [n.get("kind", "assign") for n in nodes] == ["scan"], (name, "node order")
    assert nodes[0]["step_count"] == 7, (name, "one seven-step scan")
    counts = tuple(sum(n.get("kind", "assign") == k for n in flat_nodes(nodes))
                   for k in ("assign", "pointwise", "axiswise"))
    assert counts == (6, 1, 0), (name, counts)
    assert sorted(fx["expected"]) == sorted(n for n, _ in fx["plan"]["materialized"]) == ["D", "G"], name
    cells, preact = np_grid()
    g = np.zeros((4, 8))
    for i in range(4):
        for p in range(i + 1, 8):
            g[i, p] = cells[i, min(p - i - 1, 3)]
    d = np.zeros((4, 8))
    d[:, 1:] = g[:, :-1]
    want = dict(G=g, D=d)
    views, errors = conv_views(by, name), {}
    for who, values in views.items():
        assert {n: a.shape for n, a in values.items()} == {"D": (4, 8), "G": (4, 8)}, (name, who, "export shapes")
        errors[who] = {}
        for n in want:
            check_np(name, who, n, values[n], want[n])
            errors[who][n] = float(np.max(np.abs(values[n].astype(np.float64) - want[n])))
        assert np.array_equal(bits(values["D"][:, 1:]), bits(values["G"][:, :-1])), (name, who, "delay line")
        assert np.all(values["D"][:, 0] == 0), (name, who, "initial delay boundary")
    k, r = np.arange(8)[:, None], np.arange(4)[None, :]
    activity = ((r <= k) & (k <= r + 3)).astype(NDT)
    assert np.array_equal(fin["Act"], activity), (name, "Act definition")
    assert np.array_equal(fin["Hold"], 1 - activity), (name, "Hold definition")
    shift = np.eye(4, k=-1, dtype=NDT)
    for n, definition in (("Ma", NDT(0.7) * shift), ("Mb", NDT(0.5) * np.eye(4, dtype=NDT)),
                          ("Mc", NDT(0.4) * shift), ("Gz", np.zeros(4, dtype=NDT))):
        assert np.array_equal(fin[n], definition), (name, n, "boundary/coefficient definition")
    weights = np.array([0.6 * np.sin(31.0 + 1.7 * j) for j in range(16)]).reshape(4, 4)
    wk = np.zeros((8, 4), dtype=NDT)
    for i in range(4):
        for j in range(4):
            wk[i + j, i] = NDT(weights[i, j])
    assert np.allclose(fin["Wk"], wk, rtol=0, atol=np.finfo(NDT).eps), (name, "Wk live gqaGen and zero padding definition")

    # Reading NW from G rather than D uses cell(i-1,j), one diagonal too recent.
    wrong = np.zeros((4, 8))
    for k in range(7):
        for i in range(4):
            if i <= k <= i + 3:
                wrong[i, k + 1] = np.tanh(1.1 * (wrong[i - 1, k] if i else 0.0)
                                         + 0.5 * wrong[i, k] + weights[i, k - i])
            else:
                wrong[i, k + 1] = wrong[i, k]
    wrong_cells = np.array([[wrong[i, i + j + 1] for j in range(4)] for i in range(4)])
    gaps = {}
    for mode, variant, domain in (
            ("drop north", np_grid(north=0.0)[0], [(i, j) for i in range(1, 4) for j in range(4)]),
            ("drop west", np_grid(west=0.0)[0], [(i, j) for i in range(4) for j in range(1, 4)]),
            ("drop NW", np_grid(northwest=0.0)[0], [(i, j) for i in range(1, 4) for j in range(1, 4)]),
            ("NW wrong lag G instead of D", wrong_cells, [(i, j) for i in range(1, 4) for j in range(4)]),
            ("nonzero boundary", np_grid(boundary=0.5)[0], [(i, j) for i in range(4) for j in range(4) if i + j > 0])):
        gap = max(float(abs(cells[i, j] - variant[i, j])) for i, j in domain)
        gaps[mode] = {"gap": gap, "domain": domain}
        print(f"{name}: gap {mode}: domain={domain} (exclude degenerate first cell); gap={gap:.6f}")
        assert gap > 1e-2, (name, "vacuous grid reference", mode, gap, domain)
    base = views["eager"]
    for i in range(4):
        for p in range(8):
            if p <= i:
                assert np.all(base["G"][i, p] == 0), (name, i, p, "initial/held zero boundary")
            elif p > i + 4:
                assert np.array_equal(bits(base["G"][i, p]), bits(base["G"][i, i + 4])), (name, i, p, "held grid slot")
    jin = {n: reconstruct(e) for n, e in fx["inputs"].items()}
    cone_moves = []
    for i in range(4):
        for j in range(4):
            wp = fin["Wk"].copy()
            wp[i + j, i] += NDT(0.5)
            perturbed = np.asarray(rt.run_named(fx["plan"], dict(jin, Wk=jnp.asarray(wp)), JDT)["G"])
            moves = []
            for ii in range(4):
                for jj in range(4):
                    p = ii + jj + 1
                    if ii < i or jj < j:
                        assert np.array_equal(bits(base["G"][ii, p]), bits(perturbed[ii, p])), (name, i, j, ii, jj, "outside southeast cone")
                    else:
                        gap = float(abs(float(base["G"][ii, p]) - float(perturbed[ii, p])))
                        assert gap > 1e-4, (name, i, j, ii, jj, "inside cone must move", gap)
                        moves.append(gap)
            cone_moves.append({"cell": [i, j], "minimum_inside_movement": min(moves)})
    maximum = float(np.max(np.abs(preact)))
    assert maximum < 2.0, (name, "tanh live preactivation lacks headroom", maximum)
    worst = max(NUM_STATS[(name, n)][0] for n in want)
    print(f"{name}: extents k=8,r=4; kinds={counts}, scans=[7]; every G/D position, all inputs/formulas pinned; "
          "all 16 live Wk perturbations: outside coordinatewise southeast cone BITWISE, EVERY inside cell moves")
    print("skew Part A measurements: " + json.dumps(dict(
        fixture=name, precision=_DT, errors=errors, max_scaled=worst, headroom=MODEL_TOL[_DT] / worst if worst else None,
        max_live_preactivation=maximum, min_tanh_slope=float(1 / np.cosh(maximum) ** 2), gaps=gaps,
        bitwise={"held": True, "delay_line": True, "outside_southeast_cone": True}, cone_moves=cone_moves)))
    print_conv_stats(name)


def skew_grad_pins(by: dict, sfx: str) -> None:
    """TRUE time/layer and coordinate loops; scheduling inputs are autodiff-only."""
    def scaled(a, b):
        a, b = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
        return float(np.max(np.abs(a - b) / np.maximum(1.0, np.abs(b))))

    def stacked_hand(inp):
        h = [inp["H0"][l] for l in range(3)]
        times = []
        for t in range(5):
            for l in range(3):
                incoming = inp["Wx"] @ inp["X"][t] if l == 0 else h[l - 1]
                h[l] = jnp.tanh(inp["Wp"][l] @ incoming + inp["Up"][l] @ h[l])
            times.append(jnp.stack(h))
        return jnp.stack(times, axis=2)

    def grid_true(inp, xp):
        cells = []
        for i in range(4):
            row = []
            for j in range(4):
                north = cells[i - 1][j] if i else 0.0
                west = row[j - 1] if j else 0.0
                northwest = cells[i - 1][j - 1] if i and j else 0.0
                row.append(xp.tanh(0.7 * north + 0.5 * west + 0.4 * northwest + inp["Wk"][i + j, i]))
            cells.append(row)
        return cells[3][3]

    for stem in ("rnn_layers_skew", "rnn_layers_native", "grid_dp"):
        name = stem + sfx
        fx = by[name]
        sin = {n: lean_array(e) for n, e in fx["inputs"].items()}
        jin = {n: jnp.asarray(a) for n, a in sin.items()}
        grid = stem == "grid_dp"
        model_names = ("Wk",) if grid else ("Wx", "Wp", "Up", "H0", "X")
        frozen = sorted(set(sin) - set(model_names))
        model_in = {n: jin[n] for n in model_names}
        support = {n: np.ones(sin[n].shape, dtype=bool) for n in model_names}
        if grid:
            support["Wk"][:] = False
            for i in range(4):
                for j in range(4):
                    support["Wk"][i + j, i] = True
        else:
            support["X"][5:] = False

        def top(live, initial, xp):
            if stem == "rnn_layers_skew":
                return live[2]
            # Native G[2] includes three initial slots before the five true times.
            return xp.stack([initial[2] if p <= 2 else live[2, :, p - 3] for p in range(8)], axis=1)

        def hand(inp):
            return grid_true(inp, jnp) if grid else top(stacked_hand(inp), inp["H0"], jnp)

        def numpy_true(inp):
            return (grid_true({"Wk": np.asarray(inp["Wk"], dtype=np.float64)}, np) if grid else
                    top(np_stacked_layers(inp)[0], inp["H0"], np))

        def plan_out(inp):
            out = rt.run_named(fx["plan"], inp, JDT)
            return out["G"][3, 7] if grid else out["Out"][2] if stem == "rnn_layers_skew" else out["G"][2]

        want = np.asarray(numpy_true(sin))
        c = np.sin(1.0 + np.arange(want.size)).reshape(want.shape).astype(NDT)
        outputs = {"eager": plan_out(jin), "jit": jax.jit(plan_out)(jin),
                   "pure-JAX": hand(model_in), "pure-JAX-jit": jax.jit(hand)(model_in)}
        value_errors = {}
        for who, out in outputs.items():
            a = np.asarray(out)
            assert a.shape == want.shape and np.all(np.isfinite(a)), (name, who, "loss output shape/finiteness")
            value_errors[who] = scaled(a, want)
            assert value_errors[who] < MODEL_TOL[_DT], (name, who, "TRUE loss output", value_errors[who])

        grad_plan = jax.grad(lambda inp: jnp.sum(c * plan_out(inp)))
        grad_hand = jax.grad(lambda inp: jnp.sum(c * hand(inp)))
        grads = {"eager": grad_plan(jin), "jit": jax.jit(grad_plan)(jin),
                 "pure-JAX": grad_hand(model_in), "pure-JAX-jit": jax.jit(grad_hand)(model_in)}
        maxima, errors, absolute_errors = {}, {}, {}
        for who, g in grads.items():
            expected = sin if who in ("eager", "jit") else model_in
            assert set(g) == set(expected), (name, who, "incomplete float input gradient keys", sorted(g))
            maxima[who] = {}
            for n, v in g.items():
                a = np.asarray(v)
                assert a.shape == sin[n].shape and a.dtype == NDT, (name, who, n, "gradient shape/dtype")
                assert np.all(np.isfinite(a)), (name, who, n, "non-finite gradient; STOP without production repair")
                maxima[who][n] = float(np.max(np.abs(a)))
                if n in support:
                    assert np.all(a[~support[n]] == 0), (name, who, n, "padded/dead input gradient not EXACTLY zero")
            errors[who], absolute_errors[who] = {}, {}
            for n in model_names:
                a = np.asarray(g[n])[support[n]]
                ref = np.asarray(grads["pure-JAX"][n])[support[n]]
                errors[who][n] = scaled(a, ref)
                absolute_errors[who][n] = float(np.max(np.abs(a.astype(np.float64) - ref.astype(np.float64))))
                assert errors[who][n] < GRAD_TOL[_DT], (name, who, n, "TRUE model gradient", errors[who][n])
                assert maxima[who][n] > 1e-3, (name, who, n, "trivial model gradient", maxima[who][n])
        eager_jit_errors = {}
        for n in sin:
            eager_jit_errors[n] = scaled(grads["eager"][n], grads["jit"][n])
            assert np.array_equal(bits(np.asarray(grads["eager"][n])), bits(np.asarray(grads["jit"][n]))), (
                name, n, "gradient eager != jit bitwise", eager_jit_errors[n])

        canary_input = "Wk" if grid else "Wp"
        original = np.asarray(grads["eager"][canary_input])[support[canary_input]]
        perturbed = original.copy()
        perturbed.flat[int(np.argmax(np.abs(original)))] += NDT(1e-3)
        canary = scaled(perturbed, original)
        assert canary >= GRAD_TOL[_DT], (name, "absolute 1e-3 gradient canary accepted: vacuous", canary)

        base = {n: a.astype(np.float64) for n, a in sin.items()}
        loss_np = lambda inp: float(np.sum(c.astype(np.float64) * numpy_true(inp)))
        rng = np.random.default_rng(7)
        fd_errors = {who: {} for who in grads}
        dots, directions = [], []
        # Isolated inputs catch omissions that joint directional derivatives can hide.
        for index, selected in enumerate([*model_names, None, None, None]):
            label = selected if selected is not None else f"joint-{index - len(model_names) + 1}"
            direction = {n: np.zeros_like(a) for n, a in base.items()}
            for n in model_names:
                if selected is None or selected == n:
                    direction[n] = rng.standard_normal(base[n].shape) * support[n]
            assert all(np.all(direction[n] == 0) for n in frozen), (name, "structural FD input not frozen")
            assert all(np.all(direction[n][~support[n]] == 0) for n in model_names), (name, "FD outside live support")
            eps = 1e-6
            fd = (loss_np({n: base[n] + eps * direction[n] for n in base}) -
                  loss_np({n: base[n] - eps * direction[n] for n in base})) / (2 * eps)
            assert np.isfinite(fd), (name, label, "non-finite NumPy central difference")
            for who, g in grads.items():
                dot = float(sum(np.sum(np.asarray(g[n], dtype=np.float64) * direction[n]) for n in model_names))
                assert abs(dot) > 1e-3, (name, who, label, "trivial directional derivative", dot)
                error = abs(fd - dot) / max(1.0, abs(dot))
                assert error < GRAD_FD_TOL[_DT], (name, who, label, "NumPy TRUE central differences", error)
                fd_errors[who][label] = error
                dots.append(abs(dot))
            directions.append(label)
        assert set(directions[:len(model_names)]) == set(model_names), (name, "FD missed a model input")
        max_err = max(e for per_input in errors.values() for e in per_input.values())
        fd_err = max(e for per_direction in fd_errors.values() for e in per_direction.values())
        report = {
            "fixture": name, "precision": _DT, "loss_output_shape": list(want.shape),
            "loss": "sum(sin(1 + arange(out.size)) * out)",
            "output": "G[3,7]" if grid else "Out[2]" if stem == "rnn_layers_skew" else "G[2], p<=2 initial; p=3..7 true t=p-3",
            "model_inputs": list(model_names), "autodiff_inputs": sorted(sin),
            "frozen_in_independent_reference_and_FD": frozen,
            "support": "Wk[k=i+j,r=i], all 16 cells only" if grid else "X rows 0..4; all Wx,Wp,Up,H0",
            "independent_reference": "row-major i/j loop, fixed 0.7/0.5/0.4, zero boundary, cell weights from Wk" if grid else "Python t=0..4, l=0..2, NEW lower-layer state; no scan/plan",
            "numpy_reference": "separate NumPy execution of TRUE coordinate loop; np_grid value oracle untouched" if grid else "np_stacked_layers TRUE time/layer loop",
            "model_tol": MODEL_TOL[_DT], "grad_tol": GRAD_TOL[_DT], "fd_tol": GRAD_FD_TOL[_DT],
            "value_errors": value_errors,
            "value_headroom": MODEL_TOL[_DT] / max(max(value_errors.values()), 1e-300),
            "gradient_maxima": maxima, "gradient_errors": errors, "gradient_absolute_errors": absolute_errors,
            "gradient_headroom": GRAD_TOL[_DT] / max(max_err, 1e-300),
            "gradient_headroom_per_input": {
                who: {n: GRAD_TOL[_DT] / max(e, 1e-300) for n, e in values.items()} for who, values in errors.items()},
            "eager_jit_errors": eager_jit_errors, "all_float_inputs_finite_shape_keys_complete": True,
            "all_float_inputs_eager_jit_bitwise": True,
            "exact_zero_observed": "Wk outside live cells, all four gradient views" if grid else "X[5:8], all four gradient views",
            "FD_epsilon": eps, "FD_directions": directions, "FD_errors": fd_errors,
            "FD_headroom": GRAD_FD_TOL[_DT] / max(fd_err, 1e-300),
            "FD_headroom_per_direction": {
                who: {n: GRAD_FD_TOL[_DT] / max(e, 1e-300) for n, e in values.items()} for who, values in fd_errors.items()},
            "absolute_directional_derivative_range": [min(dots), max(dots)],
            "absolute_1e-3_canary_error": canary, "canary_rejected": True,
        }
        print(f"gradients of {name}: every {len(sin)} float inputs finite, eager == jit BITWISE; "
              f"TRUE model max scaled {max_err:.3e} (headroom {report['gradient_headroom']:.1f}x), "
              f"NumPy FD {len(model_names)} isolated + 3 joint max scaled {fd_err:.3e} "
              f"(headroom {report['FD_headroom']:.1f}x); frozen in refs/FD: {frozen}; "
              f"{report['exact_zero_observed']}; absolute-1e-3 canary rejected", flush=True)
        print("skew-gradient-report: " + json.dumps(report, sort_keys=True), flush=True)


def np_kv_stepmask(inp: dict, live) -> dict:
    """Float64 full-prefix reference of `kv_where`/`kv_slide`, from the exported X/Wq/Wk/Wv only: no plan, no
    cache recurrence, no include table. Slot s holds Wk X[s], Wv X[s] once written (s <= t); `live(s, t)` is
    the attended slot set, written from the English definition; excluded slots get weight EXACTLY 0."""
    X, Wq, Wk, Wv = (np.asarray(inp[n], dtype=np.float64) for n in ("X", "Wq", "Wk", "Wv"))
    n_t, n_s = X.shape[0], 5
    yh, ph = np.zeros((Wv.shape[0], n_t)), np.zeros((n_s, n_t))
    kc, vc = np.zeros((n_s, Wk.shape[0], n_t)), np.zeros((n_s, Wv.shape[0], n_t))
    for t in range(n_t - 1):
        q = Wq @ X[t]
        for s in range(min(t, n_s - 1) + 1):
            kc[s, :, t + 1], vc[s, :, t + 1] = Wk @ X[s], Wv @ X[s]
        slots = [s for s in range(n_s) if live(s, t)]
        p = np_softmax_last(np.array([q @ kc[s, :, t + 1] for s in slots]))
        ph[slots, t + 1] = p
        yh[:, t + 1] = p @ vc[slots, :, t + 1]
    return dict(Yh=yh, Ph=ph, Kc=kc, Vc=vc, Kn=X @ Wk.T, Vn=X @ Wv.T, Qr=X @ Wq.T)


KV_STEPMASK = {"kv_where": lambda s, t: s <= t, "kv_slide": lambda s, t: t - 3 < s <= t}


def kv_stepmask_pins(by: dict, sfx: str) -> None:
    """Step-aware `where` masks on JAX (`maskContextRank = 1`): `kv_where` (kv_cache without the `Mk` table,
    `where s <= t`) and `kv_slide` (window 3, slides at steps 3 and 4). Structure (stacked step-major include
    table equals the definition), value pins of every export on Lean/eager/jit against `np_kv_stepmask`,
    exact zeros at masked slots, non-vacuity against the coordinate-0 reading, no mask and a non-sliding
    window, and jax.grad of sum(CW * Yh[:, 1:6]) (distinct weights on every step's output, so interior steps
    whose include rows are proper subsets drive the gradient) against a pure-JAX full-prefix model and NumPy
    central differences, with a non-vacuity gap against the unmasked (and non-sliding) gradient. Also the
    negative cases of the step-mask marker (`_run_scan_node` validation)."""
    def scaled(a, b):
        a, b = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
        return float(np.max(np.abs(a - b) / np.maximum(1.0, np.abs(b))))

    model_names = ("X", "Wq", "Wk", "Wv")
    cw = np.asarray([[0.7, -0.3, 0.9, -1.1, 0.5], [-1.1, 0.8, -0.6, 0.4, 1.3]], dtype=NDT)  # Yh columns 1..5
    for stem, live in KV_STEPMASK.items():
        name = stem + sfx
        fx = by[name]
        fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
        ext = (fin["X"].shape[0], fin["Kz"].shape[0], fin["Kz"].shape[1], fin["X"].shape[1], fin["Y0"].size)
        assert ext == (6, 5, 4, 3, 2) and len(set(ext)) == len(ext), (name, ext)
        assert all(np.all(np.isfinite(a)) for a in fin.values()), (name, "non-finite input (0 * NaN gradient trap)")
        scans = [n for n in fx["plan"]["nodes"] if n.get("kind") == "scan"]
        assert len(scans) == 1 and scans[0]["step_count"] == 5, name
        aw = [n for n in scans[0]["step"]["nodes"] if n.get("kind") == "axiswise"]
        table = [int(live(s, t)) for t in range(5) for s in range(5)]  # step-major, from the definition
        assert len(aw) == 1 and aw[0].get("mask_context_rank") == 1 and aw[0]["include"] == table, (name, aw)
        want = np_kv_stepmask(fin, live)
        views = conv_views(by, name)
        for who, out in views.items():
            for n, v in out.items():
                check_np(name, who, n, v, want[n])
            if "Ph" in out:
                ph = np.asarray(out["Ph"])
                masked = np.array([[s < 5 and t >= 1 and not live(s, t - 1) for t in range(6)] for s in range(5)])
                masked[:, 0] = False
                assert np.all(ph[masked] == 0), (name, who, "masked slot weight not EXACTLY 0")
                assert np.all(np.abs(ph[:, 1:].sum(axis=0) - 1) < 1e-5), (name, who, "weights do not sum to 1")
        wrong = {"coordinate-0 reading": lambda s, t: s <= 0, "unmasked": lambda s, t: True}
        if stem == "kv_slide":
            wrong["non-sliding"] = KV_STEPMASK["kv_where"]
        for label, alt in wrong.items():
            gap = scaled(np_kv_stepmask(fin, alt)["Yh"], want["Yh"])
            assert gap > 1e-2, (name, "vacuous reference", label, gap)

        def hand(inp, lv=live):
            ys = [jnp.zeros(2, JDT)]
            for t in range(5):
                q = inp["Wq"] @ inp["X"][t]
                slots = [s for s in range(5) if lv(s, t)]
                p = jax.nn.softmax(jnp.stack([jnp.dot(inp["Wk"] @ inp["X"][s], q) for s in slots]))
                ys.append(sum((w * (inp["Wv"] @ inp["X"][s]) for w, s in zip(p, slots)), jnp.zeros(2, JDT)))
            return jnp.stack(ys, axis=1)

        jin = {n: jnp.asarray(a) for n, a in fin.items()}
        model_in = {n: jin[n] for n in model_names}
        grad_plan = jax.grad(lambda inp: jnp.sum(cw * rt.run_named(fx["plan"], inp, JDT)["Yh"][:, 1:6]))
        grad_hand = jax.grad(lambda inp: jnp.sum(cw * hand(inp)[:, 1:6]))
        ref = grad_hand(model_in)
        for label, alt in wrong.items():
            if label == "coordinate-0 reading":
                continue
            g_alt = jax.grad(lambda inp: jnp.sum(cw * hand(inp, alt)[:, 1:6]))(model_in)
            ggap = max(scaled(ref[n], g_alt[n]) for n in model_names)
            print(f"{name}: gradient non-vacuity gap vs {label}: {ggap:.3e}", flush=True)
            assert ggap > 1e-2, (name, "gradient blind to the mask", label, ggap)
        errors = {}
        for who, g in (("eager", grad_plan(jin)), ("jit", jax.jit(grad_plan)(jin))):
            assert all(np.all(np.isfinite(np.asarray(v))) for v in g.values()), (name, who, "non-finite gradient")
            for n in model_names:
                assert float(np.max(np.abs(np.asarray(ref[n])))) > 0, (name, n, "vacuous gradient")
                errors[(who, n)] = scaled(g[n], ref[n])
                assert errors[(who, n)] < GRAD_TOL[_DT], (name, who, n, "gradient vs pure-JAX", errors[(who, n)])
        base = {n: fin[n].astype(np.float64) for n in model_names}
        loss_np = lambda inp: float(np.sum(cw.astype(np.float64) * np_kv_stepmask(inp, live)["Yh"][:, 1:6]))
        rng = np.random.default_rng(11)
        g_eager = grad_plan(jin)
        fd_err = 0.0
        for n in model_names:
            d = {m: (rng.standard_normal(base[m].shape) if m == n else np.zeros_like(base[m])) for m in model_names}
            eps = 1e-6
            fd = (loss_np({m: base[m] + eps * d[m] for m in base}) - loss_np({m: base[m] - eps * d[m] for m in base})) / (2 * eps)
            dot = float(np.sum(np.asarray(g_eager[n], dtype=np.float64) * d[n]))
            assert abs(dot) > 0, (name, n, "vacuous directional derivative")
            fd_err = max(fd_err, abs(fd - dot) / max(1.0, abs(dot)))
            assert fd_err < GRAD_FD_TOL[_DT], (name, n, "gradient vs NumPy central differences", fd_err)
        worst_val = max(NUM_STATS[(name, n)][0] for fx_, n in NUM_STATS if fx_ == name)
        worst_grad = max(errors.values())
        room = lambda tol, e: "unbounded" if e == 0 else f"{tol / e:.1f}x"
        print(f"{name}: values vs numpy max scaled {worst_val:.3e} (headroom {room(MODEL_TOL[_DT], worst_val)}); "
              f"grad vs pure-JAX max scaled {worst_grad:.3e} (headroom {room(GRAD_TOL[_DT], worst_grad)}); "
              f"grad vs FD {fd_err:.3e} (headroom {room(GRAD_FD_TOL[_DT], fd_err)})")

        # Negative cases of the step-mask marker on hand-built plans (validated in `_run_scan_node`).
        def must_reject(label, mutate, want_text, plan=fx["plan"], run_in=jin):
            bad = copy.deepcopy(plan)
            mutate(bad)
            try:
                rt.run_named(bad, run_in, JDT)
            except ValueError as err:
                assert want_text in str(err), (name, label, str(err))
            else:
                raise AssertionError(f"{name}: {label} was accepted")

        def step_nodes(plan):
            return next(n for n in plan["nodes"] if n.get("kind") == "scan")["step"]["nodes"]

        def marker(plan):
            return next(n for n in step_nodes(plan) if "mask_context_rank" in n)

        must_reject("include table one entry short", lambda b: marker(b)["include"].pop(), "steps * prod(shape)")
        for bad_rank in (0, True):
            must_reject(f"marker value {bad_rank!r}", lambda b, r=bad_rank: marker(b).update(mask_context_rank=r),
                        "is not an int >= 1")
        must_reject("marker on a step-block assign node",
                    lambda b: next(n for n in step_nodes(b) if n.get("kind", "assign") == "assign").update(
                        mask_context_rank=1), "not axiswise")

        aw_name = "aw_plain" + sfx  # a top-level axiswise node has no step slicer, so a marker there must refuse
        aw_in = {n: reconstruct(e) for n, e in by[aw_name]["inputs"].items()}
        must_reject("marker on a top-level axiswise node",
                    lambda b: next(n for n in b["nodes"] if n.get("kind") == "axiswise").update(mask_context_rank=1),
                    "step-aware axiswise mask needs a step slicer", plan=by[aw_name]["plan"], run_in=aw_in)
        print(f"{name}: step-mask marker negative cases rejected (short table, rank 0/True, assign node, "
              "top-level axiswise)", flush=True)


def np_iv_hist(inp: dict, kind: str, live=None) -> dict:
    """Float64 references of the Iverson-lift fixtures, from the exported inputs only (no plan, no include table).
    `kv_hist`: Yh[:, t+1] = softmax over the written slots s <= t of Kh[:, s] . q_t (slot 0 = K0, slot s = Wk X[s-1]).
    `lin_hist`: Y[:, t+1] = sum_{s <= t and s > t - 3} (Kh[:, s] . q_t) Vh[:, s]. `live(s, t)` is the guard, from the
    English definition."""
    X, Wq, Wk = (np.asarray(inp[n], dtype=np.float64) for n in ("X", "Wq", "Wk"))
    n_t = X.shape[0]
    kh = np.concatenate([np.asarray(inp["K0"], dtype=np.float64)[None], X[:n_t - 1] @ Wk.T])  # slots 0..5
    if kind == "kv_hist":
        yh = np.zeros((n_t, n_t))
        for t in range(n_t - 1):
            slots = [s for s in range(n_t) if live(s, t)]
            if slots:  # an all-masked row is all zeros (masked softmax)
                yh[slots, t + 1] = np_softmax_last(np.array([kh[s] @ (Wq @ X[t]) for s in slots]))
        return dict(Yh=yh, Kn=X @ Wk.T, Qr=X @ Wq.T)
    Wv = np.asarray(inp["Wv"], dtype=np.float64)
    vh = np.concatenate([np.asarray(inp["V0"], dtype=np.float64)[None], X[:n_t - 1] @ Wv.T])
    y = np.zeros((Wv.shape[0], n_t))
    for t in range(n_t - 1):
        for s in range(n_t):
            if live(s, t):
                y[:, t + 1] += (kh[s] @ (Wq @ X[t])) * vh[s]
    return dict(Y=y, Kn=X @ Wk.T, Vn=X @ Wv.T, Qr=X @ Wq.T)


TROPICAL_NP = {"max": (max, -np.inf, np.argmax), "min": (min, np.inf, np.argmin)}  # direction -> (reduction, its identity: the empty reduction, its argwinner)


def np_dp_segment(d0, w, live, direction: str = "max") -> np.ndarray:
    """D[j, t+1] = max (`direction="min"`: min) over s with live(s, t) of D[j, s] + W[s, t] (-inf / +inf when empty), by a
    plain double loop."""
    agg, empty, _ = TROPICAL_NP[direction]
    n_j, (n_s, n_t) = len(d0), w.shape
    d = np.full((n_j, n_t), empty)
    d[:, 0] = d0
    for t in range(n_t - 1):
        for j in range(n_j):
            c = [d[j, s] + w[s, t] for s in range(n_s) if live(s, t)]
            d[j, t + 1] = agg(c) if c else empty
    return d


def prefix_winner_counts(inp: dict, cw, direction: str) -> np.ndarray:
    """Analytic gradient w.r.t. W of sum(cw * D[:, 2:]) for D[j, t+1] = max (`direction="min"`: min) W[j, 0..t-1]: cw[j, t-1] at the
    prefix's argwinner (`np.argmax` / `np.argmin` directly, no negation)."""
    arg, w = TROPICAL_NP[direction][2], inp["W"]
    ref = np.zeros(w.shape)
    for j in range(len(w)):
        for t in range(1, cw.shape[1] + 1):
            ref[j, int(arg(w[j, :t]))] += float(cw[j, t - 1])
    return ref


def segment_tie_model(d0, w, live, rows, direction: str) -> tuple:
    """Independent plain-loop model of `np_dp_segment` over `rows`, sorting the candidates in the direction's own order (no
    negation): returns (D, best-vs-second gaps of every reduction with two finite candidates)."""
    _, empty, _ = TROPICAL_NP[direction]
    n_s, n_t = w.shape
    d, gaps = np.full((len(d0), n_t), empty), []
    d[:, 0] = d0
    for t in range(n_t - 1):
        for j in rows:
            c = sorted((d[j, s] + w[s, t] for s in range(n_s) if live(s, t)), reverse=direction == "max")
            d[j, t + 1] = c[0] if c else empty
            fin = [x for x in c if np.isfinite(x)]
            if len(fin) >= 2:
                gaps.append(abs(fin[0] - fin[1]))
    return d, gaps


IV_LIVE = {"kv_hist": lambda s, t: s <= t, "lin_hist": lambda s, t: s <= t and s > t - 3,
           "dp_segment": lambda s, t: s <= t and s > t - 3}


def iverson_hist_pins(by: dict, sfx: str) -> None:
    """Iverson lift on JAX: `kv_hist` (natural KV history under a masked softmax; no production change),
    `lin_hist` (real Iverson factor `[s <= t and s > t - 3]`, a window over the complete history: the window cuts
    nonzero history, so the guard is value-visible) and `dp_segment` (max-plus prefix DP,
    window 3, `iter t = 7` = 6 steps). Structure (the Iverson include table equals the definition, step-major),
    value pins of Lean/eager/jit against independent numpy models, non-vacuity against wrong guards, and
    jax.grad of the emitted scan (finite, equal to a pure-JAX model and to NumPy central differences)."""
    def scaled(a, b):
        a, b = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
        return float(np.max(np.abs(a - b) / np.maximum(1.0, np.abs(b))))

    def one_scan(fx):
        scans = [n for n in fx["plan"]["nodes"] if n.get("kind") == "scan"]
        assert len(scans) == 1, fx["name"]
        return scans[0]

    def ivs(block):
        return [(t["iteration_shape"], fac["include"]) for n in block["nodes"] for t in n.get("terms", [])
                for fac in t["factors"] if fac.get("tag") == "iverson"]

    # ---- kv_hist: no Iverson factor at all (the masked softmax is the guard), a step-aware mask table ----------
    name = "kv_hist" + sfx
    fx, live = by[name], IV_LIVE["kv_hist"]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    assert set(fin) == {"X", "Wq", "Wk", "K0", "Y0"} and all(np.all(np.isfinite(a)) for a in fin.values()), name
    sc = one_scan(fx)
    aw = [n for n in sc["step"]["nodes"] if n.get("kind") == "axiswise"]
    assert sc["step_count"] == 5 and not ivs(sc["step"]) and len(aw) == 1, name
    assert aw[0].get("mask_context_rank") == 1 and aw[0]["include"] == [int(live(s, t)) for t in range(5) for s in range(6)], aw
    # ---- lin_hist: the real Iverson factor, stacked step-major over (t, v, k, s) -------------------------------
    lname = "lin_hist" + sfx
    lfx = by[lname]
    lin = {n: lean_array(e) for n, e in lfx["inputs"].items()}
    assert all(np.all(np.isfinite(a)) for a in lin.values()), lname
    lsc = one_scan(lfx)
    assert lsc["step_count"] == 5 and "algebra" not in lsc["step"]["nodes"][-1], lname
    (shape, inc), = ivs(lsc["step"])
    assert shape == [5, 2, 4, 6], shape
    llive = IV_LIVE["lin_hist"]
    assert inc == [int(llive(s, t)) for t in range(5) for _v in range(2) for _k in range(4) for s in range(6)], lname
    assert not ivs(lsc["base"]), lname
    # ---- dp_segment: max-plus, stacked over (t, j, s), -inf init -------------------------------------------------
    dname = "dp_segment" + sfx
    dfx = by[dname]
    din = {n: lean_array(e) for n, e in dfx["inputs"].items()}
    dlive = IV_LIVE["dp_segment"]
    dsc = one_scan(dfx)
    (dshape, dinc), = ivs(dsc["step"])
    assert dsc["step_count"] == 6 and dshape == [6, 3, 5] and dsc["state_init"] == ["neg_inf"], dname
    assert dinc == [int(dlive(s, t)) for t in range(6) for _j in range(3) for s in range(5)], dname
    assert not np.any(np.isnan(din["D0"])) and not np.any(np.isnan(din["W"])) and not np.any(np.isposinf(din["W"]))
    assert np.isneginf(din["D0"]).sum() == 1 and np.isneginf(din["W"]).sum() == 2, (dname, "inputs")

    # ---- values ------------------------------------------------------------------------------------------------
    for stem, inp, kind in (("kv_hist", fin, "kv_hist"), ("lin_hist", lin, "lin_hist")):
        nm = stem + sfx
        want = np_iv_hist(inp, kind, IV_LIVE[stem])
        for who, out in conv_views(by, nm).items():
            for n, v in want.items():
                check_np(nm, who, n, out[n], v)
        out_name = "Yh" if kind == "kv_hist" else "Y"
        alts = {"coordinate-0 guard": lambda s, t: s == 0, "no guard (full history)": lambda s, t: True,
                "strict s < t": lambda s, t: s < t}
        if kind == "lin_hist":  # the window `s > t - 3` cuts nonzero history: dropping it must change the values
            alts["unwindowed prefix s <= t"] = lambda s, t: s <= t
        for label, alt in alts.items():
            gap = scaled(np_iv_hist(inp, kind, alt)[out_name], want[out_name])
            assert gap > 1e-2, (nm, "vacuous reference", label, gap)
            if kind == "lin_hist":
                print(f"{nm}: non-vacuity gap vs {label}: {gap:.3e}", flush=True)
        if kind == "kv_hist":
            yh = conv_views(by, nm)["eager"]["Yh"]
            assert np.all(yh[np.triu_indices(6, 1)[::-1]] == 0) and np.all(np.abs(yh[:, 1:6].sum(axis=0) - 1) < 1e-5), nm
        print_conv_stats(nm)
    want = np_dp_segment(din["D0"].astype(np.float64), din["W"].astype(np.float64), dlive)
    for who, out in conv_views(by, dname).items():
        got = np.asarray(out["D"], dtype=np.float64)
        assert not np.any(np.isnan(got)) and np.array_equal(got, want), (dname, who, got.tolist(), want.tolist())
    assert np.all(np.isneginf(want[1])) and np.all(np.isfinite(want[[0, 2]])), "absorbing row / finite rows"
    for label, alt in {"unwindowed prefix": lambda s, t: s <= t, "coordinate-0 guard": lambda s, t: s == 0}.items():
        other = np_dp_segment(din["D0"].astype(np.float64), din["W"].astype(np.float64), alt)
        assert not np.array_equal(other, want), (dname, "vacuous reference", label)
    print(f"{dname}: D equals the numpy double loop exactly (Lean, eager, jit); row 1 absorbing -inf, no NaN", flush=True)

    # ---- gradients: real fixtures against a pure-JAX model and central differences; dp_segment observed ---------
    cw_kv = np.asarray([[0.7, -0.3, 0.9, -1.1, 0.5]] * 6, dtype=NDT) * np.asarray([1, -1, 0.6, 1.3, -0.8, 0.4], dtype=NDT)[:, None]
    cw_lin = np.asarray([[0.7, -0.3, 0.9, -1.1, 0.5], [-1.1, 0.8, -0.6, 0.4, 1.3]], dtype=NDT)

    def hand_kv(inp):
        kh = [inp["K0"]] + [inp["Wk"] @ inp["X"][s] for s in range(5)]
        cols = [jnp.zeros(6, JDT)]
        for t in range(5):
            p = jax.nn.softmax(jnp.stack([jnp.dot(kh[s], inp["Wq"] @ inp["X"][t]) for s in range(t + 1)]))
            cols.append(jnp.concatenate([p, jnp.zeros(6 - t - 1, JDT)]))
        return jnp.stack(cols, axis=1)

    def hand_lin(inp):
        kh = [inp["K0"]] + [inp["Wk"] @ inp["X"][s] for s in range(5)]
        vh = [inp["V0"]] + [inp["Wv"] @ inp["X"][s] for s in range(5)]
        cols = [jnp.zeros(2, JDT)]
        for t in range(5):
            q = inp["Wq"] @ inp["X"][t]
            cols.append(sum((jnp.dot(kh[s], q) * vh[s] for s in range(max(0, t - 2), t + 1)), jnp.zeros(2, JDT)))
        return jnp.stack(cols, axis=1)

    for stem, inp, hand, out_name, cw, names, kind in (
            ("kv_hist", fin, hand_kv, "Yh", cw_kv, ("X", "Wq", "Wk", "K0"), "kv_hist"),
            ("lin_hist", lin, hand_lin, "Y", cw_lin, ("X", "Wq", "Wk", "Wv", "K0", "V0"), "lin_hist")):
        nm = stem + sfx
        fx_ = by[nm]
        jin = {n: jnp.asarray(a) for n, a in inp.items()}
        model_in = {n: jin[n] for n in names}
        # the cotangent mask zeroes the unwritten upper triangle for kv_hist (those entries are structural zeros)
        grad_plan = jax.grad(lambda m: jnp.sum(cw * rt.run_named(fx_["plan"], {**jin, **m}, JDT)[out_name][:, 1:6]))
        grad_hand = jax.grad(lambda m: jnp.sum(cw * hand(m)[:, 1:6]))
        ref = grad_hand(model_in)
        g_alt = jax.grad(lambda m: jnp.sum(cw * hand_alt(kind, m)[:, 1:6]))(model_in)
        ggap = max(scaled(ref[n], g_alt[n]) for n in names)
        print(f"{nm}: gradient non-vacuity gap vs coordinate-0 guard: {ggap:.3e}", flush=True)
        assert ggap > 1e-2, (nm, "gradient blind to the guard", ggap)
        errors = {}
        for who, g in (("eager", grad_plan(model_in)), ("jit", jax.jit(grad_plan)(model_in))):
            assert all(np.all(np.isfinite(np.asarray(v))) for v in g.values()), (nm, who, "non-finite gradient")
            for n in names:
                assert float(np.max(np.abs(np.asarray(ref[n])))) > 0, (nm, n, "vacuous gradient")
                errors[(who, n)] = scaled(g[n], ref[n])
                assert errors[(who, n)] < GRAD_TOL[_DT], (nm, who, n, "gradient vs pure-JAX", errors[(who, n)])
        base = {n: inp[n].astype(np.float64) for n in names}
        rest = {n: a for n, a in inp.items() if n not in names}
        cw64 = cw.astype(np.float64)
        loss_np = lambda m: float(np.sum(cw64 * np_iv_hist({**rest, **m}, kind, IV_LIVE[stem])[out_name][:, 1:6]))
        rng = np.random.default_rng(11)
        g_eager = grad_plan(model_in)
        fd_err = 0.0
        for n in names:
            d = {m: (rng.standard_normal(base[m].shape) if m == n else np.zeros_like(base[m])) for m in names}
            eps = 1e-6
            fd = (loss_np({m: base[m] + eps * d[m] for m in base}) - loss_np({m: base[m] - eps * d[m] for m in base})) / (2 * eps)
            dot = float(np.sum(np.asarray(g_eager[n], dtype=np.float64) * d[n]))
            assert abs(dot) > 0, (nm, n, "vacuous directional derivative")
            fd_err = max(fd_err, abs(fd - dot) / max(1.0, abs(dot)))
            assert fd_err < GRAD_FD_TOL[_DT], (nm, n, "gradient vs NumPy central differences", fd_err)
        print(f"{nm}: grad vs pure-JAX max scaled {max(errors.values()):.3e} (tol {GRAD_TOL[_DT]:.0e}); "
              f"grad vs FD {fd_err:.3e} (tol {GRAD_FD_TOL[_DT]:.0e})", flush=True)

    # dp_segment: jax.grad through the emitted max-plus scan. The max-plus `-inf` contributions of guard-false cells
    # and of the absorbing row must not leak NaN into the gradient (`where` + `-inf` is a classic NaN trap).
    jin = {n: jnp.asarray(a) for n, a in din.items()}
    loss_dp = lambda m: jnp.sum(rt.run_named(dfx["plan"], {**jin, **m}, JDT)["D"][jnp.asarray([0, 2])][:, 1:])
    for who, g in (("eager", jax.grad(loss_dp)(jin)), ("jit", jax.jit(jax.grad(loss_dp))(jin))):
        flat = {n: np.asarray(v) for n, v in g.items()}
        print(f"{dname}: grad {who}: " + "; ".join(f"{n} nan={int(np.isnan(v).sum())} inf={int(np.isinf(v).sum())} "
              f"sum={float(np.nansum(v)):.1f}" for n, v in flat.items()), flush=True)
        assert all(not np.any(np.isnan(v)) and not np.any(np.isinf(v)) for v in flat.values()), (dname, who, "NaN/inf gradient")
        assert float(np.abs(flat["W"]).sum()) > 0, (dname, "vacuous gradient")
        # structural: each of the 12 summed outputs is a max over paths that starts at exactly one D0 entry, and the
        # absorbing row 1 contributes nothing, so the D0 gradient sums to 12 and is zero on entry 1
        assert float(flat["D0"].sum()) == 12.0 and float(flat["D0"][1]) == 0.0, (dname, who, flat["D0"].tolist())
    print(f"{dname}: gradients through the max-plus scan are finite (eager, jit)", flush=True)


def hand_alt(kind, m):
    """The coordinate-0 guard (`s == 0`) variant of the pure-JAX model: the gradient's non-vacuity reference."""
    kh = [m["K0"]] + [m["Wk"] @ m["X"][s] for s in range(5)]
    if kind == "kv_hist":
        cols = [jnp.zeros(6, JDT)]
        for t in range(5):
            cols.append(jnp.concatenate([jnp.ones(1, JDT), jnp.zeros(5, JDT)]) + 0 * jnp.dot(kh[0], m["Wq"] @ m["X"][t]))
        return jnp.stack(cols, axis=1)
    vh = [m["V0"]] + [m["Wv"] @ m["X"][s] for s in range(5)]
    cols = [jnp.zeros(2, JDT)]
    for t in range(5):
        cols.append(jnp.dot(kh[0], m["Wq"] @ m["X"][t]) * vh[0])
    return jnp.stack(cols, axis=1)


def dp_grad_pins(by: dict, sfx: str) -> None:
    """Gradient oracle for the max-plus DP `dp_segment`. Integer inputs COULD make a max tie, where a finite-difference
    gradient is invalid and jax.grad's tie convention is an implementation choice (on the fixture's own point the finite
    candidates of the loss rows measured best-vs-second gaps of at least 1.0, so it does not tie there; the perturbation
    is insurance and also makes the claim robust to editing the fixture). So the emitted plan
    is differentiated at a TIE-FREE PERTURBED POINT (every finite entry of W and D0 gets a distinct small
    perturbation, `-inf` cells stay `-inf`), where the gradient is unambiguous: the tie-freedom is asserted from an
    independent plain-loop model (minimum best-vs-second candidate gap), the weighted gradient equals a pure-JAX
    hand model and NumPy central differences, and the unit-weight gradient has the exact max-plus structure (the number
    of times each weight lies on an argmax path)."""
    def scaled(a, b):
        a, b = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
        return float(np.max(np.abs(a - b) / np.maximum(1.0, np.abs(b))))

    nm = "dp_segment" + sfx
    fx = by[nm]
    inp = {n: lean_array(e) for n, e in fx["inputs"].items()}
    assert set(inp) == {"D0", "W"}, nm
    live = IV_LIVE["dp_segment"]
    rows = [0, 2]  # the finite output rows; row 1 is the absorbing -inf row (D0[1] = -inf)
    # a deterministic, distinct perturbation of every finite entry (fractional parts of multiples of the golden ratio)
    base, k = {}, 0
    for n in ("D0", "W"):
        a = inp[n].astype(np.float64).copy()
        for idx in np.ndindex(*a.shape):
            if np.isfinite(a[idx]):
                a[idx] += 1e-2 * (1.0 + (k * 0.6180339887498949) % 1.0)
                k += 1
        base[n] = a
    assert all(np.array_equal(np.isneginf(base[n]), np.isneginf(inp[n])) for n in base), nm
    d0, w = base["D0"], base["W"]
    n_s, n_t = w.shape
    assert w.shape == (5, 7) and len(d0) == 3, (nm, w.shape)  # 6 steps: D is (3, 7)

    # tie-freedom, independent of the runtime: best-vs-second finite candidate gap of every max the loss depends on
    d, gaps = segment_tie_model(d0, w, live, rows, "max")
    want = np_dp_segment(d0, w, live)
    assert np.array_equal(want[rows], d[rows]), (nm, "plain loop vs np_dp_segment")
    assert len(gaps) >= 6, (nm, "too few multi-candidate maxes", len(gaps))
    print(f"{nm}: perturbed point: {len(gaps)} multi-candidate maxes, minimum finite best-vs-second gap {min(gaps):.3e}", flush=True)
    assert min(gaps) > 1e-3, (nm, "perturbed point is not tie-free", min(gaps))

    cw = np.asarray([[0.7, -0.3, 0.9, -1.1, 0.5, 1.3], [-1.1, 0.8, -0.6, 0.4, 1.3, -0.7]], dtype=NDT)
    cw64 = cw.astype(np.float64)
    jin = {n: jnp.asarray(base[n].astype(NDT)) for n in base}
    run = lambda m: rt.run_named(fx["plan"], m, JDT)["D"]
    got = np.asarray(run(jin), dtype=np.float64)
    assert np.array_equal(np.isneginf(got), np.isneginf(want)) and scaled(got[rows], want[rows]) < GRAD_TOL[_DT], (nm, "values at the perturbed point")

    def hand(m):  # pure JAX: jnp.max over the live candidates in a plain python loop, rows 0 and 2 only
        out = []
        for j in rows:
            dd = [m["D0"][j]]
            for t in range(n_t - 1):
                dd.append(jnp.max(jnp.stack([dd[s] + m["W"][s, t] for s in range(n_s) if live(s, t)])))
            out.append(jnp.stack(dd[1:]))
        return jnp.stack(out)

    loss_plan = lambda m: jnp.sum(cw * run(m)[jnp.asarray(rows)][:, 1:])
    loss_hand = lambda m: jnp.sum(cw * hand(m))
    ref = jax.grad(loss_hand)(jin)
    errors = {}
    for who, g in (("eager", jax.grad(loss_plan)(jin)), ("jit", jax.jit(jax.grad(loss_plan))(jin))):
        for n in ("D0", "W"):
            gn = np.asarray(g[n])
            assert np.all(np.isfinite(gn)) and float(np.max(np.abs(np.asarray(ref[n])))) > 0, (nm, who, n, "non-finite / vacuous")
            errors[(who, n)] = scaled(gn, ref[n])
            assert errors[(who, n)] < GRAD_TOL[_DT], (nm, who, n, "gradient vs pure-JAX", errors[(who, n)])
    g_eager = jax.grad(loss_plan)(jin)
    loss_np = lambda m: float(np.sum(cw64 * np_dp_segment(m["D0"], m["W"], live)[rows][:, 1:]))
    rng = np.random.default_rng(13)
    fd_err = 0.0
    for n in ("D0", "W"):
        dirn = {m: (rng.standard_normal(base[m].shape) * np.isfinite(base[m]) if m == n else np.zeros_like(base[m])) for m in base}
        eps = 1e-6
        fd = (loss_np({m: base[m] + eps * dirn[m] for m in base}) - loss_np({m: base[m] - eps * dirn[m] for m in base})) / (2 * eps)
        dot = float(np.sum(np.where(np.isfinite(base[n]), np.asarray(g_eager[n], dtype=np.float64), 0.0) * dirn[n]))
        assert abs(dot) > 0, (nm, n, "vacuous directional derivative")
        fd_err = max(fd_err, abs(fd - dot) / max(1.0, abs(dot)))
        assert fd_err < GRAD_FD_TOL[_DT], (nm, n, "gradient vs NumPy central differences", fd_err)
    print(f"{nm}: weighted grad vs pure-JAX max scaled {max(errors.values()):.3e} (tol {GRAD_TOL[_DT]:.0e}); "
          f"vs central differences {fd_err:.3e} (tol {GRAD_FD_TOL[_DT]:.0e})", flush=True)

    # exact structure of the unit-weight gradient: the number of times each entry lies on an argmax path
    gu = jax.grad(lambda m: jnp.sum(run(m)[jnp.asarray(rows)][:, 1:]))(jin)
    gw, g0 = np.asarray(gu["W"], dtype=np.float64), np.asarray(gu["D0"], dtype=np.float64)
    tol = GRAD_TOL[_DT]
    for n, g in (("W", gw), ("D0", g0)):
        assert np.all(np.isfinite(g)) and np.all(g > -tol) and np.all(np.abs(g - np.round(g)) < tol), (nm, n, "not non-negative integers", g.tolist())
    assert np.all(gw[np.isneginf(base["W"])] == 0) and np.all(g0[np.isneginf(base["D0"])] == 0), (nm, "gradient on -inf cells")
    n_terms = int(np.isfinite(want[rows][:, 1:]).sum())
    assert abs(g0.sum() - n_terms) < tol and np.all(g0[[i for i in range(len(d0)) if i not in rows]] == 0), (nm, "D0 path count", g0.tolist(), n_terms)
    fin_w = np.isfinite(base["W"])
    assert gw[fin_w].max() > 0 and (gw[fin_w] == 0).any(), (nm, "trivial W gradient", gw.tolist())
    print(f"{nm}: unit-weight gradient is integer path counts: W in [{gw.min():.0f}, {gw.max():.0f}] "
          f"(sum {gw.sum():.0f}, {int((gw[fin_w] == 0).sum())} finite cells off every argmax path), "
          f"D0 = {g0.tolist()} (sum {g0.sum():.0f} = {n_terms} finite loss terms), exactly 0 on -inf cells", flush=True)


# Inlined-projection fixtures -> the original they must agree with. `*_inl`: `Kn` / `Vn` removed, their right-hand sides
# written into the `Kh` / `Vh` recurrences (a contraction over `i` inside the scan step); `*_qinl`: `Qr` inlined as well.
KV_INL_BASE = {"kv_nat_inl": "kv_nat", "kv_nat_inl_win": "kv_nat_win", "kv_nat_qinl": "kv_nat", "kv_mh_inl": "kv_mh",
               "kv_nrm_inl": "kv_nrm", "kv_l2_inl": "kv_l2"}


def kv_shape_outputs(nm: str, fx: dict, stem: str) -> tuple:
    """Assert the exported tensors and the number of top-level plan nodes of a KV-cache fixture for its shape and return
    the output names the numpy model is checked on. Original: `Kn`, `Vn`, `Qr` and the scan (4 nodes); `*_inl`: no `Kn` /
    `Vn` (`Qr` and the scan, 2 nodes); `*_qinl`: no `Kn` / `Vn` / `Qr` (the scan alone)."""
    qinl, inl = stem.endswith("_qinl"), "_inl" in stem or stem.endswith(("_qinl", "_empty"))
    names = ("Y", "Qr", "Kh", "Vh", "Kn", "Vn")
    gone = ({"Kn", "Vn"} if inl else set()) | ({"Qr"} if qinl else set())
    assert set(fx["expected"]) == set(names) - gone, (nm, "exported tensors", sorted(fx["expected"]))
    assert len(fx["plan"]["nodes"]) == 4 - 2 * inl - qinl, (nm, "top-level plan nodes", len(fx["plan"]["nodes"]))
    return tuple(n for n in names if n not in gone)


def kv_inl_equal(by: dict, sfx: str, stems) -> None:
    """Every inlined fixture among `stems` computes the same eager `Y` as its original (`KV_INL_BASE`) within MODEL_TOL."""
    for inl, base in KV_INL_BASE.items():
        if inl in stems:
            a, b = (np.asarray(conv_views(by, n + sfx)["eager"]["Y"], dtype=np.float64) for n in (inl, base))
            gap = float(np.max(np.abs(a - b) / np.maximum(1.0, np.abs(b))))
            assert gap < MODEL_TOL[_DT], (inl + sfx, "inlined projections must compute the same Y as " + base, gap)
            print(f"{inl}{sfx} vs {base}{sfx} (eager Y): scaled gap {gap:.3e} (tol {MODEL_TOL[_DT]:.0e})", flush=True)


KV_NAT_LIVE = {"kv_nat": lambda s, t: s <= t, "kv_nat_inl": lambda s, t: s <= t,
               "kv_nat_qinl": lambda s, t: s <= t, "kv_nat_win": lambda s, t: s <= t and s > t - 3,
               "kv_nat_inl_win": lambda s, t: s <= t and s > t - 3,
               "kv_nat_empty": lambda s, t: s <= t}


def np_kv_nat(inp: dict, live) -> dict:
    """Float64 reference of `kv_nat` and its variants (`kv_nat_inl`, `kv_nat_qinl`, `kv_nat_win`, `kv_nat_inl_win`), from the exported inputs only: slot 0 of the key/value history is
    K0/V0, slot s+1 is Wk X[s] / Wv X[s]; Y[:, 0] = Y0 and Y[:, t+1] = sum over the live slots s of
    softmax_s(Kh[:, s] . (Wq X[t])) Vh[:, s], the softmax taken over the live slots only. `live(s, t)` from the English. Without K0 / V0 in `inp` (`kv_nat_empty`, base `∅`) slot 0 is
    zeros: a sink that scores 0, holds the value 0 and still takes softmax weight."""
    X, Wq, Wk, Wv = (np.asarray(inp[n], dtype=np.float64) for n in ("X", "Wq", "Wk", "Wv"))
    n_t = X.shape[0]
    k0 = np.asarray(inp["K0"], dtype=np.float64) if "K0" in inp else np.zeros(Wk.shape[0])  # no K0 / V0 export: the empty marker (zeros)
    v0 = np.asarray(inp["V0"], dtype=np.float64) if "V0" in inp else np.zeros(Wv.shape[0])
    kh = np.concatenate([k0[None], X[:n_t - 1] @ Wk.T])
    vh = np.concatenate([v0[None], X[:n_t - 1] @ Wv.T])
    y = np.zeros((Wv.shape[0], n_t))
    y[:, 0] = np.asarray(inp["Y0"], dtype=np.float64)
    for t in range(n_t - 1):
        slots = [s for s in range(n_t) if live(s, t)]
        if slots:
            p = np_softmax_last(np.array([kh[s] @ (Wq @ X[t]) for s in slots]))
            for w, s in zip(p, slots):
                y[:, t + 1] += w * vh[s]
    return dict(Y=y, Kn=X @ Wk.T, Vn=X @ Wv.T, Qr=X @ Wq.T, Kh=kh.T, Vh=vh.T)


def kv_nat_pins(by: dict, sfx: str) -> None:
    """`kv_nat` / `kv_nat_win` and their inlined-projection variants `kv_nat_inl`, `kv_nat_inl_win`, `kv_nat_qinl`, and `kv_nat_empty` (`kv_nat_inl` with the slot-0 base `∅`, no K0 / V0): the natural softmax
    KV cache WITH values (`*_inl` have the key / value projections inlined into the history recurrences, so no `Kn` / `Vn`
    export and no top-level projection nodes; `kv_nat_qinl` also inlines `Qr`, so the scan is the only top-level node). `Pa[s.] := softmax(where live)(Kh . Qr)` then
    `Yo[v] := Pa[s] . [live] . Vh[v, s]`; the Iverson factor on the value read changes no finite value (Pa is 0 off the mask)
    and exists only for the guard certificate. Pins: the softmax mask table and the Iverson include table equal the
    definition (step-major), Lean/eager/jit values against `np_kv_nat`, non-vacuity against wrong guards and against each
    other, and gradients (finite, eager = jit = pure-JAX model, and NumPy central differences)."""
    def scaled(a, b):
        a, b = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
        return float(np.max(np.abs(a - b) / np.maximum(1.0, np.abs(b))))

    ins = {}
    for stem in KV_NAT_LIVE:
        nm, live = stem + sfx, KV_NAT_LIVE[stem]
        fx = by[nm]
        inp = ins[stem] = {n: lean_array(e) for n, e in fx["inputs"].items()}
        # `kv_nat_empty` has the slot-0 base `Kh[k, 0] := ∅` / `Vh[v, 0] := ∅`: no K0 / V0 input, slot 0 is zeros
        assert set(inp) == {"X", "Wq", "Wk", "Wv", "Y0"} | ({"K0", "V0"} if not stem.endswith("_empty") else set()) and all(
            np.all(np.isfinite(a)) for a in inp.values()), (nm, sorted(inp))
        outs = kv_shape_outputs(nm, fx, stem)
        scans = [n for n in fx["plan"]["nodes"] if n.get("kind") == "scan"]
        assert len(scans) == 1, nm
        sc = scans[0]
        aw = [n for n in sc["step"]["nodes"] if n.get("kind") == "axiswise"]
        assert sc["step_count"] == 5 and len(aw) == 1 and aw[0].get("mask_context_rank") == 1, nm
        assert aw[0]["include"] == [int(live(s, t)) for t in range(5) for s in range(6)], (nm, "softmax mask table")
        ivs = [(t["iteration_shape"], fac["include"]) for n in sc["step"]["nodes"] for t in n.get("terms", [])
               for fac in t["factors"] if fac.get("tag") == "iverson"]
        (shape, inc), = ivs  # the Yo value read, stacked step-major over (t, v, s)
        assert shape == [5, 2, 6], (nm, shape)
        assert inc == [int(live(s, t)) for t in range(5) for _v in range(2) for s in range(6)], (nm, "Iverson include table")
        want = np_kv_nat(inp, live)
        for who, out in conv_views(by, nm).items():
            for n in outs:
                check_np(nm, who, n, out[n], want[n])
        alts = {"coordinate-0 guard": lambda s, t: s == 0, "no guard (full history)": lambda s, t: True,
                "strict s < t": lambda s, t: s < t}
        if stem.endswith("_empty"):  # slot 0 is a SINK: zero key (score 0), zero value, still takes softmax weight (`s <= t` includes it)
            alts["sink slot 0 dropped (1 <= s <= t)"] = lambda s, t: 1 <= s <= t
            kh0, vh0 = (np.asarray(conv_views(by, nm)["eager"][n])[:, 0] for n in ("Kh", "Vh"))
            assert np.all(kh0 == 0) and np.all(vh0 == 0), (nm, "slot 0 is not the empty base", kh0, vh0)
        if stem.endswith("_win"):  # the window cuts nonzero history: the unwindowed prefix and a 2-slot window must differ
            alts["unwindowed prefix s <= t"] = KV_NAT_LIVE["kv_nat"]
            alts["window 2 (s > t - 2)"] = lambda s, t: s <= t and s > t - 2
        for label, alt in alts.items():
            gap = scaled(np_kv_nat(inp, alt)["Y"], want["Y"])
            assert gap > 1e-2, (nm, "vacuous reference", label, gap)
            print(f"{nm}: non-vacuity gap vs {label}: {gap:.3e}", flush=True)
        y = conv_views(by, nm)["eager"]["Y"]
        assert np.all(y[:, 0] == inp["Y0"]) and float(np.max(np.abs(y[:, 1:]))) > 0, nm
        print_conv_stats(nm)
    assert all(np.array_equal(ins["kv_nat"][n], ins[o][n]) for o in ins for n in ins[o]), "inputs differ"
    kv_inl_equal(by, sfx, ins)
    a, b = (np.asarray(conv_views(by, n + sfx)["eager"]["Y"], dtype=np.float64) for n in ("kv_nat_empty", "kv_nat_inl"))
    gap = float(np.max(np.abs(a - b) / np.maximum(1.0, np.abs(b))))
    assert gap > 1e-2, ("kv_nat_empty" + sfx, "indistinguishable from kv_nat_inl, whose slot 0 is K0 / V0", gap)
    print(f"kv_nat_empty{sfx} vs kv_nat_inl{sfx} (eager Y; zero slot 0 against K0 / V0): scaled gap {gap:.3e}", flush=True)
    gap = scaled(conv_views(by, "kv_nat_win" + sfx)["eager"]["Y"], conv_views(by, "kv_nat" + sfx)["eager"]["Y"])
    assert gap > 1e-2, ("kv_nat_win" + sfx, "indistinguishable from kv_nat", gap)
    print(f"kv_nat_win{sfx} vs kv_nat{sfx} (eager Y): scaled gap {gap:.3e}", flush=True)

    # ---- gradients: jax.grad of the emitted scan vs a pure-JAX model and NumPy central differences -------------------
    cw = np.asarray([[0.7, -0.3, 0.9, -1.1, 0.5], [-1.1, 0.8, -0.6, 0.4, 1.3]], dtype=NDT)
    all_names = ("X", "Wq", "Wk", "Wv", "K0", "V0")

    def hand(m, live):
        kh = [m["K0"] if "K0" in m else jnp.zeros(m["Wk"].shape[0], JDT)] + [m["Wk"] @ m["X"][s] for s in range(5)]
        vh = [m["V0"] if "V0" in m else jnp.zeros(m["Wv"].shape[0], JDT)] + [m["Wv"] @ m["X"][s] for s in range(5)]
        cols = [jnp.zeros(2, JDT)]
        for t in range(5):
            slots = [s for s in range(6) if live(s, t)]
            p = jax.nn.softmax(jnp.stack([jnp.dot(kh[s], m["Wq"] @ m["X"][t]) for s in slots]))
            cols.append(sum((p[i] * vh[s] for i, s in enumerate(slots)), jnp.zeros(2, JDT)))
        return jnp.stack(cols, axis=1)

    for stem, live in KV_NAT_LIVE.items():
        nm, inp = stem + sfx, ins[stem]
        names = tuple(n for n in all_names if n in inp)
        plan = by[nm]["plan"]
        jin = {n: jnp.asarray(a) for n, a in inp.items()}
        model_in = {n: jin[n] for n in names}
        grad_plan = jax.grad(lambda m: jnp.sum(cw * rt.run_named(plan, {**jin, **m}, JDT)["Y"][:, 1:6]))
        ref = jax.grad(lambda m: jnp.sum(cw * hand(m, live)[:, 1:6]))(model_in)
        errors = {}
        for who, g in (("eager", grad_plan(model_in)), ("jit", jax.jit(grad_plan)(model_in))):
            assert all(np.all(np.isfinite(np.asarray(v))) for v in g.values()), (nm, who, "non-finite gradient")
            for n in names:
                assert float(np.max(np.abs(np.asarray(ref[n])))) > 0, (nm, n, "vacuous gradient")
                errors[(who, n)] = scaled(g[n], ref[n])
                assert errors[(who, n)] < GRAD_TOL[_DT], (nm, who, n, "gradient vs pure-JAX", errors[(who, n)])
        base = {n: inp[n].astype(np.float64) for n in names}
        rest = {n: a for n, a in inp.items() if n not in names}
        cw64 = cw.astype(np.float64)
        loss_np = lambda m: float(np.sum(cw64 * np_kv_nat({**rest, **m}, live)["Y"][:, 1:6]))
        rng = np.random.default_rng(11)
        g_eager = grad_plan(model_in)
        fd_err = 0.0
        for n in names:
            d = {m: (rng.standard_normal(base[m].shape) if m == n else np.zeros_like(base[m])) for m in names}
            eps = 1e-6
            fd = (loss_np({m: base[m] + eps * d[m] for m in base}) - loss_np({m: base[m] - eps * d[m] for m in base})) / (2 * eps)
            dot = float(np.sum(np.asarray(g_eager[n], dtype=np.float64) * d[n]))
            assert abs(dot) > 0, (nm, n, "vacuous directional derivative")
            fd_err = max(fd_err, abs(fd - dot) / max(1.0, abs(dot)))
            assert fd_err < GRAD_FD_TOL[_DT], (nm, n, "gradient vs NumPy central differences", fd_err)
        print(f"{nm}: grad vs pure-JAX max scaled {max(errors.values()):.3e} (tol {GRAD_TOL[_DT]:.0e}); "
              f"grad vs FD {fd_err:.3e} (tol {GRAD_FD_TOL[_DT]:.0e})", flush=True)


KV_NORM_FN = {"kv_nrm": "normalize", "kv_l2": "l2normalize", "kv_nrm_win": "normalize", "kv_l2_win": "l2normalize",
              "kv_nrm_inl": "normalize", "kv_l2_inl": "l2normalize"}
KV_NORM_LIVE = {"kv_nrm": lambda s, t: s <= t, "kv_l2": lambda s, t: s <= t,
                "kv_nrm_win": lambda s, t: s <= t and s > t - 3, "kv_l2_win": lambda s, t: s <= t and s > t - 3,
                "kv_nrm_inl": lambda s, t: s <= t, "kv_l2_inl": lambda s, t: s <= t}


def np_axis_row(fn: str, z):
    """One masked row over its LIVE entries only (masked entries are 0 outside this function), as `LeanNCD.Eval.Nonlin`
    states it: normalize = z / sum z, l2normalize = z / sqrt(sum z^2), softmax; a zero-sum / zero-norm row is zeros."""
    if fn == "softmax":
        return np_softmax_last(z)
    s = float(np.sum(z)) if fn == "normalize" else float(np.sqrt(np.sum(z * z)))
    return z / s if s != 0.0 else np.zeros_like(z)


def np_kv_norm(inp: dict, fn: str, live=lambda s, t: s <= t) -> dict:
    """Float64 reference of `kv_nrm`/`kv_l2` (and, with fn="softmax", of `kv_nat`), from the exported inputs only: slot 0 of
    the key/value history is K0/V0, slot s+1 is Wk X[s] / Wv X[s]; Y[:, 0] = Y0 and Y[:, t+1] = sum over the live slots s of
    row_fn(Kh[:, s] . (Wq X[t]) over the live slots)[s] Vh[:, s]; masked entries are zero and the row function sees the live
    slots only."""
    X, Wq, Wk, Wv = (np.asarray(inp[n], dtype=np.float64) for n in ("X", "Wq", "Wk", "Wv"))
    n_t = X.shape[0]
    kh = np.concatenate([np.asarray(inp["K0"], dtype=np.float64)[None], X[:n_t - 1] @ Wk.T])
    vh = np.concatenate([np.asarray(inp["V0"], dtype=np.float64)[None], X[:n_t - 1] @ Wv.T])
    y = np.zeros((Wv.shape[0], n_t))
    y[:, 0] = np.asarray(inp["Y0"], dtype=np.float64)
    for t in range(n_t - 1):
        slots = [s for s in range(n_t) if live(s, t)]
        if slots:
            p = np_axis_row(fn, np.array([kh[s] @ (Wq @ X[t]) for s in slots]))
            for w, s in zip(p, slots):
                y[:, t + 1] += w * vh[s]
    return dict(Y=y, Kn=X @ Wk.T, Vn=X @ Wv.T, Qr=X @ Wq.T, Kh=kh.T, Vh=vh.T)


def kv_norm_pins(by: dict, sfx: str) -> None:
    """`kv_nrm` / `kv_l2` (and `kv_nrm_inl` / `kv_l2_inl` with the projections inlined): `kv_nat` with `normalize(where s <= t)` / `l2normalize(where s <= t)` as the masked producer and the
    SHORT spelling `Yo[v] := Pa[s] . Vh[v, s]`. Masked entries of both are exactly 0 in the reference semantics, so
    `propagateStepMasks` supplies the value guard. Pins: exactly one axiswise node with the expected `fn` and the row-major
    `[step, s]` table of `s <= t`; exactly one Iverson factor (the PROPAGATED guard, absent from the source) whose include
    table is the same; Lean/eager/jit values against `np_kv_norm`; conditioning of the inputs (every live sum / norm well away
    from 0); non-vacuity against softmax, no guard, strict `s < t` and between the two fixtures. Gradients are not pinned.
    `kv_nrm_win` / `kv_l2_win` replace the mask by the 3-slot window `s <= t and s > t - 3` of `kv_nat_win` and get the same
    pins (window tables, `live` = the window in the numpy model), with the causal mask `s <= t` in place of `s < t` as an
    alternative: a pure causal mask only hides unwritten (zero) history cells, so it is value-invisible to the row sum / norm,
    while the window hides WRITTEN slots: a runtime that applies the step mask neither to the preactivation nor to the
    row function produces different values (either one alone gives the same values)."""
    def scaled(a, b):
        a, b = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
        return float(np.max(np.abs(a - b) / np.maximum(1.0, np.abs(b))))

    ys = {}
    for stem, fn in KV_NORM_FN.items():
        live = KV_NORM_LIVE[stem]
        nm = stem + sfx
        fx = by[nm]
        inp = {n: lean_array(e) for n, e in fx["inputs"].items()}
        assert set(inp) == {"X", "Wq", "Wk", "Wv", "K0", "V0", "Y0"} and all(np.all(np.isfinite(a)) for a in inp.values()), nm
        outs = kv_shape_outputs(nm, fx, stem)
        scans = [n for n in fx["plan"]["nodes"] if n.get("kind") == "scan"]
        assert len(scans) == 1, nm
        sc = scans[0]
        aw = [n for n in sc["step"]["nodes"] if n.get("kind") == "axiswise"]
        assert sc["step_count"] == 5 and len(aw) == 1 and aw[0].get("mask_context_rank") == 1, nm
        assert aw[0]["fn"] == fn, (nm, "axiswise fn", aw[0]["fn"])
        assert aw[0]["include"] == [int(live(s, t)) for t in range(5) for s in range(6)], (nm, fn, "mask table")
        ivs = [(t["iteration_shape"], fac["include"]) for n in sc["step"]["nodes"] for t in n.get("terms", [])
               for fac in t["factors"] if fac.get("tag") == "iverson"]
        (shape, inc), = ivs  # the PROPAGATED guard on the Yo value read, stacked step-major over (t, v, s)
        assert shape == [5, 2, 6], (nm, shape)
        assert inc == [int(live(s, t)) for t in range(5) for _v in range(2) for s in range(6)], (nm, "Iverson include table")
        want = np_kv_norm(inp, fn, live)
        for who, out in conv_views(by, nm).items():
            for n in outs:
                check_np(nm, who, n, out[n], want[n])
        # conditioning: the stored scores of every live row, from the exported inputs
        X, Wq, Wk = (np.asarray(inp[n], dtype=np.float64) for n in ("X", "Wq", "Wk"))
        kh = np.concatenate([np.asarray(inp["K0"], dtype=np.float64)[None], X[:5] @ Wk.T])
        rows = [np.array([kh[s] @ (Wq @ X[t]) for s in range(6) if live(s, t)]) for t in range(5)]
        cond = min(abs(float(r.sum())) if fn == "normalize" else float(np.sqrt(np.sum(r * r))) for r in rows)
        assert cond > 0.2, (nm, "ill-conditioned live row", cond)
        print(f"{nm}: min over steps of |live sum| (normalize) / live L2 norm (l2normalize): {cond:.4f}", flush=True)
        alts = {"softmax producer": ("softmax", live), "no guard (full history)": (fn, lambda s, t: True)}
        if stem.endswith("_win"):
            alts["plain causal mask s <= t"] = (fn, lambda s, t: s <= t)
        else:
            alts["strict s < t"] = (fn, lambda s, t: s < t)
        for label, (afn, alive) in alts.items():
            gap = scaled(np_kv_norm(inp, afn, alive)["Y"], want["Y"])
            assert gap > 1e-2, (nm, "vacuous reference", label, gap)
            print(f"{nm}: non-vacuity gap vs {label}: {gap:.3e}", flush=True)
        y = ys[stem] = conv_views(by, nm)["eager"]["Y"]
        assert np.all(y[:, 0] == inp["Y0"]) and float(np.max(np.abs(y[:, 1:]))) > 0, nm
        print_conv_stats(nm)
    kv_inl_equal(by, sfx, ys)
    for suf in ("", "_win", "_inl"):
        gap = scaled(ys["kv_l2" + suf], ys["kv_nrm" + suf])
        assert gap > 1e-2, ("kv_l2" + suf + sfx, "indistinguishable from kv_nrm" + suf, gap)
        print(f"kv_l2{suf}{sfx} vs kv_nrm{suf}{sfx} (eager Y): scaled gap {gap:.3e}", flush=True)


KV_MH_LIVE = {"kv_mh": lambda s, t, h: s <= t, "kv_mh_inl": lambda s, t, h: s <= t,
              "kv_mh_dep": lambda s, t, h: s <= t and (h == 0 or t - s < 2)}


def np_kv_mh(inp: dict, live) -> dict:
    """Float64 reference of `kv_mh`/`kv_mh_dep` (two heads), from the exported inputs only: per head h, slot 0 of the
    key/value history is K0[h]/V0[h], slot s+1 is Wk[h] X[s] / Wv[h] X[s]; Y[h, :, 0] = Y0[h] and Y[h, :, t+1] = sum over
    the live slots s (for that head) of softmax_s(Kh[h, s] . (Wq[h] X[t])) Vh[h, :, s], the softmax over the live slots
    only. `live(s, t, h)` from the English."""
    X, Wq, Wk, Wv = (np.asarray(inp[n], dtype=np.float64) for n in ("X", "Wq", "Wk", "Wv"))
    n_t, n_h = X.shape[0], Wq.shape[0]
    kn, vn, qr = (np.einsum("hki,ti->thk", w, X) for w in (Wk, Wv, Wq))  # [t, h, k|v]
    kh = np.concatenate([np.asarray(inp["K0"], dtype=np.float64)[None], kn[:n_t - 1]])  # [slot, h, k]
    vh = np.concatenate([np.asarray(inp["V0"], dtype=np.float64)[None], vn[:n_t - 1]])  # [slot, h, v]
    y = np.zeros((n_h, Wv.shape[1], n_t))
    y[:, :, 0] = np.asarray(inp["Y0"], dtype=np.float64)
    for t in range(n_t - 1):
        for h in range(n_h):
            slots = [s for s in range(n_t) if live(s, t, h)]
            if slots:
                p = np_softmax_last(np.array([kh[s, h] @ qr[t, h] for s in slots]))
                for w, s in zip(p, slots):
                    y[h, :, t + 1] += w * vh[s, h]
    return dict(Y=y, Kn=kn, Vn=vn, Qr=qr, Kh=kh.transpose(1, 2, 0), Vh=vh.transpose(1, 2, 0))


def kv_mh_pins(by: dict, sfx: str) -> None:
    """`kv_mh` / `kv_mh_dep` (and `kv_mh_inl`, `kv_mh` with the projections inlined): the multi-head natural softmax KV cache, the first fixtures whose step-mask row is read
    at masked-shape rank 2 (`[h, s]`, 12 entries per step). `kv_mh`'s mask `s <= t` ignores the head; `kv_mh_dep`'s is
    `s <= t and (h == 0 or t - s < 2)`. Pins: the softmax mask table is the row-major `[step, h, s]` table of the
    definition and its masked shape is `[2, 6]`; the Iverson include table of the value read (iteration `[t, h, v, s]`)
    equals the definition; Lean/eager/jit values against `np_kv_mh`; head separation (head 0 of `kv_mh_dep` equals head 0
    of `kv_mh` exactly, head 1 differs); non-vacuity against wrong guards and against the SAME table read in the wrong
    (`[s, h]`, transposed) layout; gradients (eager = jit = pure-JAX model, and NumPy central differences)."""
    def scaled(a, b):
        a, b = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
        return float(np.max(np.abs(a - b) / np.maximum(1.0, np.abs(b))))

    def transposed(live):  # the table row read as a (6, 2) array and transposed: entry [h, s] = row[s * 2 + h]
        return lambda s, t, h: live((s * 2 + h) % 6, t, (s * 2 + h) // 6)

    ins = {}
    for stem, live in KV_MH_LIVE.items():
        nm = stem + sfx
        fx = by[nm]
        inp = ins[stem] = {n: lean_array(e) for n, e in fx["inputs"].items()}
        assert set(inp) == {"X", "Wq", "Wk", "Wv", "K0", "V0", "Y0"} and all(np.all(np.isfinite(a)) for a in inp.values()), nm
        assert inp["Wq"].shape == (2, 4, 3) and inp["Wv"].shape == (2, 3, 3), nm
        outs = kv_shape_outputs(nm, fx, stem)
        scans = [n for n in fx["plan"]["nodes"] if n.get("kind") == "scan"]
        assert len(scans) == 1, nm
        sc = scans[0]
        aw = [n for n in sc["step"]["nodes"] if n.get("kind") == "axiswise"]
        assert sc["step_count"] == 5 and len(aw) == 1 and aw[0].get("mask_context_rank") == 1, nm
        assert aw[0]["shape"] == [2, 6], (nm, "masked shape", aw[0]["shape"])
        assert aw[0]["include"] == [int(live(s, t, h)) for t in range(5) for h in range(2) for s in range(6)], (nm, "softmax mask table")
        ivs = [(t["iteration_shape"], fac["include"]) for n in sc["step"]["nodes"] for t in n.get("terms", [])
               for fac in t["factors"] if fac.get("tag") == "iverson"]
        (shape, inc), = ivs  # the Yo value read, stacked step-major over (t, h, v, s)
        assert shape == [5, 2, 3, 6], (nm, shape)
        assert inc == [int(s <= t) for t in range(5) for _h in range(2) for _v in range(3) for s in range(6)], (nm, "Iverson include table")
        want = np_kv_mh(inp, live)
        for who, out in conv_views(by, nm).items():
            for n in outs:
                check_np(nm, who, n, out[n], want[n])
        alts = {"coordinate-0 guard": lambda s, t, h: s == 0, "no guard (full history)": lambda s, t, h: True,
                "strict s < t": lambda s, t, h: s < t, "table in the wrong layout (transposed)": transposed(live)}
        for label, alt in alts.items():
            gap = scaled(np_kv_mh(inp, alt)["Y"], want["Y"])
            assert gap > 1e-2, (nm, "vacuous reference", label, gap)
            print(f"{nm}: non-vacuity gap vs {label}: {gap:.3e}", flush=True)
        y = conv_views(by, nm)["eager"]["Y"]
        assert np.all(y[:, :, 0] == inp["Y0"]) and float(np.max(np.abs(y[:, :, 1:]))) > 0, nm
        print_conv_stats(nm)
    assert all(np.array_equal(ins["kv_mh"][n], ins[o][n]) for o in ins for n in ins["kv_mh"]), "inputs differ"
    kv_inl_equal(by, sfx, ins)
    y_mh, y_dep = (conv_views(by, s + sfx)["eager"]["Y"] for s in ("kv_mh", "kv_mh_dep"))
    assert np.array_equal(y_dep[0], y_mh[0]), ("kv_mh_dep" + sfx, "head 0 differs from kv_mh head 0")
    gap = scaled(y_dep[1], y_mh[1])
    assert gap > 1e-2, ("kv_mh_dep" + sfx, "head 1 indistinguishable from kv_mh head 1", gap)
    print(f"kv_mh_dep{sfx} vs kv_mh{sfx} (eager Y): head 0 bit-equal, head 1 scaled gap {gap:.3e}", flush=True)

    # ---- gradients: jax.grad of the emitted scan vs a pure-JAX model and NumPy central differences -------------------
    cw = np.asarray([[[0.7, -0.3, 0.9, -1.1, 0.5], [-1.1, 0.8, -0.6, 0.4, 1.3], [0.2, 0.6, -0.8, 1.0, -0.4]],
                     [[-0.5, 1.2, 0.3, -0.9, 0.8], [0.9, -0.7, 1.1, 0.1, -1.2], [-0.3, 0.5, 0.7, -1.3, 0.6]]], dtype=NDT)
    names = ("X", "Wq", "Wk", "Wv", "K0", "V0")

    def hand(m, live):
        kh = [m["K0"]] + [jnp.einsum("hki,i->hk", m["Wk"], m["X"][s]) for s in range(5)]
        vh = [m["V0"]] + [jnp.einsum("hvi,i->hv", m["Wv"], m["X"][s]) for s in range(5)]
        cols = [jnp.zeros((2, 3), JDT)]
        for t in range(5):
            q = jnp.einsum("hki,i->hk", m["Wq"], m["X"][t])
            heads = []
            for h in range(2):
                slots = [s for s in range(6) if live(s, t, h)]
                p = jax.nn.softmax(jnp.stack([jnp.dot(kh[s][h], q[h]) for s in slots]))
                heads.append(sum((p[i] * vh[s][h] for i, s in enumerate(slots)), jnp.zeros(3, JDT)))
            cols.append(jnp.stack(heads))
        return jnp.stack(cols, axis=2)

    for stem, live in KV_MH_LIVE.items():
        nm, inp = stem + sfx, ins[stem]
        plan = by[nm]["plan"]
        jin = {n: jnp.asarray(a) for n, a in inp.items()}
        model_in = {n: jin[n] for n in names}
        grad_plan = jax.grad(lambda m: jnp.sum(cw * rt.run_named(plan, {**jin, **m}, JDT)["Y"][:, :, 1:6]))
        ref = jax.grad(lambda m: jnp.sum(cw * hand(m, live)[:, :, 1:6]))(model_in)
        errors = {}
        for who, g in (("eager", grad_plan(model_in)), ("jit", jax.jit(grad_plan)(model_in))):
            assert all(np.all(np.isfinite(np.asarray(v))) for v in g.values()), (nm, who, "non-finite gradient")
            for n in names:
                assert float(np.max(np.abs(np.asarray(ref[n])))) > 0, (nm, n, "vacuous gradient")
                errors[(who, n)] = scaled(g[n], ref[n])
                assert errors[(who, n)] < GRAD_TOL[_DT], (nm, who, n, "gradient vs pure-JAX", errors[(who, n)])
        base = {n: inp[n].astype(np.float64) for n in names}
        rest = {n: a for n, a in inp.items() if n not in names}
        cw64 = cw.astype(np.float64)
        loss_np = lambda m: float(np.sum(cw64 * np_kv_mh({**rest, **m}, live)["Y"][:, :, 1:6]))
        rng = np.random.default_rng(11)
        g_eager = grad_plan(model_in)
        fd_err = 0.0
        for n in names:
            d = {m: (rng.standard_normal(base[m].shape) if m == n else np.zeros_like(base[m])) for m in names}
            eps = 1e-6
            fd = (loss_np({m: base[m] + eps * d[m] for m in base}) - loss_np({m: base[m] - eps * d[m] for m in base})) / (2 * eps)
            dot = float(np.sum(np.asarray(g_eager[n], dtype=np.float64) * d[n]))
            assert abs(dot) > 0, (nm, n, "vacuous directional derivative")
            fd_err = max(fd_err, abs(fd - dot) / max(1.0, abs(dot)))
            assert fd_err < GRAD_FD_TOL[_DT], (nm, n, "gradient vs NumPy central differences", fd_err)
        print(f"{nm}: grad vs pure-JAX max scaled {max(errors.values()):.3e} (tol {GRAD_TOL[_DT]:.0e}); "
              f"grad vs FD {fd_err:.3e} (tol {GRAD_FD_TOL[_DT]:.0e})", flush=True)


def kv_nat_zero_pins(by: dict, sfx: str) -> None:
    """`kv_nat_zero`: one token (`iter t = 1`, `axis s = 1`) with a step-only relu, a scan with ZERO steps.
    The runtime validates static step metadata without executing the step, then returns the base overlay
    (`Y = Y0`, `Kh = K0`, `Vh = V0`). Pins: the emitted scan has `step_count == 0` and every
    step-block include table (the softmax mask and the Iverson factor) is EMPTY; Y/Kh/Vh are the base values EXACTLY in
    all three views; the other exports match the `kv_nat` numpy model (which yields no step for one token)."""
    nm = "kv_nat_zero" + sfx
    fx = by[nm]
    inp = {n: lean_array(e) for n, e in fx["inputs"].items()}
    assert set(inp) == {"X", "Wq", "Wk", "Wv", "K0", "V0", "Y0"} and inp["X"].shape == (1, 3), nm
    assert all(np.all(np.isfinite(a)) for a in inp.values()) and float(np.max(np.abs(inp["V0"]))) > 0, nm
    (sc,) = [n for n in fx["plan"]["nodes"] if n.get("kind") == "scan"]
    assert sc["step_count"] == 0, (nm, "not a zero-step scan", sc["step_count"])
    assert [n["fn"] for n in sc["step"]["nodes"] if n.get("kind") == "pointwise"] == ["relu"], nm
    assert all(w["index"] == [] for w in sc["step_writes"]), nm
    assert all(f["safe_index"] == [] and f["mask"] == []
               for n in sc["step"]["nodes"] for t in n.get("terms", []) for f in t["factors"]
               if f.get("tag", "read") == "read"), nm
    (aw,) = [n for n in sc["step"]["nodes"] if n.get("kind") == "axiswise"]
    assert aw["include"] == [] and aw.get("mask_context_rank") == 1, (nm, "softmax mask table", aw)
    ivs = [(t["iteration_shape"], fac["include"]) for n in sc["step"]["nodes"] for t in n.get("terms", [])
           for fac in t["factors"] if fac.get("tag") == "iverson"]
    assert ivs == [([0, 2, 1], [])], (nm, "Iverson include table", ivs)
    want = np_kv_nat(inp, KV_NAT_LIVE["kv_nat"])
    for who, out in conv_views(by, nm).items():
        for n in ("Y", "Kn", "Vn", "Qr", "Kh", "Vh"):
            check_np(nm, who, n, out[n], want[n])
        for n, base in (("Y", "Y0"), ("Kh", "K0"), ("Vh", "V0")):
            assert np.array_equal(np.asarray(out[n], dtype=np.float64), inp[base].astype(np.float64)[:, None]), (nm, who, n, "not the base value")
    print(f"{nm}: step_count 0, mask table {aw['include']}, Iverson table {ivs[0][1]} (shape {ivs[0][0]}); Y == Y0, Kh == K0, Vh == V0 exactly in lean/eager/jit", flush=True)
    print_conv_stats(nm)
    zero_scan_node_pins(by, sfx)
    zero_scan_capture_write_pins(by, sfx)


# The U-Net-in-a-scan fixtures: stem -> concatenation-skip variant (see the Lean comment of `unet1d_add_scan` / `unet1d_cat_scan`).
UNET_SCAN = {"unet1d_add_scan": False, "unet1d_cat_scan": True}


def scan_step_kinds(fx: dict) -> list:
    """Node kinds of the plan's single scan's STEP block (asserts there is exactly one top-level scan)."""
    scans = [n for n in fx["plan"]["nodes"] if n.get("kind") == "scan"]
    assert len(scans) == 1, (fx["name"], "expected exactly one scan node", len(scans))
    return [n.get("kind", "assign") for n in scans[0]["step"]["nodes"]]


def np_unet_scan(inp: dict, cat: bool, steps: int = 2, **wrong) -> dict:
    """Numpy loop model of `unet1d_add_scan` / `unet1d_cat_scan`: `steps` applications of the feed-forward `np_unet` step (the oracle of
    `unet1d_add` / `unet1d_cat`, unchanged) to the state, with the residual update `Z <- Z + Out`. The cat variant's split weights are
    re-joined into `unet1d_cat`'s `W3[g, l, z]` (`E1` half first). Returns the LAST step's intermediates and the state history `Z[o, c, t]`
    (`iter t = 3`: `Z` holds t = 0, 1, 2, so TWO steps run). `wrong` is passed to every `np_unet` step (the wrong models of the non-vacuity pins)."""
    f = {n: np.asarray(a, dtype=np.float64) for n, a in inp.items()}
    if cat:
        f["W3"] = np.concatenate([f["W3a"], f["W3b"]], axis=2)
    zs = [f["X"]]
    for _ in range(steps):
        out = np_unet(dict(f, X=zs[-1]), cat=cat, **wrong)
        zs.append(zs[-1] + out["Out"])
    out["Z"] = np.stack(zs, axis=-1)
    return out


def unet_scan_pins(by: dict, sfx: str) -> None:
    """Pins of the U-Net-in-a-scan fixtures. Structure: one scan whose step block holds exactly one scatter (the scratch `Up`); the cat
    variant's `W3a`/`W3b` are bitwise the halves of `unet1d_cat`'s `W3` and `Ones` is all ones. Values: every export (the last step's
    intermediates and the state history `Z`) on Lean, eager and jit against `np_unet_scan`. Non-vacuity: the skip dropped, and the
    transposed-convolution taps reversed (add) / the odd phase of the nearest-neighbour upsample written to the even row (cat)."""
    for stem, cat in UNET_SCAN.items():
        name = f"{stem}{sfx}"
        fx = by[name]
        fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
        kinds = scan_step_kinds(fx)
        assert kinds.count("scatter") == 1, (name, "the scan step must hold exactly one scatter", kinds)
        if cat:
            w3 = lean_array(by["unet1d_cat" + sfx]["inputs"]["W3"])
            assert np.array_equal(np.concatenate([fin["W3a"], fin["W3b"]], axis=2), w3), (name, "split weights are not the halves of W3")
            assert fin["Ones"].shape == (2,) and np.all(fin["Ones"] == 1.0), (name, fin["Ones"])
        want = np_unet_scan(fin, cat)
        views = conv_views(by, name)
        exports = sorted(views["lean"])
        assert "Z" in exports and set(exports) <= set(want), (name, exports)
        assert views["lean"]["Z"].shape == want["Z"].shape, (name, views["lean"]["Z"].shape)
        for who, outs in views.items():
            assert sorted(outs) == exports, (name, who, sorted(outs))
            for n in exports:
                check_np(name, who, n, outs[n], want[n])
        wrong = {"skip dropped": np_unet_scan(fin, cat, skip=False)}
        if cat:
            wrong["odd-phase upsample written to the even row"] = np_unet_scan(fin, True, up="odd-at-even")
        else:
            wrong["transposed-convolution taps reversed"] = np_unet_scan(fin, False, flip_up=True)
        gaps = {what: max(float(np.max(np.abs(want[n] - m[n]))) for n in exports) for what, m in wrong.items()}
        for what, g in gaps.items():
            assert g > 1e-2, (name, "the scan U-Net pin is indistinguishable from", what, g)
        print_conv_stats(name)
        print(f"  {name} step kinds {kinds}; exports {exports}; wrong-model gaps: " + ", ".join(f"{w} {g:.3e}" for w, g in gaps.items()))


# The 2-D U-Net-in-a-scan fixtures: stem -> concatenation-skip variant (see the Lean comment above `unet2dAddScanProg`).
UNET2D_SCAN = {"unet2d_add_scan": False, "unet2d_cat_scan": True}


def np_unet2d_scan(inp: dict, cat: bool, steps: int = 2, **wrong) -> dict:
    """Numpy loop model of `unet2d_add_scan` / `unet2d_cat_scan`: `steps` applications of the feed-forward `np_unet2d` step (the oracle of `unet2d_add` /
    `unet2d_cat`, unchanged) to the image state, with the residual update `Z <- Z + Out`. The cat variant's split weights are re-joined into
    `unet2d_cat`'s `W3[g, l, e, z]` (`E1` half first). Returns the LAST step's intermediates and the state history `Z[o, s, c, t]` (`iter t = 3`: TWO
    steps run). `wrong` is passed to every `np_unet2d` step."""
    f = {n: np.asarray(a, dtype=np.float64) for n, a in inp.items()}
    if cat:
        f["W3"] = np.concatenate([f["W3a"], f["W3b"]], axis=3)
    zs = [f["X"]]
    for _ in range(steps):
        out = np_unet2d(dict(f, X=zs[-1]), cat=cat, **wrong)
        zs.append(zs[-1] + out["Out"])
    out["Z"] = np.stack(zs, axis=-1)
    return out


def unet2d_scan_pins(by: dict, sfx: str) -> None:
    """Pins of the 2-D U-Net-in-a-scan fixtures. Structure: one scan whose step block holds exactly one scatter (the scratch `Up`, a MULTI-AXIS
    row `Up[2 * p + k, 2 * r + m, d]`); the cat variant's `W3a` / `W3b` are bitwise the halves of `unet2d_cat`'s `W3` and `Ones` is all ones.
    Values: every export on Lean, eager and jit against `np_unet2d_scan`. Non-vacuity: the skip dropped, the transposed convolution's window
    axes exchanged (add), the upsample written to the bottom-right cell of each block only (cat)."""
    for stem, cat in UNET2D_SCAN.items():
        name = f"{stem}{sfx}"
        fx = by[name]
        fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
        kinds = scan_step_kinds(fx)
        assert kinds.count("scatter") == 1, (name, "the scan step must hold exactly one scatter", kinds)
        scan = next(n for n in fx["plan"]["nodes"] if n.get("kind") == "scan")
        node = next(n for n in scan["step"]["nodes"] if n.get("kind") == "scatter")
        assert len(node["dest_shape"]) == 3 and node["dest_shape"][:2] == [8, 12], (name, node["dest_shape"])
        if cat:
            w3 = lean_array(by["unet2d_cat" + sfx]["inputs"]["W3"])
            assert np.array_equal(np.concatenate([fin["W3a"], fin["W3b"]], axis=3), w3), (name, "split weights are not the halves of W3")
            assert fin["Ones"].shape == (2, 2) and np.all(fin["Ones"] == 1.0), (name, fin["Ones"])
        want = np_unet2d_scan(fin, cat)
        views = conv_views(by, name)
        exports = sorted(views["lean"])
        assert "Z" in exports and set(exports) <= set(want), (name, exports)
        assert views["lean"]["Z"].shape == want["Z"].shape == (8, 12, 4, 3), (name, views["lean"]["Z"].shape)
        for who, outs in views.items():
            assert sorted(outs) == exports, (name, who, sorted(outs))
            for n in exports:
                check_np(name, who, n, outs[n], want[n])
        wrong = {"skip dropped": np_unet2d_scan(fin, cat, skip=False)}
        if cat:
            wrong["upsample at the bottom-right cell only"] = np_unet2d_scan(fin, True, up="odd-odd")
        else:
            wrong["transposed-convolution window axes exchanged"] = np_unet2d_scan(fin, False, swap_up=True)
        gaps = {what: max(float(np.max(np.abs(want[n] - m[n]))) for n in exports) for what, m in wrong.items()}
        for what, g in gaps.items():
            assert g > 1e-2, (name, "the 2-D scan U-Net pin is indistinguishable from", what, g)
        print_conv_stats(name)
        print(f"  {name} step kinds {kinds}; exports {exports}; wrong-model gaps: " + ", ".join(f"{w} {g:.3e}" for w, g in gaps.items()))


def np_scan_collide(inp: dict, steps: int = 2, fold: str = "sum") -> dict:
    """Numpy loop model of `scan_scratch_collide`: per step `E = Z[:p] We^T`, `R = relu(E)`, the overlapping placement `Up[p + j] += Wc[:, j] R[p]`
    folded with `np.add.at` (collisions SUM), `Y3 = Up Wy^T`, `Z <- Z + Y3`. `fold` builds the WRONG models of the non-vacuity pin (placement
    order p-major, j minor): "last" a colliding row keeps only its last write, "first" only its first, "once" colliding rows are not written
    at all (only a row hit by a single write lands: every cell is written at most once)."""
    f = {n: np.asarray(a, dtype=np.float64) for n, a in inp.items()}
    n_p, n_j = 4, f["Wc"].shape[1]
    rows = (np.arange(n_p)[:, None] + np.arange(n_j)[None, :]).reshape(-1)
    zs = [f["X0"]]
    for _ in range(steps):
        e = zs[-1][:n_p] @ f["We"].T
        r = np.maximum(e, 0.0)
        vals = np.einsum("djf,pf->pjd", f["Wc"], r).reshape(len(rows), -1)
        up = np.zeros((zs[-1].shape[0], vals.shape[1]))
        if fold == "sum":
            np.add.at(up, rows, vals)
        elif fold == "last":
            up[rows] = vals
        elif fold == "first":
            up[rows[::-1]] = vals[::-1]
        elif fold == "once":
            keep = np.bincount(rows)[rows] == 1
            up[rows[keep]] = vals[keep]
        else:
            raise ValueError(fold)
        y3 = up @ f["Wy"].T
        zs.append(zs[-1] + y3)
    return {"E": e, "R": r, "Up": up, "Y3": y3, "Z": np.stack(zs, axis=-1)}


def scan_collide_pins(by: dict, sfx: str) -> None:
    """Pins of `scan_scratch_collide`: one scan whose step holds one scatter; the EMITTED placement table (`dest_flat_index` of that node) really
    collides (rows written 2-3 times); every export on Lean, eager and jit equals the `np.add.at` model (collisions SUM); the wrong folds
    last-writer-wins, first-writer-wins and 'every cell written at most once' are models the pin rejects."""
    name = "scan_scratch_collide" + sfx
    fx = by[name]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    kinds = scan_step_kinds(fx)
    assert kinds.count("scatter") == 1, (name, kinds)
    scan = next(n for n in fx["plan"]["nodes"] if n.get("kind") == "scan")
    node = next(n for n in scan["step"]["nodes"] if n.get("kind") == "scatter")
    n_rows, row_size = node["dest_shape"]
    hits = np.bincount(np.asarray(node["dest_flat_index"]) // row_size, minlength=n_rows) // row_size  # writes per scratch row
    assert int(np.sum(hits > 1)) == 4 and int(hits.max()) == 3, (name, hits)
    want = np_scan_collide(fin)
    wrongs = {"last-writer-wins": np_scan_collide(fin, fold="last"), "first-writer-wins": np_scan_collide(fin, fold="first"),
              "colliding cells written once": np_scan_collide(fin, fold="once")}
    views = conv_views(by, name)
    exports = sorted(views["lean"])
    assert "Z" in exports and set(exports) <= set(want), (name, exports)
    for who, outs in views.items():
        assert sorted(outs) == exports, (name, who, sorted(outs))
        for n in exports:
            check_np(name, who, n, outs[n], want[n])
    gaps = {what: max(float(np.max(np.abs(want[n] - m[n]))) for n in exports) for what, m in wrongs.items()}
    for what, g in gaps.items():
        assert g > 1e-2, (name, "collision sum is indistinguishable from", what, g)
    print_conv_stats(name)
    print(f"  {name} step kinds {kinds}; exports {exports}; writes per scratch row {hits.tolist()}; wrong-model gaps: "
          + ", ".join(f"{w} {g:.3e}" for w, g in gaps.items()))


def np_scan_diag(inp: dict, steps: int = 2, fold: str = "sum") -> dict:
    """Numpy loop model of `scan_scratch_diag`: `scan_scratch_collide` with the repeated-axis row `Up[p + j, p + j]` (only the diagonal cells
    `(s, s)` are written; `Wc` is `[j, f]`). `fold` builds the WRONG models of the non-vacuity pin as in `np_scan_collide`, plus "rows-only":
    the column slot is read as a fresh free axis, so each write spreads over the whole row."""
    f = {n: np.asarray(a, dtype=np.float64) for n, a in inp.items()}
    n_p, n_j = 4, f["Wc"].shape[0]
    rows = (np.arange(n_p)[:, None] + np.arange(n_j)[None, :]).reshape(-1)
    zs = [f["X0"]]
    for _ in range(steps):
        e = zs[-1][:n_p] @ f["We"].T
        r = np.maximum(e, 0.0)
        vals = np.einsum("jf,pf->pj", f["Wc"], r).reshape(-1)
        up = np.zeros((zs[-1].shape[0], f["Wy"].shape[1]))
        if fold == "sum":
            np.add.at(up, (rows, rows), vals)
        elif fold == "last":
            up[rows, rows] = vals
        elif fold == "first":
            up[rows[::-1], rows[::-1]] = vals[::-1]
        elif fold == "once":
            keep = np.bincount(rows)[rows] == 1
            up[rows[keep], rows[keep]] = vals[keep]
        elif fold == "rows-only":
            np.add.at(up, rows, vals[:, None] * np.ones((1, up.shape[1])))
        else:
            raise ValueError(fold)
        y3 = up @ f["Wy"].T
        zs.append(zs[-1] + y3)
    return {"E": e, "R": r, "Up": up, "Y3": y3, "Z": np.stack(zs, axis=-1)}


def scan_diag_pins(by: dict, sfx: str) -> None:
    """Pins of `scan_scratch_diag`: a scratch scatter whose row repeats an axis (`Up[p + j, p + j]`). The EMITTED placement table writes only
    diagonal cells and collides (rows 1 to 4 hit 2-3 times); every export on Lean, eager and jit equals the `np.add.at` diagonal model; the wrong
    models (last / first writer, written-once, whole-row spread) are rejected."""
    name = "scan_scratch_diag" + sfx
    fx = by[name]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    kinds = scan_step_kinds(fx)
    assert kinds.count("scatter") == 1, (name, kinds)
    scan = next(n for n in fx["plan"]["nodes"] if n.get("kind") == "scan")
    node = next(n for n in scan["step"]["nodes"] if n.get("kind") == "scatter")
    n_rows, n_cols = node["dest_shape"]
    flat = np.asarray(node["dest_flat_index"])
    assert n_rows == n_cols == 6 and bool(np.all(flat // n_cols == flat % n_cols)), (name, node["dest_shape"], flat.tolist())
    hits = np.bincount(flat // n_cols, minlength=n_rows)
    assert int(np.sum(hits > 1)) == 4 and int(hits.max()) == 3, (name, hits)
    want = np_scan_diag(fin)
    wrongs = {w: np_scan_diag(fin, fold=w) for w in ("last", "first", "once", "rows-only")}
    views = conv_views(by, name)
    exports = sorted(views["lean"])
    assert "Z" in exports and set(exports) <= set(want), (name, exports)
    for who, outs in views.items():
        assert sorted(outs) == exports, (name, who, sorted(outs))
        for n in exports:
            check_np(name, who, n, outs[n], want[n])
    gaps = {what: max(float(np.max(np.abs(want[n] - m[n]))) for n in exports) for what, m in wrongs.items()}
    for what, g in gaps.items():
        assert g > 1e-2, (name, "the diagonal sum is indistinguishable from", what, g)
    print_conv_stats(name)
    print(f"  {name} step kinds {kinds}; exports {exports}; writes per scratch row {hits.tolist()}; wrong-model gaps: "
          + ", ".join(f"{w} {g:.3e}" for w, g in gaps.items()))


def np_scan_stride(inp: dict, steps: int = 2, wrong: str | None = None) -> dict:
    """Numpy loop model of `scan_scratch_stride`: per step `E2 = relu(Z[0::2] W1^T)` (`p = 4` rows `Z[2p]`), the repeated-axis placement
    `Up[2p, p] = sum_f V[f] E2[p, f]` (cells `(2p, p)`, every other cell 0), `Y3 = Up Wo^T`, `Z <- Z + Y3`. `wrong` builds the non-vacuity models:
    "reversed-column" writes `(2p, 3 - p)`, "first-slot-dropped" writes `(p, p)`, "rows-only" spreads each write over the whole row `2p`."""
    f = {n: np.asarray(a, dtype=np.float64) for n, a in inp.items()}
    zs = [f["X0"]]
    for _ in range(steps):
        e2 = np.maximum(zs[-1][0::2] @ f["W1"].T, 0.0)
        vals = e2 @ f["V"]
        up = np.zeros((zs[-1].shape[0], f["Wo"].shape[1]))
        p = np.arange(4)
        if wrong is None:
            up[2 * p, p] = vals
        elif wrong == "reversed-column":
            up[2 * p, 3 - p] = vals
        elif wrong == "first-slot-dropped":
            up[p, p] = vals
        elif wrong == "rows-only":
            up[2 * p, :] = vals[:, None]
        else:
            raise ValueError(wrong)
        y3 = up @ f["Wo"].T
        zs.append(zs[-1] + y3)
    return {"E2": e2, "Up": up, "Y3": y3, "Z": np.stack(zs, axis=-1)}


def scan_stride_pins(by: dict, sfx: str) -> None:
    """Pins of `scan_scratch_stride`: a scratch scatter whose row repeats an axis with DIFFERENT coefficients (`Up[2 * p, p]`). The EMITTED
    placement table writes exactly the cells `(2p, p)`, each once; every export on Lean, eager and jit equals the explicit-loop model; the
    reversed-column, first-slot-dropped and whole-row-spread wrong models are rejected."""
    name = "scan_scratch_stride" + sfx
    fx = by[name]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    kinds = scan_step_kinds(fx)
    assert kinds.count("scatter") == 1, (name, kinds)
    scan = next(n for n in fx["plan"]["nodes"] if n.get("kind") == "scan")
    node = next(n for n in scan["step"]["nodes"] if n.get("kind") == "scatter")
    n_rows, n_cols = node["dest_shape"]
    flat = sorted(int(v) for v in node["dest_flat_index"])
    assert (n_rows, n_cols) == (8, 4) and flat == sorted(int(2 * p * n_cols + p) for p in range(4)), (name, node["dest_shape"], flat)
    want = np_scan_stride(fin)
    wrongs = {w: np_scan_stride(fin, wrong=w) for w in ("reversed-column", "first-slot-dropped", "rows-only")}
    views = conv_views(by, name)
    exports = sorted(views["lean"])
    assert "Z" in exports and set(exports) <= set(want), (name, exports)
    for who, outs in views.items():
        assert sorted(outs) == exports, (name, who, sorted(outs))
        for n in exports:
            check_np(name, who, n, outs[n], want[n])
    gaps = {what: max(float(np.max(np.abs(want[n] - m[n]))) for n in exports) for what, m in wrongs.items()}
    for what, g in gaps.items():
        assert g > 1e-2, (name, "the strided diagonal placement is indistinguishable from", what, g)
    print_conv_stats(name)
    print(f"  {name} step kinds {kinds}; exports {exports}; wrong-model gaps: " + ", ".join(f"{w} {g:.3e}" for w, g in gaps.items()))


def np_state_up(inp: dict, steps: int = 2, wrong: str | None = None) -> dict:
    """Numpy loop model of `state_scatter_up`: per step `E = relu(Z[0::2] W^T)` (`p = 4`), the write `Z'[2p + k, c] = sum_f Wt[c, k, f] E[p, f]` for
    `k` in 0..1 (the WHOLE state is replaced: every row is written once), `Z__scatter` the placed slab (the rewrite's scratch). `wrong` builds the
    non-vacuity models: "tap-swapped" uses tap `1 - k`, "odd-rows-dropped" never writes `k = 1`, "block-layout" places `p + 4 k` (contiguous halves)."""
    f = {n: np.asarray(a, dtype=np.float64) for n, a in inp.items()}
    zs = [f["X"]]
    for _ in range(steps):
        e = np.maximum(zs[-1][0::2] @ f["W"].T, 0.0)
        up = np.zeros_like(zs[-1])
        for k in range(2):
            tap = 1 - k if wrong == "tap-swapped" else k
            if wrong == "odd-rows-dropped" and k == 1:
                continue
            rows = np.arange(4) + 4 * k if wrong == "block-layout" else 2 * np.arange(4) + k
            up[rows, :] = e @ f["Wt"][:, tap, :].T
        zs.append(up)
    return {"E": e, "Z__scatter": up, "Z": np.stack(zs, axis=-1)}


def np_state_up2d(inp: dict, steps: int = 2, wrong: str | None = None) -> dict:
    """Numpy loop model of `state_scatter_up2d`: `E[p, q] = relu(W Z[2p, 2q, :])` (`p = 2`, `q = 3`), `Z'[2p + a, 2q + b, c] = sum_f Wt[c, a, b, f] E[p, q, f]`
    (the whole `4 x 6` state replaced). `wrong`: "tap-swapped" uses `Wt[c, b, a, f]`, "a-dropped" never writes `a = 1`, "transposed-placement" places
    `(2p + b, 2q + a)`."""
    f = {n: np.asarray(a, dtype=np.float64) for n, a in inp.items()}
    zs = [f["X"]]
    for _ in range(steps):
        e = np.maximum(np.einsum("fc,pqc->pqf", f["W"], zs[-1][0::2, 0::2, :]), 0.0)
        up = np.zeros_like(zs[-1])
        for a in range(2):
            for b in range(2):
                if wrong == "a-dropped" and a == 1:
                    continue
                w = f["Wt"][:, b, a, :] if wrong == "tap-swapped" else f["Wt"][:, a, b, :]
                r, s = (b, a) if wrong == "transposed-placement" else (a, b)
                up[r::2, s::2, :] = np.einsum("cf,pqf->pqc", w, e)
        zs.append(up)
    return {"E": e, "Z__scatter": up, "Z": np.stack(zs, axis=-1)}


def state_scatter_pins(by: dict, sfx: str) -> None:
    """Pins of `state_scatter_up` / `state_scatter_up2d`: a multi-axis row written straight into the scan STATE, rewritten by the pipeline to a scratch
    scatter plus a plain commit. The EMITTED step has exactly one scatter node whose placement table writes every cell of the state slab exactly once
    (rows `2p + k`, a bijection); every export (only the state `Z`: `E` and the synthetic scratch `Z__scatter` are consumed) on Lean, eager and jit equals the explicit-loop model; the
    tap-swapped, dropped-tap and wrong-layout models are rejected."""
    cases = [("state_scatter_up", np_state_up, [8, 2], ("tap-swapped", "odd-rows-dropped", "block-layout")),
             ("state_scatter_up2d", np_state_up2d, [4, 6, 2], ("tap-swapped", "a-dropped", "transposed-placement"))]
    for base, model, shape, wrong_kinds in cases:
        name = base + sfx
        fx = by[name]
        fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
        kinds = scan_step_kinds(fx)
        assert kinds.count("scatter") == 1, (name, kinds)
        scan = next(n for n in fx["plan"]["nodes"] if n.get("kind") == "scan")
        node = next(n for n in scan["step"]["nodes"] if n.get("kind") == "scatter")
        flat = sorted(int(v) for v in node["dest_flat_index"])
        assert list(node["dest_shape"]) == shape and flat == list(range(int(np.prod(shape)))), (name, node["dest_shape"], flat)
        want = model(fin)
        wrongs = {w: model(fin, wrong=w) for w in wrong_kinds}
        views = conv_views(by, name)
        exports = sorted(views["lean"])
        assert "Z" in exports and set(exports) <= set(want), (name, exports)
        for who, outs in views.items():
            assert sorted(outs) == exports, (name, who, sorted(outs))
            for n in exports:
                check_np(name, who, n, outs[n], want[n])
        gaps = {what: max(float(np.max(np.abs(want[n] - m[n]))) for n in exports) for what, m in wrongs.items()}
        for what, g in gaps.items():
            assert g > 1e-2, (name, "the state placement is indistinguishable from", what, g)
        print_conv_stats(name)
        print(f"  {name} step kinds {kinds}; exports {exports}; wrong-model gaps: " + ", ".join(f"{w} {g:.3e}" for w, g in gaps.items()))


def np_state_group(inp: dict, steps: int = 2, wrong: str | None = None) -> dict:
    """Numpy loop model of `state_scatter_group`: per step `E = relu(Z[0::2] W^T)` (`p = 4`), then the THREE writers fold into one new state:
    the multi-axis row `Z[2p + k, c] += sum_f Wt[c, k, f] E[p, f]`, the strided row `Z[2p + 1, c] += sum_f V[f, c] E[p, f]` (it OVERLAPS the odd rows
    of the first, collisions SUM) and the carry `Z[o, c] += Z[o, c]`. `wrong` builds the non-vacuity models: "overlap-overwritten" lets the
    strided row replace the odd rows, "carry-dropped" omits the carry, "strided-dropped" omits the strided row."""
    f = {n: np.asarray(a, dtype=np.float64) for n, a in inp.items()}
    zs = [f["X"]]
    for _ in range(steps):
        z = zs[-1]
        e = np.maximum(z[0::2] @ f["W"].T, 0.0)
        new = np.zeros_like(z)
        for k in range(2):
            new[k::2, :] += e @ f["Wt"][:, k, :].T
        if wrong == "overlap-overwritten":
            new[1::2, :] = e @ f["V"]
        elif wrong != "strided-dropped":
            new[1::2, :] += e @ f["V"]
        if wrong != "carry-dropped":
            new += z
        zs.append(new)
    return {"E": e, "Z": np.stack(zs, axis=-1)}


def state_group_pins(by: dict, sfx: str) -> None:
    """Pins of `state_scatter_group`: three recurrence writers to ONE scan state, rewritten to two scratch scatters plus one commit (the carry is a
    commit TERM). The EMITTED step holds exactly two scatter nodes, each over the `[8, 2]` state slab: the multi-axis row writes every cell once (a
    bijection) and the strided row only the odd rows; every export (the state `Z`) on Lean, eager and jit equals the explicit-loop model; the
    overwritten-overlap, dropped-carry and dropped-strided-row models are rejected."""
    name = "state_scatter_group" + sfx
    fx = by[name]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    kinds = scan_step_kinds(fx)
    assert kinds.count("scatter") == 2, (name, kinds)
    scan = next(n for n in fx["plan"]["nodes"] if n.get("kind") == "scan")
    nodes = [n for n in scan["step"]["nodes"] if n.get("kind") == "scatter"]
    flats = sorted(sorted(int(v) for v in n["dest_flat_index"]) for n in nodes)
    odd = sorted((2 * p + 1) * 2 + c for p in range(4) for c in range(2))
    assert all(list(n["dest_shape"]) == [8, 2] for n in nodes), (name, [n["dest_shape"] for n in nodes])
    assert flats == sorted([list(range(16)), odd]), (name, flats)
    want = np_state_group(fin)
    wrongs = {w: np_state_group(fin, wrong=w) for w in ("overlap-overwritten", "carry-dropped", "strided-dropped")}
    views = conv_views(by, name)
    exports = sorted(views["lean"])
    assert exports == ["Z"], (name, exports)
    for who, outs in views.items():
        assert sorted(outs) == exports, (name, who, sorted(outs))
        check_np(name, who, "Z", outs["Z"], want["Z"])
    gaps = {what: float(np.max(np.abs(want["Z"] - m["Z"]))) for what, m in wrongs.items()}
    for what, g in gaps.items():
        assert g > 1e-2, (name, "the group fold is indistinguishable from", what, g)
    print_conv_stats(name)
    print(f"  {name} step kinds {kinds}; exports {exports}; wrong-model gaps: " + ", ".join(f"{w} {g:.3e}" for w, g in gaps.items()))


def np_ctc(inp: dict, form: str, wrong: str | None = None) -> dict:
    """Numpy loop model of `ctc_shift` / `ctc_k`, written from the transition definition (not from the program): the PRE-emission forward variable
    `Z[o, t +1] += E[s, t] * Z[s, t]` over stay (s -> s), advance (s -> s + 1) and skip (s -> s + 2, weight = the mask), `E = Sel @ Pr`, and
    `Prob = sum over o, t of Fm[o] * Gt[t] * Z[o, t] * E[o, t]` (`Fm` the last two extended positions, `Gt` one-hot at the last frame unless the inputs carry their own readout gate, as the ragged batches do). `form == "k"` runs the sources over all `S` rows into a state with
    two padding rows (`S + 2`), `form == "shift"` stops the advance and the skip at the declared extents of `q` and `r` (the destination stays below `S`).
    `wrong` builds the non-vacuity models: "all-skips" allows every skip (the repeated-label skip is forbidden), "no-carry" drops the stay
    transition, "dest-emission" multiplies the advance by the emission of the DESTINATION position."""
    f = {n: np.asarray(a, dtype=np.float64) for n, a in inp.items()}
    E = f["Sel"] @ f["Pr"]
    S, T = E.shape
    rows = S if form == "shift" else S + 2
    skip = np.concatenate([f["Sk"], [0.0, 0.0]]) if form == "shift" else f["W"][:, 2].copy()
    if wrong == "all-skips":
        skip = np.ones_like(skip)
    z = np.zeros((rows, T))
    z[:, 0] = f["X"]
    for t in range(T - 1):
        for s in range(S):
            src = E[s, t] * z[s, t]
            if wrong != "no-carry":
                z[s, t + 1] += src
            adv = E[s + 1, t] * z[s, t] if wrong == "dest-emission" and s + 1 < S else src
            if s + 1 < rows:
                z[s + 1, t + 1] += adv
            if s + 2 < rows:
                z[s + 2, t + 1] += skip[s] * src
    gate = f["Gt"] if "Gt" in f else np.eye(T)[T - 1]  # the readout frame: one-hot at the last frame unless the program carries its own gate (ragged batches)
    prob = sum(f["Fm"][o] * gate[t] * z[o, t] * E[o, t] for o in range(S) for t in range(T))
    return {"E": E, "Z": z, "Prob": np.asarray(prob)}


def np_ctc_batch(inp: dict, form: str, wrong: str | None = None) -> dict:
    """The batched programs (`ctc_bshift`, `ctc_bk`): the unbatched model `np_ctc` on every sequence's slice (the batch axis is the leading axis of every
    input; each sequence carries its own readout gate `Gt`), stacked."""
    n = next(iter(inp.values())).shape[0]
    outs = [np_ctc({k: np.asarray(a)[b] for k, a in inp.items()}, form, wrong) for b in range(n)]
    return {k: np.stack([o[k] for o in outs]) for k in outs[0]}


def ctc_pins(by: dict, sfx: str) -> None:
    """Pins of the CTC forward fixtures `ctc_shift` (three writers to one state: stay, advance, skip; the GROUP trigger), `ctc_k` (one multi-axis writer
    `Z[s + k, t +1] := W[s, k] * E[s, t] * Z[s, t]`; the multi-axis trigger) and their BATCHED twins `ctc_bshift`, `ctc_bk` (a leading batch axis over two
    ragged sequences, each readout gated at its own last frame). One routine for all four: the batched case is the unbatched one with a leading axis, so the
    model (`np_ctc_batch` over `np_ctc`), the oracle (`ctc_reference.BATCH` over `Instance`) and the torch constants differ only in shape. Per fixture:
    (a) the EMITTED step holds the scatter nodes the rewrite predicts (two over a `[7]` slab, writing cells 1..6 and 2..6, for the shift form; one over a
    `[9]` slab with the 21 placements `s + k` for the k form; the batched slab is `[2, 7]` / `[2, 9]` and every placement repeats per sequence);
    (b) every export on Lean, eager and jit equals the explicit-loop model; (c) `Prob` equals the numpy / torch oracle value; (d) `jax.grad` of
    `-log Prob` (summed over the batch) with respect to the LOGITS (through `softmax`, so the pipeline sees probabilities) equals the gradient of
    `torch ctc_loss` (frozen in `ctc_reference.py`), eager and jit; (e) the forbidden-skip, no-carry and destination-emission models are rejected on the
    value AND on the gradient (a finite-difference gradient of each wrong model differs from torch's); (f) the two forms differentiate alike."""
    tol_val = {"float64": 1e-13, "float32": 1e-7}[_DT]
    tol_loss = {"float64": 1e-13, "float32": 1e-6}[_DT]  # one binary32 ulp of the loss 2.04 is 2.4e-7
    tol_grad = {"float64": 1e-13, "float32": 1e-6}[_DT]
    single = dict(logits=ctc.LOGITS[None], prob=np.asarray(ctc.MAIN.alpha_sum()), loss=ctc.TORCH_LOSS, grad=np.asarray(ctc.TORCH_GRAD_LOGITS)[None], model=np_ctc)
    batched = dict(logits=ctc.BATCH.logits, prob=np.asarray(ctc.BATCH.alpha_sum()), loss=ctc.TORCH_LOSS_BATCH, grad=np.asarray(ctc.TORCH_GRAD_LOGITS_BATCH), model=np_ctc_batch)
    grads_by_form: dict = {}
    for form, base, scatter_shape, cells, rows, case in (
            ("shift", "ctc_shift", [7], [list(range(1, 7)), list(range(2, 7))], 7, single),
            ("k", "ctc_k", [9], [sorted(s + k for s in range(7) for k in range(3))], 9, single),
            ("shift", "ctc_bshift", [2, 7], [list(range(1, 7)), list(range(2, 7))], 7, batched),
            ("k", "ctc_bk", [2, 9], [sorted(s + k for s in range(7) for k in range(3))], 9, batched)):
        name = base + sfx
        is_batch = case is batched
        # the batched slab flattens (b, cell) to b * rows + cell
        flats = [sorted(b * rows + c for b in range(case["logits"].shape[0]) for c in cs) for cs in cells]
        model, want_prob, want_grad, want_loss, logits = case["model"], case["prob"], case["grad"], case["loss"], case["logits"].astype(NDT)
        fx = by[name]
        fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
        kinds = scan_step_kinds(fx)
        assert kinds.count("scatter") == len(flats), (name, kinds)
        scan = next(n for n in fx["plan"]["nodes"] if n.get("kind") == "scan")
        nodes = [n for n in scan["step"]["nodes"] if n.get("kind") == "scatter"]
        assert all(list(n["dest_shape"]) == scatter_shape for n in nodes), (name, [n["dest_shape"] for n in nodes])
        assert sorted(sorted(int(v) for v in n["dest_flat_index"]) for n in nodes) == sorted(flats), (name, [sorted(n["dest_flat_index"]) for n in nodes])
        want = model(fin, form)
        wrongs = {w: model(fin, form, w) for w in ("all-skips", "no-carry", "dest-emission")}
        assert np.max(np.abs(want["Prob"] - want_prob)) < tol_val * max(1.0, float(np.max(want_prob))), (name, want["Prob"], want_prob)  # the loop model IS the oracle
        views = conv_views(by, name)
        exports = sorted(views["lean"])
        assert "Prob" in exports and "Z" in exports, (name, exports)
        for who, outs in views.items():
            assert sorted(outs) == exports, (name, who, sorted(outs))
            for n in exports:
                check_np(name, who, n, np.asarray(outs[n]).reshape(want[n].shape), want[n])
            got_prob = np.asarray(outs["Prob"]).reshape(want_prob.shape)
            assert np.max(np.abs(got_prob - want_prob)) < tol_val * max(1.0, float(np.max(want_prob))), (name, who, "Prob vs oracle", got_prob, want_prob)
        gaps = {w: float(np.min(np.abs(m["Prob"] - want_prob))) for w, m in wrongs.items()}  # the smallest gap over the sequences: EVERY sequence must reject a wrong model
        assert all(g > 1e-3 for g in gaps.values()), (name, "the transition structure is indistinguishable from a wrong model", gaps)

        # (d) the gradient of -log Prob (summed over the batch) with respect to the logits, against torch's
        def pr_of(lg, is_batch=is_batch):
            pr = ctc.softmax(lg) if isinstance(lg, np.ndarray) else jax.nn.softmax(lg, axis=-2)
            return pr if is_batch else pr[0]

        def loss(lg, fx=fx, pr_of=pr_of):
            inp = {n: reconstruct(e) for n, e in fx["inputs"].items()}
            inp["Pr"] = pr_of(lg)
            prob = rt.run_named(fx["plan"], inp, JDT)["Prob"]
            return -jnp.sum(jnp.log(jnp.reshape(prob, (-1,))))

        lg = jnp.asarray(logits)
        errs = {}
        for who, fn in (("eager", jax.value_and_grad(loss)), ("jit", jax.jit(jax.value_and_grad(loss)))):
            val, g = fn(lg)
            g = np.asarray(g, dtype=np.float64)
            assert g.shape == want_grad.shape and np.all(np.isfinite(g)), (name, who, g.shape)
            err_g = float(np.max(np.abs(g - want_grad) / np.maximum(1.0, np.abs(want_grad))))
            err_l = abs(float(val) - want_loss) / max(1.0, want_loss)
            assert err_g < tol_grad and err_l < tol_loss, (f"gradient pin: {name} {who} vs torch ctc_loss", err_g, err_l)
            errs[who] = (err_g, err_l)
            grads_by_form.setdefault((who, is_batch), {})[form] = g
        # tolerance self-test: a 1e-3 relative perturbation of the gradient is rejected
        assert float(np.max(np.abs(want_grad * 1.001 - want_grad) / np.maximum(1.0, np.abs(want_grad)))) >= tol_grad, (name, "vacuous gradient tolerance")
        # (e) the wrong models' gradients (central differences of the numpy wrong model) are far from torch's
        grad_gaps = {}
        for w in wrongs:
            fd = np.zeros_like(case["logits"])
            for idx in np.ndindex(*fd.shape):
                d = np.zeros_like(fd)
                d[idx] = 1e-6
                up = dict(fin, Pr=pr_of(case["logits"] + d))
                dn = dict(fin, Pr=pr_of(case["logits"] - d))
                fd[idx] = (-np.sum(np.log(model(up, form, w)["Prob"])) + np.sum(np.log(model(dn, form, w)["Prob"]))) / 2e-6
            grad_gaps[w] = float(np.min(np.max(np.abs(fd - want_grad), axis=(-2, -1))))  # per sequence, then the smallest
        assert all(g > 1e-2 for g in grad_gaps.values()), (name, "gradient does not distinguish the wrong models", grad_gaps)
        print_conv_stats(name)
        print(f"  {name} step kinds {kinds}; gradient vs torch ctc_loss: eager {errs['eager'][0]:.3e} / jit {errs['jit'][0]:.3e} "
              f"(tol {tol_grad:.0e}); loss {max(e[1] for e in errs.values()):.3e}; wrong-model gaps value "
              + ", ".join(f"{w} {g:.2e}" for w, g in gaps.items()) + "; gradient " + ", ".join(f"{w} {g:.2e}" for w, g in grad_gaps.items()))
    for (who, _), gs in grads_by_form.items():
        assert float(np.max(np.abs(gs["shift"] - gs["k"]))) < 2 * tol_grad, ("the two CTC forms differentiate differently", who)


def scan_scatter_node_pins(by: dict, sfx: str) -> None:
    """A MALFORMED scratch-scatter node in a scan step block is rejected by the Python runtime (eager and jit) with its own message: an
    bad destination index, short placement table or malformed context positions."""
    fx = by["scan_scratch_collide" + sfx]
    inputs = {n: reconstruct(e) for n, e in fx["inputs"].items()}

    def scat(scan):
        return next(n for n in scan["step"]["nodes"] if n.get("kind") == "scatter")

    cases = [
        ("out-of-range destination index", lambda s: scat(s)["dest_flat_index"].__setitem__(0, int(np.prod(scat(s)["dest_shape"]))),
         "scan step scatter: index outside"),
        ("negative destination index", lambda s: scat(s)["dest_flat_index"].__setitem__(0, -1), "scan step scatter: index outside [0, 30)"),
        ("table length != source cells", lambda s: scat(s)["dest_flat_index"].pop(), "scan step scatter table is not one entry per source coordinate"),
        ("missing marker", lambda s: scat(s).pop("context_pos"), "context_pos must be range(n) with n >= 1, got None"),
    ]
    for pos in ([1], [0, 2], [1, 0], []):
        cases.append((f"context_pos {pos}", lambda s, p=pos: scat(s).update(context_pos=p),
                      f"context_pos must be range(n) with n >= 1, got {pos}"))
    for label, mutate, reason in cases:
        for jit in (False, True):
            plan = copy.deepcopy(fx["plan"])
            mutate(next(n for n in plan["nodes"] if n.get("kind") == "scan"))
            run = lambda xs: rt.run_named(plan, xs, JDT)
            try:
                (jax.jit(run) if jit else run)(inputs)
            except ValueError as err:
                assert reason in str(err), (label, jit, str(err))
                continue
            raise AssertionError(f"scan step scatter node {label} ({'jit' if jit else 'eager'}): accepted")
    print(f"scan step scatter node pins: {len(cases)} malformed scratch-scatter nodes rejected (eager + jit)")


def scan_scatter_mode_pins(by: dict, sfx: str) -> None:
    """`scatter_mode` reaches a scratch scatter in a scan's step block: "fast" traces it as a scatter-add and
    "ordered" does not. `state_scatter_up` writes each cell once, so both give the same bits."""
    fx = by["state_scatter_up" + sfx]
    inputs = {n: reconstruct(e) for n, e in fx["inputs"].items()}
    runs = {mode: (lambda xs, m=mode: rt.run_named(fx["plan"], xs, JDT, m)) for mode in ("ordered", "fast")}
    adds = {mode: str(jax.make_jaxpr(run)(inputs)).count("scatter-add") for mode, run in runs.items()}
    assert adds["ordered"] == 0 and adds["fast"] > 0, adds
    for jit in (False, True):
        got = {mode: (jax.jit(run) if jit else run)(inputs) for mode, run in runs.items()}
        require_outputs(got["fast"], got["ordered"], fx["name"])
        for name, want in got["ordered"].items():
            assert np.array_equal(bits(want), bits(got["fast"][name])), (fx["name"], jit, name)
    print(f"scatter_mode reaches a scan step scatter: {fx['name']} traced with {adds['fast']} scatter-add under fast, "
          "none under ordered, same bits")


def listed_fn_pins(by: dict, sfx: str) -> None:
    """A name in the runtime's function table that has no formula is refused, never evaluated to nothing. The
    unmodified fixtures are the legal neighbours."""
    listed = rt._NONLIN_FNS
    rt._NONLIN_FNS = {kind: (*fns, "bogus") for kind, fns in listed.items()}
    try:
        for fx, kind in (("pw" + sfx, "pointwise"), ("aw_plain" + sfx, "axiswise")):
            f = by[fx]
            bad = copy.deepcopy(f["plan"])
            next(n for n in bad["nodes"] if n.get("kind") == kind)["fn"] = "bogus"
            inputs = {n: reconstruct(e) for n, e in f["inputs"].items()}
            try:
                rt.run_named(bad, inputs, JDT)
            except ValueError as err:
                assert f"no {kind} formula for fn 'bogus'" in str(err), (fx, str(err))
            else:
                raise AssertionError(f"{fx}: a listed {kind} fn without a formula was accepted")
    finally:
        rt._NONLIN_FNS = listed
    print("a listed pointwise or axiswise name without a formula is rejected (ValueError)")


def grid_values(f: dict) -> None:
    """Exact Dense differential, including signed zeros and infinity signs but not NaN payloads."""
    plan = f["plan"]
    inputs = {n: reconstruct(e) for n, e in f["inputs"].items()}
    run = lambda xs: rt.run_named(plan, xs, JDT)
    for mode, outputs in (("eager", run(inputs)), ("jit", jax.jit(run)(inputs))):
        require_outputs(outputs, f["expected"], f"{f['name']} {mode}")
        for name, entry in f["expected"].items():
            got, want = np.asarray(outputs[name]), lean_array(entry)
            assert got.shape == want.shape and got.dtype == want.dtype, (f["name"], mode, name)
            same = (bits(got) == bits(want)) | (np.isnan(got) & np.isnan(want))
            assert same.all(), (f["name"], mode, name, got, want)
    print(f"{f['name']}: exact Dense eager + jit")


def grid_overflow_pins(by: dict, sfx: str) -> None:
    """In the order fixtures (two and three scan axes) the pinned cell is finite although a guard-false read of it
    holds an overflow already computed under the runtime's row order: the false guard selects the reduction
    identity. `grid_values` compares those fixtures bit for bit; here the premise that they overflow is checked.
    The all-ones neighbours stay finite."""
    for grid, cell in (("grid", (2, 2)), ("grid3", (2, 2, 2))):
        want = lean_array(by[f"{grid}_order{sfx}"]["expected"]["G"])
        assert np.isinf(want).any() and np.isfinite(want[cell]), (grid, want)
        assert np.isfinite(lean_array(by[f"{grid}_finite{sfx}"]["expected"]["G"])).all()


def step_extent_pins(by: dict, sfx: str) -> None:
    """A scan's step extents are checked per axis: in the 2x3x2-step `grid3_distinct`, a node whose rows are stacked
    for 3x2x2 steps has tables of the right length but reads other steps' rows, so it is refused, as is a record
    without `step_extents` or with extents its nodes do not share. The neighbour, the same scan with nodes, writes
    and `step_extents` all restacked for 3x2x2, is legal and gives Lean's values: it is the disagreement that is refused."""
    fx = by["grid3_distinct" + sfx]
    inputs = {n: reconstruct(e) for n, e in fx["inputs"].items()}
    want = {n: lean_array(e) for n, e in fx["expected"].items()}
    ext, swapped = [2, 3, 2], [3, 2, 2]

    def restack(table):
        return np.swapaxes(np.reshape(table, (*ext, -1)), 0, 1).ravel().tolist()

    def swap_terms(scan, tables=True):
        for t in (t for n in scan["step"]["nodes"] for t in n["terms"]):
            assert t["iteration_shape"][:3] == ext, t["iteration_shape"]
            t["iteration_shape"][:3] = swapped
            for f, k in ((f, k) for f in t["factors"] for k in ("safe_index", "mask", "include") if tables and k in f):
                old, f[k] = f[k], restack(f[k])
                assert k == "mask" or f[k] != old, ("vacuous restacking", k)

    def swap_scan(scan):
        swap_terms(scan)
        scan["step_extents"] = swapped
        for w in scan["step_writes"]:
            w["index"] = restack(w["index"])

    lead, own = "does not lead with step_extents", "are not the per-axis extents of 12 steps"
    cases = [("unchanged", lambda s: None, None), ("all restacked", swap_scan, None),
             ("rows of a 3x2x2 scan", swap_terms, lead),
             ("shape of a 3x2x2 scan", lambda s: swap_terms(s, tables=False), lead),
             ("no step_extents", lambda s: s.pop("step_extents"), "must be regenerated")]
    cases += [(f"step_extents {e}", lambda s, e=e: s.update(step_extents=e), why)
              for e, why in ((swapped, lead), ([12], "binds 3 step axes"), ([2, 3, 3], own), ([-2, -3, 2], own), ([], own), (12, own))]
    for label, mutate, reason in cases:
        for jit in (False, True):
            plan = copy.deepcopy(fx["plan"])
            mutate(next(n for n in plan["nodes"] if n.get("kind") == "scan"))
            run = lambda xs: rt.run_named(plan, xs, JDT)
            try:
                got = (jax.jit(run) if jit else run)(inputs)
            except ValueError as err:
                assert reason is not None and reason in str(err), ("step extents", label, jit, str(err))
                continue
            assert reason is None, ("step extents accepted", label, jit)
            for n, w in want.items():
                assert np.array_equal(np.asarray(got[n]), w), ("step extents", label, jit, n)
    print(f"step extents{sfx}: {len(cases) - 2} records that disagree with their nodes refused, 2 neighbours equal Lean (eager + jit)")


def guard_grad_pins(by: dict, sfx: str) -> None:
    """A guard-false point of an assignment term gives its reads a zero gradient, where the discarded product or
    inline unary would otherwise meet the zero cotangent as 0 * inf: an overflowing or infinite product, and
    `sqrt` at 0 (infinite derivative) under `real` and `max_plus`. Guard-true points keep their gradient, so
    the finite neighbour gives the same one. The plan is `relu_nan`'s copy node with two Iverson factors."""
    huge = 1e200 if sfx == "" else 1e30
    guards = [{"tag": "iverson", "include": [0, 1, 1, 1]}, {"tag": "iverson", "include": [1, 1, 0, 1]}]

    def grad_of(algebra, unary, x):
        plan = copy.deepcopy(by["relu_nan" + sfx]["plan"])
        node = plan["nodes"][0]
        plan.update(nodes=[node], num_slots=2, materialized=[("R", node["dest"])])
        (read,) = node["terms"][0]["factors"]
        if algebra != "real":
            node.update(algebra=algebra, semantics=f"ordered_{algebra}_v1")
            read.update(tag="read", real_to_bool=False, bool_to_tropical=False)
        reads = [{**read, "unary": unary}] if unary else [read, read]
        node["terms"][0]["factors"] = reads + guards
        loss = lambda v: jnp.sum(rt.run_named(plan, {"X": v}, JDT)["R"])
        grad = jax.grad(loss)
        v = jnp.asarray(np.array(x, NDT))
        return {"eager": np.asarray(grad(v)), "jit": np.asarray(jax.jit(grad)(v))}

    cases = [("real", None, [np.inf, 2, huge, 3], [0, 4, 0, 6]), ("real", None, [5, 2, 7, 3], [0, 4, 0, 6]),
             ("real", "sqrt", [0, 16, 0, 4], [0, 0.125, 0, 0.25]),
             ("max_plus", "sqrt", [0, 16, 0, 4], [0, 0.125, 0, 0.25])]
    for algebra, unary, x, want in cases:
        for mode, got in grad_of(algebra, unary, x).items():
            assert np.array_equal(got, np.array(want, NDT)), ("guard grad", algebra, unary, x, mode, got)
    print(f"guard grad{sfx}: guard-false overflow/infinity/sqrt(0) gives a zero gradient (real, max-plus)")


def masked_axiswise_grad_pins(by: dict, sfx: str) -> None:
    """An entry excluded by the mask reaches no arithmetic of a masked softmax / normalize / l2normalize: with
    infinities in every excluded cell of `causal`, each output and its gradient are those of the finite
    neighbour (Lean's values), and the excluded cells' own gradient is zero. The steps read the input slot
    itself: with no assignment between, only the step's own mask can exclude a cell."""
    fx = copy.deepcopy(by["causal" + sfx])
    keep = np.array(fx["plan"]["nodes"][1]["include"], dtype=bool).reshape(3, 3)
    fx["plan"]["nodes"] = [{**n, "source": fx["plan"]["input_slots"][0]}
                           for n in fx["plan"]["nodes"] if n.get("kind") == "axiswise"]
    finite = np.asarray(reconstruct(fx["inputs"]["X"]))
    hot = finite.copy()
    hot[~keep] = [np.inf, -np.inf, np.inf]
    weights = np.sin(1 + np.arange(9)).reshape(3, 3).astype(NDT)
    for name in ("Sm", "Nm", "L2"):
        run = lambda x: rt.run_named(fx["plan"], {"X": x}, JDT)[name]
        grad = jax.grad(lambda x: jnp.sum(weights * run(x)))
        for mode, f, g in (("eager", run, grad), ("jit", jax.jit(run), jax.jit(grad))):
            out, want_out = (np.asarray(f(jnp.asarray(x))) for x in (hot, finite))
            got, want = (np.asarray(g(jnp.asarray(x))) for x in (hot, finite))
            assert np.array_equal(out, want_out), ("masked axiswise value", name, mode, out, want_out)
            assert within(want_out, lean_array(fx["expected"][name])), ("masked axiswise value vs Lean", name, mode, want_out)
            assert np.isfinite(want).all() and (want[1:][keep[1:]] != 0).all(), ("vacuous", name, want)
            assert np.array_equal(got, want) and (got[~keep] == 0).all(), ("masked axiswise grad", name, mode, got)
    print(f"masked axiswise grad{sfx}: an excluded infinity changes no value and no gradient "
          "(softmax, normalize, l2normalize)")


def masked_preactivation_pins(by: dict, sfx: str) -> None:
    """The assignment that builds a masked step's preactivation gives an excluded cell's reads no cotangent: with an
    infinity in every excluded cell of a PRODUCT preactivation, values and gradients are those of the finite
    neighbour. Top level: `causal` with two terms that each read X twice, their iteration axes in output order and
    swapped; a rank-3 `normalize` whose iteration axes are a 3-cycle of its output axes. Scan step: natural KV
    caches whose histories start at -inf, so each slot the step mask excludes is an unwritten -inf. The mask acts
    for its own step only: the same preactivation, published, keeps its excluded cells and their gradient."""
    fx = by["causal" + sfx]
    keep = np.array(fx["plan"]["nodes"][1]["include"], dtype=bool).reshape(3, 3)
    finite = np.asarray(reconstruct(fx["inputs"]["X"]))
    hot = np.where(keep, finite, NDT(np.inf))
    weights = np.sin(1 + np.arange(9)).reshape(3, 3).astype(NDT)
    plain: dict = {}  # the outputs with the axes in output order, which the swapped plan must repeat
    for swapped in (False, True):
        plan = copy.deepcopy(fx["plan"])
        for node in plan["nodes"]:
            if node.get("kind") != "axiswise":
                (term,) = node["terms"]
                (read,) = term["factors"]
                if swapped:
                    term["output_pos"] = [1, 0]
                    read["safe_index"] = np.array(read["safe_index"]).reshape(3, 3).T.ravel().tolist()
                term["factors"] = [read, read]
                node["terms"] = [term, term]
        plan["materialized"] = list(plan["materialized"]) + [("P", plan["nodes"][0]["dest"])]
        for name in ("Sm", "Nm", "L2", "P"):
            run = lambda x: rt.run_named(plan, {"X": x}, JDT)[name]
            grad = jax.grad(lambda x: jnp.sum(weights * run(x)))
            for mode, f, g in (("eager", run, grad), ("jit", jax.jit(run), jax.jit(grad))):
                (out, want_out), (got, want) = ([np.asarray(h(jnp.asarray(x))) for x in (hot, finite)] for h in (f, g))
                where = ("masked preactivation", name, swapped, mode)
                if name == "P":
                    assert np.array_equal(out, hot * hot + hot * hot) and np.array_equal(want, weights * 4 * finite), (
                        *where, out, want)
                    continue
                assert np.array_equal(want_out, plain.setdefault((name, mode), want_out)), (*where, "axis order", want_out)
                assert np.isfinite(want).all() and (want[1:][keep[1:]] != 0).all(), ("vacuous", name, want)
                assert np.array_equal(out, want_out), (*where, "value", out, want_out)
                assert np.array_equal(got, want) and (got[~keep] == 0).all(), (*where, "grad", got, want)

    # Iteration axes (j, k, i) under output axes (i, j, k): this order is not its own inverse.
    shape = (2, 3, 4)
    i, j, k = np.indices(shape)
    keep3 = k <= i + j + 1
    finite3 = np.sin(1 + np.arange(24)).reshape(shape).astype(NDT)
    hot3 = np.where(keep3, finite3, NDT(np.inf))
    read = {"source_slot": 0, "mask": [True] * 24,
            "safe_index": np.arange(24).reshape(shape).transpose(1, 2, 0).ravel().tolist()}
    cube = {"num_slots": 3, "input_slots": [0], "storage": _DT, "input_shapes": [list(shape)],
            "required_inputs": [["X", 0]], "materialized": [["N", 2]],
            "nodes": [{"dest": 1, "output_shape": list(shape),
                       "terms": [{"iteration_shape": [3, 4, 2], "output_pos": [2, 0, 1], "reduction_pos": [],
                                  "factors": [read, read]}]},
                      {"kind": "axiswise", "source": 1, "dest": 2, "shape": list(shape), "axis_pos": 2,
                       "fn": "normalize", "include": keep3.astype(int).ravel().tolist()}]}
    live = np.where(keep3, finite3.astype(np.float64) ** 2, 0)
    weights3 = np.cos(1 + np.arange(24)).reshape(shape).astype(NDT)
    run = lambda x: rt.run_named(cube, {"X": x}, JDT)["N"]
    grad = jax.grad(lambda x: jnp.sum(weights3 * run(x)))
    for mode, f, g in (("eager", run, grad), ("jit", jax.jit(run), jax.jit(grad))):
        (out, want_out), (got, want) = ([np.asarray(h(jnp.asarray(x))) for x in (hot3, finite3)] for h in (f, g))
        where = ("masked preactivation", "rank 3", mode)
        assert within(out, live / live.sum(axis=2, keepdims=True)), (*where, "value", out)
        assert np.isfinite(want).all() and np.any(want), ("vacuous", "rank 3", want)
        assert np.array_equal(out, want_out), (*where, "value", out, want_out)
        assert np.array_equal(got, want) and (got[~keep3] == 0).all(), (*where, "grad", got, want)

    for name in ("kv_nat", "kv_nrm", "kv_l2", "kv_mh_dep"):
        fx = by[name + sfx]
        inputs = {n: reconstruct(e) for n, e in fx["inputs"].items()}
        cold = copy.deepcopy(fx["plan"])
        (scan,) = [n for n in cold["nodes"] if n.get("kind") == "scan"]
        scan.update(state_init=["neg_inf"] * len(scan["dests"]), semantics="ordered_scan_v1")
        for mode, wrap in (("eager", lambda f: f), ("jit", jax.jit)):
            (out, got), (want_out, want) = (
                (wrap(lambda xs: rt.run_named(plan, xs, JDT))(inputs),
                 wrap(jax.grad(lambda xs: jnp.sum(rt.run_named(plan, xs, JDT)["Y"] ** 2)))(inputs))
                for plan in (cold, fx["plan"]))
            for what, a, b in (("value", out, want_out), ("grad", got, want)):
                for n in b:
                    assert np.isfinite(np.asarray(b[n])).all(), ("vacuous", name, what, n)
                    assert np.array_equal(np.asarray(a[n]), np.asarray(b[n])), (
                        "masked preactivation in a step", name, mode, what, n, a[n], b[n])
            assert np.any(np.asarray(want["Wq"])), ("vacuous", name, "the preactivation has no gradient")
    print(f"masked preactivation{sfx}: an excluded infinity changes no value and no gradient of a product under a "
          "softmax / normalize / l2normalize mask (top level, scan step); a published preactivation keeps it")


def write_once_pins(by: dict, sfx: str) -> None:
    """A record that writes a filled slot is refused. A masked step evaluates its source's assignment again from the
    store, so `relu` written over that slot would be skipped and an assignment that reads its own destination
    applied twice. The neighbour, with a fresh slot per node, runs."""
    fx = by["causal" + sfx]
    assign, _, _, norm = fx["plan"]["nodes"][:4]  # assign 0->1, the masked `normalize` of the second pair
    (read,) = assign["terms"][0]["factors"]
    square = {**assign, "dest": 0, "terms": [{**assign["terms"][0], "factors": [read, read]}]}
    keep = np.array(norm["include"], dtype=bool).reshape(3, 3)
    x = reconstruct(fx["inputs"]["X"])

    def relu(source: int, dest: int) -> dict:
        return {"kind": "pointwise", "fn": "relu", "source": source, "dest": dest, "shape": [3, 3]}

    def run(source: int, *before: dict) -> np.ndarray:
        nodes = [*before, {**norm, "source": source, "dest": source + 1}]
        plan = {**fx["plan"], "nodes": nodes, "materialized": [["N", source + 1]]}
        return np.asarray(rt.run_named(plan, {"X": x}, JDT)["N"])

    for label, source, before in (("relu over its input", 1, (assign, relu(1, 1))),
                                  ("a product over an input slot", 0, (square,))):
        try:
            run(source, *before)
        except ValueError as err:
            assert "is already filled" in str(err), ("write once", label, str(err))
        else:
            raise AssertionError(f"write once: {label} was accepted")
    live = np.where(keep, np.maximum(np.asarray(x, np.float64), 0), 0)
    total = live.sum(axis=1, keepdims=True)
    got = run(2, assign, relu(1, 2))
    assert within(got, live / np.where(total != 0, total, 1)), ("write once", "fresh slots", got)
    print(f"write once{sfx}: a second write to a slot is refused; a fresh slot per node runs")


def guard_select_pins(by: dict, sfx: str) -> None:
    """A guard-false point of an assignment term is the reduction identity whatever its reads hold (a product
    that overflows, the infinity opposite to that identity, or a Boolean node's NaN), for either of two guards;
    finite reads give the same output. The plan is `relu_nan`'s copy node, with the read repeated and two
    Iverson factors."""
    huge = 1e200 if sfx == "" else 1e30
    for algebra, big, kept, identity in (("real", huge, (4, 9), 0), ("max_plus", np.inf, (4, 6), -np.inf),
                                         ("min_plus", -np.inf, (4, 6), np.inf), ("boolean", np.nan, (1, 1), 0)):
        plan = copy.deepcopy(by["relu_nan" + sfx]["plan"])
        node = plan["nodes"][0]
        plan.update(nodes=[node], num_slots=2, materialized=[("R", node["dest"])])
        (read,) = node["terms"][0]["factors"]
        if algebra != "real":
            node.update(algebra=algebra, semantics=f"ordered_{algebra}_v1")
            read.update(tag="read", real_to_bool=False)
            if algebra != "boolean":
                read.update(bool_to_tropical=False)
        node["terms"][0]["factors"] = [read, read, {"tag": "iverson", "include": [0, 1, 1, 1]},
                                       {"tag": "iverson", "include": [1, 1, 0, 1]}]
        want = np.array([identity, kept[0], identity, kept[1]], NDT)
        run = lambda xs: rt.run_named(plan, xs, JDT)
        for label, x in (("guarded", [big, 2, big, 3]), ("finite", [5, 2, 7, 3])):
            inputs = {"X": jnp.asarray(np.array(x, NDT))}
            for mode, outputs in (("eager", run(inputs)), ("jit", jax.jit(run)(inputs))):
                got = np.asarray(outputs["R"])
                assert np.array_equal(got, want), ("guard select", algebra, label, mode, got, want)
    print(f"guard select{sfx}: guard-false overflow/infinity/NaN gives the reduction identity "
          "(real, max-plus, min-plus, Boolean)")


def absent_read_pins(by: dict, sfx: str) -> None:
    """At a point where a read is out of range the term is the reduction identity whatever its other reads hold,
    and passes no gradient; so the output and gradients are those of the finite neighbour. An inline-unary read is
    `f(0)` there in a real node (the point counts) and discards the point in a tropical one. The plan is
    `relu_nan`'s copy node reading X twice and E once, E being out of range at the last two points, or empty."""
    inf, nan, finite = np.inf, np.nan, [1, 2, 3, 4]
    cases = [
        # algebra, extra keys of the E read, E, X, finite X, output, gradient by X, gradient by E
        ("real", {}, [5, 7], [1, 2, inf, nan], finite, [5, 28, 0, 0], [10, 28, 0, 0], [1, 4]),
        ("real", {}, [], [1, 2, inf, nan], finite, [0] * 4, [0] * 4, []),
        ("max_plus", {}, [5, 7], [1, 2, inf, nan], finite, [7, 11, -inf, -inf], [2, 2, 0, 0], [1, 1]),
        ("max_plus", {}, [], [1, 2, inf, nan], finite, [-inf] * 4, [0] * 4, []),
        ("min_plus", {}, [5, 7], [1, 2, -inf, nan], finite, [7, 11, inf, inf], [2, 2, 0, 0], [1, 1]),
        ("boolean", {}, [5, 7], [.5, .25, inf, nan], [.5, .25, 1, 1], [.5, .25, 0, 0], [1, 1, 0, 0], [0, 0]),
        ("max_plus", {"bool_to_tropical": True}, [1, 1], [1, 2, inf, nan], finite, [2, 4, -inf, -inf], [2, 2, 0, 0], [0, 0]),
        ("real", {"unary": "exp"}, [0, 0], finite, finite, [1, 4, 9, 16], [2, 4, 6, 8], [1, 4]),
        ("max_plus", {"unary": "exp"}, [0, 0], [1, 2, inf, nan], finite, [3, 5, -inf, -inf], [2, 2, 0, 0], [1, 1]),
    ]
    for algebra, keys, e, hot, cold, *want in cases:
        plan = copy.deepcopy(by["relu_nan" + sfx]["plan"])
        node = plan["nodes"][0]
        plan.update(nodes=[node], num_slots=3, input_slots=[0, 2], input_shapes=[[4], [len(e)]],
                    required_inputs=[("X", 0), ("E", 2)], materialized=[("R", node["dest"])])
        (read,) = node["terms"][0]["factors"]
        if algebra != "real":
            node.update(algebra=algebra, semantics=f"ordered_{algebra}_v1")
            read.update(tag="read", real_to_bool=False)
            if algebra != "boolean":
                read.update(bool_to_tropical=False)
        hole = {**read, "source_slot": 2, "safe_index": [0, 1, 0, 0] if e else [0] * 4,
                "mask": [bool(e), bool(e), False, False], **keys}
        node["terms"][0]["factors"] = [read, read, hole]
        run = lambda x, y: rt.run_named(plan, {"X": x, "E": y}, JDT)["R"]
        grad = jax.grad(lambda x, y: jnp.sum(run(x, y)), argnums=(0, 1))
        for label, x in (("absent", hot), ("finite", cold)):
            args = [jnp.asarray(np.array(v, NDT)) for v in (x, e)]
            for mode, f, g in (("eager", run, grad), ("jit", jax.jit(run), jax.jit(grad))):
                for what, got, w in zip(("value", "grad X", "grad E"), (f(*args), *g(*args)), want):
                    assert np.array_equal(np.asarray(got), np.array(w, NDT)), (
                        "absent read", algebra, keys, len(e), label, mode, what, got)

    # A scan step block: the masks are rows of the stacked tables. `A[0, 1]` is read only where `B[r - 1]` is absent.
    plan = by["grid_absent" + sfx]["plan"]
    grad = jax.grad(lambda xs: jnp.sum(rt.run_named(plan, xs, JDT)["G"]))
    hot, cold = ({n: reconstruct(v) for n, v in by[name + sfx]["inputs"].items()}
                 for name in ("grid_absent", "grid_absent_finite"))
    assert np.isinf(np.asarray(hot["A"])[0, 1]) and np.isfinite(np.asarray(cold["A"])).all()
    for mode, g in (("eager", grad), ("jit", jax.jit(grad))):
        got, want = g(hot), g(cold)
        for n in want:
            assert np.isfinite(want[n]).all() and np.any(np.asarray(want[n])), ("vacuous", n, want[n])
            assert np.array_equal(np.asarray(got[n]), np.asarray(want[n])), ("absent read in a step", mode, n, got[n], want[n])
    print(f"absent read{sfx}: an out-of-range read gives the reduction identity and a zero gradient beside inf/NaN "
          "(four algebras, empty source, cast, scan step); a real inline unary is f(0)")


def tropical_history_pins(by: dict, sfx: str) -> None:
    """A real reader of a max-/min-plus history under an Iverson guard: the history's unwritten cells are infinite
    (the premise, checked), and the reader's values and gradients are those worked out by hand from its written
    cells: `D[2, 1] = 3 Z[1]`, `D[2, 2] = 3 (Z[0] + A[0, 0])`, 0 elsewhere off the base column `D[r, 0] = Z[r]`."""
    d_a = np.zeros((3, 3))
    d_a[0, 0] = 3
    want = {"Z": [4, 4, 1], "A": d_a, "V": [0, 4, 0]}
    for tag, inf in (("max", -np.inf), ("min", np.inf)):
        fx = by[f"grid_hist_{tag}{sfx}"]
        inputs = {n: reconstruct(e) for n, e in fx["inputs"].items()}
        run = lambda xs: rt.run_named(fx["plan"], xs, JDT)
        grad = jax.grad(lambda xs: jnp.sum(run(xs)["D"]))
        for mode, f, g in (("eager", run, grad), ("jit", jax.jit(run), jax.jit(grad))):
            out, got = f(inputs), g(inputs)
            assert (np.asarray(out["H"])[0, 1:] == inf).all(), ("vacuous", tag, mode, out["H"])
            assert np.array_equal(np.asarray(out["D"]), np.array([[1, 0, 0], [2, 0, 0], [3, 6, 6]], NDT)), (
                "tropical history", tag, mode, out["D"])
            for n, w in want.items():
                assert np.array_equal(np.asarray(got[n]), np.array(w, NDT)), ("tropical history grad", tag, mode, n, got[n])
    print(f"tropical history{sfx}: a real reader under an Iverson guard sees no infinity of the unwritten cells "
          "(max-plus, min-plus; values and gradients)")


def _zero_scan_checks(by, sfx, cases, accepts):
    """Mutate only the named fault in a Lean-emitted zero-step plan; never evaluate its step block."""
    fx = by["kv_nat_zero" + sfx]
    inputs = {n: reconstruct(e) for n, e in fx["inputs"].items()}
    want = rt.run_named(fx["plan"], inputs, JDT)
    for label, mutate, reason in cases + [(label, mutate, None) for label, mutate in accepts]:
        for jit in (False, True):
            plan = copy.deepcopy(fx["plan"])
            scan = next(n for n in plan["nodes"] if n.get("kind") == "scan")
            assert scan["step_count"] == 0 and all(w["index"] == [] for w in scan["step_writes"])
            mutate(scan)
            run_block = rt._run_block
            ran = []

            def no_step(block, *args):
                assert block is not scan["step"], (label, "zero-step body was evaluated")
                ran.append(block)
                return run_block(block, *args)

            rt._run_block = no_step
            try:
                try:
                    run = lambda xs: rt.run_named(plan, xs, JDT)
                    got = jax.jit(run)(inputs) if jit else run(inputs)
                except ValueError as err:
                    assert reason is not None and reason in str(err), (label, jit, str(err), reason)
                else:
                    if reason is not None:
                        raise AssertionError(("zero-step metadata silently admitted", label, jit))
                    else:
                        # The scan node must run its blocks through the patch, or a step run would go unseen.
                        assert any(block is scan["base"] for block in ran), (label, jit, "base block run not observed")
                        assert got.keys() == want.keys(), label
                        for name in want:
                            assert np.array_equal(np.asarray(got[name]).view(UDT), np.asarray(want[name]).view(UDT)), (label, jit, name)
            finally:
                rt._run_block = run_block
    print(f"kv_nat_zero{sfx}: {len(cases)} zero-step refusals, {len(accepts)} accept-neighbours, eager/jit; no step executed", flush=True)


def zero_scan_node_pins(by: dict, sfx: str) -> None:
    def node(scan, kind):
        return next(n for n in scan["step"]["nodes"] if n.get("kind", "assign") == kind)

    def static_mask(scan):
        axiswise = node(scan, "axiswise")
        axiswise.pop("mask_context_rank")
        axiswise["include"] = [1] * int(np.prod(axiswise["shape"]))

    cases = [
        ("unknown pointwise fn", lambda s: node(s, "pointwise").update(fn="future"), "unsupported pointwise fn"),
        ("unknown axiswise fn", lambda s: node(s, "axiswise").update(fn="future"), "unsupported axiswise fn"),
        ("zero-step missing include", lambda s: node(s, "axiswise").pop("include"), "steps * prod(shape)"),
    ]
    cases += [(f"step kind {kind}", lambda s, k=kind: node(s, "pointwise").update(kind=k), "unsupported scan step node kind")
              for kind in ("future", "scan")]
    accepts = [(f"pointwise {fn}", lambda s, f=fn: node(s, "pointwise").update(fn=f))
               for fn in ("relu", "sigmoid", "tanh", "gelu", "leakyrelu")]
    accepts += [(f"axiswise {fn}", lambda s, f=fn: node(s, "axiswise").update(fn=f))
                for fn in ("softmax", "normalize", "l2normalize")]
    accepts.append(("static axiswise mask is not step-stacked", static_mask))
    _zero_scan_checks(by, sfx, cases, accepts)


def zero_scan_capture_write_pins(by: dict, sfx: str) -> None:
    cases = []
    for block in ("step", "base"):
        captures = block + "_captures"
        writes = block + "_writes"
        cases += [
            (f"{block} missing capture", lambda s, c=captures: s[c].pop(), "scan captures must cover block inputs"),
            (f"{block} duplicate capture", lambda s, c=captures: s[c].append(copy.deepcopy(s[c][0])), "duplicate scan capture input_slot"),
            (f"{block} noninput capture", lambda s, b=block, c=captures: s[c][0].update(
                input_slot=next(i for i in range(s[b]["num_slots"]) if i not in s[b]["input_slots"])),
             "scan capture input_slot is not a block input"),
        ]
        for bad in (-1, 10**6, True):
            cases += [
                (f"{block} capture input {bad}", lambda s, c=captures, v=bad: s[c][0].update(input_slot=v), "scan capture input_slot outside"),
                (f"{block} capture external {bad}", lambda s, c=captures, v=bad: next(x for x in s[c] if "external" in x).update(external=v),
                 "scan capture external outside"),
                (f"{block} write state {bad}", lambda s, w=writes, v=bad: s[w][0].update(state=v), f"{block} write state outside"),
                (f"{block} write output {bad}", lambda s, w=writes, v=bad: s[w][0].update(output_slot=v), f"{block} write output_slot outside"),
            ]
    for bad in (-1, 10**6, True):
        cases.append((f"step capture state {bad}", lambda s, v=bad: next(c for c in s["step_captures"] if "state" in c).update(state=v),
                      "scan capture state outside"))
        cases.append((f"step node dest {bad}", lambda s, v=bad: s["step"]["nodes"][0].update(dest=v), "scan step dest outside"))
        cases.append((f"step node source {bad}", lambda s, v=bad: next(n for n in s["step"]["nodes"] if n.get("kind") == "pointwise").update(source=v),
                      "scan step source outside"))
        cases.append((f"step factor source {bad}", lambda s, v=bad: next(
            f for n in s["step"]["nodes"] for t in n.get("terms", []) for f in t["factors"] if f.get("tag", "read") == "read").update(source_slot=v),
                      "scan step factor source_slot outside"))
    cases += [
        ("empty step term iteration shape", lambda s: s["step"]["nodes"][0]["terms"][0].update(iteration_shape=[]), "does not lead with step_extents"),
        ("wrong step term extent", lambda s: s["step"]["nodes"][0]["terms"][0]["iteration_shape"].__setitem__(0, 1), "does not lead with step_extents"),
        ("base cannot capture state", lambda s: s["base_captures"][0].update(state=s["base_captures"][0].pop("external")),
         "a base block cannot capture a scan state"),
        ("nonempty zero-step write", lambda s: s["step_writes"][0]["index"].append(0), "zero-step write index must be empty"),
        ("nonempty zero-step safe_index", lambda s: next(
            f for n in s["step"]["nodes"] for t in n.get("terms", []) for f in t["factors"] if f.get("tag", "read") == "read")["safe_index"].append(0),
         "step factor table is not steps * local entries"),
        ("nonempty zero-step mask", lambda s: next(
            f for n in s["step"]["nodes"] for t in n.get("terms", []) for f in t["factors"] if f.get("tag", "read") == "read")["mask"].append(1),
         "step factor table is not steps * local entries"),
    ]
    accepts = [
        ("unchanged empty tables", lambda s: None),
        ("step write output is a captured input", lambda s: s["step_writes"][0].update(output_slot=s["step"]["input_slots"][0])),
        ("base write output is a captured input", lambda s: s["base_writes"][0].update(output_slot=s["base"]["input_slots"][0])),
        ("last local output slot", lambda s: s["step_writes"][0].update(output_slot=s["step"]["num_slots"] - 1)),
        ("capture order is immaterial", lambda s: (s["base_captures"].reverse(), s["step_captures"].reverse())),
    ]
    _zero_scan_checks(by, sfx, cases, accepts)


DP_REAL_LIVE = lambda s, t: s <= t


def np_dp_hist(inp: dict, h0, unwritten: float, live=DP_REAL_LIVE, direction: str = "max") -> dict:
    """Plain-numpy reader of a history written by `H[:, 0] = h0`, `H[:, s+1] = W[:, s]`; cells not yet written hold
    `unwritten`. D[:, 0] = D0 and D[:, t+1] = max (`direction="min"`: min) over the slots s with `live(s, t)` of the history
    AS IT STANDS at step t (slot s is written iff s <= t, otherwise it still holds `unwritten`). `np_dp_realhist` and
    `np_dp_empty` are the max-plus instances, `dp_min_realhist` and `dp_min_empty` the min-plus ones."""
    agg, empty, _ = TROPICAL_NP[direction]
    w, d0 = (np.asarray(inp[n], dtype=np.float64) for n in ("W", "D0"))
    n_j, n_t = w.shape
    h = np.full((n_j, n_t), unwritten)
    h[:, 0] = h0
    h[:, 1:] = w[:, : n_t - 1]
    d = np.full((n_j, n_t), empty)
    d[:, 0] = d0
    for t in range(n_t - 1):
        for j in range(n_j):
            c = [h[j, s] if s <= t else unwritten for s in range(n_t) if live(s, t)]
            d[j, t + 1] = agg(c) if c else empty
    return dict(H=h, D=d)


def np_dp_realhist(inp: dict, live=DP_REAL_LIVE) -> dict:
    """Plain-numpy `dp_realhist`: H[:, 0] = H0, H[:, s+1] = W[:, s] (REAL history, unwritten cells hold 0); D = max-reader."""
    return np_dp_hist(inp, np.asarray(inp["H0"], dtype=np.float64), 0.0, live)


def dp_realhist_pins(by: dict, sfx: str) -> None:
    """`dp_realhist`: a MAX-PLUS reader of a REAL-written history (numeric twin of the Lean accept pin `maxOverReal`).
    All of H0 and W are negative and distinct, so an ignored guard would pick up the unwritten real 0 above every written
    value. Pins: state inits (real history `zero`, max-plus `D` `neg_inf`), the Iverson include table equals `s <= t`
    (step-major over (t, j, s)), Lean/eager/jit values against `np_dp_realhist`, non-vacuity against the unguarded max
    (which sees the unwritten zeros) and a coordinate-0 guard, and the gradient of a weighted loss w.r.t. W and H0
    (eager = jit = NumPy central differences, at a point where every max has a distinct winner)."""
    def scaled(a, b):
        a, b = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
        return float(np.max(np.abs(a - b) / np.maximum(1.0, np.abs(b))))

    nm = "dp_realhist" + sfx
    fx = by[nm]
    inp = {n: lean_array(e) for n, e in fx["inputs"].items()}
    assert set(inp) == {"H0", "W", "D0"} and inp["W"].shape == (3, 6), nm
    assert all(np.all(np.isfinite(a)) for a in inp.values()) and np.all(inp["H0"] < 0) and np.all(inp["W"] < 0), nm
    assert len(set(np.concatenate([inp["H0"], inp["W"].ravel()]).tolist())) == 21, (nm, "H0/W not distinct")
    reader_include(nm, fx, "max_plus", ["zero", "neg_inf"], 5, [5, 3, 6], [int(DP_REAL_LIVE(s, t)) for t in range(5) for _j in range(3) for s in range(6)])
    want = np_dp_realhist(inp)
    for who, out in conv_views(by, nm).items():
        for n in ("H", "D"):
            check_np(nm, who, n, out[n], want[n])
    alts = {"no guard (the unwritten zeros are live)": lambda s, t: True, "coordinate-0 guard": lambda s, t: s == 0}
    for label, alt in alts.items():
        gap = scaled(np_dp_realhist(inp, alt)["D"][:, 1:], want["D"][:, 1:])
        assert gap > 1e-2, (nm, "vacuous reference", label, gap)
        print(f"{nm}: non-vacuity gap vs {label}: {gap:.3e}", flush=True)
    print_conv_stats(nm)

    # ---- gradient of sum(cw * D[:, 1:]) w.r.t. W and H0: tie-free (independent plain loop), eager = jit = central differences
    h = want["H"]
    gaps = []
    for t in range(5):
        for j in range(3):
            c = sorted((h[j, s] for s in range(t + 1)), reverse=True)
            if len(c) >= 2:
                gaps.append(c[0] - c[1])
    assert len(gaps) >= 9 and min(gaps) > 1e-2, (nm, "not tie-free", min(gaps))
    cw = np.asarray([[0.7, -0.3, 0.9, -1.1, 0.5], [-1.1, 0.8, -0.6, 0.4, 1.3], [0.6, 1.2, -0.8, 0.3, -0.9]], dtype=NDT)
    jin = {n: jnp.asarray(a) for n, a in inp.items()}
    grad_plan = jax.grad(lambda m: jnp.sum(cw * rt.run_named(fx["plan"], {**jin, **m}, JDT)["D"][:, 1:6]))
    model_in = {n: jin[n] for n in ("H0", "W")}
    g_eager, g_jit = grad_plan(model_in), jax.jit(grad_plan)(model_in)
    loss_np = lambda m: float(np.sum(cw.astype(np.float64) * np_dp_realhist({**inp, **m})["D"][:, 1:6]))
    base = {n: inp[n].astype(np.float64) for n in ("H0", "W")}
    rng, fd_err = np.random.default_rng(17), 0.0
    for n in ("H0", "W"):
        ge, gj = np.asarray(g_eager[n], dtype=np.float64), np.asarray(g_jit[n], dtype=np.float64)
        assert np.all(np.isfinite(ge)) and float(np.max(np.abs(ge))) > 0, (nm, n, "non-finite / vacuous gradient")
        assert scaled(gj, ge) < GRAD_TOL[_DT], (nm, n, "jit vs eager gradient", scaled(gj, ge))
        dirn = {m: (rng.standard_normal(base[m].shape) if m == n else np.zeros_like(base[m])) for m in base}
        eps = 1e-6
        fd = (loss_np({m: base[m] + eps * dirn[m] for m in base}) - loss_np({m: base[m] - eps * dirn[m] for m in base})) / (2 * eps)
        dot = float(np.sum(ge * dirn[n]))
        assert abs(dot) > 0, (nm, n, "vacuous directional derivative")
        fd_err = max(fd_err, abs(fd - dot) / max(1.0, abs(dot)))
        assert fd_err < GRAD_FD_TOL[_DT], (nm, n, "gradient vs NumPy central differences", fd_err)
    print(f"{nm}: minimum best-vs-second gap {min(gaps):.3e}; grad eager = jit, vs central differences {fd_err:.3e} (tol {GRAD_FD_TOL[_DT]:.0e})", flush=True)


def np_dp_empty(inp: dict, slot0: float = -np.inf, live=DP_REAL_LIVE) -> dict:
    """Plain-numpy `dp_empty`: a MAX-PLUS history, H[:, 0] = `slot0` (the explicit empty base: `-inf`, the max-plus 0_K),
    H[:, s+1] = W[:, s], unwritten cells `-inf`; D[:, 0] = D0 and D[:, t+1] = max over the slots s with `live(s, t)` of H[:, s]."""
    return np_dp_hist(inp, slot0, -np.inf, live)


def dp_empty_pins(by: dict, sfx: str) -> None:
    """`dp_empty`: a max-plus history whose base is the explicit empty marker (`H[j, 0] := ∅`) and whose recurrence is
    `maxreduce(W[j, t])`; the marker abstains from the sort vote, so the state is max-plus and slot 0 is `-inf`, not the
    real `0` a state flipped to real would hold. Every W entry is negative, so slot 0 is value-visible at every step. Pins:
    both state inits `neg_inf`, the Iverson include table, exact (bitwise, incl. the `-inf` cells, no NaN) Lean / eager / jit
    values against `np_dp_empty`, non-vacuity against the flipped-to-real slot 0 (`0.0`, wins every max), and the
    gradient of a weighted loss over the finite columns w.r.t. W (eager = jit = the analytic argmax-count gradient)."""
    def scaled(a, b):
        a, b = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
        return float(np.max(np.abs(a - b) / np.maximum(1.0, np.abs(b))))

    nm = "dp_empty" + sfx
    fx = by[nm]
    inp = {n: lean_array(e) for n, e in fx["inputs"].items()}
    assert set(inp) == {"W", "D0"} and inp["W"].shape == (3, 6), (nm, sorted(inp))
    assert all(np.all(np.isfinite(a)) for a in inp.values()) and np.all(inp["W"] < 0), nm
    assert len(set(inp["W"].ravel().tolist())) == 18, (nm, "W not distinct")
    reader_include(nm, fx, "max_plus", ["neg_inf", "neg_inf"], 5, [5, 3, 6], [int(DP_REAL_LIVE(s, t)) for t in range(5) for _j in range(3) for s in range(6)])
    want = np_dp_empty(inp)
    assert np.all(np.isneginf(want["H"][:, 0])) and np.all(np.isneginf(want["D"][:, 1])) and np.all(np.isfinite(want["D"][:, 2:])), nm
    for who, out in conv_views(by, nm).items():
        for n in ("H", "D"):
            got = np.asarray(out[n], dtype=np.float64)
            assert not np.any(np.isnan(got)) and np.array_equal(got, want[n]), (nm, who, n, got.tolist(), want[n].tolist())
    trap = np_dp_empty(inp, slot0=0.0)
    assert np.all(trap["D"][:, 1:] != want["D"][:, 1:]) and np.all(trap["D"][:, 1:] == 0.0), (nm, "slot 0 not value-visible at every step")
    print(f"{nm}: H, D equal the numpy model exactly (Lean, eager, jit; slot 0 = -inf, D[:, 1] = -inf, no NaN); "
          f"a slot 0 flipped to real 0 changes every column of D[:, 1:] (trap D = {trap['D'][0, 1:].tolist()}, correct D = {want['D'][0, 1:].tolist()})", flush=True)

    # ---- gradient of sum(cw * D[:, 2:6]) w.r.t. W: D[j, t+1] = max W[j, 0..t-1] for t >= 1, so the gradient is cw at the argmax
    cw = np.asarray([[0.7, -0.3, 0.9, -1.1], [-1.1, 0.8, -0.6, 0.4], [0.6, 1.2, -0.8, 0.3]], dtype=NDT)
    ref = prefix_winner_counts(inp, cw, "max")
    jin = {n: jnp.asarray(a) for n, a in inp.items()}
    grad_plan = jax.grad(lambda m: jnp.sum(cw * rt.run_named(fx["plan"], {**jin, **m}, JDT)["D"][:, 2:6]))
    model_in = {"W": jin["W"]}
    for who, g in (("eager", grad_plan(model_in)), ("jit", jax.jit(grad_plan)(model_in))):
        ge = np.asarray(g["W"], dtype=np.float64)
        assert np.all(np.isfinite(ge)) and float(np.max(np.abs(ge))) > 0, (nm, who, "non-finite / vacuous gradient")
        assert scaled(ge, ref) < GRAD_TOL[_DT], (nm, who, "gradient vs argmax model", scaled(ge, ref))
    print(f"{nm}: grad W (eager = jit) equals the analytic argmax gradient, scaled {scaled(np.asarray(grad_plan(model_in)['W']), ref):.3e} "
          f"(tol {GRAD_TOL[_DT]:.0e}), no NaN from the -inf slot", flush=True)


def scaled_gap(a, b) -> float:
    a, b = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
    return float(np.max(np.abs(a - b) / np.maximum(1.0, np.abs(b))))


def reader_include(nm: str, fx: dict, algebra: str, init: list, steps: int, shape: list, include: list) -> None:
    """The single scan of `fx` has state init `init`, `steps` steps, and exactly one `algebra` (`max_plus` / `min_plus`) reader
    term whose Iverson include table equals `include` (step-major) over `shape`."""
    (sc,) = [n for n in fx["plan"]["nodes"] if n.get("kind") == "scan"]
    assert sc["step_count"] == steps and sc["state_init"] == init, (nm, sc["step_count"], sc.get("state_init"))
    (rd,) = [n for n in sc["step"]["nodes"] if n.get("algebra") == algebra and any(
        f.get("tag") == "iverson" for t in n.get("terms", []) for f in t["factors"])]
    (term,) = rd["terms"]
    (inc,) = [f["include"] for f in term["factors"] if f.get("tag") == "iverson"]
    assert term["iteration_shape"] == shape, (nm, term["iteration_shape"])
    assert inc == include, (nm, "Iverson include table")


def dp_min_segment_pins(by: dict, sfx: str) -> None:
    """`dp_min_segment`: `dp_segment` with `minreduce` (history recurrence and reader are one statement) on the NEGATED
    inputs, so the same cells win and the absorbing row is `+inf`. Pins: state init `pos_inf`, the Iverson include table,
    exact (bitwise, incl. the `+inf` cells, no NaN) Lean / eager / jit values against `np_dp_segment(..., "min")`, D equal to the
    negation of `dp_segment`'s D, non-vacuity against an unwindowed prefix and a coordinate-0 guard, and `jax.grad` through the
    emitted min scan at a point where every min of the loss rows has a distinct winner (eager = jit = a pure-JAX `jnp.min`
    model = NumPy central differences; the unit-weight gradient is integer argmin path counts, 0 on the `+inf` cells)."""
    nm = "dp_min_segment" + sfx
    fx = by[nm]
    inp = {n: lean_array(e) for n, e in fx["inputs"].items()}
    live = IV_LIVE["dp_segment"]
    assert set(inp) == {"D0", "W"} and inp["W"].shape == (5, 7), (nm, sorted(inp))
    assert not any(np.any(np.isnan(a)) or np.any(np.isneginf(a)) for a in inp.values()), (nm, "NaN / -inf input")
    assert np.isposinf(inp["D0"]).sum() == 1 and np.isposinf(inp["W"]).sum() == 2, (nm, "inputs")
    donor = {n: lean_array(e) for n, e in by["dp_segment" + sfx]["inputs"].items()}
    assert all(np.array_equal(inp[n], -donor[n]) for n in inp), (nm, "inputs are not the negation of dp_segment's")
    reader_include(nm, fx, "min_plus", ["pos_inf"], 6, [6, 3, 5], [int(live(s, t)) for t in range(6) for _j in range(3) for s in range(5)])
    d0, w = inp["D0"].astype(np.float64), inp["W"].astype(np.float64)
    want = np_dp_segment(d0, w, live, "min")
    for who, out in conv_views(by, nm).items():
        got = np.asarray(out["D"], dtype=np.float64)
        assert not np.any(np.isnan(got)) and np.array_equal(got, want), (nm, who, got.tolist(), want.tolist())
        neg = -np.asarray(conv_views(by, "dp_segment" + sfx)[who]["D"], dtype=np.float64)
        assert np.array_equal(got, neg), (nm, who, "D is not the negation of dp_segment's D", got.tolist(), neg.tolist())
    assert np.all(np.isposinf(want[1])) and np.all(np.isfinite(want[[0, 2]])), "absorbing row / finite rows"
    for label, alt in {"unwindowed prefix": lambda s, t: s <= t, "coordinate-0 guard": lambda s, t: s == 0}.items():
        assert not np.array_equal(np_dp_segment(d0, w, alt, "min"), want), (nm, "vacuous reference", label)
    print(f"{nm}: D equals the numpy double loop exactly (Lean, eager, jit) and the negation of dp_segment's D; row 1 absorbing +inf, no NaN", flush=True)

    # ---- gradient: tie-free (independent plain loop), eager = jit = pure-JAX jnp.min model = central differences --------
    rows = [0, 2]  # the finite output rows; row 1 is the absorbing +inf row (D0[1] = +inf)
    n_s, n_t = w.shape
    d, gaps = segment_tie_model(d0, w, live, rows, "min")
    assert np.array_equal(want[rows], d[rows]), (nm, "plain loop vs np_dp_segment (min)")
    assert len(gaps) >= 6 and min(gaps) > 1e-3, (nm, "not tie-free", len(gaps), min(gaps) if gaps else None)
    cw = np.asarray([[0.7, -0.3, 0.9, -1.1, 0.5, 1.3], [-1.1, 0.8, -0.6, 0.4, 1.3, -0.7]], dtype=NDT)
    jin = {n: jnp.asarray(a) for n, a in inp.items()}
    run = lambda m: rt.run_named(fx["plan"], m, JDT)["D"]

    def hand(m):  # pure JAX: jnp.min over the live candidates in a plain python loop, rows 0 and 2 only
        out = []
        for j in rows:
            dd = [m["D0"][j]]
            for t in range(n_t - 1):
                dd.append(jnp.min(jnp.stack([dd[s] + m["W"][s, t] for s in range(n_s) if live(s, t)])))
            out.append(jnp.stack(dd[1:]))
        return jnp.stack(out)

    loss_plan = lambda m: jnp.sum(cw * run(m)[jnp.asarray(rows)][:, 1:])
    ref = jax.grad(lambda m: jnp.sum(cw * hand(m)))(jin)
    g_eager = jax.grad(loss_plan)(jin)
    errors = {}
    for who, g in (("eager", g_eager), ("jit", jax.jit(jax.grad(loss_plan))(jin))):
        for n in ("D0", "W"):
            gn = np.asarray(g[n])
            assert np.all(np.isfinite(gn)) and float(np.max(np.abs(np.asarray(ref[n])))) > 0, (nm, who, n, "non-finite / vacuous", gn.tolist())
            errors[(who, n)] = scaled_gap(gn, ref[n])
            assert errors[(who, n)] < GRAD_TOL[_DT], (nm, who, n, "gradient vs pure-JAX", errors[(who, n)])
    loss_np = lambda m: float(np.sum(cw.astype(np.float64) * np_dp_segment(m["D0"], m["W"], live, "min")[rows][:, 1:]))
    base = {"D0": d0, "W": w}
    rng, fd_err = np.random.default_rng(13), 0.0
    for n in ("D0", "W"):
        dirn = {m: (rng.standard_normal(base[m].shape) * np.isfinite(base[m]) if m == n else np.zeros_like(base[m])) for m in base}
        eps = 1e-6
        fd = (loss_np({m: base[m] + eps * dirn[m] for m in base}) - loss_np({m: base[m] - eps * dirn[m] for m in base})) / (2 * eps)
        dot = float(np.sum(np.where(np.isfinite(base[n]), np.asarray(g_eager[n], dtype=np.float64), 0.0) * dirn[n]))
        assert abs(dot) > 0, (nm, n, "vacuous directional derivative")
        fd_err = max(fd_err, abs(fd - dot) / max(1.0, abs(dot)))
        assert fd_err < GRAD_FD_TOL[_DT], (nm, n, "gradient vs NumPy central differences", fd_err)
    print(f"{nm}: minimum best-vs-second gap {min(gaps):.3e}; weighted grad vs pure-JAX max scaled {max(errors.values()):.3e} "
          f"(tol {GRAD_TOL[_DT]:.0e}); vs central differences {fd_err:.3e} (tol {GRAD_FD_TOL[_DT]:.0e})", flush=True)
    gu = jax.grad(lambda m: jnp.sum(run(m)[jnp.asarray(rows)][:, 1:]))(jin)
    gw, g0 = np.asarray(gu["W"], dtype=np.float64), np.asarray(gu["D0"], dtype=np.float64)
    tol = GRAD_TOL[_DT]
    for n, g in (("W", gw), ("D0", g0)):
        assert np.all(np.isfinite(g)) and np.all(g > -tol) and np.all(np.abs(g - np.round(g)) < tol), (nm, n, "not non-negative integers", g.tolist())
    assert np.all(gw[np.isposinf(w)] == 0) and np.all(g0[np.isposinf(d0)] == 0), (nm, "gradient on +inf cells")
    n_terms = int(np.isfinite(want[rows][:, 1:]).sum())
    assert abs(g0.sum() - n_terms) < tol and np.all(g0[[i for i in range(len(d0)) if i not in rows]] == 0), (nm, "D0 path count", g0.tolist(), n_terms)
    fin_w = np.isfinite(w)
    assert gw[fin_w].max() > 0 and (gw[fin_w] == 0).any(), (nm, "trivial W gradient", gw.tolist())
    print(f"{nm}: unit-weight gradient is integer argmin path counts: W in [{gw.min():.0f}, {gw.max():.0f}] (sum {gw.sum():.0f}), "
          f"D0 = {g0.tolist()} (sum {g0.sum():.0f} = {n_terms} finite loss terms), exactly 0 on +inf cells", flush=True)


def dp_min_realhist_pins(by: dict, sfx: str) -> None:
    """`dp_min_realhist`: a MIN-PLUS reader of a REAL-written history (`dp_realhist` with `minreduce`). H0 and W are all
    positive and distinct, so an ignored guard would pick up the unwritten real 0 below every written value. Pins: state inits
    (real history `zero`, min-plus `D` `pos_inf`), the Iverson include table equals `s <= t`, Lean/eager/jit values against
    `np_dp_hist(..., direction="min")`, non-vacuity against the unguarded min, a coordinate-0 guard and a MAX reader (so this is not a max
    fixture in disguise), and the gradient of a weighted loss w.r.t. W and H0 (eager = jit = NumPy central differences, at a
    point where every min has a distinct winner)."""
    nm = "dp_min_realhist" + sfx
    fx = by[nm]
    inp = {n: lean_array(e) for n, e in fx["inputs"].items()}
    assert set(inp) == {"H0", "W", "D0"} and inp["W"].shape == (3, 6), nm
    assert all(np.all(np.isfinite(a)) for a in inp.values()) and np.all(inp["H0"] > 0) and np.all(inp["W"] > 0), nm
    assert len(set(np.concatenate([inp["H0"], inp["W"].ravel()]).tolist())) == 21, (nm, "H0/W not distinct")
    reader_include(nm, fx, "min_plus", ["zero", "pos_inf"], 5, [5, 3, 6], [int(DP_REAL_LIVE(s, t)) for t in range(5) for _j in range(3) for s in range(6)])
    want = np_dp_hist(inp, inp["H0"].astype(np.float64), 0.0, direction="min")
    for who, out in conv_views(by, nm).items():
        for n in ("H", "D"):
            check_np(nm, who, n, out[n], want[n])
    alts = {"no guard (the unwritten zeros are live)": lambda s, t: True, "coordinate-0 guard": lambda s, t: s == 0}
    for label, alt in alts.items():
        gap = scaled_gap(np_dp_hist(inp, inp["H0"].astype(np.float64), 0.0, alt, "min")["D"][:, 1:], want["D"][:, 1:])
        assert gap > 1e-2, (nm, "vacuous reference", label, gap)
        print(f"{nm}: non-vacuity gap vs {label}: {gap:.3e}", flush=True)
    gap = scaled_gap(np_dp_hist(inp, inp["H0"].astype(np.float64), 0.0, direction="max")["D"][:, 1:], want["D"][:, 1:])
    assert gap > 1e-2, (nm, "indistinguishable from a max reader", gap)
    print(f"{nm}: non-vacuity gap vs a max reader of the same history: {gap:.3e}", flush=True)
    print_conv_stats(nm)

    h = want["H"]
    gaps = []
    for t in range(5):
        for j in range(3):
            c = sorted(h[j, s] for s in range(t + 1))
            if len(c) >= 2:
                gaps.append(c[1] - c[0])
    assert len(gaps) >= 9 and min(gaps) > 1e-2, (nm, "not tie-free", min(gaps))
    cw = np.asarray([[0.7, -0.3, 0.9, -1.1, 0.5], [-1.1, 0.8, -0.6, 0.4, 1.3], [0.6, 1.2, -0.8, 0.3, -0.9]], dtype=NDT)
    jin = {n: jnp.asarray(a) for n, a in inp.items()}
    grad_plan = jax.grad(lambda m: jnp.sum(cw * rt.run_named(fx["plan"], {**jin, **m}, JDT)["D"][:, 1:6]))
    model_in = {n: jin[n] for n in ("H0", "W")}
    g_eager, g_jit = grad_plan(model_in), jax.jit(grad_plan)(model_in)
    loss_np = lambda m: float(np.sum(cw.astype(np.float64) * np_dp_hist({**inp, **m}, m["H0"], 0.0, direction="min")["D"][:, 1:6]))
    base = {n: inp[n].astype(np.float64) for n in ("H0", "W")}
    rng, fd_err = np.random.default_rng(17), 0.0
    for n in ("H0", "W"):
        ge, gj = np.asarray(g_eager[n], dtype=np.float64), np.asarray(g_jit[n], dtype=np.float64)
        assert np.all(np.isfinite(ge)) and float(np.max(np.abs(ge))) > 0, (nm, n, "non-finite / vacuous gradient")
        assert scaled_gap(gj, ge) < GRAD_TOL[_DT], (nm, n, "jit vs eager gradient", scaled_gap(gj, ge))
        dirn = {m: (rng.standard_normal(base[m].shape) if m == n else np.zeros_like(base[m])) for m in base}
        eps = 1e-6
        fd = (loss_np({m: base[m] + eps * dirn[m] for m in base}) - loss_np({m: base[m] - eps * dirn[m] for m in base})) / (2 * eps)
        dot = float(np.sum(ge * dirn[n]))
        assert abs(dot) > 0, (nm, n, "vacuous directional derivative")
        fd_err = max(fd_err, abs(fd - dot) / max(1.0, abs(dot)))
        assert fd_err < GRAD_FD_TOL[_DT], (nm, n, "gradient vs NumPy central differences", fd_err)
    print(f"{nm}: minimum best-vs-second gap {min(gaps):.3e}; grad eager = jit, vs central differences {fd_err:.3e} (tol {GRAD_FD_TOL[_DT]:.0e})", flush=True)


def dp_min_empty_pins(by: dict, sfx: str) -> None:
    """`dp_min_empty`: a min-plus history whose base is the explicit empty marker (`H[j, 0] := ∅`) and whose recurrence is
    `minreduce(W[j, t])`; the marker abstains from the sort vote, so the state is min-plus and slot 0 is `+inf`, not the real `0`
    a state flipped to real would hold (the sort-flip trap seen through min-plus). Every W entry is positive, so slot 0 is
    value-visible at every step. Pins: both state inits `pos_inf`, the Iverson include table, exact (bitwise, incl. the `+inf`
    cells, no NaN) Lean / eager / jit values against `np_dp_hist(..., direction="min")`, the flipped-to-real slot 0 (`0.0`, wins every min) differs
    from the correct values in EVERY column of D[:, 1:], and the gradient of a weighted loss over the finite columns w.r.t. W
    (eager = jit = the analytic argmin gradient)."""
    nm = "dp_min_empty" + sfx
    fx = by[nm]
    inp = {n: lean_array(e) for n, e in fx["inputs"].items()}
    assert set(inp) == {"W", "D0"} and inp["W"].shape == (3, 6), (nm, sorted(inp))
    assert all(np.all(np.isfinite(a)) for a in inp.values()) and np.all(inp["W"] > 0), nm
    assert len(set(inp["W"].ravel().tolist())) == 18, (nm, "W not distinct")
    reader_include(nm, fx, "min_plus", ["pos_inf", "pos_inf"], 5, [5, 3, 6], [int(DP_REAL_LIVE(s, t)) for t in range(5) for _j in range(3) for s in range(6)])
    want = np_dp_hist(inp, np.inf, np.inf, direction="min")
    assert np.all(np.isposinf(want["H"][:, 0])) and np.all(np.isposinf(want["D"][:, 1])) and np.all(np.isfinite(want["D"][:, 2:])), nm
    for who, out in conv_views(by, nm).items():
        for n in ("H", "D"):
            got = np.asarray(out[n], dtype=np.float64)
            assert not np.any(np.isnan(got)) and np.array_equal(got, want[n]), (nm, who, n, got.tolist(), want[n].tolist())
    trap = np_dp_hist(inp, 0.0, np.inf, direction="min")
    assert np.all(trap["D"][:, 1:] != want["D"][:, 1:]) and np.all(trap["D"][:, 1:] == 0.0), (nm, "slot 0 not value-visible at every step")
    print(f"{nm}: H, D equal the numpy model exactly (Lean, eager, jit; slot 0 = +inf, D[:, 1] = +inf, no NaN); "
          f"a slot 0 flipped to real 0 changes every column of D[:, 1:] (trap D = {trap['D'][0, 1:].tolist()}, correct D = {want['D'][0, 1:].tolist()})", flush=True)

    # ---- gradient of sum(cw * D[:, 2:6]) w.r.t. W: D[j, t+1] = min W[j, 0..t-1] for t >= 1, so the gradient is cw at the argmin
    cw = np.asarray([[0.7, -0.3, 0.9, -1.1], [-1.1, 0.8, -0.6, 0.4], [0.6, 1.2, -0.8, 0.3]], dtype=NDT)
    ref = prefix_winner_counts(inp, cw, "min")
    jin = {n: jnp.asarray(a) for n, a in inp.items()}
    grad_plan = jax.grad(lambda m: jnp.sum(cw * rt.run_named(fx["plan"], {**jin, **m}, JDT)["D"][:, 2:6]))
    model_in = {"W": jin["W"]}
    for who, g in (("eager", grad_plan(model_in)), ("jit", jax.jit(grad_plan)(model_in))):
        ge = np.asarray(g["W"], dtype=np.float64)
        assert np.all(np.isfinite(ge)) and float(np.max(np.abs(ge))) > 0, (nm, who, "non-finite / vacuous gradient", ge.tolist())
        assert scaled_gap(ge, ref) < GRAD_TOL[_DT], (nm, who, "gradient vs argmin model", scaled_gap(ge, ref))
    print(f"{nm}: grad W (eager = jit) equals the analytic argmin gradient, scaled {scaled_gap(np.asarray(grad_plan(model_in)['W']), ref):.3e} "
          f"(tol {GRAD_TOL[_DT]:.0e}), no NaN from the +inf slot", flush=True)


def kv_history_grad_pins(by: dict, sfx: str) -> None:
    """Final prior-history attention loss; Mk is autodiff-only, frozen in references/FD."""
    def scaled(a, b):
        a, b = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
        return float(np.max(np.abs(a - b) / np.maximum(1.0, np.abs(b))))

    def hand(inp):
        keys, vals, ys = [inp["K0"]], [inp["V0"]], [inp["Y0"]]
        for t in range(5):
            x = inp["X"][t]
            q = inp["Wq"] @ x
            p = jax.nn.softmax(jnp.stack([jnp.dot(key, q) for key in keys]))
            ys.append(sum((prob * val for prob, val in zip(p, vals)), jnp.zeros_like(inp["V0"])))
            keys.append(inp["Wk"] @ x)
            vals.append(inp["Wv"] @ x)
        return jnp.stack(ys, axis=1)

    model_names = ("Wq", "Wk", "Wv", "K0", "V0", "X", "Y0")
    fd_names = model_names[:-1]
    c = np.asarray([0.7, -1.1], dtype=NDT)
    for stem in ("kv_window", "kv_lag"):
        name = stem + sfx
        fx = by[name]
        sin = {n: lean_array(e) for n, e in fx["inputs"].items()}
        assert set(sin) == set(model_names) | {"Mk"}, (name, "unexpected float inputs")
        assert all(np.all(np.isfinite(a)) for a in sin.values()), (name, "non-finite float input")
        jin = {n: jnp.asarray(a) for n, a in sin.items()}
        model_in = {n: jin[n] for n in model_names}
        want = np_kv_history(sin)["Yh"]
        value_errors = {}
        for who, output in (("pure-JAX", hand(model_in)), ("pure-JAX-jit", jax.jit(hand)(model_in))):
            check_np(name, who, "Yh", output, want)
            value_errors[who] = scaled(output, want)

        def loss_plan(inp):
            return jnp.sum(c * rt.run_named(fx["plan"], inp, JDT)["Yh"][:, 5])

        def loss_hand(inp):
            return jnp.sum(c * hand(inp)[:, 5])

        grad_plan, grad_hand = jax.grad(loss_plan), jax.grad(loss_hand)
        grads = {"eager": grad_plan(jin), "jit": jax.jit(grad_plan)(jin),
                 "pure-JAX": grad_hand(model_in), "pure-JAX-jit": jax.jit(grad_hand)(model_in)}
        maxima, errors, absolute_errors = {}, {}, {}
        for who, g in grads.items():
            expected = sin if who in ("eager", "jit") else model_in
            assert set(g) == set(expected), (name, who, "missing float input gradient")
            maxima[who], errors[who], absolute_errors[who] = {}, {}, {}
            for n, v in g.items():
                a = np.asarray(v)
                assert a.shape == sin[n].shape and a.dtype == NDT, (name, who, n, "gradient shape/dtype")
                assert np.all(np.isfinite(a)), (name, who, n, "non-finite gradient; STOP without repair")
                maxima[who][n] = float(np.max(np.abs(a)))
            assert np.all(np.asarray(g["X"])[5] == 0), (name, who, "never-read X[5] gradient not EXACTLY zero")
            assert np.all(np.asarray(g["Y0"]) == 0), (name, who, "final loss depends on Y0")
            assert np.all(np.max(np.abs(np.asarray(g["X"])[:5]), axis=1) > 0), (name, who, "vacuous live X row gradient")
            for n in model_names:
                a = np.asarray(g[n])[:5] if n == "X" else np.asarray(g[n])
                ref = np.asarray(grads["pure-JAX"][n])[:5] if n == "X" else np.asarray(grads["pure-JAX"][n])
                errors[who][n] = scaled(a, ref)
                absolute_errors[who][n] = float(np.max(np.abs(a.astype(np.float64) - ref.astype(np.float64))))
                assert errors[who][n] < GRAD_TOL[_DT], (name, who, n, "TRUE attention gradient", errors[who][n])
                if n != "Y0":
                    assert maxima[who][n] > 0, (name, who, n, "vacuous model input gradient")
        eager_jit_errors = {n: scaled(grads["eager"][n], grads["jit"][n]) for n in sin}
        assert all(e < GRAD_TOL[_DT] for e in eager_jit_errors.values()), (name, "eager/jit gradient disagreement", eager_jit_errors)
        assert np.array_equal(bits(np.asarray(grads["eager"]["Mk"])), bits(np.asarray(grads["jit"]["Mk"]))), (
            name, "Mk gradient eager != jit BITWISE")
        original = np.asarray(grads["eager"]["Wq"])
        perturbed = original.copy()
        perturbed.flat[int(np.argmax(np.abs(original)))] += NDT(1e-3)
        canary = scaled(perturbed, original)
        assert canary >= GRAD_TOL[_DT], (name, "absolute-1e-3 gradient canary accepted: vacuous", canary)

        base = {n: a.astype(np.float64) for n, a in sin.items()}
        loss_np = lambda inp: float(np.sum(c.astype(np.float64) * np_kv_history(inp)["Yh"][:, 5]))
        rng = np.random.default_rng(7)
        fd_errors = {who: {} for who in grads}
        dots, directions = [], []
        # Isolated inputs catch omissions hidden by cancellation in joint directions.
        for index, selected in enumerate([*fd_names, None, None, None]):
            label = selected if selected is not None else f"joint-{index - len(fd_names) + 1}"
            direction = {n: np.zeros_like(a) for n, a in base.items()}
            for n in fd_names:
                if selected is None or selected == n:
                    direction[n] = rng.standard_normal(base[n].shape)
            direction["X"][5] = 0
            assert np.all(direction["Mk"] == 0) and np.all(direction["Y0"] == 0), (name, "FD changed frozen Mk/Y0")
            assert np.all(direction["X"][5] == 0), (name, "FD outside live X support")
            eps = 1e-6
            fd = (loss_np({n: base[n] + eps * direction[n] for n in base}) -
                  loss_np({n: base[n] - eps * direction[n] for n in base})) / (2 * eps)
            assert np.isfinite(fd), (name, label, "non-finite NumPy central difference")
            for who, g in grads.items():
                dot = float(sum(np.sum(np.asarray(g[n], dtype=np.float64) * direction[n]) for n in fd_names))
                assert abs(dot) > 0, (name, who, label, "vacuous directional derivative", dot)
                error = abs(fd - dot) / max(1.0, abs(dot))
                assert error < GRAD_FD_TOL[_DT], (name, who, label, "NumPy TRUE central differences", error)
                fd_errors[who][label] = error
                dots.append(abs(dot))
            directions.append(label)
        assert set(directions[:len(fd_names)]) == set(fd_names), (name, "FD missed a model input")
        max_err = max(e for per_input in errors.values() for e in per_input.values())
        fd_err = max(e for per_direction in fd_errors.values() for e in per_direction.values())
        report = {
            "fixture": name, "precision": _DT, "loss": "sum(C * Yh[:,5])", "C": c.tolist(),
            "model_inputs": list(model_names), "autodiff_inputs": sorted(sin),
            "frozen_in_independent_reference_and_FD": ["Mk"],
            "support": "all Wq/Wk/Wv/K0/V0; X rows 0..4; Y0 EXACTLY zero, frozen in FD",
            "independent_reference": "Python t=0..4 loops/lists; prior keys/values only; no Mk/plan/lax.scan",
            "numpy_reference": "unchanged np_kv_history true causal model",
            "model_tol": MODEL_TOL[_DT], "grad_tol": GRAD_TOL[_DT], "fd_tol": GRAD_FD_TOL[_DT],
            "value_errors": value_errors,
            "gradient_maxima": maxima, "gradient_errors": errors, "gradient_absolute_errors": absolute_errors,
            "gradient_max_scaled": max_err, "gradient_headroom": GRAD_TOL[_DT] / max(max_err, 1e-300),
            "gradient_headroom_per_input": {
                who: {n: GRAD_TOL[_DT] / max(e, 1e-300) for n, e in values.items()} for who, values in errors.items()},
            "eager_jit_errors": eager_jit_errors,
            "eager_jit_headroom_per_input": {n: GRAD_TOL[_DT] / max(e, 1e-300) for n, e in eager_jit_errors.items()},
            "all_float_inputs_finite_shape_keys_complete": True, "Mk_eager_jit_bitwise": True,
            "exact_zero_observed": "X[5] and Y0, all four gradient views",
            "FD_epsilon": eps, "FD_directions": directions, "FD_errors": fd_errors,
            "FD_max_scaled": fd_err, "FD_headroom": GRAD_FD_TOL[_DT] / max(fd_err, 1e-300),
            "FD_headroom_per_direction": {
                who: {n: GRAD_FD_TOL[_DT] / max(e, 1e-300) for n, e in values.items()} for who, values in fd_errors.items()},
            "absolute_directional_derivative_range": [min(dots), max(dots)],
            "absolute_1e-3_canary_error": canary, "canary_rejected": True,
        }
        print(f"gradients of {name}: every {len(sin)} float inputs finite, Mk eager == jit BITWISE; "
              f"TRUE model max scaled {max_err:.3e} (tol {GRAD_TOL[_DT]:.0e}, headroom {report['gradient_headroom']:.1f}x); "
              f"NumPy FD {len(fd_names)} isolated + 3 joint max scaled {fd_err:.3e} "
              f"(tol {GRAD_FD_TOL[_DT]:.0e}, headroom {report['FD_headroom']:.1f}x); "
              f"Mk frozen in refs/FD; {report['exact_zero_observed']}; absolute-1e-3 canary rejected", flush=True)
        print("kv-history-gradient-report: " + json.dumps(report, sort_keys=True), flush=True)


def layers_time_grad_pins(by: dict, sfx: str) -> None:
    """Whole-history losses: independent Python-loop JAX autodiff and NumPy central differences."""
    def scaled(a, b):
        a, b = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
        return float(np.max(np.abs(a - b) / np.maximum(1.0, np.abs(b))))

    def kv_hand(i):
        keys, values = i["Kz"], i["Vz"]
        ys = [i["Y0"]]
        for t in range(i["X"].shape[0] - 1):
            x = i["X"][t]
            q, k, v = i["Wq"] @ x, i["Wk"] @ x, i["Wv"] @ x
            keys = keys + i["Oh"][:, t, None] * k
            values = values + i["Oh"][:, t, None] * v
            p = jax.nn.softmax(keys @ q + i["Mk"][:, t])
            ys.append(p @ values)
        return jnp.stack(ys, axis=1)

    def time_layer_hand(i):
        h = i["H0"]
        hs = [h]
        for t in range(i["X"].shape[0] - 1):
            h = jnp.tanh(i["Wx"] @ i["X"][t] + i["U"] @ h)
            hs.append(h)
        zs = []
        for h in hs:
            layers = [h]
            for l in range(i["Wl"].shape[0] - 1):
                h = jnp.tanh(i["Wl"][l] @ h)
                layers.append(h)
            zs.append(jnp.stack(layers, axis=1))
        return jnp.stack(zs)

    def rnn_skew_hand(i):
        h1, h2 = i["H10"], i["H20"]
        hs = [h2]
        for t in range(i["X"].shape[0] - 1):
            n1 = jnp.tanh(i["W1"] @ i["X"][t] + i["U1"] @ h1)
            h2 = jnp.tanh(i["W2"] @ h1 + i["U2"] @ h2)
            h1 = n1
            hs.append(h2)
        return jnp.stack(hs, axis=1)

    def layer_skew_hand(i):
        h = i["H0"]
        hs = [h]
        for t in range(i["X"].shape[0] - 1):
            projected = i["Wx"] @ i["X"][t]
            layers = []
            for l in range(h.shape[0]):
                incoming = i["E0"][l] * projected
                for m in range(h.shape[0]):
                    incoming = incoming + i["Sh"][l, m] * h[m]
                layers.append(jnp.tanh(i["Wp"][l] @ incoming + i["Up"][l] @ h[l]))
            h = jnp.stack(layers)
            hs.append(h)
        return jnp.stack(hs, axis=2)

    specs = {
        "kv_cache": ("Yh", kv_hand, np_kv_cache, {"Wq", "Wk", "Wv"}),
        "time_layer": ("Zz", time_layer_hand, np_time_layer, set()),
        "rnn_skew": ("H2", rnn_skew_hand, np_rnn_skew, set()),
        "layer_skew": ("Hl", layer_skew_hand, np_layer_skew, {"E0", "Wx"}),
    }
    for stem, (out, hand, np_model, expected_nan) in specs.items():
        name = stem + sfx
        fx = by[name]
        sin = {n: lean_array(e) for n, e in fx["inputs"].items()}
        want = np_model(sin)[out]
        c = np.sin(1.0 + np.arange(want.size)).reshape(want.shape).astype(NDT)

        def loss_plan(inp):
            return jnp.sum(c * rt.run_named(fx["plan"], inp, JDT)[out])

        def loss_hand(inp):
            return jnp.sum(c * hand(inp))

        grad_plan = jax.grad(loss_plan)
        jit_grad_plan = jax.jit(grad_plan)
        value_in = {n: jnp.asarray(a) for n, a in sin.items()}
        value_grads = {"eager": grad_plan(value_in), "jit": jit_grad_plan(value_in)}
        for who, g in value_grads.items():
            nan = {n: int(np.isnan(np.asarray(v)).sum()) for n, v in g.items() if np.any(np.isnan(np.asarray(v)))}
            print(f"  {name} value-environment {who} NaN gradient inputs/counts: {nan}", flush=True)
            assert set(nan) == expected_nan, (name, who, "unexpected sentinel-gradient NaNs", nan)
            for n, v in g.items():
                assert np.all(np.isnan(np.asarray(v))) if n in expected_nan else np.all(np.isfinite(np.asarray(v))), (name, who, n)
        if expected_nan:
            sin["X"] = sin["X"].copy()
            sin["X"][-1] = NDT(0)
        jin = {n: jnp.asarray(a) for n, a in sin.items()}
        assert np.array_equal(np_model(sin)[out], want), (name, "numpy reference read the spare X row")
        hand_out = np.asarray(hand(jin))
        assert np.all(np.isfinite(hand_out)) and scaled(hand_out, want) < MODEL_TOL[_DT], (name, "pure-JAX loss output vs numpy")
        grads = {"eager": grad_plan(jin), "jit": jit_grad_plan(jin), "pure-JAX": jax.grad(loss_hand)(jin)}
        errors, sizes = {}, {}
        used_rows = 4 if stem == "rnn_skew" else 5
        for who, g in grads.items():
            assert sorted(g) == sorted(sin), (name, who, "missing float input gradient")
            for n, v in g.items():
                a = np.asarray(v)
                assert a.shape == sin[n].shape and a.dtype == NDT and np.all(np.isfinite(a)), (name, who, n, "gradient not finite or wrong shape/dtype")
                size = float(np.max(np.abs(a)))
                assert size > 1e-3, (name, who, n, "trivial gradient", size)
                sizes[n] = min(sizes.get(n, np.inf), size)
            assert np.all(np.asarray(g["X"])[5] == 0), (name, who, "never-read X[5] received gradient")
            assert np.all(np.max(np.abs(np.asarray(g["X"])[:used_rows]), axis=1) > 1e-3), (name, who, "a reachable X row has no real gradient")
            if stem == "rnn_skew":
                assert np.all(np.asarray(g["X"])[4] == 0), (name, who, "skewed H2 loss reaches X[4] before the next step")
            if stem == "time_layer":
                assert np.all(np.asarray(g["Wl"])[2] == 0), (name, who, "never-read Wl[2] received gradient")
            if stem == "kv_cache":
                for n in ("Oh", "Mk"):
                    assert np.all(np.isnan(sin[n][:, 5])) and np.all(np.asarray(g[n])[:, 5] == 0), (name, who, n, "never-read NaN time column")
            if who != "pure-JAX":
                errors[who] = max(scaled(v, grads["pure-JAX"][n]) for n, v in g.items())
                assert errors[who] < GRAD_TOL[_DT], (name, who, "gradient vs pure-JAX Python-loop model", errors[who])
        gx = np.array(grads["eager"]["X"])
        perturbed = gx.copy()
        perturbed.flat[int(np.argmax(np.abs(gx)))] += NDT(1e-3)
        canary = scaled(perturbed, gx)
        assert canary >= GRAD_TOL[_DT], (name, "gradient tolerance accepts an absolute 1e-3 perturbation: vacuous")

        base = {n: a.astype(np.float64) for n, a in sin.items()}
        loss_np = lambda inp: float(np.sum(c.astype(np.float64) * np_model(inp)[out]))
        rng = np.random.default_rng(7)
        fd_err, dots, fd_inputs = 0.0, [], {}
        # Isolated directions prevent cancellation from hiding an omitted input; joint directions also exercise interactions.
        for selected in [*base, None, None, None]:
            direction = {n: rng.standard_normal(a.shape) if selected is None or selected == n else np.zeros_like(a) for n, a in base.items()}
            direction["X"][5] = 0
            if stem == "time_layer":
                direction["Wl"][2] = 0
            if stem == "kv_cache":
                for n in ("Oh", "Mk"):
                    direction[n][:, 5] = 0
            assert all(np.all(d[~np.isfinite(base[n])] == 0) for n, d in direction.items()), (name, "finite differences perturb a NaN sentinel")
            eps = 1e-6
            fd = (loss_np({n: base[n] + eps * direction[n] for n in base}) -
                  loss_np({n: base[n] - eps * direction[n] for n in base})) / (2 * eps)
            assert np.isfinite(fd), (name, selected, "non-finite central difference")
            for who, g in grads.items():
                dot = float(sum(np.sum(np.asarray(g[n], dtype=np.float64) * direction[n]) for n in base))
                assert abs(dot) > 1e-3, (name, who, selected, "finite-difference direction is trivial", dot)
                error = abs(fd - dot) / max(1.0, abs(dot))
                assert error < GRAD_FD_TOL[_DT], (name, who, selected, "gradient vs NumPy central differences", error)
                fd_err = max(fd_err, error)
                dots.append(abs(dot))
                if selected is not None:
                    fd_inputs[selected] = max(fd_inputs.get(selected, 0.0), error)
        assert set(fd_inputs) == set(sin), (name, "finite differences missed a float input")
        max_err = max(errors.values())
        print(f"gradients of {name} ({out}, every {len(sin)} float inputs, eager/jit/pure-JAX finite): "
              f"max scaled eager {errors['eager']:.3e}, jit {errors['jit']:.3e} "
              f"(headroom {GRAD_TOL[_DT] / max(max_err, 1e-300):.1f}x); "
              f"NumPy FD {len(sin)} isolated + 3 joint directions max scaled {fd_err:.3e} "
              f"(headroom {GRAD_FD_TOL[_DT] / max(fd_err, 1e-300):.1f}x), |dot| {min(dots):.3e}..{max(dots):.3e}; "
              f"smallest input gradient max {min(sizes.values()):.3e}; absolute-1e-3 canary {canary:.3e}; "
              f"X[5]{', Wl[2]' if stem == 'time_layer' else ', Oh/Mk[:,5]' if stem == 'kv_cache' else ''} EXACTLY zero", flush=True)
        print(f"  {name} per-input gradient maxima: {sizes}; FD max scaled by isolated input: {fd_inputs}", flush=True)


def rnn_value_pins(by: dict, name: str, want: dict, wrong: dict) -> dict:
    """Non-vacuity of the numpy reference against each wrong model (> 1e-2, computed BEFORE the view loop so a data mutant fails here and not on a
    value pin), then every export on the Lean, eager and jit views against `want` at MODEL_TOL (check_np records the observed maxima). Returns the gaps."""
    gaps = {what: dict_gap(want, m) for what, m in wrong.items()}
    for what, g in gaps.items():
        assert g > 1e-2, (name, "the recurrent pin is indistinguishable from", what, g)
    for who, outs in conv_views(by, name).items():
        assert sorted(outs) == sorted(want), (name, who, sorted(outs))
        for n in sorted(want):
            check_np(name, who, n, outs[n], want[n])
        if "Pr" in want:
            pr = outs["Pr"].astype(np.float64)
            assert np.all(pr > 0) and abs(float(pr.sum()) - 1.0) < HEAD_ROWSUM_TOL[_DT], (name, who, "Pr is not a probability vector", pr.tolist())
        for n in sorted(want):  # the first state row is the initial state input, bitwise
            init = {"H": "H0", "Cc": "C0", "Hf": "Hf0", "Hb": "Hb0", "H1": "H10", "H2": "H20"}.get(n)
            if init is not None:
                assert np.array_equal(bits(outs[n][:, 0]), bits(lean_array(by[name]["inputs"][init]))), (name, who, n, "slot 0 is not the initial state")
    return gaps


def rnn_gate_ranges(name: str, gates: dict) -> str:
    """Every gate must be non-trivial: its min and max over the six steps and the four units are inside (0.05, 0.95)."""
    for g, v in gates.items():
        assert 0.05 < float(v.min()) and float(v.max()) < 0.95, (name, f"gate {g} is saturated for the chosen data", float(v.min()), float(v.max()))
    return ", ".join(f"{g} in [{float(v.min()):.2f}, {float(v.max()):.2f}]" for g, v in gates.items())


def rnn_plan_pins(fx: dict, kinds_after: list, exports: list) -> None:
    """ONE scan record with six steps, then exactly the stated post-scan nodes, and exactly the stated exports."""
    nodes = fx["plan"]["nodes"]
    assert nodes[0].get("kind") == "scan" and nodes[0]["step_count"] == 6, [n.get("kind") for n in nodes]
    assert [n.get("kind", "assign") for n in nodes[1:]] == kinds_after, [n.get("kind", "assign") for n in nodes]
    assert sorted(m for m, _ in fx["plan"]["materialized"]) == sorted(exports), fx["plan"]["materialized"]


def rnn_spare_slot(name: str, fx: dict) -> None:
    """The NEVER-READ slot: X row 6 is NaN and every export is finite (a step that read it would make the states NaN); setting it to 0.5 leaves
    EVERY export bitwise unchanged on the eager runtime (a step that read it would change the values)."""
    x = lean_array(fx["inputs"]["X"])
    assert np.all(np.isnan(x[6])) and np.all(np.isfinite(x[:6])), (name, "X is not six finite rows and a NaN spare row")
    xs = x.copy()
    xs[6, :] = NDT(0.5)
    base = {n: np.asarray(v) for n, v in EAGER[name]["eager"].items()}
    jin = {n: reconstruct(e) for n, e in fx["inputs"].items()}
    run = rt.run_named(fx["plan"], dict(jin, X=jnp.asarray(xs)), JDT)
    for n, b in base.items():
        assert np.all(np.isfinite(b)) and np.array_equal(bits(b), bits(np.asarray(run[n]))), (name, "export changed when the spare slot X[6] changed", n)


def rnn_causality(name: str, fx: dict, states: dict, heads: tuple = ()) -> str:
    """TIME CAUSALITY on the eager runtime: perturb `X[t]` (t = 0 .. 5). `states` maps an export to (time axis, backward?). A forward state is bitwise
    unchanged at every s <= t and moves at s = t + 1; a BACKWARD state (it has read X[5], .., X[6 - s] after s steps) is bitwise unchanged at every
    s <= 5 - t and moves at s = 6 - t. Every export in `heads` (reads the final state only) moves under every perturbation."""
    base = {n: np.asarray(v) for n, v in EAGER[name]["eager"].items()}
    x = lean_array(fx["inputs"]["X"])
    jin = {n: reconstruct(e) for n, e in fx["inputs"].items()}
    moved = []
    for t in range(6):
        xp = x.copy()
        xp[t, :] += NDT(0.5)
        run = rt.run_named(fx["plan"], dict(jin, X=jnp.asarray(xp)), JDT)
        for n, (axis, backward) in states.items():
            b, p = base[n], np.asarray(run[n])
            first = 6 - t if backward else t + 1
            for s in range(7):
                bs, ps = np.take(b, s, axis=axis), np.take(p, s, axis=axis)
                if s < first:
                    assert np.array_equal(bits(bs), bits(ps)), (name, n, f"slot {s} changed under a perturbation of X[{t}]", first)
                elif s == first:
                    d = float(np.max(np.abs(bs.astype(np.float64) - ps.astype(np.float64))))
                    assert d > 1e-4, (name, n, f"slot {s} did not respond to X[{t}]", d)
                    moved.append(d)
        for n in heads:
            d = float(np.max(np.abs(base[n].astype(np.float64) - np.asarray(run[n]).astype(np.float64))))
            assert d > 1e-4, (name, n, f"did not respond to X[{t}]", d)
    return f"smallest first response {min(moved):.2e}"


def rnn_gru_pins(by: dict, sfx: str) -> None:
    """Pins of `rnn_gru`: a GRU over six time steps (a per-step INPUT read `X[t, i]`, the state read through a renamed axis `Uz[d, e] · H[e, t]`,
    sigmoid and tanh gates, products of per-step intermediates, `1 - z` through the scalar input `Neg = -1`) and a sequence-to-one head `Lg[v] :=
    Wy[v, d] · H[d, 6]` (a PINNED read of the final state) with a softmax. Reference `np_gru`. Value pins on Lean, eager and jit for every export (H over
    all seven slots); non-vacuity against wrong models; gates non-trivial; structure; time causality; the never-read slot."""
    name = f"rnn_gru{sfx}"
    fx = by[name]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    assert sorted(fin) == sorted(["X", "H0", "Wz", "Uz", "Bz", "Wr", "Ur", "Br", "Wn", "Un", "Bn", "Neg", "Wy"]), sorted(fin)
    rnn_plan_pins(fx, ["assign", "assign", "axiswise"], ["H", "Lg", "Pr"])
    assert fin["Neg"].shape == () and float(fin["Neg"]) == -1.0, fin["Neg"]
    n_t, n_i = fin["X"].shape
    n_d, n_v = fin["H0"].shape[0], fin["Wy"].shape[0]
    ext = {"t": n_t, "i": n_i, "d": n_d, "v": n_v}
    assert len(set(ext.values())) == len(ext) and n_t == fx["plan"]["nodes"][0]["step_count"] + 1, ext
    assert fin["Wz"].shape == (n_d, n_i) and fin["Uz"].shape == (n_d, n_d) and fin["Bz"].shape == (n_d,) and fin["Wy"].shape == (n_v, n_d)
    want, gates = np_gru(fin)
    assert want["H"].shape == (n_d, n_t) and want["Lg"].shape == (n_v,) and want["Pr"].shape == (n_v,)
    gate_txt = rnn_gate_ranges(name, gates)
    wrong = {"update gate removed (h' = n)": np_gru(fin, no_update=True)[0], "reset gate removed": np_gru(fin, no_reset=True)[0],
             "1 - z and z swapped": np_gru(fin, swap_gate=True)[0], "no recurrence (U = 0)": np_gru(fin, no_recur=True)[0],
             "head reads step 5": np_gru(fin, head_step=5)[0]}
    gaps = rnn_value_pins(by, name, want, wrong)
    rnn_spare_slot(name, fx)
    cz = rnn_causality(name, fx, {"H": (1, False)}, heads=("Lg", "Pr"))
    print(f"rnn_gru{sfx}: extents t={n_t}, i={n_i}, d={n_d}, v={n_v} pairwise distinct; plan = ONE scan (step_count 6) then 2 assign + 1 softmax, exactly H, Lg, Pr "
          f"exported; Neg == -1; every export == numpy explicit-loop GRU (English definition) on Lean, eager and jit (H over all {n_t} slots, slot 0 = H0); "
          f"gates {gate_txt}; Pr positive, sums to 1; numpy differs from {', '.join(f'{w} by {g:.3f}' for w, g in gaps.items())}; X[6] NaN spare slot: "
          f"setting it to 0.5 leaves every export bitwise unchanged; causal: X[t] leaves H[:, s] bitwise unchanged for s <= t and moves it at s = t + 1 ({cz}), "
          f"Lg and Pr respond to every X[t]")
    print_conv_stats(name)


def rnn_lstm_pins(by: dict, sfx: str) -> None:
    """Pins of `rnn_lstm`: an LSTM with TWO states (`H`, `Cc`) in one scan, the new cell state routed through the per-step intermediate `Cn` read by both
    updates, and a readout `Yt[t, v] := Wy[v, d] · H[d, t]` at EVERY step after the scan (it keeps the time axis, t = 0 included). Reference
    `np_lstm`. Value pins on Lean, eager and jit; non-vacuity (forget gate ignored, output gate ignored, old cell in the hidden update, no cell state,
    readout at a wrong step); gates non-trivial; structure; time causality of H, Cc and the rows of Yt; the never-read slot."""
    name = f"rnn_lstm{sfx}"
    fx = by[name]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    assert sorted(fin) == sorted(["X", "H0", "C0"] + [f"{k}{g}" for g in "ifog" for k in "WUB"] + ["Wy"]), sorted(fin)
    rnn_plan_pins(fx, ["assign"], ["H", "Cc", "Yt"])
    n_t, n_i = fin["X"].shape
    n_d, n_v = fin["H0"].shape[0], fin["Wy"].shape[0]
    ext = {"t": n_t, "i": n_i, "d": n_d, "v": n_v}
    assert len(set(ext.values())) == len(ext) and n_t == fx["plan"]["nodes"][0]["step_count"] + 1, ext
    assert fin["C0"].shape == (n_d,) and fin["Ui"].shape == (n_d, n_d) and fin["Wy"].shape == (n_v, n_d)
    want, gates = np_lstm(fin)
    assert want["H"].shape == want["Cc"].shape == (n_d, n_t) and want["Yt"].shape == (n_t, n_v)
    gate_txt = rnn_gate_ranges(name, gates)
    wrong = {"forget gate ignored": np_lstm(fin, no_forget=True)[0], "output gate ignored": np_lstm(fin, no_out=True)[0],
             "hidden update from the OLD cell": np_lstm(fin, old_cell=True)[0], "no cell state (c' = i * g)": np_lstm(fin, no_cell=True)[0],
             "readout at step t + 1": np_lstm(fin, readout="next")[0], "readout at a fixed step": np_lstm(fin, readout="fixed")[0]}
    gaps = rnn_value_pins(by, name, want, wrong)
    for who, outs in conv_views(by, name).items():  # the readout is the product of the exported state with Wy, row by row, on every view
        assert np.max(np.abs(outs["Yt"].astype(np.float64) - outs["H"].astype(np.float64).T @ fin["Wy"].astype(np.float64).T)) < MODEL_TOL[_DT], (name, who)
    rnn_spare_slot(name, fx)
    cz = rnn_causality(name, fx, {"H": (1, False), "Cc": (1, False), "Yt": (0, False)})
    print(f"rnn_lstm{sfx}: extents t={n_t}, i={n_i}, d={n_d}, v={n_v} pairwise distinct; plan = ONE scan (step_count 6) then 1 assign, exactly H, Cc, Yt exported; "
          f"every export == numpy explicit-loop LSTM (English definition) on Lean, eager and jit (slot 0 = H0, C0; Yt has shape [{n_t}, {n_v}] and includes t = 0); "
          f"gates {gate_txt}; numpy differs from {', '.join(f'{w} by {g:.3f}' for w, g in gaps.items())}; X[6] spare slot: setting it to 0.5 leaves "
          f"every export bitwise unchanged; causal: X[t] leaves H, Cc, Yt row s bitwise unchanged for s <= t and moves it at s = t + 1 ({cz})")
    print_conv_stats(name)


def rnn_bi_pins(by: dict, sfx: str) -> None:
    """Pins of `rnn_bi`: a bidirectional tanh-RNN in ONE scan: the forward layer reads `X[t, i]`, the backward layer the REVERSED read `X[5 - t, i]`, and
    the two final states are read by pinned reads in ONE two-term head statement feeding a softmax. Reference `np_birnn`. Value pins on Lean,
    eager and jit; non-vacuity (forward only, backward only, backward NOT reversed, final states swapped, no backward recurrence); structure; time
    causality: the forward state is bitwise unchanged for s <= t and moves at s = t + 1, the BACKWARD state is unchanged for s <= 5 - t and moves at
    s = 6 - t; the never-read slot (the reversed read never touches row 6 either)."""
    name = f"rnn_bi{sfx}"
    fx = by[name]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    assert sorted(fin) == sorted(["X", "Hf0", "Hb0", "Wf", "Uf", "Wb", "Ub", "Wo", "Wp"]), sorted(fin)
    rnn_plan_pins(fx, ["assign", "assign", "axiswise"], ["Hf", "Hb", "Lg", "Pr"])  # node 1 = Lg (ONE assign node with two terms), node 2 = the softmax operand, then the softmax
    n_t, n_i = fin["X"].shape
    n_d, n_v = fin["Hf0"].shape[0], fin["Wo"].shape[0]
    ext = {"t": n_t, "i": n_i, "d": n_d, "v": n_v}
    assert len(set(ext.values())) == len(ext) and n_t == fx["plan"]["nodes"][0]["step_count"] + 1, ext
    assert fin["Wo"].shape == fin["Wp"].shape == (n_v, n_d) and fin["Ub"].shape == (n_d, n_d)
    want = np_birnn(fin)
    assert want["Hf"].shape == want["Hb"].shape == (n_d, n_t) and want["Lg"].shape == (n_v,)
    assert not np.allclose(want["Hf"], want["Hb"]) and not np.array_equal(fin["Wo"], fin["Wp"])
    wrong = {"forward only": np_birnn(fin, forward_only=True), "backward only": np_birnn(fin, backward_only=True),
             "backward layer NOT reversed": np_birnn(fin, no_reverse=True), "final states swapped": np_birnn(fin, swap_final=True),
             "no backward recurrence (Ub = 0)": np_birnn(fin, no_back_recur=True)}
    gaps = rnn_value_pins(by, name, want, wrong)
    rnn_spare_slot(name, fx)
    cz = rnn_causality(name, fx, {"Hf": (1, False), "Hb": (1, True)}, heads=("Lg", "Pr"))
    print(f"rnn_bi{sfx}: extents t={n_t}, i={n_i}, d={n_d}, v={n_v} pairwise distinct; plan = ONE scan (step_count 6) then 2 assign (Lg with its two terms in one node, the softmax operand) + 1 softmax, "
          f"exactly Hf, Hb, Lg, Pr exported; every export == numpy explicit-loop bidirectional RNN (English definition) on Lean, eager and jit; "
          f"numpy differs from {', '.join(f'{w} by {g:.3f}' for w, g in gaps.items())}; X[6] spare slot: setting it to 0.5 leaves every export bitwise "
          f"unchanged; causal: X[t] leaves Hf[:, s] bitwise unchanged for s <= t and moves it at s = t + 1, leaves Hb[:, s] unchanged for s <= 5 - t and "
          f"moves it at s = 6 - t ({cz})")
    print_conv_stats(name)


def rnn_stack_pins(by: dict, sfx: str) -> None:
    """Pins of `rnn_stack`: a two-layer Elman RNN in ONE scan. Layer 2 reads layer 1's NEW state of the SAME step through the per-step intermediate `N1`
    (`A2[d] := W2[d, e] · N1[e] + U2[d, f] · H2[f, t]`): a within-step dependency between two states. Reference `np_stack`. Value pins on Lean,
    eager and jit for H1 and H2 over all seven slots; non-vacuity (layer 2 reads the OLD h1 [the key one], no recurrence in layer 2, no input to layer 2,
    no recurrence in layer 1, outputs swapped); structure (ONE scan, no post-scan node); the never-read slot. THE WITHIN-STEP DEPENDENCY PIN is the time
    causality: perturbing X[t] leaves H1 and H2 bitwise unchanged for s <= t and BOTH move at s = t + 1 (H2 moves in the SAME step because it reads
    N1); a model whose layer 2 read the old H1 would first move H2 at s = t + 2, so the `moves at s == first` assertion rejects it."""
    name = f"rnn_stack{sfx}"
    fx = by[name]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    assert sorted(fin) == sorted(["X", "H10", "H20", "W1", "U1", "W2", "U2"]), sorted(fin)
    rnn_plan_pins(fx, [], ["H1", "H2"])
    n_t, n_i = fin["X"].shape
    n_d = fin["H10"].shape[0]
    ext = {"t": n_t, "i": n_i, "d": n_d}
    assert len(set(ext.values())) == len(ext) and n_t == fx["plan"]["nodes"][0]["step_count"] + 1, ext
    assert fin["W1"].shape == (n_d, n_i) and fin["U1"].shape == fin["W2"].shape == fin["U2"].shape == (n_d, n_d) and fin["H20"].shape == (n_d,)
    want = np_stack(fin)
    assert want["H1"].shape == want["H2"].shape == (n_d, n_t)
    assert not np.allclose(want["H1"], want["H2"])
    wrong = {"layer 2 reads the OLD h1": np_stack(fin, old_state=True), "no recurrence in layer 2 (U2 = 0)": np_stack(fin, no_recur2=True),
             "no input to layer 2 (W2 = 0)": np_stack(fin, no_input2=True), "no recurrence in layer 1 (U1 = 0)": np_stack(fin, no_recur1=True),
             "layers' outputs swapped": np_stack(fin, swap_out=True)}
    gaps = rnn_value_pins(by, name, want, wrong)  # the non-vacuity gaps fire first on a zeroed-matrix data mutant
    for w in ("W1", "U1", "W2", "U2"):  # generic weights: no zero entry, so a dropped term or a zeroed matrix is visible
        assert np.all(fin[w] != 0), (name, w, "a weight entry is zero")
    rnn_spare_slot(name, fx)
    cz = rnn_causality(name, fx, {"H1": (1, False), "H2": (1, False)})
    print(f"rnn_stack{sfx}: extents t={n_t}, i={n_i}, d={n_d} pairwise distinct; plan = ONE scan (step_count 6), no post-scan node, exactly H1, H2 exported; "
          f"every export == numpy explicit-loop two-layer RNN (English definition) on Lean, eager and jit (all {n_t} slots, slot 0 = the initial states); "
          f"numpy differs from {', '.join(f'{w} by {g:.3f}' for w, g in gaps.items())}; X[6] spare slot: setting it to 0.5 leaves every export bitwise "
          f"unchanged; WITHIN-STEP dependency: X[t] leaves H1 and H2 bitwise unchanged for s <= t and BOTH move at s = t + 1, H2 in the SAME step "
          f"({cz})")
    print_conv_stats(name)


def np_ssm(inp: dict) -> dict:
    """Diagonal SSM by explicit time stepping, including the initial state and its readout."""
    f = {n: np.asarray(v, dtype=np.float64) for n, v in inp.items()}
    h = f["H0"].copy()
    hs, ys = [h], [f["Wy"] @ h]
    for x in f["X"][:-1]:
        h = f["A"] * h + f["B"] @ x
        hs.append(h)
        ys.append(f["Wy"] @ h + f["Wd"] @ x)
    return {"H": np.stack(hs, axis=1), "Y": np.stack(ys, axis=1)}


def np_ssm_convolution(inp: dict) -> dict:
    """Closed-form initial response plus causal convolution; never reads a previous computed state."""
    f = {n: np.asarray(v, dtype=np.float64) for n, v in inp.items()}
    steps = f["X"].shape[0] - 1
    powers = f["A"][:, None] ** np.arange(steps + 1)
    h = f["H0"][:, None] * powers
    drive = f["B"] @ f["X"][:steps].T
    for d in range(len(f["A"])):
        h[d, 1:] += np.convolve(powers[d, :steps], drive[d], mode="full")[:steps]
    y = f["Wy"] @ h
    y[:, 1:] += f["Wd"] @ f["X"][:steps].T
    return {"H": h, "Y": y}


def ssm_pins(by: dict, sfx: str) -> None:
    """Recurrence/convolution equivalence, geometric impulse response, diagonal independence and causality."""
    name = f"ssm_diag{sfx}"
    fx = by[name]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    assert sorted(fin) == sorted(["X", "H0", "A", "B", "Wy", "Wd"]), sorted(fin)
    rnn_plan_pins(fx, [], ["H", "Y"])
    n_t, n_i = fin["X"].shape
    n_d, n_v = fin["H0"].size, fin["Wy"].shape[0]
    assert n_t == 7 and len({n_t, n_i, n_d, n_v}) == 4, (name, n_t, n_i, n_d, n_v)
    assert fin["A"].shape == (n_d,) and fin["B"].shape == (n_d, n_i), name
    assert fin["Wy"].shape == (n_v, n_d) and fin["Wd"].shape == (n_v, n_i), name
    want, convolution = np_ssm(fin), np_ssm_convolution(fin)
    old_y = np.column_stack((want["Y"][:, 0], fin["Wy"].astype(np.float64) @ want["H"][:, :-1]
                             + fin["Wd"].astype(np.float64) @ fin["X"][:-1].astype(np.float64).T))
    wrong = {
        "no recurrence": np_ssm(dict(fin, A=np.zeros_like(fin["A"]))),
        "shared decay": np_ssm(dict(fin, A=np.full_like(fin["A"], np.mean(fin["A"])))),
        "no initial state": np_ssm(dict(fin, H0=np.zeros_like(fin["H0"]))),
        "no input drive": np_ssm(dict(fin, B=np.zeros_like(fin["B"]))),
        "no direct skip": np_ssm(dict(fin, Wd=np.zeros_like(fin["Wd"]))),
        "readout uses OLD state": {"H": want["H"], "Y": old_y},
    }
    gaps = rnn_value_pins(by, name, want, wrong)
    assert np.all((np.abs(fin["A"]) > 0.5) & (np.abs(fin["A"]) < 1.0)), (name, "nontrivial stable decays")
    assert np.any(fin["A"] < 0) and np.any(fin["A"] > 0) and len(np.unique(fin["A"])) == n_d, name
    assert np.all(fin["H0"] != 0), (name, "nonzero initial state")
    for who, outs in conv_views(by, name).items():
        for n in ("H", "Y"):
            check_np(name, f"{who} convolution", n, outs[n], convolution[n])
    rnn_spare_slot(name, fx)
    causality = rnn_causality(name, fx, {"H": (1, False), "Y": (1, False)})

    f = {n: v.astype(np.float64) for n, v in fin.items()}
    powers = f["A"][:, None] ** np.arange(n_t)
    jin = {n: reconstruct(e) for n, e in fx["inputs"].items()}
    run = lambda inp: rt.run_named(fx["plan"], inp, JDT)
    run_jit = jax.jit(run)
    pulse = np.asarray([0.4, -0.3, 0.2], dtype=NDT)
    assert pulse.size == n_i and np.all(np.abs(f["B"] @ pulse) > 1e-3), name
    h_impulse = np.zeros_like(want["H"])
    h_impulse[:, 1:] = (f["B"] @ pulse)[:, None] * powers[:, :-1]
    y_impulse = f["Wy"] @ h_impulse
    y_impulse[:, 1] += f["Wd"] @ pulse
    cases = {
        "impulse": (np.zeros_like(fin["H0"]), {"H": h_impulse, "Y": y_impulse}),
        "initial only": (fin["H0"], {"H": f["H0"][:, None] * powers, "Y": f["Wy"] @ (f["H0"][:, None] * powers)}),
        "zero response": (np.zeros_like(fin["H0"]), {"H": np.zeros_like(want["H"]), "Y": np.zeros_like(want["Y"])}),
    }
    for case, (h0, expected) in cases.items():
        x = np.zeros_like(fin["X"])
        x[-1] = np.nan
        if case == "impulse":
            x[0] = pulse
        inp = dict(jin, X=jnp.asarray(x), H0=jnp.asarray(h0))
        for who, runner in (("eager", run), ("jit", run_jit)):
            outs = runner(inp)
            for n in ("H", "Y"):
                check_np(name, f"{who} {case}", n, outs[n], expected[n])
                if case == "zero response":
                    assert np.all(np.asarray(outs[n]) == 0), (name, who, "zero response", n)

    for d in range(n_d):
        h0 = fin["H0"].copy()
        h0[d] += NDT(0.5)
        for who, runner in (("eager", run), ("jit", run_jit)):
            h = np.asarray(runner(dict(jin, H0=jnp.asarray(h0)))["H"])
            base = np.asarray(EAGER[name][who]["H"])
            others = np.arange(n_d) != d
            assert np.array_equal(bits(h[others]), bits(base[others])), (name, who, "state coordinates mixed", d)
            delta = np.zeros_like(want["H"])
            delta[d] = float(h0[d] - fin["H0"][d]) * powers[d]
            check_np(name, f"{who} initial-coordinate perturbation", "H", h, want["H"] + delta)
    print(f"{name}: extents t={n_t}, i={n_i}, d={n_d}, v={n_v} pairwise distinct; ONE six-step scan, exactly H and Y histories; "
          f"Lean/eager/jit == numpy recurrence AND causal convolution; "
          f"non-vacuity gaps {', '.join(f'{w}={g:.3f}' for w, g in gaps.items())}; "
          f"causality ({causality}), NaN spare slot never read; eager/jit geometric impulse, initial-only and exact-zero responses; "
          f"each initial-state coordinate affects only itself in H")
    print_conv_stats(name)


def rnn_grad_pins(by: dict, sfx: str) -> None:
    """Gradient pins (backpropagation THROUGH TIME) of the recurrent and diagonal-SSM fixtures: `jax.grad` of `L = sum(C * out)` through the emitted scan over EVERY float
    input (eager and jit), with `out` = the logits `Lg` for the GRU and the bidirectional RNN (not the softmax: a softmax loss is nearly degenerate) and
    `H[:, 6]` together with the per-step readout `Yt` for the LSTM, or the final readout `Y[:, 6]` for the SSM, against (a) the autodiff of a pure-JAX model written from the definition as an unrolled
    Python loop (no plan, no scan, `Neg` read as a plain input) and (b) central finite differences of the float64 numpy models (explicit loops) along
    random directions with `Neg` FROZEN where present (the GRU numpy model hard-codes the minus); the SSM finite differences use the convolution oracle.
    X row 6 (never read) has EXACTLY zero gradient, X rows 0 .. 5 a real one
    (information flows back through all six steps), the gradients with respect to the initial states and every weight are non-trivial."""

    def scaled(a, b):
        a, b = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
        return float(np.max(np.abs(a - b) / np.maximum(1.0, np.abs(b))))

    sig = jax.nn.sigmoid

    def gru_hand(i):
        h = i["H0"]
        for t in range(6):
            x = i["X"][t]
            z = sig(i["Wz"] @ x + i["Uz"] @ h + i["Bz"])
            r = sig(i["Wr"] @ x + i["Ur"] @ h + i["Br"])
            n = jnp.tanh(i["Wn"] @ x + r * (i["Un"] @ h) + i["Bn"])
            h = n + i["Neg"] * z * n + z * h  # (1 - z) * n + z * h with the minus through the scalar input Neg
        return [i["Wy"] @ h]

    def lstm_hand(i):
        h, c = i["H0"], i["C0"]
        hs = [h]
        for t in range(6):
            x = i["X"][t]
            ig = sig(i["Wi"] @ x + i["Ui"] @ h + i["Bi"])
            fg = sig(i["Wf"] @ x + i["Uf"] @ h + i["Bf"])
            og = sig(i["Wo"] @ x + i["Uo"] @ h + i["Bo"])
            gg = jnp.tanh(i["Wg"] @ x + i["Ug"] @ h + i["Bg"])
            c = fg * c + ig * gg
            h = og * jnp.tanh(c)
            hs.append(h)
        return [h, jnp.stack([i["Wy"] @ hh for hh in hs])]

    def bi_hand(i):
        hf, hb = i["Hf0"], i["Hb0"]
        for t in range(6):
            hf = jnp.tanh(i["Wf"] @ i["X"][t] + i["Uf"] @ hf)
            hb = jnp.tanh(i["Wb"] @ i["X"][5 - t] + i["Ub"] @ hb)
        return [i["Wo"] @ hf + i["Wp"] @ hb]

    def stack_hand(i):
        h1, h2 = i["H10"], i["H20"]
        for t in range(6):
            n1 = jnp.tanh(i["W1"] @ i["X"][t] + i["U1"] @ h1)
            h2 = jnp.tanh(i["W2"] @ n1 + i["U2"] @ h2)  # layer 2 reads the NEW layer-1 state of the same step
            h1 = n1
        return [h2]

    def ssm_hand(i):
        h = i["H0"]
        for t in range(6):
            h = i["A"] * h + i["B"] @ i["X"][t]
        return [i["Wy"] @ h + i["Wd"] @ i["X"][5]]

    # name -> (the plan's outputs entering the loss, the pure-JAX model, the numpy model of the SAME outputs)
    specs = {
        f"rnn_gru{sfx}": (lambda r: [r["Lg"]], gru_hand, lambda i: [np_gru(i)[0]["Lg"]]),
        f"rnn_lstm{sfx}": (lambda r: [r["H"][:, 6], r["Yt"]], lstm_hand, lambda i: [np_lstm(i)[0]["H"][:, 6], np_lstm(i)[0]["Yt"]]),
        f"rnn_bi{sfx}": (lambda r: [r["Lg"]], bi_hand, lambda i: [np_birnn(i)["Lg"]]),
        f"rnn_stack{sfx}": (lambda r: [r["H2"][:, 6]], stack_hand, lambda i: [np_stack(i)["H2"][:, 6]]),  # H2 only: W1, U1, H10 reach the loss THROUGH layer 2
        f"ssm_diag{sfx}": (lambda r: [r["Y"][:, 6]], ssm_hand, lambda i: [np_ssm_convolution(i)["Y"][:, 6]]),
    }
    lines = []
    for name, (take, hand, np_model) in specs.items():
        fx = by[name]
        sin = {n: lean_array(e) for n, e in fx["inputs"].items()}
        jin = {n: jnp.asarray(a) for n, a in sin.items()}
        cs = [np.sin(1.0 + np.arange(o.size)).reshape(o.shape).astype(NDT) for o in np_model({n: a.astype(np.float64) for n, a in sin.items()})]

        def loss_plan(inp, cs=cs, fx=fx, take=take):
            return sum(jnp.sum(c * o) for c, o in zip(cs, take(rt.run_named(fx["plan"], inp, JDT))))

        def loss_hand(inp, cs=cs, hand=hand):
            return sum(jnp.sum(c * o) for c, o in zip(cs, hand(inp)))

        grads = {"eager": jax.grad(loss_plan)(jin), "jit": jax.jit(jax.grad(loss_plan))(jin)}
        g_hand = jax.grad(loss_hand)(jin)
        assert np.all(np.asarray(g_hand["X"])[6] == 0), (name, "the pure-JAX model reads X[6]")
        err, smallest = {}, {}
        for who, g in grads.items():
            assert sorted(g) == sorted(sin), (name, who, sorted(g))
            assert all(np.all(np.isfinite(np.asarray(v))) and np.asarray(v).dtype == NDT for v in g.values()), (name, who, "gradient not finite")
            assert np.all(np.asarray(g["X"])[6] == 0), (name, who, "the never-read X row 6 received gradient")
            rows = np.max(np.abs(np.asarray(g["X"])[:6]), axis=1)
            assert np.all(rows > 1e-3), (name, who, "an X row 0 .. 5 has no real gradient: information does not flow back through all six steps", rows.tolist())
            for n, v in g.items():
                smallest[n] = min(smallest.get(n, np.inf), float(np.max(np.abs(np.asarray(v)))))
                assert smallest[n] > 1e-3, (name, "trivial gradient", who, n, smallest[n])
                e_ref = scaled(v, g_hand[n])
                assert e_ref < GRAD_TOL[_DT], (f"gradient pin: {name} vs the pure-JAX unrolled model", who, n, e_ref)
                err[n] = max(err.get(n, 0.0), e_ref)
        gx = np.array(grads["eager"]["X"])
        gp = gx.copy()
        gp.flat[int(np.argmax(np.abs(gx)))] += NDT(1e-3)  # these gradients are O(0.1), so the test is an ABSOLUTE 1e-3 perturbation
        assert scaled(gp, gx) >= GRAD_TOL[_DT], (name, "gradient tolerance accepts a 1e-3 perturbation: vacuous")
        # (b) directional derivatives against central differences of the float64 numpy model (3 fixed directions over every input, Neg frozen)
        base = {n: a.astype(np.float64) for n, a in sin.items()}
        rng = np.random.default_rng(7)
        loss_np = lambda inp, cs=cs, np_model=np_model: float(sum(np.sum(c.astype(np.float64) * o) for c, o in zip(cs, np_model(inp))))
        fd_err, dots = 0.0, []
        for _ in range(3):
            d = {n: rng.standard_normal(a.shape) for n, a in base.items()}
            if "Neg" in d:  # the numpy model hard-codes the minus: the gradient of `Neg` is pinned against the pure-JAX model only
                d["Neg"] = np.zeros_like(d["Neg"])
            d["X"][6] = 0.0
            eps = 1e-6
            fd = (loss_np({n: base[n] + eps * d[n] for n in base}) - loss_np({n: base[n] - eps * d[n] for n in base})) / (2 * eps)
            for who, g in grads.items():
                dot = float(sum(np.sum(np.asarray(g[n], dtype=np.float64) * d[n]) for n in base))
                assert abs(dot) > 1e-3, (name, "finite-difference direction is trivial", dot)
                fd_err = max(fd_err, abs(fd - dot) / max(1.0, abs(dot)))
                dots.append(dot)
        assert fd_err < GRAD_FD_TOL[_DT], (f"gradient pin: {name} directional derivative vs finite differences of the numpy model", fd_err)
        lines.append(f"  {name}: all {len(sin)} float inputs, eager and jit, finite; X row 6 EXACTLY zero gradient (eager, jit and the pure-JAX model), X rows 0..5 and "
                     f"every input non-trivial (smallest per-input max {min(smallest.values()):.3f}); vs pure-JAX unrolled model max scaled {max(err.values()):.3e} "
                     f"(headroom {GRAD_TOL[_DT] / max(max(err.values()), 1e-300):.1f}x); directional derivatives vs central differences of the numpy model "
                     f"(|dot| {min(abs(x) for x in dots):.2f} to {max(abs(x) for x in dots):.2f}{', Neg frozen' if 'Neg' in sin else ''}) max scaled {fd_err:.3e} "
                     f"(headroom {GRAD_FD_TOL[_DT] / max(fd_err, 1e-300):.1f}x)")
    print(f"gradients of the recurrent/SSM fixtures (GRU logits Lg, LSTM H[:, 6] + Yt, bidirectional logits Lg, stacked H2[:, 6], SSM Y[:, 6]; every float input, tol {GRAD_TOL[_DT]:.0e} vs pure-JAX "
          f"unrolled models, {GRAD_FD_TOL[_DT]:.0e} vs finite differences):")
    for line in lines:
        print(line)


def np_gnn(inp: dict, mean=True, reverse=False, self_term=True, second_neighbors=True, activate=True, pool=True) -> dict:
    """Two directed mean-message layers, from input weights only; explicit target/source loops."""
    f = {n: np.asarray(v, dtype=np.float64) for n, v in inp.items()}
    a = f["A"].T if reverse else f["A"]
    degree = np.array([sum(row) for row in a])
    out = {"Deg": degree}
    h = f["X"]
    for layer in (1, 2):
        agg = np.zeros_like(h)
        for target in range(len(a)):
            for source in range(len(a)):
                msg = h[target] if layer == 2 and not second_neighbors else h[source]
                agg[target] += a[target, source] * msg
        avg = agg / degree[:, None] if mean else agg.copy()
        z = avg @ f[f"W{layer}"].T + (h @ f[f"S{layer}"].T if self_term else 0.0) + f[f"B{layer}"]
        h = np.tanh(z) if activate else z.copy()
        out.update({f"Agg{layer}": agg, f"Mean{layer}": avg, f"Z{layer}": z, f"H{layer}": h})
    out["Pool"] = h.sum(axis=0) if pool else h[0].copy()
    out["Lg"] = f["Wg"] @ out["Pool"]
    out["Pr"] = np_softmax_last(out["Lg"])
    return out


def gnn_pins(by: dict, sfx: str) -> None:
    """Every export, graph relabeling, two-hop locality and disconnected-node isolation."""
    name = f"gnn_dense{sfx}"
    fx = by[name]
    fin = {n: lean_array(e) for n, e in fx["inputs"].items()}
    assert sorted(fin) == sorted(["A", "X", "W1", "S1", "B1", "W2", "S2", "B2", "Wg"]), sorted(fin)
    n, i = fin["X"].shape
    d, e, v = fin["W1"].shape[0], fin["W2"].shape[0], fin["Wg"].shape[0]
    assert len({n, i, d, e, v}) == 5, (name, n, i, d, e, v)
    assert fin["A"].shape == (n, n) and fin["W1"].shape == fin["S1"].shape == (d, i), name
    assert fin["W2"].shape == fin["S2"].shape == (e, d) and fin["Wg"].shape == (v, e), name
    assert fin["B1"].shape == (d,) and fin["B2"].shape == (e,), name
    a = fin["A"]
    assert set(np.unique(a)) == {0.0, 1.0} and np.all(np.diag(a) == 1) and not np.array_equal(a, a.T), name
    assert np.all(a[4, :4] == 0) and np.all(a[:4, 4] == 0), (name, "node 4 is not disconnected")
    assert len(np.unique(a.sum(axis=1))) >= 3, (name, "degrees are not varied")
    want = np_gnn(fin)
    wrong = {"sum instead of mean": np_gnn(fin, mean=False), "reversed edges": np_gnn(fin, reverse=True),
             "no self projection": np_gnn(fin, self_term=False), "no second-hop messages": np_gnn(fin, second_neighbors=False),
             "no tanh": np_gnn(fin, activate=False), "pool only node 0": np_gnn(fin, pool=False)}
    gaps = {w: dict_gap(want, model) for w, model in wrong.items()}
    for w, gap in gaps.items():
        assert gap > 1e-2, (name, "GNN pin is indistinguishable from", w, gap)
    assert all(n.get("kind") != "scan" for n in fx["plan"]["nodes"]), name
    assert sorted(n for n, _ in fx["plan"]["materialized"]) == sorted(want), fx["plan"]["materialized"]
    for who, outs in conv_views(by, name).items():
        assert sorted(outs) == sorted(want), (name, who, sorted(outs))
        for output in want:
            check_np(name, who, output, outs[output], want[output])
        assert np.all(outs["Pr"] > 0) and abs(float(outs["Pr"].astype(np.float64).sum()) - 1) < HEAD_ROWSUM_TOL[_DT], (name, who)

    jin = {n: reconstruct(entry) for n, entry in fx["inputs"].items()}
    run = lambda inputs: rt.run_named(fx["plan"], inputs, JDT)
    permutation = np.array([4, 2, 0, 3, 1])
    permuted = dict(jin, X=jin["X"][permutation], A=jin["A"][permutation][:, permutation])
    node_outputs = set(want) - {"Pool", "Lg", "Pr"}
    minimum_response = np.inf
    for who, runner in (("eager", run), ("jit", jax.jit(run))):
        base = {n: np.asarray(o) for n, o in EAGER[name][who].items()}
        changed = runner(permuted)
        for output in want:
            expected = base[output][permutation] if output in node_outputs else base[output]
            check_np(name, f"{who} permutation", output, changed[output], expected)
        for vertex in (0, 4):
            x = fin["X"].copy()
            x[vertex] += NDT(0.5)
            changed = runner(dict(jin, X=jnp.asarray(x)))
            allowed = np.eye(n, dtype=bool)[:, vertex]
            for layer in (1, 2):
                allowed = (a.astype(bool) @ allowed) | allowed
                assert np.any(allowed) and np.any(~allowed), (name, "vacuous locality", vertex, layer)
                h = np.asarray(changed[f"H{layer}"])
                baseline = base[f"H{layer}"]
                assert np.array_equal(bits(h[~allowed]), bits(baseline[~allowed])), (name, who, "outside receptive field", vertex, layer)
                response = np.max(np.abs(h[allowed].astype(np.float64) - baseline[allowed].astype(np.float64)), axis=1)
                assert np.all(response > 1e-4), (name, who, "reachable node did not respond", vertex, layer, response)
                minimum_response = min(minimum_response, float(response.min()))
            assert np.max(np.abs(np.asarray(changed["Lg"]) - base["Lg"])) > 1e-4, (name, who, "graph readout ignores node", vertex)
    print(f"{name}: distinct extents nodes={n}, input={i}, hidden={d}, output={e}, classes={v}; every export == numpy target/source loops on Lean/eager/jit; "
          f"gaps {', '.join(f'{w}={gap:.3f}' for w, gap in gaps.items())}; eager/jit node-permutation equivariance and graph-readout invariance; "
          f"one-/two-hop locality and disconnected node 4 (minimum reachable response {minimum_response:.3e})")
    print_conv_stats(name)


def gnn_grad_pins(by: dict, sfx: str) -> None:
    """Final graph logits: differentiate all real inputs, including numeric adjacency and its degrees."""
    name = f"gnn_dense{sfx}"
    fx = by[name]
    fin = {n: lean_array(entry) for n, entry in fx["inputs"].items()}
    jin = {n: jnp.asarray(value) for n, value in fin.items()}
    weights = np.sin(1.0 + np.arange(fin["Wg"].shape[0])).astype(NDT)

    def hand(inputs):
        h = inputs["X"]
        degree = inputs["A"].sum(axis=1, keepdims=True)
        for layer in (1, 2):
            mean = (inputs["A"] @ h) / degree
            h = jnp.tanh(mean @ inputs[f"W{layer}"].T + h @ inputs[f"S{layer}"].T + inputs[f"B{layer}"])
        return inputs["Wg"] @ h.sum(axis=0)

    loss = lambda inp: jnp.sum(weights * rt.run_named(fx["plan"], inp, JDT)["Lg"])
    g_hand = jax.grad(lambda inp: jnp.sum(weights * hand(inp)))(jin)
    grads = {"eager": jax.grad(loss)(jin), "jit": jax.jit(jax.grad(loss))(jin)}
    errors, smallest = [], []
    for who, grad in grads.items():
        assert sorted(grad) == sorted(fin), (name, who, sorted(grad))
        for n, value in grad.items():
            g, ref = np.asarray(value), np.asarray(g_hand[n])
            assert g.shape == fin[n].shape and g.dtype == NDT and np.all(np.isfinite(g)), (name, who, n)
            largest = float(np.max(np.abs(g)))
            assert largest > 1e-3, (name, "trivial GNN gradient", who, n, largest)
            smallest.append(largest)
            err = float(np.max(np.abs(g.astype(np.float64) - ref.astype(np.float64)) / np.maximum(1, np.abs(ref.astype(np.float64)))))
            assert err < GRAD_TOL[_DT], (name, "GNN gradient vs pure JAX", who, n, err)
            errors.append(err)
        assert np.all(np.max(np.abs(np.asarray(grad["X"])), axis=1) > 1e-3), (name, who, "a node has no input gradient")
    gx = np.array(grads["eager"]["X"])
    canary = gx.copy()
    canary.flat[int(np.argmax(np.abs(gx)))] += NDT(1e-3)
    assert np.max(np.abs(canary - gx) / np.maximum(1, np.abs(gx))) >= GRAD_TOL[_DT], (name, "vacuous GNN gradient tolerance")
    base = {n: v.astype(np.float64) for n, v in fin.items()}
    loss_np = lambda inp: float(weights.astype(np.float64) @ np_gnn(inp)["Lg"])
    rng = np.random.default_rng(7)
    fd_errors = []
    for _ in range(3):
        direction = {n: rng.standard_normal(v.shape) for n, v in base.items()}
        eps = 1e-6
        fd = (loss_np({n: base[n] + eps * direction[n] for n in base})
              - loss_np({n: base[n] - eps * direction[n] for n in base})) / (2 * eps)
        for who, grad in grads.items():
            dot = float(sum(np.sum(np.asarray(grad[n], dtype=np.float64) * direction[n]) for n in base))
            assert abs(dot) > 1e-3, (name, "trivial GNN finite-difference direction")
            err = abs(dot - fd) / max(1, abs(dot))
            assert err < GRAD_FD_TOL[_DT], (name, "GNN gradient vs finite differences", who, err)
            fd_errors.append(err)
    print(f"{name} gradients: all {len(fin)} float inputs incl. numeric A and its degree normalization, eager/jit; all node-feature rows nontrivial; "
          f"smallest input gradient max {min(smallest):.3e}; max scaled vs pure JAX {max(errors):.3e}, vs numpy finite differences {max(fd_errors):.3e}")


def np_gnn_edges(inp: dict, receiver=True, edge_features=True, nonlinear=True, overwrite=False, deduplicate=False, source_aggregate=False) -> dict:
    """Integer-index reference: direct gathers and an explicit edge scatter loop, not selector contractions."""
    f = {n: np.asarray(v, dtype=np.float64) for n, v in inp.items()}
    nodes, features = f["X"].shape
    edges = f["Src"].size
    assert all(np.all(np.isfinite(v)) for v in f.values()), "edge GNN requires finite inputs"
    assert np.array_equal(f["Id"], np.arange(nodes)) and nodes < 2 ** 24, "edge GNN coordinate metadata"
    assert f["Neg"].shape == () and f["Neg"] == -1, "edge GNN Neg must be -1"
    assert np.array_equal(f["OnE"], np.ones(edges)) and np.array_equal(f["OnN"], np.ones(nodes)), "edge GNN ones metadata"
    for n in ("Src", "Dst"):
        ids = f[n]
        assert ids.shape == (edges,) and np.all(ids == np.floor(ids)) and np.all((0 <= ids) & (ids < nodes)), ("edge GNN invalid IDs", n)
    src, dst = f["Src"].astype(int), f["Dst"].astype(int)
    out = {}
    for suffix, ids, mask in (("s", src, "Sm"), ("t", dst, "Tm")):
        diff = ids[:, None] - np.arange(nodes)[None, :]
        out.update({f"D{suffix}": diff, f"P{suffix}": np.maximum(diff, 0), f"N{suffix}": -diff,
                    f"Q{suffix}": np.maximum(-diff, 0), f"T{suffix}": 1 - np.abs(diff), mask: np.eye(nodes)[ids]})
    out["Send"], out["Recv"] = f["X"][src], f["X"][dst]
    recv = out["Recv"] if receiver else out["Send"]
    out["Z"] = out["Send"] @ f["Ws"].T + recv @ f["Wt"].T + (f["Edge"][:, None] * f["We"] if edge_features else 0)
    out["Msg"] = np.tanh(out["Z"]) if nonlinear else out["Z"].copy()
    result = np.zeros((nodes, f["Ws"].shape[0]))
    seen = set()
    for e, (s, t) in enumerate(zip(src, dst)):
        if deduplicate and (s, t) in seen:
            continue
        seen.add((s, t))
        target = s if source_aggregate else t
        if overwrite:
            result[target] = out["Msg"][e]
        else:
            result[target] += out["Msg"][e]
    out["Out"] = result
    assert out["Send"].shape == (edges, features)
    return out


def gnn_edge_pins(by: dict, sfx: str) -> None:
    """Exact selectors, runtime rewiring, node/edge permutations and multigraph edge independence."""
    name = f"gnn_edges{sfx}"
    fx = by[name]
    fin = {n: lean_array(entry) for n, entry in fx["inputs"].items()}
    assert sorted(fin) == sorted(["Src", "Dst", "Id", "Neg", "OnE", "OnN", "X", "Ws", "Wt", "Edge", "We"]), sorted(fin)
    nodes, features = fin["X"].shape
    edges, hidden = fin["Src"].size, fin["Ws"].shape[0]
    assert len({nodes, features, edges, hidden}) == 4, (name, nodes, features, edges, hidden)
    assert fin["Wt"].shape == fin["Ws"].shape == (hidden, features), name
    assert fin["Edge"].shape == (edges,) and fin["We"].shape == (hidden,), name
    assert all(n.get("kind") not in ("scan", "scatter") for n in fx["plan"]["nodes"]), name
    want = np_gnn_edges(fin)
    assert sorted(n for n, _ in fx["plan"]["materialized"]) == sorted(want), fx["plan"]["materialized"]
    wrong = {"receiver replaced by sender": np_gnn_edges(fin, receiver=False), "no edge features": np_gnn_edges(fin, edge_features=False),
             "no tanh": np_gnn_edges(fin, nonlinear=False), "overwrite instead of sum": np_gnn_edges(fin, overwrite=True),
             "deduplicate parallel edges": np_gnn_edges(fin, deduplicate=True), "aggregate at source": np_gnn_edges(fin, source_aggregate=True)}
    gaps = {what: float(np.max(np.abs(want["Out"] - model["Out"]))) for what, model in wrong.items()}
    for what, gap in gaps.items():
        assert gap > 1e-2, (name, "edge GNN pin is indistinguishable from", what, gap)
    for who, outs in conv_views(by, name).items():
        assert sorted(outs) == sorted(want), (name, who, sorted(outs))
        for n in want:
            check_np(name, who, n, outs[n], want[n])
        for n in ("Sm", "Tm"):
            assert np.array_equal(outs[n], want[n]), (name, who, "selector not exactly one-hot", n)
        assert np.all(outs["Out"][4] == 0), (name, who, "isolated node is not zero")
    assert fin["Src"][1] == fin["Src"][2] and fin["Dst"][1] == fin["Dst"][2], name
    assert np.max(np.abs(want["Msg"][1] - want["Msg"][2])) > 1e-2, (name, "parallel edges are indistinguishable")

    p = np.array([4, 2, 0, 3, 1])
    inverse = np.argsort(p)
    ep = np.array([6, 2, 0, 5, 3, 1, 4])
    cases = {
        "rewired": dict(fin, Src=np.array([4, 2, 1, 0, 3, 4, 0], dtype=NDT), Dst=np.array([0, 1, 1, 4, 4, 0, 2], dtype=NDT)),
        "node permutation": dict(fin, X=fin["X"][p], Src=inverse[fin["Src"].astype(int)].astype(NDT), Dst=inverse[fin["Dst"].astype(int)].astype(NDT)),
        "edge permutation": dict(fin, Src=fin["Src"][ep], Dst=fin["Dst"][ep], Edge=fin["Edge"][ep]),
        "self edges only": dict(fin, Src=(np.arange(edges) % nodes).astype(NDT), Dst=(np.arange(edges) % nodes).astype(NDT)),
    }
    refs = {case: np_gnn_edges(inp) for case, inp in cases.items()}
    assert np.max(np.abs(refs["rewired"]["Out"] - want["Out"])) > 1e-2, (name, "rewiring is vacuous")
    run = lambda inp: rt.run_named(fx["plan"], inp, JDT)
    minimum_response = np.inf
    for who, runner in (("eager", run), ("jit", jax.jit(run))):
        baseline = {n: np.asarray(v) for n, v in EAGER[name][who].items()}
        for case, inp in cases.items():
            got = runner({n: jnp.asarray(v) for n, v in inp.items()})
            for n in want:
                check_np(name, f"{who} {case}", n, got[n], refs[case][n])
            for n in ("Sm", "Tm"):
                assert np.array_equal(np.asarray(got[n]), refs[case][n]), (name, who, case, "nonbinary selector", n)
            if case == "node permutation":
                for n in ("Sm", "Tm"):
                    assert np.array_equal(np.asarray(got[n]), baseline[n][:, p]), (name, who, "selector node permutation", n)
                for n in ("Send", "Recv", "Z", "Msg"):
                    check_np(name, f"{who} node invariance", n, got[n], baseline[n])
                check_np(name, f"{who} node equivariance", "Out", got["Out"], baseline["Out"][p])
            elif case == "edge permutation":
                for n in set(want) - {"Out"}:
                    check_np(name, f"{who} edge equivariance", n, got[n], baseline[n][ep])
                check_np(name, f"{who} edge invariance", "Out", got["Out"], baseline["Out"])
        edge = fin["Edge"].copy()
        edge[1] += NDT(0.5)
        got = runner({n: jnp.asarray(v) for n, v in dict(fin, Edge=edge).items()})
        others = np.arange(edges) != 1
        assert np.array_equal(bits(np.asarray(got["Msg"])[others]), bits(baseline["Msg"][others])), (name, who, "one edge changed another message")
        others = np.arange(nodes) != int(fin["Dst"][1])
        assert np.array_equal(bits(np.asarray(got["Out"])[others]), bits(baseline["Out"][others])), (name, who, "edge leaked to another destination")
        response = float(np.max(np.abs(np.asarray(got["Out"]) - baseline["Out"])))
        assert response > 1e-4, (name, who, "edge feature had no effect")
        minimum_response = min(minimum_response, response)
        x = fin["X"].copy()
        x[4] += NDT(0.5)
        got = runner({n: jnp.asarray(v) for n, v in dict(fin, X=x).items()})
        for n in want:
            assert np.array_equal(bits(np.asarray(got[n])), bits(baseline[n])), (name, who, "unused node leaked", n)
    print(f"{name}: distinct extents nodes={nodes}, edges={edges}, features={features}, messages={hidden}; every export == independent indexed numpy; "
          f"exact one-hot selectors, same-plan rewiring/self-edge graph, node/edge permutations, parallel-edge independence (response {minimum_response:.3e}), "
          f"isolated node ignored; gaps {', '.join(f'{what}={gap:.3f}' for what, gap in gaps.items())}")
    print_conv_stats(name)


def gnn_edge_grad_pins(by: dict, sfx: str) -> None:
    """Freeze integral routing metadata; compare model-parameter derivatives to native indexed JAX."""
    name = f"gnn_edges{sfx}"
    fx = by[name]
    fin = {n: lean_array(entry) for n, entry in fx["inputs"].items()}
    params = {n: jnp.asarray(fin[n]) for n in ("X", "Ws", "Wt", "Edge", "We")}
    fixed = {n: jnp.asarray(v) for n, v in fin.items() if n not in params}
    nodes, hidden = fin["X"].shape[0], fin["We"].size
    src, dst = fin["Src"].astype(int), fin["Dst"].astype(int)
    weights = np.sin(1 + np.arange(nodes * hidden)).reshape(nodes, hidden).astype(NDT)

    def indexed(p):
        z = p["X"][src] @ p["Ws"].T + p["X"][dst] @ p["Wt"].T + p["Edge"][:, None] * p["We"]
        return jnp.zeros((nodes, hidden), dtype=JDT).at[dst].add(jnp.tanh(z))

    loss = lambda p: jnp.sum(weights * rt.run_named(fx["plan"], dict(fixed, **p), JDT)["Out"])
    reference = jax.grad(lambda p: jnp.sum(weights * indexed(p)))(params)
    grads = {"eager": jax.grad(loss)(params), "jit": jax.jit(jax.grad(loss))(params)}
    errors, smallest = [], []
    for who, grad in grads.items():
        assert sorted(grad) == sorted(params), (name, who, "routing metadata was differentiated")
        for n, value in grad.items():
            g, ref = np.asarray(value), np.asarray(reference[n])
            assert g.shape == fin[n].shape and g.dtype == NDT and np.all(np.isfinite(g)), (name, who, n)
            size = float(np.max(np.abs(g)))
            assert size > 1e-3, (name, "trivial edge GNN gradient", who, n, size)
            smallest.append(size)
            err = float(np.max(np.abs(g.astype(np.float64) - ref.astype(np.float64)) / np.maximum(1, np.abs(ref.astype(np.float64)))))
            assert err < GRAD_TOL[_DT], (name, "edge GNN gradient vs indexed JAX", who, n, err)
            errors.append(err)
        assert np.all(np.asarray(grad["X"])[4] == 0), (name, who, "isolated node has gradient")
        assert np.all(np.max(np.abs(np.asarray(grad["X"])[:4]), axis=1) > 1e-3), (name, who, "used node has no gradient")
    canary = np.array(grads["eager"]["Edge"])
    canary[1] += NDT(1e-3)
    g = np.asarray(grads["eager"]["Edge"])
    assert np.max(np.abs(canary - g) / np.maximum(1, np.abs(g))) >= GRAD_TOL[_DT], (name, "vacuous edge GNN gradient tolerance")
    base = {n: np.asarray(v, dtype=np.float64) for n, v in params.items()}
    loss_np = lambda p: float(np.sum(weights.astype(np.float64) * np_gnn_edges(dict(fin, **p))["Out"]))
    rng = np.random.default_rng(7)
    fd_errors = []
    for _ in range(3):
        direction = {n: rng.standard_normal(v.shape) for n, v in base.items()}
        eps = 1e-6
        fd = (loss_np({n: base[n] + eps * direction[n] for n in base})
              - loss_np({n: base[n] - eps * direction[n] for n in base})) / (2 * eps)
        for who, grad in grads.items():
            dot = float(sum(np.sum(np.asarray(grad[n], dtype=np.float64) * direction[n]) for n in base))
            assert abs(dot) > 1e-3, (name, "trivial edge GNN finite-difference direction")
            err = abs(dot - fd) / max(1, abs(dot))
            assert err < GRAD_FD_TOL[_DT], (name, "edge GNN gradient vs finite differences", who, err)
            fd_errors.append(err)
    print(f"{name} gradients: five feature/weight inputs, routing metadata frozen; eager/jit vs native indexed gather/scatter max scaled {max(errors):.3e}, "
          f"vs numpy finite differences {max(fd_errors):.3e}; smallest per-input gradient max {min(smallest):.3e}, isolated node gradient exactly zero")


def np_moe(inp: dict, gate="softmax", activation=True, shared=False, bias=True) -> dict:
    """Explicit row/expert loops; independent feature projections and weighted expert accumulation."""
    f = {n: np.asarray(v, dtype=np.float64) for n, v in inp.items()}
    rows, experts, hidden, outputs = f["X"].shape[0], f["W1"].shape[0], f["W1"].shape[1], f["W2"].shape[1]
    assert all(np.all(np.isfinite(v)) for v in f.values()), "dense MoE requires finite inputs"
    assert np.array_equal(f["OnN"], np.ones(rows)), "dense MoE OnN must be ones"
    assert gate in {"softmax", "uniform", "first_row", "first_expert", "batch", "raw"}, gate
    logits = np.stack([f["Wg"] @ x + (f["Bg"] if bias else 0) for x in f["X"]])
    gates = np_softmax_last(logits)
    if gate == "uniform":
        gates = np.full_like(gates, 1.0 / experts)
    elif gate == "first_row":
        gates = np.repeat(gates[:1], rows, axis=0)
    elif gate == "first_expert":
        gates = np.zeros_like(gates)
        gates[:, 0] = 1
    elif gate == "batch":
        gates = np_softmax_last(logits.T).T
    elif gate == "raw":
        gates = logits.copy()
    z = np.empty((rows, experts, hidden))
    h = np.empty_like(z)
    values = np.empty((rows, experts, outputs))
    result = np.zeros((rows, outputs))
    for row, x in enumerate(f["X"]):
        for expert in range(experts):
            e = 0 if shared else expert
            z[row, expert] = f["W1"][e] @ x + (f["B1"][e] if bias else 0)
            h[row, expert] = np_gelu(z[row, expert]) if activation else z[row, expert]
            values[row, expert] = f["W2"][e] @ h[row, expert] + (f["B2"][e] if bias else 0)
            result[row] += gates[row, expert] * values[row, expert]
    return {"GateLog": logits, "Gate": gates, "Z": z, "H": h, "Expert": values, "Out": result}


def moe_pins(by: dict, sfx: str) -> None:
    """Nonuniform input-dependent gates, expert relabeling, row locality and every expert's contribution."""
    name = f"moe_dense{sfx}"
    fx = by[name]
    fin = {n: lean_array(entry) for n, entry in fx["inputs"].items()}
    assert sorted(fin) == sorted(["X", "Wg", "Bg", "W1", "B1", "W2", "B2", "OnN"]), sorted(fin)
    rows, features = fin["X"].shape
    experts, hidden, width = fin["W1"].shape
    e2, outputs, h2 = fin["W2"].shape
    assert width == features and e2 == experts and h2 == hidden, name
    assert len({rows, features, experts, hidden, outputs}) == 5, (name, rows, features, experts, hidden, outputs)
    assert fin["Wg"].shape == (experts, features) and fin["Bg"].shape == (experts,), name
    assert fin["B1"].shape == (experts, hidden) and fin["B2"].shape == (experts, outputs), name
    assert all(n.get("kind") not in ("scan", "scatter") for n in fx["plan"]["nodes"]), name
    want = np_moe(fin)
    assert sorted(n for n, _ in fx["plan"]["materialized"]) == sorted(want), fx["plan"]["materialized"]
    wrong = {"uniform gate": np_moe(fin, gate="uniform"), "input-independent gate": np_moe(fin, gate="first_row"),
             "one expert only": np_moe(fin, gate="first_expert"), "softmax over batch": np_moe(fin, gate="batch"),
             "raw logits as weights": np_moe(fin, gate="raw"), "no GELU": np_moe(fin, activation=False),
             "shared expert parameters": np_moe(fin, shared=True), "no biases": np_moe(fin, bias=False)}
    gaps = {what: float(np.max(np.abs(want["Out"] - model["Out"]))) for what, model in wrong.items()}
    for what, gap in gaps.items():
        assert gap > 1e-2, (name, "MoE pin is indistinguishable from", what, gap)
    assert 0.02 < want["Gate"].min() and want["Gate"].max() < 0.8, (name, "gate is saturated or nearly sparse")
    assert np.max(np.ptp(want["Gate"], axis=0)) > 0.02, (name, "gate ignores its input")
    assert np.any(want["Z"] < 0) and np.any(want["Z"] > 0), (name, "GELU has no sign diversity")
    for who, outs in conv_views(by, name).items():
        assert sorted(outs) == sorted(want), (name, who, sorted(outs))
        for n in want:
            check_np(name, who, n, outs[n], want[n])
        gate = outs["Gate"].astype(np.float64)
        assert np.all(gate > 0) and np.max(np.abs(gate.sum(axis=1) - 1)) < HEAD_ROWSUM_TOL[_DT], (name, who, "gate rows not probabilities")

    permutation = np.array([3, 0, 4, 1, 2])
    permuted = dict(fin)
    for n in ("Wg", "Bg", "W1", "B1", "W2", "B2"):
        permuted[n] = fin[n][permutation]
    run = lambda inp: rt.run_named(fx["plan"], inp, JDT)
    row_response, expert_response = np.inf, np.inf
    for who, runner in (("eager", run), ("jit", jax.jit(run))):
        baseline = {n: np.asarray(v) for n, v in EAGER[name][who].items()}
        changed = runner({n: jnp.asarray(v) for n, v in permuted.items()})
        for n in want:
            expected = baseline[n] if n == "Out" else baseline[n][:, permutation]
            check_np(name, f"{who} expert permutation", n, changed[n], expected)
        x = fin["X"].copy()
        x[1] += NDT(0.5)
        changed = runner({n: jnp.asarray(v) for n, v in dict(fin, X=x).items()})
        other_rows = np.arange(rows) != 1
        for n in want:
            got = np.asarray(changed[n])
            assert np.array_equal(bits(got[other_rows]), bits(baseline[n][other_rows])), (name, who, "batch row leaked", n)
            response = float(np.max(np.abs(got[1] - baseline[n][1])))
            assert response > 1e-4, (name, who, "perturbed row had no effect", n)
            row_response = min(row_response, response)
        for expert in range(experts):
            w1 = fin["W1"].copy()
            w1[expert] += NDT(0.25)
            changed = runner({n: jnp.asarray(v) for n, v in dict(fin, W1=w1).items()})
            for n in ("GateLog", "Gate"):
                assert np.array_equal(bits(np.asarray(changed[n])), bits(baseline[n])), (name, who, "expert weights changed routing", n)
            others = np.arange(experts) != expert
            for n in ("Z", "H", "Expert"):
                assert np.array_equal(bits(np.asarray(changed[n])[:, others]), bits(baseline[n][:, others])), (name, who, "expert parameters leaked", expert, n)
            value_delta = np.asarray(changed["Expert"], dtype=np.float64)[:, expert] - baseline["Expert"][:, expert].astype(np.float64)
            expected = baseline["Out"].astype(np.float64) + baseline["Gate"][:, expert, None] * value_delta
            check_np(name, f"{who} expert contribution", "Out", changed["Out"], expected)
            response = float(np.max(np.abs(np.asarray(changed["Out"]) - baseline["Out"])))
            assert response > 1e-4, (name, who, "an expert contributes nothing", expert)
            expert_response = min(expert_response, response)
    print(f"{name}: distinct extents rows={rows}, input={features}, experts={experts}, hidden={hidden}, output={outputs}; all exports == numpy row/expert loops; "
          f"gate range [{want['Gate'].min():.3f}, {want['Gate'].max():.3f}], input-dependent; "
          f"gaps {', '.join(f'{what}={gap:.3f}' for what, gap in gaps.items())}; eager/jit expert permutation, batch locality "
          f"(response {row_response:.3e}), every expert contributes with its gate (response {expert_response:.3e})")
    print_conv_stats(name)


def moe_grad_pins(by: dict, sfx: str) -> None:
    """Seven model/input gradients, including both router and experts; OnN is frozen helper metadata."""
    name = f"moe_dense{sfx}"
    fx = by[name]
    fin = {n: lean_array(entry) for n, entry in fx["inputs"].items()}
    params = {n: jnp.asarray(v) for n, v in fin.items() if n != "OnN"}
    weights = np.sin(1 + np.arange(fin["X"].shape[0] * fin["W2"].shape[1])).reshape(fin["X"].shape[0], -1).astype(NDT)

    def hand(p):
        gate = jax.nn.softmax(p["X"] @ p["Wg"].T + p["Bg"], axis=1)

        def expert(w1, b1, w2, b2):
            return jax.nn.gelu(p["X"] @ w1.T + b1, approximate=True) @ w2.T + b2

        values = jax.vmap(expert)(p["W1"], p["B1"], p["W2"], p["B2"]).transpose(1, 0, 2)
        return jnp.sum(gate[:, :, None] * values, axis=1)

    loss = lambda p: jnp.sum(weights * rt.run_named(fx["plan"], dict(p, OnN=jnp.asarray(fin["OnN"])), JDT)["Out"])
    reference = jax.grad(lambda p: jnp.sum(weights * hand(p)))(params)
    grads = {"eager": jax.grad(loss)(params), "jit": jax.jit(jax.grad(loss))(params)}
    errors, smallest = [], []
    for who, grad in grads.items():
        assert sorted(grad) == sorted(params), (name, who, "helper metadata differentiated")
        for n, value in grad.items():
            g, ref = np.asarray(value), np.asarray(reference[n])
            assert g.shape == fin[n].shape and g.dtype == NDT and np.all(np.isfinite(g)), (name, who, n)
            size = float(np.max(np.abs(g)))
            assert size > 1e-3, (name, "trivial MoE gradient", who, n, size)
            smallest.append(size)
            err = float(np.max(np.abs(g.astype(np.float64) - ref.astype(np.float64)) / np.maximum(1, np.abs(ref.astype(np.float64)))))
            assert err < GRAD_TOL[_DT], (name, "MoE gradient vs pure JAX", who, n, err)
            errors.append(err)
        assert np.all(np.max(np.abs(np.asarray(grad["X"])), axis=1) > 1e-3), (name, who, "an input row has no gradient")
        for n in ("W1", "W2"):
            assert np.all(np.max(np.abs(np.asarray(grad[n])), axis=(1, 2)) > 1e-3), (name, who, "an expert has no gradient", n)
    g = np.asarray(grads["eager"]["Wg"])
    canary = g.copy()
    canary.flat[int(np.argmax(np.abs(g)))] += NDT(1e-3)
    assert np.max(np.abs(canary - g) / np.maximum(1, np.abs(g))) >= GRAD_TOL[_DT], (name, "vacuous MoE gradient tolerance")
    base = {n: np.asarray(v, dtype=np.float64) for n, v in params.items()}
    loss_np = lambda p: float(np.sum(weights.astype(np.float64) * np_moe(dict(p, OnN=fin["OnN"]))["Out"]))
    rng = np.random.default_rng(7)
    fd_errors = []
    for _ in range(3):
        direction = {n: rng.standard_normal(v.shape) for n, v in base.items()}
        eps = 1e-6
        fd = (loss_np({n: base[n] + eps * direction[n] for n in base})
              - loss_np({n: base[n] - eps * direction[n] for n in base})) / (2 * eps)
        for who, grad in grads.items():
            dot = float(sum(np.sum(np.asarray(grad[n], dtype=np.float64) * direction[n]) for n in base))
            assert abs(dot) > 1e-3, (name, "trivial MoE finite-difference direction")
            err = abs(dot - fd) / max(1, abs(dot))
            assert err < GRAD_FD_TOL[_DT], (name, "MoE gradient vs finite differences", who, err)
            fd_errors.append(err)
    print(f"{name} gradients: all seven input/router/expert arrays, OnN frozen; eager/jit vs pure-JAX softmax/vmap max scaled {max(errors):.3e}, "
          f"vs numpy finite differences {max(fd_errors):.3e}; smallest per-input gradient max {min(smallest):.3e}; every expert and input row nontrivial")


def main() -> None:
    spec = importlib.util.spec_from_file_location("gen_nonlin", Path(sys.argv[2]).resolve())
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    by = {f["name"]: f for f in mod.FIXTURES}
    # `EvalPlanNonlinSmoke.lean` emits this many distinct fixtures per precision.
    count = {"float64": 136, "float32": 127}[_DT]
    assert len(mod.FIXTURES) == len(by) == count, ("fixture count", len(mod.FIXTURES), len(by), count)
    sfx = "" if _DT == "float64" else "32"
    grids =("order", "finite", "absent", "absent_finite", "absent_max", "hist_max", "hist_min", "rc6", "rc8", "rc10", "rc10m",
             "a1", "a2", "a3", "a4", "b1", "b2", "d1", "mixed", "scatter")
    grid_names = (["grid_" + tag + sfx for tag in grids] +
                  ["grid3_" + tag + sfx for tag in ("order", "finite", "distinct", "b")])
    guard_select_pins(by, sfx)
    guard_grad_pins(by, sfx)
    absent_read_pins(by, sfx)
    tropical_history_pins(by, sfx)
    for f in mod.FIXTURES:
        if f["name"] in grid_names:
            continue
        run_fixture(f)
    for name in grid_names:
        grid_values(by[name])
    grid_overflow_pins(by, sfx)
    step_extent_pins(by, sfx)
    masked_axiswise_grad_pins(by, sfx)
    masked_preactivation_pins(by, sfx)
    write_once_pins(by, sfx)
    print(f"{len(mod.FIXTURES) - len(grid_names)} {_DT} nonlinearity fixtures within rtol {RTOL[_DT]} / atol {ATOL[_DT]} "
          f"of Lean (eager + jit)")
    covered = set(STATS)
    want = {"relu", "sigmoid", "tanh", "gelu", "leakyrelu", "softmax", "normalize", "l2normalize"}
    assert covered == want, f"functions not exercised: {want - covered}"
    print(f"measured {_DT} differences vs Lean (max over fixtures, eager + jit):")
    for fn in sorted(STATS):
        rel, ab, ex, tot = STATS[fn]
        print(f"  {fn:12s} max rel {rel:.3e}  max abs {ab:.3e}  bit-identical {ex}/{tot}")

    # Tolerance self-test: a 1e-3 relative perturbation of a real fixture output must be rejected.
    e = by["aw_plain" + sfx]["expected"]["Sm"]
    w = lean_array(e)
    assert not within((w * NDT(1.001)).astype(NDT), w), "tolerance accepts a 1e-3 perturbation: vacuous"
    assert not within(np.where(w > 0, NDT(0), w).astype(NDT), w), "tolerance accepts a zeroed output: vacuous"
    print("tolerance self-test: 1e-3 relative perturbation and a zeroed output are rejected")
    # `require_close` itself must reject a wrong value end to end (not only `within`): a verifier that
    # compared the JAX output with itself would accept this perturbed output.
    try:
        require_close((w * NDT(1.001)).astype(NDT), e, "canary", None)
    except AssertionError:
        pass
    else:
        raise AssertionError("require_close accepted a 1e-3 perturbed output: vacuous verifier")
    print("require_close canary: a 1e-3 perturbed output is rejected end to end")

    # Fixtures that exist to pin semantics a shift-invariant or finite-only comparison would miss:
    # Lean's `relu NaN` is +0 (`jnp.maximum` would give NaN); the softmax row max must range over the
    # UNMASKED entries only and start at the row's own first entry, not at 0 (the large-negative and
    # huge-masked rows underflow to all-zeros otherwise). They only discriminate if Lean's rows are
    # real distributions, which is asserted here.
    rn = lean_array(by["relu_nan" + sfx]["expected"]["R"])
    assert rn.tolist() == [0.0, 0.0, 2.0, 0.0] and not np.signbit(rn[0]), rn.tolist()
    nl = lean_array(by["aw_neglarge" + sfx]["expected"]["Sm"])
    assert np.all(np.abs(nl.sum(axis=1) - 1) < 1e-5) and np.all(nl > 0), nl.tolist()
    cb = lean_array(by["causal_big" + sfx]["expected"]["Sm"])
    assert cb[0].tolist() == [1.0, 0.0, 0.0] and abs(float(cb[1].sum()) - 1) < 1e-5, cb.tolist()
    print("pins: relu(NaN) = +0, large-negative and huge-masked softmax rows are real distributions")

    # Signed zero: the input `-0.0` reaches relu through the assign copy, which starts from +0 (`+0 + -0 =
    # +0`), so Lean's relu input is +0.0 and its output +0.0; relu is required bit-exact (eager) above.
    # A signed zero fed DIRECTLY into a pointwise step needs a raw-plan fixture (parked).
    R = lean_array(by["pw" + sfx]["expected"]["R"])
    assert R[3] == 0 and not np.signbit(R[3]) and not np.signbit(R[2]), R.tolist()
    print("relu signed zero: assign copy turns -0.0 into +0.0 in Lean; relu bit-exact in eager JAX")

    # Masked / zero-sum / all-zero / all-masked rows are exactly 0, not uniform, in Lean AND JAX
    # (the exact-zero-pattern gate above); pin the Lean values the fixtures were chosen for.
    am = lean_array(by["allmasked" + sfx]["expected"]["Sm"])
    assert np.all(am[0] == 0) and np.all(am[1:].sum(axis=1) > 0.99), am.tolist()  # row 0 all masked
    zs = lean_array(by["aw_zerosum" + sfx]["expected"]["Nm"])
    assert np.all(zs == 0), zs.tolist()  # zero-sum rows normalize to zeros
    z2 = lean_array(by["aw_zero" + sfx]["expected"]["L2"])
    assert np.all(z2 == 0), z2.tolist()  # all-zero row: l2normalize gives zeros
    lg = lean_array(by["aw_large" + sfx]["expected"]["Sm"])
    assert np.all(np.isfinite(lg)) and np.allclose(lg.sum(axis=1), 1.0, atol=1e-6), lg.tolist()
    print("pinned: all-masked row = zeros (not uniform), zero-sum normalize = zeros, all-zero l2 = zeros, "
          "large logits [1000, 1001, ...] finite and sum to 1 (max subtraction)")

    # Reduction ORDER: normalize over [big, 1, -big, 1]. Forward left fold: ((big+1)+-big)+1 = 1, so the
    # row is x / 1. A reversed fold or a pairwise tree sums to 0, so the row would be all zeros.
    row = np.array([1e16 if _DT == "float64" else 1e10, 1.0, -(1e16 if _DT == "float64" else 1e10), 1.0], dtype=NDT)
    fwd = ((row[0] + row[1]) + row[2]) + row[3]
    rev = ((row[3] + row[2]) + row[1]) + row[0]
    tree = (row[0] + row[1]) + (row[2] + row[3])
    assert fwd == NDT(1.0) and rev == 0 and tree == 0, (fwd, rev, tree)
    ord_out = lean_array(by["order" + sfx]["expected"]["Nm"])
    assert np.array_equal(ord_out, row / fwd), ord_out.tolist()  # Lean folded forward
    print(f"reduction order pinned: forward sum {fwd!r}, reversed {rev!r}, tree {tree!r}; Lean row = x / forward "
          f"sum, JAX matches it within tolerance (a reordered sum would give all zeros)")

    # Single-layer transformer (14 plan nodes): every materialized output was compared above within the
    # same tolerance; pin that the fixture is non-degenerate, then print the per-output measurement.
    tf = by["transformer" + sfx]
    outs = {n: lean_array(e) for n, e in tf["expected"].items()}
    assert {"S", "A", "H"} <= set(outs), sorted(outs)
    S3 = outs["S"]  # [h, q, s]: causal rows keep 1, 2, 3 entries (row q=1: more than one, not all)
    assert [int(np.sum(S3[0, q] != 0)) for q in range(3)] == [1, 2, 3], S3.tolist()
    assert np.all(S3[:, 0, 1:] == 0) and np.all(S3[:, 1, 2] == 0) and np.allclose(S3.sum(axis=2), 1.0, atol=1e-6)
    assert np.allclose(outs["H"].sum(axis=1), 1.0, atol=1e-6) and np.allclose(outs["A"].sum(axis=1), 1.0, atol=1e-6)
    if "F" in outs:  # relu clamps some entries and passes others
        assert np.any(outs["F"] == 0) and np.any(outs["F"] > 0), outs["F"].tolist()
    print(f"transformer: {len(outs)} outputs {sorted(outs)} within tolerance (eager + jit); "
          f"causal rows keep [1, 2, 3] entries; per-output measured difference vs Lean:")
    for n in sorted(n for fx, n in OUT_STATS if fx == "transformer" + sfx):
        rel, ab, ex, tot = OUT_STATS[("transformer" + sfx, n)]
        print(f"  {n:8s} max rel {rel:.3e}  max abs {ab:.3e}  bit-identical {ex}/{tot}")

    # Same layer with a REAL RMSNorm (`z / sqrt(mean(z^2) + eps)`): the differential above only says Lean
    # and JAX agree, so pin value-independently that the norm is what it claims. `A` and `H` are the norm
    # outputs: every row has unit mean square up to eps. A sum of squares (Inv = 1) or a dropped recip
    # would break that, while Lean and JAX would still agree with each other. The pre-norm inputs `Z1` and
    # `Z2` are far from unit mean square, so the unit-RMS check cannot hold vacuously (norm = identity).
    rn_name = "transformer_rms" + sfx
    rms = by[rn_name]
    ro = {n: lean_array(e) for n, e in rms["expected"].items()}
    assert {"S", "Z1", "A", "Z2", "H"} <= set(ro), sorted(ro)
    for out_name, pre_name in (("A", "Z1"), ("H", "Z2")):
        ms = np.mean(ro[out_name].astype(np.float64) ** 2, axis=1)
        assert np.all(np.abs(ms - 1.0) < 1e-3), (out_name, ms.tolist())
        pre = np.mean(ro[pre_name].astype(np.float64) ** 2, axis=1)
        assert np.any(np.abs(pre - 1.0) > 0.05), (pre_name, pre.tolist())
    assert rms["n_unary"] > 0 and (rms["n_axiswise"], rms["n_pointwise"]) == (1, 1), \
        (rms["n_unary"], rms["n_axiswise"], rms["n_pointwise"])
    print(f"transformer_rms: real RMSNorm rows of A and H have unit mean square (eps-close), pre-norm Z1/Z2 do "
          f"not; {rms['n_unary']} unary factors, {rms['n_axiswise']} axiswise (softmax) + {rms['n_pointwise']} "
          f"pointwise (relu); per-output measured difference vs Lean:")
    for n in sorted(n for fx, n in OUT_STATS if fx == rn_name):
        rel, ab, ex, tot = OUT_STATS[(rn_name, n)]
        print(f"  {n:8s} max rel {rel:.3e}  max abs {ab:.3e}  bit-identical {ex}/{tot}")

    # Two-layer transformer as ONE scan record (`lax.scan`, 2 steps over the layer axis). Lean and JAX agreeing
    # is not evidence the scan is right (a shared mistake passes), so the pins below are value-independent
    # properties of the state `H(q, m, l)`, checked on Lean's result and on the eager and jit JAX results.
    sc_name = "transformer_scan" + sfx
    sc = by[sc_name]
    scans = [n for n in sc["plan"]["nodes"] if n.get("kind") == "scan"]
    assert len(sc["plan"]["nodes"]) == 1 and len(scans) == 1 and scans[0]["step_count"] == 2, sc["plan"]["nodes"]
    sin = {n: lean_array(e) for n, e in sc["inputs"].items()}
    # (b) the layer-2 weight slice is NaN in the INPUTS, layers 0 and 1 are finite, and every output is
    # finite: a step that read past layer 1 would turn the whole state NaN.
    for w in ("W_Q", "W_K", "W_V", "W_O", "W_in", "W_out", "G1", "G2"):
        assert sin[w].shape[0] == 3 and np.all(np.isnan(sin[w][2])) and np.all(np.isfinite(sin[w][:2])), w
    # the attention scale is 1/sqrt(d_k), d_k the key extent (W_Q is [l, h, k, m]): pinned against the input's own
    # shape, not against the numpy model that reads the exported value, so a wrong scale in the fixture is seen
    assert abs(float(np.asarray(sin["Sc"]).reshape(-1)[0]) - sin["W_Q"].shape[2] ** -0.5) < 1e-7, ("Sc != 1/sqrt(d_k)", sin["Sc"])
    views = {"lean": {n: lean_array(e) for n, e in sc["expected"].items()},
             "eager": {n: np.asarray(v) for n, v in EAGER[sc_name]["eager"].items()},
             "jit": {n: np.asarray(v) for n, v in EAGER[sc_name]["jit"].items()}}
    sc_layers = np_transformer(sin)
    sc_H = np_state(sin, sc_layers)
    # the learned gains matter: the same numpy model with unit gains gives a clearly different state, so the
    # numpy pin below cannot hold for a runtime that ignores G1/G2 (or reads them at the wrong layer)
    unit_gap = float(np.max(np.abs(np_state(sin, np_transformer(sin, unit_gains=True)) - sc_H)))
    assert unit_gap > 1e-2, ("gains do not matter to H: the pin would not see them", unit_gap)
    for who, outs_sc in views.items():
        assert "H" in outs_sc and all(np.all(np.isfinite(v)) for v in outs_sc.values()), (who, sorted(outs_sc))
        H = outs_sc["H"]
        assert H.shape == (3, 4, 3), (who, H.shape)
        # (c) layer 0 of the state is X, bit for bit (the base block's write)
        assert np.array_equal(np.ascontiguousarray(H[:, :, 0]).view(UDT), np.ascontiguousarray(sin["X"]).view(UDT)), who
        # (a) the whole state (layers 0, 1, 2) equals the independent numpy model of the standard pre-norm layer
        check_np(sc_name, who, "H", H, sc_H)
        # (a2) each layer's input is RMS-normalised BEFORE the learned gain: H_l / sqrt(msq(H_l) + Eps) has
        # Inv-weighted mean square msq/(msq+Eps) = 1 - O(Eps/msq) (computed in numpy from this view's H); the
        # raw layer input is not itself unit mean square (X is not), so the check is not vacuous
        Inv, Eps = sin["Inv"].astype(np.float64), sin["Eps"].astype(np.float64)
        raw_gap = []
        for l in range(3):
            hl = H[:, :, l].astype(np.float64)
            msq = np.sum(hl * hl * Inv, axis=1)
            nrm = hl / np.sqrt(msq + Eps)[:, None]
            ms = np.sum(nrm * nrm * Inv, axis=1)
            assert np.all(np.abs(ms - 1.0) <= Eps / msq + 1e-12), (who, l, ms.tolist())
            raw_gap.append(float(np.max(np.abs(msq - 1.0))))
        assert max(raw_gap) > 0.05, (who, raw_gap)
        # (d) the two layers differ: a step that ignored its context coordinate would repeat layer 1
        gap = float(np.max(np.abs(H[:, :, 1].astype(np.float64) - H[:, :, 2].astype(np.float64))))
        assert gap > 1e-2, (who, gap)
    print(f"transformer_scan: one scan record, 2 steps, layer-2 weights NaN in the inputs and every output finite; "
          f"H layer 0 == X bitwise, H layers 0, 1, 2 == independent numpy pre-norm model (unit-gain model differs by "
          f"{unit_gap:.3f}), RMS-normalised layer inputs have mean square 1 - O(Eps/msq), layers 1 and 2 differ (max abs "
          f"gap {gap:.3f}); pins hold on Lean, eager and jit; per-output measured difference vs numpy and vs Lean:")
    print_np_stats(sc_name)
    for n in sorted(n for fx, n in OUT_STATS if fx == sc_name):
        rel, ab, ex, tot = OUT_STATS[(sc_name, n)]
        print(f"  {n:8s} max rel {rel:.3e}  max abs {ab:.3e}  bit-identical {ex}/{tot}")

    # Scan transformer WITH A HEAD: after the scan, a final RMSNorm with learned gain Gf of the residual stream
    # `H[:, :, 2]` (standard pre-norm: nothing is added back), an unembedding `Logits = Hf @ W_U.T` over a
    # vocabulary axis of extent 5, and a softmax over the vocabulary. Lean and JAX agreeing proves nothing
    # about the head, so the pins recompute the model in plain numpy (float64) from the fixture's INPUTS
    # only (`np_transformer` + `np_head`), and the head chain again from the state `H` slice 2 of the SAME
    # view (Lean, eager, jit), never from that view's own Hf / Logits / P outputs.
    hd_name = "transformer_head" + sfx
    hd = by[hd_name]
    hin = {n: lean_array(e) for n, e in hd["inputs"].items()}
    hnodes = hd["plan"]["nodes"]
    h_scans = [i for i, n in enumerate(hnodes) if n.get("kind") == "scan"]
    h_after = hnodes[h_scans[0] + 1:] if h_scans else []
    # (d, plan) exactly one scan record, first, with the same body as transformer_scan; the head is the
    # plain nodes AFTER it (not inside the scan, not before it)
    assert len(h_scans) == 1 and h_scans[0] == 0 and hnodes[0]["step_count"] == 2, [n.get("kind") for n in hnodes]
    assert all(n.get("kind") != "scan" for n in h_after) and len(hnodes) == 1 + len(h_after), hnodes
    assert len(list(flat_nodes([hnodes[0]]))) == len(list(flat_nodes([scans[0]]))), "scan body differs from transformer_scan"
    hviews = {"lean": {n: lean_array(e) for n, e in hd["expected"].items()},
              "eager": {n: np.asarray(v) for n, v in EAGER[hd_name]["eager"].items()},
              "jit": {n: np.asarray(v) for n, v in EAGER[hd_name]["jit"].items()}}
    # (d, shapes) the vocabulary extent (derived from W_U, not a literal) differs from every other extent in
    # the other inputs and in the head's other outputs, and is the extent of Logits[1] and P[1]
    vocab = hin["W_U"].shape[0]
    other_extents = {d for n, a in hin.items() if n != "W_U" for d in a.shape}
    other_extents |= {d for o in hviews.values() for n, a in o.items() if n not in ("Logits", "P") for d in a.shape}
    assert set(hin) == set(sin) | {"W_U", "Gf"}, sorted(hin)
    assert vocab not in other_extents, ("vocabulary extent collides with another extent", vocab, sorted(other_extents))
    assert all(o["P"].shape[1] == vocab and o["Logits"].shape[1] == vocab for o in hviews.values()), vocab
    print(f"  head vocabulary extent {vocab} (from W_U[0]) is not among the other extents {sorted(other_extents)}")
    # (e) the head fixture's scan is the transformer_scan fixture's scan, value for value: every shared input
    # is bitwise equal (NaN weight slices included), and H is bit-identical per view
    for n in sin:
        assert np.array_equal(np.ascontiguousarray(sin[n]).view(UDT), np.ascontiguousarray(hin[n]).view(UDT)), ("pin (e) head scan == transformer_scan, input", n)
    for who, outs_hd in hviews.items():
        hd_bits, sc_bits = np.ascontiguousarray(outs_hd["H"]).view(UDT), np.ascontiguousarray(views[who]["H"]).view(UDT)
        print(f"  head {who}: head H vs transformer_scan H bit-identical {bool(np.array_equal(hd_bits, sc_bits))}, "
              f"max abs {float(np.max(np.abs(outs_hd['H'].astype(np.float64) - views[who]['H'].astype(np.float64)))):.3e}")
        assert np.array_equal(hd_bits, sc_bits), ("pin (e) head scan == transformer_scan", who)
    hd_layers = np_transformer(hin)
    hd_H = np_state(hin, hd_layers)
    hd_np = np_head(hin, hd_H[:, :, 2])
    # the numpy head is not degenerate: the gain Gf matters, and the normalised stream is not already unit
    # mean square (so the norm is not the identity)
    Inv, Eps, WU, Gf = (hin[n].astype(np.float64) for n in ("Inv", "Eps", "W_U", "Gf"))
    msq_raw = np.sum(hd_H[:, :, 2] ** 2 * Inv, axis=1)
    assert np.any(np.abs(msq_raw - 1.0) > 0.05), ("final-norm input is already unit mean square", msq_raw.tolist())
    assert float(np.max(np.abs(hd_np["Hf"] - hd_np["Hf"] / Gf))) > 1e-2, "Gf is not distinguishable from 1"
    for who, outs_hd in hviews.items():
        assert {"H", "Logits", "P", "Hf"} <= set(outs_hd), (who, sorted(outs_hd))
        assert "Zf" not in outs_hd, (who, "stale post-norm output Zf is still exported")
        assert all(np.all(np.isfinite(v)) for v in outs_hd.values()), who
        P = outs_hd["P"].astype(np.float64)
        # (a) every row of P is a probability vector over the vocabulary
        rowdev = float(np.max(np.abs(P.sum(axis=1) - 1.0)))
        assert np.all(P > 0) and rowdev < HEAD_ROWSUM_TOL[_DT], ("pin (a) P rows positive and sum to 1", who, rowdev, P.tolist())
        # (n) every exported output equals the independent numpy model from the INPUTS only
        check_np(hd_name, who, "H", outs_hd["H"], hd_H)
        for n in ("Ssf", "Vef", "Sdf", "Hf", "Logits", "P"):
            if n in outs_hd:
                check_np(hd_name, who, n, outs_hd[n], hd_np[n])
        # (c) the final-norm output divided by its gain is RMS-normalised: Inv-weighted mean square
        # msq/(msq+Eps) = 1 - O(Eps/msq) (msq from THIS view's H slice 2)
        h2 = outs_hd["H"][:, :, 2].astype(np.float64)
        msq = np.sum(h2 * h2 * Inv, axis=1)
        ms_hf_out = np.sum((outs_hd["Hf"].astype(np.float64) / Gf) ** 2 * Inv, axis=1)
        assert np.all(np.abs(ms_hf_out - 1.0) <= Eps / msq + HEAD_LOGITS_TOL[_DT]), \
            ("pin (c) Hf / Gf is RMS-normalised", who, ms_hf_out.tolist())
        # (b) Logits == Hf @ W_U.T, with Hf recomputed in numpy from THIS view's H slice 2
        Hf = h2 / np.sqrt(msq + Eps)[:, None] * Gf
        want = Hf @ WU.T
        ldiff = float(np.max(np.abs(outs_hd["Logits"].astype(np.float64) - want)))
        assert ldiff < HEAD_LOGITS_TOL[_DT], ("pin (b) Logits == numpy from H slice 2", who, ldiff, outs_hd["Logits"].tolist(), want.tolist())
        # (a') P is the row-wise numerically stable softmax of the numpy Logits (NOT of this view's own outputs)
        ex = np.exp(want - want.max(axis=1, keepdims=True))
        sdiff = float(np.max(np.abs(P - ex / ex.sum(axis=1, keepdims=True))))
        assert sdiff < HEAD_SOFTMAX_TOL[_DT], ("pin (a') P == softmax(numpy Logits)", who, sdiff, P.tolist())
        print(f"  head {who}: P row-sum dev {rowdev:.3e}, P vs softmax(numpy Logits) max abs {sdiff:.3e}, "
              f"(Hf/Gf) mean-square {[round(float(x), 6) for x in ms_hf_out]}, Logits vs numpy max abs {ldiff:.3e}")
    # (k) CAUSALITY on the JAX runtime (eager): the standard model is causal, so changing the input X ONLY in
    # position row q = 2 must leave rows q = 0, 1 of H, Logits and P BITWISE unchanged and change row 2. A
    # non-causal runtime (a dropped or wrong mask, a future read) fails this without any reference to Lean.
    X_base = hin["X"]
    X_pert = X_base.copy()
    X_pert[2, :] += NDT(0.5)
    assert not np.array_equal(X_pert[2], X_base[2]) and np.array_equal(X_pert[:2], X_base[:2])
    hd_in = {n: jnp.asarray(a) for n, a in hin.items()}
    hd_in_pert = dict(hd_in, X=jnp.asarray(X_pert))
    run_pert = rt.run_named(hd["plan"], hd_in_pert, JDT)
    run_base = EAGER[hd_name]["eager"]
    for n in ("H", "Logits", "P"):
        b, p = np.asarray(run_base[n]), np.asarray(run_pert[n])
        assert b.dtype == p.dtype == NDT and b.shape == p.shape, (n, b.dtype, p.dtype)
        assert np.array_equal(bits(b[:2]), bits(p[:2])), ("causality: rows 0, 1 changed under a row-2 perturbation", n)
        row2 = float(np.max(np.abs(b[2].astype(np.float64) - p[2].astype(np.float64))))
        assert row2 > 1e-3, ("causality: row 2 did not respond to its own perturbation", n, row2)
        print(f"  causality {n}: rows 0, 1 bitwise identical under X[2, :] += 0.5, row 2 changes by max abs {row2:.3e}")
    # the same property of the numpy model (a sanity check of the pin's own reference)
    pert_layers = np_transformer(dict(hin, X=X_pert))
    pert_H = np_state(dict(hin, X=X_pert), pert_layers)
    pert_head = np_head(hin, pert_H[:, :, 2])
    for n, a, b in (("H", hd_H, pert_H), ("Logits", hd_np["Logits"], pert_head["Logits"]), ("P", hd_np["P"], pert_head["P"])):
        assert np.array_equal(a[:2], b[:2]) and not np.array_equal(a[2], b[2]), ("numpy causality", n)
    print(f"transformer_head: plan = 1 scan + {len(h_after)} plain nodes {[n.get('kind', 'assign') for n in h_after]}; "
          f"vocabulary extent {vocab} (from W_U) differs from every other extent and is Logits[1], P[1]; head scan == "
          f"transformer_scan (inputs and H bitwise); H, Ssf, Vef, Sdf, Hf, Logits, P == independent numpy model on Lean, "
          f"eager and jit; P rows positive and sum to 1; Logits == numpy Hf @ W_U.T from H slice 2; P == softmax(numpy "
          f"Logits); Hf / Gf RMS-normalised; causal (row-2 perturbation leaves rows 0, 1 bitwise unchanged); "
          f"per-output measured difference vs numpy and vs Lean:")
    print_np_stats(hd_name)
    for n in sorted(n for fx, n in OUT_STATS if fx == hd_name):
        rel, ab, ex, tot = OUT_STATS[(hd_name, n)]
        print(f"  {n:8s} max rel {rel:.3e}  max abs {ab:.3e}  bit-identical {ex}/{tot}")

    # PREDICATE MASKS inside the layer scan (window, strict, sink; q = s = 5): see `mask_fixture_pins`.
    for mk in MASK_FIXTURES:
        mask_fixture_pins(by, mk, sfx)

    # MULTI-QUERY ATTENTION inside the layer scan (head-free K and V): see `mqa_fixture_pins`.
    mqa_fixture_pins(by, sfx)

    # GROUPED-QUERY ATTENTION inside the layer scan (flat head axis, split heads, multi-head on replicated weights):
    # see `gqa_fixture_pins`.
    gqa_fixture_pins(by, sfx)

    # CROSS-ATTENTION to an external memory (unequal extents, unmasked) inside the layer scan, and the hoisting trap of the naive
    # program: see `cross_fixture_pins`.
    cross_fixture_pins(by, sfx)

    # CROSS-ATTENTION to a memory of its own width (e != m): see `cross_wide_pins`.
    cross_wide_pins(by, sfx)

    # 1-D CONVOLUTION (a CNN, a causal TCN block, a patch embedding feeding the layer scan): see `conv_cnn_pins`, `conv_causal_pins`,
    # `vit_patch_pins`.
    conv_cnn_pins(by, sfx)
    conv_causal_pins(by, sfx)
    vit_patch_pins(by, sfx)

    # 1-D U-NET (two levels: max / mean pool, transposed-convolution / nearest-neighbour upsample, sum / concatenated skip): see `unet_pins`.
    unet_pins(by, sfx)
    # 2-D U-NET (the same two programs on an image, 3 x 3 convolutions, 2 x 2 pools / upsamples): see `unet2d_pins`.
    unet2d_pins(by, sfx)
    # 1-D U-NET INSIDE A SCAN (a scratch scatter in the scan step) and a COLLIDING scratch scatter: see `unet_scan_pins`, `scan_collide_pins`,
    # `scan_scatter_node_pins`.
    unet_scan_pins(by, sfx)
    unet2d_scan_pins(by, sfx)
    scan_collide_pins(by, sfx)
    scan_diag_pins(by, sfx)
    scan_stride_pins(by, sfx)
    # A MULTI-AXIS ROW INTO THE SCAN STATE (rewritten to a scratch scatter plus a commit): see `state_scatter_pins`.
    state_scatter_pins(by, sfx)
    # SEVERAL WRITERS TO ONE STATE (two scratch scatters plus one commit): see `state_group_pins`.
    state_group_pins(by, sfx)
    # THE CTC FORWARD ALGORITHM in two forms (a carry plus shifted writers: the group trigger; one multi-axis writer): see `ctc_pins`.
    ctc_pins(by, sfx)
    scan_scatter_node_pins(by, sfx)
    scan_scatter_mode_pins(by, sfx)

    # RECURRENT NETWORKS over a TIME axis (a GRU with a sequence-to-one head, an LSTM with a per-step readout, a bidirectional RNN): see
    # `rnn_gru_pins`, `rnn_lstm_pins`, `rnn_bi_pins`.
    rnn_gru_pins(by, sfx)
    rnn_lstm_pins(by, sfx)
    rnn_bi_pins(by, sfx)
    rnn_stack_pins(by, sfx)
    kv_cache_pins(by, sfx)
    kv_history_pins(by, sfx)
    kv_stepmask_pins(by, sfx)
    iverson_hist_pins(by, sfx)
    kv_nat_pins(by, sfx)
    kv_mh_pins(by, sfx)
    kv_norm_pins(by, sfx)
    dp_grad_pins(by, sfx)
    kv_nat_zero_pins(by, sfx)
    dp_realhist_pins(by, sfx)
    dp_empty_pins(by, sfx)
    dp_min_segment_pins(by, sfx)
    dp_min_realhist_pins(by, sfx)
    dp_min_empty_pins(by, sfx)
    kv_history_grad_pins(by, sfx)
    time_layer_pins(by, sfx)
    rnn_skew_pins(by, sfx)
    layer_skew_pins(by, sfx)
    layers_time_grad_pins(by, sfx)
    rnn_layers_skew_pins(by, sfx)
    rnn_layers_native_pins(by, sfx)
    grid_dp_pins(by, sfx)
    skew_grad_pins(by, sfx)
    ssm_pins(by, sfx)
    gnn_pins(by, sfx)
    gnn_grad_pins(by, sfx)
    gnn_edge_pins(by, sfx)
    gnn_edge_grad_pins(by, sfx)
    moe_pins(by, sfx)
    moe_grad_pins(by, sfx)

    # GRADIENTS through the emitted scan (`jax.grad`): see `grad_fixture_pins`.
    grad_fixture_pins(by, sfx)

    # GRADIENTS through the other scan fixtures (MQA, masks, GQA): see `fixture_grad_pins`.
    fixture_grad_pins(by, sfx)

    # GRADIENTS through the cross-attention scan, incl. the external memory: see `cross_grad_pins`.
    cross_grad_pins(by, sfx)

    # GRADIENTS through the convolution fixtures (plan vs pure-JAX lax.conv models and finite differences): see `conv_grad_pins`.
    conv_grad_pins(by, sfx)

    # GRADIENTS through the U-Net fixtures (plan vs a pure-JAX lax.conv model and finite differences): see `unet_grad_pins`.
    unet_grad_pins(by, sfx)
    unet2d_grad_pins(by, sfx)

    # GRADIENTS through the recurrent fixtures (backpropagation through time; plan vs unrolled pure-JAX models and finite differences): see
    # `rnn_grad_pins`.
    rnn_grad_pins(by, sfx)

    # POST-SCAN ROLE: `S[j, l+1] := S[j, l] . G[j]` (closed form `S = X * G**l`) and six statements nothing in
    # the recurrence reads, so each is a plain node AFTER the one scan node and `l` is an ordinary axis in it.
    # Lean and JAX agreeing proves nothing here, so every view (Lean, eager, jit) is recomputed in numpy float64
    # from the fixture's INPUTS only (X, G, V and the closed form), never from the view's own outputs.
    pr_name = "scan_postrole" + sfx
    pr = by[pr_name]
    pin_ = {n: lean_array(e).astype(np.float64) for n, e in pr["inputs"].items()}
    pnodes = pr["plan"]["nodes"]
    p_after = pnodes[1:]
    assert pnodes[0].get("kind") == "scan" and all(n.get("kind") != "scan" for n in p_after) and len(p_after) > 0, \
        [n.get("kind") for n in pnodes]
    assert sorted(pin_) == ["G", "M", "V", "X"], sorted(pin_)
    pX, pG, pV, pM = pin_["X"], pin_["G"], pin_["V"], pin_["M"]
    pL = pV.shape[0]
    assert pL == pnodes[0]["step_count"] + 1, (pL, pnodes[0]["step_count"])
    assert pM.shape == pV.shape and set(np.unique(pM)) <= {0.0, 1.0}, pM.tolist()
    assert pL not in set(pX.shape) | set(pG.shape), ("history extent collides with another extent", pL)
    pS = pX[:, None] * pG[:, None] ** np.arange(pL)[None, :]
    pSm = np.zeros_like(pS)
    pe = np.exp(pS[:, :2])
    pSm[:, :2] = pe / pe.sum(axis=1, keepdims=True)
    pwant = {"S": pS, "Zc": pS[:, 2] * pM.sum(), "Ysum": pS[:, 2] * pV.sum(), "Yfree": (pS * pV[None, :]).sum(axis=1),
             "T": pS * pV[None, :], "Bc": np.repeat(pS[:, 2:3], pL, axis=1), "Sm": pSm}
    pviews = {"lean": {n: lean_array(e) for n, e in pr["expected"].items()},
              "eager": {n: np.asarray(v) for n, v in EAGER[pr_name]["eager"].items()},
              "jit": {n: np.asarray(v) for n, v in EAGER[pr_name]["jit"].items()}}
    for who, po in pviews.items():
        assert set(pwant) <= set(po), (who, sorted(po))
        errs = {}
        for n, w in pwant.items():
            got = po[n].astype(np.float64)
            assert got.shape == w.shape, (who, n, got.shape, w.shape)
            errs[n] = (float(np.max(np.abs(got - w) / np.maximum(1.0, np.abs(w)))), float(np.max(np.abs(got - w))))
            assert errs[n][0] < POSTROLE_TOL[_DT], ("post-role pin: output vs numpy from the inputs", who, n, errs[n], got.tolist(), w.tolist())
        # the free read is the sum over every layer, NOT the per-step reading (last layer times last V entry)
        last = pS[:, -1] * pV[-1]
        gap = float(np.min(np.abs(po["Yfree"].astype(np.float64) - last) / np.abs(last)))
        assert gap > 1e-2, ("post-role pin: Yfree is not the per-step reading", who, gap)
        # Zc sums the mask over the full history extent, NOT over the steps {0..L-2} only
        zc_steps = pS[:, 2] * pM[:-1].sum()
        zgap = float(np.min(np.abs(po["Zc"].astype(np.float64) - zc_steps) / np.abs(zc_steps)))
        assert zgap > 1e-2, ("post-role pin: Zc is not the steps-only count", who, zgap)
        # the masked-out layers of Sm are exactly 0 and the allowed layers sum to 1
        assert np.all(po["Sm"][:, 2:] == 0) and np.allclose(po["Sm"].astype(np.float64).sum(axis=1), 1.0, atol=1e-6), (who, po["Sm"].tolist())
        print(f"  postrole {who}: " + ", ".join(f"{n} {errs[n][1]:.2e}/{errs[n][0]:.2e}" for n in pwant) +
              f" (max abs / scaled vs numpy), Yfree vs per-step reading min rel gap {gap:.3f}, Zc vs steps-only count min rel gap {zgap:.3f}")
    print(f"scan_postrole: plan = 1 scan + {len(p_after)} plain nodes {[n.get('kind', 'assign') for n in p_after]}; history "
          f"extent {pL} (from V[0]) differs from the other extents; S == X*G**l; Zc, Ysum, Yfree, T, Bc, Sm == numpy "
          f"recomputation from the inputs on Lean, eager and jit; Yfree is not the per-step reading; Sm masked layers are "
          f"exactly 0; per-output measured difference vs Lean:")
    for n in sorted(n for fx, n in OUT_STATS if fx == pr_name):
        rel, ab, ex, tot = OUT_STATS[(pr_name, n)]
        print(f"  {n:8s} max rel {rel:.3e}  max abs {ab:.3e}  bit-identical {ex}/{tot}")

    # UNROLLED ORACLE: the same two layers as two hand-copied flat layers (no scan; the old, trusted flat
    # lowering). Scan and unrolled take their weights from ONE Lean definition; the inputs are re-checked
    # bitwise here. The JAX scan state `H[:, :, 1]`, `H[:, :, 2]` must equal the JAX unrolled `H1`, `H2` within
    # ORACLE_TOL, eager and jit. This ties the scan lowering to the flat lowering WITHOUT Lean.
    un_name = "transformer_unrolled" + sfx
    un = by[un_name]
    assert not any(n.get("kind") == "scan" for n in un["plan"]["nodes"]), "the oracle must not contain a scan"
    uin = {n: lean_array(e) for n, e in un["inputs"].items()}
    for n in ("X", "Inv", "Eps", "Sc"):
        assert np.array_equal(bits(sin[n]), bits(uin[n])), n
    # per-layer weights and gains: `<name><layer>` (G11 = G1 of layer 1, G12 = G1 of layer 2, G21 = G2 of
    # layer 1, G22 = G2 of layer 2) are layers 0 and 1 of the scan's stacks, bit for bit
    stacked = ("W_Q", "W_K", "W_V", "W_O", "W_in", "W_out", "G1", "G2")
    for w in stacked:
        for l in (0, 1):
            assert np.array_equal(bits(sin[w][l]), bits(uin[f"{w}{l + 1}"])), (w, l)
    assert len(uin) == 4 + 2 * len(stacked) and not any(np.any(np.isnan(v)) for v in uin.values()), sorted(uin)
    # the two layers' gains differ, so a swapped G1/G2 or a layer-swapped gain changes the oracle
    assert not np.array_equal(uin["G11"], uin["G12"]) and not np.array_equal(uin["G21"], uin["G22"]) \
        and not np.array_equal(uin["G11"], uin["G21"])
    # EVERY exported output of the unrolled oracle (36 per view) equals the independent numpy model assembled
    # from the oracle's OWN per-layer inputs, on Lean, eager and jit
    un_stacks = dict(uin, **{w: np.stack([uin[f"{w}1"], uin[f"{w}2"]]) for w in stacked})
    un_layers = np_transformer(un_stacks)
    un_names = sorted(un["expected"])
    assert len(un_names) == 36, un_names
    un_views = {"lean": {n: lean_array(e) for n, e in un["expected"].items()},
                "eager": {n: np.asarray(v) for n, v in EAGER[un_name]["eager"].items()},
                "jit": {n: np.asarray(v) for n, v in EAGER[un_name]["jit"].items()}}
    for who, uo in un_views.items():
        assert sorted(uo) == un_names, (who, sorted(uo))
        for l, layer in enumerate(un_layers, start=1):
            for key, want in layer.items():
                check_np(un_name, who, f"{key}{l}", uo[f"{key}{l}"], want)
        # the unrolled normalised outputs, divided by their gain, are RMS-normalised: msq/(msq+Eps) = 1 - O(Eps/msq)
        for pre, post, gname in (("X", "Na1", "G11"), ("Ra1", "Nb1", "G21"), ("H1", "Na2", "G12"), ("Ra2", "Nb2", "G22")):
            hp = (uin["X"] if pre == "X" else uo[pre]).astype(np.float64)
            msq = np.sum(hp * hp * uin["Inv"].astype(np.float64), axis=1)
            nrm = uo[post].astype(np.float64) / uin[gname].astype(np.float64)
            ms = np.sum(nrm * nrm * uin["Inv"].astype(np.float64), axis=1)
            assert np.all(np.abs(ms - 1.0) <= uin["Eps"].astype(np.float64) / msq + HEAD_LOGITS_TOL[_DT]), (who, post, ms.tolist())
        # causal structure of the oracle's own attention probabilities (heads x rows x keys): row q keeps q+1 entries
        for sname in ("S1", "S2"):
            Sx = uo[sname]
            assert [int(np.sum(Sx[0, q] != 0)) for q in range(3)] == [1, 2, 3], (who, sname, Sx.tolist())
            assert np.all(Sx[:, 0, 1:] == 0) and np.all(Sx[:, 1, 2] == 0) and np.allclose(Sx.sum(axis=2), 1.0, atol=1e-6), (who, sname)
    print(f"transformer_unrolled: all {len(un_names)} exported outputs == independent numpy model (from the oracle's own "
          f"per-layer inputs) on Lean, eager and jit; G11, G12, G21, G22 are the scan stacks' layer slices bitwise; "
          f"normalised outputs / gain are RMS-normalised; S1, S2 causal; measured difference vs numpy (max over the 36 "
          f"outputs and the views):")
    worst = max(((NUM_STATS[(un_name, n)][0], n) for n in un_names), key=lambda t: t[0])
    print(f"  max scaled {worst[0]:.3e} at {worst[1]}; max abs {max(NUM_STATS[(un_name, n)][1] for n in un_names):.3e}; "
          f"H1 {NUM_STATS[(un_name, 'H1')][0]:.3e}, H2 {NUM_STATS[(un_name, 'H2')][0]:.3e}")
    for mode in ("eager", "jit"):
        h_scan = np.asarray(EAGER[sc_name][mode]["H"])
        for l in (1, 2):
            o_rtol, o_atol = ORACLE_EAGER_TOL32 if (_DT == "float32" and mode == "eager" and l == 2) else ORACLE_TOL[_DT]
            g, u = h_scan[:, :, l], np.asarray(EAGER[un_name][mode][f"H{l}"])
            assert g.shape == u.shape == (3, 4) and g.dtype == u.dtype == NDT, (mode, l, g.shape, u.shape)
            d = np.abs(g.astype(np.float64) - u.astype(np.float64))
            nbit = int(np.sum(bits(g) == bits(u)))
            print(f"  oracle {mode} layer {l}: max abs {float(d.max()):.3e}  bit-identical {nbit}/{g.size}")
            assert np.all(d <= o_atol + o_rtol * np.abs(u.astype(np.float64))), (mode, l, g.tolist(), u.tolist())
        # non-vacuous: the layers differ, so swapping them is rejected by the same comparison
        assert float(np.max(np.abs(h_scan[:, :, 1].astype(np.float64)
                                   - np.asarray(EAGER[un_name][mode]["H2"]).astype(np.float64)))) > 1e-2
    print(f"scan-vs-unrolled oracle: JAX scan H layers 1, 2 == JAX unrolled H1, H2 within rtol/atol "
          f"{ORACLE_TOL[_DT]} (eager + jit)" + (f", except binary32 eager within {ORACLE_EAGER_TOL32}" if _DT == "float32" else "")
          + ", identical inputs and gains checked bitwise, layers swapped would be rejected")

    # Scan survey (binary64 only: the donors are f64). Value-independent pins: each recomputes the expected
    # state in plain Python/numpy from the fixture's own inputs, then checks Lean, eager and jit against it.
    if _DT == "float64":
        def views_of(n):
            return (lean_array, lambda e: e), {"lean": {k: lean_array(e) for k, e in by[n]["expected"].items()},
                    "eager": {k: np.asarray(v) for k, v in EAGER[n]["eager"].items()},
                    "jit": {k: np.asarray(v) for k, v in EAGER[n]["jit"].items()}}
        # extent one: zero steps, the result is exactly the base-written state (the step block never runs)
        s0 = float(lean_array(by["scan_extentone"]["inputs"]["S0"]))
        for who, o in views_of("scan_extentone")[1].items():
            assert o["S"].shape == (1,) and o["S"][0] == s0, (who, o["S"].tolist(), s0)
        assert by["scan_extentone"]["plan"]["nodes"][0]["step_count"] == 0, by["scan_extentone"]["plan"]["nodes"][0]
        # deep history: S[l+1] = S[l] + S[l-2] (zero-padded), recomputed with plain Python (reads at l and l-2)
        s0 = float(lean_array(by["scan_deephistory"]["inputs"]["S0"]))
        ref = [s0]
        for l in range(3):
            ref.append(ref[l] + (ref[l - 2] if l - 2 >= 0 else 0.0))
        assert ref != [s0] * 4 and ref[3] != ref[2], ref  # discriminates a wrong lag
        for who, o in views_of("scan_deephistory")[1].items():
            assert np.array_equal(o["S"], np.array(ref)), (who, o["S"].tolist(), ref)
        # two scans in one plan: both produce outputs; the plain statement Z reads both histories
        ts = by["scan_twoscan"]
        assert sum(n.get("kind") == "scan" for n in ts["plan"]["nodes"]) == 2, ts["plan"]["nodes"]
        a0, b0 = float(lean_array(ts["inputs"]["A0"])), float(lean_array(ts["inputs"]["B0"]))
        for who, o in views_of("scan_twoscan")[1].items():
            assert np.array_equal(o["A"], np.full(3, a0)) and np.array_equal(o["B"], np.full(3, b0)), (who, o)
            assert np.array_equal(o["Z"], np.full(3, a0 * b0)) and a0 != b0, (who, o["Z"].tolist())
        # two scans chained through a captured post-scan statement: S[j,l] = X[j] * A[j]**l, Pc = S[:, 2] (NOT the last
        # slot), H[j,m] = X[j] * Pc[j]**m. The plan runs scan, assign, scan in that order, so the second scan reads
        # a Pc that exists; a wrong pinned slot, or Pc folded into the first scan, changes the values.
        tc = by["scan_twoscan_capture"]
        # (a plain assignment node carries no "kind" key, as with `scan_twoscan`'s Z)
        assert [n.get("kind") for n in tc["plan"]["nodes"]] == ["scan", None, "scan"], [n.get("kind") for n in tc["plan"]["nodes"]]
        x0, a0 = lean_array(tc["inputs"]["X"]), lean_array(tc["inputs"]["A"])
        s_ref = np.stack([x0 * a0 ** l for l in range(4)], axis=1)
        pc_ref = x0 * a0 ** 2
        h_ref = np.stack([x0 * pc_ref ** m for m in range(3)], axis=1)
        assert not np.array_equal(pc_ref, s_ref[:, 3]) and not np.array_equal(pc_ref, s_ref[:, 1]), "pinned slot is 2, not an end"
        for who, o in views_of("scan_twoscan_capture")[1].items():
            assert np.array_equal(o["S"], s_ref) and np.array_equal(o["Pc"], pc_ref) and np.array_equal(o["H"], h_ref), \
                (who, {k: o[k].tolist() for k in ("S", "Pc", "H")}, s_ref.tolist(), pc_ref.tolist(), h_ref.tolist())
        print(f"scan survey: {sum(1 for f in mod.FIXTURES if f.get('linear_ok'))} donor scan fixtures within tolerance; "
              f"extent-one result == base state, deep-history (l and l-2) == plain-Python {ref}, "
              f"two-scan outputs A, B, Z == plain-Python recomputation; scan, assign, scan with a captured Pc == plain-Python recomputation")

    # Inline unary read (`E[i] := exp(A[i + 1])`, A = [0.5, -1, 2]): the last lane reads A[3], out of
    # bounds, which Dense zero-pads FIRST and then applies exp to, so it is exactly exp(0) = 1. Applying
    # exp before the pad (or not at all) would give 0 there, so the two orderings differ on this lane.
    # Domain violations are an unchecked precondition (Lean errors, JAX does not): every lane is Lean-ok.
    ue = lean_array(by["unary_exp_oob" + sfx]["expected"]["E"])
    a_in = lean_array(by["unary_exp_oob" + sfx]["inputs"]["A"])
    assert ue[2] == NDT(1.0) and np.allclose(ue[:2], np.exp(a_in[1:].astype(np.float64)), rtol=1e-6), ue.tolist()
    assert any("unary" in fac for n in by["unary_exp_oob" + sfx]["plan"]["nodes"] for t in n["terms"] for fac in t["factors"])
    print(f"inline unary read: out-of-bounds lane is exp(0) = 1 (pad, then apply), in-bounds lanes exp(A[i+1]): "
          f"{ue.tolist()}")

    # The other five unary ops (all Lean-ok inputs). Each Lean output is checked against numpy on the
    # fixture's own inputs, and the op-swap alternatives are checked to DIFFER on those inputs, so a
    # runtime that swapped sin/cos, log/sqrt or dropped `1 / x` could not pass the tolerance gate above.
    uo = by["unary_ops" + sfx]
    ui = {k: lean_array(v).astype(np.float64) for k, v in uo["inputs"].items()}
    uex = {k: lean_array(v).astype(np.float64) for k, v in uo["expected"].items()}
    rt_ = 1e-5 if _DT == "float32" else 1e-12
    refs = {"Lg": np.log(ui["Pp"]), "Sq": np.sqrt(ui["Qq"]), "Sn": np.sin(ui["Tt"]),
            "Cs": np.cos(ui["Tt"]), "Rc": ui["Nn"] / ui["Rr"]}
    for k, r in refs.items():
        assert np.allclose(uex[k], r, rtol=rt_, atol=1e-6), (k, uex[k].tolist(), r.tolist())
    swaps = {"Lg": np.sqrt(ui["Pp"]), "Sq": np.log(np.maximum(ui["Qq"], 1e-300)), "Sn": np.cos(ui["Tt"]),
             "Cs": np.sin(ui["Tt"]), "Rc": ui["Nn"] * ui["Rr"]}
    for k, s in swaps.items():
        assert not np.allclose(uex[k], s, rtol=1e-3, atol=1e-3), (k, "op swap indistinguishable")
    assert uex["Sq"][0] == 0 and ui["Qq"][0] == 0  # sqrt(0) is Lean-ok and exactly 0
    um = by["unary_mix" + sfx]
    mi = {k: lean_array(v).astype(np.float64) for k, v in um["inputs"].items()}
    assert np.allclose(lean_array(um["expected"]["Mx"]), mi["Aa"] * np.sin(mi["Bb"]) * mi["Cc"], rtol=1e-5)
    ur = by["unary_red" + sfx]
    ri = {k: lean_array(v).astype(np.float64) for k, v in ur["inputs"].items()}
    assert np.allclose(lean_array(ur["expected"]["Zr"]), (np.exp(ri["Vv"]) * ri["Ww"]).sum(axis=1), rtol=1e-5)
    # LayerNorm-eps chain from source: Yl = Xl / sqrt(mean(Xl^2) + eps), through two unary reads of
    # intermediates (sqrt of Ve, recip of Sd); eps > 0 keeps sqrt's argument >= eps (Lean-ok).
    ul = by["unary_ln" + sfx]
    li = {k: lean_array(v).astype(np.float64) for k, v in ul["inputs"].items()}
    ln_ref = li["Xl"] / np.sqrt((li["Xl"] ** 2 * li["Inv"]).sum(axis=1) + li["Eps"])[:, None]
    assert np.allclose(lean_array(ul["expected"]["Yl"]), ln_ref, rtol=1e-5), ln_ref.tolist()
    assert sum("unary" in fac for n in ul["plan"]["nodes"] for t in n["terms"] for fac in t["factors"]) == 2
    # Empty source: exp over a zero-extent tensor is exp(0) = 1 on every lane (Dense pads, then applies).
    ue0 = lean_array(by["unary_empty" + sfx]["expected"]["Ee"])
    assert by["unary_empty" + sfx]["inputs"]["Ae"]["shape"] in ([0], (0,)) and ue0.tolist() == [1.0, 1.0, 1.0], ue0.tolist()
    print(f"unary LayerNorm-eps chain and empty-source exp match Lean: {lean_array(ul['expected']['Yl']).tolist()}, "
          f"{ue0.tolist()}")
    print("inline unary ops: log/sqrt/sin/cos/recip, a unary read between plain reads, and a unary read "
          "under a reduced axis match Lean within tolerance; op-swap alternatives differ on these inputs")

    # An unknown function name is refused loud, never given a default formula: clone a real fixture's
    # plan and change ONLY the first node of the kind to an unlisted `fn`; the unmodified plan is the
    # fixture that already passed above, so the refusal is attributable to the name alone.
    for fx, kind, what in (("pw" + sfx, "pointwise", "unsupported pointwise fn"),
                           ("aw_plain" + sfx, "axiswise", "unsupported axiswise fn")):
        f = by[fx]
        bad = copy.deepcopy(f["plan"])
        node = next(n for n in bad["nodes"] if n.get("kind") == kind)
        node["fn"] = "bogus"
        inputs = {n: reconstruct(e) for n, e in f["inputs"].items()}
        try:
            rt.run_named(bad, inputs, JDT)
        except ValueError as err:
            assert what in str(err) and "bogus" in str(err), (fx, str(err))
        else:
            raise AssertionError(f"{fx}: an unknown {kind} fn was accepted")
    print("unknown pointwise and axiswise function names are rejected (ValueError), not defaulted")
    listed_fn_pins(by, sfx)

    # Differentiable: jit(grad) is finite for softmax (weighted sum, masked and unmasked) and gelu.
    for fx, name, shape in (("pw" + sfx, "G", (7,)), ("aw_plain" + sfx, "Sm", (2, 4)),
                            ("causal" + sfx, "Sm", (3, 3))):
        f = by[fx]
        in_name = next(iter(f["inputs"]))
        x0 = reconstruct(f["inputs"][in_name])
        wts = jnp.arange(1, x0.size + 1, dtype=JDT).reshape(x0.shape)
        grad = jax.jit(jax.grad(lambda x: jnp.sum(wts * rt.run_named(f["plan"], {in_name: x}, JDT)[name])))
        g = np.asarray(grad(x0))
        assert g.dtype == NDT and np.all(np.isfinite(g)), (fx, g.tolist())
        assert np.any(g != 0), (fx, "gradient is identically zero")
    print("jit(grad) finite and non-trivial for gelu, softmax and causal softmax")


if __name__ == "__main__":
    main()
