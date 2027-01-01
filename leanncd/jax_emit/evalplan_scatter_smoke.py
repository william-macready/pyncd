"""Scatter differential verifier (JAX scatter slice, ordered mode).

Loads the Lean-generated module (`EvalPlanScatterSmoke.lean`): per fixture the static plan data
(`renderAffinePlanNamed`, scatter nodes included) and the Lean reference worker's own result bits
(`runPreparedDense` / `runPreparedDense32`). Runs every fixture through the committed runtime
(`evalplan_affine_runtime.py`) eagerly and under `jax.jit` and requires exact dtype/shape/bit
agreement with Lean. Fixtures were chosen so an ordered fold, a placement table, a `reduceId` init
or a node-kind dispatch that is subtly wrong cannot also agree with Lean.

Fast mode (`scatter_mode="fast"`, one vectorised `.at[].add`) is checked after the ordered pass:
bit-exact against Lean wherever the plan has no two source coordinates on one destination cell,
within RTOL (scale-relative) where it does, plus jaxpr checks that say WHICH fold ran, a mode-name
check, a range check, a signed-zero pin and a gradient pin.

Usage: evalplan_scatter_smoke.py float64|float32 GENERATED_MODULE
float64 runs with x64 enabled; float32 with x64 DISABLED (no float64 can arise at all).
"""
from __future__ import annotations

import importlib.util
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
from verifier_checks import require_asserts, require_inventory, require_outputs  # noqa: E402

require_asserts()

# The fixtures `EvalPlanScatterSmoke.lean` emits: every stem in both precisions (binary32 names end in `32`),
# plus the binary64-only ones.
_BOTH_PRECISIONS = (
    "stride", "multi", "contract", "empty", "b5Overlap", "realBoolSrc",
    *(f"boolDest_{k}" for k in ("collide", "diag", "andOr", "twoTerms", "cast")),
    *(f"trop_{k}_{d}" for k in ("boolSrc", "realSrc", "overlap", "zeroCollide", "unarySqrt") for d in ("max", "min")),
)
FIXTURE_NAMES = {"float64": (*_BOTH_PRECISIONS, "shift", "const", "b5", "chain", "negZero"),
                 "float32": tuple(s + "32" for s in _BOTH_PRECISIONS)}

# Scale-relative tolerance for fast-mode fixtures whose scatter table has colliding writes (XLA's accumulation order for
# colliding scatter-add updates is unspecified): |fast - lean| <= RTOL * max|lean| elementwise.
# Observed error on this CPU is exactly 0 (see README); the margin covers a reordered sum of a few terms.
RTOL = {"float64": 1e-12, "float32": 1e-5}

JDT = jnp.float64 if _DT == "float64" else jnp.float32
NDT = np.float64 if _DT == "float64" else np.float32
UDT = np.uint64 if _DT == "float64" else np.uint32

# Fixtures whose jit result may differ from eager in the sign of zero only (XLA drops a `+0` fold
# seed under jit; see the AGENTS.md pitfall "JAX ordered-reference labels are measured").
JIT_SKIP: set[str] = set()


def reconstruct(entry: dict) -> jax.Array:
    arr = np.array(entry["bits"], dtype=UDT).view(NDT)
    return jnp.asarray(arr.reshape(tuple(entry["shape"])))


def require_bits(actual, entry: dict, label: str) -> None:
    a = np.asarray(actual)
    if a.dtype != NDT:
        raise AssertionError(f"{label}: expected {NDT.__name__}, got {a.dtype}")
    if a.shape != tuple(entry["shape"]):
        raise AssertionError(f"{label}: shape {a.shape} != {tuple(entry['shape'])}")
    got = a.reshape(-1).view(UDT)
    exp = np.array(entry["bits"], dtype=UDT)
    if not np.array_equal(got, exp):
        raise AssertionError(f"{label}: bits differ from Lean: {got.tolist()} vs {exp.tolist()}")


def require_close(got, want, label: str) -> None:
    g, w = np.asarray(got), np.asarray(want)
    if g.dtype != NDT or w.dtype != NDT or g.shape != w.shape:
        raise AssertionError(f"{label}: dtype/shape mismatch {g.dtype}{g.shape} vs {w.dtype}{w.shape}")
    if np.shares_memory(g, w):
        raise AssertionError(f"{label}: comparing a result against itself is vacuous")
    scale = float(np.max(np.abs(w.astype(np.float64)))) if w.size else 0.0
    if not np.all(np.abs(g.astype(np.float64) - w.astype(np.float64)) <= RTOL[_DT] * scale):
        raise AssertionError(f"{label}: not within rtol {RTOL[_DT]}: {g.tolist()} vs {w.tolist()}")


def collides(plan: dict) -> bool:
    return any(len(set(n["dest_flat_index"])) != len(n["dest_flat_index"])
               for n in plan["nodes"] if n.get("kind") == "scatter")


def scatter_adds(plan: dict, inputs: dict, mode: str | None) -> int:
    """How many `scatter-add` primitives the traced program contains: says which fold ran."""
    run = (lambda i: rt.run_named(plan, i, JDT)) if mode is None else (lambda i: rt.run_named(plan, i, JDT, mode))
    return str(jax.make_jaxpr(run)(inputs)).count("scatter-add")


def run_fast_fixture(f: dict) -> bool:
    plan, col = f["plan"], collides(f["plan"])
    inputs = {n: reconstruct(e) for n, e in f["inputs"].items()}
    expect_adds = sum(1 for n in plan["nodes"] if n.get("kind") == "scatter" and n["dest_flat_index"])
    for label, mode, want in (("default", None, 0), ("ordered", "ordered", 0), ("fast", "fast", expect_adds)):
        got = scatter_adds(plan, inputs, mode)
        if got != want:
            raise AssertionError(f"{f['name']}: {label} program has {got} scatter-add, expected {want}")
    eager = rt.run_named(plan, inputs, JDT, "fast")
    jitted = jax.jit(lambda i: rt.run_named(plan, i, JDT, "fast"))(inputs)
    same = True
    require_outputs(eager, f["expected"], f"{f['name']} fast eager")
    require_outputs(jitted, f["expected"], f"{f['name']} fast jit")
    for name, exp in f["expected"].items():
        for tag, res in (("eager", eager), ("jit", jitted)):
            label = f"{f['name']} fast {tag} {name}"
            if col:
                require_close(res[name], reconstruct(exp), label)
                same = same and np.array_equal(np.asarray(res[name]).reshape(-1).view(UDT), np.array(exp["bits"], dtype=UDT))
            else:
                require_bits(res[name], exp, label)
    return col and same


def run_fixture(f: dict) -> None:
    plan = f["plan"]
    kinds = [n.get("kind", "assign") for n in plan["nodes"]]
    if kinds.count("scatter") != f["n_scatter"] or f["n_scatter"] < 1:
        raise AssertionError(f"{f['name']}: plan nodes {kinds} vs n_scatter {f['n_scatter']}")
    # The `trop_*_{max,min}` fixtures share one program per case (`withDir` re-points the direction), so
    # the bit comparison alone cannot tell a min fixture that silently stayed max-plus: pin the direction.
    # A `boolDest_*` fixture also carries one unrelated real assignment (`Z[m] := W[m]`, which makes the
    # schedule binary32), so its algebra is pinned on the scatter nodes only: they must be Boolean, or a
    # fixture that silently stayed real-sum would agree with Lean's bits on a collision-free input.
    stem = f["name"].removesuffix("32")
    want = ("max_plus" if stem.endswith("_max") else "min_plus") if stem.startswith("trop_") else "real"
    boolean_dest = stem.startswith("boolDest_")
    want = "boolean" if boolean_dest else want
    nodes = [n for n in plan["nodes"] if n.get("kind") == "scatter"] if boolean_dest else plan["nodes"]
    got = [n.get("algebra", "real") for n in nodes]
    if got != [want] * len(got):
        raise AssertionError(f"{f['name']}: node algebras {got}, expected every node {want}")
    inputs = {n: reconstruct(e) for n, e in f["inputs"].items()}
    eager = rt.run_named(plan, inputs, JDT)
    jitted = jax.jit(lambda i: rt.run_named(plan, i, JDT))(inputs)
    require_outputs(eager, f["expected"], f"{f['name']} eager")
    require_outputs(jitted, f["expected"], f"{f['name']} jit")
    for name, exp in f["expected"].items():
        require_bits(eager[name], exp, f"{f['name']} eager {name}")
        if f["name"] not in JIT_SKIP:
            require_bits(jitted[name], exp, f"{f['name']} jit {name}")


def tropical(plan: dict) -> bool:
    """A plan with a non-real node: fast mode (`.at[].add`) is real-only, `ordered` is the tropical path."""
    return any(n.get("algebra", "real") != "real" for n in plan["nodes"])


def run_fast(mod, by: dict) -> None:
    real = [f for f in mod.FIXTURES if not tropical(f["plan"])]
    cols = [f["name"] for f in real if collides(f["plan"])]
    assert sorted(cols) == sorted(k for k in by if k.startswith(("multi", "contract", "realBoolSrc"))), cols
    assert len(cols) == 3, cols
    agree = {f["name"]: run_fast_fixture(f) for f in real}
    n_exact = len(real) - len(cols)
    print(f"fast mode: {n_exact} collision-free fixtures bit-identical to Lean, {len(cols)} colliding "
          f"within rtol {RTOL[_DT]} (eager + jit); default/ordered traced without scatter-add, fast with it")
    print(f"fast colliding fixtures also bit-identical to Lean on this backend (observation, not a guarantee): "
          f"{ {k: agree[k] for k in cols} }")
    # Self-test of the tolerance check: a 1e-3 relative perturbation must be rejected (RTOL ceiling).
    probe = np.array([1.0, 2.0, 3.0], dtype=NDT)
    try:
        require_close(probe * NDT(1.001), probe.copy(), "tolerance self-test")
    except AssertionError:
        pass
    else:
        raise AssertionError("tolerance check accepts a 1e-3 relative perturbation: vacuous")
    # Well-conditioned colliding inputs: fast within RTOL of ordered (same plan, random values).
    rng = np.random.default_rng(0)
    b5 = [k for k in by if k.startswith("b5")]  # b5*: private slots + ordered collector
    assert len(b5) == (2 if _DT == "float64" else 1), b5
    for name in cols + b5:
        f = by[name]
        for _ in range(3):
            ins = {n: jnp.asarray(rng.normal(size=tuple(e["shape"])).astype(NDT)) for n, e in f["inputs"].items()}
            ordered = rt.run_named(f["plan"], ins, JDT)
            fast = rt.run_named(f["plan"], ins, JDT, "fast")
            for k in ordered:
                require_close(fast[k], np.array(ordered[k]), f"{name} random fast vs ordered {k}")
    print(f"fast mode: random well-conditioned collisions within rtol {RTOL[_DT]} of ordered")
    # Mode names and range check.
    f = by["stride"] if "stride" in by else by["stride32"]
    ins = {n: reconstruct(e) for n, e in f["inputs"].items()}
    for call in (lambda: rt.run_named(f["plan"], ins, JDT, "bogus"),
                 lambda: rt.run_plan_positional(f["plan"], [], JDT, "Fast")):
        try:
            call()
        except ValueError as e:
            assert "scatter_mode" in str(e), e
        else:
            raise AssertionError("unknown scatter_mode was accepted")
    # Both folds refuse a placement outside the destination; the first and last cells are accepted.
    cells = int(np.prod(next(n for n in f["plan"]["nodes"] if n.get("kind") == "scatter")["dest_shape"]))

    def placed_at(cell: int) -> dict:
        plan = {**f["plan"], "nodes": [dict(n) for n in f["plan"]["nodes"]]}
        node = next(n for n in plan["nodes"] if n.get("kind") == "scatter")
        node["dest_flat_index"] = [cell] + list(node["dest_flat_index"][1:])
        return plan

    for mode in ("ordered", "fast"):
        for cell in (0, cells - 1):
            rt.run_named(placed_at(cell), ins, JDT, mode)
        for bad in (cells, -1):
            try:
                rt.run_named(placed_at(bad), ins, JDT, mode)
            except ValueError as e:
                assert "scatter table: index outside" in str(e), e
            else:
                raise AssertionError(f"{mode} mode accepted out-of-range placement {bad}")
    print("unknown scatter_mode rejected; out-of-range placement rejected in ordered and fast mode")
    # Fast mode is real-only: every tropical fixture must be refused loudly, never silently summed.
    trop = [f for f in mod.FIXTURES if tropical(f["plan"])]
    assert trop, "no tropical fixture to check the fast-mode refusal on"
    for f in trop:
        ins = {n: reconstruct(e) for n, e in f["inputs"].items()}
        try:
            rt.run_named(f["plan"], ins, JDT, "fast")
        except ValueError as e:
            assert "fast" in str(e) and "real-only" in str(e), e
        else:
            raise AssertionError(f"{f['name']}: fast mode ran a tropical scatter")
    # Boolean-destination fixtures are among them (`tropical` means any non-real node): fast mode must not sum them.
    boolean = [f for f in trop if f["name"].startswith("boolDest_")]
    assert len(boolean) == 5, [f["name"] for f in boolean]
    print(f"fast mode: {len(trop)} non-real fixtures ({len(boolean)} Boolean-destination) refused (real-only)")


def main() -> None:
    spec = importlib.util.spec_from_file_location("gen_scatter", Path(sys.argv[2]).resolve())
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    require_inventory([f["name"] for f in mod.FIXTURES], FIXTURE_NAMES[_DT], f"{_DT} scatter")
    by = {f["name"]: f for f in mod.FIXTURES}
    for f in mod.FIXTURES:
        run_fixture(f)
    print(f"{len(mod.FIXTURES)} {_DT} scatter fixtures bit-identical to Lean (eager + jit)")

    # Boolean destination: collisions OR (cell 0 of `boolDest_collide` receives two trues and must read 1, not
    # the real sum 2), and every unwritten cell is 0. The Lean bits are the authority above; this pins the values.
    # `andOr` also folds two true writes into cell 0, so it too tells a Boolean fold from a real sum; `twoTerms`
    # (cell 4 true in both terms) pins the OR across terms inside the compute half, not the scatter fold.
    for stem, want in (("boolDest_collide", [1, 0, 0, 0, 1, 0]), ("boolDest_andOr", [1, 0, 1, 0, 1, 0]),
                       ("boolDest_twoTerms", [1, 0, 0, 0, 1, 0]), ("boolDest_cast", [1, 0, 0, 0, 1, 0])):
        key = stem + ("" if _DT == "float64" else "32")
        out = np.array(by[key]["expected"]["Out"]["bits"], dtype=UDT).view(NDT)
        assert out.tolist() == want, f"{key}: {out.tolist()}"
        print(f"boolean destination pinned: {key} collision ORs to 1 and unwritten cells are 0")

    # Collision ORDER: one cell receives [big, 1, 1] in row-major order; the forward left fold stays
    # at `big`, the reversed fold (1 + 1 first) lands above it. Lean's bits are the forward one.
    key = "multi" if _DT == "float64" else "multi32"
    cell2 = np.array(by[key]["expected"]["Y"]["bits"], dtype=UDT).view(NDT)[2]
    big = NDT(1e16 if _DT == "float64" else 16777216.0)
    assert cell2 == big, f"{key}: cell 2 = {cell2!r}, forward fold must give {big!r}"
    assert (NDT(1.0) + NDT(1.0)) + big != big, "fixture would not distinguish fold order"
    print(f"collision order pinned: {key} cell 2 = {cell2!r} (the reversed fold differs)")

    # Tropical signed zero: the source passes through the tropical ⊗ (`0.0 + v`) before the collision fold,
    # so Lean's written cells are +0.0 even where every input there was -0.0.
    zero = [k for k in by if "zeroCollide" in k]
    assert len(zero) == 2, zero  # max-plus and min-plus, in this module's precision
    for k in zero:
        out = np.array(by[k]["expected"]["Out"]["bits"], dtype=UDT).view(NDT)
        assert (out == 0).sum() == 5 and not np.signbit(out[out == 0]).any(), f"{k}: {out!r}"
    print("tropical signed zero pinned: every written zero cell is +0.0 in Lean's output")

    # Inline unary read in a tropical scatter's compute half (`Out[2*i] := maxreduce(sqrt(A[i+1, j]))`): the
    # values are sqrt of the row's two entries folded by the direction, and the out-of-bounds row (cell 4)
    # holds the algebra's zero, NOT `sqrt 0 = 0` (an apply-after-real-pad runtime would write 0 there).
    unary = [k for k in by if "unarySqrt" in k]
    assert len(unary) == 2, unary  # max-plus and min-plus, in this module's precision
    for k in unary:
        out = np.array(by[k]["expected"]["Out"]["bits"], dtype=UDT).view(NDT)
        big = NDT(np.inf) if "_min" in k else NDT(-np.inf)
        want = (0.5, 1.0) if "_min" in k else (1.5, 4.0)  # rows 1, 2 of A: (sqrt .25, sqrt 2.25), (sqrt 16, sqrt 1)
        assert out.shape == (6,), f"{k}: {out.tolist()}"
        assert out[0] == NDT(want[0]) and out[2] == NDT(want[1]), f"{k}: {out.tolist()}"
        assert out[4] == big and out[1] == big and out[3] == big, f"{k}: {out.tolist()}"
    print("tropical unary scatter pinned: sqrt applied per lane, out-of-bounds lane holds the algebra's zero")

    run_fast(mod, by)

    if _DT == "float64":
        # Signed zero: Lean computes reduceId + (-0.0) = +0.0; copy-on-first-write would keep -0.0.
        nz = np.array(by["negZero"]["expected"]["Y"]["bits"], dtype=np.uint64)
        assert nz[1] == 0, f"reduceId + (-0.0) must be +0.0, got bits {nz[1]:#x}"
        # Differentiable through the ordered fold: d sum(Y) / dA = 1 for a one-to-one placement.
        f = by["stride"]
        ins = {n: reconstruct(e) for n, e in f["inputs"].items()}
        g = np.asarray(jax.grad(lambda a: jnp.sum(rt.run_named(f["plan"], {"A": a}, JDT)["Y"]))(ins["A"]))
        assert g.tolist() == [1.0, 1.0, 1.0], g
        print("signed-zero and gradient pins ok")
        g = np.asarray(jax.jit(jax.grad(lambda a: jnp.sum(rt.run_named(f["plan"], {"A": a}, JDT, "fast")["Y"])))(ins["A"]))
        assert g.tolist() == [1.0, 1.0, 1.0], g
        nz = np.asarray(rt.run_named(by["negZero"]["plan"], {n: reconstruct(e) for n, e in by["negZero"]["inputs"].items()},
                                     JDT, "fast")["Y"]).reshape(-1).view(np.uint64)
        assert nz[1] == 0, f"fast: zeros + (-0.0) must be +0.0, got bits {nz[1]:#x}"
        print("fast-mode gradient (jit(grad)) and signed-zero pins ok")


if __name__ == "__main__":
    main()
