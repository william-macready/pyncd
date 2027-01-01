"""Checked max-plus parity, metadata refusals and independent source/gradient pins."""
import argparse
import copy
import importlib.util
import itertools
import json
from pathlib import Path

import jax
import numpy as np

import ctc_reference as ctc
from verifier_checks import require_asserts, require_outputs

require_asserts()


def load(path):
    spec = importlib.util.spec_from_file_location(Path(path).stem, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def native_path_oracle(inputs, nd):
    """Enumerate paths in the native carrier, independently of the plan/runtime."""
    init, trans, emit, allow = (np.asarray(inputs[n], dtype=nd)
                                for n in ("Init", "Trans", "Emit", "Allow"))
    states, = init.shape
    history, width = emit.shape
    assert width == states and trans.shape == allow.shape == (states, states)
    assert np.all(np.isfinite(allow)) and np.all((allow == 0) | (allow == 1)), \
        "finite binary masks are a companion-model precondition"
    assert np.all(np.isfinite(init) | np.isneginf(init))
    assert np.all(np.isfinite(trans)) and np.all(np.isfinite(emit[:-1])), \
        "active transition/emission factors must be finite"
    assert np.all(np.isnan(emit[-1])), "the unused emission row must remain NaN"
    best = np.full((states, history), -np.inf, dtype=nd)
    scored = []
    for t in range(history):
        for path in itertools.product(range(states), repeat=t + 1):
            if any(allow[a, b] == 0 for a, b in zip(path, path[1:])):
                continue
            value = nd(nd(0) + init[path[0]])
            for step, (a, b) in enumerate(zip(path, path[1:])):
                # Each source product starts at zero; the true predicate casts to zero.
                factor = nd(nd(0) + value)
                factor = nd(factor + trans[a, b])
                factor = nd(factor + emit[step, b])
                value = nd(factor + nd(0))
            if value > best[path[-1], t]:
                best[path[-1], t] = value
            if t == history - 1 and np.isfinite(value):
                scored.append((nd(nd(0) + value), path))
    scored.sort(reverse=True)
    score, winner = scored[0]
    margin = nd(score - scored[1][0])
    assert np.isfinite(score) and margin > 0, "AD requires a unique finite active winner"
    assert sum(value == score for value, _ in scored) == 1
    gradients = {n: np.zeros_like(inputs[n], dtype=nd) for n in ("Init", "Trans", "Emit")}
    gradients["Init"][winner[0]] = 1
    for t, (a, b) in enumerate(zip(winner, winner[1:])):
        gradients["Trans"][a, b] += 1
        gradients["Emit"][t, b] += 1
    return {"D": best, "Score": np.asarray(score)}, gradients, {
        "path": winner, "score": float(score), "runner_up_score": float(scored[1][0]),
        "gap": float(margin), "gap_in_output_ulps": float(margin / abs(np.spacing(score))),
        "finite_allowed_paths": len(scored), "unique_finite_active_winner": True}


def verify_gradient_points(precision, logic, runtime, *, modes=(False, True), cases=None):
    import jax.numpy as jnp
    dt = jnp.float64 if precision == 64 else jnp.float32
    nd = np.float64 if precision == 64 else np.float32
    ud = np.uint64 if precision == 64 else np.uint32
    suffix = str(precision)
    base = next(f for f in logic if f["name"] == "viterbi")

    def decode(f):
        return {n: np.asarray(t["bits"], dtype=ud).view(nd).reshape(t["shape"]).copy()
                for n, t in f["inputs" + suffix].items()}

    baseline = decode(base)
    points = {"baseline": baseline, "changed_winner": copy.deepcopy(baseline),
              "state_permuted": decode(next(f for f in logic if f["name"] == "viterbi_permuted")),
              "near_tie_below": copy.deepcopy(baseline),
              "near_tie_above": copy.deepcopy(baseline)}
    points["changed_winner"]["Init"][2] += nd(4)
    delta = nd(2) ** nd(-47 if precision == 64 else -18)
    points["near_tie_below"]["Init"][2] = nd(1) - delta
    points["near_tie_above"]["Init"][2] = nd(1) + delta
    expected = {name: native_path_oracle(xs, nd) for name, xs in points.items()}
    perm = np.asarray([2, 0, 3, 1])

    def transport(xs):
        return {"Init": xs["Init"][perm], "Trans": xs["Trans"][np.ix_(perm, perm)],
                "Emit": xs["Emit"][:, perm]}

    for n, wanted in dict(transport(baseline),
                          Allow=baseline["Allow"][np.ix_(perm, perm)]).items():
        np.testing.assert_array_equal(points["state_permuted"][n], wanted)
    base_grad = expected["baseline"][1]
    transported = transport(base_grad)
    for n, wanted in transported.items():
        assert np.array_equal(expected["state_permuted"][1][n], wanted), \
            f"gradient_transport state_permuted float{precision} oracle {n}"
    assert expected["state_permuted"][2]["path"] == tuple(
        int(np.flatnonzero(perm == s)[0]) for s in expected["baseline"][2]["path"])
    assert expected["state_permuted"][2]["score"] == expected["baseline"][2]["score"]
    assert expected["state_permuted"][2]["gap"] == expected["baseline"][2]["gap"]
    for name in ("changed_winner", "state_permuted", "near_tie_above"):
        assert expected[name][2]["path"] != expected["baseline"][2]["path"]
        assert not np.array_equal(expected[name][1]["Init"], base_grad["Init"])
        assert not np.array_equal(expected[name][1]["Trans"], base_grad["Trans"])
    assert expected["near_tie_below"][2]["path"] == expected["baseline"][2]["path"]
    assert expected["near_tie_above"][2]["path"] == expected["changed_winner"][2]["path"]
    for name in ("near_tie_below", "near_tie_above"):
        assert expected[name][2]["gap_in_output_ulps"] == 8
    report = {"gradient_points": [], "point_forwards": [], "gradients": []}
    for name, xs in points.items():
        report["gradient_points"].append({
            "name": name, "delta": float(delta) if name.startswith("near_tie") else None,
            **expected[name][2], "expected_gradients": {
                n: a.tolist() for n, a in expected[name][1].items()},
            "expected_forward_bits": {n: a.view(ud).tolist() for n, a in expected[name][0].items()},
            "mask_binary_finite": True, "unused_emit_row_nan": True})

    named = base["jax" + suffix]
    for positional in (False, True):
        def forward(params, allow):
            xs = dict(params, Allow=allow)  # Allow is explicit but never differentiated.
            if positional:
                store = runtime.run_plan_positional(
                    base["jaxpos" + suffix],
                    [xs[n] for n, _ in named["required_inputs"]], dtype=dt)
                return {n: store[s] for n, s in named["materialized"]}
            return runtime.run_named(named, xs, dtype=dt)

        grad = jax.grad(lambda params, allow: forward(params, allow)["Score"], argnums=0)
        functions = [(jit, jax.jit(forward) if jit else forward,
                      jax.jit(grad) if jit else grad) for jit in modes]
        for name, xs in points.items():
            if cases is not None and name not in cases:
                continue
            parameters = {n: jnp.asarray(xs[n]) for n in ("Init", "Trans", "Emit")}
            allow = jnp.asarray(xs["Allow"])
            wanted_forward, wanted_grad, _ = expected[name]
            for jit, forward_fn, grad_fn in functions:
                view = f"{'positional' if positional else 'named'} {'jit' if jit else 'eager'}"
                label = f"{name} float{precision} {view}"
                got_forward = forward_fn(parameters, allow)
                require_outputs(got_forward, wanted_forward, f"point_forward {label}")
                for n, wanted in wanted_forward.items():
                    got = np.asarray(got_forward[n])
                    assert got.dtype == wanted.dtype and got.shape == wanted.shape
                    assert np.array_equal(got.view(ud), wanted.view(ud)), \
                        f"point_forward {label} {n}: {got!r} != {wanted!r}"
                got_grad = grad_fn(parameters, allow)
                require_outputs(got_grad, wanted_grad, f"point_gradient {label}")
                for n, wanted in wanted_grad.items():
                    got = np.asarray(got_grad[n])
                    assert got.dtype == wanted.dtype and got.shape == wanted.shape
                    assert np.array_equal(got, wanted), \
                        f"point_gradient {label} {n}: {got!r} != {wanted!r}"
                    if name == "state_permuted":
                        assert np.array_equal(got, transported[n]), \
                            f"gradient_transport {label} {n}: {got!r} != {transported[n]!r}"
                assert np.all(np.asarray(got_grad["Emit"])[-1] == 0), label
                report["point_forwards"].append({
                    "name": name, "jit": jit, "positional": positional,
                    "all_exports_exact": True})
                report["gradients"].append({
                    "name": name, "jit": jit, "positional": positional,
                    "all_parameter_counts_exact": True, "never_read_emit_row_zero": True,
                    "mask_not_differentiated": True,
                    "observed": {n: np.asarray(a).tolist() for n, a in got_grad.items()}})
    return report


def refuse_fast_scan_scatter(runtime, node, store, dtype, name):
    """A scan's step block gets the scatter mode, so "fast" is real-only there as at top level."""
    try:
        runtime._exec_node(node, store, dtype, "fast")
    except ValueError as error:
        assert "real-only" in str(error), (name, str(error))
    else:
        raise AssertionError((name, "fast mode ran a non-real scatter inside a scan"))


def verify(precision, checked_path, logic_path=None):
    jax.config.update("jax_enable_x64", precision == 64)
    import jax.numpy as jnp
    import evalplan_affine_runtime as rt
    dt = jnp.float64 if precision == 64 else jnp.float32
    nd = np.float64 if precision == 64 else np.float32
    ud = np.uint64 if precision == 64 else np.uint32
    suffix = str(precision)
    report = {"precision": precision, "x64": bool(jax.config.x64_enabled),
              "checked": [], "refusals": []}

    def array(t):
        return jnp.asarray(np.asarray(t["bits"], dtype=ud).view(nd).reshape(t["shape"]))

    def entry(a):
        a = np.asarray(a)
        return {"shape": a.shape, "bits": a.reshape(-1).view(ud).tolist()}

    def check(a, expected, label):
        a, b = np.asarray(a), np.asarray(array(expected))
        assert a.dtype == b.dtype and a.shape == b.shape, label
        mask = np.isnan(b)
        assert np.array_equal(np.isnan(a), mask), (label, a, b)
        assert np.array_equal(a.view(ud)[~mask], b.view(ud)[~mask]), (label, a, b)

    def run(f, jit=False, runtime=rt):
        inputs = [array(t) for t in f["store" + suffix]]
        if "scan" + suffix in f:
            fn = lambda xs: runtime._run_scan_node(f["scan" + suffix], xs, dt)
        else:
            fn = lambda xs: runtime.run_assign(f["assign" + suffix], xs, dtype=dt)
        return (jax.jit(fn) if jit else fn)(inputs)

    checked_module = load(checked_path)
    fixtures = checked_module.ADVERSARIAL
    assert len(fixtures) == 53, "20 max-plus/real fixtures, the 19 min-plus ones, then the 6 state-scatter ones (max, min, the max group, the diagonal row, the external-only diagonal, the shift group), then the 4 max-plus CTC ones and the 4 batched ones"
    bool_fixtures = checked_module.BOOLEAN
    assert len(bool_fixtures) == 31, "22 Boolean raw fixtures, then the state-scatter one, then the 4 Boolean CTC ones and the 4 batched ones"
    for f in fixtures + bool_fixtures:
        for jit in (False, True):
            output = run(f, jit)
            if "scan" + suffix in f:
                for a, slot in zip(output, f["scan" + suffix]["dests"], strict=True):
                    check(a, f["expected" + suffix][slot], (f["name"], jit, slot))
            else:
                check(output, f["expected" + suffix], (f["name"], jit))
            report["checked"].append({"name": f["name"], "jit": jit,
                                      "observed": [entry(a) for a in output] if isinstance(output, list)
                                      else entry(output)})

    by = {f["name"]: f for f in fixtures}
    # Scatter into a scan STATE (slice 1b): `Z[3 * p + k, t +1] := maxreduce(...)` is rewritten to a scratch scatter in the state's
    # sort plus a plain commit. The step holds exactly one scatter node, in the state's algebra, whose destination is allocated at
    # the DECLARED extent 6 (the image is 5): the cells no write covers, the interior cell 2 and the TAIL cell 5, hold the sort's
    # `0_K` at every written step. A scratch allocated at its derived extent reads the tail as a plain `0` (all legs agreeing).
    state_cases = ((by["state_scatter_trop_max"], "max_plus", -np.inf), (by["state_scatter_trop_min"], "min_plus", np.inf),
                   ({f["name"]: f for f in bool_fixtures}["state_scatter_bool"], "boolean", 0.0))
    for f, algebra, zero_k in state_cases:
        step_nodes = f["scan" + suffix]["step"]["nodes"]
        scatters = [n for n in step_nodes if n.get("kind") == "scatter"]
        assert len(scatters) == 1 and scatters[0]["algebra"] == algebra and list(scatters[0]["dest_shape"]) == [6], (f["name"], scatters)
        assert sorted(int(v) for v in scatters[0]["dest_flat_index"]) == [0, 1, 3, 4], f["name"]  # cells 2 and 5 are never written
        refuse_fast_scan_scatter(rt, f["scan" + suffix], [array(t) for t in f["store" + suffix]], dt, f["name"])
        for jit in (False, True):
            outs = [np.asarray(a) for a in run(f, jit)]
            states = [a for a in outs if a.shape == (6, 3)]
            assert len(states) == 1, (f["name"], [a.shape for a in outs])
            for o, t in ((2, 1), (2, 2), (5, 1), (5, 2)):
                assert states[0][o, t] == zero_k, (f["name"], jit, o, t, states[0][o, t])
    # SEVERAL WRITERS TO ONE max-plus STATE (slice 2): the multi-axis row `Z[3p + k]` and the strided row `Z[2q + 1]` are rewritten to two
    # scratch scatters (max-plus, destination allocated at the DECLARED extent 6) and ONE `maxreduce` commit. The step holds exactly two scatter
    # nodes; the cells of the images are {0, 1, 3, 4} and {1, 3} (overlap at 1 and 3), and cells 2 and 5 are covered by neither. The state equals an
    # independent numpy model that folds with `max` (a `sum` fold, and a tail padded `0` instead of `-inf`, are rejected).
    g = by["state_scatter_group_max"]
    scatters = [n for n in g["scan" + suffix]["step"]["nodes"] if n.get("kind") == "scatter"]
    assert len(scatters) == 2 and all(n["algebra"] == "max_plus" and list(n["dest_shape"]) == [6] for n in scatters), scatters
    assert [sorted(int(v) for v in n["dest_flat_index"]) for n in scatters] == [[0, 1, 3, 4], [1, 3]], scatters
    gx = np.asarray([0.5, -1, 2, 0, 1, -2], dtype=nd)
    gw = np.asarray([[1, 0.25], [-0.5, 2]], dtype=nd)
    gwt = np.asarray([[0.5, 1.5], [-1, 0.75]], dtype=nd)
    gb = np.asarray([1.5, -0.5], dtype=nd)

    def group_model(fold):
        z = gx.copy()
        zs = [z]
        for _ in range(2):
            e = np.full((2, 2), -np.inf, dtype=nd)
            for p in range(2):
                for f in range(2):
                    e[p, f] = max(nd(gw[f, k] + z[3 * p + k]) for k in range(2))
            new = np.full(6, -np.inf, dtype=nd)
            for p in range(2):
                for k in range(2):
                    new[3 * p + k] = fold(new[3 * p + k], max(nd(gwt[k, f] + e[p, f]) for f in range(2)))
            for q in range(2):
                new[2 * q + 1] = fold(new[2 * q + 1], nd(gb[q] + z[q]))
            z = new
            zs.append(z)
        return np.stack(zs, axis=-1)

    want_group = group_model(lambda a, b: nd(max(a, b)))
    for wrong, fold in (("sum fold", lambda a, b: nd(a + b) if np.isfinite(a) else b),):
        assert not np.array_equal(group_model(fold), want_group), wrong
    assert want_group[5, 1] == -np.inf and want_group[5, 2] == -np.inf, want_group
    for jit in (False, True):
        outs = [np.asarray(a) for a in run(g, jit)]
        states = [a for a in outs if a.shape == (6, 3)]
        assert len(states) == 1, [a.shape for a in outs]
        assert np.array_equal(states[0], want_group), (jit, states[0], want_group)
    # THE REPEATED-AXIS STATE ROW (slice 3) and the EXTERNALLY DRIVEN state scatter (scan-dependence marker), max-plus. `Z[j, j, t +1]` is a
    # diagonal scratch scatter (destination (2, 2), flat cells {0, 3}) plus a commit; the off-diagonal cells are `-inf` from step 1 on. The
    # external-only variant `maxreduce(U[j, t])` must bind `t` PER STEP: a hoisted scratch would `max`-contract it (step 1 diagonal [3, 4] instead of [3, -1]).
    dx = np.asarray([[0.5, -1], [2, 1.5]], dtype=nd)
    dv = np.asarray([1, -0.5], dtype=nd)
    du = np.asarray([[3, 1, 2], [-1, 4, 0]], dtype=nd)

    def diag_model(driven):
        zs = [dx.copy()]
        for step in range(2):
            new = np.full((2, 2), -np.inf, dtype=nd)
            for j in range(2):
                new[j, j] = nd(dv[j] + zs[-1][j, j]) if driven == "state" else du[j, step]
            zs.append(new)
        return np.stack(zs, axis=-1)

    for name, driven in (("state_scatter_diag_max", "state"), ("state_scatter_ext_max", "ext")):
        f = by[name]
        scatters = [n for n in f["scan" + suffix]["step"]["nodes"] if n.get("kind") == "scatter"]
        assert len(scatters) == 1 and scatters[0]["algebra"] == "max_plus" and list(scatters[0]["dest_shape"]) == [2, 2], (name, scatters)
        assert sorted(int(v) for v in scatters[0]["dest_flat_index"]) == [0, 3], (name, scatters)  # the diagonal only
        want = diag_model(driven)
        assert want[0, 1, 1] == -np.inf and want[1, 0, 2] == -np.inf, want
        for jit in (False, True):
            outs = [np.asarray(a) for a in run(f, jit)]
            states = [a for a in outs if a.shape == (2, 2, 3)]
            assert len(states) == 1, (name, [a.shape for a in outs])
            assert np.array_equal(states[0], want), (name, jit, states[0], want)
    # SEVERAL SINGLE-AXIS SHIFTED WRITERS to one max-plus STATE (the group trigger): `Z[q + 1]` over q < 3 and `Z[r + 3]` over r < 3 on o = 6 are two
    # scratch scatters (destination allocated at the DECLARED extent 6, cells {1, 2, 3} and {3, 4, 5}) and ONE `maxreduce` commit; cell 0 is covered by
    # neither (`-inf` from step 1 on) and cell 3 is an overlap. An independent numpy model that folds with `max` (a `sum` fold is rejected).
    sx = np.asarray([0, 1, 2, 3, 4, 5], dtype=nd)
    sm1 = np.asarray([0.5, 2, 0.25], dtype=nd)
    sm2 = np.asarray([10, 20, 5], dtype=nd)

    def shift_model(fold):
        zs = [sx.copy()]
        for _ in range(2):
            z = zs[-1]
            new = np.full(6, -np.inf, dtype=nd)
            for q in range(3):
                new[q + 1] = fold(new[q + 1], nd(sm1[q] + z[q]))
            for r in range(3):
                new[r + 3] = fold(new[r + 3], nd(sm2[r] + z[r]))
            zs.append(new)
        return np.stack(zs, axis=-1)

    want_shift = shift_model(lambda a, b: nd(max(a, b)))
    assert not np.array_equal(shift_model(lambda a, b: nd(a + b) if np.isfinite(a) else b), want_shift), "sum fold"
    assert want_shift[0, 1] == -np.inf and want_shift[0, 2] == -np.inf and want_shift[3, 1] == 10, want_shift
    f = by["state_scatter_shift_group_max"]
    scatters = [n for n in f["scan" + suffix]["step"]["nodes"] if n.get("kind") == "scatter"]
    assert len(scatters) == 2 and all(n["algebra"] == "max_plus" and list(n["dest_shape"]) == [6] for n in scatters), scatters
    assert [sorted(int(v) for v in n["dest_flat_index"]) for n in scatters] == [[1, 2, 3], [3, 4, 5]], scatters
    for jit in (False, True):
        outs = [np.asarray(a) for a in run(f, jit)]
        states = [a for a in outs if a.shape == (6, 3)]
        assert len(states) == 1, [a.shape for a in outs]
        assert np.array_equal(states[0], want_shift), (jit, states[0], want_shift)
    # CTC forward (record sections 42 and 44): the connectionist-temporal-classification recurrence in the max-plus and Boolean semirings, in the trigger form (three
    # single-axis writers to one state: stay, advance, skip; the group trigger) and the k-axis form (`Z[s + k, t +1] := W[s, k] * Et[s, t] * Z[s, t]`; the
    # multi-axis trigger), and BATCHED (`ctc_bshift`, `ctc_bk`: a leading batch axis over two ragged sequences). One loop for all of them: the single-sequence
    # fixtures are a batch of one (`ctc_reference.SINGLE`), so the model, the oracle and the readout are the same code on one or two sequences. The state is the
    # PRE-emission forward variable. Every state equals an independent numpy loop model built from `ctc_reference.py`'s data (bit for bit, eager and jit), the readout
    # `(+)_{o, t} Fm[o] (x) Gt[t] (x) Z[o, t] (x) Et[o, t]` of each sequence equals the textbook alpha of `ctc_reference.py`, and in the `_trap` instances (the
    # best path, or the only one, uses a skip the mask forbids) the model that allows every skip reads a different value, so a missing mask cannot pass.
    ctc_sets = {"ctc_": (ctc.SINGLE, ctc.TRAP_SCORES[None], ctc.MAIN_ALLOW[None], ctc.TRAP_ALLOW[None]),
                "ctc_b": (ctc.BATCH, ctc.BATCH_TRAP_SCORES, ctc.BATCH_ALLOW, ctc.BATCH_TRAP_ALLOW)}

    def ctc_model(form, kind, bt, b, tab, wrong=None):
        """numpy loop model of sequence b's CTC state, rows x T (T - 1 steps) (`kind` max: (+) = max, (x) = +, 0_K = -inf; Boolean: (+) = max, (x) = product, 0_K = 0)."""
        trop = kind == "max"
        S_ = bt.S
        zero = nd(-np.inf if trop else 0)
        times = (lambda a, b: nd(a + b)) if trop else (lambda a, b: nd(a * b))
        skm = list(bt.skip_mask()[b])
        if wrong == "all-skips":
            skm = [1] * len(skm)
        if wrong == "no-skips":
            skm = [0] * len(skm)
        skm = [nd(0 if v else -np.inf) if trop else nd(v) for v in skm]
        one = nd(0 if trop else 1)
        rows = S_ if form == "shift" else S_ + 2
        z = np.full(rows, zero, dtype=nd)
        z[:2] = one
        zs = [z]
        for t in range(bt.T - 1):
            new = np.full(rows, zero, dtype=nd)
            for src in range(S_):
                v = times(nd(tab[src, t]), z[src])
                new[src] = max(new[src], v)
                if src + 1 < rows and (form == "k" or src < S_ - 1):
                    new[src + 1] = max(new[src + 1], v)
                if src < S_ - 2:
                    new[src + 2] = max(new[src + 2], times(skm[src], v))
            z = new
            zs.append(z)
        return np.stack(zs, axis=-1)

    def ctc_read(states, kind, bt, b, tab):
        times = (lambda a, b: a + b) if kind == "max" else (lambda a, b: a * b)
        fm, gt = bt.fm()[b], bt.gt()[b]
        return max(float(times(states[o, t], nd(tab[o, t]))) for o in range(bt.S) for t in range(bt.T) if fm[o] and gt[t])

    bool_by = {f["name"]: f for f in bool_fixtures}
    for prefix, (bt, trap_scores, allow, trap_allow) in ctc_sets.items():
        tables = {"max": bt.table(np.log(bt.P)), "max_trap": bt.table(trap_scores),
                  "bool": bt.table(allow.astype(float)), "bool_trap": bt.table(trap_allow.astype(float))}
        oracle = {"max": [bt.inst(b).alpha_max() for b in range(bt.B)],
                  "max_trap": [bt.inst(b).alpha_score(trap_scores[b][:, :bt.lengths[b]]) for b in range(bt.B)],
                  "bool": [float(bt.inst(b).alpha_bool(allow[b][:, :bt.lengths[b]])) for b in range(bt.B)],
                  "bool_trap": [float(bt.inst(b).alpha_bool(trap_allow[b][:, :bt.lengths[b]])) for b in range(bt.B)]}
        batch_shape = [bt.B] if prefix == "ctc_b" else []
        for form in ("shift", "k"):
            for case in ("max", "max_trap", "bool", "bool_trap"):
                kind = case.split("_")[0]
                f = (by if kind == "max" else bool_by)[f"{prefix}{form}_{case}"]
                algebra = "max_plus" if kind == "max" else "boolean"
                rows = bt.S if form == "shift" else bt.S + 2
                cells = [list(range(1, bt.S)), list(range(2, bt.S))] if form == "shift" else [sorted(s + k for s in range(bt.S) for k in range(3))]
                flats = [sorted(q * rows + c for q in range(bt.B) for c in cs) for cs in cells]
                scatters = [n for n in f["scan" + suffix]["step"]["nodes"] if n.get("kind") == "scatter"]
                assert len(scatters) == len(flats) and all(n["algebra"] == algebra and list(n["dest_shape"]) == batch_shape + [rows] for n in scatters), (f["name"], scatters)
                assert sorted(sorted(int(v) for v in n["dest_flat_index"]) for n in scatters) == sorted(flats), f["name"]
                wants = [ctc_model(form, kind, bt, b, tables[case][b]) for b in range(bt.B)]
                want = np.stack(wants) if batch_shape else wants[0]
                for jit in (False, True):
                    outs = [np.asarray(a) for a in run(f, jit)]
                    states = [a for a in outs if a.shape == tuple(batch_shape) + (rows, bt.T)]
                    assert len(states) == 1, (f["name"], [a.shape for a in outs])
                    assert np.array_equal(states[0], want), (f["name"], jit, states[0], want)
                    for b in range(bt.B):
                        got = ctc_read(states[0][b] if batch_shape else states[0], kind, bt, b, tables[case][b])
                        assert abs(got - oracle[case][b]) < 1e-5, (f["name"], jit, b, got, oracle[case][b])
                if case.endswith("trap"):
                    # sequence 0 wins only through a FORBIDDEN skip (the all-skips model reads another value there), every sequence needs its ALLOWED skips (the no-skips
                    # model reads another value on each): a mask that allows too much is caught on sequence 0, one that forbids too much on every sequence
                    reads = {w: [ctc_read(ctc_model(form, kind, bt, b, tables[case][b], w), kind, bt, b, tables[case][b]) for b in range(bt.B)] for w in ("all-skips", "no-skips")}
                    assert abs(reads["all-skips"][0] - oracle[case][0]) > 0.5, (f["name"], "the forbidden skip is not the winning path", reads, oracle[case])
                    gaps_ns = [abs(reads["no-skips"][b] - oracle[case][b]) > 0.5 for b in range(bt.B)]
                    if kind == "max":
                        assert all(gaps_ns), (f["name"], "an allowed skip is not required", reads, oracle[case])
                    elif bt.B > 1:  # Boolean: sequence 0 is unreachable with or without the skips, only a sequence whose path needs an allowed skip tells
                        assert any(gaps_ns), (f["name"], "no allowed skip is required", reads, oracle[case])
    hoisted = diag_model("ext").copy()
    hoisted[0, 0, 1] = du[0].max()
    hoisted[1, 1, 1] = du[1].max()
    assert not np.array_equal(hoisted, diag_model("ext")), "hoisting `t` would be a visibly different value"
    # One check per direction. The min-plus hole starts at `+inf` (`pos_inf`), and the opposite infinity of the
    # false cast and a source infinity is NaN.
    for hole, opposing, is_inf in (("scan_context_holes", "false_source_opposing_infinity", np.isneginf),
                                   ("scan_context_holes_min", "false_source_opposing_infinity_min", np.isposinf)):
        holes = np.asarray(run(by[hole])[0])
        assert is_inf(holes[1, 0]) and np.array_equal(
            holes[:, 1:], np.asarray([[7, 13, 19], [11, 17, 23]], dtype=nd)), (hole, holes)
        assert np.isnan(np.asarray(run(by[opposing]))[0]), opposing

    # Every tropical term must reach the fold: B wins at 0, A at 2 and 4, C at 3, NaN in a non-last term at 5.
    # The min-plus twin runs the negated data: the same terms win and `-inf` becomes `+inf`.
    for name, wanted in (("max_multi_term_winners", [2, -np.inf, 5, 7, 9, np.nan]),
                         ("min_multi_term_winners", [-2, np.inf, -5, -7, -9, np.nan])):
        multi = by[name]
        assert len(multi["assign" + suffix]["terms"]) == 3, name + " must render three terms"
        for jit in (False, True):
            got = np.asarray(run(multi, jit))
            assert np.array_equal(got, np.asarray(wanted, dtype=nd), equal_nan=True), (name, jit, got)

    # Iverson factors on the UNSTACKED include-table path (non-scan real / max-plus nodes and a scan BASE
    # block), against independent numpy loops. Every excluded cell holds a finite value larger than the
    # surviving ones, so an ignored guard (or a wrong annihilator) changes the result.
    # The min-plus twins use negated data, so every excluded cell holds a finite value SMALLER than the
    # surviving ones: an ignored guard changes the result in that direction too.
    su = np.asarray([.5, 1, -2], dtype=nd)

    def iverson_wants(label, pick, ivx, sx):
        """Independent numpy loops (`pick` = `max` or `min`): the guarded row fold, and the scan whose base block
        is the guarded fold and whose steps add `su`. Each must differ from the unguarded fold."""
        node = np.asarray([pick(ivx[i, j] for j in range(3) if i <= j) for i in range(3)], dtype=nd)
        assert not np.array_equal(node, np.asarray([pick(row) for row in ivx], dtype=nd)), label
        scan = np.zeros((3, 4), dtype=nd)
        scan[:, 0] = [pick(sx[j, k] for k in range(3) if k <= j) for j in range(3)]
        for step in range(1, 4):
            scan[:, step] = scan[:, step - 1] + su
        assert not np.array_equal(scan[:, 0], np.asarray([pick(row) for row in sx], dtype=nd)), label
        return node, scan

    ivx = np.asarray([[1, 2, 3], [100, 4.5, 5.25], [90, 80.5, 6]], dtype=nd)
    sx = np.asarray([[1, 50, 60], [2, 3, 70], [4, 5, 6]], dtype=nd)
    want_max, want_scan = iverson_wants("max", max, ivx, sx)
    want_min, want_min_scan = iverson_wants("min", min, -ivx, -sx)
    want_sum = np.asarray([sum((ivx[i, j] for j in range(3) if i <= j), nd(0)) for i in range(3)], dtype=nd)
    assert not np.array_equal(want_sum, ivx.sum(axis=1))
    # REAL-algebra scan base block: `D[j, 0] := sum_k X[j,k] · [k <= j]`, then `D[j, t+1] := D[j, t] · U[j]`.
    ru = np.asarray([.5, 2, -1], dtype=nd)
    want_real_scan = np.zeros((3, 4), dtype=nd)
    want_real_scan[:, 0] = [sum((sx[j, k] for k in range(3) if k <= j), nd(0)) for j in range(3)]
    for step in range(1, 4):
        want_real_scan[:, step] = want_real_scan[:, step - 1] * ru
    assert not np.array_equal(want_real_scan[:, 0], sx.sum(axis=1))
    for jit in (False, True):
        for name, want in (("iv_maxplus_node", want_max), ("iv_real_node", want_sum)):
            got = np.asarray(run(by[name], jit))
            assert got.dtype == nd and np.array_equal(got, want), (name, jit, got, want)
        got = np.asarray(run(by["iv_maxplus_scan_base"], jit)[0])
        assert got.dtype == nd and np.array_equal(got, want_scan), ("iv_maxplus_scan_base", jit, got, want_scan)
        got = np.asarray(run(by["iv_real_scan_base"], jit)[0])
        assert got.dtype == nd and np.array_equal(got, want_real_scan), ("iv_real_scan_base", jit, got, want_real_scan)

    for jit in (False, True):
        got = np.asarray(run(by["iv_minplus_node"], jit))
        assert got.dtype == nd and np.array_equal(got, want_min), ("iv_minplus_node", jit, got, want_min)
        got = np.asarray(run(by["iv_minplus_scan_base"], jit)[0])
        assert got.dtype == nd and np.array_equal(got, want_min_scan), (
            "iv_minplus_scan_base", jit, got, want_min_scan)

    # Validate metadata even for empty domains: no silently ignored invalid tags.
    # Each tropical direction gets the same metadata rules: `("", max-plus template)` and `("min_", min-plus
    # template)`. Every refusal is pinned to its message (`unknown_reason` below).
    cases = []
    f = copy.deepcopy(by["bool_to_tropical_true"])
    f["assign" + suffix].update(algebra="no_such_algebra")
    cases.append(("unknown_algebra", f))
    for prefix, template in (("", "bool_to_tropical_true"), ("min_", "bool_to_tropical_min_true")):
        for name, changes in [
            ("unknown_semantics", {"semantics": "future"}),
            ("missing_semantics", {"semantics": None}),
        ]:
            f = copy.deepcopy(by[template])
            f["assign" + suffix].update(changes)
            cases.append((prefix + name, f))
        for name, changes in [
            ("missing_cast", {"bool_to_tropical": None}),
            ("non_bool_cast", {"bool_to_tropical": 1}),
            ("real_to_bool", {"real_to_bool": True}),
        ]:
            f = copy.deepcopy(by[template])
            f["assign" + suffix]["terms"][0]["factors"][0].update(changes)
            cases.append((prefix + name, f))
    for name, changes in [
        ("unknown_init", {"state_init": ["no_such_init"]}),
        ("init_count", {"state_init": []}),
        ("unknown_scan_semantics", {"semantics": "future"}),
    ]:
        f = copy.deepcopy(by["scan_context_holes"])
        f["scan" + suffix].update(changes)
        cases.append((name, f))
    # Hole in the scan-level checks: an empty step range must still validate the step block.
    f = copy.deepcopy(by["scan_context_zero"])
    f["scan" + suffix]["step"]["nodes"][0]["algebra"] = "no_such_algebra"
    cases.append(("empty_step_unknown_algebra", f))
    # Accept-neighbour: the same empty-range record with an unmodified step block is admitted, in both directions.
    for prefix, fixture in (("", "scan_context_zero"), ("min_", "scan_context_zero_min")):
        f = copy.deepcopy(by[fixture])
        scan = f["scan" + suffix]
        assert scan["step_count"] == 0 and scan["state_shapes"] == [[2, 1]], fixture
        assert all(w["index"] == [] for w in scan["step_writes"]), fixture
        assert all(t["iteration_shape"][0] == 0 and fac["safe_index"] == [] and fac["mask"] == []
                   for n in scan["step"]["nodes"] for t in n["terms"] for fac in t["factors"]), fixture
        for jit in (False, True):
            out = run(f, jit)
            assert len(out) == 1, (fixture, jit)
            assert np.array_equal(np.asarray(out[0]), np.asarray([[3], [-np.inf if not prefix else np.inf]], dtype=nd)), (fixture, jit, out)
        f["scan" + suffix]["step"]["nodes"][0]["terms"][0]["factors"][0]["bool_to_tropical"] = None
        cases.append(("empty_step_" + prefix + "bad_factor_metadata", f))
    # A max-plus scan whose states all start at 0 is legal (the Lean emitter writes `state_init` only
    # when some state is `.negInf`): omitting it must equal declaring every state "zero", never refuse.
    explicit = copy.deepcopy(by["scan_context_holes"])
    explicit["scan" + suffix]["state_init"] = ["zero"] * len(explicit["scan" + suffix]["state_shapes"])
    omitted = copy.deepcopy(explicit)
    del omitted["scan" + suffix]["state_init"], omitted["scan" + suffix]["semantics"]
    for jit in (False, True):
        a, b = run(explicit, jit), run(omitted, jit)
        assert len(a) == len(b) and all(np.array_equal(np.asarray(x), np.asarray(y), equal_nan=True)
                                        for x, y in zip(a, b)), ("omitted state_init must mean zero", jit)
    # Min-plus only: the cross-algebra semantics pairs, a semantics tag without an algebra, and the `pos_inf` spellings.
    min_t = "bool_to_tropical_min_true"
    f = copy.deepcopy(by[min_t])
    f["assign" + suffix].update(semantics="ordered_max_plus_v1")
    cases.append(("min_plus_with_max_semantics", f))
    f = copy.deepcopy(by["bool_to_tropical_true"])  # a max-plus node must not accept min-plus semantics
    f["assign" + suffix].update(semantics="ordered_min_plus_v1")
    cases.append(("max_plus_with_min_semantics", f))
    f = copy.deepcopy(by[min_t])
    f["assign" + suffix].pop("algebra")
    cases.append(("min_semantics_without_algebra", f))
    for name, init in [("init_inf_spelling", ["inf"]), ("init_wrong_case", ["Pos_Inf"]), ("init_not_a_string", [None])]:
        f = copy.deepcopy(by["scan_context_holes_min"])
        f["scan" + suffix].update(state_init=init)
        cases.append((name, f))
    # Accept-neighbours of the re-pointed `unknown_init`: `pos_inf` / `neg_inf` / `zero` are admitted and each
    # starts the hole at ITS identity (a two-way map would start the `pos_inf` state at `-inf`).
    for init, is_inf in (("pos_inf", np.isposinf), ("neg_inf", np.isneginf)):
        for fixture in ("scan_context_holes", "scan_context_holes_min"):
            f = copy.deepcopy(by[fixture])
            f["scan" + suffix].update(state_init=[init])
            for jit in (False, True):
                swapped = np.asarray(run(f, jit)[0])
                assert is_inf(swapped[1, 0]), (fixture, init, jit, swapped)
    f = copy.deepcopy(by["scan_context_holes_min"])
    f["scan" + suffix].update(state_init=["zero"])
    for jit in (False, True):
        assert np.asarray(run(f, jit)[0])[1, 0].view(ud) == ud(0), ("zero init", jit)
    unknown_reason = {name: "unknown algebra" for name in ("unknown_algebra", "empty_step_unknown_algebra")}
    unknown_reason.update({name: "invalid state_init" for name in (
        "unknown_init", "init_count", "init_inf_spelling", "init_wrong_case", "init_not_a_string")})
    unknown_reason.update({name: "min-plus requires ordered_min_plus_v1" for name in (
        "min_unknown_semantics", "min_missing_semantics", "min_plus_with_max_semantics")})
    unknown_reason.update({name: "max-plus requires ordered_max_plus_v1" for name in (
        "unknown_semantics", "missing_semantics", "max_plus_with_min_semantics")})
    unknown_reason.update({name: "explicit cast metadata" for name in (
        "missing_cast", "non_bool_cast", "min_missing_cast", "min_non_bool_cast",
        "empty_step_bad_factor_metadata", "empty_step_min_bad_factor_metadata")})
    unknown_reason.update({name: "real_to_bool is not supported" for name in ("real_to_bool", "min_real_to_bool")})
    unknown_reason.update({"unknown_scan_semantics": "state_init requires ordered_scan_v1",
                           "min_semantics_without_algebra": "legacy metadata-free"})
    assert set(unknown_reason) == {name for name, _ in cases}, ("refusal cases without a pinned message",
                                                                set(unknown_reason) ^ {name for name, _ in cases})
    for name, f in cases:
        for jit in (False, True):
            try:
                run(f, jit)
            except ValueError as error:
                # (A refusal pinned to a message cannot keep passing for the wrong reason.)
                assert unknown_reason[name] in str(error), (name, jit, str(error))
                report["refusals"].append({"name": name, "jit": jit, "error": str(error)})
            else:
                raise AssertionError(("metadata silently admitted", name, jit))

    # --- Boolean (`ordered_boolean_v1`) raw fixtures: Lean-pinned above; each independent pin below
    # names the wrong implementation it kills. Values are NOT normalised to {0, 1} (mirrors Lean).
    bby = {f["name"]: f for f in bool_fixtures}
    z = nd(0)

    def values(name, jit):
        return np.asarray(run(bby[name], jit))

    def negative_zero(x):
        return bool(np.signbit(x)) and x == 0

    for jit in (False, True):
        # min keeps the FIRST operand on a tie; max keeps the SECOND (jnp.minimum/maximum differ).
        tie = values("bool_min_tie_order", jit)
        assert not negative_zero(tie[0]) and negative_zero(tie[1]), ("bool_min_tie_order", jit, tie)
        for name in ("bool_max_tie_reduction", "bool_max_tie_terms"):
            tie = values(name, jit)
            assert negative_zero(tie[0]) and tie[1] == 0 and not np.signbit(tie[1]), (name, jit, tie)
        # min is not `*`: 0.5,0.5 -> 0.5 (product .25); 2,2 -> 1 (product 4); 2,.5 -> .5.
        assert np.array_equal(values("bool_min_not_product", jit), np.asarray([.5, 1, 0, .5], dtype=nd))
        # max is not `+` at the reduction or the term fold (sums would be 2/.75).
        assert np.array_equal(values("bool_max_not_sum", jit), np.asarray([1, .5], dtype=nd))
        # NaN spreads through either operand of min and through max (NaN beats 2.0 and 0.5).
        assert np.all(np.isnan(values("bool_nan_factor_fold", jit)))
        got = values("bool_nan_reduction", jit)
        assert np.isnan(got[0]) and np.isnan(got[1]) and got[2] == 1, ("bool_nan_reduction", jit, got)
        # Iverson factor: included cells take min(x, 1), excluded cells min(x, 0).
        assert np.array_equal(values("bool_iverson_base", jit),
                              np.asarray([[.5, 1, 0], [0, .25, 1], [0, 0, .5]], dtype=nd))
        assert np.array_equal(values("bool_iverson_reduction", jit), np.asarray([.2, .3, .7], dtype=nd))
        # Step-dependent include tables: `[j <= l]` grows (monotone toy), `[l <= j]` shrinks.
        grows = np.asarray(run(bby["bool_scan_step_iverson"], jit)[0])
        assert np.array_equal(grows, np.asarray([[1, 1, 1, 1], [.5, 0, 0, 0], [1, 0, 0, 0]], dtype=nd)), grows
        shrinks = np.asarray(run(bby["bool_scan_step_iverson_ge"], jit)[0])
        assert np.array_equal(shrinks, np.asarray([[1, 1, 0, 0], [.5, .5, .5, 0], [1, 1, 1, 1]], dtype=nd)), shrinks
        # A unary read pads with real 0 THEN applies the function (sqrt(0) = 0 but exp(0) = 1), and
        # sqrt(-0) = -0 survives the folds.
        root = values("bool_unary_sqrt_oob", jit)
        assert root[0] == nd(.5) and negative_zero(root[1]) and np.all(root[2:] == 0), ("sqrt", jit, root)
        assert np.array_equal(values("bool_unary_exp_oob", jit), np.asarray([1, 0, 1, 1], dtype=nd))
        # A real destination reading a Boolean source copies it: no hidden cast (0.5, -3, 2 stay).
        assert np.array_equal(values("real_dest_reads_bool_source", jit), np.asarray([.5, -3, 2, .25], dtype=nd))
        assert "algebra" not in bby["real_dest_reads_bool_source"]["assign" + suffix]
        # Absent reads and seeds: a bare out-of-bounds read makes the point the reduction identity (not an
        # error), empty factor product 1, empty reduction 0.
        assert np.array_equal(values("bool_bare_oob", jit), np.asarray([1, 0, 0], dtype=nd))
        # `Y[i] := A[i] · B[i+1]` with the last `A` entry -0: the out-of-bounds read of `B[3]` discards the
        # point, so the result is the identity +0. Padding the read with 0 instead gives min(-0, +0) = -0 and
        # max(+0 seed, -0) = -0: the sign of zero tells the two apart with finite data.
        negzero = values("bool_bare_oob_negzero", jit)
        assert np.array_equal(negzero, np.asarray([.25, .5, 0], dtype=nd)) and not np.signbit(negzero[2]), (
            "bool_bare_oob_negzero", jit, negzero)
        assert float(values("bool_empty_factors", jit)) == 1
        assert float(values("bool_zero_reduction", jit)) == 0
        # A real read is cast by truth, from its bits: XLA's float comparison would call a subnormal zero.
        # The Boolean factor beside it keeps 0.5 and 0.25. The binary64 subnormal is 0 in binary32.
        cast = values("bool_real_cast", jit)
        assert np.array_equal(cast, np.asarray([0, 0, 1, int(precision == 64), 1, .5, .25, 1, 1], dtype=nd)), (
            "bool_real_cast", jit, cast)
        assert np.array_equal(values("bool_real_cast_oob", jit), np.asarray([0, 1, 0], dtype=nd))
        reach = np.asarray(run(bby["bool_scan_real_cast"], jit)[0])
        assert np.array_equal(reach, np.asarray([[1, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0]], dtype=nd)), reach
        # `_ordered_min` scalar contract (Lean `minNaN`): first operand on a signed-zero tie, NaN spreads.
        a = jnp.asarray([0., -0., np.nan, 2., np.nan], dtype=dt)
        b = jnp.asarray([-0., 0., 3., np.nan, np.nan], dtype=dt)
        minimum = np.asarray((jax.jit(rt._ordered_min) if jit else rt._ordered_min)(a, b))
        assert not np.signbit(minimum[0]) and np.signbit(minimum[1]) and np.all(np.isnan(minimum[2:]))

    def bool_node(name):
        return bby[name]["assign" + suffix]

    def iverson_factor(node):
        return next(f for t in node["terms"] for f in t["factors"] if f.get("tag") == "iverson")

    def read_factor(node):
        return next(f for t in node["terms"] for f in t["factors"] if f.get("tag") == "read")

    bool_cases = []

    def refusal(name, template, mutate, scan=False):
        f = copy.deepcopy(bby[template] if template in bby else by[template])
        mutate(f["scan" + suffix] if scan else f["assign" + suffix])
        bool_cases.append((name, f))

    t = "bool_iverson_base"  # a valid Boolean record: one tagged read plus one Iverson factor
    refusal("bool_unknown_semantics", t, lambda n: n.update(semantics="future"))
    refusal("bool_missing_semantics", t, lambda n: n.pop("semantics"))
    refusal("bool_max_plus_semantics", t, lambda n: n.update(semantics="ordered_max_plus_v1"))
    refusal("bool_min_plus_semantics", t, lambda n: n.update(semantics="ordered_min_plus_v1"))
    refusal("semantics_without_algebra", t, lambda n: n.pop("algebra"))
    refusal("bool_real_to_bool_not_bool", t, lambda n: read_factor(n).update(real_to_bool=1))
    refusal("bool_real_to_bool_missing", t, lambda n: read_factor(n).pop("real_to_bool"))
    # a cast and an inline unary on one read: the unary would win and the cast would be dropped
    refusal("bool_real_to_bool_unary", t, lambda n: read_factor(n).update(real_to_bool=True, unary="exp"))
    # the tropical counterpart; the unmodified record, an uncast unary read, is pinned by value below
    for direction in ("max", "min"):
        refusal(f"{direction}_bool_to_tropical_unary", direction + "_reciprocal_partial_oob",
                lambda n: read_factor(n).update(bool_to_tropical=True))
    refusal("bool_bool_to_tropical_key", t, lambda n: read_factor(n).update(bool_to_tropical=False))
    refusal("bool_missing_tag", t, lambda n: read_factor(n).pop("tag"))
    refusal("bool_unknown_tag", t, lambda n: read_factor(n).update(tag="future"))
    refusal("bool_include_short", t, lambda n: iverson_factor(n)["include"].pop())
    refusal("bool_include_long", t, lambda n: iverson_factor(n)["include"].append(1))
    refusal("bool_include_entry_2", t, lambda n: iverson_factor(n)["include"].__setitem__(0, 2))
    refusal("bool_include_entry_true", t, lambda n: iverson_factor(n)["include"].__setitem__(0, True))
    refusal("bool_read_with_include", t, lambda n: read_factor(n).update(include=[1]))
    # (The Iverson lift removed the former refusals `iverson_in_real_node` / `iverson_in_max_plus_node`:
    # real and max-plus nodes now admit Iverson factors; their values are pinned by the nonlin differential.)
    # Scan-level: an empty step range must still validate the Boolean step block's include table.
    s = "bool_scan_step_iverson"
    refusal("bool_scan_empty_step_bad_include", "bool_scan_zero", lambda n: next(
        f for nd_ in n["step"]["nodes"] for tm in nd_["terms"] for f in tm["factors"]
        if f.get("tag") == "iverson")["include"].append(1), scan=True)
    refusal("bool_scan_empty_step_include_entry_2", "bool_scan_zero", lambda n: next(
        f for nd_ in n["step"]["nodes"] for tm in nd_["terms"] for f in tm["factors"]
        if f.get("tag") == "iverson")["include"].append(2), scan=True)
    # Accept-neighbour: the same empty-range record with an unmodified step block is admitted.
    f = copy.deepcopy(bby["bool_scan_zero"])
    scan = f["scan" + suffix]
    assert scan["step_count"] == 0 and all(w["index"] == [] for w in scan["step_writes"])
    assert all(fac["include"] == [] if fac.get("tag") == "iverson" else
               fac["safe_index"] == [] and fac["mask"] == []
               for n in scan["step"]["nodes"] for t in n["terms"] for fac in t["factors"])
    for jit in (False, True):
        out = run(f, jit)
        assert len(out) == 1 and np.array_equal(np.asarray(out[0]), np.asarray([[1], [.5], [1]], dtype=nd)), ("bool_scan_zero", jit, out)
    bool_reason = {name: "ordered_boolean_v1 semantics" for name in (
        "bool_unknown_semantics", "bool_missing_semantics", "bool_max_plus_semantics", "bool_min_plus_semantics")}
    bool_reason.update({name: "boolean read requires" for name in (
        "bool_real_to_bool_not_bool", "bool_real_to_bool_missing", "bool_real_to_bool_unary",
        "bool_bool_to_tropical_key", "bool_missing_tag")})
    bool_reason.update({name: "include must be one 0/1 entry" for name in (
        "bool_include_short", "bool_include_long", "bool_include_entry_2", "bool_include_entry_true",
        "bool_scan_empty_step_bad_include", "bool_scan_empty_step_include_entry_2")})
    bool_reason.update({"semantics_without_algebra": "legacy metadata-free", "bool_unknown_tag": "unknown factor tag",
                        "bool_read_with_include": "only valid on an iverson factor"})
    bool_reason.update({name: "tropical read with a unary" for name in (
        "max_bool_to_tropical_unary", "min_bool_to_tropical_unary")})
    assert set(bool_reason) == {name for name, _ in bool_cases}
    # A Boolean scan record carries no `state_init`/`semantics`: zero init, never refused.
    assert "state_init" not in bby[s]["scan" + suffix] and "semantics" not in bby[s]["scan" + suffix]
    for name, f in bool_cases:
        for jit in (False, True):
            try:
                run(f, jit)
            except ValueError as error:
                # The refusal must be for the changed field, not an accident of another check.
                assert bool_reason[name] in str(error), (name, jit, str(error))
                report["refusals"].append({"name": name, "jit": jit, "error": str(error)})
            else:
                raise AssertionError(("Boolean metadata silently admitted", name, jit))

    for jit in (False, True):
        for direction, is_inf in (("max", np.isneginf), ("min", np.isposinf)):
            assert float(run(by[direction + "_factor_order_cancellation"], jit)) == 1, \
                direction + "_factor_order_cancellation: ordered [+2^54,-2^54,1] must retain one"
            reciprocal = np.asarray(run(by[direction + "_reciprocal_partial_oob"], jit))
            assert reciprocal[0] == nd(.5) and np.all(is_inf(reciprocal[1:])), \
                (direction + "_reciprocal_partial_oob", jit, reciprocal)
        # Mixed scans: every state's hole cell starts at ITS init's identity (`0` / `-inf` / `+inf`).
        for fixture, inits in (("scan_mixed_init_holes", ["neg_inf", "zero"]),
                               ("scan_mixed_init_holes_min", ["pos_inf", "zero"]),
                               ("scan_mixed_init_holes_maxmin", ["neg_inf", "pos_inf", "zero"])):
            mixed = by[fixture]
            node = mixed["scan" + suffix]
            assert len(node["dests"]) == len(inits) and sorted(node["state_init"]) == inits
            for history, init in zip(run(mixed, jit), node["state_init"], strict=True):
                history = np.asarray(history)
                assert history[0, 0] == nd(3) and np.array_equal(
                    history[:, 1:], np.asarray([[7, 13, 19], [11, 17, 23]], dtype=nd)), \
                    (fixture + "_history", jit, init, history)
                assert {"neg_inf": np.isneginf, "pos_inf": np.isposinf,
                        "zero": lambda h: h.view(ud) == ud(0)}[init](history[1, 0]), \
                    (fixture + "_base", jit, init, history)

    # Ordered scalar contracts, including the zero-seed JVP regression.
    a = jnp.asarray([0., -0., np.nan, 2., np.nan], dtype=dt)
    b = jnp.asarray([-0., 0., 3., np.nan, np.nan], dtype=dt)
    for jit in (False, True):
        maximum = (jax.jit(rt._ordered_max) if jit else rt._ordered_max)(a, b)
        assert np.signbit(np.asarray(maximum)[0]) and not np.signbit(np.asarray(maximum)[1]), \
            "native_max_zero_tie: ordered max must choose the right signed zero"
        assert np.all(np.isnan(np.asarray(maximum)[2:]))
        for x, y, negative in [(0., -0., False), (-0., 0., False), (-0., -0., True)]:
            fn = jax.jit(rt._ordered_add) if jit else rt._ordered_add
            assert bool(np.signbit(np.asarray(fn(dt(x), dt(y))))) == negative
        grad = jax.grad(lambda x: rt._ordered_add(dt(0), x))
        assert float((jax.jit(grad) if jit else grad)(dt(0))) == 1, \
            "ordered_add_jvp_init: a winning zero Init must retain derivative one"

    # --- Min-plus gradients: `jax.grad` through the emitted min-plus statements/scan. The independent expectation
    # is the FIRST-minimum rule (`_ordered_min` keeps its first operand on a tie; the `+inf` seed loses to
    # nothing, so an all-`+inf` coordinate sends the gradient nowhere). Every gradient must be finite (no NaN
    # from `where` / `+inf`), also with a `+inf` cell inside the differentiated loss.
    report["min_gradients"] = []

    def min_gradient(label, f, loss, wanted):
        xs = [array(t) for t in f["store" + suffix]]
        for jit in (False, True):
            grad = jax.grad(loss)
            got = (jax.jit(grad) if jit else grad)(xs)
            assert len(got) == len(wanted)
            for slot, (g, w) in enumerate(zip(got, wanted)):
                g = np.asarray(g)
                assert g.dtype == nd and np.all(np.isfinite(g)), (label, jit, slot, g)
                assert np.array_equal(g, np.asarray(w, dtype=nd)), (label, jit, slot, g, w)
            report["min_gradients"].append({"name": label, "jit": jit, "gradients": [np.asarray(g).tolist() for g in got]})

    multi = by["min_multi_term_winners"]
    node = multi["assign" + suffix]
    # Winners (values -2, +inf, -5, -7, -9, NaN): B at 0, nobody at 1 (the +inf seed keeps ties), A at 2 and 4, C at 3.
    min_gradient("min_multi_term_winners_grad", multi,
                 lambda xs: rt.run_assign(node, xs, dtype=dt)[:5].sum(),
                 [[0, 0, 1, 0, 1, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0]])
    # Tie at coordinate 0 (A = B = -2): the FIRST term in fold order takes the whole gradient.
    tied = copy.deepcopy(multi)
    tied["store" + suffix][0] = entry(np.asarray([-2, np.inf, -5, np.inf, -9, -1], dtype=nd))
    min_gradient("min_multi_term_tie_grad", tied,
                 lambda xs: rt.run_assign(node, xs, dtype=dt)[:5].sum(),
                 [[1, 0, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0]])
    # (The signed-zero tie of the min fold is NOT observable in a min-plus value: every factor product starts at
    # `+0` and `+0 + -0 = +0`, so the tie order is pinned by the gradient above and by the Boolean fixtures.)
    scan = by["iv_minplus_scan_base"]
    scan_node = scan["scan" + suffix]
    # D[j,0] = min_{k<=j} X[j,k] picks k = 0, 1, 2 (first minimum) and each D[j,t] adds t * U[j]: sum_t,j D.
    min_gradient("iv_minplus_scan_base_grad", scan,
                 lambda xs: rt._run_scan_node(scan_node, xs, dt)[0].sum(),
                 [[[4, 0, 0], [0, 4, 0], [0, 0, 4]], [6, 6, 6], np.zeros((3, 4))])
    hole = by["scan_context_holes_min"]
    hole_node = hole["scan" + suffix]
    # The history cell [1, 0] stays at its `pos_inf` init and sits INSIDE the loss (S.sum() == +inf): X[0] and
    # the three read rows of Y still receive gradient one, with no NaN.
    min_gradient("scan_context_holes_min_grad", hole,
                 lambda xs: rt._run_scan_node(hole_node, xs, dt)[0].sum(),
                 [[1, 0], [[1, 1], [1, 1], [1, 1], [0, 0]], np.zeros((2, 4))])
    # `_ordered_min` scalar gradient: the first operand wins a tie and `+inf` is never selected over a finite value.
    for x, y, wanted in ((1., 1., (1, 0)), (1., 2., (1, 0)), (2., 1., (0, 1)), (np.inf, 3., (0, 1)), (3., np.inf, (1, 0))):
        for jit in (False, True):
            grads = jax.grad(rt._ordered_min, argnums=(0, 1))
            got = (jax.jit(grads) if jit else grads)(dt(x), dt(y))
            assert tuple(float(g) for g in got) == wanted, ("_ordered_min grad", x, y, jit, got)

    # The algebra tag and the scan state-init marker are matched by EQUALITY, never hashed (base compared
    # `tag == "max_plus"`): a 0-d numpy string equals its tag, so it must behave as the plain string. A dict
    # lookup hashes it and raises `TypeError: unhashable type: 'numpy.ndarray'`. Not counted in the report.
    def as_arrays(x, hits):
        if isinstance(x, dict):
            return {k: (hits.append(k) or np.array(v)) if k == "algebra" and isinstance(v, str)
                    else (hits.append(k) or [np.array(m) for m in v]) if k == "state_init"
                    else as_arrays(v, hits) for k, v in x.items()}
        return [as_arrays(v, hits) for v in x] if isinstance(x, list) else x
    for tag, semantics in (("max_plus", "ordered_max_plus_v1"), ("min_plus", "ordered_min_plus_v1")):
        assert (rt._algebra({"algebra": np.array(tag), "semantics": semantics}, dt)
                == rt._algebra({"algebra": tag, "semantics": semantics}, dt)), ("array algebra tag", tag)
    for name in ("scan_context_holes", "scan_context_holes_min"):  # `neg_inf` / `pos_inf` markers
        hits = []
        wrapped = dict(by[name], **{"scan" + suffix: as_arrays(by[name]["scan" + suffix], hits)})
        assert {"algebra", "state_init"} <= set(hits), (name, hits)
        for jit in (False, True):
            for a, b in zip(run(wrapped, jit), run(by[name], jit), strict=True):
                check(a, entry(b), ("array metadata", name, jit))

    if logic_path:
        import evalplan_logic_smoke as oracle
        logic = load(logic_path).FIXTURES
        assert len(logic) == 14
        reach = {f["name"] for f in logic if f["name"].startswith("reachability")}
        assert len(reach) == 7, ("reachability fixtures", reach)
        assert sum("jax" + suffix in f for f in logic) == 14, "every logic fixture carries JAX fields"
        report["logic"] = []
        positional_ran = set()

        def result(f, jit, positional):
            named = f["jax" + suffix]
            inputs = {n: array(t) for n, t in f["inputs" + suffix].items()}
            if positional:
                positional_ran.add((f["name"], jit))
                p = f["jaxpos" + suffix]
                args = [inputs[n] for n, _ in named["required_inputs"]]
                fn = lambda xs: rt.run_plan_positional(p, xs, dtype=dt)
                store = (jax.jit(fn) if jit else fn)(args)
                return {n: store[s] for n, s in named["materialized"]}
            fn = lambda xs: rt.run_named(named, xs, dtype=dt)
            return (jax.jit(fn) if jit else fn)(inputs)

        for positional in (False, True):
            for jit in (False, True):
                replaced = copy.deepcopy(logic)
                for f in replaced:
                    got = result(f, jit, positional)
                    if f["name"] in reach:
                        assert {n: tuple(np.shape(a)) for n, a in got.items()} == \
                            {"Reach": (6, 6, 7), "Closed": (6, 6)}, (f["name"], jit, positional)
                    require_outputs(got, f["plan" + suffix], f"{f['name']} logic {jit=} {positional=}")
                    for n, a in got.items():
                        check(a, f["plan" + suffix][n], (f["name"], n, jit, positional))
                    f["plan" + suffix] = {n: entry(a) for n, a in got.items()}
                    report["logic"].append({"name": f["name"], "jit": jit,
                                             "positional": positional, "all_exports_exact": True})
                # The unmodified independent exhaustive-path and metamorphic oracle sees JAX values.
                oracle.verify(replaced)
        assert positional_ran == {(f["name"], jit) for f in logic for jit in (False, True)}, \
            "every logic fixture must execute through the positional renderer, eager and jit"

        report.update(verify_gradient_points(precision, logic, rt))
        report["reachability"] = "7 fixtures run on JAX (named/positional x eager/jit); 6 verified by the BFS oracle, 1 weighted by the walk-enumeration oracle"

    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("precision_name", nargs="?", choices=("float64", "float32"))
    parser.add_argument("bundle", nargs="?")
    parser.add_argument("--precision", type=int, choices=(32, 64))
    parser.add_argument("--checked")
    parser.add_argument("--logic")
    parser.add_argument("--out")
    args = parser.parse_args()
    if args.precision_name:
        if not args.bundle or args.precision or args.checked or args.logic:
            parser.error("use precision bundle OR --precision --checked [--logic]")
        bundle = load(args.bundle)
        args.precision = int(args.precision_name[-2:])
        args.checked = bundle.CHECKED_PATH
        args.logic = bundle.LOGIC_PATH
    elif args.bundle or not args.precision or not args.checked:
        parser.error("use precision bundle OR --precision --checked [--logic]")
    result = verify(args.precision, args.checked, args.logic)
    if args.out:
        Path(args.out).write_text(json.dumps(result, indent=2) + "\n")
    print(f"PASS max-plus{args.precision}: {len(result['checked'])} checked views, "
          f"{len(result['refusals'])} refusals, {len(result.get('logic', []))} source views, "
          f"{len(result.get('gradient_points', []))} gradient input points, "
          f"{len(result.get('point_forwards', []))} point-forward views, "
          f"{len(result.get('gradients', []))} gradient views, "
          f"{len(result['min_gradients'])} min-plus gradient views")
