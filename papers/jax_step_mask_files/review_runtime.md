# Review 2 (runtime / fixtures lens): jax-step-masks, commits 7833349f, 4f626601, e688d558

Read-only. Committed text only (`git diff 82f9aa61 HEAD`, `git show/grep HEAD:`). No Lean, no runners. Numeric
checks: tiny `python3 -I` numpy snippets replaying `gqaGen` inputs and the `np_kv_stepmask` formulas.

### F1 [Important] The gradient pins cannot see the step mask for `kv_where`, and see only step row 4 for `kv_slide`
Evidence: `kv_stepmask_pins` @ evalplan_nonlin_smoke.py (diff hunk at ~2790):
`grad_plan = jax.grad(lambda inp: jnp.sum(c * rt.run_named(fx["plan"], inp, JDT)["Yh"][:, 5]))`, compared with
`hand` (pure JAX, same `live`) and with NumPy central differences. `Yh[:, 5]` is `Yo` of scan step r = 4 only; the
K/V cache writes (`Kw = Kc + Oh * Kn`) are mask-independent, so no earlier step's include row can influence this loss.
For `kv_where`, row 4 is `live(s, 4) = s <= 4`, i.e. ALL five slots: the gradient of the loss is exactly the gradient
of the UNMASKED model. Numpy check (replaying the fixture inputs): `where unmasked last col 0.0` (gap between the
true and the unmasked reading of `Yh[:, 5]`), `slide nonslide last col 0.203`.
Failure scenario: a runtime that drops the mask entirely, or reads an all-ones table, or clamps the slice index so the
last step reads row 4 anyway (`min(r + 1, 4)`) passes every `kv_where` gradient assertion (vs pure-JAX, vs FD,
finiteness, non-vacuity "gradient > 0"). Only the value pins catch it. For `kv_slide` the gradient exercises the masked
slots 0, 1 (rows 0..3 unseen); a wrong row 0..3 is invisible. The docstring lists the gradient as a pin of the
step-aware masks ("jax.grad of sum(C * Yh[:, 5]) ...") without saying it sees one row.
Suggested fix (1 dispatch, Direct path, test-only): take the loss over an interior column too, e.g.
`sum(c * Yh[:, 5]) + sum(c2 * Yh[:, 3])` (rows 2 and 4; for `kv_where` row 2 = {0,1,2} is a proper subset), or add one
loss on `Yh[:, 3]`, and a non-vacuity assertion that the gradient differs from the unmasked-model gradient by more than
the tolerance (compute it with `live = lambda s, t: True`). Optionally also assert the same for the coordinate-0 reading.
Disposition: fix before merge, or park with the limitation stated in the docstring and the record (the value pins still
protect the mask; the gradient pin's remaining job is the NaN-trap/finite-gradient through masked padding, which
`kv_slide` row 4 does exercise).

### F2 [Minor] The independent pins in `kv_stepmask_pins` have never been shown to fail by any mutant
Evidence: all four Python mutants P1-P4 expect `kv_where eager Yh: not within` / `kv_where32 eager Yh: not within` (P3: a
`ValueError` in `run_named`). Those fire in `sm.run_fixture` (Lean-vs-JAX, line ~408 `require_close(eager[name], exp,
f"{f['name']} eager {name}" ...)`), which the fast driver runs BEFORE `kv_stepmask_pins`. The Lean mutants J1-J3 die at
`#guard` time in `EvalPlanCodegen`, J4-J6 in `ScanAffineEmitTest`; no J-mutant reaches Python. So the numpy model,
the `aw[0]["include"] == table` definition check, the exact-zero `Ph` pin, the three wrong-reading non-vacuity gaps and
the gradient pins are never the thing that kills.
Why it matters: the renderer and the Lean dense evaluator BOTH delegate to the same private worker
(`axiswiseIncluded`, `open private ... from LeanNCD.Eval.Plan.Nonlin`), so a defect in that shared worker (for example a
live-coordinate context read as 0 inside the worker) changes the Lean `expected` and the emitted table consistently:
the Lean-vs-JAX differential then agrees on a wrong answer, and only the independent numpy model and the table-equals-
definition assert can notice.
Failure scenario: mutate `axiswiseIncluded`'s context handling (ctx ignored); `lake build` of the nonlin smoke generator
succeeds, `run_fixture` passes, `kv_stepmask_pins` should fail on the table assert. Never demonstrated.
Suggested fix (1 dispatch): one mutant in `LeanNCD/Eval/Plan/Nonlin.lean` (the shared worker) with `expect` naming the
`kv_where ... include` assertion or `pin numpy model: kv_where`; or, cheaper and Python-only, a mutant in the fast driver
path that corrupts the exported `expected` Yh and the include table consistently is not possible without Lean, so the
Lean-worker mutant is the honest one. Disposition: park (record it as "numpy pins not mutation-demonstrated").

### F3 [Minor] Marker validation has small holes; the README overstates "checked even for zero steps"
Evidence: `_run_scan_node` @ evalplan_affine_runtime.py:
```
for n in node["step"]["nodes"]:
    if n.get("kind", "assign") == "assign":
        _check_factors(...)
    elif "mask_context_rank" in n:
        if n.get("kind") != "axiswise" or len(n.get("include", ())) != steps * _prod(list(n["shape"])):
```
and the second loop `if "mask_context_rank" in n: stacked[id(n)] = (None, jnp.reshape(jnp.asarray(n["include"] ...`.
What is right: marker without a slicer (top-level or base block) -> `_run_axiswise_node` raises ValueError (base block
runs `_run_block(..., slicer=None)`; top level `_exec_node` passes `slicer=None`); marker with a missing table -> same
ValueError; wrong table length with steps > 0 -> ValueError from the validation loop, which runs before the
`steps == 0` early return; a rank-0 axiswise node inside a step block has no marker and takes the old static path
(never enters `stacked`).
Holes (all hand-built-plan only, none reachable from the renderer):
(a) steps == 0 and the table key missing: `len(()) == 0 == 0 * prod` so it passes (README: "a marker ... without a table
... is a ValueError, checked even for zero steps" is false for that case; harmless because a zero-step block never runs).
(b) steps > 0 and a zero-extent shape (`prod == 0`) with no `"include"` key: validation passes, then `n["include"]` is a
`KeyError`, not the located ValueError.
(c) a marker on an `assign` node: the first branch wins, the marker is ignored by validation, and the second loop then
does `n["include"]` -> `KeyError` (or silently registers an unused entry if the key is there).
(d) `mask_context_rank` itself is never validated (0, negative, a string are accepted; presence is all that matters).
(e) table entries are coerced by `dtype=bool` (an entry 2 is True); consistent with the other include tables.
Suggested fix (Direct, ~1 dispatch, optional): in the validation loop test `"include" in n` explicitly and require
`kind == "axiswise"` before the `assign` branch; or just correct the README sentence. Disposition: Minor, accept or
reword the README.

### F4 [Minor] No negative test or mutant for the runtime validation, and `steps == 0` is not executed in Python
Evidence: the diff adds no Python test that feeds a marker without a slicer, a wrong-length table, or a zero-step scan;
the only zero-step check is the Lean `#guard` on the rendered text of `smZeroProg`
(`"include": [], "mask_context_rank": 1}`). `mutation_python_manifest` P1-P4 cover only the stacking/slicing lines; none
mutates the validation `raise` lines (`if slicer is None or table is None`, the length check), so deleting either leaves
every gate green.
Failure scenario: someone deletes the length check; a hand-built plan with a too-short table then reads rows past the
end and `dynamic_index_in_dim` CLAMPS silently, giving a stale mask with no error.
Suggested fix (1 dispatch): two Python-only negative cases in the fast driver (or the smoke runner) that corrupt a deep
copy of `kv_where`'s plan (drop one include entry; set the marker on a top-level axiswise node) and `assert raises
ValueError`; plus mutants for the two `raise` conditions. Disposition: recommend (cheap), or park.

### F5 [Minor] Runtime fixtures exercise only a rank-1, last-axis axiswise shape
Evidence: the stacked node in both fixtures is `Pa[s.] := softmax(where ...)` of shape `(5,)`, `axis_pos 0`. The new line
`jnp.moveaxis(jnp.asarray(inc), axis, -1)` and `jnp.reshape(slicer(node)[1], shape)` are therefore never run with a
multi-dimensional shape or a non-trailing axis. Row-major order inside a step row is pinned only on the Lean side
(`buildAxiswiseInclude 5 stepAwareStep (some [[0], [2]])` over `causalStep`, shape `[3,3]`), and the Python reshape is
trivially consistent with it, so the risk is low; but the claim "each row in the usual row-major coordinate order" has
no runtime witness. Multi-axis scans are refused by the gate, but a multi-axis AXISWISE shape under one scan axis (for
example a `[heads, s]` softmax with `where s <= t`) is allowed and untested.
Suggested fix: a third fixture (or a Python unit case) with a 2-D masked shape; cost about 2-3 dispatches as a fixture,
1 as a handwritten-plan Python test. Disposition: park.

### F6 [Minor] Dangling doc reference and untracked prerequisites of the fast driver / manifests
Evidence: README, `jax_step_mask_scope.md` and `step_mask_record.md` all link `papers/jax_step_mask_record.md`;
`git ls-files papers/jax_step_mask_record.md` is empty at HEAD (only `papers/step_mask_record.md` exists). The record may be
a close-out item; if so it must land before merge or the links are dead. Separately, the fast driver docstring says the
manifest runs it against `.cache/generated_evalplan_nonlin_stepmask_fast{64,32}.py` "symlinks to the generated nonlin
modules"; `.cache` is untracked and nothing in `run-evalplan-nonlin.sh` creates them (`rg stepmask` there is empty), and
`mutation_python_manifest.py` `verify()` builds exactly that path. A fresh checkout fails the baseline run LOUDLY
("baseline FAILS"), not silently, so this is a usability gap, not a soundness one. Fix: create the record (or retarget
the links) and have the run script (or the manifest header) create the symlinks; 1 dispatch. Disposition: fix the links.

### F7 [Note] Stacking order and `id(n)` keying are sound
`stacked[id(n)]` is filled from `step["nodes"]` and read by `slicer(node)` with the very dict `_run_block` iterates
(`for node in block["nodes"]`), so the same object. A plan parsed from generated Python literals has one dict per node;
two live dicts cannot share an `id`; `id(f)` factor keys and `id(n)` node keys cannot collide while the plan is alive
(the same property the factor tables already rely on). Base-block nodes get `slicer=None`, so a marker there raises.
Row layout: `reshape(include, (steps, -1))` is step-major (entry `r * prod + j`), matching the renderer loop
`for ctx in stepCtxs ... out ++ coords.map`; mutants P1 (shape-major) and P2 (roll) change the table for the kv_where /
kv_slide tables (non-symmetric), so they are not equivalent. `jax.jit` closes over constants; no retrace hazard.

### F8 [Note] Padding finiteness and non-vacuity of the fixtures hold (numpy-verified)
Inputs: `gqaGen(seed, n) = 0.6 sin(seed + 1.7 i)`, X [6,3] seed 1, Wq [4,3] seed 2, Wk [4,3] seed 3, Wv [2,3] seed 4;
every input finite; unwritten cache slots are exact zeros, and the softmax kernel (`_axiswise`) zeroes excluded entries
with `jnp.where(ok, ..., zero)` after `exp(where(inc, x - m, 0))`, so masked `Ph` is exactly 0 and the gradient has no
0 * inf. Scaled `Yh` gaps against the true model (all far above `gap > 1e-2` and above MODEL_TOL 1e-12 / 1e-6):
kv_where: coordinate-0 0.800, unmasked 0.461. kv_slide: coordinate-0 0.924, unmasked 0.461, non-sliding 0.203.
Extra readings I tried: lagged mask (`t-1`) 0.312 for both; `t+1` 0.260 for kv_where. Live columns sum to 1 is
asserted at 1e-5 (loose for binary64, but the 1e-12 value pin against numpy covers it).

### F9 [Note] Independence of the oracles
`np_kv_stepmask` (smoke) and `expected_step_mask_jax.py` (prototype) use only `X, Wq, Wk, Wv`, a Python `live(s, t)`
lambda written from the English definition, and `np_softmax_last`; no plan, include table, cache input (`Oh`, `Kz`) or
runtime import. The structural assert compares the emitted `include` with a table built from the same `live` lambda, so
it is independent of the Lean worker. The `hand` pure-JAX model also derives only from `live`. The numpy model ignores
the exported `Oh`, so a wrong `Oh` would also be caught. (Residual: the three oracles share the one `live` lambda; a
mis-spelling of the English definition there would be shared, but the Lean programs state `s <= t` and
`s <= t /\ s > t - 3` literally, and the table assert ties them together.)

### F10 [Note] Fast driver and manifests
Fast driver: imports the same module (`evalplan_nonlin_smoke as sm`) and calls the same `run_fixture` and
`kv_stepmask_pins`; fixture names are hard-coded and looked up with `by[...]` (KeyError if absent), `kv_stepmask_pins`
does the same, so a missing fixture fails loudly. It skips only `main()`'s global gates (tolerance self-test, `require_close`
canary, STATS function coverage, other fixtures), as its docstring says; no silent skip of a step-mask fixture.
Manifest `old` strings: P1/P2/P4 (`stacked[id(n)] = (None, jnp.reshape(jnp.asarray(n["include"] ...`, 12 spaces) and P3
(`    if "mask_context_rank" in node:  # step-aware mask ...`) each occur once in the runtime (the Iverson line uses
`id(f)`/`f["include"]`, the validator uses `n` with a different comment). J1-J6 anchors checked with
`git grep -F HEAD:` in `EvalPlanCodegen.lean`: each first line occurs exactly once (lines 719-722, 720, 714, 932, 819, 748).
`expect` strings: P1/P2/P4 `AssertionError: kv_where[32] eager Yh: not within` is the prefix `require_close` raises
(`f"{label}: not within rtol ..."`, label `"kv_where eager Yh"`); the runner checks substring membership in
stdout+stderr of both runs. The exact-zero-pattern check precedes `within`, but a wrong mask leaves Yh nonzero where
Lean's is nonzero, so "not within" is the message. P3's `ValueError: axiswise include table has 25 entries for shape (5,)`
matches the f-string at runtime line 460 (25 = 5 steps * 5 slots; node shape (5,)). J-expect strings are the printed
`#guard` expression text; UNVERIFIED that Lean prints the guard expression verbatim in its failure message (the
existing manifests rely on the same convention). No mutant is equivalent: P2's roll wraps row 0 to row 4, P4 tiles row 0;
J1 reorders (coords-major), J2 zeroes ctx, J3 uses the rank-0 table (9 vs 18 entries), J4/J5/J6 change the
rendered text pinned by `smRendered?`. The `(some (13, 0, 1))` / `(some (15, 0, 1))` count pins are consistent by hand
count (13 = 3 base + 3 outer + 4 step assigns + 3 copies; slide adds the `P0` base assign and the `Ph` copy).

## Verdict
Critical 0, Important 1, Minor 5 (F2-F6), Notes 4. Tool calls used: about 36 (under the ~45 budget); no breach, nothing run
other than `python3 -I` numpy snippets.
