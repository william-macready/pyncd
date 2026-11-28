# JAX step-aware `where` masks: prototype report (authoring dispatch 1 of 2)

Worktree `.claude/worktrees/proto-jax-step-mask`, branch `worktree-proto-jax-step-mask`, base `main` `4f0d5859`.
Executed 2026-11-27. Everything below was run unless marked [not run] or [judgment].

Commits (branch order):
- `14777b10` feat(jax): production (renderer, runtime) + ScanAffineEmitTest pin flip and new pins. Patch `patches/0001-...`.
- `7a0b5212` test(jax): `kv_where`/`kv_slide` fixtures (Lean driver + Python pins). Patch `patches/0002-...`.
- papers commit (this report, the numpy model, two mutation manifests, the patches): see the branch tip.

Both patches were checked with `git apply --check` in order on a scratch `git worktree add --detach ... 4f0d5859`
(0001 checked, applied, then 0002 checked); the scratch worktree was removed.

## (a) Builds and runs (wall seconds, jobs): "Build necessity"

Lean generation runs use `~/.elan/bin/lake +leanprover/lean4:v4.30.0 -d <WT>/leanncd env lean --run
experiments/jax_bridge/EvalPlanNonlinSmoke.lean <out64> <out32>` (NOT a build; it reads the built oleans).
TRAP: without `+leanprover/lean4:v4.30.0`, `lake -d` picks elan's DEFAULT toolchain from the caller's cwd
(it downloaded v4.36.0 and failed with "incompatible header" on every olean).

| # | What | Wall s | Jobs | Verdict |
|---|---|---|---|---|
| 1 | baseline `lean --run EvalPlanNonlinSmoke` without the toolchain pin (failed, toolchain download) | 42.3 | - | AVOIDABLE (pass `+leanprover/lean4:v4.30.0`) |
| 2 | baseline `lean --run EvalPlanNonlinSmoke` at base oleans (65 / 56 fixtures) | 15.1 | - | NEEDED-IN-PLAN (byte-identity baseline; must run BEFORE the first `JaxExperiment` build) |
| 3 | `lake-build.sh JaxExperiment` (failed: `open private ... in` placed between docstring and `def`) | 25.1 | 8526 | AVOIDABLE (author error; the patch carries the fixed text) |
| 4 | `lake-build.sh JaxExperiment` (EvalPlanCodegen 13 s, ScanIversonRefusalTest 4.7 s, ScanAffineEmitTest 5.2 s) | 30.7 | 8526 | NEEDED-IN-PLAN (cheapest target covering both edited modules) |
| 5 | `lean --run EvalPlanNonlinSmoke` after the change (67 / 58 fixtures) | 14.4 | - | NEEDED-IN-PLAN (byte-identity gate + fixture values) |
| 6 | fast differential, binary64 (`run_fixture` + `kv_stepmask_pins` on the 2 new fixtures only) | 20.0 | - | NEEDED-IN-PLAN (per-task Python gate instead of the ~10 min runner) |
| 7 | fast differential, binary32 | 19.8 | - | NEEDED-IN-PLAN |
| 8 | Python mutants P1-P4 against the fast killer (each: float64 + float32) | ~160 total | - | NEEDED-IN-PLAN (one ~40 s run per mutant) |
| 9 | Lean mutants J1-J6 (`mutation-manifest.sh`: mutate+build, restore+build per entry) | 164.8 | 8524-8526 per build | NEEDED-IN-PLAN (each entry already names its one cheapest killer target) |
| 10 | full Python nonlin runner on the generated modules (row 5 output copied to `.cache/generated_evalplan_nonlin_smoke{64,32}.py`), binary64 and binary32 IN PARALLEL: "67 float64 nonlinearity fixtures ... of Lean (eager + jit)", "58 float32 ...", both exit 0, the four new pin lines identical to rows 6-7 | 461.8 / 453.5 (parallel; ~7.7 min wall) | - | NEEDED-IN-PLAN once, final gate only (no `lake build` needed first: `run-evalplan-nonlin.sh` would rebuild LeanNCD/JaxExperiment/ScanCompileTest, all already current) |

Minimal final gate set (fewest runs covering everything): (1) `lake-build.sh Tests JaxExperiment` (~3 s replay
plus ~31 s if JaxExperiment is stale); (2) `lean --run EvalPlanNonlinSmoke` (~15 s) + byte-identity compare;
(3) the two Python verifiers in parallel (~460 s); (4) `check-lean-drivers.sh` (~77 s, in parallel with (3));
(5) Lean mutants (~165 s for six, serial, no other build in the worktree meanwhile) and Python mutants (~40 s
each with a fast filter, or ~2 x 460 s each through `mutation_python_manifest.py` without one). Expected total
about 9-10 min wall with (3)+(4) parallel. A separate parallel worktree is useful only for the Lean mutant
cycles (they rebuild `EvalPlanCodegen` in place); the Python runs read no oleans.
| 11 | `lake-build.sh Tests JaxExperiment` (pure replay: no LeanNCD/Tests module changed, JaxExperiment already built) | 3.4 | 8846 | NEEDED-IN-PLAN once, final gate only (cheap: a replay, ~3 s, when only `experiments/jax_bridge` changed) |
| 12 | `check-lean-drivers.sh` ("all eight drivers ran clean"; run concurrently with row 10) | 77.1 | - | NEEDED-IN-PLAN once, final gate only |

No LeanNCD library module was edited, so no library rebuild ran (the gate needed no change; see (f)).

## (b) Edit list (identifier @ file)

Production (patch 0001):
- `buildAxiswiseInclude` @ `experiments/jax_bridge/EvalPlanCodegen.lean`: new optional argument
  `stepCtxs : Option (List (List Int)) := none`; refusal `axiswiseContextMask` now only when rank > 0 AND no
  contexts; rank > 0 builds the stacked table by calling the worker's private `axiswiseIncluded a ctx` per step
  (`open private axiswiseIncluded from LeanNCD.Eval.Plan.Nonlin in`, placed BEFORE the docstring); rank 0 path
  unchanged (still `axiswiseIncludedPredicate`).
- `renderAxiswiseNode` (same file): optional `stepCtxs`, appends `"mask_context_rank": n` after `"include"` for rank > 0.
- `renderScanBlockNodes`, `renderScanBlock` (same file): `isStep : Bool` replaced by `stepCtxs : Option (List (List Int))`
  (`none` = base block); `renderScanNode` passes `none` / `some stepCtxs` (the list it already built for the step
  write index, `mixedRadixUnrank checked.stepExtents r`).
- Comments: `JaxCodegenError.axiswiseContextMask`, the scan record-format docstring (NODE line), the Slice 5.3
  section header (~1468).
- In-file pins (same file, after the `maskInclude` backstop guard): `stepAwareMask`, `stepAwareStep`, three
  `#guard`s (stacked table under `[[0],[2]]`; no contexts -> `axiswiseContextMask 5 1`; wrong context length ->
  `axiswiseIncludeRefused 5 (predicateWidthMismatch 3 4)`).
- `_run_axiswise_node` @ `experiments/jax_bridge/evalplan_affine_runtime.py`: `slicer` argument; a
  `mask_context_rank` record requires a slicer and an include table and takes `slicer(node)[1]` reshaped to
  `shape`; `inc` moved axes with `jnp.moveaxis` (was `np.moveaxis`; a traced row cannot be a numpy array).
- `_exec_node` (same file): passes `slicer` to the axiswise arm.
- `_run_scan_node` (same file): the steps==0 validation loop also checks every `mask_context_rank` node
  (`kind == "axiswise"`, `len(include) == steps * prod(shape)`); the `stacked` loop registers such a node under
  `id(node)` as `(None, reshape(include, (steps, -1)))`, so the existing `slicer` returns its row.
- `ScanAffineEmitTest.lean`: `renderScanBlockNodes` call sites (`none` / `some [[0], [1]]`); refusal pin FLIPPED
  to the stacked table `[1,0,0, 1,1,0, 1,1,1]` + marker; output-axis neighbour pinned as static `[1, 1, 0]` with
  no marker; new `smRendered?`, `smZeroProg` (zero steps), `smGateAgrees` (gate vs renderer on every scan node
  of four programs), `smGridProg` (two-axis mask refused `unsupportedScanAxes`).

Fixtures (patch 0002):
- `EvalPlanNonlinSmoke.lean`: `kvWhereOh`, `kvWhereInputs`, `kvWhereEnv64/32`, `kvSlideInputs`, `kvSlideEnv64/32`,
  `kvWhereProg(32)`, `kvSlideProg(32)`; corpus entries `kv_where`, `kv_slide` (binary64), `kv_where32`, `kv_slide32`
  (binary32), all with `exact := none` [the plan should pin `exact`; counts observed: step block
  `assign x3, axiswise, assign x4` (+1 assign for `Ph` in `kv_slide`), 1 axiswise].
- `evalplan_nonlin_smoke.py`: the four names added to `TRANSFORMER_FIXTURES`; new `np_kv_stepmask`, `KV_STEPMASK`,
  `kv_stepmask_pins` (called after `kv_history_pins` in `main`).

## (c) Record-format decision

Keep key `"include"`; for a step-aware node its length is `steps * prod(shape)` (step-major) and the record gains
`"mask_context_rank": n` immediately after it. Rationale: (1) a rank-0 record is unchanged, so every existing
fixture is byte-identical (measured, see (d)); (2) the marker is present iff rank > 0, so a rank-0/rank>0 mix is
unambiguous, and the runtime cross-checks it: a marker outside a step block (no slicer) is a `ValueError`, a
marker with a wrong-length table is a `ValueError` (validated even when steps == 0), and a stacked table read
WITHOUT honouring the marker fails the rank-0 length check (`axiswise include table has 25 entries for shape
(5,)`, mutant P3); (3) it mirrors the assign record's `"context_pos": [0]` marker and reuses the existing
`stacked`/`slicer` machinery (keyed by `id(node)` instead of `id(factor)`). A distinct key was rejected: it would
need a second "absent => all included" rule and would not get the length cross-check for free.

## (d) Observed values, tolerances, headroom

Byte-identity gate (scratch `bytecmp.py`: `json.dumps(sort_keys=True)` per fixture, base vs new generated module):
binary64 base 65, new 67, identical 65, changed [], added [`kv_where`, `kv_slide`]; binary32 base 56, new 58,
identical 56, changed [], added [`kv_where32`, `kv_slide32`].

Rendered step tables (all four fixtures, both precisions identical):
- `kv_where`: `[1,0,0,0,0, 1,1,0,0,0, 1,1,1,0,0, 1,1,1,1,0, 1,1,1,1,1]`, `mask_context_rank: 1`, `step_count: 5`.
- `kv_slide`: `[1,0,0,0,0, 1,1,0,0,0, 1,1,1,0,0, 0,1,1,1,0, 0,0,1,1,1]` (slot 0 leaves at step 3, slot 1 at step 4).

Independent model `expected_step_mask_jax.py` (printed, float64):
```
kv_where Yh =
[[ 0. -0.6218610300249688 -0.4145182575593722 -0.00854594902189848  0.17864573564801892  0.0921146037501879 ]
 [ 0. -0.03153900248728384 -0.18856974875209348 -0.25557984091492025 -0.15143441261148272  0.05738882168638158]]
kv_slide Yh =
[[ 0. -0.6218610300249688 -0.4145182575593722 -0.00854594902189848  0.3019802594882359   0.294992419925725  ]
 [ 0. -0.03153900248728384 -0.18856974875209348 -0.25557984091492025 -0.16990676531653942  0.1540954159201511 ]]
kv_slide Ph (columns t = 0..5) =
[[0. 1. 0.5384371889136089 0.20324524195023824 0.                  0.                 ]
 [0. 0. 0.4615628110863911 0.412115791845174   0.30669124063205505 0.                 ]
 [0. 0. 0.                 0.3846389662045878  0.4226892579513003  0.24622600182495735]
 [0. 0. 0.                 0.                  0.27061950141664454 0.3754791141817185 ]
 [0. 0. 0.                 0.                  0.                  0.3782948839933241 ]]
max |kv_where - kv_slide| over Yh: 0.2028778161755371
```
Columns 4 and 5 differ between the two fixtures: the window really slides on JAX.

Fast differential (Lean vs eager vs jit, plus numpy and gradient pins), measured:

| Fixture | Lean vs JAX (eager, jit) | values vs numpy, max scaled (headroom to MODEL_TOL) | grad vs pure-JAX (headroom to GRAD_TOL) | grad vs central FD (headroom to GRAD_FD_TOL) |
|---|---|---|---|---|
| `kv_where` | bit-identical, every export (Kc 240, Vc 120, Kn 48, Qr 48, Vn 24, Yh 24 entries) | 1.110e-16 (9007.2x of 1e-12) | 5.551e-17 (18014.4x of 1e-12) | 1.808e-11 (5531.0x of 1e-7) |
| `kv_slide` | bit-identical (also Ph 60/60) | 1.110e-16 (9007.2x) | 8.327e-17 (12009.6x) | 3.283e-11 (3046.2x) |
| `kv_where32` | bit-identical (Yh 24/24) | 3.902e-08 (25.6x of 1e-6) | 2.980e-08 (3355.4x of 1e-4) | 4.863e-08 (2056.3x of 1e-4) |
| `kv_slide32` | bit-identical (Ph 60/60, Yh 24/24) | 3.902e-08 (25.6x) | 2.980e-08 (3355.4x) | 4.359e-08 (2294.0x) |

Other pins in `kv_stepmask_pins` that passed: extents `(6,5,4,3,2)` pairwise distinct; every input finite; the
rendered include table equals the table written from the definition; masked `Ph` entries EXACTLY 0 and live
columns sum to 1 (Lean, eager, jit); non-vacuity: the coordinate-0 reading, the unmasked model and (for
`kv_slide`) the non-sliding model each differ from the reference by > 1e-2 scaled on `Yh`; gradients finite and
non-vacuous for X, Wq, Wk, Wv (eager and jit); four isolated FD directions (one per model input), eps 1e-6.

## (e) Mutants

Lean manifest `papers/jax_step_mask_mutations_post.json` (`mutation-manifest.sh --check`: "manifest OK: 6 entries,
6 selected, every old-string unique"). Python manifest `papers/jax_step_mask_mutations_python.json` (separate
file, `runs`/`verifier` schema of `mutation_python_manifest.py`, as earlier JAX slices did).

Lean run: `mutation-manifest.sh` "6/6 cycles passed" (each: broke, restored build green, file byte-identical,
every expect string seen), 164.8 s wall for all six (~27 s per cycle: mutated build + restored build).

| Label | Killer target (one) | Status | Killing pin (observed failing guard line) |
|---|---|---|---|
| J1 shape-major stacking | `EvalPlanCodegen` | KILLED | in-file guard `buildAxiswiseInclude 5 stepAwareStep (some [[0], [2]])` |
| J2 ctx = 0 (coordinate-0 reading) | `EvalPlanCodegen` | KILLED | same guard |
| J3 rank-0 predicate for rank > 0 | `EvalPlanCodegen` | KILLED | same guard + the wrong-length guard (both fire) |
| J4 step block renders without contexts (renderer refuses, gate admits) | `ScanAffineEmitTest` | KILLED | `smRendered? smStepProg`, `smZeroProg`, `smGateAgrees` (3 guards) |
| J5 step contexts off by one | `ScanAffineEmitTest` | KILLED | `smRendered? smStepProg smEnv` |
| J6 marker dropped | `ScanAffineEmitTest` | KILLED | `smRendered? smStepProg smEnv`, `smZeroProg` |

Survivors: none among the ten run (6 Lean + 4 Python).

| Label | Killer (one command) | Status | Killing pin |
|---|---|---|---|
| P1 shape-major runtime read | fast killer, or `evalplan_nonlin_smoke.py float64/float32` | KILLED (both precisions) | `run_fixture` `kv_where eager Yh: not within` |
| P2 runtime step slice off by one | same | KILLED | same |
| P3 runtime ignores the marker (rank-0 path) | same | KILLED | `ValueError: axiswise include table has 25 entries for shape (5,)` |
| P4 runtime reads row 0 every step (coordinate-0) | same | KILLED | `run_fixture` `kv_where eager Yh` |

Not run, by construction:
- reversed multi-axis context order: EQUIVALENT at JAX today (the gate refuses multi-axis scans, and reversing a
  one-element context is the identity); it becomes a live mutant only if `jaxScanSingleAxis` is lifted.
- "gate refuses while renderer admits": impossible, `renderScanNode` calls `checkJaxScanSupport` first, so the
  renderer can only be stricter than the gate; J4 is the reachable direction.

## (f) Answers

- Multi-axis: REFUSED before any table is built, by the existing gate (`jaxScanSingleAxis`, error
  `unsupportedScanAxes`); pinned on the two-axis `where r ≤ c` program (`smGridProg`). The stacked order the
  renderer uses is `mixedRadixUnrank checked.stepExtents r` for `r = 0..T-1`, the same sequence
  `runDenseScanWith` hands the worker as `ctx`, so it would be correct for several axes, but it is unobservable
  on JAX until the single-axis rule is lifted.
- Per-step intermediate: needs nothing extra. In both fixtures the masked softmax `Pa` is a per-step intermediate
  (not a state write; `kv_slide` additionally writes it to `Ph`); the compiler emits it as an internal assign plus
  the masked axiswise node in the step block, which renders through `renderScanBlockNodes` like any step node.
- steps == 0: handled. The renderer emits `"step_count": 0` and `"include": [], "mask_context_rank": 1` (pinned,
  `smZeroProg`, `iter l = 1`); the runtime validates the marker and length in the pre-`steps == 0` loop. [No
  zero-step RUNTIME fixture exists in the nonlin corpus; the runtime branch is not exercised by a run.]
- Gate agreement: no gate change was needed. `checkJaxScanSupport` admits axiswise block nodes of any rank;
  after the slice the renderer renders exactly those (rank > 0 only reaches a step block: the checker forces rank
  0 in a base block and at top level, `maskContextRankMismatch`). Pinned by `smGateAgrees` on four programs
  (step mask, output-only mask, zero steps, multi-axis refused by both); M5 of the Lean slice is closed.

## (g) Problems and deviations

1. `axiswiseIncluded` is PRIVATE in `LeanNCD/Eval/Plan/Nonlin.lean`. Delegated without a library change via
   `open private axiswiseIncluded from LeanNCD.Eval.Plan.Nonlin in` (a pattern the repo already uses in
   `IndexedAffineScanMixedCompilerCertificate.lean`). It must precede the docstring (build 3 failed otherwise).
   Alternative the plan could choose instead: a public `axiswiseIncludedPredicateAt` in `Nonlin.lean` (library
   rebuild, minutes) [judgment: not worth it].
2. Two mutation manifests, not one: `mutation-manifest.sh` requires `targets`, the Python runner `runs`; earlier
   JAX slices keep a separate `*_mutations_python.json`.
3. The full Python verifier runs every fixture (~10 min per precision); the Python mutants were run against a
   scratch FAST driver (`scratchpad/fast_stepmask.py`: imports `evalplan_nonlin_smoke`, runs `run_fixture` on the
   new fixtures then `kv_stepmask_pins`). The expect strings transfer to the full runner because no earlier
   fixture carries `mask_context_rank`, so `kv_where` is the first fixture to fail. [The manifest was NOT run
   through `mutation_python_manifest.py` itself.]
4. `lake -d` toolchain trap (see (a)).
5. The brief named the existing `kv_cache` as the donor for (a); the new fixture is a sibling `kv_where`, not a
   rewrite: `kv_cache` keeps its NaN spare row and `Mk` (its pins assert both). Rewriting `kv_cache` in place
   would also have to rewrite `kv_cache_pins` (~70 lines) [judgment: keep both; the sibling is the natural
   spelling and its Yh equals what `kv_cache` computes up to the -1e9 additive mask].

Helper scripts copied next to this report (scratch tools, hard-coded to this worktree's paths and to a
`new/` generated-module directory beside them; the plan should adapt, not ship, them):
`fast_stepmask.py` (fast killer), `bytecmp.py` (byte-identity compare of two generated-module dirs),
`py_mutants.py` (applies the Python manifest against the fast killer, sha256-restores).

## (h) Parked (one-line cost each)

| Item | Cost |
|---|---|
| A fixture filter for `evalplan_nonlin_smoke.py` (e.g. `--only kv_where,kv_slide`) so per-task Python gates and the Python mutation manifest run in ~20 s instead of ~10 min | 1 small dispatch, no Lean build |
| Zero-step RUNTIME fixture for a step-aware node (renderer pinned only) | part of a fixture dispatch, ~0 builds (driver run only) |
| Multi-axis JAX scans (lift `jaxScanSingleAxis`); the reversed-context mutant becomes live | its own slice |
| (B) free-axis causality, base-block masks, contracted/unbound mask axes | out of scope (brief) |
| Pin `exact := some (...)` counts for the four new fixtures | trivial, in the fixture task |

## (i) Recommended task split for the plan

- T1 production + renderer pins (patch 0001): 3 files; builds: `JaxExperiment` x1 (~31 s); gates: byte-identity
  (baseline generation BEFORE the build ~15 s, generation after ~15 s); Lean mutants J1-J6 (6 cycles; J1-J3 on
  target `EvalPlanCodegen`, J4-J6 on `ScanAffineEmitTest`); no fixtures. One dispatch (~30 turns [judgment]).
- T2 fixtures (patch 0002): 4 fixtures (2 per precision), 1 pins function; builds: none (driver run ~15 s);
  gates: fast differential both precisions (~40 s); Python mutants P1-P4 (~40 s each). One dispatch.
- Final gates (controller): full Python runner (both precisions in parallel), `Tests JaxExperiment` x1,
  `check-lean-drivers.sh`. Expected seconds in (a) rows 10-12. The Python runner and the drivers check can run
  in parallel with each other only AFTER the last Lean build (both read built oleans); the Lean mutant cycles
  must not overlap any other build in the same worktree (they rebuild `EvalPlanCodegen`).

## (j) Budget

Turns: about 95 tool calls (budget ~60: BREACHED, about 1.6x; causes: the toolchain trap, one failed build, and
about 15 calls spent waiting on background gates). Context peak: about 150k [estimate, under 250k].
Not verified: the Python mutation manifest through `mutation_python_manifest.py` itself; a zero-step RUNTIME run.
