# Refactor foundation fixes: ordered repair guide

**Purpose.** A standalone work guide for fixing the defects found by the post-refactor foundation review
([refactor_foundation_review.md](refactor_foundation_review.md)). That review lists findings; this guide
says which are real, which to drop or park, what each fix is, how to test it, and in what order to do the work
across several sessions. Read it top to bottom once, then work one package at a time.

**Evidence base.** Source baseline: review commit `54bb4fd74`; the guide was written on `main` at `3ae55680d`
(eight Lean commits later; none of them touched the Python code listed here). Every Python finding was
**reproduced by running it** (repros in Appendix A). Lean findings were **verified by reading source only**:
no Lean build, JAX run, golden check or mutation run was done. So each Lean package must begin by writing the
failing test that confirms the premise (design rule E4: measure the premise before building on it). Line
numbers below are a locator; they drift, so find things by symbol.

**What changed relative to the review** (read this before trusting the review's table):

| Review item | Revised judgment |
|---|---|
| P1 Lean scan (IEEE annihilator) | Misframed. Not an arithmetic fault; it is a documented-precondition gap. Lowered to a pin plus a written exception. The review's "refuse the proof" option would delete the Iverson-guard feature. Do not do it. |
| P1 Python numeric identity | **Much worse** than reported. Division and powers are broken (`6/2 == 6/3`). Do first. |
| P1 Python coordinate identity | Also has a **silent** wrong-answer form (diagonal instead of column sums). |
| P1 Python normalization | Reproduced, plus two additional silent defects the review missed. |
| P2 JAX export | Worse than reported: a wrong shape with the same element count is silently reinterpreted. "Decide specialization vs parametric" is already decided (flat tables bake the checked shapes in). |
| P2 Lean categorical routing | Mostly already pinned/documented (nondefault `CategoricalSpec` library; nothing numerical consumes it). Lowered to P3 and parked. |
| P3 Python negative affine index | Silent wrong result. Promoted to P2. |
| P3 Lean CSV items | Already decided (D11/E11, recorded B4 exception). Dropped as action items; fold into the documentation fix. |

---

## Status log (update as packages land)

| Package | Status | Commit (local `main`) | Notes |
|---|---|---|---|
| PY-1 | **Done** | `aefe5f0c6` | 16 tests (10 failed first). Leaves exact, composites prime-modulus, real `Power` hash. |
| PY-2 | **Done, outcome differs** | `8ebdeedae` | The gate works, but the dropped term was hiding a missing capability: a sum whose terms have different axes (`A[j,x] + C[j]`) has no broadcast and cannot be lowered. These programs now **fail loudly** instead of returning a wrong value. Broadcast inside a sum is a separate feature (not planned). **Superseded 2026-12-27**: the broadcast landed (row PY-11), so these programs now return the broadcast value. |
| PY-3 | **Done, outcome differs** | `8ebdeedae` | `relu(H + Delta)` is fixed (operator kept, sequential path). A repeated state read (`H*H`, `H + H`, `H*A + H*B`) is now **refused** with `NotImplementedError`, not made to work: the scan passes each state to the step once, so supporting it needs the state passed once per occurrence (`Scan` + `ConstructedScan`, plus ACSet/display). Track as a follow-up feature if squared/self-additive recurrences are wanted. |
| PY-4 | **Done** | `8ebdeedae` | n-ary `AdditionOp` handler. |
| PY-5 | **Done** | `8ebdeedae` | Checked in `ConstructedReindex.__init__` (covers undeclared inputs); the build-time `_check_gather_bounds` is unchanged. |
| LN-1 | **Done** (core + second pass + README matrix 2026-12-26) | `9c92149b9`, matrix merge 2026-12-26 | `LeanNCD.lean` overview, Bridge guide, Naperian record and indexed-experiment status marked dated, 7 JAX README links repaired. README matrix: the root `README.md` now carries a Python/Lean/JAX quickstart (with the CSV fixture step) and one support/verification matrix (status words Tested, Proved, Specialised, Not claimed; every cell quotes its source); `leanncd/AGENTS.md` and `leanncd/jax_emit/README.md` point to it. Owner decisions: browser rendering and Lean-vs-Python agreement stay `Not claimed`; Lean CSV stays fixture-only `Tested`, the in-memory codec `Proved` under `WellFormed` and `WellShaped`. Follow-up docs pass: the JAX README leads with "What runs today" and labels its 2026-08-10 validation block as a dated record (stale toolchain and raw `lake build` line flagged); the Lean ACSet guide now says the byte-for-byte match with Python is checked on the five fixtures in `FixtureTest.lean` and holds in general only under the unchecked no-embedded-commas/quotes assumption (its Pitfalls line had missed `FixtureTest`); the README CSV and codec rows name the non-default `CategoricalSpec` library. Parked: the example script raises `EOFError` without stdin. No Lean build was run for the `LeanNCD.lean` comment edit (no built `.lake` in the worktree); hygiene, build-coverage and live-manifest checks pass unchanged. |
| PY-3b | Follow-up, not started | | Repeated state reads wired through the scan (see PY-3b). Slice; only if a real model needs it. |
| LN-3 | **Done** | `32b2d2fa1` | Premise measured (the two `#check_failure` pins failed as "unexpected success" before the fix). `checkAssign`/`checkAssignF32` no longer take a destination-shape override; the clause body is the private `checkAssignClauses`, `checkAssignCore` mints only against the plan's own `outputShape`. |
| LN-4 | **Done** | `fc0b9a338` | Premise measured (`Y[i] := X[i]` with `X` shape `[2]`, one stored `7`, returned `[7,0]`). New `EvalError.inputBufferMismatch` (name, header, stored length) after `inputIsDefined`, before sizing, over used inputs in used-name order; two order pins. The `Compile.lean` closed list and the `PropertyOracle/Compare.lean` arm/variants/coverage row were forced by the compiler and the completeness gate. |
| LN-5 | **Done** | `6806c4ff2` | Premise measured (an `X`-plan packed `A`'s data when handed the `A`-plan's bindings). `packBodyOf`/`unpackBodyOf` take only plan and environment and derive their own bindings; `pack`/`unpack`/`pack32`/`unpack32`/`runPreparedDenseOf` lost their derivation. The unpack-of-a-raw-store shape loop was **not** added: the alternative the guide allowed was taken instead, and `unpackBodyOf`'s docstring now says the result store's tensors are trusted (arity only is checked). |
| LN-6 | **Done** | `2e7b884c7` | `wirePlan`, `WirePlanStep`, `readByLater` deleted (D6 default: delete); `interp`, named in their comment, does not exist. `RealizeTest` keeps its `realizeDom`/`codObj`/`routing` guards. |
| LN-2 | **Done: divergence measured and pinned** | `ea408ce2b` | `gcLinHist` with `Kn[0,0] = +inf`: plan `Y[.,1] = [0.5, 1]` (finite), reference NaN at exactly `Y[.,1]`. Pinned both ways in `NonlinCompileTest` next to the finite neighbour; the exception is written in the "Iverson causality" bullet of `Eval/Plan/AGENTS.md`. No executor changed. |
| (batch gates) | Two live manifests re-anchored | `87cf3d2f7` | Q9 (`checkAssignCore`'s dropped argument) and L2-19 (a ScatterCheckTest guard moved 77 to 82); both mutants rerun and killed, pins refreshed. Full `lake build`, lean drivers, sort-fence, build-coverage, hygiene (no new hits), sorry ledger, audit coverage: green. Golden: EMPTY DIFF (3907 hashes). `laws-mutants.py`: all 11 killed. |
| PY-7a | **Done** | `e66335d63` | Premise measured on both entry points (TL and `TensorProgram.to_morphism`): the 3x3 case returned the diagonal `[0,4,8]`, the 3x2 case failed inside einops. One helper, `_check_intermediate_axes`, called from both merge sites, raises `ValueError` when two distinct axis UIDs would merge and the prior axis appears in the same equation. Pins plus fresh-axes and same-axes controls; removing the program-side call fails both program pins. |
| PY-8 (scatter fill) | **Done** (D5 default: reject) | `637b6bcbb`, docs `d8c42cddf` | `TensorProxy.scatter` raises on non-zero `fill` with `reduce='sum'` (single owner of the option validation). Zero-fill sum still gives `[1,2,1]`; non-reducing custom fill unchanged. DSL guide and `papers/index_arithmetic.md` state the restriction. |
| PY-8 (ACSet type default) | **Done** | `7a5e43c22` | `_dt_fields` maps `None`/`Reals` to REALS and raises `TypeError` for any other unknown datatype. No fixture change. |
| PY-8 (diagram exit code) | **Done by deletion 2026-12-26** | | Premise was false: `minimum_working_example_tl_static.py` already exited 1 (four comparison failures, then `AttributeError: 'TensorProxy' object has no attribute 'selection'`), so the exit-code edit would change nothing; the script was stale against the current DSL and only docs referenced it. Deleted at the owner's decision; `minimum_working_example_tl.py` remains the example. |
| PY-8 (display fall-through) | **Done** | `f5511f119` | Premise measured: `display_category` on a bare `Scatter` returned `None`. A final arm now raises `NotImplementedError` naming the variant type; pin plus a `Reindex` neighbour in `tests/test_display_category.py`; removing the arm fails the pin; `display/AGENTS.md` updated. Rendering `Scatter` remains a separate design choice (not planned). |
| LN-7 | **Done**, follow-ups `63201a7d4` and slot hygiene | `3796d2bdd` | Plan records carry `storage` and `input_shapes`, read from the plan's own signature table; `run_plan_positional` and `run_named` refuse a wrong shape, an empty buffer, a dtype other than the record's storage and an `input_shapes` list of another length. Golden deliberately re-captured: 8 JAX driver-output hashes, no Lean-capture entry moved. The follow-up (`63201a7d4`) closed the parked guards: a record without the new keys is refused with a `ValueError` naming the key, `run_named` refuses an extra input name and a `required_inputs` set that is not a one-to-one cover of `input_slots`, and both LN-7 mutation manifests are registered as live (31 listed). The slot-hygiene change then moved the repeated-`input_slots` check into `_require_signature` (so the positional entry refuses it too) and made `run_named` refuse an input name repeated across `required_inputs` slots (both hand-edited-record gaps; Lean emits neither). Still parked: header-less node records (`run_assign`, `_run_scan_node`; trigger: a caller needs signatures on a store). Dropped, not parked: an einsum `forward` dtype check. The einsum lowering refuses binary32 by design (`einsumStorageAdmitted`; `jnp.einsum` is not bit-exact in binary32), so generated code never reaches the einsum runtime with float32, and the check would only guard a hand-run call. Reopen only if float32 einsum is actually pursued. |
| PY-6a | **Done** | `7b34ca30e`, `f4730c0b5`, `9997d5058`, `f0f700677`, docs `ae6c204cc` | Four rejections, 21 rejection cases (each failed before and after removing its guard), suite 477 to 512. (1) `_check_normalization_axis` (TensorLogic.py) raises `ValueError` for a non-trailing `NormAxis`; called from TL registration, scan finalization and `_split_nonlinearity`. (2) `_materialise_where_mask` (torch_compile.py) raises `ValueError` instead of warn-and-skip for unsized or unsupported (bare `int`) predicates; the RHS-factor warning for caller-supplied masks is unchanged. (3) `_compute_mask_alignment` raises `ValueError` for a predicate axis that is not an LHS axis (UID check). (4) `_reject_where_on_body` raises `NotImplementedError` for `where` on a sum, scan-sum or linear body. A constructor-level check broke three ACSet tests, so the guard sits at lowering. Controller check: a legal scan with a trailing norm axis still runs and a leading one raises. |
| PY-6b | **Done** | `52de86ca3`, `c3059ebf7`, `f0fdef1e7`, `b8dc6516c`, `8622c7781`, docs `7753d8141` | Suite 512 to 541. `_compute_mask_alignment` returns `(perm, missing)` and the mask gets a size-1 dim at each missing LHS position, so a predicate's axes may sit anywhere in the LHS (fixes the square `where=(i>0)` case PY-6a left silently wrong, plus 3x2 and middle-axis cases). `_nonlinearity_template` (TensorLogic.py) is the one place a nonlinearity becomes a template; `where` now works on sum, scan-sum and `.linear()` bodies (PY-6a's raise and `_reject_where_on_body` are gone). Two Torch helpers (`_register_where_masks`, `_align_where_mask`) serve both masked classes. Six hand mutants killed with the counts the plan predicted; controller re-ran the 3x3/3x2 repro (row 0 masked). Plan: `docs/superpowers/plans/2026-12-26-py6b-mask-alignment.md` (gitignored). Follow-up (branch py6b-tidy, merged 2026-12-26, suite 541 to 555): the plan's `?` cells are pinned (non-LHS axis rejected on multi-term sum, scan sum, scan one-expression and `.linear()` bodies; scan one-expression iteration axis rejected), scan `where` errors name the scan tensor instead of `<unnamed>` (six `_build_step_morph(None, ...)` sites now pass the name; `<unnamed>` remains for genuinely unnamed equations), and the transformer test note now says unmarked `normalize` runs per trailing row. Mutants killed: dropping the membership check fails 16 tests, passing `None` again fails the four name pins. The `.linear()`-inside-a-scan failure found there is measured and tracked in the PY-9 row. |
| PY-9 (scan argument routing) | **Done 2026-12-26** | `fcd37fca4`, `56f81ea2b`, `abe3b7e9e`, `40e23383f`, `51aa24384`, `5f9c31c9e` | Suite 555 to 593. The defect was wider than the three failures below: on main no scan with a caller-supplied loop-invariant tensor worked in any path, every state-free scan failed, and some bodies were silently wrong (`relu(A_l*G_l + H)`, coupled `relu(A_l*B_l + H)`, coupled `A_l*H + B_l*K`, coupled `relu(W*Z_l + K)` with a `.linear()` W); no Python RNN fixture with an invariant tensor existed. Repair (2 production files, about +170/-130): `_slot_names` records the step module's caller slots in factor order (`Scan.step_args`, replacing `step_state_deps`), `_l_position` returns None for an invariant (`Scan.step_x_l_positions` is one tuple per step module), `_at_step` indexes per-step inputs and passes invariants whole in the sequential, coupled and batched paths, `_recognize_affine` decomposes only a body with one state term and no `.linear()` weight (state-free scans run the sequential loop). Independent review ran 107 scan programs on main and the branch against plain-torch loops: 0 regressions, 54 fixed, and it found 4 silent wrong answers the repair had introduced where main raised; fixed by two loud `ValueError`s (one tensor read with the iteration axis at different positions inside one body, checked once in `_l_position`; a body tensor named like its scan's state proxy, checked once in `_strip_iter_axis_from_value`), the corpus rerun is 0 regressions and 0 silent-wrong. 22 hand mutants/pins across the batches. Parked at the time (all resolved in PY-10 except the last): an Iverson factor over the step axis was wrong on both; a transposed state read was accepted as affine and the transpose ignored; a base equation reading one tensor twice errored; `_init_coupled` lost its "all states in order" fallback; a proxy-named tensor in a scan base failed obscurely; three `papers/*.md` notes still quoted `step_state_deps`; nothing tested the pre-built `.recur()` path; reads at different `l` positions are rejected rather than supported (still parked, see PY-10). Original measurement, kept for the record: three failures in how a scan step's arguments are routed, all reproduced on main with no repository change: (a) state-independent recurrence with a `.linear()` weight: `_recognize_affine` counts the learned parameter `W` as a step input, so `b_positions=(0, 1)` while `step_xs` has one entry, and `_batch_module` raises `IndexError: tuple index out of range` (even with the index fixed, the composed bias returns a one-element tuple and the identity `A` would accumulate prior state the RHS never reads); (b) the same scan with `W` as a caller-supplied stored input: the batching path slices the loop-invariant `W` as if it had an iteration axis and `einsum` raises `RuntimeError` (subscript count 2 vs 1 dim); (c) state-dependent `softmax(W*G + H)` with `.linear()`: `AssertionError` in the linear input-shape check on the sequential path, while `softmax(H + W*G)` runs and matches plain Torch, so the sum's term order decides whether it works. A scan that never reads its own state is legal by contract (the recognizer handles zero reads), so it was repaired, not rejected. |
| PY-10 (scan leftovers) | **Done 2026-12-26 (parts A and B)** | A: `ef6ee5e75`, `73320c440`; B: `a306f0acb`, `bd3e0ea86`, `1b3df5d27`, `ac7feaf88`, `2c1930f18` | Suite 593 to 597. A1: a multiplicative Iverson factor over the iteration axis gave wrong numbers (the full `l` mask was materialised and summed every step); now a `ValueError` naming the scan, checked once in `_strip_iter_axis_from_value` (correct per-step masking needs wider routing, so rejection was chosen). A2: `_recognize_affine` accepted a transposed state read and ignored the transpose; it now requires the free state axes to align with the step output by position and UID, otherwise the correct sequential loop runs. Both mutants killed. The 107-program corpus (`/private/tmp/py9-review/`) was rerun by GPT and again by the controller: 85 unchanged, `t01` mismatch to match, `v10` mismatch to error, 0 regressions. Part B, suite 597 to 606: B1 `_build_scan_base` routes a base's reads by slot for the uncoupled and coupled scan (a base reading one tensor twice failed with an einsum size error or a `zip()` length error); B2 `_check_scan_proxy_names` is the one owner of the proxy-name rule for step and base; B3 two value pins for the public `.recur()` path (it already worked; the mutant that omits the state argument fails both); B4 `_init_coupled` raises `ValueError` when a coupled `Scan` lacks `step_args` per step module (no fallback restored); B5 three `papers/` notes carry a superseded line (8, 2 and 2 mentions). Controller reran the 107-program corpus on part B: 86 unchanged, 20 error on both, `u46` error to match, 0 regressions. Parked from Parts A and B: reads of one input at different `l` positions stay rejected (per-read positions would lift it, about 2 steps); an Iverson coefficient on the affine state term raised `StopIteration` (`v09`); a family of `EinopsError: Unknown axis ...` on rank-2 or batched matrix affine recurrences (`t03`, `u24`, `v26`, `u18`). Those five were resolved afterwards by the role-based affine fast path (below). |
| PY-10 part C (role-based affine fast path) | **Done 2026-12-26** | see `git log --grep "affine roles"` | Suite 606 to 633 (24 role-layout pins, 3 refusal-parity pins). The recognizer records one `AffineRole` per state position (SHARED, FREE, PAIRED, ROW, from axis UIDs) and `ConstructedScan` generates its three einsums from them, replacing the hard-coded `is_matrix` fork; the five corpus programs above now take the fast path (`u18` 1.8/1.1 ms against 17/14.5 ms sequential, i=64, l=512). The defect was wider than the five: main's matrix combine was hard-coded for a rank-1 state (`'ij,jk->ik'`, `'nij,j->ni'`), so every matrix recurrence over a state of rank 2 or more (a batch or second state axis beside a contracted one, e.g. `A[b,i,j,l]*H[b,j,l]`, `A[i,k,j]*H[j,k,l]`) also failed loudly; 9 further pinned programs were fixed: 5 such layouts, two more Iverson-only coefficients (`(k>0)*H[i,k,l]`, `(i>j)*H[j,l]`), a coefficient carrying only the out axis (`c[i,l]*H[j,l]`) and a repeated in axis (`A[i,k,j]*H[j,j,l]`). 14 hand mutants killed (M14, alignment by name, dies on an `AttributeError`, so it only proves the line runs). 107-program corpus: 87 unchanged, 5 fixed, 15 error on both, 0 regressions, 0 silent wrong. Dense-A memory is a documented property, no guard. Parked: `a[j,l]*H[j,l]+b[i,l]` and `H[j,l]+b[i,l]` fail in the sequential step (a sum term lacks an output axis; same error before and after, and the fast path declines them so the error is identical) (resolved by PY-11: they now broadcast); a state read of the wrong rank likewise; the transposed state read (`t01`) stays on the sequential loop; a vmap-over-free-axes variant, a memory guard and header-less node records are not built. |
| PY-11 (sum term lacking an output axis is broadcast) | **Done 2026-12-27** | see `git log --grep "broadcast a term"` | Decided by the owner: Python broadcasts, so it agrees with the Lean evaluator (`Eval/Contract.lean`, per-term Einstein scoping) and JAX `affineReference`; measured on `Y[i] := a[j]·X[j] + b[i]` (Lean Dense, `runPreparedDense` and the JAX affine runtime all give `[16, 26, 36]`; JAX `einsumOnly` refused with `uncoveredPosition` at that time; it now broadcasts an uncovered output position, see `git log --grep "einsumOnly broadcast"`). Python used to raise `EinopsError: Unknown axis y0 on right side of einsum` for any equation, scan or not. `ConstructedTensorEquation` now leaves an uncovered output axis out of the einsum and expands the result along it (`uncovered_degree_positions`); an axis with no concrete size raises a `ValueError`. Two `test_dsl_lowering_regressions.py` tests that pinned the refusal (the `normalize`/plain-sum `A[j,x] + C[j]` pair, which said to replace them with value assertions once sums broadcast) now assert the values; the affine recognizer still declines a state term lacking an output axis, so those scans run sequentially and correctly. Parked: a fast-path role for that case (see section 6). |
| PY-7b | **Deferred (D2 decided)** | | PY-7a is the contract. Revisit only when a real model needs a permuted read of a stored tensor; the workaround is fresh axes in the later equation. |
| PY-8 (rest) | Not started | | WebSocket sender and threaded `dom/cod` stay conditional on a caller that needs them. |

Pushed through `0f3b32222` (the Lean boundary batch, PY-7a and the first PY-8 items). The display fall-through fix and the D2 decision are on local `main` until the next push.

---

## 1. Ground rules for every package

These come from the repo's `CLAUDE.md`, `leanncd/docs/design_rules.md` and the slice-plan skill. They apply to
all work below.

1. **Worktree per branch.** Do the work in an isolated worktree (`EnterWorktree`, then
   `.claude/skills/new-slice/prepare-worktree.sh` for anything under `leanncd/`, which syncs the built `.lake`
   so Mathlib is never cold-built). **Never build Mathlib from source.** Check `git status --branch` after prep
   (a prep/LSP race can detach HEAD).
2. **Test first.** For each fix, write the failing test (or pin), see it fail for the stated reason, then fix.
   Keep the nearest *legal neighbour* as a passing control next to every refusal or fix (E1). A test that
   cannot fail when the logic changes is wrong (Rule 9).
3. **Process weight (slice-plan section 0).** Items marked **Direct** are small guard changes: no plan
   document, test-first, one commit each. Items marked **Slice** get a plan (one slice per plan, written
   only when the previous slice has landed).
4. **Scope (Rule 14).** If you find a side issue not listed here, record it in one line (what, whether the goal
   needs it, rough cost) and park it. Do not widen a package.
5. **Dispatch budget (Rule 6).** Any single agent dispatch: context peak at most about 250k tokens and at most
   about 60 turns. Split a package that would exceed that and say so in the report.
6. **Commit freely, merge locally, never push.** Merge a branch to local `main` only when the full gate is
   green (Python: the whole test suite; Lean: `leanncd/scripts/full-build.sh` green and a whole-branch review
   clean or adjudicated). Leave `main` ahead of `origin/main` and say so. Push only on an explicit request.
7. **Tool-call shape.** One simple command per Bash call, absolute paths, no chaining, no `cd`; use
   `/usr/bin/git -C <abs path>`. View with Read, search with a single `rg`, edit with Edit/Write.
8. **Do not change the UID contract.** Axis identity is by UID, never by name. `FreeNumeric`/`Numeric` hash by
   `uid._id` only. Never hand-edit a CSV fixture in `tests/cset_serialization/`; regenerate it.
9. **Lean rule checklist (Rule 15)** before any edit under `leanncd/LeanNCD/`: find the owner of the decision
   (A1/A2); no new `| _ =>` on closed families, no `getD` that invents a value, no placeholder (B3/B4/B6); every
   new constructor has a producer (B5); comments state the present contract with no slice IDs or history (D1);
   fixture plus nearest legal neighbour plus a mutant that fails it (E1/E2); update the AGENTS node and any moved
   numbers (D4). Gates: `check-hygiene.py` (may need `--update` after comment removal), `check-build-coverage.py`,
   `golden.sh`, `check-live-manifests.py`, `laws-mutants.py`, `full-build.sh`.

### Baseline commands

```
# Python (from the repo root, in the work branch)
uv run python tests/generate_cset_serialization.py     # once per fresh checkout; fixtures are gitignored
uv run pytest -q                                       # baseline at review: 432 passed, 1 unsized-Iverson warning
# Lean: see leanncd/AGENTS.md and the new-slice skill; full gate is leanncd/scripts/full-build.sh
```

Record the baseline test count before the first change in each branch and compare at the end.

---

## 2. Order of work (overview)

The Python and Lean tracks are independent and can run in parallel. Within a track the order matters.

| Phase | Package | Track | Weight | Branch / grouping |
|---|---|---|---|---|
| 0 | Baselines | both | none | record test counts, gate status |
| 1 | **PY-1** Numeric identity | Python | Direct (one dispatch, wide blast radius) | own branch |
| 1 | **LN-1** Lean documentation fix | Lean | Direct, docs-only | own branch |
| 2 | **PY-2** Softmax-only shift gate | Python | Direct | branch "py-quick" |
| 2 | **PY-3** Scan recurrence | Python | Direct | branch "py-quick" |
| 2 | **PY-4** Variadic addition | Python | Direct | branch "py-quick" |
| 2 | **PY-5** Negative affine index | Python | Direct | branch "py-quick" |
| 2 | **LN-2** Scan nonfinite pin and exception | Lean | Direct | branch "lean-boundaries" |
| 2 | **LN-3** Checked-assignment override | Lean | Direct | branch "lean-boundaries" |
| 2 | **LN-4** Reference buffer admission | Lean | Direct | branch "lean-boundaries" |
| 2 | **LN-5** Adapter bodies derive bindings | Lean | Direct | branch "lean-boundaries" |
| 2 | **LN-6** Delete `wirePlan` (optional) | Lean | Direct | branch "lean-boundaries" |
| 3 | **PY-6a** Normalization loud rejections | Python | Direct | own branch |
| 3 | **PY-6b** Normalization alignment | Python | Slice, after PY-6a | own branch |
| 3 | **PY-7a** Coordinate-identity guard | Python | Direct | own branch |
| 4 | **LN-7** JAX input signatures | Lean + JAX | Slice (marked golden recapture) | own branch |
| 4 | **PY-7b** Binder model redesign | Python | Slice, needs owner decision D2 | own branch |
| 4 | **PY-8** Minor Python items | Python | each Direct | separate small branches |
| parked | Lean routing, CSV robustness, strong-zero Iverson | Lean | n/a | see section 6 |

**Why this order.**
- PY-1 first: equality of numerics feeds every shape and size comparison. Fixing normalization or scan on top of
  a broken `==` means chasing phantom passes.
- PY-2 before PY-6: the shift-rule gate is a one-line fix that is also needed in the larger normalization slice.
- LN-1 is the cheapest high-value item and has no dependencies.
- Lean Direct fixes (LN-2 to LN-5) share a worktree and `full-build.sh` run, which is the expensive part. Batch
  them to pay for one gate, but keep one commit per item.
- LN-7 and PY-7b are the only items that need a design decision or a golden recapture. Do them last.
- Both of the features the review discusses (Naperian/generalized domains and complex datatypes) should not start
  before PY-1, PY-6, PY-7a and LN-7 land. They would otherwise build on lowering and export contracts that are
  known wrong. PY-7b is not a prerequisite: with D2 decided, PY-7a makes the silent wrong answer loud, and that
  is the contract the new features build on.

---

## 3. Python packages

All Python repros run from the repo root, for example
`PYTHONPATH=<worktree> uv run --directory <worktree> python <script>`. Helper used throughout (copy into tests):

```python
def run(tl, *inputs):
    mod = ConstructedModule.construct(tl.to_morphism())
    out = mod(*inputs)
    return out[0] if isinstance(out, tuple) else out
```

### PY-1 · Numeric identity (do first)

**Problem.** `Numeric.__eq__` ([data_structure/Numeric.py:38](../data_structure/Numeric.py)) compares
`numeric_hash()` values taken modulo `HASH_MODULO = 2**16 - 1 = 65535`. So a hash collision is an algebraic fact.
Reproduced consequences:

- `Integer(1) == Integer(65536)`, and `Integer(0) == Integer(65535)`.
- `Addition.template(a, Integer(65535))` drops the term as if it were the additive unit; `a ** 65535` collapses to
  `Integer(1)`; a dimension of 65536 compares equal to `Integer(1)` and would be dropped from products.
- `FreeNumeric(id) == FreeNumeric(id + 65535)` and `FreeNumeric(id) == Integer(id + 12435)`. Free IDs are random
  31-bit values, so accidental collisions become likely after a few hundred free numerics.
- **Division and powers are wrong:** `Power.numeric_hash` returns `hash(self) % HASH_MODULO`, and every `Numeric`
  subclass is `eq=False`, so it inherits the dataclass `__hash__` of the zero-field base class, which is the same
  constant for all instances. Therefore **all `Power` values compare equal**: `Power(a,2) == Power(b,3)`,
  `a/b == a/c` for distinct `b`, `c`, and `Integer(6)/Integer(2) == Integer(6)/Integer(3)`.

**Fix.** Keep the contract that structural identities hold: `a*b == b*a`, `a+a == 2*a`. Those rely on the
evaluate-a-hash approach for composites. So:

1. `Integer` vs `Integer`: compare `_value` exactly.
2. `FreeNumeric` vs `FreeNumeric`: compare `uid._id` (not `_name`; this is the d146fb6 rule).
3. Mixed leaf types (`FreeNumeric` vs `Integer`): `False`.
4. Composites (`Addition`, `Multiplication`, `Power`): keep the evaluation-by-hash comparison but with a large
   prime modulus (for example `2**61 - 1`) and a real `Power` hash: for an `Integer` exponent `n`, modular power
   of the base hash (`pow(h, n, M)`, which gives the modular inverse for negative `n` when invertible; decide and
   pin the behavior when `h % M == 0`); for a non-`Integer` exponent, a deterministic mix of both operand hashes.
5. Replace the direct `numeric_hash() == 0` / `== 1` tests in `Power.template` with exact equality against
   `Integer(0)` / `Integer(1)`.
6. State in a comment that composite equality is probabilistic evaluation, not structural equality. Do **not**
   replace it with structural equality: that would break `a*b == b*a` and `a+a == 2*a`, which the design relies on.
   Do **not** change the UID contract to solve the hash problem.

**Tests** (new file `tests/test_numeric.py`; none exists):

- `Integer(1) != Integer(65536)`; `Integer(0) != Integer(65535)`.
- `Integer(6)/Integer(2) != Integer(6)/Integer(3)`; `Power(a,2) != Power(b,3)`; `a/b != a/c` for `b != c`.
- Controls that must still pass: `a*b == b*a`, `a+a == 2*a`, `x/x`-style simplifications used by existing tests.
- `Addition.template(a, Integer(65535))` keeps both terms; `a ** 65535` is not `Integer(1)`.
- The existing named-to-unnamed ACSet round trip in `tests/test_acset_csv.py` must pass unchanged.

**Pitfalls.** Size equalities used by the compiler may change; run the full suite and regenerate the CSV fixtures
(generator, not by hand) and confirm no unexpected diff. The remaining probabilistic risk for composites should be
stated in writing, not hidden.

**Acceptance.** New tests pass; baseline suite count plus new tests, no regressions; fixture regeneration is clean.

### PY-2 · Shift rule applied only to softmax (one line)

**Problem.** `_register_entry` ([data_structure/TensorDSL.py:755](../data_structure/TensorDSL.py), the block
around 779-785) applies the softmax shift rule (drop terms constant along the normalization axis) for **any**
operator. Reproduced:

- `normalize(A[j,x] + C[j])` with `A = [[1,3]]*3`, `C = 1` returns `[.25,.75]`; correct is `[1/3, 2/3]`.
- A plain `Y[j,x] = A[j,x] + C[j]` with a norm-axis LHS silently drops `C`: `[1,3]` instead of `[2,4]`.

**Fix.** Run `_drop_norm_invariant_terms` only when the operator is `SoftMax`. Do not touch any other logic here;
PY-6 owns the rest of normalization.

**Tests.** The two cases above (failing first). Controls: softmax of the same expression still ignores the shift
(returns the same as without `C`); a normalization over an expression with no constant-along-axis term.

### PY-3 · Scan recurrence executes a different recurrence

**Problem.** Two separate root causes, both in `TensorDSL.py`.

1. *Repeated state factor.* `_strip_iter_axis_from_value.reorder` (about line 1000) collects state factors in a
   dict keyed by tensor name. `H[l]*H[l]` collapses to one factor; `H[l]+H[l]` crashes with an einops error.
2. *Outer operator dropped.* `_recognize_affine` (about line 1016) checks only each term's own operator, so
   `relu(H + Delta)` (a `SumExpr` with `relu` as its operator) is accepted as affine and the `relu` is lost. The
   slow path also loses it: the `SumExpr` rebuilt at about line 1014 omits `value.operator`.

Not a UID/axis-identity bug (tensors are identified by name throughout the DSL), and not the worker: the sequential
worker in `torch_compile.py` (about line 804) cannot restore information the lowering discarded. Do not rewrite it.

**Fix (a few lines, not a redesign).**
- Refuse the affine fast path unless the outer operator is identity.
- Pass `value.operator` through when rebuilding the `SumExpr` (about line 1014).
- Replace the name-keyed dict with an occurrence-preserving stable ordering (state factors first in canonical
  order, duplicates retained).
- **Unverified:** that the slow-path worker feeds the state tensor twice once both occurrences survive. Check this
  as the first step; if it does not, that is the second small fix.

**Tests** (each against a plain Torch loop as oracle; setup is in Appendix A.1):
- `H[i,0]=X[i]; H[i,l+1]=H[i,l]*H[i,l]` with `X=[2]` gives `[[2,4,16]]` (observed `[[2,2,2]]`).
- `H[i,l+1]=H[i,l]+H[i,l]` with `X=[2]` gives `[[2,4,8]]` (observed: crash).
- `H[i,l+1]=relu(H[i,l]+Delta[i,l])` with `X=[1]`, `Delta=[[-3,1]]` gives `[[1,0,1]]` (observed `[[1,-2,-1]]`).
- Controls: affine `H[i,l+1]=H[i,l]+Delta[i,l]` gives `[[1,-2,-1]]` (must still use the fast path; assert
  `_has_affine`); `relu(W[i,l]*H[i,l])` (existing test shape) unchanged;
  `test_scan_affine_fast_path_preserves_reference_recurrence` in `tests/test_torch_compile.py` stays green.

#### PY-3b · Repeated state reads in a recurrence (follow-up feature; not started)

PY-3 refuses `H*H`, `H + H` and `H*A + H*B` with `NotImplementedError` (`_strip_iter_axis_from_value`). Making them
work means the scan step must receive the state once per *occurrence*, not once per state tensor:

- **Where the contract lives.** `ConstructedScan` (`torch_compile.py`) calls the step with
  `(*all_current_states, *own_sliced_step_xs)`: one argument per state tensor. A step with two reads of `H` is a
  morphism with two `H` inputs, so the arity no longer matches.
- **Two designs to choose between.**
  1. *Duplicate at the boundary:* give `Scan` a per-state occurrence count and have `ConstructedScan` repeat the state
     argument that many times (and the affine-scan path needs the same treatment or must stay on the sequential path).
  2. *Duplicate inside the step:* wrap the step in a `pc.Rearrangement` whose `mapping` repeats the state index
     (`Rearrangement.apply` is `tuple(target[i] for i in mapping)`, so repeats are legal), keeping `ConstructedScan`
     unchanged. The cost is getting the typed domain objects right so composition type-checks.
- **Blast radius to check.** `Scan` (`data_structure/`), `ConstructedScan` and the associative-scan fast path
  (`torch_compile/`), ACSet export of scans (`acset/`), display, and `data_structure/AGENTS.md` (the "state may be read
  at most once" pitfall added by PY-3 must be removed or narrowed).
- **Tests.** Replace the two refusal tests in `tests/test_dsl_lowering_regressions.py` with value assertions against a
  plain torch loop: `H*H` with `X=[2]` gives `[[2,4,16]]`; `H + H` gives `[[2,4,8]]`; `H*A + H*B` against a loop;
  keep `relu(H + Delta)` and the affine fast-path control. Add a coupled-scan case with a repeated read.
- **Weight and trigger.** Slice (needs a plan). Do it only if a real model needs a squared or self-additive state;
  until then the loud refusal is the contract.

### PY-4 · Three-term addition

**Problem.** `torch_compile.py:507` registers `ConstructedModule.add_function(ops.AdditionOp, lambda x, y: x + y)`,
but the IR already builds an n-input `AdditionOp` (`TensorDSL.py` about 562-567). `A[i]+B[i]+C[i]` raises
`TypeError`.

**Fix.** Register a variadic handler: `lambda *xs: functools.reduce(operator.add, xs)`. No IR or contract change;
the review's "arity contract" framing is overstated.

**Test.** `Y[i] = A[i] + B[i] + C[i]` with `[1,2]`, `[10,20]`, `[100,200]` gives `[111,222]` (distinct values, so
a dropped operand is caught). Control: the two-term sum `[11,22]`.

### PY-5 · Negative affine read wraps silently

**Problem.** `Y[i] = X[i-1]` with an undeclared `X` returns `[40,10,20,30]` for `X=[10,20,30,40]`: the read at
`-1` wraps around. The docstring of `_check_gather_bounds` (`TensorDSL.py` about line 652) and the one on
`ConstructedReindex` (`torch_compile.py` about line 225) both say out-of-range reads raise. They do not for
negative indices.

**Fix.** The lower bound depends only on the fan-out sizes, so check it at build time even when the input extent
is undeclared (about three lines). Keep the upper-bound check as it is. Raise a clear error.

**Test.** The case above raises; control: `Y[i] = X[i]` and a declared-size read `X[i+1]` over a larger `X` still
work. If the owner wants padded semantics instead (a legal out-of-domain read returning zero), that is a different
feature; raise, do not pad.

### PY-6 · Normalization alignment (split into PY-6a and PY-6b, decided 2026-12-26)

Re-measured on `adc794949` (after PY-2). Defects (Appendix A.3):

| Case | Observed on current main | Expected |
|---|---|---|
| `normalize(X[i,j], where=(i>0))`, sized 3x2 | size-mismatch `RuntimeError` (mask lands on the trailing dim) | `[[0,0],[.5,.5],[.5,.5]]` |
| same, unsized axes | warns, returns unmasked | same as above |
| same on a **square** 3x3 | **silently masks column j instead of row i** (zeros at (0,0),(1,0),(2,0)) | row 0 masked |
| softmax/normalize with the norm axis first, 2x3 ones | `1/3` (silent) | `1/2` |
| `softmax(A[j,x]+B[j,x], where=(x>0))`, and the same with `normalize` | `where` silently dropped | `[[0,1],[0,1]]` |
| `normalize(A[j,x] + C[j])`, `A[j,x] + C[j]` | now **raise** `EinopsError` (PY-2); no longer silent | loud is the contract |
| sized predicate on an axis the body does not have (`where=(k>zero)`) | extent differs: confusing Torch `RuntimeError`; extent equal: **silently masks and adds a dimension** (output rank changes) | loud rejection |

In the repros `where` needs `IversonConst(Integer(0))` on the right of the comparison. A bare integer
(`where=(x>0)`) warns and skips because the Iverson node type `int` is not materializable, not because the axis is
unsized. Say so in the test comments.

**Root causes.**
1. `_compute_mask_alignment` (`TensorLogic.py` about 187-225) assumes missing axes are *leading* and uses
   `unsqueeze(0)`. The same forward logic is duplicated in `ConstructedMaskedSoftMax` and
   `ConstructedMaskedNormalize` (`torch_compile.py` about 587-691).
2. The normalization-axis mark (`NormAxis`) is not used at lowering. It is consulted only by
   `_drop_norm_invariant_terms` and ACSet export. Normalization runs over whatever axis the template's
   displacement picks (the last).
3. Three copies of "apply the nonlinearity": single-expression lowering (`TensorLogic.py` about 265),
   `_build_sum_morphism` (`TensorDSL.py` about 533-575, which discards `where`), and `_build_linear_morphism`
   (about 520-530, which also discards it). This is an owner-per-decision (A1) failure.
4. Masks that cannot be materialized are skipped with only a warning.

Measured facts behind the root causes: lowering never consults `NormAxis` to choose the Torch dimension (it comes
from the compiled template's displacement, always the trailing axis); `_compute_mask_alignment` returns only a count
of missing leading axes and does not validate the predicate's axes; `_apply_sum_nonlinearity` (also used by scan
sums) and the activation branch of `_build_linear_morphism` use plain templates and never see `where`. An existing
transformer test comment says unmarked `normalize` is global; it normalizes per trailing row (flag, do not fix here).

**PY-6a (Direct; fail loudly, change nothing else).**
- Raise when a `NormAxis` of a softmax/normalize equation is not the trailing LHS axis.
- Raise when a `where` mask cannot be materialized (replaces the two warn-and-skip paths in
  `ConstructedMaskedSoftMax` / `ConstructedMaskedNormalize`).
- Raise when a predicate uses an axis that is not an LHS axis of its equation (closes the silent rank change).
- Raise `NotImplementedError` when `where` reaches a sum or linear body that cannot apply it, until PY-6b.
- Legal neighbours: unmarked and trailing-marked normalization, the causal mask on LHS axes, softmax/normalize over a
  product (contraction) body with `where`.

**PY-6b (Slice, plan after PY-6a lands).**
- One owner (the existing `_split_nonlinearity` logic is the natural home) for choosing the normalization axis and
  aligning the mask; route all three lowering paths through it.
- Mask alignment handles permutation and singleton insertion instead of assuming a leading axis; remove the
  duplicated leading-axis logic in the two Torch masked classes.
- Masked sums and masked linear bodies work (they raise after PY-6a).
- Add real support for a non-trailing norm axis only if an example needs it.
- Pin rectangular and square cases, masked sums, and a scalar shift that must affect `normalize` but not `softmax`.

### PY-7 · Coordinate identity

**Problem.** `TL._build_rhs_morphism` (`TensorDSL.py` about 395-429) merges a stored tensor's earlier axes with the
current equation's axes in the shared `self._ctx`; `TensorProgram.to_morphism` (`TensorLogic.py` about 337-402)
has a second copy. The comment near `TensorLogic.py:307` assumes each equation is built with fresh `Axis` objects,
but many tests reuse axes, so reuse is supported usage. When one equation reads a stored tensor with permuted
axes, the merge joins two different axes.

Reproduced (Appendix A.2), with `X` a `3x2` or `3x3` tensor:

- Loud: `A[i,j]=X[i,j]; Y[i,j]=A[j,i]` on 3x2 fails inside Einops (repeated input label, unknown output label).
- **Silent:** `A[i,j]=X[i,j]; Y[i]=A[j,i]` on 3x3 returns the diagonal `[0,4,8]`, not the column sums `[9,12,15]`.
- Control: the same programs with fresh axes per equation give the correct result.

**PY-7a (Direct, first).** Add a fail-loud guard: raise if the merge would join two different axes that both
appear in the same equation. This turns the silent form into a loud one. Tests: the silent column-sum case raises
a clear error; fresh-axes controls and the existing tests still pass; a permuted read where both dimensions have
equal size.

**PY-7b (Slice; deferred, D2 decided 2026-12-26).** Not scheduled: PY-7a is the contract, and the workaround for a
permuted read of a stored tensor is fresh axes in the later equation. Start it only when a real model needs the
permuted read. If it is started: keep storage extents and equation binders separate: a single owner
for this logic instead of two copies, because composition currently *depends* on the axis merging. Pin a rectangular transpose and its intentional-diagonal neighbour through the
public DSL and Torch.
*Not checked:* the `to_program()` path; test both entry points.

### PY-8 · Minor Python items (file separately; not a cleanup campaign)

| Item | Finding | Action |
|---|---|---|
| Scatter fill | `tl.Y.scatter(fill=-1.0, reduce='sum'); Y[i+j]=X[i,j]` on ones(2,2) returns `[0,1,0]`, expected `[1,2,1]`: `torch.full(fill)` then `index_put_(accumulate=True)` (`torch_compile.py` about 281-286) adds fill to occupied cells. Only with `reduce='sum'` and non-zero `fill`. | Reject non-zero fill with `reduce='sum'`, or accumulate into zeros and fill only uncovered cells. Owner decision D5. |
| Threaded `dom/cod` | `ThreadedComposed.dom()` on a scan raises `AttributeError: 'Scan' object has no attribute 'dom'` (works for plain programs). Callers not traced. | First find a caller that hits it; fix only if one exists. |
| Diagram tool exit code | `minimum_working_example_tl_static.py` (about 229-230) ignores `verify()`'s result. | `sys.exit(0 if verify() else 1)`. Source-only. |
| WebSocket sender | `websocket_transfer/websockets_transfer.py` (about 163) catches everything and prints. | Change only if a script depends on the send succeeding. Source-only. |
| ACSet type default | `acset/convert.py` (about 21-27) maps an unknown datatype to REALS (design rule B4 pattern). Latent: only Reals, Bool, Natural exist. | Raise on unknown types. Elevate before complex datatypes. |

---

## 4. Lean packages

Preparation for every Lean package: read `leanncd/AGENTS.md` ("what is and is not proved") and the relevant
subsystem AGENTS node; read `leanncd/docs/design_rules.md` for the rules cited. Every package starts by writing the
failing test that confirms the premise, since the premises below come from source reading only.

### LN-1 · Documentation fix (Direct, docs-only; do early)

Make the Lean public docs match the theorems and the test boundary:

- `leanncd/LeanNCD.lean`: the module overview (about lines 65-66, 91-92, 99-104) still says "[body deferred]",
  "[extraction deferred]", "round-trip CSV against Python today", and lists the Bridge bodies among staged
  sorries. `LeanNCD.lean` stopped importing Bridge (stage B6), and `Bridge/AGENTS.md` itself calls that list
  stale.
- `leanncd/LeanNCD/Bridge/AGENTS.md` (about line 17) labels the conditional in-memory codec theorem "DSL-path and
  CSV-path agree", while lines 55 and 63 of the same file deny Python-CSV fidelity. Use the theorem statements
  (the agreement theorem additionally assumes `WellShaped` and replays the same realization after an in-memory
  encode/decode; it proves neither CSV/Python interop nor native execution agreement).
- Narrow the public CSV claims here (the Lean CSV reader accepts malformed headers/Booleans; the encoder does not
  quote strings; the synthetic decoder can invent defaults). The encoder-image theorem stays. This replaces filing
  separate CSV items (decision D11/E11: do not extend).

Optional second pass, same branch, separate commits (each is routine):
- Mark `papers/NaperianTypingIntegrationPlan.md` as a dated routing/graded-action record and link to
  `leanncd/docs/plan_ir_design.md` (the current roadmap) and the complex-admission boundary; do not rewrite the
  research record into a second roadmap. Mark the dated status in `leanncd/experiments/indexed_execution/AGENTS.md`
  as historical.
- Add a short support/verification matrix and runnable quickstart to the root `README.md`,
  `leanncd/AGENTS.md` and `leanncd/jax_emit/README.md`; put the Python clean-checkout fixture step next to the test
  command (currently only in `tests/AGENTS.md`).
- Repair the seven broken relative links in `leanncd/jax_emit/README.md` (first at about line 568; each goes one
  parent too far) and put "what runs today" before the change log. *Check first with a link scan*: the review
  counted 188 relative links over 29 active documents.

**Acceptance.** Docs only; run the hygiene check; no code change in the diff.

### LN-2 · Scan nonfinite divergence: pin and written exception (Direct)

**Finding (revised).** The guard builder `termCausalityGuards` (`Eval/Plan/Scan.lean` about 369) admits an Iverson
guard when the read is bare and the captured state's initial value is absorbed; its docstring (about 358-362)
says annihilation is conditional on the initializer. It never claims an unconditional IEEE annihilator. The
executors differ in observation model:

- Dense (`Eval/Plan/Dense.lean` about 161-167), the reference's gather (`Eval/Gather.lean` about 94) and the JAX
  runtime (`jax_emit/evalplan_affine_runtime.py` about 277) all treat Iverson as a plain scalar (no short-circuit).
- Dense and JAX read the **pre-step snapshot** of state (runtime about line 716). The reference publishes each
  state write into `stepEnv` within the step (`Eval/Scan.lean` about 476).

So under a guard such as `[s <= t]`, the guard-false cell holds the absorbed initializer in the plan but the
same-step write in the reference. The two agree on finite or normal data. They can differ only for abnormal state
values (real +-infinity or NaN; +infinity in a max-plus state; -infinity in a min-plus state). Legitimate tropical
infinities are absorbed.

The review's "executed" output `[0,1,inf]` is the correct *plan* answer (R[2] = H[0] + H[1] = 1 + inf). The real
defect is that the plan and the reference are never compared on that input.

A production-shaped candidate already exists: the accepted source pin `gcLinHist`
(`test/Eval/Plan/NonlinCompileTest.lean` about 709-717). A nonfinite `Kn[0,.]` should make the reference NaN at
`Y[.,1]` while the plan stays finite. This is an inference; measure it first.

**Do.**
1. Add a source-level pin: `gcLinHist` with `Kn[0,0] = +inf`, asserting plan finite and reference NaN at
   `Y[.,1]`, next to the finite neighbour. Include a mutant that fails it (E1/E2).
2. Record a written exception in the "Iverson causality" bullet of `leanncd/LeanNCD/Eval/Plan/AGENTS.md`:
   agreement holds only when guard-false cells hold values the reader's annihilator absorbs.
3. If the measurement in step 1 does **not** diverge, record that instead and drop the exception text.

**Do not.** Refuse the certificate (this deletes `gcLinHist` and `gcDpPrefix`, the Iverson-guard feature);
change reference visibility without first measuring same-step state reads (E4); short-circuit ordinary
multiplication globally. Making a false Iverson a strong zero in all three executors is a later owner decision
(D1), and would need a golden check because the sign of `0 x negative` could change bytes.

### LN-3 · Checked assignment: stop minting override evidence (Direct)

**Finding (verified by reading).** `checkAssign` and `checkAssignF32` (`Eval/Plan/Check.lean` about 329 and 344)
are public and take `destSigShape? : Option (Array Nat)`. With `some`, the returned `CheckedAssignPlan` has an
`outputShape` of `[3]` against a destination signature of `[6]`. `runDenseAssignAtOf` (`Eval/Plan/Dense.lean`
about 188-196) then returns the `[3]` tensor without placing it. This contradicts the module's own design note on
`CheckedScatterPlan` (about 366-370): handing compute-half evidence to `runDenseAssign` is the silent
wrong-answer failure. Only `checkScatterCore` (about 458) and one test (`ScatterCheckTest.lean` about 52-59) pass
`some`; `Block.lean` and `Executable.lean` pass `none`.

**Fix (simplest form).** Drop the parameter from both public wrappers. Split `checkAssignCore` into a body that
returns `Unit` (takes the destination shape; used by `checkScatterCore`) and a minting entry that always uses
`outputShape`. Rewrite the existing fixture (`ScatterCheckTest.lean` about line 53) to go through `checkScatter`.

**Tests.** Mutant: make `checkScatterCore` pass `none`; the existing line-59 pin must catch it. Pin direct checks
at both precisions, plus the legal `[3] -> [6]` scatter as the nearest neighbour. Grep callers before the
signature change (a known pitfall: signature changes without a caller grep break elsewhere).

### LN-4 · Reference admission: malformed buffers (Direct)

**Finding (verified by reading).** The reference evaluator sizes from tensor headers (`Eval/Eval.lean`
`evalScheduledCore`, about 127-146); a cell lookup defaults missing storage to `0.0` (`Eval/Tensor.lean` about
line 68, `get!`); the gather bounds check is against the header only (`Eval/Gather.lean` about 51-54). For
`Y[i] := X[i]`, an `X` of shape `[2]` with a single stored `7` returns `[7,0]`; the checked execution path rejects
it and accepts the correctly sized `[7,0]`. The fallback is distinct from legal out-of-bounds *coordinate*
padding, which must stay.

**Fix.** One buffer-length admission check just before `sizeSchedule`, using the shared `DenseTensor.sizeOf`, with
a new `EvalError` constructor that has a producer (B5). Keep the two value loops independent (A4). Preserve the
established first-error order (B7); add an order pin.

**Tests.** The malformed buffer is rejected; the valid `[7,0]` is accepted; a genuinely out-of-domain padded read
still returns the padded value.

### LN-5 · Adapter bodies derive their own bindings (Direct)

**Finding (verified by reading).** `packBodyOf` and `unpackBodyOf` (`Eval/Plan/Adapter.lean` about 92 and 189) are
public and take a `PreparedPlan` plus an independent `CheckedPreparedBindings`, whose evidence records no source
plan (`Eval/Plan/Prepared.lean` about 196-198). Two plans with the same shapes and slots but different names can be
cross-paired. `private` is not an option: `Adapter32.lean` calls the bodies from another file. Unpack of a raw
store also checks slot count, not shape or storage.

**Fix.** Delete the `checked` parameter and derive it inside each body via `checkPreparedBindings plan`, which
cannot fail for a `PreparedPlan`. For the raw store, either document that unpack trusts the caller or add one
shape loop against `tensorSigs`. The class of fix is consistent with the owner's earlier FW1 fixtures
(`test/Eval/Plan/AdapterTest.lean` about 705 onwards).

**Tests.** A same-shape, different-name cross-pair that no longer compiles (or is refused), not merely a
precision mismatch. Nearest neighbour: the ordinary wrapper pairing still works.

### LN-6 · Delete `wirePlan` (optional, Direct)

`wirePlan` (`Bridge/Realize.lean`, about line 94) is a legacy observer that records only the first output of a
multi-output scan; its only consumer is `test/Bridge/RealizeTest.lean`. Delete it and its test rather than grow a
second wiring interpreter. Skip if the owner prefers to keep it (D6). This is the only worthwhile action from the
categorical-routing finding.

### LN-7 · JAX input signatures (Slice; last)

**Finding (verified by reading; worse than the review).** The serialized record carries slots, not the checked
signatures (`jax_emit/PlanRec.lean` about 52-56 and 137-140). `run_plan_positional`
(`jax_emit/evalplan_affine_runtime.py` about 743-755) checks only the positional count. `_run_term` flattens with
`jnp.reshape(source, (-1,))` and gathers by precomputed flat indices (about 280-294), so a wrong shape with the
same element count is silently reinterpreted, and an empty buffer becomes zeros. The review's zero-node example
(the same record accepted with `(2,)/float32` and `(1,2)/float64`) is the mild form. Local main already fixed the
arity defect (missing and extra positions raise `ValueError`); the signature and precision hole remains.

The review's "decide specialization vs parametric" is already settled: the flat tables bake the checked shapes in,
so records are specializations.

**Plan (needs its own plan document).**
- Emit ordered input signatures (shape, dtype) and the storage kind in the record; assert them at both runtime
  entry points. Keep the caller's `dtype` argument and assert it matches.
- Do not infer the contract from the consumer's index tables.
- Pins: zero-node and same-element-count wrong-shape cases alongside a numerical contraction in both precisions.
- This changes every record, so it needs a **marked golden recapture**. Run the pre-L1 JAX baseline runners before
  and after.
- Schedule before any generalized-domain or complex JAX work.

---

## 5. Decisions the owner must make

| ID | Question | Needed by | Default if unanswered |
|---|---|---|---|
| D1 | Should a false Iverson factor be a *strong zero* in all three executors (Dense, reference, JAX), making the reference a total oracle on nonfinite inputs? Costs a slice and a golden check. | after LN-2 | No: document the precondition (LN-2) and stop |
| D2 | What is the binder model for stored-tensor reads in the Python DSL (storage extents versus equation binders)? | before PY-7b | **Decided 2026-12-26: only PY-7a (the guard) is the contract.** PY-7b is deferred until a real model needs a permuted read of a stored tensor. Until then the workaround is a fresh set of axes in the later equation, which gives the correct result today. |
| D3 | Composite numeric equality stays probabilistic (large prime modulus), as long as it is documented? | PY-1 | Yes |
| D4 | Does the owner want the JAX record to stay a specialization (assert signatures) rather than become parametric? | before LN-7 | Specialization |
| D5 | Scatter fill with `reduce='sum'`: reject, or fix so fill applies only to uncovered cells? | PY-8 | Reject |
| D6 | Delete `wirePlan`? | LN-6 | Delete |

---

## 6. Parked or dropped (with reasons)

- **Lean categorical routing** (rank-one scatter output versus rank-zero route port; `WellFormed` without
  `WellShaped`; public routing trusts caller-owned schedule caches). `Bridge` and `Acset` sit in the nondefault
  `CategoricalSpec` library labelled historical (`lakefile.toml` about 148-160). The scatter rank divergence is
  already pinned (`test/DSL/Pipeline/RoutePlanDifferentialTest.lean` about 149-156, "if route is fixed, change this
  to an equality"); the `WellShaped` requirement is a documented contract (`Bridge/AGENTS.md` about line 50). The
  two new observations (a one-row read matrix on a rank-zero port; cache trust) are P3. Revisit only if a real
  consumer of the route appears. Do not start the parked graded-action or codec work.
- **Lean CSV robustness** (malformed headers/Booleans accepted, unquoted encoding, synthetic decoder defaults).
  Already decided (D11/E11, recorded B4 exception). Narrow the claims in LN-1; add diagnostics and schema
  validation only before accepting external CSV as a supported feature.
- **"Refuse the guarded-causality proof"** (the review's first option for the scan finding): rejected, see LN-2.
- **Review item "decide JAX specialization vs parametric":** already decided, see LN-7.
- **Naperian/generalized domains and complex datatypes:** feature work, not fixes. Their sequencing: do not start
  before PY-1, PY-6, PY-7 and LN-7 (see section 2). The review's feature-readiness section (prepared-time finite
  domains first; scalar domain, storage precision and operation capability defined independently for complex)
  remains the right starting point and is not restated here.
- **Python-only limitations (accepted, 2026-12-27)**. These are accepted: not fixed because the Python DSL
  is being deprecated in favour of Lean and the JAX renderer. Reopen only if the owner reverses the
  deprecation decision or a real Python model needs it.
  - After `tl.W.linear(j, k)`, `Y[i,k] = W[k,j]*X[j]` silently returns `(4,)` instead of `(3, 4)` when
    `i` has extent 3 and `k` has extent 4. With `W` as an ordinary tensor, Lean Dense and JAX `einsumOnly`
    (eager and JIT) were measured returning the same correctly broadcast `(3, 4)` output.
  - Adding `b[i,k]` to that `.linear()` term fails during DSL assignment with
    `AttributeError: 'Linear' object has no attribute 'operator'`. The ordinary-weight sum was measured
    succeeding in Lean Dense and JAX `einsumOnly` (eager and JIT), with identical `(3, 4)` results.
  - `_recognize_affine` declines a scan whose state term lacks an output axis, as in
    `H[i,l+1] = H[j,l] + b[i,l]`. The result matches a plain loop exactly in the measured case, but Python
    uses the sequential loop with O(N) steps. This is a limitation of the Python fast-path recognizer,
    not a numerical error; Lean and JAX scan performance was not measured for this case.
  - For `H[i,l+1] = (i>j)*H[j,l] + b[i,l]` with `float64` inputs, the affine fast path returns a `float64`
    tensor. Forcing the sequential path leaves a `float32` Iverson buffer and raises
    `RuntimeError: expected scalar type Double but found Float`. Converting the sequential module with
    `.double()` makes its result match the fast path. Lean and JAX do not use those PyTorch buffers;
    the distinction follows from their execution paths, not from a run of this exact scan there.

---

## 7. Per-package completion checklist

For each package, before merging to local `main`:

1. Failing test seen failing for the stated reason, then passing; nearest legal neighbour present.
2. Python: full `uv run pytest -q` green with the baseline count plus the new tests; CSV fixtures regenerated by
   the generator with no unexpected diff. Lean: `leanncd/scripts/full-build.sh` green; golden EMPTY (or a marked
   recapture, LN-7 only); `check-hygiene.py`, `check-live-manifests.py` green.
3. AGENTS node updated where a contract changed (D4: `data_structure/AGENTS.md`, `torch_compile/AGENTS.md`,
   `leanncd/LeanNCD/Eval/Plan/AGENTS.md`, `Bridge/AGENTS.md`); the intent layer is updated inside the change, not
   after.
4. Report states anything skipped or unverified (Rule 12). In particular for Lean packages say the premise was
   measured, not assumed.
5. Merge to local `main`, delete the branch, remove the worktree. Do not push.

---

## Appendix A · Python reproductions

Each reproduces on the review baseline. Imports used: `from data_structure.TensorDSL import TL, axes,
real_axis, norm_axis, relu, softmax, normalize`; `from data_structure.TensorExpr import IversonConst`;
`from data_structure.Numeric import Integer, FreeNumeric, Power`; `from torch_compile.torch_compile import
ConstructedModule`; `zero = IversonConst(Integer(0))`. `run` is the helper at the top of section 3.

### A.1 Scan

```python
def sq():            # H[i,0]=X[i]; H[i,l+1]=H[i,l]*H[i,l]; X=[2]   expected [[2,4,16]]  observed [[2,2,2]]
    i = real_axis('i', 1); l = real_axis('l', 2)
    tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = tl.H[i, l] * tl.H[i, l]; return tl
def hh():            # H[i,l+1]=H[i,l]+H[i,l]; X=[2]   expected [[2,4,8]]  observed: einops error
    ...  # same, with  tl.H[i, l] + tl.H[i, l]
def rl():            # relu(H+Delta); X=[1], Delta=[[-3,1]]  expected [[1,0,1]]  observed [[1,-2,-1]]
    i = real_axis('i', 1); l = real_axis('l', 2)
    tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = relu(tl.H[i, l] + tl.Delta[i, l]); return tl
```

### A.2 Coordinate identity

```python
X33 = torch.arange(9, dtype=torch.float32).reshape(3, 3)
i, j = axes('i j')
tl = TL(); tl.A[i, j] = tl.X[i, j]; tl.Y[i] = tl.A[j, i]     # silent: [0,4,8]; expected column sums [9,12,15]
# loud form (3x2 input):  tl.Y[i, j] = tl.A[j, i]            # einops: repeated input label / unknown output label
# control: fresh axes (i2, j2 = axes('i j')) for the second equation give the correct result
```

### A.3 Normalization

```python
i = real_axis('i', 3); j = norm_axis('j', 2)
tl = TL(); tl.Y[i, j] = normalize(tl.X[i, j], where=(i > zero))   # ones(3,2): size-mismatch error
# unsized (real_axis('i'), norm_axis('j')): warning, unmasked result
# square (norm_axis('j', 3), ones(3,3)): silently masks a column
x = norm_axis('x', 2); j = real_axis('j', 3)
tl = TL(); tl.Y[x, j] = softmax(tl.X[x, j])                        # ones(2,3): 1/3, expected 1/2
j = real_axis('j', 3); x = norm_axis('x', 2)
tl = TL(); tl.Y[j, x] = normalize(tl.A[j, x] + tl.C[j])            # A=[[1,3]]*3, C=1: [.25,.75], expected [1/3,2/3]
tl = TL(); tl.Y[j, x] = tl.A[j, x] + tl.C[j]                       # plain sum drops C: [1,3], expected [2,4]
j = real_axis('j', 2); x = norm_axis('x', 2)
tl = TL(); tl.Y[j, x] = softmax(tl.A[j, x] + tl.B[j, x], where=(x > zero))   # zeros: where dropped
```

### A.4 Numeric identity

```python
Integer(1) == Integer(65536)                                   # True
Integer(0) == Integer(65535)                                   # True
Integer(6) / Integer(2) == Integer(6) / Integer(3)             # True   (all Power values compare equal)
a = FreeNumeric(); b = FreeNumeric(); c = FreeNumeric()
a / b == a / c                                                 # True although b != c
Power(a, Integer(2)) == Power(b, Integer(3))                   # True
```

### A.5 Addition, negative index, scatter fill

```python
i = real_axis('i', 2); tl = TL(); tl.Y[i] = tl.A[i] + tl.B[i] + tl.C[i]   # TypeError (binary-only handler)
i = real_axis('i', 4); tl = TL(); tl.Y[i] = tl.X[i - 1]                   # X=[10,20,30,40] -> [40,10,20,30]
i = real_axis('i', 2); j = real_axis('j', 2)
tl = TL(); tl.Y.scatter(fill=-1.0, reduce='sum'); tl.Y[i + j] = tl.X[i, j]   # ones(2,2) -> [0,1,0], expected [1,2,1]
```

## Appendix B · What was and was not verified

- **Reproduced by execution (Python):** PY-1, PY-2, PY-3, PY-4, PY-5, PY-6, PY-7 (loud and silent forms), scatter
  fill, and the `dom()` failure on a scan.
- **Source-read only (Python):** diagram-tool exit code, WebSocket sender, ACSet default; the slow-path worker with
  two state occurrences; the `to_program()` coordinate-identity path; callers of threaded `dom/cod`.
- **Source-read only (Lean, every item):** LN-1 to LN-7. No Lean build, evaluation, JAX execution, golden or
  mutation run was done for the guide. The `gcLinHist` divergence and JAX's behavior on out-of-range gathers are
  inferences that the first test of LN-2 and LN-7 will confirm or refute.
- **Review-baseline measurements** (from the review, not re-run here): 432 Python tests pass; full Lean gate
  passed; golden empty diff on 3,907 hashes; 29/29 live manifests green for anchor/expect validation only.
