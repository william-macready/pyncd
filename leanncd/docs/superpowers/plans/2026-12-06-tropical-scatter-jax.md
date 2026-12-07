# Tropical (Max-plus and Min-plus) and Boolean-source Scatter on the JAX Bridge: Implementation Plan (Slice A)

> **Executor: GPT, patch by patch.** Every production, test, fixture, manifest and doc change ships as a patch that was applied, built and verified on a prototype; you re-apply it UNMODIFIED and verify it, you never re-derive or edit it. Every command below is a plain, separate shell command. Steps use checkbox syntax; tick them in your own notes, not in this file.

**Process path: FULL.** Why: a new capability on a soundness surface (the JAX scatter gate `checkJaxScatterSupport` in `leanncd/LeanNCD/Eval/Plan/Executable.lean` and the scatter fold of the Python runtime), four dependent tasks, 4 new Lean and 6 new Python mutants, five rewritten Lean manifests and one rewritten Python manifest, and JAX runs in both precisions. Authoring followed `slice-plan` section 6: audit, prototype dispatches P1..P4 on branch `proto-tropical-scatter`, then this write-up from artifacts only.

**Goal.** Max-plus AND min-plus scatter (`Out[2*i] := maxreduce(...)` / `minreduce(...)`), and scatter compute halves that read a Boolean (`predicate`) source under a tropical OR a real statement, render on the JAX bridge (`affineReference`, ordered mode) and run bit-identically to the Lean reference worker in binary64 and binary32. Before this slice the plan layer and the Lean reference already ran these scatters, but `checkJaxScatterSupport` graded every scatter under the default `.realOnly` profile and the runtime's `_run_scatter_node` raised `ValueError("scatter requires real algebra")`. After it: the gate takes a `JaxRenderProfile` (default `.realOnly`, unchanged for every other caller) and the render path passes `.booleanReach`; a closing destination check refuses any non-real destination under every profile; the runtime seeds unwritten cells with the node algebra's `reduce_id` and folds collisions with its `reduce_op`; the scatter differential grows from 10 + 5 to 19 + 14 fixtures.

**Deliberately NOT done (owner, Rule 14).**
- **Slice B: Boolean DESTINATION scatter** (planned only after this slice lands, CLAUDE.md Rule 13). Entry conditions are in the record's "Slice B entry conditions": lift `CapabilityError.predicateScatterDest` (`capabilityPreflight`), flip its pins, verify the checked path against the reference `Combine.bool` collision-OR, then JAX support.
- Tropical `scatter_mode="fast"` stays real-only (loud `ValueError`), owner decision.
- Contextful scatter, unary-read scatter, einsum/evidence scatter and a real source into a Boolean destination stay refused.
- Parked (each one line, details in `papers/tropical_scatter_record.md` "Parked", created by Task 4; rough cost in dispatches): Iverson factor in a scatter compute half (the gate does nothing; ~1 Direct); `context_pos` on a scatter node never read by the runtime (~1 Direct); real-destination Boolean-ALGEBRA scatter admitted by the gate under `.booleanReach` and refused only at run time (~1 Direct); weak Python mutant P4 (~0.5 Direct); shadowed scatter-add-count assertion in `JS-T6-03`/`JS-T6-04` (~0.5 Direct); legacy manifest debt (see Global Constraints; ~1-2 dispatches); gradients through tropical scatter untested (~1 dispatch); `requireJaxScatterSupport` hard-codes `.booleanReach` (no action unless a second caller appears).

**Package (read only the parts named; repo-relative paths).** `papers/tropical_scatter_files/`:
- `patches/task1.patch` .. `patches/task4.patch`: the source of truth, applied in order, one commit each.
- `blob_hashes.md`: per task, every touched path and its before/after blob (12-hex prefixes). The patches are generated against `main` at `0d95710c` (see D1).
- `controller_notes.md`, `p1_notes.md`, `p2_notes.md`, `p3a_notes.md`, `mutation_runs.md`: observed values quoted below. `audit.md`: reviewers only (Lens A).
- `plan_writer_notes.md`: discrepancies found while writing this plan.

## Shell-harness preamble (copy verbatim into every brief)

> Plain, separate shell commands only: no `cd x && y`, no `$VAR` in a command, no pipelines into git. Use absolute paths and `/usr/bin/git -C <worktree>`. Build only with `bash <worktree>/leanncd/scripts/lake-build.sh <worktree>/leanncd [target]`; never run `lake` from the worktree root. Use the Read tool for file windows (40-60 lines) and `rg -n` for search; never read a file over ~20k characters whole. Stage files by explicit path; never commit `.claude/settings.json`. Stay within the stated turn and context budget and say so in the report if you breach it.

Machine facts (observed during authoring): worktree sessions refuse compound shell, `$VAR`, and git ARGUMENTS containing the text `Eval` (so never pass a path such as `leanncd/LeanNCD/Eval/...` or `EvalPlanCodegen.lean` to git: use path-free git commands, `rg`, or a directory path such as `leanncd/experiments/jax_bridge`); there is no `timeout` binary; BSD `sed` differs from GNU (edit with the `python3 -c` one-liners given). `git apply --index` stages the patch, so no task needs `git add`.

## Setup and constants

Substitute literally (no shell variables):

| Name | Value |
|---|---|
| `<P>` | `/Users/williammacready/code/python/pyncd` (primary checkout, branch `main`) |
| `<WT>` | `/Users/williammacready/code/python/pyncd/.claude/worktrees/tropical-scatter-exec` (branch `tropical-scatter-exec`) |
| `<L>` | `<WT>/leanncd` |
| `<J>` | `<WT>/leanncd/experiments/jax_bridge` |
| `<PY>` | `<J>/.cache/python/bin/python` (per-worktree JAX venv; `.cache/` is gitignored) |
| `<S>` | `/private/tmp/tropical-scatter-exec` (scratch OUTSIDE the repo: baselines, `--out` tables, `notes.md` with every recorded gate value, `STOP.md`, `review_*.md`) |
| `<PK>` | `<WT>/papers/tropical_scatter_files` |
| `<G64>` / `<G32>` | `<J>/.cache/generated_evalplan_scatter_smoke64.py` / `...32.py` (written by (SCATTER)) |

Commands used repeatedly (each one command):
```bash
# (SCATTER) builds LeanNCD, JaxExperiment, Eval.ExplicitF64, runs the Lean driver EvalPlanScatterSmoke.lean, writes <G64>/<G32>, runs both verifiers. ~100 s warm; 377 s on a fresh worktree (P1, mostly the LeanNCD replay).
bash <J>/run-evalplan-scatter.sh
# (V64) / (V32) the verifier alone over the existing generated modules (seconds; no Lean, no regeneration)
<PY> <J>/evalplan_scatter_smoke.py float64 <G64>
<PY> <J>/evalplan_scatter_smoke.py float32 <G32>
```
`run-evalplan-scatter.sh` takes no flags (`--help` is NOT a help flag: it runs the whole script). Run anything longer than ~2 min in the background and read its exit code and last lines when it ends. Never run two Lean builds, or a build and a mutation run, at the same time in `<WT>`; (SCATTER) counts as a build. Mutants run IN PLACE: never build or regenerate while a manifest run has a file mutated (one prototype build was invalidated this way); one manifest run at a time. If the RTK hook truncates output ("+N more"), Read the redirected file directly.

## Global constraints (exact values)

- **Patches UNMODIFIED, in order.** If `git apply --check` fails: STOP and report the failing hunk; never `--3way`, never hand-merge. Manifest `expect` strings quote line numbers of `#guard` failures in patched files: never reformat, reorder or tidy a patched file; never edit an `expect`, an `old`/`new` string or a patch to make a check pass.
- **Fixture counts.** Scatter differential after Task 2: **19 binary64 = 10 base + 9 new; 14 binary32 = 5 base + 9 new.** The 9 per precision are `trop_{boolSrc,realSrc,overlap,zeroCollide}_{max,min}` and `realBoolSrc` (binary32 names carry the suffix `32`). The 10 + 5 base fixture records stay BYTE-IDENTICAL lines in the regenerated modules (line-set comparison, Task 2).
- **Manifest entry counts.** New Lean manifest `papers/tropical_scatter_mutations.json`: 4 entries (L1-L4). New Python manifest `papers/tropical_scatter_mutations_python.json`: 6 entries (P1-P6). Rewritten: `papers/min_plus_jax_mutations_post.json` 17, `papers/semantics/jax_scatter_mutations_post.json` 6, `papers/semantics/jax_scatter_mutations_python.json` 16; locator remaps only in `papers/f32_jax_mutations_post.json` (15), `papers/semantics/jax_boolean_reach_mutations_post.json` (9), `papers/semantics/jax_scan_mutations_post.json` (11).
- **HARD reuse requirement (owner): max-plus and min-plus share ALL code.** The three places: (1) the gate is ONE profile-aware call (`checkJaxScatterSupport` forwards `profile` to `jaxAssignSupported`; no direction-specific branch); (2) the runtime fold reuses `_algebra`'s `reduce_op`/`reduce_id` (no per-direction table or `if tropical` branch in `_run_scatter_node`); (3) the Lean fixtures come from ONE `TropicalDir.all` loop (`tropCorpus` over `tropCases`, each program written once, `withDir` re-pointing the direction). Evidence is verification step R (below), run in Task 2 and re-run by Lens B; an assertion is not evidence.
- **Fast mode is real-only.** A non-real scatter node under `scatter_mode="fast"` raises `ValueError` (text contains `fast` and `real-only`); the driver asserts it on every tropical fixture.
- **Boolean destination refused under every profile.** Lean's `capabilityPreflight` refuses it on compiled programs; the closing destination-dtype check in `checkJaxScatterSupport` refuses a hand-built plan under `.realOnly`, `.maxPlus` and `.booleanReach` (`destinationDType`); the runtime refuses `"algebra": "boolean"` on a scatter node (`... not boolean`).
- **Legacy manifest debt is NOT this slice's.** Entries `J8`-`J14` (`f32_jax_mutations_post.json`), `BR-T2-INCLUDE-ORDER`, `BR-T2-ERROR-AS-INCLUDED`, `BR-T2-NO-BOOLEAN-READ-TAG` (`jax_boolean_reach_mutations_post.json`), `JS-L-e3`, `JS-L-e5`, `JS-L-c1` (`jax_scan_mutations_post.json`) and all of `papers/semantics/jax_nonlin_mutations_post.json` carry `EvalPlanCodegen` locators already 79-240 lines stale at the base (observed); `jax_nonlin_mutations_post.json` fails `--check` at the base. They are NOT expected to pass, are NOT run by this plan, and must NOT be touched or "fixed"; a FAIL of one of them is not a regression.
- **No push** (Rule 13): leave `main` ahead of `origin/main` and say so.
- **Commits:** one per patch, message given per task, trailer `Co-Authored-By: Claude Sonnet 5.5 <noreply@anthropic.com>` (second `-m`). Never stage `.claude/settings.json`.
- **Scope (Rule 14):** everything in "Deliberately NOT done" stays untouched even if a check shows it. A side issue: one line in your report (what, needed or not, rough cost), then continue.

## Owner decisions (do not reopen)

1. Boolean sources: IN Slice A. Boolean destinations: Slice B.
2. Tropical `scatter_mode="fast"` stays REAL-ONLY (loud `ValueError`).
3. Max-plus and min-plus share ALL code (the three places above).
4. Contextful, unary-read, einsum/evidence scatter and a real source into a Boolean destination stay refused.

## Design as built (each claim observed on the prototype)

1. **Gate** (`Executable.lean`): `checkJaxScatterSupport sigs nodeIndex checked (profile := .realOnly)` re-runs `checkScatter`/`checkScatterF32`, then calls `jaxAssignSupported ... checked.plan.compute false false profile` (no unary, no context), then a closing check: the destination slot's dtype must be `jaxRealCarrier checked.storageKind`'s, else `.destinationDType`. Under `.realOnly`/`.maxPlus` the shared policy already throws that error; under `.booleanReach` (which admits Boolean destinations for assignments) the closing check is what refuses a hand-built Boolean-destination scatter (observed ACCEPT before the check existed: P1).
2. **Render path** (`leanncd/experiments/jax_bridge/EvalPlanCodegen.lean`): `requireJaxScatterSupport` passes `.booleanReach` (the assignment renderer's profile). `.maxPlus` is NOT enough: it refuses a real destination reading a Boolean source (`sourceDType 0 0 0 .bool`). The record fields (`algebra`, `semantics`, read `tag`/`bool_to_tropical`) already come from `renderAffineFields`/`TropicalDir.ofAlgebra?`; no new emitter code.
3. **Runtime** (`leanncd/experiments/jax_bridge/evalplan_affine_runtime.py`, `_run_scatter_node`): refuses `algebra == "boolean"`; refuses non-real under `fast`; takes `_, _, reduce_op, reduce_id, _ = _algebra(node, dtype)`; seeds `jnp.full(..., reduce_id)`; ordered body `acc.at[c].set(reduce_op(acc[c], source[k]))`. For real, `reduce_op` is `jnp.add` seeded `0`: the 10 + 5 base fixtures stay bit-identical. Signed zero: the compute half already applies the tropical `⊗` (`0.0 + v`), so every written zero cell is `+0.0`, matching Lean (`zeroCollide`, eager and jit, both precisions).
4. **Fixtures** (`EvalPlanScatterSmoke.lean`): `tropCases` (4 cases) x `TropicalDir.all` x {`emit64`, `emit32`} plus `realBoolSrc`. Donors: `boolSrc` = `BoolCastTest` scatter programs `scatterMax`/`scatterMin`; `overlap` = `b5OverlapProg` layout; `zeroCollide` = the `negZero` signed-zero idea on a 3x3 grid; `realSrc` and `realBoolSrc` clone `boolSrc` changing the source (real `A`) or the statement (real `sum`). `withDir` rewrites `.scatter` AND `.assign` (a scatter-shaped statement is an `.assign` with an affine LHS slot until lowering). `fixture64` now uses `InputSignature.ofDenseInputsForDecls` (needed for a `predicate` input); the driver imports `Eval.ExplicitF64` (test tree), hence the added `lake build Eval.ExplicitF64` in `run-evalplan-scatter.sh`.

## Siblings a diff cannot show (slice-plan section 2): case x class

R = required/admitted, F = forbidden/refused, S = SILENTLY IGNORED (no arm says anything). Read from the code by P3a, condensed in the record's "Silently-ignored cells"; Lens A re-checks it.

| Case | `checkJaxScatterSupport` (profile) | `checkJaxAssignSupport` / `jaxAssignSupported` | `checkJaxScanSupport` | Python `_run_scatter_node` vs `_run_node`/fast path |
|---|---|---|---|---|
| real | R | R | R | R ordered and fast |
| max-plus / min-plus | R iff `profile.admitsTropical` | same | same, plus state init by profile | R ordered; F fast |
| Boolean source | R under tropical, Boolean, or real algebra with `admitsBoolean` | same | same | R (cast in `_run_term`) |
| Boolean destination | F under every profile (closing check) | R only `.booleanReach` with Boolean algebra | as assign | F (`not boolean`, message-pinned only) |
| contextful | F (`checkScatter` refuses first: `contextProjectionMismatch`) | F | R | **S**: `context_pos` on a scatter node is never read |
| unary read | F (`unaryFactor`) | F unless `allowUnary` | R | handled in `_run_term`, no separate refusal |
| Iverson factor | **S** (`jaxAssignSupported` is `pure ()` for it; relies on `checkAssign`/`checkScatter`) | S | S | handled by the shared term machinery |
| Boolean ALGEBRA, real destination | **S**: admitted under `.booleanReach` (`checkScatter`'s verdict not observed) | n/a | n/a | F at run time only |

Each **S** cell is a parked candidate (listed under "Deliberately NOT done"): Iverson-in-scatter, `context_pos` on scatter, real-destination Boolean-algebra scatter; plus the fast-mode scatter-add-count assertion shadowed in `JS-T6-03`/`JS-T6-04` and the hard-coded `.booleanReach` in `requireJaxScatterSupport`.

## Step 0: preconditions, worktree, baselines (before any patch)

**0.1 Package on main.** The package (this plan + `papers/tropical_scatter_files/`) is committed on `main` by the controller before execution, on top of `0d95710c`. The patches were regenerated against `0d95710c`, which is three commits past the original authoring base `cf2fc7d5` (the zero-step runtime validation E1/E2; D1). The plan file itself is part of that commit, so `prepare-worktree.sh --plan` copies identical bytes over the tracked file and leaves no untracked plan.
```bash
/usr/bin/git -C /Users/williammacready/code/python/pyncd log -5 --oneline main
/usr/bin/git -C /Users/williammacready/code/python/pyncd status --short
ls /Users/williammacready/code/python/pyncd/papers/tropical_scatter_files/patches
```
Expect: the package commit(s) on top of `0d95710c` (a later `main` is allowed only if the controller re-ran 0.3 for it); no tracked change other than `.claude/settings.json`; `task1.patch task2.patch task3.patch task4.patch`. Run `mkdir -p /private/tmp/tropical-scatter-exec`, then create `<S>/notes.md` (Write tool) and record the `main` hash there.

**0.2 Worktree.**
```bash
/usr/bin/git -C /Users/williammacready/code/python/pyncd worktree add -b tropical-scatter-exec /Users/williammacready/code/python/pyncd/.claude/worktrees/tropical-scatter-exec main
```
With the working directory set to `<WT>` (a separate `cd <WT>` command or your tool's working-directory field):
```bash
bash /Users/williammacready/code/python/pyncd/.claude/worktrees/tropical-scatter-exec/.claude/skills/new-slice/prepare-worktree.sh --plan leanncd/docs/superpowers/plans/2026-12-06-tropical-scatter-jax.md
```
"refusing to run - this is the primary checkout" means the working directory was not applied: set it, rerun. STOP if it reports Mathlib below 95 % or any error. Its untracked `.superpowers/` ledger may appear in `git status`, never staged. Then:
```bash
bash <J>/setup-python.sh
mkdir -p /private/tmp/tropical-scatter-exec/base
```
`setup-python.sh` needs network (`pip`); observed `Installed JAX 0.10.0; devices: [CpuDevice(id=0)]`. Each worktree needs its own venv; STOP if it fails.

**0.3 Patch applicability on THIS base (see D1).** The patches were regenerated against `0d95710c`, and the controller proved that all four `git apply --index` in order onto it and reproduce the prototype tree exactly (identical tree hash). Task 4's files are disjoint from Tasks 1-3, so it can be checked at the base:
```bash
/usr/bin/git -C <WT> apply --check <PK>/patches/task1.patch
/usr/bin/git -C <WT> apply --check <PK>/patches/task4.patch
```
Expect both silent, exit 0. If either fails (a later `main` moved): STOP and report; the controller rebases the prototype and regenerates the patches and `blob_hashes.md` (the executor never edits a patch).

**0.4 Tool selftests (fast, no build).**
```bash
bash <L>/scripts/mutation-manifest-selftest.sh
python3 <J>/mutation_python_manifest_selftest.py
python3 <L>/scripts/mutation-impact-selftest.py
```
Expect the last line `mutation-manifest selftest: <n> checks passed` (record `<n>`), `selftest PASSED`, and `mutation-impact selftest: PASSED`. Any failure: STOP (the tools are the evidence for Task 3).

**0.5 Baseline B (scatter differential at the base).** (SCATTER) in the background. Expect exit 0 and these lines (P1, observed at `cf2fc7d5`; main's later commits touch no scatter input other than unrelated runtime functions):
`10 float64 scatter fixtures bit-identical to Lean (eager + jit)`, `5 float32 scatter fixtures bit-identical to Lean (eager + jit)`, fast mode `8` collision-free + `2` colliding within rtol 1e-12 (float64) and `3` + `2` within rtol 1e-05 (float32). Then:
```bash
cp <G64> /private/tmp/tropical-scatter-exec/base/s64.py
cp <G32> /private/tmp/tropical-scatter-exec/base/s32.py
```
A different base count: STOP before Task 1.

## Verification of an applied patch (every task)

1. `/usr/bin/git -C <WT> diff --cached --raw --abbrev=40` lists EXACTLY the task's files; each post-image blob must START WITH the 12-hex "after" value in the task's table of `blob_hashes.md` (the table is generated against `0d95710c`, so it already carries main's runtime changes: after Task 2, `evalplan_affine_runtime.py` is `5d2a3f70d473`).
2. `/usr/bin/git -C <WT> status --short`: besides the staged files only ` M .claude/settings.json` (if present) and `?? .superpowers/` may appear. Anything else: STOP.

A blob mismatch is a STOP.

## Reuse verification step R (run after Task 2; Lens B re-runs it)

```bash
rg -n -e "checkJaxScatterSupport" -e "requireJaxScatterSupport" <L>/LeanNCD <J>/EvalPlanCodegen.lean
rg -n -e "admittedAlgebraM(ax|in)" -e "TropicalDir" <L>/LeanNCD/Eval/Plan/Executable.lean
rg -n -e "_algebra\(node, dtype\)" -e "def _run_scatter_node" -e "def _run_node" <J>/evalplan_affine_runtime.py
rg -n -e "minreduce" -e "TropicalDir.all" -e "withDir d" -e "tropCorpus emit" <J>/EvalPlanScatterSmoke.lean
```
What proves the requirement (observed at the prototype tip):
- (1) Gate: ONE definition of `checkJaxScatterSupport`, ONE production call with a profile (`checkJaxScatterSupport sigs nodeIndex checked .booleanReach` inside `requireJaxScatterSupport`); the rest of the hits are docstrings and `#guard`s. Read the `checkJaxScatterSupport` window (~35 lines from its `def`): no `TropicalDir`/`admittedAlgebraMax`/`admittedAlgebraMin` hit falls inside it (the second command's hits all belong to other functions).
- (2) Runtime: exactly two `_algebra(node, dtype)` hits, one in `_run_node` and one in `_run_scatter_node` (the line `_, _, reduce_op, reduce_id, _ = _algebra(node, dtype)`). Then `rg -n -e "_ordered_max" -e "_ordered_min" -e "max_plus" -e "min_plus" -e "math.inf" <J>/evalplan_affine_runtime.py`: no hit falls between `def _run_scatter_node` and the next `def` (all hits are the module docstring, `_ordered_max`/`_ordered_min`, `_TROPICAL` and `_algebra`).
- (3) Fixtures: `minreduce` has NO hit (every program is written once with `maxreduce`); ONE `for d in TropicalDir.all do` loop; ONE `withDir d` use inside it; two `tropCorpus emit` calls (`emit64` in `corpus64`, `emit32` in `corpus32`). The only per-direction code is the two-arm matches `dirAgg`/`dirTag` mapping a `TropicalDir` to its annotation and name.
Record the outputs in `<S>/notes.md`. Any per-direction duplicate (a second scatter fold, a `min` program clone, a direction branch in the gate): STOP.

## Tasks

Controller-run: each task is apply + verify + targeted build/run + commit; dispatches are for reviews only, and optionally for Task 3b (see "Risk table").

**STOP rule (every task and gate).** Any `Expect` not met is a STOP unless its step says otherwise. A lock or permission error (`index.lock`, a Lake lock) is a STOP: never delete locks. Report a STOP in `<S>/STOP.md` and in your final message: the task, the exact command, expected vs observed (last 20 lines), `git hash-object` of the patch, the commit hashes so far.

### Task 1: the gate admits tropical and Boolean-source scatter (patch `task1.patch`)

Files (3, all `M`): `leanncd/LeanNCD/Eval/Plan/Executable.lean`, `leanncd/experiments/jax_bridge/EvalPlanCodegen.lean`, `leanncd/test/Eval/Plan/ExecutableTest.lean`. 118 insertions, 13 deletions.

Symbols: `checkJaxScatterSupport` @ `Executable.lean` (new `profile` parameter, forwarding call, closing destination check); `jaxAssignSupported` @ `Executable.lean` (unchanged, called with `false false profile`); `requireJaxScatterSupport` @ `EvalPlanCodegen.lean` (passes `.booleanReach`); `generateNamed` @ `EvalPlanCodegen.lean` (docstring only); the three inline guards after `b5FirstScatter` @ `EvalPlanCodegen.lean` (max-plus clone, end-to-end `renderAffinePlanPositional` guard on `b5ScatterPrepared`, min-plus twin: flipped from `.unsupportedAlgebra 0` to `.ok`; the end-to-end one now checks the rendered record carries `"algebra": "max_plus"` exactly once); new block "The scatter gate under each `JaxRenderProfile`" @ `ExecutableTest.lean` (`boolSrcSigs`, `boolSrcScatter`, `scatterGate`, `gateAccepts`, 20 `#guard`s; donors `idScatter`/`idAssign`/`unaryAssign`, reads `idRead`).

Lesson carried (controller notes): the audit missed the three inline `EvalPlanCodegen` guards that asserted blanket tropical-scatter refusal; this patch flips them. A task that moves a refusal boundary greps for guards asserting the old refusal in EVERY file, not only the test tree. Check it after applying:
```bash
rg -n "unsupportedAlgebra 0\)" <J>/EvalPlanCodegen.lean
rg -n -e "real-only scatter" -e "scatter stays refused" -e "scatter support is .realOnly" <L>/LeanNCD <L>/test <J> --glob "*.lean"
```
Expect for the second command EXACTLY three hits, all still-true statements: two added by this patch (the `requireJaxScatterSupport` docstring and the closing-check comment in `checkJaxScatterSupport`, both saying a Boolean DESTINATION scatter stays refused) and one pre-existing (the evidence-path comment `A scatter stays refused HERE` in `EvalPlanCodegen.lean`); any other hit is adjudicated, not ignored. For the first, adjudicate every hit: none may be a scatter guard expecting refusal of a tropical compute half (observed: none).

- [ ] Apply:
```bash
/usr/bin/git -C <WT> apply --check <PK>/patches/task1.patch
/usr/bin/git -C <WT> apply --index <PK>/patches/task1.patch
```
- [ ] Verify (section above). Spot: `Executable.lean` after `fd1830477e41`, `EvalPlanCodegen.lean` `91d6d0623720`, `ExecutableTest.lean` `596f30011429`.
- [ ] Build (background; budget 15 min; not timed on the prototype):
```bash
bash <L>/scripts/lake-build.sh <L> JaxExperiment Eval.Plan.ExecutableTest
```
Expect exit 0, no `error:` line (a failing `#guard` prints `<file>:<line>:0: Expression`).
- [ ] Observed verdicts this patch pins (P1, from runs of the gate, never derived): max-plus and min-plus scatter reading a Boolean source accepted under `.maxPlus` and `.booleanReach`, refused `unsupportedAlgebra` under `.realOnly`; real destination reading a Boolean source accepted only under `.booleanReach` (`sourceDType 0 0 0 .bool` under `.realOnly`/`.maxPlus`); real scatter accepted under all three; unary read `unaryFactor 0 0 0` under all; hand-built Boolean destination `destinationDType 0 1 .bool` under all; real source into a Boolean destination `sourceDType 0 0 0 .f64` under `.booleanReach`; contextful refused by `checkScatter` first (`contextProjectionMismatch 0 #[] #[2]`). Nothing to run: the build above is the check.
- [ ] Commit:
```bash
/usr/bin/git -C <WT> commit -m "jax: gate admits tropical and Boolean-source scatter (checkJaxScatterSupport takes a profile)" -m "Co-Authored-By: Claude Sonnet 5.5 <noreply@anthropic.com>"
```
- [ ] Review lens (per-task, mid-tier, may run in the background while Task 2 proceeds; findings to `<S>/review_task1.md`): "Does any caller of `checkJaxScatterSupport` other than `requireJaxScatterSupport` change behaviour (default `.realOnly`)? Can `.booleanReach` admit anything the Lean scatter worker (`runDenseScatterWith`) would compute differently? Is the closing destination check reached on every path (including `none` for an out-of-range slot, which `checkScatter` should already have refused)? Do the 20 pins each distinguish the two readings they claim (accept vs refuse, and which error)?" Reviewer reads `git show <T1 hash>` only.

### Task 2: runtime and fixtures, one TropicalDir loop (patch `task2.patch`)

Files (4, all `M`): `leanncd/experiments/jax_bridge/EvalPlanScatterSmoke.lean`, `leanncd/experiments/jax_bridge/evalplan_affine_runtime.py`, `leanncd/experiments/jax_bridge/evalplan_scatter_smoke.py`, `leanncd/experiments/jax_bridge/run-evalplan-scatter.sh`. 153 insertions, 17 deletions.

Symbols: `_run_scatter_node` @ `evalplan_affine_runtime.py` (Boolean refusal, fast-mode refusal, `reduce_op`/`reduce_id` from `_algebra`, seed and fold; module docstring "Scatter nodes"); `_algebra` @ same (unchanged, read only); `tropical`, `run_fast`, `main` @ `evalplan_scatter_smoke.py` (fast leg restricted to real fixtures, collision allow-list gains `realBoolSrc`, tropical fast refusal and Boolean-destination refusal checks, signed-zero pin on `zeroCollide`); `fixture64` (now `InputSignature.ofDenseInputsForDecls`), `Ins`, `dirAgg`, `dirTag`, `withDir`, `boolSrcProg`, `realSrcProg`, `overlapProg`, `zeroCollideProg`, `realBoolSrcProg`, `tropCases`, `tropCorpus`, `asF64`, `emit64`, `emit32`, `corpus64`, `corpus32` @ `EvalPlanScatterSmoke.lean` (new `import Eval.ExplicitF64`); the added `"$LAKE" build Eval.ExplicitF64` line @ `run-evalplan-scatter.sh`.

- [ ] Apply: `apply --check`, then `apply --index` of `<PK>/patches/task2.patch` (same two commands as Task 1).
- [ ] Verify. Spot: `EvalPlanScatterSmoke.lean` `33f6ea79e245`; `evalplan_affine_runtime.py` `5d2a3f70d473`; `evalplan_scatter_smoke.py` `fb825ff16c12`; `run-evalplan-scatter.sh` `18114063ca40`.
- [ ] (SCATTER) in the background (~100 s warm). Expect exit 0 and, in order (P2, observed):
```
19 float64 scatter fixtures bit-identical to Lean (eager + jit)
tropical signed zero pinned: every written zero cell is +0.0 in Lean's output
fast mode: 8 collision-free fixtures bit-identical to Lean, 3 colliding within rtol 1e-12 (eager + jit); ...
fast mode: 8 tropical fixtures refused (real-only); boolean scatter destination refused
14 float32 scatter fixtures bit-identical to Lean (eager + jit)
fast mode: 3 collision-free fixtures bit-identical to Lean, 3 colliding within rtol 1e-05 (eager + jit)
fast mode: 8 tropical fixtures refused (real-only); boolean scatter destination refused
```
(the colliding fast fixtures are `multi`, `contract`, `realBoolSrc` and their `32` twins: in `Out[2*i] := agg(edge[i,j] · X[j])` the `j` axis is folded by the scatter collision, not by the compute half). If (SCATTER) fails on a Lean error, localise it with `bash <L>/scripts/lean-file.sh <L> experiments/jax_bridge/EvalPlanScatterSmoke.lean` (two arguments, the second relative to `<L>`), then STOP.
- [ ] Base fixtures byte-identical (one command per precision):
```bash
python3 -c "import sys; a=open(sys.argv[1]).read().splitlines(); b=open(sys.argv[2]).read().splitlines(); sb=set(b); sa=set(a); miss=[l for l in a if l not in sb]; print('missing', len(miss), 'comma-only', sum(1 for l in miss if l+',' in sb), 'new', sum(1 for l in b if l not in sa and l.rstrip(',') not in sa))" /private/tmp/tropical-scatter-exec/base/s64.py <G64>
python3 -c "import sys; a=open(sys.argv[1]).read().splitlines(); b=open(sys.argv[2]).read().splitlines(); sb=set(b); sa=set(a); miss=[l for l in a if l not in sb]; print('missing', len(miss), 'comma-only', sum(1 for l in miss if l+',' in sb), 'new', sum(1 for l in b if l not in sa and l.rstrip(',') not in sa))" /private/tmp/tropical-scatter-exec/base/s32.py <G32>
```
Expect `missing 1 comma-only 1 new 9` for each (executed 2026-12-07). The one missing base line is the LAST base fixture record (`negZero` / `empty32`), which gains a list-separator comma because the list now continues; its text is otherwise identical. Any other result is a STOP. (The first version of this check compared raw lines and expected `missing 0`: a plan defect, ruled D8.)
- [ ] Reuse verification step R (section above). Record its outputs.
- [ ] Commit `jax: tropical and Boolean-source scatter in the ordered runtime; max-plus/min-plus fixtures from one TropicalDir helper`.
- [ ] Review lens (mid-tier; findings to `<S>/review_task2.md`): "Is the runtime fold exactly Lean's `runDenseScatterWith` (seed `reduceId`, left fold `reduceOp` in table order) for real, max-plus and min-plus, including NaN and signed-zero ties (`_ordered_max` keeps the second, `_ordered_min` the first, like `maxNaN`/`minNaN`)? Does `withDir` reach every statement of every case? Does any `trop_*_min` program secretly stay max-plus?"

### Task 3: manifests, driver direction assertion, rewrites (patch `task3.patch`)

Files (10): `M leanncd/experiments/jax_bridge/EvalPlanCodegen.lean` (two appended pins), `M leanncd/experiments/jax_bridge/evalplan_scatter_smoke.py` (direction assertion in `run_fixture`), `M papers/f32_jax_mutations_post.json`, `M papers/min_plus_jax_mutations_post.json`, `M papers/semantics/jax_boolean_reach_mutations_post.json`, `M papers/semantics/jax_scan_mutations_post.json`, `M papers/semantics/jax_scatter_mutations_post.json`, `M papers/semantics/jax_scatter_mutations_python.json`, `A papers/tropical_scatter_mutations.json`, `A papers/tropical_scatter_mutations_python.json`. 264 insertions, 70 deletions. No production code.

Symbols: the `#guard` on `checkScatter boolSourceSigs` (kills L2: `.maxPlus` instead of `.booleanReach`) and `unaryScatterRaw` + its `#guard` (kills `JS-T1-05`: once the gate admits tropical scatter, the end-to-end tropical render guard renders with or without the gate) at the END of `EvalPlanCodegen.lean`; `run_fixture` @ `evalplan_scatter_smoke.py` (every node's algebra is `max_plus` for `trop_*_max*`, `min_plus` for `trop_*_min*`, real for the rest). What the rewrites change (P3a): `G-d` and `JS-T1-06` `old` text follows the new call (`... checked.plan.compute false false profile`); `G-b`, `G-d`, `JS-T1-01..05` expects replaced by OBSERVED killers (several were already stale at the base); JS-T2-01/02/03/04/06 `old` follow the new fold/seed; `JS-T6-03`/`04` expects follow the tropical refusal/bits failures; the f32 (`J1`-`J7`, `J15`), boolean-reach (one entry) and scan (`JS-L-g*`, `JS-L-e1/e2/e4`) changes are locator remaps of entries observed passing; `J7`/`J12` also change the JSON escape `\u00b7` to the literal middle-dot character (the same string after decoding; the blob hash pins the bytes; `J12` is legacy debt and stays unrun).

Lesson carried (controller notes): a direction-parameterised builder that rewrites only `.scatter` silently leaves every "min" fixture max-plus and the bit comparison cannot see it; the driver assertion closes that. Its mutation observation is MANUAL (MC-1 below): neither runner can regenerate Lean fixtures.

**3a. Apply, verify, rebuild, re-verify (controller).**
- [ ] `git update-index --refresh` (`/usr/bin/git -C <WT> update-index --refresh`), then apply `task3.patch` (`--check`, `--index`).
- [ ] Verify. Spot: `EvalPlanCodegen.lean` `c9e5a09ed9e1`; `evalplan_scatter_smoke.py` `9cb1f741270d`; `papers/tropical_scatter_mutations.json` `b59f26f33494`; `papers/tropical_scatter_mutations_python.json` `55ba8c47add7`; the other six from `blob_hashes.md` "task3".
- [ ] Build (background): `bash <L>/scripts/lake-build.sh <L> JaxExperiment`. Expect exit 0, no `error:`.
- [ ] (V64) and (V32): Task 3 changes no Lean driver, so the generated modules from Task 2 are reused (no regeneration). Expect exit 0 and the same lines as Task 2 for each precision.
- [ ] `--check` (cheap, no build):
```bash
bash <L>/scripts/mutation-manifest.sh --check <L> <WT>/papers/tropical_scatter_mutations.json
bash <L>/scripts/mutation-manifest.sh --check <L> <WT>/papers/min_plus_jax_mutations_post.json
bash <L>/scripts/mutation-manifest.sh --check <L> <WT>/papers/semantics/jax_scatter_mutations_post.json
```
Expect (observed by the plan-writer at the prototype tip) `manifest OK: 4 entries, 4 selected, every old-string unique`, `manifest OK: 17 entries, 17 selected, ...`, `manifest OK: 6 entries, 6 selected, ...`.
- [ ] Commit `tooling: tropical scatter mutation manifests, driver direction assertion; rewrite G-d and JS-T1/T6 for the profile-aware gate`.

**3b. Mutation runs (serial, background; never during a build; never edit an `expect`; never `--observe`).** All Lean runs use `--control end`: each table cell reads `deferred (control at end: yes)` and the summary has `Control build at end: PASS (1/1 exit 0).`; a run is green only if every FINAL row is PASS and the control line is PASS (exit 0). Ceilings: 60 min per Lean run, 20 min per Python run (controller-observed at the rebased prototype tip: Lean `tropical_scatter` 71 s, `jax_scatter_post` 86 s, `min_plus_post` 432 s; the three legacy manifests took 213 s (f32), 140 s (boolean-reach) and 172 s (scan) for their FULL entry lists, so the subsets below take less; Python `tropical_scatter` 104 s and `jax_scatter` 146 s). Lean labels are selected by PREFIX: quote `'J1 ('` so it does not also select `J10`-`J15`. After EACH Lean manifest run, `/usr/bin/git -C <WT> status --short` must show no modified tracked file (the table's `File byte-identical` column is not the only restore evidence).
```bash
bash <L>/scripts/mutation-manifest.sh --control end --out /private/tmp/tropical-scatter-exec/t3_trop_lean.md <L> <WT>/papers/tropical_scatter_mutations.json
bash <L>/scripts/mutation-manifest.sh --control end --out /private/tmp/tropical-scatter-exec/t3_scatter_lean.md <L> <WT>/papers/semantics/jax_scatter_mutations_post.json
bash <L>/scripts/mutation-manifest.sh --control end --out /private/tmp/tropical-scatter-exec/t3_minplus_lean.md <L> <WT>/papers/min_plus_jax_mutations_post.json
bash <L>/scripts/mutation-manifest.sh --control end --out /private/tmp/tropical-scatter-exec/t3_f32.md <L> <WT>/papers/f32_jax_mutations_post.json 'J1 (' 'J2 (' 'J3 (' 'J4 (' 'J5 (' 'J6 (' 'J7 (' 'J15 ('
bash <L>/scripts/mutation-manifest.sh --control end --out /private/tmp/tropical-scatter-exec/t3_br.md <L> <WT>/papers/semantics/jax_boolean_reach_mutations_post.json BR-T1-REAL-SRC-IN-BOOLEAN BR-T1-BOOL-SRC-LEAKS-REALONLY BR-T1-MAXPLUS-ADMITS-BOOLEAN BR-T2-NO-CONTEXT-COORDS BR-T2-NO-BOOLEAN-NODE-META BR-T2-IVERSON-ADMITTED-EVERYWHERE
bash <L>/scripts/mutation-manifest.sh --control end --out /private/tmp/tropical-scatter-exec/t3_scan.md <L> <WT>/papers/semantics/jax_scan_mutations_post.json JS-L-g1 JS-L-g2 JS-L-g3 JS-L-g4 JS-L-g5 JS-L-e1 JS-L-e2 JS-L-e4
```
Expect PASS counts (observed at the prototype tip, `mutation_runs.md`): `4/4` (L1-L4), `6/6` (JS-T1-01..06), `17/17` (E-a..E-i, G-a..G-d, H-a..H-d), `8/8` (f32 subset), `6/6` (boolean-reach subset), `8/8` (scan subset); 49 Lean cycles. L2 is killed only by the new `boolSourceSigs` pin; `JS-T1-05` only by the `unaryScatterRaw` pin. The NOT-run legacy entries (`J8`-`J14`, `BR-T2-INCLUDE-ORDER`, `BR-T2-ERROR-AS-INCLUDED`, `BR-T2-NO-BOOLEAN-READ-TAG`, `JS-L-e3`, `JS-L-e5`, `JS-L-c1`, all of `jax_nonlin_mutations_post.json`) are expected to FAIL if anyone runs them (observed FAIL at the prototype tip with stale-at-base locators) and must not be touched.

Python: run both manifests strictly BEFORE MC-1 (they use `<G64>`/`<G32>` from Task 2; never regenerate while they run; MC-1's mutated (SCATTER) overwrites those modules, so after MC-1 always finish with the restored (SCATTER)):
```bash
python3 <J>/mutation_python_manifest.py --control end <WT>/papers/tropical_scatter_mutations_python.json
python3 <J>/mutation_python_manifest.py --control end <WT>/papers/semantics/jax_scatter_mutations_python.json
```
Expect `PASS <label> | killed | restored (control deferred)` for P1-P6 (6) and for all 16 `JS-T*` entries, exit 0 (a failing final control prints `CONTROL FAILS (<verifier>)`). Observed first killers (P3a): P1 and P2 `trop_boolSrc_max` bits differ; P3 `fast mode ran a tropical scatter`; P4 only the message check (weak kill, parked); P5 only `trop_boolSrc_min` (max-plus and real untouched); P6 `trop_zeroCollide_max`. Afterwards `/usr/bin/git -C <WT> status --short` shows no modified tracked file.

**MC-1, manual (the driver direction assertion; not a manifest entry).**
- [ ] Mutate (`withDir` rewrites only `.scatter`):
```bash
python3 -c "import pathlib; p=pathlib.Path('<J>/EvalPlanScatterSmoke.lean'); t=p.read_text(); o='      | .assign n l r => .assign n l { r with agg := dirAgg d }\n'; assert t.count(o)==1; p.write_text(t.replace(o,''))"
```
- [ ] (SCATTER): expect exit 1 with `AssertionError: trop_boolSrc_min: node algebras ['max_plus'], expected every node min_plus` (observed once by hand at the prototype tip).
- [ ] Restore with the reverse one-liner (insert `      | .assign n l r => .assign n l { r with agg := dirAgg d }\n` back before the anchor `      | s => s }\n`, which carries the closing brace; the first version of this step omitted the brace and its assertion failed: plan defect, ruled D9); do NOT `git checkout` a directory (it would also discard any uncommitted edit). Then `/usr/bin/git -C <WT> diff --stat` prints nothing; (SCATTER) exit 0 with the Task 2 lines.
- [ ] Record every table and MC-1 in `<S>/notes.md`. A survivor, a failing `expect`, a file not restored or a red control: STOP.
- [ ] Review lens (mid-tier; findings to `<S>/review_task3.md`): "Does each rewritten `old` keep the original mutant's intent on the new text? Is every new `expect` a killer that distinguishes the mutant (not a line any build failure would print)? Were only entries observed passing remapped?"

### Task 4: docs and record (patch `task4.patch`, as regenerated for this base: 0.3)

Files (8): `M leanncd/AGENTS.md` (the "Feasibility experiments: checked `EvalPlan` -> JAX" row and a global pitfall), `M leanncd/LeanNCD/Eval/Plan/AGENTS.md` (JAX node), `M leanncd/docs/test_portfolio.md`, `M leanncd/experiments/jax_bridge/README.md` (scatter section, still-refused rows, fast-mode real-only sentence), `M papers/backend_missing_functionality.md`, `M papers/min_plus_jax_record.md` and `M papers/semantics/jax_scatter_record.md` (dated pointers), `A papers/tropical_scatter_record.md`. 177 insertions, 26 deletions (authoring patch). The record says "Three code commits and one tooling commit" and attributes the `EvalPlanCodegen` guard flips and the two appended pins to the runtime commit; in the patches the flips are Task 1 and the pins Task 3 (plan_writer_notes; leave the record text as it is).

- [ ] `/usr/bin/git -C <WT> update-index --refresh`, then apply (`--check`, `--index`); verify against the (regenerated) "task4" table; spot `papers/tropical_scatter_record.md` (unchanged by the regeneration: `4673314295bd`).
- [ ] Value-grep, STALE values (must print nothing, exit 1):
```bash
rg -n -e "10 float64 scatter" -e "5 float32 scatter" -e "10 binary64" -e "5 binary32" -e "scatter requires real algebra" -e "min-plus scatter included" -e "real-only scatter" -e "retains the real-only" -e "non-real scatter" <L> <WT>/papers/backend_missing_functionality.md <WT>/README.md --glob '!.lake' --glob '!**/.cache/**' --glob '!**/docs/superpowers/plans/**'
```
Observed at the prototype tip: the only hit was the historical plan `2026-11-28-jax-iverson-lift.md` (excluded above). Dated records under `papers/semantics/` and patch packages keep their historical "10 binary64 + 5 binary32" text by design and are not in the command. A hit: STOP (patch defect to report, no doc edit).
- [ ] Value-grep, NEW values (must hit):
```bash
rg -n -e "19 binary64 fixtures" -e "14 binary32 fixtures" -e "is real-only" -e "Boolean-destination scatter" -e "requireJaxScatterSupport" <L>/AGENTS.md <J>/README.md <L>/LeanNCD/Eval/Plan/AGENTS.md
```
Expect hits in `<J>/README.md` (the `19 binary64 fixtures (10 base + 9) and 14 binary32 fixtures (5 base + 9)` line; the fast-mode `ValueError` sentence and still-refused row) and `<L>/AGENTS.md` (the Feasibility row: `requireJaxScatterSupport` passes `.booleanReach`, `Boolean-destination scatter` among the refused). Record the hit list.
- [ ] No `File.lean:NNN` in shipped prose: `rg -n "\.lean:[0-9]+" <L>/AGENTS.md <L>/LeanNCD/Eval/Plan/AGENTS.md <J>/README.md <WT>/papers/tropical_scatter_record.md`. Expect no hit in a line this patch added (compare against `git show HEAD` after the commit; a pre-existing hit is not this slice's).
- [ ] AGENTS.md hook size (measured at the prototype tip): the `## Global Pitfalls` section of `leanncd/AGENTS.md` is 2992 characters and the `## Pitfalls` section of `leanncd/LeanNCD/Eval/Plan/AGENTS.md` is 2070; both must stay <= ~3000 after the patch; if one does not, report it (do not edit).
- [ ] `python3 <L>/scripts/mutation-impact-selftest.py`: expect `mutation-impact selftest: PASSED`.
- [ ] Driver check (this is the ONE `Tests` build of the slice; background, budget 45 min): `bash <J>/check-lean-drivers.sh`. It builds `LeanNCD JaxExperiment Tests`, then runs the eight Lean drivers; expect eight lines `PASS  <name>` (`EvalPlanSmoke`, `EvalPlanAffineSmoke`, `EvalPlanAffineCorpus`, `EvalPlanAffineSmoke32`, `EvalPlanScatterSmoke`, `EvalPlanNonlinSmoke`, `EvalPlanMaxPlusSmoke`, `EvalPlanLogicSmoke`) and exit 0. Controller-observed at the rebased prototype tip (warm worktree, so the Tests build was a no-op): all eight PASS lines, exit 0, 142 s; on a fresh worktree the build dominates (the P1 full Tests build took 261 s). A FAIL is a STOP-and-report.
- [ ] Commit `docs: tropical and Boolean-source scatter on the JAX bridge (README, AGENTS nodes, record)`.

## Finish (Rule 13)

**G1, full Lean build** (after Task 4; mostly no-op after `check-lean-drivers.sh`; background):
```bash
bash <L>/scripts/lake-build.sh <L> LeanNCD Tests JaxExperiment SemanticCoreSpike IndexedExecutionExperiment
```
Gate: exit 0, no `error:` line; a skipped target is a failed gate (Rule 12). Record job count and seconds in `<S>/notes.md`.

**G2, manifests.** Task 3b's tables are the controller-run manifest evidence; Task 4 touches no manifest input, so they stand. Re-run an entry only if a review fix touches a file named in its `file` or `expect` (Adjudication (b)).

**Reviews: two final lenses in parallel** (after G1; diff `main...tropical-scatter-exec`; read-only; windows of at most ~60 lines; each APPENDS findings to its file as found: severity, file + function, evidence command and output, remedy; budget <= 60 turns, <= 250k context, <= ~6M tokens each; reviewers do not build):
- **Lens A, soundness of the gate/runtime vs the Lean reference** (`<S>/review_soundness.md`): "Is every scatter the JAX path now admits computed exactly as the Lean reference and the checked plan compute it? Trace `checkJaxScatterSupport`, `jaxAssignSupported` (`Executable.lean`), `requireJaxScatterSupport`, `renderScatterNode`, `buildScatterPlacement`, `renderAffineFields` (`EvalPlanCodegen.lean`), `_run_scatter_node`, `_run_node`, `_run_term`, `_check_factors`, `_algebra` (`evalplan_affine_runtime.py`) against `runDenseScatterWith` (`Eval/Plan/Dense.lean`), `evalScatter` (`Eval/Scatter.lean`), `combineFor` and `boolReadCast` (`Eval/Contract.lean`), `maxNaN`/`minNaN` (`Eval/Error.lean`), `capabilityPreflight` (`Eval/Plan/Compile.lean`). Questions: seed and collision op per algebra; Boolean-source cast (true `0`, false `-inf`/`+inf`; real destination `1`/`0`); NaN and signed-zero ties; is a Boolean destination refused under every profile on every path (compiled and hand-built); does the default `.realOnly` stay unchanged for every other caller; re-derive the case x class table above and flag any new S cell; `audit.md` sections Q1-Q5 are context."
- **Lens B, reuse and drift** (`<S>/review_reuse.md`): "Re-run verification step R and adjudicate its output against the owner requirement (max-plus and min-plus share ALL code: gate, runtime, fixtures). Is any max/min logic duplicated (a per-direction program, table, branch or test helper) where `TropicalDir`/`_algebra` would serve? Are the docs (`leanncd/AGENTS.md`, `leanncd/LeanNCD/Eval/Plan/AGENTS.md`, `leanncd/docs/test_portfolio.md`, `leanncd/experiments/jax_bridge/README.md`, `papers/tropical_scatter_record.md`) truthful: every identifier exists (`rg -n`), every count matches `<S>/notes.md` (19/14, 4 + 6 mutants, the PASS counts), no `File.lean:NNN` locator in added text?"

**Adjudication.** Per finding: (a) no action, with the reason written under it; (b) fix: one fix dispatch per finding group (<= ~3M tokens), a separate commit `tropical scatter review fix: <topic>` after Task 4, then the targeted build of touched targets and a re-run of every check that reads a touched file; a fix that changes a file named in a manifest `file` or `expect` requires `rg -n '<touched basename>' <WT>/papers --glob '*mutations*.json'` and a re-run of every such entry run in Task 3b; a failure caused only by a shifted line number is BLOCKED (the controller refreshes the locator), never an `expect` edit by the executor; (c) BLOCKED (real, load-bearing, not fixable without changing a patch's design): STOP before the merge.

**Close-out commit.** Fill `papers/tropical_scatter_record.md` "Execution results" with MEASURED values only (base and tip hashes, the four task commits, (SCATTER) lines, line-set results, step R outputs, every manifest table count, MC-1, G1 jobs/seconds, `check-lean-drivers.sh` result, review outcome, deviations incl. D1's regenerated `task4.patch` and the runtime blob, any skipped step) and the `Execution tokens` row (`python3 <WT>/.claude/skills/slice-plan/token-report.py <session-id>` if a session id exists, else "not measured"). Copy `<S>/review_*.md` into `<PK>` (a review with no finding gets a one-line `no findings`), stage each by explicit path, commit `tropical scatter close-out: execution results and review findings` (second `-m` the Co-Authored-By trailer).

**Merge** (only after G1 green and reviews clean or adjudicated):
```bash
/usr/bin/git -C /Users/williammacready/code/python/pyncd status --short
/usr/bin/git -C /Users/williammacready/code/python/pyncd merge --no-ff tropical-scatter-exec -m "Merge tropical-scatter-exec: tropical and Boolean-source scatter on the JAX bridge" -m "Co-Authored-By: Claude Sonnet 5.5 <noreply@anthropic.com>"
/usr/bin/git -C /Users/williammacready/code/python/pyncd diff --stat main tropical-scatter-exec
/usr/bin/git -C /Users/williammacready/code/python/pyncd worktree remove /Users/williammacready/code/python/pyncd/.claude/worktrees/tropical-scatter-exec
/usr/bin/git -C /Users/williammacready/code/python/pyncd branch -d tropical-scatter-exec
```
The primary checkout must be on `main` with no tracked change other than `.claude/settings.json`; `diff --stat` prints nothing. If `worktree remove` refuses because of untracked `.superpowers/`/`.cache/`, confirm `/usr/bin/git -C <WT> status --short` shows no tracked change, then `worktree remove --force` on that path only. NEVER push; report that `main` is ahead of `origin/main`. Do not delete `proto-tropical-scatter` or the authoring worktree (the controller decides).

## Risk table

Production lines are code lines, not docstrings/comments (counted from the patches). The prototype tool-call counts include exploration and observation that re-application does not repeat.

| Task | Patch lines | +/- | Production lines | Fixtures / pins | Mutation cycles | Builds / runs | Dispatch |
|---|---|---|---|---|---|---|---|
| T1 | 215 | 118 / 13 | ~8 (`checkJaxScatterSupport` signature, forwarding call, 5-line closing check; 1 line in `requireJaxScatterSupport`) | 20 new gate `#guard`s, 3 flipped inline guards | 0 in-task (L3, L4, G-b, G-d, JS-T1-06 run in T3b) | `JaxExperiment` + `Eval.Plan.ExecutableTest` | inline (controller, ~10 calls); P1 took ~107 incl. the verdict observations |
| T2 | 278 | 153 / 17 | ~10 runtime (`_run_scatter_node`) + 1 script line | +9 binary64, +9 binary32 (19/14); 10/5 base byte-identical | 0 in-task (P1-P6 run in T3b) | (SCATTER) ~100 s warm | inline (~12 calls); P2 ~65-97 |
| T3 | 645 | 264 / 70 | 0 (2 Lean pins, +23 lines in `EvalPlanCodegen.lean`; driver assertion, +7 lines) | 0 new fixtures | 49 Lean cycles (4 + 6 + 17 + 8 + 6 + 8), 22 Python entries (6 + 16, each over the precisions it lists), MC-1 | `JaxExperiment`; (V64)/(V32); 6 Lean + 2 Python manifest runs; MC-1 = 2 (SCATTER) | TWO units: 3a inline; 3b (runs + MC-1) may be dispatched via `.claude/skills/slice-plan/split-handoff-template.md` (P3a measured ~92 calls; 3b is ~8 long background runs) |
| T4 | 340 | 177 / 26 | 0 | 0 | 0 | `check-lean-drivers.sh` (the one `Tests` build), selftest | inline (~10 calls); P4 ~78 was authoring |
| Finish | | | | | 0 unless a fix | G1 (no-op-ish), 2 review lenses | 2 review dispatches |

Highest risk: T1 (it moves a soundness boundary; evidence = 20 observed-verdict pins plus L1-L4) and T2 (the runtime fold on main's runtime was run once by the controller at the rebased tip, D2). Wall estimate, serial: setup + baseline ~15 min (cold (SCATTER) ~6 min), T1 ~15 min, T2 ~5 min, T3a ~10 min, T3b ~25-30 min (49 Lean cycles with `--control end` plus two Python manifests; summed from the controller-observed wall times in 3b), T4 ~45 min (Tests build), G1 ~10 min, reviews ~30 min.

Phase-2 handoff for 3b (if dispatched): state = the 3a commit hash; symbols = `checkJaxScatterSupport` @ `Executable.lean`, `requireJaxScatterSupport` and the two appended pins @ `EvalPlanCodegen.lean`, `_run_scatter_node` @ `evalplan_affine_runtime.py`, `run_fixture`/`run_fast` @ `evalplan_scatter_smoke.py`, `withDir` @ `EvalPlanScatterSmoke.lean`; what to do = the 3b commands and MC-1 verbatim; it edits nothing but the MC-1 mutant (restored).

## Budget (CLAUDE.md Rule 6)

- Slice execution <= ~175M cumulative input tokens (cap); expected far below (patch re-application; the min-plus slice ran the same way). Per dispatch: <= ~250k context peak and <= ~60 turns; a dispatch that exceeds either says so. Reviews: per-task <= ~3M, final lenses <= ~6M each, a fix dispatch <= ~3M.
- The close-out records the measured total (or "not measured") and explains any overrun. Authoring: every prototype dispatch breached the 60-turn cap (P1 ~107, P2 ~97, P3a ~92, P4 ~78 tool calls); authoring tokens are filled by the controller.

## Decisions taken by the plan-writer (not settled by the notes)

- **D1. Base drift, resolved by the controller.** `main` moved from the authoring base `cf2fc7d5` to `0d95710c` (three commits: zero-step runtime validation E1/E2) while the plan was being written. The plan-writer observed in a scratch index that Tasks 1-3 applied cleanly but `task4.patch` did not (`leanncd/docs/test_portfolio.md`, `papers/min_plus_jax_record.md`) and that the runtime blob differed. The controller rebased the prototype branch onto `0d95710c` (resolving those two doc conflicts keeping both sides' text), regenerated all four patches and `blob_hashes.md` against it, and proved the four patches apply in order onto `0d95710c` and reproduce the rebased tree exactly (identical tree hash). The plan therefore needs no stop-and-regenerate step on this base; 0.3 remains as a precondition for any LATER `main`.
- **D2. Combined runtime, now observed.** Main's runtime edits (`_check_fn`, `_check_slot`, `_bind_captures`, zero-step scan checks) are disjoint from `_run_scatter_node` and `_algebra`. The controller ran the scatter differential at the rebased tip: `run-evalplan-scatter.sh` exit 0 in 85 s with `19 float64 scatter fixtures bit-identical to Lean (eager + jit)` and `14 float32 scatter fixtures bit-identical to Lean (eager + jit)`, then the Python manifests `tropical_scatter_mutations_python.json` 6/6 (104 s) and `semantics/jax_scatter_mutations_python.json` 16/16 (146 s), tree clean afterwards. The Lean manifest inputs (`Executable.lean`, `EvalPlanCodegen.lean`, `ExecutableTest.lean`) are untouched by main's three commits (`git diff --stat` of the base range), so the Lean manifest results of the original prototype carry over. A different value in the executor's run is still a STOP, not an explanation.
- **D3. Mutation runs live in Task 3b, not after Task 4**: Task 4 is docs-only and changes no manifest input, so G2 reuses them; this saves a second full manifest round.
- **D4. Legacy manifests are run as the observed-PASS subsets only** (f32 8, boolean-reach 6, scan 8), because this slice changed their `expect` locators; the debt entries are named, not run.
- **D5. MC-1 is repeated by the executor** (the driver direction assertion has no other killing evidence).
- **D6. `check-lean-drivers.sh` is the slice's one `Tests` build** (it builds `LeanNCD JaxExperiment Tests`); G1 runs after it so G1 is close to a no-op. Its eight PASS lines were observed by the controller at the rebased prototype tip (exit 0, 142 s warm).
- **D7. Base fixture comparison STOPs on `missing` only**; `added` (expected 9) is recorded, because the exact number was not recorded on the prototype.
- **D8. "Three rewritten existing Lean manifests"** in the brief named two; Task 3 rewrites five Lean manifests (f32, min-plus, boolean-reach, scan, scatter). All five are run (the three legacy ones as subsets, D4).

## Appendix: claims verified (how)

| Claim | How verified (plan-writer, at the prototype tip `4e5e002c` unless stated) |
|---|---|
| Gate is one profile-aware call; one production caller passes `.booleanReach` | `rg -n -e checkJaxScatterSupport -e requireJaxScatterSupport` over `leanncd` Lean sources; Read of the `checkJaxScatterSupport` window (no direction code) |
| Runtime reuses `_algebra`'s `reduce_op`/`reduce_id`; no direction code in `_run_scatter_node` | `rg -n` for `_algebra\(node, dtype\)` (two hits: `_run_node`, `_run_scatter_node`) and for `_ordered_max|_ordered_min|"max_plus"|"min_plus"|jnp\.inf` (no hit inside `_run_scatter_node`) |
| Fixtures from one `TropicalDir.all` loop; no min clone | `rg -n` in `EvalPlanScatterSmoke.lean`: no `minreduce`; one `for d in TropicalDir.all`; `withDir d` once; `tropCorpus emit64`/`emit32` |
| 20 new gate pins in T1, 2 in T3 | `rg -c "^\+#guard"` on `task1.patch` (20) and `task3.patch` (2) |
| +/- per task | `git apply --numstat` of each patch; `wc -l` for patch lines |
| Manifest entry counts 4 / 6 / 17 / 6 / 16 / 15 / 9 / 11 | `python3` `len(json.load(...))` over the eight manifests |
| `--check` lines for the three Lean manifests | `mutation-manifest.sh --check` run on each (observed `manifest OK` lines quoted in 3a) |
| All four patches apply in order on `0d95710c` and reproduce the rebased prototype tree; runtime blob `5d2a3f70...` | plan-writer: scratch `GIT_INDEX_FILE` + `read-tree main` + `apply --cached` (Tasks 1-3); controller: `git apply --index` of the regenerated patches in a detached worktree at `0d95710c`, `write-tree` equals the tip tree |
| Main's runtime edits disjoint from the scatter fold; Python `old` counts unchanged | `diff -U0` prototype runtime vs extracted combined blob; `python3` count of every `old` of every `*mutations_python.json` in both files |
| `JS-T1-05` expect names the line BEFORE the `unaryScatterRaw` `#guard` | its `new` deletes one line above the pin (manifest entry read); explains the one-line offset against `p3a_notes.md` |
| Stale-value grep hits only a historical plan | the Task 4 STALE command run on the prototype tree |
| New-value grep hits README and `leanncd/AGENTS.md` | the Task 4 NEW command run on the prototype tree |
| `Eval.ExplicitF64` and `Eval.Plan.ExecutableTest` are `Tests` modules | `rg -n` in `leanncd/lakefile.toml` |
| `check-lean-drivers.sh` builds `LeanNCD JaxExperiment Tests` and runs eight drivers | Read of the script; its `run_driver` lines |
| Every path and script named exists | `ls` of `prepare-worktree.sh`, `split-handoff-template.md`, `token-report.py`, `lake-build.sh`, `lean-file.sh`, `mutation-manifest.sh`, `mutation-manifest-selftest.sh`, `mutation_python_manifest.py`, `mutation_python_manifest_selftest.py`, `setup-python.sh`, `run-evalplan-scatter.sh`, `test/Eval/ExplicitF64.lean`; `rg --files` for `mutation-impact-selftest.py`, `check-lean-drivers.sh` |
| Review-lens identifiers exist | `rg -n` for each `def` (`runDenseScatterWith`, `evalScatter`, `combineFor`, `boolReadCast`, `maxNaN`, `capabilityPreflight`, `renderScatterNode`, `buildScatterPlacement`, `renderAffineFields`, `_run_term`, `_check_factors`, `_run_scatter_node`, `run_fixture`, `run_fast`, `withDir`, `tropCorpus`, `jaxAssignSupported`, `checkJaxScanSupport`) |
| NOT verified by the plan-writer (quoted from notes) | (SCATTER) output lines and wall times (P1/P2); all mutation verdicts (`mutation_runs.md`, P3a); MC-1 message (P3a); `mutation-impact selftest: PASSED` (read from the script source, not run); the gate verdict list (P1) |
