# Min-plus on the JAX Bridge (Tropical-Direction Descriptor) Implementation Plan

> **Executor: GPT, patch by patch.** Every production, test, fixture, manifest and doc change ships as a patch that was applied, built and verified on a prototype; you re-apply it UNMODIFIED and verify it, you never re-derive or edit it. Every command below is a plain, separate shell command. Steps use checkbox syntax; tick them in your own notes, not in this file.

**Process path: FULL.** Why: a production gate change (`JaxRenderProfile`, `jaxAssignSupported`, `checkJaxScanSupport` in `leanncd/LeanNCD/Eval/Plan/Executable.lean`), a behaviour-preserving refactor that must be proven byte-identical, a new algebra on the JAX path, 6 dependent tasks, 10 + 5 new mutants, legacy manifest repairs, and JAX runs in both precisions.

**Goal.** Min-plus (the tropical semiring `(+, min, +inf, 0)`: `⊗ = +`, `⊕ = min`, `0_K = +inf`, `1_K = 0`) runs on the JAX bridge. Before this slice the plan layer and the Lean reference already ran min-plus, but the JAX gate (`JaxRenderProfile`) refused it. Owner decision 2026-12-03, "Option B, refactor first": first a shared `TropicalDir` descriptor with the single member `max` (behaviour-preserving), then min-plus is ONE new member `min` plus table rows.

**Package (read only the parts named; repo-relative paths).** `papers/min_plus_jax_files/`:
- `patches/task1.patch` .. `patches/task6.patch`: the source of truth, applied in order, one commit each, onto base `598e92f8`.
- `blob_hashes.md`: per task, every touched path and its post-apply blob hash. (Its "Tree after this task" lines are the trees of the prototype commits WITHOUT the package files, so they cannot match `git write-tree` in your worktree: do not use them; see "Verification of an applied patch".)
- `mc1.md`: the manual mutation cycle MC-1 with observed values (G3).
- `audit.md`: pre-plan audit. Reviewers read sections B.1-B.3 (gate and emitter anatomy, identity values) and D (runtime anatomy) only; nobody else needs it.
- `plan_writer_notes.md`: inconsistencies found while writing this plan (two of them shape the gates below).

## Shell-harness preamble (copy verbatim into every brief)

> Plain, separate shell commands only: no `cd x && y`, no `$VAR` in a command, no pipelines into git. Use absolute paths and `/usr/bin/git -C <worktree>`. Build only with `bash <worktree>/leanncd/scripts/lake-build.sh <worktree>/leanncd [target]`; never run `lake` from the worktree root. Use the Read tool for file windows and `rg -n` for search. Stage files by explicit path; never commit `.claude/settings.json`. Stay within the stated turn and context budget and say so in the report if you breach it.

(`git apply --index` below stages the patch for you, so no task needs `git add`.)

## Setup and constants

Substitute these literally in every command (no shell variables):

| Name | Value |
|---|---|
| `<P>` | `/Users/williammacready/code/python/pyncd` (primary checkout, branch `main`) |
| `<WT>` | `/Users/williammacready/code/python/pyncd/.claude/worktrees/min-plus-exec` (execution worktree, branch `min-plus-exec`) |
| `<L>` | `<WT>/leanncd` |
| `<J>` | `<WT>/leanncd/experiments/jax_bridge` |
| `<PY>` | `<J>/.cache/python/bin/python` (the JAX venv; `.cache/` is gitignored) |
| `<S>` | `/private/tmp/min-plus-exec` (scratch, OUTSIDE the repo: baselines, logs, selection copies; commands below spell the path out). Fixed files: executor notes and every recorded gate number `<S>/notes.md` (create it in Step 0; NEVER write gate numbers into the untracked `.superpowers/` ledger), STOP reports `<S>/STOP.md`, review findings `<S>/review_*.md` (copied into `<PK>` at close-out) |
| `<PK>` | `<WT>/papers/min_plus_jax_files` |
| lake | `/Users/williammacready/.elan/bin/lake` |
| toolchain | `+leanprover/lean4:v4.30.0` (`cat <L>/lean-toolchain`; the default Elan toolchain is newer and fails on these oleans with an incompatible header) |

Commands used repeatedly (copy exactly; each is one command):

```bash
# (GEN) regenerate the nonlin fixture modules (needs JaxExperiment built; ~25 s)
/Users/williammacready/.elan/bin/lake +leanprover/lean4:v4.30.0 -d <L> env lean --run <J>/EvalPlanNonlinSmoke.lean <J>/.cache/generated_evalplan_nonlin_smoke64.py <J>/.cache/generated_evalplan_nonlin_smoke32.py
# (RUNNER) max-plus runner: builds JaxExperiment + Eval.Plan.ScanJaxGateTest, runs two Lean drivers, writes <J>/.cache/maxplus/ and the two .cache bundles, runs both precisions (~3 min). Never pass --out-dir.
python3 <J>/run-evalplan-maxplus.py --python <PY>
# (FAST64) / (FAST32) fast differential over the Iverson-lift fixtures (~80 s each; run the two in parallel)
<PY> <J>/evalplan_nonlin_ivlift_fast.py float64 <J>/.cache/generated_evalplan_nonlin_ivlift_fast64.py
<PY> <J>/evalplan_nonlin_ivlift_fast.py float32 <J>/.cache/generated_evalplan_nonlin_ivlift_fast32.py
```

Run any command longer than ~2 min in the background and check its exit code and last lines when it ends. Never run two Lean builds (or a build and a Lean mutation run) at the same time in `<WT>`; (GEN) and (RUNNER) count as builds (they read or build the oleans). Never regenerate fixtures or run (GEN)/(RUNNER) while a Python mutation manifest runs. If the RTK hook truncates `rg` or `diff` output ("+N more"), Read the redirected file directly.

## Global constraints

- Patches are applied UNMODIFIED, in order. If `git apply --check` fails: STOP and report the failing hunk; never `--3way`, never hand-merge.
- Several manifest `expect` strings quote line numbers of `#guard` failures in the patched files: do NOT reformat, reorder or "tidy" any patched file, and never edit an `expect`, an `old`/`new` string or a patch to make a check pass.
- Tasks are committed one per patch on `min-plus-exec`. NOTHING is merged between task commits. T2 alone is unsound for the JAX runner (the T2 emitter produces min-plus records, `min_plus` / `pos_inf`, that the T1 runtime refuses with `ValueError`); T2 and T3 are only jointly sound, so the Python checks that exercise min-plus run from T3 on, and G2 runs on the final tree.
- No push (Rule 13): leave `main` ahead of `origin/main` and say so.
- Commits: append the commit attribution trailer your environment requires; never stage `.claude/settings.json`.
- Scope (Rule 14): everything in "Parked / not done" stays untouched even if a check shows it. A side issue you discover: one line in your report (what, needed for the goal or not, rough cost), then continue.

## Owner decisions

FIXED (do not reopen): Option B, refactor first (2026-12-03): one descriptor per layer, wildcard-free matches, max-plus first (T1), min-plus as a member and table rows (T2-T3). The render-profile constructor `.maxPlus` keeps its historical name (renaming it touches every caller for no behaviour). Min-plus is admitted on the affine-reference and scan paths only; scatter, pointwise and axiswise stay as they are (parked). The three `dp_min_*` Lean programs stay clones of their max-plus donors (`tlprog!` literals cannot be parametrised by direction).

## Design as built (each claim observed on the prototype)

1. **The hazard being removed.** Max-plus and min-plus on JAX differ only by direction (`max`, `-inf`, `neg_inf`, `ordered_max_plus_v1` versus `min`, `+inf`, `pos_inf`, `ordered_min_plus_v1`). The audit found that a gate-only change would have rendered min-plus SILENTLY as real with init 0 (the emitter's algebra test fell through to "real" and its state-init marker fell back to `"zero"`). With one descriptor and wildcard-free matches, adding a direction is a compile-guided table row: a missing arm is a Lean error, not a silent fallback.
2. **Production gate** (`Executable.lean`): `inductive TropicalDir` (T1: `max`; T2 adds `min`) with `TropicalDir.algebra` (per storage kind), `TropicalDir.initValue`, `TropicalDir.all`, `TropicalDir.ofAlgebra?` (storage-kind agnostic, used by the emitter), `TropicalDir.ofAlgebraFor?` (used by the gate). `JaxRenderProfile.admitsTropical` replaces the max-only predicate (`.maxPlus` and `.booleanReach` admit every direction, `.realOnly` none); `JaxRenderProfile.admitsStateInit` admits `.zero` always and a tropical init iff the profile admits tropical and some `TropicalDir` has that `initValue`, so with only `max` a `.posInf` state stays refused exactly as at base. `jaxAssignSupported` uses one `tropical` flag.
3. **Emitter** (`leanncd/experiments/jax_bridge/EvalPlanCodegen.lean`): wildcard-free `tropicalAlgebraTag`, `tropicalSemantics` (per `TropicalDir`) and `stateInitMarker` (per `StateInit`, with a `.posInf => "pos_inf"` arm already in T1: it removes the base's silent `"zero"` fallback). `renderAffineFields` selects node keys through `TropicalDir.ofAlgebra?`; the affine factor/term renderers take one `tropical` flag instead of a max-named Bool. Pin `MAX-T1-NODE-KEYS` (T1) catches "max-plus rendered as real".
4. **Runtime** (`leanncd/experiments/jax_bridge/evalplan_affine_runtime.py`): table `_TROPICAL` keyed by the algebra tag (semantics, reduce op, reduce identity, display name) and table `_STATE_INIT` keyed by the marker; `_algebra` returns an explicit tropical flag (replacing the base's identity test on the factor op). Unknown tags and markers raise the same `ValueError` texts as at base. T3 adds the `min_plus` row (`_ordered_min`, `+inf`) and the `pos_inf` row.
5. **Tests and fixtures.** T2: Lean pins for min-plus (`ExecutableTest`, emitter pins, `ScanIversonRefusalTest` min-plus matrix, `ScanEmptyBaseTest` min-plus `∅` row, 17 min-plus driver cases in `EvalPlanMaxPlusSmoke.lean`) and the exhaustiveness pin `tropicalDirListed` at the END of `leanncd/test/Eval/Plan/ExecutableTest.lean`. T3: the max-plus runner's Python cases merged by direction. T4: fixtures `dp_min_segment`, `dp_min_realhist`, `dp_min_empty`, each with a `32` sibling.

## Siblings a diff cannot show

- **Silent rendering as real**: every place that maps an algebra or an init to a JAX string (`tropicalAlgebraTag`, `tropicalSemantics`, `stateInitMarker`, `TropicalDir.ofAlgebra?`) and every Python lookup (`_TROPICAL`, `_STATE_INIT`) is a total, wildcard-free match or a keyed table that raises, except `TropicalDir.ofAlgebra?`/`ofAlgebraFor?`, which scan `TropicalDir.all` (a hand-written list, not exhaustiveness-checked) whose completeness is pinned by `tropicalDirListed`. Pinned: `MAX-T1-NODE-KEYS`, `MIN-T2-NODE-KEYS`, `tropicalDirListed`, mutants E-a..E-g, R1-R2.
- **Empty-term nodes** (`X[.., 0] := ∅`) take their keys from the node's algebra; a mutant that tags every empty node max-plus builds GREEN (no Lean pin sees it) and dies only in the Python verifier on `kv_nat_empty` and `dp_min_empty`: MC-1 (G3), a manual cycle by design.
- **Signed-zero ties** under min (`_ordered_min` vs `jnp.minimum`) are invisible to the nonlin fixtures (every factor product starts at `+0`); only the runner case `bool_min_tie_order` kills R4.

## Step 0 — preconditions, worktree, baselines (before any patch)

**0.1 Package and main.** The package (this plan + `papers/min_plus_jax_files/`) is on branch `worktree-min-plus-plan`, commit(s) `218eb449` plus one follow-up commit on top of main `598e92f8`.

```bash
/usr/bin/git -C /Users/williammacready/code/python/pyncd rev-parse --short main
/usr/bin/git -C /Users/williammacready/code/python/pyncd branch --show-current
/usr/bin/git -C /Users/williammacready/code/python/pyncd status --short
/usr/bin/git -C /Users/williammacready/code/python/pyncd merge --ff-only worktree-min-plus-plan
/usr/bin/git -C /Users/williammacready/code/python/pyncd log -3 --oneline
```
Expect: `rev-parse` prints `598e92f8` (STOP if anything else: this check runs BEFORE the merge); branch `main`; `status` shows no tracked change other than `.claude/settings.json`; the merge is a fast-forward; `log` shows the package commit(s) on top of `598e92f8`. If the merge prints `Already up to date.` the package is not on `main` as expected (STOP and report); if it reports not a fast-forward (STOP and report). Then create `<S>/notes.md` (an empty file via the Write tool).

**0.2 Worktree.**
```bash
/usr/bin/git -C /Users/williammacready/code/python/pyncd worktree add -b min-plus-exec /Users/williammacready/code/python/pyncd/.claude/worktrees/min-plus-exec main
```
Then, with the working directory set to `<WT>` (a separate `cd <WT>` command, or your tool's working-directory field), run:
```bash
bash /Users/williammacready/code/python/pyncd/.claude/worktrees/min-plus-exec/.claude/skills/new-slice/prepare-worktree.sh --plan leanncd/docs/superpowers/plans/2026-12-03-min-plus-jax.md
```
The message "refusing to run - this is the primary checkout" means your working directory was not applied: set it and rerun. It refuses the primary checkout, fast-forwards to local `main`, rsyncs a built `leanncd/.lake` from the fullest checkout and verifies Mathlib; STOP if it reports Mathlib below 95 % or any error. It also scaffolds an untracked `.superpowers/` ledger: allowed in `git status`, never staged. Then:
```bash
/usr/bin/git -C <WT> log -1 --oneline
bash <J>/setup-python.sh
mkdir -p /private/tmp/min-plus-exec/base
```
`log` must show the package commit. `setup-python.sh` creates `<PY>` (needs network for `pip`; STOP if it fails). Create the two fast-differential symlinks (gitignored; README "Iverson-lift fixtures"):
```bash
ln -sf <J>/.cache/generated_evalplan_nonlin_smoke64.py <J>/.cache/generated_evalplan_nonlin_ivlift_fast64.py
ln -sf <J>/.cache/generated_evalplan_nonlin_smoke32.py <J>/.cache/generated_evalplan_nonlin_ivlift_fast32.py
```

**0.2b Tool selftests (fast, no build; the mutation tools changed on `main` just before this plan).**
```bash
bash <L>/scripts/mutation-manifest-selftest.sh
python3 <J>/mutation_python_manifest_selftest.py
```
Expect the last line `mutation-manifest selftest: 128 checks passed` and, for the Python selftest, the line `selftest PASSED`. Any failure is a STOP (the tools are the evidence for G3).

**0.3 Baseline B (the T1 regression oracle).** On the base tree, before T1:
```bash
bash <L>/scripts/lake-build.sh <L> JaxExperiment
```
(green, no `error:` line), then (GEN): expect last line `wrote 88 binary64 fixtures to ... and 79 binary32 to ...`. Then (RUNNER): expect it to end with
`PASS max-plus64: 72 checked views, 54 refusals, 56 source views, 5 gradient input points, 20 point-forward views, 20 gradient views` and the same line with `max-plus32` (base summary, observed at authoring and quoted in the record's "Verification summary"; a different base line: STOP before T1). Copy the baseline files (on a retry first remove `<S>/base/maxplus`, or `cp -R` nests the copy inside it):
```bash
cp <J>/.cache/generated_evalplan_nonlin_smoke64.py /private/tmp/min-plus-exec/base/nl64.py
cp <J>/.cache/generated_evalplan_nonlin_smoke32.py /private/tmp/min-plus-exec/base/nl32.py
cp -R <J>/.cache/maxplus /private/tmp/min-plus-exec/base/maxplus
shasum -a 256 /private/tmp/min-plus-exec/base/nl64.py /private/tmp/min-plus-exec/base/nl32.py /private/tmp/min-plus-exec/base/maxplus/checked.py /private/tmp/min-plus-exec/base/maxplus/logic.py /private/tmp/min-plus-exec/base/maxplus/result64.json /private/tmp/min-plus-exec/base/maxplus/result32.json /private/tmp/min-plus-exec/base/maxplus/runtime64.log /private/tmp/min-plus-exec/base/maxplus/runtime32.log /private/tmp/min-plus-exec/base/maxplus/EvalPlanMaxPlusSmoke.lean.log /private/tmp/min-plus-exec/base/maxplus/EvalPlanLogicSmoke.lean.log
```
Record the hashes in `<S>/notes.md` (not under `.superpowers/`: the Task 6 value-grep would hit them).

**0.4 Baseline C (manifest `--check` state).** Write this script to `/private/tmp/min-plus-exec/check_all.sh` (a scratch file, not committed):
```bash
#!/bin/bash
# usage: check_all.sh <worktree>  -> one line per manifest: "<exit> <path>" (Lean) or "py-bad=<n> <path>" (Python)
WT="$1"
cd "$WT" || exit 2
for m in $(rg -l --glob '*mutations*.json' '"targets"' papers | sort); do
  bash "$WT/leanncd/scripts/mutation-manifest.sh" --check "$WT/leanncd" "$WT/$m" >/dev/null 2>&1
  echo "$? $m"
done
for m in $(rg -l --glob '*mutations*.json' '"runs"' papers | sort); do
  python3 - "$WT" "$m" <<'EOF'
import json, sys
from pathlib import Path
wt, m = sys.argv[1], sys.argv[2]
try:
    entries = json.loads(Path(wt, m).read_text())
    bad = sum(1 for e in entries
              if not Path(wt, "leanncd/experiments/jax_bridge", e["file"]).exists()
              or Path(wt, "leanncd/experiments/jax_bridge", e["file"]).read_text().count(e["old"]) != 1)
    print(f"py-bad={bad} {m}")
except Exception:
    print(f"py-error {m}")
EOF
done
```
```bash
bash /private/tmp/min-plus-exec/check_all.sh <WT> > /private/tmp/min-plus-exec/check_base.txt
rg -v '^0 |^py-bad=0 ' /private/tmp/min-plus-exec/check_base.txt
```
This lists the manifests that do NOT pass `--check` at base (pre-existing drift, parked). Expected (from the controller's audit, not re-measured by the plan writer): 20 Lean manifests with exit `125`, among them `papers/f32_jax_mutations_post.json`, and `py-bad=2 papers/semantics/jax_boolean_reach_mutations_python.json`. Do not fix any of them. Record the exact list (Read `<S>/check_base.txt` directly; the hook may truncate `rg` output). A base list that differs from the expected one is recorded, not a STOP: Task 5's gate is the difference against this file.

## Verification of an applied patch (every task)

After `git apply --index`, the index and the working tree both carry the patch, so no `git add` is needed. Then:
1. `/usr/bin/git -C <WT> diff --cached --raw --abbrev=40` prints one line per staged file: status, post-image blob (full 40 hex) and path. It must list EXACTLY the task's files, with the statuses and blobs in the task's table of `blob_hashes.md` (compare every line).
2. One spot check per task: `/usr/bin/git -C <WT> hash-object <path>` for one path of the task's table must print its blob. Files a patch does not touch cannot change, so items 1-2 prove the tree content.
3. `/usr/bin/git -C <WT> status --short`: besides the task's staged files only ` M .claude/settings.json` (if present) and `?? .superpowers/` may appear. Anything else: STOP.

A blob mismatch is a STOP (the patch did not apply as generated).

## Tasks

Controller-run: each task is apply + verify + targeted build/check + commit. No implementer dispatch; dispatches are for reviews only.

**STOP rule (applies to every task and every gate).** Any `Expect` or check that is not met is a STOP unless its step says otherwise (MC-1's green build is the only exception to "a green build means a survivor"). A lock or permission error (`index.lock`, a Lake lock) is also a STOP: do not delete locks. Report a STOP in two places: write `<S>/STOP.md` and say it in your final message. It must contain: the task, the exact command, the expected result, the observed result (last 20 lines), and the patch hash (`git hash-object <PK>/patches/taskN.patch`) and commit hashes so far. A BLOCKED report (used where a step says so) has the same content.

### Task 1 — tropical-direction descriptor, max-plus only, behaviour-preserving (patch `task1.patch`)

Files (8, all `M`): `leanncd/LeanNCD/Eval/Plan/Executable.lean`, `leanncd/experiments/jax_bridge/EvalPlanCodegen.lean`, `leanncd/experiments/jax_bridge/evalplan_affine_runtime.py`, `papers/f32_jax_mutations_post.json`, `papers/semantics/jax_boolean_reach_mutations_post.json`, `papers/semantics/jax_maxplus_mutations_post.json`, `papers/semantics/jax_maxplus_mutations_python.json`, `papers/semantics/jax_scan_mutations_post.json`. 181 insertions, 85 deletions. The five manifest diffs re-anchor ten legacy entries whose `old` text the refactor removes (J4; BR-T1-BOOL-SRC-LEAKS-REALONLY, BR-T2-NO-BOOLEAN-NODE-META, BR-T2-IVERSON-ADMITTED-EVERYWHERE; MAX-L-DEFAULT; JS-L-g1; MAX-P-first_state_init-64/32, MAX-P-zero_init-64/32), same intent, new anchor.

- [ ] Apply:
```bash
/usr/bin/git -C <WT> apply --check <PK>/patches/task1.patch
/usr/bin/git -C <WT> apply --index <PK>/patches/task1.patch
```
- [ ] Verify (section above). Spot values: `Executable.lean` -> `8ca61db619c3e73c758e98bf0f06e4f389e8c65f`; `papers/semantics/jax_scan_mutations_post.json` -> `8d30b9c57514292b05d6241ee16f6b7537574406`; the other six from `blob_hashes.md` "Task 1".
- [ ] Build (background; budget 15 min, the exact three-target build was not timed on the prototype; `JaxExperiment` alone took 50-75 s there):
```bash
bash <L>/scripts/lake-build.sh <L> JaxExperiment Eval.Plan.ExecutableTest Eval.Plan.ScanJaxGateTest
```
Expect exit 0, no `error:` line (a failing `#guard` prints `<file>:<line>:0: Expression`; the `MAX-T1-NODE-KEYS` pin prints its own name).
- [ ] Oracle, Lean side: (GEN), expect `wrote 88 binary64 fixtures ... and 79 binary32 ...`, then
```bash
cmp <J>/.cache/generated_evalplan_nonlin_smoke64.py /private/tmp/min-plus-exec/base/nl64.py
cmp <J>/.cache/generated_evalplan_nonlin_smoke32.py /private/tmp/min-plus-exec/base/nl32.py
```
Both silent, exit 0.
- [ ] Oracle, runner and fast differential (the runtime changed). Start (RUNNER), (FAST64) and (FAST32) together in the background; this is safe because the runner writes only `<J>/.cache/maxplus/` and the two max-plus bundles, its Lean build is a no-op after the build above, and the two fast differentials only read the nonlin modules (via the symlinks) that (GEN) just wrote. (RUNNER): its last PASS lines must be IDENTICAL to Baseline B (`72 checked views, 54 refusals, ...`, both precisions). Then `cmp` each of the eight files `checked.py`, `logic.py`, `result64.json`, `result32.json`, `runtime64.log`, `runtime32.log`, `EvalPlanMaxPlusSmoke.lean.log`, `EvalPlanLogicSmoke.lean.log` in `<J>/.cache/maxplus/` against the same name in `/private/tmp/min-plus-exec/base/maxplus/` (one `cmp` per file). All silent, with ONE exception: a difference confined to lines of `runtime64.log` / `runtime32.log` other than the PASS line (for example a JAX warning on stderr) is recorded in `<S>/notes.md`, not a STOP (those two logs were never compared on the prototype). A difference in `checked.py`, `logic.py`, `result64.json`, `result32.json`, the two Lean driver logs or a PASS line stays a STOP. (`build.log` and `commands.json` carry timings/paths and are not compared.) (FAST64)/(FAST32): expect exit 0, a line `run_fixture ok: [...]` naming 21 fixtures (base set, ending `'dp_realhist', 'dp_empty']`, with `32` suffixes for float32) and a final `wall` line (~80 s).
- [ ] STOP conditions: any byte difference not excepted above, a changed summary, a red build. Never "explain away" a difference: report the first differing bytes (`cmp` output) and stop.
- [ ] Commit:
```bash
/usr/bin/git -C <WT> commit -m "min-plus T1: tropical-direction descriptor in the JAX gate, emitter and runtime (max-plus only)" -m "<attribution trailer your environment requires>"
```
(Use the real trailer text, or omit the second `-m` if none is required; never commit the placeholder. Tasks 2-6 use the same command form with their own message.)
- [ ] Legacy re-anchor check AT THIS COMMIT (before applying Task 2). Why here: the prototype observed these ten entries killed at the T1 tree, and `BR-T2-NO-BOOLEAN-NODE-META`'s `expect` (as Task 1 leaves it) names the line of its killing `#guard` in the T1 tree; Task 2 inserts lines above that pin, so at this commit it passes with the T1 locator and Task 5 refreshes the locator for the final tree (G3 runs it there again). J4 and JS-L-g1 run again at G3, so they are not repeated here. Lean (serial, background, ~15 min estimated):
```bash
bash <L>/scripts/mutation-manifest.sh --check <L> <WT>/papers/semantics/jax_boolean_reach_mutations_post.json BR-T1-BOOL-SRC-LEAKS-REALONLY BR-T2-NO-BOOLEAN-NODE-META BR-T2-IVERSON-ADMITTED-EVERYWHERE
bash <L>/scripts/mutation-manifest.sh --control end --out /private/tmp/min-plus-exec/t1_legacy_br.md <L> <WT>/papers/semantics/jax_boolean_reach_mutations_post.json BR-T1-BOOL-SRC-LEAKS-REALONLY BR-T2-NO-BOOLEAN-NODE-META BR-T2-IVERSON-ADMITTED-EVERYWHERE
bash <L>/scripts/mutation-manifest.sh --check <L> <WT>/papers/semantics/jax_maxplus_mutations_post.json MAX-L-DEFAULT
bash <L>/scripts/mutation-manifest.sh --control end --out /private/tmp/min-plus-exec/t1_legacy_max.md <L> <WT>/papers/semantics/jax_maxplus_mutations_post.json MAX-L-DEFAULT
```
Expect `manifest OK: 9 entries, 3 selected; ...` and `manifest OK: 2 entries, 1 selected; ...`, then for each entry `=== <label> MANIFEST VERDICT: PASS ===` and exit 0.
Python (the four MAX-P entries; the tool has no label filter, so run a SELECTION COPY whose entries are byte-identical; the tool resolves `file` relative to its own directory, so the copy's location does not matter; it needs the `.cache` max-plus bundles the runner just wrote):
```bash
python3 -c "import json; e=json.load(open('<WT>/papers/semantics/jax_maxplus_mutations_python.json')); s=[x for x in e if x['label'].startswith(('MAX-P-first_state_init-','MAX-P-zero_init-'))]; assert len(s)==4, len(s); json.dump(s, open('/private/tmp/min-plus-exec/maxp_t1.json','w'), indent=1)"
python3 <J>/mutation_python_manifest.py --control end /private/tmp/min-plus-exec/maxp_t1.json
```
Expect four lines `PASS MAX-P-... | killed | restored (control deferred)`, then exit 0 (a failing final control prints `CONTROL FAILS (<verifier>)`) (runtime not measured at authoring; budget 20 min). NEVER pass `--observe` (it rewrites the manifest's `expect`s). Afterwards `/usr/bin/git -C <WT> status --short` shows no modified tracked file. A FAIL or SURVIVED: STOP.
- [ ] Dispatch the Task 1 review in the background (section "Reviews"); continue with Task 2 while it runs. The worktree moves under it, so first create `<S>/t1_review/` and put there, via `/usr/bin/git -C <WT> show <T1 commit hash>:<path>` redirected into one file per path, the T1 copies of the three source files, `Executable.lean`, `EvalPlanCodegen.lean` and `evalplan_affine_runtime.py`; the reviewer reads only those copies and the output of `git show <T1 commit hash>` (immutable), never a file under `<WT>`. A load-bearing finding stops the slice before the merge, not before Task 2 (the patches are fixed either way). The copies, with `<T1>` the Task 1 commit hash:
```bash
mkdir -p /private/tmp/min-plus-exec/t1_review
/usr/bin/git -C <WT> show <T1>:leanncd/LeanNCD/Eval/Plan/Executable.lean > /private/tmp/min-plus-exec/t1_review/Executable.lean
/usr/bin/git -C <WT> show <T1>:leanncd/experiments/jax_bridge/EvalPlanCodegen.lean > /private/tmp/min-plus-exec/t1_review/EvalPlanCodegen.lean
/usr/bin/git -C <WT> show <T1>:leanncd/experiments/jax_bridge/evalplan_affine_runtime.py > /private/tmp/min-plus-exec/t1_review/evalplan_affine_runtime.py
```
- [ ] STOP/BLOCKED: any `Expect` above not met (see the STOP rule at the top of "Tasks").

### Task 2 — min-plus, Lean side (patch `task2.patch`)

Files (6, all `M`): `leanncd/LeanNCD/Eval/Plan/Executable.lean` (`TropicalDir.min` and its arms), `leanncd/experiments/jax_bridge/EvalPlanCodegen.lean` (min arms, emission pins `MIN-T1-DEFAULT`, `MIN-T1-SCAN-F32`, `MIN-T1-SCAN-MIXED`, `MIN-T2-NODE-KEYS`, flipped `MAX-T1-SCAN-MIN`), `leanncd/experiments/jax_bridge/EvalPlanMaxPlusSmoke.lean` (17 min-plus driver cases), `leanncd/experiments/jax_bridge/ScanEmptyBaseTest.lean` (min-plus `∅` row), `leanncd/experiments/jax_bridge/ScanIversonRefusalTest.lean` (min-plus matrix), `leanncd/test/Eval/Plan/ExecutableTest.lean` (min-plus gate pins and `tropicalDirListed` at the end). 378 insertions, 89 deletions.

- [ ] Apply: `apply --check`, then `apply --index` of `<PK>/patches/task2.patch` (same two commands as Task 1).
- [ ] Verify. Spot values: `Executable.lean` -> `7f60d869850271cee8cf7046997224c05c5651fe`; `ExecutableTest.lean` -> `13662a1fa91a2ca9bd3fd8139d1c274845818d2e`; the other four from `blob_hashes.md` "Task 2".
- [ ] Build (background; budget 15 min): the same three-target command as Task 1. Expect exit 0, no `error:` line; every new `#guard` and throwing pin passes (a failing one names itself or its line).
- [ ] No Python check at this commit (T2 alone: the runtime of T1 refuses `min_plus`/`pos_inf` records with `ValueError`, by design). The driver `EvalPlanMaxPlusSmoke.lean` is not a Lake target; it is compiled and run by (RUNNER) in Task 3.
- [ ] Commit `min-plus T2: min member of the tropical descriptor, Lean pins, driver cases and the TropicalDir.all exhaustiveness pin`.
- [ ] STOP/BLOCKED: any `Expect` above not met (see the STOP rule at the top of "Tasks").

### Task 3 — min-plus, Python runtime and runner (patch `task3.patch`)

Files (2, `M`): `leanncd/experiments/jax_bridge/evalplan_affine_runtime.py` (`min_plus` row of `_TROPICAL`, `_ordered_min`, and the `pos_inf` row added to `_STATE_INIT`), `leanncd/experiments/jax_bridge/evalplan_maxplus_smoke.py` (max and min cases merged by direction, `native_path_oracle` with a direction, `bool_min_tie_order`, `min_multi_term_tie_grad`). 207 insertions, 76 deletions.

- [ ] Apply and verify. Spot values: `evalplan_affine_runtime.py` -> `8da242efc5558049d1698519712c18688f284bcb`; `evalplan_maxplus_smoke.py` -> `5ab6f73b9c3d194cdd9730da479d74a11de61a4a`.
- [ ] No Lean build of its own ((RUNNER) runs the targeted build, a no-op after Task 2).
- [ ] (RUNNER) (background, ~3 min). Expect `<J>/.cache/maxplus/EvalPlanMaxPlusSmoke.lean.log` to read `max-plus: generated 18 checked edge cases, 17 min-plus cases, 18 Boolean raw fixtures`, and the run to end with
`PASS max-plus64: 106 checked views, 80 refusals, 56 source views, 5 gradient input points, 20 point-forward views, 20 gradient views, 8 min-plus gradient views` and the same with `max-plus32` (observed at authoring at the prototype tip; Tasks 4-6 touch none of the runner's inputs). A different count: STOP.
- [ ] Commit `min-plus T3: min rows in the JAX runtime tables, runner cases shared by direction`.
- [ ] STOP/BLOCKED: any `Expect` above not met (see the STOP rule at the top of "Tasks").

### Task 4 — fixtures `dp_min_segment`, `dp_min_realhist`, `dp_min_empty` (patch `task4.patch`)

Files (3, `M`): `leanncd/experiments/jax_bridge/EvalPlanNonlinSmoke.lean` (three programs, clones of the max-plus donors, plus `32` registrations), `leanncd/experiments/jax_bridge/evalplan_nonlin_smoke.py` (numpy models shared by direction, `dp_min_*_pins`), `leanncd/experiments/jax_bridge/evalplan_nonlin_ivlift_fast.py` (24 names). 350 insertions, 44 deletions.

- [ ] Apply and verify. Spot values: `EvalPlanNonlinSmoke.lean` -> `908c0788b9d6727ab8657a3d504cdd741d246813`; `evalplan_nonlin_smoke.py` -> `fa72653e0b1dd76cda5d110ef11876ae52971eb3`; `evalplan_nonlin_ivlift_fast.py` from `blob_hashes.md`.
- [ ] No Lake build (the driver is not a target; `JaxExperiment` is unchanged since Task 2). (GEN): expect `wrote 91 binary64 fixtures ... and 82 binary32 ...` (observed at authoring).
- [ ] The 88/79 base records are unchanged. The generated module has one fixture per line and the three new ones are inserted in the MIDDLE of the list, so compare as line sets (one command per precision):
```bash
python3 -c "import sys; a=open(sys.argv[1]).read().splitlines(); b=open(sys.argv[2]).read().splitlines(); sa=set(a); sb=set(b); print('missing', sum(1 for l in a if l not in sb), 'added', sum(1 for l in b if l not in sa))" /private/tmp/min-plus-exec/base/nl64.py <J>/.cache/generated_evalplan_nonlin_smoke64.py
python3 -c "import sys; a=open(sys.argv[1]).read().splitlines(); b=open(sys.argv[2]).read().splitlines(); sa=set(a); sb=set(b); print('missing', sum(1 for l in a if l not in sb), 'added', sum(1 for l in b if l not in sa))" /private/tmp/min-plus-exec/base/nl32.py <J>/.cache/generated_evalplan_nonlin_smoke32.py
```
Expect `missing 0 added 3` for each.
- [ ] (FAST64) and (FAST32) in parallel: exit 0, `run_fixture ok:` naming 24 fixtures ending `'dp_min_segment', 'dp_min_realhist', 'dp_min_empty']` (with `32` suffixes for float32), `wall` about 80 s (observed 78.7 s float64 at authoring). The full smokes run once at G2.
- [ ] Commit `min-plus T4: min-plus DP fixtures dp_min_segment, dp_min_realhist, dp_min_empty with 32 siblings`.
- [ ] STOP/BLOCKED: any `Expect` above not met (see the STOP rule at the top of "Tasks").

### Task 5 — manifests (patch `task5.patch`)

Files (5): `M papers/f32_jax_mutations_post.json` (J15 now mutates `requireNoIverson`: its old anchor no longer occurs at base), `A papers/min_plus_jax_mutations_post.json` (10 Lean mutants E-a..E-g, G-a..G-c), `A papers/min_plus_jax_mutations_python.json` (5 Python mutants R1-R5), `M papers/semantics/jax_scan_mutations_post.json` (JS-L-e4's expect: its old killer `MAX-T1-SCAN-MIN` flipped to an acceptance pin in Task 2; the new killer is the `unsupportedScanAxes` pin of `ScanAffineEmitTest`), `M papers/semantics/jax_boolean_reach_mutations_post.json` (one line: the `expect` locator of `BR-T2-NO-BOOLEAN-NODE-META`, re-anchored by Task 1 to its killing `#guard` in the T1 tree and refreshed here for the final tree, observed PASS). 252 insertions, 7 deletions. No code.

- [ ] Apply and verify. Spot values: `papers/min_plus_jax_mutations_post.json` -> `4554eaa3071a46ac942a975f6cfeefd302370073`; `papers/min_plus_jax_mutations_python.json` -> `44300b8b12208bbe4eaae0c3edefd386ba096ebb`; the three `M` files from `blob_hashes.md`.
- [ ] `--check` (cheap, no build):
```bash
bash <L>/scripts/mutation-manifest.sh --check <L> <WT>/papers/min_plus_jax_mutations_post.json
bash <L>/scripts/mutation-manifest.sh --check <L> <WT>/papers/f32_jax_mutations_post.json
bash <L>/scripts/mutation-manifest.sh --check <L> <WT>/papers/semantics/jax_scan_mutations_post.json
```
Expect (observed by the plan writer at the prototype tip) `manifest OK: 10 entries, 10 selected, every old-string unique`, `manifest OK: 15 entries, 15 selected, ...`, `manifest OK: 11 entries, 11 selected, ...`.
- [ ] Manifest state versus base:
```bash
bash /private/tmp/min-plus-exec/check_all.sh <WT> > /private/tmp/min-plus-exec/check_t5.txt
diff /private/tmp/min-plus-exec/check_base.txt /private/tmp/min-plus-exec/check_t5.txt
```
Expect the diff to be exactly: `papers/f32_jax_mutations_post.json` from `125` to `0`, plus the new `0 papers/min_plus_jax_mutations_post.json` and `py-bad=0 papers/min_plus_jax_mutations_python.json` lines. Observed at the prototype tip: 19 Lean manifests still exit 125 and `py-bad=2 papers/semantics/jax_boolean_reach_mutations_python.json`; all pre-existing, parked. Any manifest that passed at base and fails now: STOP. (Read `<S>/check_t5.txt` and the `diff` output directly if the hook truncates it.)
- [ ] Commit `min-plus T5: legacy manifest repairs (J15, JS-L-e4, BR-T2-NO-BOOLEAN-NODE-META locator) and min-plus Lean and Python mutation manifests`. (The mutation RUNS are G3.)
- [ ] STOP/BLOCKED: any `Expect` above not met (see the STOP rule at the top of "Tasks").

### Task 6 — docs and record (patch `task6.patch`)

Note: the record that Task 6 adds names `b4597a67` as the authoring base. That is the base the patches were authored against; your base is `598e92f8` (the tooling merge only touched `leanncd/AGENTS.md`, `leanncd/experiments/jax_bridge/README.md`, mutation scripts and their selftests). Leave the record text as it is.

Files (5): `M leanncd/AGENTS.md`, `M leanncd/LeanNCD/Eval/Plan/AGENTS.md`, `M leanncd/docs/test_portfolio.md`, `M leanncd/experiments/jax_bridge/README.md`, `A papers/min_plus_jax_record.md`. 242 insertions, 20 deletions. The AGENTS.md Pitfalls sections already stay within ~3000 characters: do not re-edit.

- [ ] Apply and verify. Spot values: `papers/min_plus_jax_record.md` -> `e3453d11387c71a05bfdf21069d4d225433cd954`; `leanncd/experiments/jax_bridge/README.md` -> `d0aaeea51d78ba2435980e44955d7c20e5df0b60`; the other three from `blob_hashes.md`.
- [ ] Value-grep: copy the ONE command from the record's section "Value-grep sweep" verbatim, replacing its leading `git grep` with `/usr/bin/git -C <WT> grep` (pathspecs are then relative to `<WT>`) and appending the pathspec `':(exclude).superpowers'`. It MUST print nothing and exit 1. A hit: STOP (no doc edit; the hit is a patch defect to report), except a hit under `.superpowers/`, which is an executor-notes problem (gate numbers must live in `<S>/notes.md`), not a patch defect: move them out and re-run. Your scratch files live in `/private/tmp/min-plus-exec`, outside the repo, because the command includes untracked files.
- [ ] Commit `min-plus T6: docs and record`. Leave the record's sections "Execution results (filled at close-out)" and "Authoring token total (filled by controller)" empty for now.
- [ ] STOP/BLOCKED: any `Expect` above not met (see the STOP rule at the top of "Tasks").

## Gates (controller, after Task 6)

**G1 — full Lean build** (background; ONE call listing all five targets: the two default targets `LeanNCD` and `Tests`, then the three explicit ones):
```bash
bash <L>/scripts/lake-build.sh <L> LeanNCD Tests JaxExperiment SemanticCoreSpike IndexedExecutionExperiment
```
Gate: exit 0 and no `error:` line in the log (every `#guard`, `#guard_msgs` and throwing pin is compiled by these targets; a skipped target is a failed gate, Rule 12). Record the job count and seconds. The previous slice measured default 8846 jobs / 1129 s, `JaxExperiment` 8528, `SemanticCoreSpike` 8498, `IndexedExecutionExperiment` 8730 / 1111 s as separate builds (measurements of that tree, not gates; a single call has no per-target counts). Write every recorded gate line (G1, G2, G3) to `<S>/gates.md` as it is observed: the Lens B review reads that file.

**G2 — Python/JAX** (the two full smokes may run in parallel with each other and with G1, since they only read the generated modules of Task 4; nothing in Tasks 5-6 changes them):
```bash
<PY> <J>/evalplan_nonlin_smoke.py float64 <J>/.cache/generated_evalplan_nonlin_smoke64.py
<PY> <J>/evalplan_nonlin_smoke.py float32 <J>/.cache/generated_evalplan_nonlin_smoke32.py
```
Expect exit 0 and the last lines `91 float64 nonlinearity fixtures within rtol 1e-12 / atol 1e-14 of Lean (eager + jit)` and `82 float32 nonlinearity fixtures within rtol 1e-05 / atol 1e-06 of Lean (eager + jit)`. These two lines were NOT re-observed at the prototype tip; they are the base wording (`88` / `79`, about 509 s / 517 s in parallel) with the Task 4 counts. Record the real lines; a different count is a STOP. G2 also includes the already-recorded Task 1 byte-identity, the Task 3 runner summaries (106/80 both precisions), and the Task 4 fast differential (24 fixtures) and `missing 0 added 3`: if any build or regeneration happened after Task 4 other than G1 and the one-time (RUNNER)/(GEN) of G3 step 2, re-run (GEN), (RUNNER), (FAST64), (FAST32) and require the same results.

**G3 — mutation** (serial, background; never during a build; never edit an `expect`; time ceilings: each Lean subset in step 4 and the full manifest in step 3 at most 60 min, the Python manifest at most 20 min; a step beyond its ceiling is hung: report it). `--out` tables go to `/private/tmp/min-plus-exec/`. **Runner mode.** Every mutation run below uses `--control end` (a tool flag merged to `main` before this plan runs; behaviour otherwise unchanged): the per-entry rebuild after each restore is skipped when the mutated build failed and the file is byte-identical, and ONE control build of all selected targets runs at the end (Lean: the summary then has the line `Control build at end: PASS (1/1 exit 0).` and each table cell reads `deferred (control at end: yes)`; Python: one control per verifier). Per-entry `PASS` lines are provisional: the run is green only if the FINAL table has every row PASS and the control line is PASS (exit 0); a `=== CONTROL BUILD FAIL ===` line is a STOP. The 'observed' times quoted below were measured with the old per-entry rebuild; expect roughly half for Lean (measured on 4 entries: 534 s became 231 s) and about a third for Python; the ceilings stay as they are. A mutant that builds green still rebuilds per entry and is reported as a finding, as before.
1. `--check` of every manifest this slice touches or runs (seven commands, `mutation-manifest.sh --check <L> <manifest>`): `papers/min_plus_jax_mutations_post.json` (10 entries), `papers/f32_jax_mutations_post.json` (15), `papers/semantics/jax_scan_mutations_post.json` (11), `papers/semantics/jax_boolean_reach_mutations_post.json` (9), `papers/semantics/jax_maxplus_mutations_post.json` (2), `papers/explicit_empty_base_mutations_post.json` (6), `papers/semantics/jax_scatter_mutations_post.json` (6). Each prints `manifest OK: <n> entries, <n> selected, every old-string unique` (observed at authoring).
2. Regenerate ONCE, before any mutation run (nothing below changes the runner's or the generator's inputs: every Lean cycle restores and rebuilds; never regenerate or rerun these while a Python manifest runs): (RUNNER), expect the Task 3 summaries (this regenerates the gitignored max-plus bundles that R4/R5 need); then (GEN), expect `wrote 91 ... 82 ...` (the `.cache` nonlin modules that the `evalplan_nonlin_ivlift_fast` verifier reads through the symlinks).
3. New Lean manifest, full (~15 min observed): `bash <L>/scripts/mutation-manifest.sh --control end --out /private/tmp/min-plus-exec/g3_minplus_lean.md <L> <WT>/papers/min_plus_jax_mutations_post.json`. Expect ten `MANIFEST VERDICT: PASS` lines (E-a..E-g, G-a..G-c; E-f is killed only through the `JaxExperiment` drivers, so its targets include `JaxExperiment`), exit 0.
4. Legacy entries at the final tree, by label prefix (the set the prototype observed killed at the tip). Quote each prefix as shown (`'J1 ('` must not also select J10-J15):
```bash
bash <L>/scripts/mutation-manifest.sh --control end --out /private/tmp/min-plus-exec/g3_jax_scan.md <L> <WT>/papers/semantics/jax_scan_mutations_post.json JS-L-e4 JS-L-g1 JS-L-g3 JS-L-g4 JS-L-g5
bash <L>/scripts/mutation-manifest.sh --control end --out /private/tmp/min-plus-exec/g3_br.md <L> <WT>/papers/semantics/jax_boolean_reach_mutations_post.json BR-T2-NO-BOOLEAN-NODE-META
bash <L>/scripts/mutation-manifest.sh --control end --out /private/tmp/min-plus-exec/g3_f32.md <L> <WT>/papers/f32_jax_mutations_post.json 'J1 (' 'J2 (' 'J3 (' 'J4 (' 'J5 (' 'J6 (' 'J7 (' 'J15 ('
bash <L>/scripts/mutation-manifest.sh --control end --out /private/tmp/min-plus-exec/g3_eb.md <L> <WT>/papers/explicit_empty_base_mutations_post.json 'EB1 (' 'EB5 ('
bash <L>/scripts/mutation-manifest.sh --control end --out /private/tmp/min-plus-exec/g3_scatter.md <L> <WT>/papers/semantics/jax_scatter_mutations_post.json JS-T1-06
```
Expect 5, 1, 8, 2 and 1 `MANIFEST VERDICT: PASS` lines (scan, boolean-reach, f32, EB, scatter: 17 legacy entries), exit 0 each. Observed: jax_scan about 442 s; the others were not timed (EB5 mutates the DSL elaborator and rebuilds the DSL chain twice: allow ~15 min for it).
5. New Python manifest (uses the bundles and modules step 2 regenerated; do not regenerate anything while it runs): `python3 <J>/mutation_python_manifest.py --control end <WT>/papers/min_plus_jax_mutations_python.json` (~15 min observed). Expect five `PASS R... | killed | restored (control deferred)` lines, exit 0. Never `--observe`.
6. MC-1, manual cycle (not a manifest entry: the mutant builds green, so `mutation-manifest.sh` would call it a survivor). Follow `<PK>/mc1.md` sections 1-5 with `W` replaced by `<WT>`:
   - Edit: in `<J>/EvalPlanCodegen.lean`, replace the single occurrence of the `old` line of `mc1.md`'s ready-to-paste entry by its `new` line (two-space indentation, as in the entry). For example:
```bash
python3 -c "import pathlib; p=pathlib.Path('<J>/EvalPlanCodegen.lean'); t=p.read_text(); o='  let tropical := TropicalDir.ofAlgebra? a.algebra\n'; assert t.count(o)==1; p.write_text(t.replace(o,'  let tropical := if a.terms.isEmpty then some TropicalDir.max else TropicalDir.ofAlgebra? a.algebra\n'))"
```
   - `bash <L>/scripts/lake-build.sh <L> JaxExperiment`: expect GREEN (observed 8528 jobs, 54 s). If it FAILS, that is a finding (a pin now sees the mutant): record it, restore, do not STOP.
   - (GEN): `wrote 91 ... 82 ...`; then (FAST64) only: expect a non-zero exit after a few seconds whose last line starts `AssertionError: kv_nat_empty eager Kh: non-finite value:` (slot 0 is `-inf`). A different first failing fixture, or exit 0: STOP and report.
   - Restore: `/usr/bin/git -C <WT> checkout -- leanncd/experiments/jax_bridge/EvalPlanCodegen.lean` (fallback if refused: `/usr/bin/git -C <WT> checkout -- leanncd/experiments/jax_bridge`, which only restores tracked files; `.cache/` is gitignored). Then `/usr/bin/git -C <WT> diff --stat` must print nothing; rebuild `JaxExperiment` (green, observed 48 s); (GEN); (FAST64) exit 0 with the 24-fixture `run_fixture ok` line.
   - Record: build verdict and time, the first failing line, the restore checks. (The prototype also probed the 24 fixtures one by one: only `kv_nat_empty` and `dp_min_empty` die; you need not repeat that probe.)

A survivor, a failing `expect`, a file not restored, or a red restore build is a STOP-and-report finding. Do not change any manifest, patch or test to make G3 pass. After any review fix, apply the rule in "Adjudication" (b) before re-running G3 entries.

## Reviews

Three dispatches (the Task 1 review and the two final lenses) plus one fix dispatch per finding group if needed. Each reviewer gets: the shell-harness preamble verbatim; read-only access to `<WT>` for the final lenses (the Task 1 review reads only the copies named below); they edit nothing but their findings file, which lives under `<S>` (outside the repo, so it never trips the status check of a later task; copied into `<PK>` at close-out); windows of at most ~60 lines (use `rg -n` to find a function, then read a window around it); and the instruction to APPEND each finding to its file as soon as it is found (severity, file + function name, the evidence command and output, suggested remedy), so a budget stop loses nothing. Budget per review: <= 60 turns, <= 250k context; T1 review <= ~3M cumulative tokens, each final lens <= ~6M. Reviewers do not build (the gates do); if a claim needs a build, they say so as a finding.

**Task 1 review** (dispatch after the Task 1 commit; findings to `<S>/review_task1.md`). Lens: behaviour-preserving refactor. Brief (fill in the Task 1 commit hash as `<T1 hash>`): "Review commit `<T1 hash>` on branch `min-plus-exec` against its parent (`/usr/bin/git -C <WT> show --stat <T1 hash>`, then `/usr/bin/git -C <WT> show <T1 hash> -- <one path>` per file; later commits are out of scope). Read sources ONLY as the T1 copies in `<S>/t1_review/` (Read/`rg -n` on those files); NEVER Read or `rg` a file under `<WT>`: the worktree moves to later tasks while you work, and a later task's code must not be blamed on this commit. Questions: (1) Does the diff change any observable behaviour for max-plus, real or Boolean programs? The controller's oracle (byte-identical generated fixtures and runner outputs, identical PASS lines) is evidence, not proof: look for paths the fixtures do not reach (error texts, refusal causes, the `.booleanReach` profile, float32 algebra lookups). (2) Is every `match` on `TropicalDir` and on `StateInit` in `TropicalDir.algebra`, `TropicalDir.initValue`, `TropicalDir.ofAlgebra?`, `TropicalDir.ofAlgebraFor?`, `JaxRenderProfile.admitsTropical`, `JaxRenderProfile.admitsStateInit`, `tropicalAlgebraTag`, `tropicalSemantics`, `stateInitMarker` free of wildcard arms (`| _ =>`)? (3) Is any Bool parameter or local still named `maxPlus` (only the profile constructor `.maxPlus` may keep the name)? (4) Is the base's silent `"zero"` state-init fallback gone, and does an unknown tag or marker in `_algebra` / scan-state construction of `evalplan_affine_runtime.py` raise the SAME `ValueError` text as at base? (5) Do the ten re-anchored manifest entries keep their original intent (same kind of mutation on the new text)? Context: `<PK>/audit.md` sections B.1-B.3 and D."

**Final whole-branch review, two lenses in parallel** (after G1-G3 are green; diff `main...min-plus-exec`):
- **Lens A — soundness / hazard** (findings to `<S>/review_soundness.md`): "Can min-plus still be rendered silently as real, or with the wrong init, anywhere on the JAX path? Trace `jaxAssignSupported` and `checkJaxScanSupport` (`Executable.lean`), `renderAffineFields`, `renderAffineFactor`, `renderAffineTerm`, `renderScanNode` (`EvalPlanCodegen.lean`), and `_algebra`, `_check_factors`, `_run_term`, `_run_node`, `_run_scan_node`, `_TROPICAL`, `_STATE_INIT` (`evalplan_affine_runtime.py`). Is every match on `TropicalDir` and `StateInit` wildcard-free (`rg -n '\| _ =>'` inside those functions)? Does the default `.realOnly` profile still refuse every tropical statement and init? Are the min-plus refusals (a real reader of a min-plus history refused `stateReadNotCausal`; a min-plus reader of a max-plus history a `sourceInvariant` refusal) pinned (`ScanIversonRefusalTest`)? Is the empty-term base keyed by its own algebra (MC-1's hazard)? Anything accepted that the Lean reference would compute differently (identity `+inf`, `pos_inf`, signed-zero order of `_ordered_min`)?"
- **Lens B — reuse and executability** (findings to `<S>/review_reuse.md`): "Is any max/min logic still duplicated where the descriptor or a direction parameter would serve a real second call site (Lean emitter, runtime, `evalplan_maxplus_smoke.py`, `evalplan_nonlin_smoke.py` numpy models)? Duality (`min x = -max(-x)`) must NOT replace an independent model: flag it if used. Are the docs (`leanncd/AGENTS.md`, `leanncd/LeanNCD/Eval/Plan/AGENTS.md`, `leanncd/docs/test_portfolio.md`, `leanncd/experiments/jax_bridge/README.md`, `papers/min_plus_jax_record.md`) truthful against the code: every identifier exists (`rg -n`), every count matches the gate lines the controller recorded in `<S>/gates.md` (written during G1-G3, so it exists at review time; the record's results table is filled only at close-out and is not an input), no `File.lean:NNN` locator in shipped doc text?"

**Adjudication.** For each finding: (a) no action, with the reason, written under the finding; (b) fix: one fix dispatch per finding group, a separate commit `min-plus review fix: <topic>` after Task 6, followed by the targeted build of the touched targets and a re-run of every gate step that reads a touched file (a fix touching a manifest `expect` is not allowed). A fix that changes a file named in any manifest `expect` locator requires `rg -n '<touched basename>' <WT>/papers --glob '*mutations*.json'` and a re-run of every G3 entry whose `file` or `expect` names it; a failure caused only by a shifted line number is BLOCKED (report; the controller refreshes the locator), never a survivor and never an `expect` edit; (c) BLOCKED (real, load-bearing, not fixable without changing a patch's design): STOP before the merge and report. Do not reopen owner decisions.

## Close-out (one docs commit, after the reviews are adjudicated)

- [ ] Fill the table under "Execution results (filled at close-out)" of `papers/min_plus_jax_record.md` with MEASURED values only: base commit and branch tip; the six task commits (the row label says `T1a..T6`, the prototype's sub-commits: put your six hashes T1..T6 there); builds run with seconds; the two full-smoke lines; fast differential (21 after T1, 24 after T4, seconds); runner lines (base and Task 3); every manifest verdict (`--check` lines, `MANIFEST VERDICT` counts, Python PASS lines, MC-1 observation, the T1 legacy check, the check_all diff); the value-grep re-run; review outcome; deviations (always include this sentence: "The Task 5 patch carries the one-line locator refresh of `BR-T2-NO-BOOLEAN-NODE-META` (Task 1 re-anchors it, Task 5 refreshes it for the final tree)"; then any skipped step, Rule 12). Execution tokens (Rule 6): add a row `Execution tokens` under the table; if your environment has a Claude Code session id, run `python3 <WT>/.claude/skills/slice-plan/token-report.py <session-id>` and record the total in that row; otherwise write "not measured". Leave "Authoring token total (filled by controller)" empty.
- [ ] Re-run the value-grep (Task 6): nothing printed, exit 1.
- [ ] Copy the review findings into the package (a review with no finding leaves a one-line file `no findings`; create it if absent):
```bash
cp /private/tmp/min-plus-exec/review_task1.md <PK>/review_task1.md
cp /private/tmp/min-plus-exec/review_soundness.md <PK>/review_soundness.md
cp /private/tmp/min-plus-exec/review_reuse.md <PK>/review_reuse.md
```
- [ ] Commit the record and the review files: `/usr/bin/git -C <WT> add papers/min_plus_jax_record.md` and each of the three `<PK>/review_*.md` by explicit path, then commit `min-plus close-out: execution results and review findings`.

## Merge (Rule 13; only after G1-G3 green and the reviews clean or adjudicated)

```bash
/usr/bin/git -C /Users/williammacready/code/python/pyncd status --short
/usr/bin/git -C /Users/williammacready/code/python/pyncd merge --no-ff min-plus-exec -m "Merge min-plus-exec: min-plus on the JAX bridge (tropical-direction descriptor)"
/usr/bin/git -C /Users/williammacready/code/python/pyncd diff --stat main min-plus-exec
/usr/bin/git -C /Users/williammacready/code/python/pyncd worktree remove /Users/williammacready/code/python/pyncd/.claude/worktrees/min-plus-exec
/usr/bin/git -C /Users/williammacready/code/python/pyncd branch -d min-plus-exec
/usr/bin/git -C /Users/williammacready/code/python/pyncd log -1 --oneline
```
The primary checkout must be on `main` with no tracked change other than `.claude/settings.json`; the `diff --stat` must print nothing. If `worktree remove` refuses because of untracked files (`.superpowers/`, `.cache/`), first confirm `/usr/bin/git -C <WT> status --short` shows no tracked change, then use `worktree remove --force` on that path only. NEVER push. Report: `main` is ahead of `origin/main` by the package and slice commits. Do not delete `worktree-min-plus-plan` or any other branch or worktree (the controller decides).

## Risk table

| Task | Patch lines (`wc -l`) | +/- | Fixtures | Mutation cycles in-task | Builds |
|---|---|---|---|---|---|
| T1 | 627 | 181 / 85 | 0 (88/79 must stay byte-identical) | 4 Lean legacy + 4 Python legacy (at the T1 commit) | 3-target build; 4 mutant + 4 restore builds |
| T2 | 816 | 378 / 89 | 0 | 0 | 3-target build |
| T3 | 418 | 207 / 76 | 0 (runner 72 -> 106 checked views) | 0 | none (runner's no-op build) |
| T4 | 531 | 350 / 44 | +3 binary64, +3 binary32 (91/82) | 0 | none |
| T5 | 310 | 252 / 7 | 0 | 0 (`--check` only) | none |
| T6 | 370 | 242 / 20 | 0 | 0 | none |
| Gates | | | | G3: 10 Lean + 5 Python new, 17 legacy, MC-1 | G1: one 5-target build call; G3: about 2 builds per Lean mutant |

Highest risk: T1 (a refactor of a production gate whose correctness evidence is byte-identity) and T2 (the only task that changes what the gate admits). Wall time estimate, serial: setup + baselines ~20 min, T1 ~60 min incl. legacy check, T2 ~15 min, T3 ~5 min, T4 ~5 min, T5-T6 ~10 min, G1 ~45 min (G2 in parallel ~10 min), G3 ~2 h.

## Budget (CLAUDE.md Rule 6)

- Slice execution <= ~175M cumulative input tokens (cap). Expected far below: the previous slice, run the same way (controller applies patches, only reviews are dispatched), measured 14.9M. Per dispatch: <= ~250k context peak and <= ~60 turns; a dispatch that exceeds either says so in its report.
- Reviews: T1 <= ~3M; each final lens <= ~6M; a fix dispatch <= ~3M.
- The close-out records the measured total (or "not measured") and explains any overrun. Authoring tokens are filled by the controller.

## Parked / not done (Rule 14; rough cost in dispatches; none started)

- Min-plus on scatter, pointwise and axiswise: the gates are default `.realOnly` / absent by design; owner decision.
- `∅` KV-variant fixtures (windowed, multi-head, normalize) in min-plus or max-plus: about 1 dispatch each.
- Zero-step runtime validation (audit E1): pointwise/axiswise `fn`, captures and step writes are not validated at zero steps; a naive fix hits `ZeroDivisionError` in `len(idx) // steps`. About 1 Direct dispatch.
- Zero-step test record (audit E2): the zero-step Python negative tests start from records Lean never emits. About 1 Direct dispatch.
- OD-2: a raw plan built by hand bypasses the explicit-empty-base restriction (hand-built-AST bypass). About 2 dispatches.
- 35 pre-existing stale line locators in legacy manifests (J8-J14, BR-T2 four entries, JN-T1-01..08, JS-L-e3/e5/c1, JS-T1-01..05) and about 90 legacy entries whose `old` anchor no longer occurs once at the base (B5-C02, JN-T1-01/02/08, BR-T3 `iverson_admitted_in_maxplus-64/32` among them): pre-existing drift, untouched; `--check` keeps failing on those manifests exactly as at base (Step 0.4 / Task 5).

**State at authoring.** Base main `598e92f8`; package commit(s) `218eb449` plus one follow-up commit on branch `worktree-min-plus-plan`; plan written 2026-12-03 against the prototype tip whose task trees match `blob_hashes.md`; manifests checked with `--check` at that tip (seven `manifest OK`); full nonlin smoke lines at 91/82 not re-observed.
