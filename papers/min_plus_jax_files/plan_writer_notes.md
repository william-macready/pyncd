# Plan-writer notes (authoring dispatch b, 2026-12-03)

Plan: `leanncd/docs/superpowers/plans/2026-12-03-min-plus-jax.md`. Brief-vs-tree inconsistencies first (the tree wins).

## Inconsistencies found (brief or package vs tree)

1. TREE HASHES ARE NOT CHECKABLE BY THE EXECUTOR. `blob_hashes.md` "Tree after this task" values equal `git rev-parse <proto-commit>^{tree}`
   (verified: 1afb566c = 2810772e^{tree}, ..., af3714f5 = f80e7c8b^{tree}), i.e. trees WITHOUT the package files. The executor's base is
   main fast-forwarded to the package commit (adds `papers/min_plus_jax_files/` + the plan), so `git write-tree` can never match.
   The plan verifies every touched file's blob (`git hash-object`, all paths of each task, not two) plus `git diff --cached --name-status`
   instead, and says why. Untouched files cannot change under `git apply`, so this is equivalent.
2. SLICE-INTRODUCED STALE LOCATOR. `BR-T2-NO-BOOLEAN-NODE-META` (papers/semantics/jax_boolean_reach_mutations_post.json) was re-anchored
   by T1 with an expect naming EvalPlanCodegen.lean line 2856, correct at the T1 tree (verified: line 2856 of `2810772e:` is the killing `#guard`).
   T2 inserts lines above it: at the tip the same `#guard` is at line 2961, and no later task updates the manifest. The T5a commit message
   says "Locator sweep found no slice-shifted locators": wrong for this entry. Plan response: run the T1-touched legacy entries
   (BR x3, MAX-L-DEFAULT, MAX-P x4) at the T1 commit, where the prototype observed them; at G3 run only the final-tree set the brief
   says was observed. SUPERSEDED: the controller refreshed the locator and folded it into task5.patch (see the resolution note under item 3); it is no longer parked.
3. `--check` at the tip: all seven touched/run manifests print `manifest OK` (min_plus 10, f32_jax 15, jax_scan 11, boolean_reach 9,
   maxplus_post 2, explicit_empty_base 6, jax_scatter 6). Over ALL 72 Lean manifests under papers/ (files matching `*mutations*.json`
   containing `"targets"`), 19 exit 125 at the tip; of the Python manifests only jax_boolean_reach_mutations_python.json has 2 bad
   anchors. The BASE set was NOT measured by me (no base worktree); "base = tip set + f32_jax" is the brief's claim, kept as the
   expected value, and the executor measures base before T1.
   RESOLVED BY THE CONTROLLER after item 2 was found: the locator was refreshed to the final-tree guard (observed PASS) and folded into
   task5.patch (commit T5c on the prototype); the plan now runs that entry at G3 and keeps the T1-commit check as well.
4. Record row "Per-task commits (T1a..T6)" names the prototype's sub-commits; the executor makes six commits T1..T6. Told the executor
   to list its six hashes there (filling a table cell, not rewording the record).
5. Brief "+32 siblings": means each of the 3 new fixtures has a `32` sibling (+3 binary64, +3 binary32 = 91/82), confirmed by the
   generated module at the tip (91 `{"name"` lines; dp_min_* inserted at lines 76-78, i.e. in the MIDDLE of the list, so a
   prefix/`head` comparison would be wrong; the plan uses a line-set comparison: missing 0, added 3).
6. The max-plus runner `--out-dir` also decides the relative path written into the `.cache/generated_evalplan_maxplus_smoke{64,32}.py`
   bundles; the plan forbids `--out-dir` (use the default and `cp` for the baseline), else R4/R5 and MAX-P would read scratch files.
7. `mutation_python_manifest.py --observe` REWRITES the manifest; the plan forbids it. It has no label filter, so the T1 MAX-P check
   uses a selection copy in the scratch dir (entries byte-identical, `file` resolves relative to the tool's directory, verified).

## Assumptions not verified (stated as such in the plan)

- Byte-identity after T1 of `result{64,32}.json`, `runtime{64,32}.log` and the two driver logs: these contain bits/counts, no
  timing keywords (checked), but the prototype's oracle record for them is not in the package. Plan: identical expected, STOP if not.
- Full nonlin smoke lines `91 float64 ...` / `82 float32 ...`: not re-observed at the tip; wording copied from the base record
  (`papers/jax_iverson_lift_record.md` execution paragraph: `88 float64 nonlinearity fixtures within rtol 1e-12 / atol 1e-14`, 509 s).
- T1/T2 targeted build time (three targets): not logged by the prototype; the plan gives a 15 min budget.
- Runtime of the T1 MAX-P selection (4 Python entries, maxplus smoke verifier) and of the f32 J1-J7+J15 / EB1+EB5 / JS-T1-06 G3
  subsets: not measured; only jax_scan's 442 s and the new manifests' ~15 min each are observed (brief).
- `setup-python.sh` needs network (pip). If it fails, the plan says STOP.
- Whether a GPT executor has a session id for `token-report.py`: plan says "not measured" otherwise.

## Verified by the plan writer (cheap, read-only)

- Every path the plan names exists (`ls`); identifiers it names grepped at the tip (descriptor functions, pins, runner cases, pins
  `dp_min_*_pins`, the `unsupportedScanAxes` pin, manifest label prefixes E-a..G-c and R1..R5, MAX-P labels, MC-1 anchor once).
- The record's value-grep command, run at the prototype tip with `git -C`: no output, exit 1.
- Fast differential prints `run_fixture ok: [...]` then `wall ...s` (no count line); the plan gates on the name list.
- `git apply --check` of the patches was NOT run (no base worktree); the controller verified application.

## Numbers left out on purpose

- Per-file line numbers of anything (no `File.lean:NNN` in the plan).
- Prototype commit hashes other than the base (the plan must not depend on proto branches).
- Job counts as gates: listed as previous-slice measurements only (8846 / 8528 / 8498 / 8730).
