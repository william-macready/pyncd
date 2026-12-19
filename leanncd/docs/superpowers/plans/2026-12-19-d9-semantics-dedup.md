# D9: state Theorem 31.3 once; merge `admitAffineWrite` (plan)

Path: Stage D, FULL path (proof surface, mutation anchors). Base: local main 3343584e7.
Row: D9 in `leanncd/docs/refactor_program.md`. Decision D2: the semantics tower is a frozen spec and
differential oracle, so this stays a small proof cleanup.

## Premise corrections (measured)

- The review's F6 says the five corollaries exist three times (plain, `_F`, `_FE`). `Faults.lean`'s `_FE`/`_E`
  theorems are ALREADY one-line wrappers over the plain/`_F` ones (they only add `runFromE_run`). Only plain and `_F`
  duplicate, about 55 lines of proof bodies, so the review's "shrink by 120 lines" target is not reachable.
- `terminal_adequacy` / `terminal_adequacy_F` and `runPlan_R` / `runPlan_R_F` conclude the same statements, so the
  corollaries can be proved once from those two statements.

## Design (Task 1)

`Correctness.lean` gains `RunDichotomy ops π η` (the shared conclusion of `runPlan_R`/`runPlan_R_F`) and
`TerminalAdequate ops π η` (the shared conclusion of `terminal_adequacy`/`terminal_adequacy_F`), then the five
corollaries once as `done_correct_of`, `failed_correct_of`, `done_or_failed_of`, `done_of_model_of`,
`done_iff_model_of`. `done_correct`, `failed_correct`, ..., and the `_F` forms keep their names and statements (names
are mutation and doc anchors) and become one-line applications. `Faults.lean` is unchanged.

## Task 2: merge `admitAffineWrite`

Time-boxed. `admitStatement_fields` is a control-flow-sensitive proof (it `split`s and `cases` through the `.assign`
arm), so parameterising the arm by an output-admission function may break it. If the bare instance's theorem cannot be
kept unchanged within a few attempts, park the merge with the measured reason.

## Guards

Everything here is a proof, so the guard is the build: `LeanNCD` and `Tests` (law tests and `#print axioms` audits).
Mutation manifests under `papers/semantics/` that anchor the touched files are run via `check-live-manifests.py` and
`mutation-manifest.sh` on the affected entries. No new manifests.
