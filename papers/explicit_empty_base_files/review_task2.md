# Review of Task 2 (commit d4278ec0, parent b1cbcc07)

Method: read-only; no build run. Compared `git show d4278ec0 --format=` against task2.patch with `diff`; read the touched files.

- (a) Hunks: committed diff is BYTE-IDENTICAL to `papers/explicit_empty_base_files/task2.patch` (`diff` rc 0, "Files are identical"). No finding.
- (b) Files: exactly the 5 planned (Ast.lean, ScanEmptyBaseTest.lean new, lakefile.toml, test Neutral.lean, test ScanOracle.lean); 310 insertions / 7 deletions as planned. `Stmt.isSortNeutral`: `| [] => true` arm plus docstring only; `r.nonlin == .identity &&` still evaluated first (a nonlinear empty sum is not neutral). `oracleNeutral`: accepts `factorCounts == []`, still requires `r.nonlin == .identity`. ScanOracle: exactly one pin flipped (`nbStmt [...] []` false -> true) plus its comment. lakefile: `ScanEmptyBaseTest` appended to the `JaxExperiment` globs only. No finding.
- (c) ScanEmptyBaseTest: `rg -c "^#guard"` = 36; no `#guard_msgs` in the file, so the count is exact. 13 rows (Row 1..13 comments), matches the plan. No finding.
- (d) Accepted predicate: `prepared?` is `(prepareEvalPlan ..).toOption` and every acceptance check uses `.isSome` / `rendersIverson` / `valuesAre` (which go through `prepared?`). `refusalCause == none` appears only in the docstring and is never used as a predicate. Refusals are pinned by `refusalCause .. == some (..)` (so a compile error cannot satisfy them). No finding.
- (e) Observed values all present as pins: maxOverMax H `[ninf,2,3]`, D `[0,ninf,2]` (+ equality with the explicit twin); realOverMax `.scan (.stateReadNotCausal "H" "H" 1 0 0)`; maxOverMin `.sourceInvariant (.sortCastUnsupported "D" "H")`; realOverReal/maxOverReal H `[0,2,3]`; copy max/min `[ninf,2,3]`/`[inf,2,3]`; recurrence max `[ninf,2,5]`, min `[inf,2,3]`, sum `[0,2,9]`; min-over-min H `[inf,2,3]`; Boolean vs explicit twin; coupled H `[ninf,2,3]`, G `[ninf,ninf,2]`; one-step `[ninf]`; output base Y `[ninf,2,3]`, H `[1,3,6]`; `scanStateStmts` rewrite sum/max/min. No finding.
- (f) Stray files: `git status --short` shows only the untracked `.superpowers/sdd/2026-11-30-explicit-empty-base/` (ledger, not part of the commit); commit touches no `.claude/settings*`. No finding.

Findings:
- LOW (observation, not a plan deviation; Rule 14: park): production `isSortNeutral` returns `true` for `[]` regardless of the LHS (it skips the "no LHS slot over two axes" check that the `[t]` arm applies), while `oracleNeutral` still requires `!collidingSlot` for `[]`. So test oracle and production disagree on an empty-terms statement with a two-axis LHS slot. Not reachable from surface programs (marker is scan-base only) and no corpus/pin row has that shape, so nothing fails; the ScanOracle comment "oracle agrees with production" is slightly overstated for that cell. ~0.2 dispatch to pin or align if wanted.
- NIT: the touched docstring/comment lines in Ast.lean, Neutral.lean, ScanOracle.lean exceed the surrounding wrap width (patch applied unmodified by design).

Verdict: diff equals the plan's claims for Task 2 and nothing else; no blocking findings.
