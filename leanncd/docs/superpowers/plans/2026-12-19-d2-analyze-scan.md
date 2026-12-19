# D2: `analyzeScan` (pure) + `compileScan` = analysis + emit (FULL path, one structural slice)

Goal (refactor_program D2, review 04 P2-b): `compileScan` in `Eval/Plan/Compile.lean` (546 lines, phases 0-6 in one
`do` block) becomes `analyzeScan` (phases 0-2: context extents, slot discipline, state/scratch classification, per-state
geometry; pure, public, directly testable) followed by `emitBase`, `emitStep`, `checkScanWrites` (phase 5), `assembleScan`
(phase 6 + the causality locator). `compileScan` itself <= 250 lines (target: ~25). Premise corrections found by reading:

* P1-a..e of review 04 were done in Stage C (C1-C4: `StateInfo`, one causality loop, one extent rule), so this slice
  starts from the C-stage shape, not the review's line numbers.
* The accept clause "no `ScanCompileError` thrown in emission code" is only half achievable without changing error
  priority: the read-availability throws (`stateReadInBaseBlock`, `blockReadNotAvailable`) sit between phase 2 and the
  first emission shape error, and the step one between base emission and step emission. Moving them into the analysis
  would reorder two-defect programs, so they stay as the head of `emitBase`/`emitStep` (the capture pre-pass). Recorded
  in the D2 row.
* The nonlinearity tail is still written twice (base, step); folding it is D3's `emitStmt`, not this slice.

Design: `ScanAnalysis {scanName, axes, historyExtents, stepExtents, stepSizes, baseParts, recurParts, resultOf,
scratchOf, states}`; `compileScan` takes the `ScanNode` and takes its state names from `ScanNode.stateNames` (D1's
single definition; `scanStateStmts` rewrites annotations only, never names), so `states.map (·.name)` replaces the
fourth private derivation. Statement text inside the phases moves, it is not rewritten, so line-anchored mutants keep
resolving.

Guards (measured before the change, not assumed): `ScanCompileTest`, `ScanTest`, `DifferentialTest`, the 26 live
manifests (ref_align, f32c, guarded_causality, step_mask, explicit_empty_base target these phases), golden (3907),
`laws-mutants.py` L6 (per-state bookkeeping). Error priority between the phases is checked with order-swap mutants of
the composition (emitStep before emitBase, checks before emission); a surviving swap gets a two-defect pin.

Tasks: (1) analysis/emit split in one commit, build `LeanNCD Tests`, golden check; (2) order-swap mutants, pin any
survivor; (3) live-manifest re-anchor + re-run, `full-build.sh`, law mutants; (4) docs (D2 row, `Plan/AGENTS.md`),
whole-branch review, merge.
