# D4: the checker parses write geometry into typed `CheckedWrite`s stored in `CheckedScanPlan` (FULL path, one slice)

Goal (refactor_program D4, review 04 P2-a): `runDenseScan` should consume checked evidence, not re-derive meaning from
the raw `AffineMap`s the checker already classified. `checkWrites` (`Eval/Plan/Scan.lean`) classifies every write's rows
(`writeRowKinds`), admits them (`baseWriteRowsOk`/`stepWriteRowsOk`), range-checks them, and then DROPS the
classification; `commitWrite` re-applies `applyAffine w.map` to the raw map, trusting a long docstring argument that the
checker's row analysis makes the arithmetic safe. After D4: `checkWrites` returns `CheckedWrite {stateIndex, outputSlot,
rows : Array WriteRowKind}` (every row recognised: no `Option`), `CheckedScanPlan` stores `baseWrites`/`stepWrites`, and
`commitWrite` computes each state coordinate from the row KIND (`pinned lit` = lit, `free p` = output coordinate p,
`advancing i` = context coordinate i + 1, `strided p s o` = s * output coordinate p + o). `RawScanPlan` is unchanged.

Premise corrections found by reading (recorded in the D4 row):

* Reducing `baseWriteRowsOk`/`stepWriteRowsOk` to the cover/order clause and deleting the "MUST vs MAY NOT" docstrings is
  NOT done here: those predicates take `Array (Option WriteRowKind)` and are pinned at ~118 call sites in
  `ScanTest.lean`, including the frozen `stepWriteRowsOkNoClause1` oracle, which D10 (scan-test contract matrix) owns.
  The predicates stay the checker's specification; the typed rows are its output.
* `buildScanWriteIndex` (named in review 04) no longer exists; `commitWrite` is the only consumer of a write's map.
* Compile's phase-5 write checks (`checkScanWrites`) keep calling `writeRowKinds` directly: they need per-dimension
  SOURCE locators the checker's errors do not carry. Parked (M, medium): unify them behind one parser returning a typed
  failure reason.

Behaviour: unchanged. The unrecognised-row throw is `writeGeometryNotAdmitted` at the point `admitted` was thrown, so
the error and its priority are identical. For every recognised row the new coordinate equals `applyAffine` (the kinds
are defined from the coefficient rows).

Guards (measured, not assumed): `ScanTest` (differential and rejection fixtures), `ScanDense32Test`, golden (3907),
the L6 law mutant. Hand mutants of each coordinate arm of the new `CheckedWrite` coordinate rule (pinned, free,
advancing, strided) must be killed by `Tests`; a survivor gets a pin.

Tasks: (1) `CheckedWrite`, `checkWrites` returns it, `CheckedScanPlan` stores it, `commitWrite` and `runDenseScanWith`
use it; build `LeanNCD Tests`; golden check. (2) coordinate-arm mutants; pin survivors. (3) `full-build.sh`, law mutants,
live manifests anchored; docs (D4 row, `Plan/AGENTS.md`); whole-branch review; merge.
