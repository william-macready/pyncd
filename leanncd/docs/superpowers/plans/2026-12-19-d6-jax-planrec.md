# D6: `PyLit` + `PlanRec`; fallible `lower`, total `encode`/`print` (plan)

Path: Stage D, FULL path (emitted-byte contract, live mutation anchors). Base: local main 0d080ab05.
Row: D6 in `leanncd/docs/refactor_program.md`; design: `architecture_review/08-jax-emission.md` section 3 and P1-c.
The Python runtime reads only the emitted text, so the law is byte identity of every driver output.

## Premise corrections (measured)

- Review steps 1-6 describe the generator before B7; today it is already split (`jax_emit/EvalPlanCodegen.lean`,
  1121 lines, tests moved out). The affine renderers are the 15 private `render*` string builders; the five
  `py*ListLit` helpers are down to `pyShapeTuple`, `pyNatListLit`, `pyUInt64ListLit` used by drivers and tests.
- `PlanRec` is split into `NodeRec` (assign, scatter, pointwise, axiswise: the nodes a scan block may hold) and
  `PlanNode` (adds `scan`); a scan block cannot hold a scan, so no mutual recursion. `Block ν` is the one header
  record for a plan, a scan base block and a scan step block (emitted three times as text before).
- Out of scope (Rule 14, parked): `SupportedAssign` from the gate (review P2-a, touches `Executable.lean`); moving
  the driver fixture envelopes onto `PyLit` (review P2-c `FixtureKit`); rewriting scan tests as `PlanRec` equalities.
  A local `Semiring` classifier replaces the two Bool parameters of the factor/term renderers (the "local classifier
  first" the review allows).
- `include` is a Lean keyword: record fields are `includeTable`/`table`.

## Design

- `PyLit.lean`: `PyLit` (int, bool, str, list, tuple, dict over `List`) and `PyLit.print`, structural (mutual over
  the nested lists), so total with no `partial`. `pyStrLit` moves here.
- `PlanRec.lean` (imports `PyLit` only): `FactorRec`, `TermRec`, `AssignRec`, `NodeRec`, `Block`, `CaptureRec`,
  `WriteRec`, `ScanRec`, `PlanNode`, `PlanRec`, each with a total `encode`. Field order is key order; each record key is
  written once. The quirks are encoded once: an assignment node has no `"kind"`, a scatter's `"context_pos"` is last, a
  mask-context-rank marker needs an include table and a nonzero rank, semiring markers only for tropical/Boolean.
- `EvalPlanCodegen.lean`: the `render*` string builders become `lower*` functions returning records (the only
  fallible step, error order unchanged: scatter placement after the step-context check, assignment fields before its
  step-context check). The public entry points keep their names and signatures as `lower... |>.encode.print`:
  `renderScanNode`, `renderAffinePlanPositional`, `renderAffinePlanNamed`, `renderAffineAssign`.

## Guards and mutants

- Byte identity: `golden.sh check` (the JAX drivers' outputs are inside its 3907 hashes) and the ~110 string `#guard`s
  of `EvalPlanCodegenTest`/`ScanAffineEmitTest`, which are unchanged. New `#guard`s at the END of `EvalPlanCodegenTest`
  (so no `expect` line shifts) pin `PyLit.print` and the record quirks above.
- 18 live mutants anchor on emitter text, 12 of them on text that moved (`J4 J5 J6`, `BR-T2-NO-BOOLEAN-NODE-META`,
  `BR-T2-NO-BOOLEAN-READ-TAG`, `BR-T2-IVERSON-ADMITTED-EVERYWHERE`, `JN-T1-04 06 07`, `JS-T1-04 05`; `J12` pins an
  emitter line). They are re-pointed mechanically (three into `PlanRec.lean`) and every touched entry is re-run
  (`--control end`). No new mutants.
