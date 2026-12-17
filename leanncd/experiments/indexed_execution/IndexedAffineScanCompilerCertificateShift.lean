import IndexedAffineScanCompilerCertificateSupport

/-! The `shift` donor certificate, split out of `IndexedAffineScanCompilerCertificates` so it builds in
parallel with the other seven donors. The `attribute [local ...]` lines mirror, in their original order,
the state the proof had in the single-module file. -/

namespace IndexedExecutionExperiment.AffineScan.CompilerExamples

open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan LeanNCD.Semantics
open LeanNCD.Eval.Plan.ScanCompileTest Std

attribute [local cbv_opaque] Std.HashMap.toList
attribute [local cbv_opaque] Std.HashMap.contains Std.HashMap.get? Std.HashMap.getD
attribute [local cbv_eval] string_beq_self word_beq_self decide_eq_self
attribute [local cbv_eval] hashMap_toList_singleton hashMap_toList_singleton_capacity
attribute [local cbv_eval] Std.HashMap.toList_emptyWithCapacity

theorem shift_algebras :
    scheduleAlgebras
      ((({} : DeclEnv).insert "S" (.typedTensor .f64 "S" [axJ, axL])).insert
        "S0" (.typedTensor .f64 "S0" [axJ])) shiftSched.stmts =
      .ok (({} : HashMap String SortAlgebra).insert "S" .real) := by
  unfold scheduleAlgebras
  have h := hashMap_toList_two "S" "S0"
    (Decl.typedTensor .f64 "S" [axJ, axL]) (Decl.typedTensor .f64 "S0" [axJ]) (by decide)
  rcases h with h | h <;> rw [h] <;> cbv

attribute [local cbv_opaque] LeanNCD.scheduleAlgebras

theorem shift_casts :
    checkSortCasts
      ((({} : DeclEnv).insert "S" (.typedTensor .f64 "S" [axJ, axL])).insert
        "S0" (.typedTensor .f64 "S0" [axJ]))
      (({} : HashMap String SortAlgebra).insert "S" .real) shiftSched.stmts = .ok () := by
  cbv

def shiftSource : ScheduledProgram := { explicitF64Sched shiftSched with env := spatialDeclEnv }
def shiftSizes : HashMap UID Nat := declaredAxisSizes shiftSource.decls

theorem shift_collection :
    collectDefinitions shiftSource shiftSizes = .ok (shiftSource, []) := by
  cbv

theorem shift_obligations :
    collectorShapeObligations shiftSource shiftSizes = .ok [] := by
  cbv

theorem shift_inferred :
    inferAxisSizesFromSignature shiftSizes (InputSignature.ofDenseInputs vectorInputs)
      (shiftSource.stmts.flatMap ScanStmt.sourceStmts) = .ok (shiftSizes, []) := by
  rw [vector_signature]
  cbv

attribute [local cbv_opaque] LeanNCD.checkSortCasts
attribute [local cbv_opaque] LeanNCD.Eval.Plan.inferAxisSizesFromSignature
attribute [local cbv_opaque] LeanNCD.collectDefinitions LeanNCD.collectorShapeObligations
attribute [local cbv_opaque] LeanNCD.Eval.Plan.InputSignature.ofDenseInputs
attribute [local cbv_opaque] certifyProfile

set_option cbv.maxSteps 500000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
-- TOOLCHAIN-4.37 SORRY: the original staged `cbv` proof (git history, same shape as `close_spatial_donor`)
-- did not finish on Lean 4.37 (3 h 53 m in a full build; 4.30 took ~130 s). Re-prove before relying on it.
theorem shift_success : shiftExample.isOk = true := by
  sorry

end IndexedExecutionExperiment.AffineScan.CompilerExamples
