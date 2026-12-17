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
theorem shift_success : shiftExample.isOk = true := by
  rw [show shiftExample = compileExample shiftSched vectorInputs 4 3 from rfl, compileExample_isOk]
  cbv
  have ha := shift_algebras
  dsimp only [shiftSched, recurrenceSched, stateFactor, Prototype.spatialSched, axisPosSched, axJ, axL,
    Std.HashMap.instEmptyCollection, EmptyCollection.emptyCollection] at ha
  rw [ha]
  cbv
  have hc := shift_casts
  dsimp only [shiftSched, recurrenceSched, stateFactor, Prototype.spatialSched, axisPosSched, axJ, axL,
    Std.HashMap.instEmptyCollection, EmptyCollection.emptyCollection] at hc
  rw [hc]
  cbv
  have hcollect := shift_collection
  cbv at hcollect
  rw [hcollect]
  cbv
  have ho := shift_obligations
  cbv at ho
  rw [ho]
  cbv
  have hs := vector_signature
  cbv at hs
  rw [hs]
  cbv
  have hi := shift_inferred
  rw [vector_signature] at hi
  cbv at hi
  rw [hi]
  cbv
  change (certifyProfile _ _ 4 3).isOk = true
  rw [certifyProfile_isOk]
  cbv

end IndexedExecutionExperiment.AffineScan.CompilerExamples
