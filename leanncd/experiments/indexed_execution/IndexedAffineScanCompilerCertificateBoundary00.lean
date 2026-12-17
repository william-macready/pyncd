import IndexedAffineScanCompilerCertificateSupport

/-! The `boundary00` donor certificate, split out of `IndexedAffineScanCompilerCertificates` so the seven
`close_spatial_donor` proofs build in parallel. The `attribute [local ...]` lines and the local
`cbv_simproc` (named per module: simproc names are global constants) reproduce the state the proof had
in the single-module file. -/

namespace IndexedExecutionExperiment.AffineScan.CompilerExamples

open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan LeanNCD.Semantics
open LeanNCD.Eval.Plan.ScanCompileTest Std

attribute [local cbv_opaque] Std.HashMap.toList
attribute [local cbv_opaque] Std.HashMap.contains Std.HashMap.get? Std.HashMap.getD
attribute [local cbv_eval] string_beq_self word_beq_self decide_eq_self
attribute [local cbv_eval] hashMap_toList_singleton hashMap_toList_singleton_capacity
attribute [local cbv_eval] Std.HashMap.toList_emptyWithCapacity
attribute [local cbv_opaque] LeanNCD.scheduleAlgebras LeanNCD.checkSortCasts
attribute [local cbv_opaque] LeanNCD.Eval.Plan.inferAxisSizesFromSignature
attribute [local cbv_opaque] LeanNCD.collectDefinitions LeanNCD.collectorShapeObligations
attribute [local cbv_opaque] LeanNCD.Eval.Plan.InputSignature.ofDenseInputs
attribute [local cbv_opaque] certifyProfile LeanNCD.validateScheduled

local cbv_simproc cbv_eval foldLiteralListBoundary00 (@List.foldl _ _ _ _ _) :=
  foldLiteralList

attribute [local cbv_opaque] List.foldl

set_option cbv.maxSteps 500000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
-- TOOLCHAIN-4.37 SORRY: the `close_spatial_donor SpatialDonor.boundary00` proof (git history) stalls in `cbv`
-- on Lean 4.37 (its last stage runs past 35 min; 4.30 took ~130 s). Re-prove before relying on it.
theorem boundary00_success : (spatialDonorExample .boundary00).isOk = true := by
  sorry

end IndexedExecutionExperiment.AffineScan.CompilerExamples
