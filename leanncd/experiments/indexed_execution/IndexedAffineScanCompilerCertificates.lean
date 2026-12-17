import IndexedAffineScanCompilerCertificateSupport
import IndexedAffineScanCompilerCertificateShift
import IndexedAffineScanCompilerCertificateStride
import IndexedAffineScanCompilerCertificateReversal
import IndexedAffineScanCompilerCertificateDeep
import IndexedAffineScanCompilerCertificateBoundary22
import IndexedAffineScanCompilerCertificateBoundary20
import IndexedAffineScanCompilerCertificateBoundary02
import IndexedAffineScanCompilerCertificateBoundary00

/-! Assembles the compiler certificates. The eight heavy `cbv` proofs live in
`IndexedAffineScanCompilerCertificate{Shift,Stride,Reversal,Deep,Boundary22,Boundary20,Boundary02,
Boundary00}` (built in parallel); the shared helpers and the donor lemmas live in
`IndexedAffineScanCompilerCertificateSupport`. This module keeps its original name so its importers
see the same declarations. -/

namespace IndexedExecutionExperiment.AffineScan.CompilerExamples

open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan LeanNCD.Semantics
open LeanNCD.Eval.Plan.ScanCompileTest Std

def shiftCompiled : CompiledExample 4 3 := successfulValue shiftExample shift_success
def shiftCertifiedProfile : Profile 4 3 := shiftCompiled.profile

theorem shiftCompiled_origin : shiftExample = .ok shiftCompiled :=
  successfulValue_origin shiftExample shift_success

theorem shift_profile_inhabited : Nonempty (Profile 4 3) := ⟨shiftCertifiedProfile⟩

theorem spatialDonor_success (donor : SpatialDonor) :
    (spatialDonorExample donor).isOk = true := by
  cases donor
  · exact shift_success
  · exact stride_success
  · exact reversal_success
  · exact deep_success
  · exact boundary22_success
  · exact boundary20_success
  · exact boundary02_success
  · exact boundary00_success

def spatialDonorCompiled (donor : SpatialDonor) :
    CompiledExample (spatialDonorD donor) (spatialDonorN donor) :=
  successfulValue (spatialDonorExample donor) (spatialDonor_success donor)

theorem spatialDonorCompiled_origin (donor : SpatialDonor) :
    spatialDonorExample donor = .ok (spatialDonorCompiled donor) :=
  successfulValue_origin _ (spatialDonor_success donor)

def strideCompiled : CompiledExample 4 3 := spatialDonorCompiled .stride
def reversalCompiled : CompiledExample 4 3 := spatialDonorCompiled .reversal
def deepCompiled : CompiledExample 4 3 := spatialDonorCompiled .deep
def boundaryCompiled : CompiledExample 2 2 := spatialDonorCompiled .boundary22
def zeroRecurrenceCompiled : CompiledExample 2 0 := spatialDonorCompiled .boundary20
def emptySpatialCompiled : CompiledExample 0 2 := spatialDonorCompiled .boundary02
def emptyBothCompiled : CompiledExample 0 0 := spatialDonorCompiled .boundary00

def strideCertifiedProfile : Profile 4 3 := strideCompiled.profile
def reversalCertifiedProfile : Profile 4 3 := reversalCompiled.profile
def deepCertifiedProfile : Profile 4 3 := deepCompiled.profile
def zeroRecurrenceCertifiedProfile : Profile 2 0 := zeroRecurrenceCompiled.profile
def emptySpatialCertifiedProfile : Profile 0 2 := emptySpatialCompiled.profile
def emptyBothCertifiedProfile : Profile 0 0 := emptyBothCompiled.profile

theorem strideCompiled_origin : strideExample = .ok strideCompiled :=
  spatialDonorCompiled_origin .stride
theorem reversalCompiled_origin : reversalExample = .ok reversalCompiled :=
  spatialDonorCompiled_origin .reversal
theorem deepCompiled_origin : deepExample = .ok deepCompiled :=
  spatialDonorCompiled_origin .deep

theorem zeroRecurrence_profile_inhabited : Nonempty (Profile 2 0) :=
  ⟨zeroRecurrenceCertifiedProfile⟩
theorem emptySpatial_profile_inhabited : Nonempty (Profile 0 2) :=
  ⟨emptySpatialCertifiedProfile⟩
theorem emptyBoth_profile_inhabited : Nonempty (Profile 0 0) :=
  ⟨emptyBothCertifiedProfile⟩


end IndexedExecutionExperiment.AffineScan.CompilerExamples

#audit_axioms IndexedExecutionExperiment.AffineScan.CompilerExamples allowing sorry
