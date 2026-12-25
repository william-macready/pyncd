import Semantics.AxiomAudit
import Semantics.CollectionModelTest
import Semantics.ContractTest
import Semantics.ExecutableReferenceTest
import Semantics.NativeTest
import Semantics.PlanCorrectnessTest
import Semantics.PlanFaultsTest
import Semantics.PlanFusionCorrectnessTest
import Semantics.PlanMultiSortTest
import Semantics.PlanRetireTest
import Semantics.PlanReuseStorageTest
import Semantics.PlanReuseTest
import Semantics.PlanReuseWrapperTest
import Semantics.PlanRunTest
import Semantics.PlanScanHistoryOracleTest
import Semantics.PlanScanHistoryTest
import Semantics.PlanSimulationTest
import Semantics.PlanValidityTest
import Semantics.RankedMachineTest
import Semantics.ReferenceMachineTest
import Semantics.SourceBindingBoundaryTest
import Semantics.SourceBindingRenameTest
import Semantics.SourceBindingUIDTest
import Semantics.SourceCorrespondenceBoundaryTest
import Semantics.SourceCorrespondenceCollectionTest
import Semantics.SourceCorrespondenceTransportTest
import Semantics.SourceDiagnosticExecutionTest
import Semantics.SourceDiagnosticPayloadTest
import Semantics.SourceProgramGeometryTest
import Semantics.SourceProgramIdentityTest
import Semantics.SourceProgramOutcomesTest
import Semantics.SourceRawCorrespondenceTest

/-!
# Axiom audit for the `Semantics` test theorems

`Semantics/AxiomAudit.lean` audits `LeanNCD.Semantics` as the library alone defines it. The
theorems that live in the test modules (pins, certificates, endpoint corollaries) used to be
covered by hand-written `#print axioms` lines after each theorem, which printed a list and
failed on nothing. This module replaces them: it imports the test modules that carried such
lines (refactor program B8) and audits their namespaces with the same strict check, so a
`sorry`, `native_decide` or new `axiom` in any of them fails the build.

- `LeanNCD.Semantics` now also covers the shared fixture namespaces
  (`LeanNCD.Semantics.PlanFixtures`, `LeanNCD.Semantics.Fixtures`, …).
- The `Source*Test` namespaces below have their own top-level names.
- `SourceRawCorrespondenceTest` holds Lean 4.37 `cbv` sorries (`SORRY_INVENTORY.md`,
  `scripts/sorry.ledger`), so it is audited with `allowing sorry`; the ledger gate bounds how
  many there may be.

Not covered (a limit of `#audit_axioms`, not a choice): `private` declarations, whose names
carry a `_private` prefix and so fall outside every namespace.

A new test module that states theorems must be imported here and its top-level namespace must lie under an
`#audit_axioms` line below; `scripts/check-axiom-audit-coverage.py` (in `full-build.sh`) fails otherwise.
-/

#audit_axioms LeanNCD.Semantics
#audit_axioms SourceCorrespondenceBoundaryTest
#audit_axioms SourceCorrespondenceCollectionTest
#audit_axioms SourceCorrespondenceTransportTest
#audit_axioms SourceDiagnosticExecutionTest
#audit_axioms SourceDiagnosticPayloadTest
#audit_axioms SourceProgramGeometryTest
#audit_axioms SourceProgramIdentityTest
#audit_axioms SourceProgramOutcomesTest
#audit_axioms SourceRawCorrespondenceTest allowing sorry
-- The two root-namespace theorems `Source/Adapter.lean` leans on (their `#print axioms` lines sat in
-- `Source/RawCorrespondence.lean` and were deleted with the others in B8).
#audit_axioms LeanNCD.assignUIDs_mapUID
#audit_axioms LeanNCD.assignUIDs_mapUID_covered
