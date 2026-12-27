import LeanNCD.Eval.Plan.Executable
import Eval.Plan.ScanTest

/-!
# Thread 5 (Tasks 1-5) — `ExecutionEvidence` / kernel-candidate / executable tests

Tests for `LeanNCD.Eval.Plan.Executable`'s full pipeline: `ExecutionEvidence`'s two constructors,
the candidate types (`AffineTableReadCandidate`, `OrderedAffineTableKernelCandidate`,
`EinsumExperimentKernelCandidate`, `JaxKernelCandidate`), `candidateEvidenceLabel`, private
constructor discipline (`JaxKernel`/`JaxExecutable`, Task 2/3), evidence aggregation, and the real
Task 5 validators (`validateAffineTable`/`validateEinsum`). No `sorry` anywhere in this file — every
fixture below is built through real `checkAssign`/`checkPlan`/`checkBindings` entry points, per
Task 5's guidance against literal `sorry` in test bodies (the earlier Task-1-era sketches that did
use `sorry` were removed once Task 5 supplied real fixtures over the same types).
-/

namespace LeanNCD.Eval.Plan.ExecutableTest
open LeanNCD.Eval.Plan

-- Test that evidence types exist and destructure
def evidenceOrdred : ExecutionEvidence := ExecutionEvidence.orderedReference64
def evidenceExp : ExecutionEvidence := ExecutionEvidence.optimizationExperiment

-- === Task 2: private JaxKernel constructor + validator ===
--
-- `JaxKernel`'s constructor is `private mk ::` (`Executable.lean`), so it cannot be invoked from
-- this file. The negative half is automated by the construction fence
-- (`scripts/check-sort-fence.py`), which requires a structure update of `JaxKernel` to be refused.
-- The line below stays commented out and must
-- never be uncommented in committed code:
--
-- def badKernel : JaxKernel .orderedReference64 := ⟨sorry, sorry, sorry⟩
--
-- Manually verified (2026-08-13) by uncommenting that exact line and running, from `leanncd/`:
--
-- lake env lean test/Eval/Plan/ExecutableTest.lean
--
-- Observed failure, exit code 1, literal captured stdout/stderr:
--
-- test/Eval/Plan/ExecutableTest.lean:47:49: error: Invalid `⟨...⟩` notation: Constructor for
-- `LeanNCD.Eval.Plan.JaxKernel` is marked as private
--
-- The line was re-commented immediately after confirming the failure; this file compiles clean
-- with it commented out, exercising only the positive half (construction via
-- `validateAndConstructKernel` works).

-- Correct way: use the validator.
def goodKernel (sigs : Array TensorSignature) (candidate : JaxKernelCandidate) :
    Except JaxKernelValidationError SomeJaxKernel :=
  validateAndConstructKernel sigs candidate

-- Test that the validator is the only way to construct a kernel: it either succeeds (producing a
-- kernel through the private constructor) or reports an error, never anything else.
def testPrivateConstructor (sigs : Array TensorSignature) (candidate : JaxKernelCandidate) : Bool :=
  match validateAndConstructKernel sigs candidate with
  | .ok _ => true      -- validator succeeded
  | .error _ => false  -- validator failed

-- === Task 3: plan-level executable structures + evidence aggregation ===
--
-- Field note vs. the Task 3 brief's Step 1 sketch: the brief says "add at END of ExecutableTests
-- namespace" — no such (plural) namespace exists in this file. Same as Task 2's field note,
-- appended inside the existing (singular) `LeanNCD.Eval.Plan.ExecutableTest` namespace instead of
-- opening a new one.

-- `aggregateEvidenceList`: all ordered-ref → ordered-ref; any experiment → experiment; empty → the
-- identity for "all" (ordered-ref). `#guard`s (not just compile-only defs) verify the actual
-- expected outcome, matching `CompileTest.lean`'s convention elsewhere in this directory.
def testAggregateAll : ExecutionEvidence :=
  aggregateEvidenceList .float64 #[.orderedReference64, .orderedReference64]

def testAggregateMixed : ExecutionEvidence :=
  aggregateEvidenceList .float64 #[.orderedReference64, .optimizationExperiment]

def testAggregateEmpty : ExecutionEvidence :=
  aggregateEvidenceList .float64 #[]

#guard testAggregateAll == .orderedReference64
#guard testAggregateMixed == .optimizationExperiment
#guard testAggregateEmpty == .orderedReference64

-- F32-JAX: the fold is keyed off the plan's storage kind. A binary32 plan's empty fold is its OWN
-- reference claim (`orderedReference32`), all-binary32 steps aggregate to it, and a step carrying
-- the OTHER kind's reference label is no reference claim at all (`optimizationExperiment`) — the
-- cross-kind cell is what pins that the fold compares against `orderedReferenceFor kind` rather
-- than "any ordered reference".
#guard aggregateEvidenceList .float32 #[] == .orderedReference32
#guard aggregateEvidenceList .float32 #[.orderedReference32, .orderedReference32] == .orderedReference32
#guard aggregateEvidenceList .float32 #[.orderedReference64] == .optimizationExperiment
#guard aggregateEvidenceList .float64 #[.orderedReference32] == .optimizationExperiment

-- `JaxExecutable`'s constructor is `private mk ::` (`Executable.lean`), same discipline as
-- `JaxKernel` in Task 2 — cannot be invoked from this file. Deliberately commented out; must
-- never be uncommented in committed code:
--
-- def badExecutable (candidate : JaxExecutableCandidate) : JaxExecutable candidate.evidence :=
--   ⟨candidate, rfl, sorry⟩
--
-- Manually verified (2026-08-13) by uncommenting that exact line and running, from `leanncd/`:
--
-- lake env lean test/Eval/Plan/ExecutableTest.lean
--
-- Observed failure, exit code 1, literal captured stdout/stderr:
--
-- test/Eval/Plan/ExecutableTest.lean:101:2: error: Invalid `⟨...⟩` notation: Constructor for
-- `LeanNCD.Eval.Plan.JaxExecutable` is marked as private
--
-- The line was re-commented immediately after confirming the failure; this file compiles clean
-- with it commented out, exercising only the positive half (construction via
-- `validateAndConstructExecutable` works).

-- A zero-step plan candidate: `aggregateEvidenceList kind #[] = orderedReferenceFor kind` (proved
-- `by simp [aggregateEvidenceList]` — neither `rfl` nor `decide` close it, see field note below),
-- so `evidence := orderedReferenceFor plan.plan.storageKind` is the only value that type-checks.
--
-- Field note: unlike `JaxKernel`'s analogous `aligned := rfl` (Task 2, a direct match on the
-- candidate's constructor, which unifies definitionally), `aggregateEvidenceList` goes through
-- `Array.all`/`Array.map`, whose kernel-level whnf reduction gets stuck on `Array`'s
-- well-founded-recursion internals for both `rfl` (`Type mismatch ... ?m.4 = ?m.4`) and `decide`
-- (`did not reduce to isTrue or isFalse`, confirmed by building each). `simp
-- [aggregateEvidenceList]` unfolds the definition and simplifies `#[].all _`/`#[].map _` via simp
-- lemmas rather than kernel whnf, which does close the goal.
def emptyPlanCandidate (plan : PreparedPlan) : JaxExecutableCandidate :=
  { source := plan
    steps := #[]
    evidence := orderedReferenceFor plan.plan.storageKind
    aggregated := by simp [aggregateEvidenceList] }

-- Test that the plan-level validator is the only way to construct a `JaxExecutable`: it either
-- succeeds (producing an executable through the private constructor) or reports an error.
def testValidateExecutable (plan : PreparedPlan) : Bool :=
  match validateAndConstructExecutable (emptyPlanCandidate plan) with
  | .ok _ => true      -- validator succeeded
  | .error _ => false  -- validator failed

-- === Task 5: real table/candidate validation ===
--
-- A minimal real identity-copy fixture (`Y[i] := X[i]`, mirroring `KernelDenseTest.lean`'s
-- `identityPlan`): one term, one factor, iteration domain size 3, built through the real
-- `checkAssign`/`checkPlan`/`checkBindings` entry points — no `sorry` placeholders anywhere below,
-- per Task 5's guidance against literal `sorry` in test bodies. This file only imports
-- `LeanNCD.Eval.Plan.Executable` (a default-build production module), so it deliberately does NOT
-- exercise `EvalPlanCodegen.lean`'s new `loweringToAffineTableCandidate`/`loweringToEinsumCandidate`/
-- `lowerCheckPlanToCandidate` (those live in the non-default `JaxEmit` library and are tested
-- there instead, inline in `EvalPlanCodegen.lean` itself) — candidates here are hand-built to the
-- same shape those lowering functions would themselves produce for this fixture.

def idSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 } ]

def idRead : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[3], oobPolicy := .zeroPad }

def idAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[3]
  , terms := #[{ iterationShape := #[3], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read idRead] }]
  , algebra := admittedAlgebra }

def idRaw : RawEvalPlan :=
  { tensorSigs := idSigs, inputSlots := #[0]
  , steps := #[.local (.assign idAssign)] }

-- Well-formed affine-table candidate: the iteration domain has 3 coordinates (0, 1, 2), and the
-- identity read maps each straight through to the same-numbered source index, all in-bounds.
def testValidAffineCandidate : Bool :=
  match checkAssign idSigs idAssign with
  | .error _ => false
  | .ok checked =>
      let table : AffineTableReadCandidate :=
        { source := 0, safeIndex := #[0, 1, 2], validMask := #[true, true, true] }
      let kernel : OrderedAffineTableKernelCandidate :=
        { semanticAssignment := checked, tables := #[#[table]] }
      match validateAndConstructKernel idSigs (.affineTable kernel) with
      | .ok _ => true
      | .error _ => false

#guard testValidAffineCandidate

-- Deliberately malformed: `safeIndex`/`validMask` have the wrong length (2 entries, not the
-- iteration domain's 3) — `validateAffineTable` must reject a truncated table, not silently accept
-- it.
def testMalformedAffineCandidateRejected : Bool :=
  match checkAssign idSigs idAssign with
  | .error _ => false
  | .ok checked =>
      let badTable : AffineTableReadCandidate :=
        { source := 0, safeIndex := #[0, 1], validMask := #[true, true] }
      let kernel : OrderedAffineTableKernelCandidate :=
        { semanticAssignment := checked, tables := #[#[badTable]] }
      match validateAndConstructKernel idSigs (.affineTable kernel) with
      | .ok _ => false      -- must NOT validate
      | .error _ => true    -- correctly rejected

#guard testMalformedAffineCandidateRejected

-- Well-formed einsum candidate for the same fixture: the identity read is a pure projection
-- (coefficient row `#[1]`, zero bias) onto iteration position 0, so factor 0's operand row is
-- `#[sourceSlot, coveredPosition] = #[0, 0]`, and the single output position is `#[0]`.
def testValidEinsumCandidate : Bool :=
  match checkAssign idSigs idAssign with
  | .error _ => false
  | .ok checked =>
      let kernel : EinsumExperimentKernelCandidate :=
        { semanticAssignment := checked, destination := 1
        , operands := #[#[0, 0]], outputAxes := #[0] }
      match validateAndConstructKernel idSigs (.einsum kernel) with
      | .ok _ => true
      | .error _ => false

#guard testValidEinsumCandidate

-- === Task 5.1: candidate validators exclude Iverson factors ===
--
-- An Iverson predicate factor is not a read: `validateAffineTable`/`validateEinsum` must reject any
-- candidate whose term carries one. These plans are hand-built (source Iverson stays rejected) but
-- pass `checkAssign` (their predicate leaf has width 1 == `iterationShape.size`). The validator code
-- itself is unchanged in shape from a diff's view for a read-only term — these assertions are the
-- only regression guard that the `.read`-only restriction bites.
def iversonPred1 : PosBoolExpr :=
  .rel .lt (.affine { coeffs := #[0], bias := 0 }) (.affine { coeffs := #[0], bias := 1 })

def idAssignIverson : AssignPlan :=
  { idAssign with terms := #[{ idAssign.terms[0]! with
      factors := #[.read idRead, .iverson iversonPred1] }] }

-- `checkAssign` accepts the plan itself (the predicate leaf is correctly sized).
#guard (match checkAssign idSigs idAssignIverson with | .ok _ => true | .error _ => false)

-- `validateAffineTable` rejects: even with a correctly-lengthed table array (one entry per factor),
-- the second factor is an Iverson predicate, not a read.
def testIversonAffineCandidateRejected : Bool :=
  match checkAssign idSigs idAssignIverson with
  | .error _ => false
  | .ok checked =>
      let table : AffineTableReadCandidate :=
        { source := 0, safeIndex := #[0, 1, 2], validMask := #[true, true, true] }
      let kernel : OrderedAffineTableKernelCandidate :=
        { semanticAssignment := checked, tables := #[#[table, table]] }
      match validateAndConstructKernel idSigs (.affineTable kernel) with
      | .ok _ => false      -- must NOT validate
      | .error _ => true    -- correctly rejected

#guard testIversonAffineCandidateRejected

-- `validateEinsum` rejects: the operand-row count matches the factor count, but the second factor is
-- an Iverson predicate with no einsum operand.
def testIversonEinsumCandidateRejected : Bool :=
  match checkAssign idSigs idAssignIverson with
  | .error _ => false
  | .ok checked =>
      let kernel : EinsumExperimentKernelCandidate :=
        { semanticAssignment := checked, destination := 1
        , operands := #[#[0, 0], #[0]], outputAxes := #[0] }
      match validateAndConstructKernel idSigs (.einsum kernel) with
      | .ok _ => false      -- must NOT validate
      | .error _ => true    -- correctly rejected

#guard testIversonEinsumCandidateRejected

-- Plan-level: a real `PreparedPlan` (via `checkPlan` + `checkBindings`, no `sorry`), wrapping the
-- single validated affine kernel above into a `JaxExecutableCandidate`; the plan-level validator
-- must accept it.
def testValidPlanCandidate : Bool :=
  match checkPlan idRaw with
  | .error _ => false
  | .ok checkedPlan =>
    match (checkedPlan.checkedNodes[0]? : Option CheckedPlanStepEvidence) with
    | none => false
    | some (.scan _) => false  -- unreachable: idRaw is scan-free by construction
    | some (.local (.scatter _)) => false  -- unreachable: idRaw contains no scatter step
    | some (.local (.pointwise _)) | some (.local (.axiswise _)) =>
        false  -- unreachable: idRaw never contains a nonlinearity step
    | some (.local (.assign checkedAssign)) =>
      match checkBindings #[0] #[{ name := "x", slot := 0 }] with
      | .error _ => false
      | .ok requiredInputs =>
        match PreparedPlan.ofParts checkedPlan
            { requiredInputs, materializedNames := #[{ name := "y", slot := 1 }] } [] with
        | .error _ => false
        | .ok prepared =>
        let table : AffineTableReadCandidate :=
          { source := 0, safeIndex := #[0, 1, 2], validMask := #[true, true, true] }
        let kernel : OrderedAffineTableKernelCandidate :=
          { semanticAssignment := checkedAssign, tables := #[#[table]] }
        match validateAndConstructKernel idSigs (.affineTable kernel) with
        | .error _ => false
        | .ok someKernel =>
          let steps := #[someKernel]
          let candidate : JaxExecutableCandidate :=
            { source := prepared, steps
            , evidence := aggregateEvidenceList prepared.plan.storageKind (steps.map (·.evidence))
            , aggregated := rfl }
          match validateAndConstructExecutable candidate with
          | .ok _ => true
          | .error _ => false

#guard testValidPlanCandidate

-- Same fixture and single well-formed affine kernel as `testValidPlanCandidate` above, but pinning
-- the resulting plan-level `.evidence` VALUE directly — `testValidPlanCandidate` only checks `.ok`,
-- never inspects `.evidence`. An all-affine (single-kernel) plan's aggregated evidence must be
-- `.orderedReference64`.
def testValidPlanCandidateEvidence : Bool :=
  match checkPlan idRaw with
  | .error _ => false
  | .ok checkedPlan =>
    match (checkedPlan.checkedNodes[0]? : Option CheckedPlanStepEvidence) with
    | none => false
    | some (.scan _) => false  -- unreachable: idRaw is scan-free by construction
    | some (.local (.scatter _)) => false  -- unreachable: idRaw contains no scatter step
    | some (.local (.pointwise _)) | some (.local (.axiswise _)) =>
        false  -- unreachable: idRaw never contains a nonlinearity step
    | some (.local (.assign checkedAssign)) =>
      match checkBindings #[0] #[{ name := "x", slot := 0 }] with
      | .error _ => false
      | .ok requiredInputs =>
        match PreparedPlan.ofParts checkedPlan
            { requiredInputs, materializedNames := #[{ name := "y", slot := 1 }] } [] with
        | .error _ => false
        | .ok prepared =>
        let table : AffineTableReadCandidate :=
          { source := 0, safeIndex := #[0, 1, 2], validMask := #[true, true, true] }
        let kernel : OrderedAffineTableKernelCandidate :=
          { semanticAssignment := checkedAssign, tables := #[#[table]] }
        match validateAndConstructKernel idSigs (.affineTable kernel) with
        | .error _ => false
        | .ok someKernel =>
          let steps := #[someKernel]
          let candidate : JaxExecutableCandidate :=
            { source := prepared, steps
            , evidence := aggregateEvidenceList prepared.plan.storageKind (steps.map (·.evidence))
            , aggregated := rfl }
          candidate.evidence == .orderedReference64

#guard testValidPlanCandidateEvidence

-- Deliberately malformed at plan level: zero step-kernels against a one-step source plan —
-- `JaxExecutableWellFormed`'s step-count/raw-step-count correspondence must reject this, not
-- silently accept a plan that dropped a step.
def testMalformedPlanCandidateRejected : Bool :=
  match checkPlan idRaw with
  | .error _ => false
  | .ok checkedPlan =>
    match checkBindings #[0] #[{ name := "x", slot := 0 }] with
    | .error _ => false
    | .ok requiredInputs =>
      match PreparedPlan.ofParts checkedPlan
          { requiredInputs, materializedNames := #[{ name := "y", slot := 1 }] } [] with
      | .error _ => false
      | .ok prepared =>
      let steps : Array SomeJaxKernel := #[]
      let candidate : JaxExecutableCandidate :=
        { source := prepared, steps
        , evidence := aggregateEvidenceList prepared.plan.storageKind (steps.map (·.evidence))
        , aggregated := rfl }
      match validateAndConstructExecutable candidate with
      | .ok _ => false      -- must NOT validate (steps.size = 0 ≠ source's 1 raw step)
      | .error _ => true    -- correctly rejected

#guard testMalformedPlanCandidateRejected

-- === Fix wave: mixed-kernel plan-level evidence (review finding 4) ===
--
-- A real two-step plan (`Y[i] := X[i]`, then `Z[i] := Y[i]`) whose step 0 gets a validated
-- AFFINE kernel and step 1 gets a validated EINSUM kernel instead — deliberately, to exercise
-- `aggregateEvidenceList` at the PLAN level with a genuine mix. `testAggregateMixed` (Task 3, above)
-- only exercises the aggregation function directly on a bare `Array ExecutionEvidence`; no existing
-- test built an actual `JaxExecutableCandidate` from two real, differently-evidenced kernels and
-- inspected the resulting `.evidence`.

def mixedSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 } ]

def mixedRead12 : ReadPlan :=
  { sourceSlot := 1, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[3], oobPolicy := .zeroPad }

-- `Z[i] := Y[i]`: reads slot 1 (`Y`, step 0's destination), writes slot 2.
def mixedAssign1 : AssignPlan :=
  { contextShape := #[], destinationSlot := 2, outputShape := #[3]
  , terms := #[{ iterationShape := #[3], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read mixedRead12] }]
  , algebra := admittedAlgebra }

-- Step 0 reuses `idAssign` (`Y[i] := X[i]`, slot 0 → slot 1) unchanged; step 1 is `mixedAssign1`
-- (`Z[i] := Y[i]`, slot 1 → slot 2).
def mixedRaw : RawEvalPlan :=
  { tensorSigs := mixedSigs, inputSlots := #[0]
  , steps := #[.local (.assign idAssign), .local (.assign mixedAssign1)] }

def testMixedKernelPlanEvidence : Bool :=
  match checkPlan mixedRaw with
  | .error _ => false
  | .ok checkedPlan =>
    match (checkedPlan.checkedNodes[0]? : Option CheckedPlanStepEvidence),
          (checkedPlan.checkedNodes[1]? : Option CheckedPlanStepEvidence) with
    | some (.local (.assign checkedAssign0)), some (.local (.assign checkedAssign1)) =>
      match checkBindings #[0] #[{ name := "x", slot := 0 }] with
      | .error _ => false
      | .ok requiredInputs =>
        match PreparedPlan.ofParts checkedPlan
            { requiredInputs
            , materializedNames := #[{ name := "y", slot := 1 }, { name := "z", slot := 2 }] } [] with
        | .error _ => false
        | .ok prepared =>
        -- Step 0: affine-table kernel (`orderedReference64`), same table shape as `idAssign`'s
        -- other uses above (identity read, 3-entry iteration domain, all in-bounds).
        let affineTable : AffineTableReadCandidate :=
          { source := 0, safeIndex := #[0, 1, 2], validMask := #[true, true, true] }
        let affineKernel : OrderedAffineTableKernelCandidate :=
          { semanticAssignment := checkedAssign0, tables := #[#[affineTable]] }
        -- Step 1: einsum kernel (`optimizationExperiment`) for `Z[i] := Y[i]` — the identity read
        -- is a pure projection (coefficient row `#[1]`, zero bias) onto position 0, so the operand
        -- row is `#[sourceSlot, coveredPosition] = #[1, 0]`.
        let einsumKernel : EinsumExperimentKernelCandidate :=
          { semanticAssignment := checkedAssign1, destination := 2
          , operands := #[#[1, 0]], outputAxes := #[0] }
        match validateAndConstructKernel mixedSigs (.affineTable affineKernel),
              validateAndConstructKernel mixedSigs (.einsum einsumKernel) with
        | .ok someAffine, .ok someEinsum =>
          let steps := #[someAffine, someEinsum]
          let candidate : JaxExecutableCandidate :=
            { source := prepared, steps
            , evidence := aggregateEvidenceList prepared.plan.storageKind (steps.map (·.evidence))
            , aggregated := rfl }
          match validateAndConstructExecutable candidate with
          | .ok _ => candidate.evidence == .optimizationExperiment
          | .error _ => false
        | _, _ => false
    | _, _ => false

#guard testMixedKernelPlanEvidence

-- === Task 4.5 fixture 10: exact einsum operand/output axis recomputation ===
--
-- A two-dimensional single-term identity candidate, cloned from `NonlinDenseTest.idNode22`
-- (`Y[i, j] := X[i, j]` over `#[2,2]`, coefficient rows `#[1,0]`/`#[0,1]`, `outputPos := #[0,1]`).
-- Rank 2 is what makes the mutations below observable at all: at rank 1 there is no distinct
-- permutation of `#[0]`, so the previous bounds-and-length checks and exact recomputation cannot be
-- told apart. All four candidates here are SAME-RANK and IN-RANGE — only exact recomputation from
-- the checked factor maps (`expectedEinsumOperandRow`) and exact `outputAxes == term.outputPos`
-- equality separate the one correct lowering from the three wrong ones.

def sigs22 : Array TensorSignature :=
  #[ { shape := #[2, 2], dtype := .f64 }, { shape := #[2, 2], dtype := .f64 } ]

def read22 : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1, 0], #[0, 1]], bias := #[0, 0] }
  , sourceShape := #[2, 2], oobPolicy := .zeroPad }

def assign22 : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[2, 2]
  , terms := #[{ iterationShape := #[2, 2], contextPos := #[], outputPos := #[0, 1]
               , reductionPos := #[], factors := #[.read read22] }]
  , algebra := admittedAlgebra }

/-- Validate a 2-D einsum candidate with the given operand rows and output axes against the checked
    `assign22`. -/
def einsum22Accepted (operands : Array (Array Nat)) (outputAxes : Array Nat) : Bool :=
  match checkAssign sigs22 assign22 with
  | .error _ => false
  | .ok checked =>
      let kernel : EinsumExperimentKernelCandidate :=
        { semanticAssignment := checked, destination := 1, operands, outputAxes }
      match validateAndConstructKernel sigs22 (.einsum kernel) with
      | .ok _ => true
      | .error _ => false

-- Baseline: the exact operand row `#[sourceSlot, 0, 1]` and output axes `#[0, 1]` pass.
#guard einsum22Accepted #[#[0, 0, 1]] #[0, 1]

-- Only the operand axes are permuted (`#[1, 0]` instead of `#[0, 1]`): a transposed read, same rank,
-- both entries in range.
#guard !(einsum22Accepted #[#[0, 1, 0]] #[0, 1])

-- Only the output axes are permuted: a transposed result, same rank, both entries in range.
#guard !(einsum22Accepted #[#[0, 0, 1]] #[1, 0])

-- Only the output axes are duplicated: same rank, both entries in range, but not the term's
-- `outputPos`.
#guard !(einsum22Accepted #[#[0, 0, 1]] #[0, 0])


/-! ## Task 4.5 — JAX support policy, contextual validation, and plan authority

Every fixture below is ADMITTED by the checked backend (`checkAssign`/`checkPlan` succeed) and
rejected only by the experimental JAX gate — that is the whole point: these are semantics Dense
executes correctly and JAX cannot render at all, so they must fail loud before a candidate, an
`ExecutionEvidence` label, or an executable exists. The renderer/lowering halves of the same
fixtures (both rendering modes, both plan renderers, `buildAssignFixture`, the candidate
conversions, and the located outer-step index) live inline in
`jax_emit/EvalPlanCodegen.lean`: this default-build module cannot import that
non-default experimental library. -/

/-- Reject/accept outcome of a candidate validator, keeping the CHECKED backend's own verdict
    separate: `.error e` means `checkAssign` itself refused the fixture (which would make a
    rejection guard pass for the wrong reason), `.ok none` means the JAX gate accepted, and
    `.ok (some e)` means it rejected with exactly `e`. -/
private def jaxOutcome (sigs : Array TensorSignature) (a : AssignPlan)
    (mkCandidate : CheckedAssignPlan → JaxKernelCandidate) :
    Except (Located PlanError) (Option JaxKernelValidationError) :=
  match checkAssign sigs a with
  | .error e => .error e
  | .ok checked =>
      match validateAndConstructKernel sigs (mkCandidate checked) with
      | .ok _ => .ok none
      | .error e => .ok (some e)

/-- The one correct affine table for a `#[3]`-wide identity read of slot 0. -/
def idTable3 : AffineTableReadCandidate :=
  { source := 0, safeIndex := #[0, 1, 2], validMask := #[true, true, true] }

private def affineOutcome (sigs : Array TensorSignature) (a : AssignPlan)
    (tables : Array (Array AffineTableReadCandidate)) :
    Except (Located PlanError) (Option JaxKernelValidationError) :=
  jaxOutcome sigs a (fun checked => .affineTable { semanticAssignment := checked, tables })

private def einsumOutcome (sigs : Array TensorSignature) (a : AssignPlan)
    (operands : Array (Array Nat)) (outputAxes : Array Nat) :
    Except (Located PlanError) (Option JaxKernelValidationError) :=
  jaxOutcome sigs a (fun checked =>
    .einsum { semanticAssignment := checked, destination := a.destinationSlot
            , operands, outputAxes })

/-- The checked backend accepted and the JAX gate rejected with exactly `expected`. -/
private def rejectedBy (expected : JaxKernelValidationError) :
    Except (Located PlanError) (Option JaxKernelValidationError) → Bool
  | .ok (some e) => e == expected
  | _ => false

/-- Wrap a checked raw plan into a real `PreparedPlan` (no `sorry`, real `checkBindings`). -/
private def preparedOf (raw : RawEvalPlan) (inputs materialized : Array SlotBinding) :
    Option PreparedPlan :=
  match checkPlan raw with
  | .error _ => none
  | .ok checkedPlan =>
    match checkBindings raw.inputSlots inputs with
    | .error _ => none
    | .ok requiredInputs =>
        (PreparedPlan.ofParts checkedPlan { requiredInputs, materializedNames := materialized } []).toOption

private def executableAccepted (prepared : PreparedPlan) (steps : Array SomeJaxKernel) : Bool :=
  let candidate : JaxExecutableCandidate :=
    { source := prepared, steps
    , evidence := aggregateEvidenceList prepared.plan.storageKind (steps.map (·.evidence))
    , aggregated := rfl }
  match validateAndConstructExecutable candidate with
  | .ok _ => true
  | .error _ => false

/-- The single validated all-real identity kernel every authority attack below substitutes: it is
    genuinely well-formed under `idSigs`, which is exactly why only the plan-level context tie can
    reject it when it is placed against a plan whose own table is different. -/
private def idAffineKernel? : Option SomeJaxKernel :=
  match checkAssign idSigs idAssign with
  | .error _ => none
  | .ok checked =>
      match validateAndConstructKernel idSigs
          (.affineTable { semanticAssignment := checked, tables := #[#[idTable3]] }) with
      | .ok k => some k
      | .error _ => none

#guard idAffineKernel?.isSome

/-! ### Fixture 1 — a Boolean destination is rejected by both kernel validators and by executable
construction. `idRaw`'s clone changes exactly two things: destination slot 1's signature dtype and
the assignment algebra (both must change together, or `checkAssign` would reject the fixture for
algebra/dtype disagreement before the JAX gate ever ran). -/

def boolDestSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .bool } ]

def boolDestAssign : AssignPlan := { idAssign with algebra := admittedAlgebraBool }

def boolDestRaw : RawEvalPlan :=
  { tensorSigs := boolDestSigs, inputSlots := #[0], steps := #[.local (.assign boolDestAssign)] }

-- The CHECKED backend admits it (Task 4.2/4.3): this is a supported Dense semantics.
#guard (match checkAssign boolDestSigs boolDestAssign with | .ok _ => true | .error _ => false)
#guard (match checkPlan boolDestRaw with | .ok _ => true | .error _ => false)

#guard rejectedBy (.unsupported (.destinationDType none 1 .bool))
  (affineOutcome boolDestSigs boolDestAssign #[#[idTable3]])
#guard rejectedBy (.unsupported (.destinationDType none 1 .bool))
  (einsumOutcome boolDestSigs boolDestAssign #[#[0, 0]] #[0])

/-- Executable construction: no kernel can be validated for the Boolean-destination step at all, so
    the only way to attempt an executable is to substitute a kernel validated elsewhere — and the
    per-step context tie rejects that. -/
def testBoolDestExecutableRejected : Bool :=
  match preparedOf boolDestRaw #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }],
        idAffineKernel? with
  | some prepared, some k => !(executableAccepted prepared #[k])
  | _, _ => false

#guard testBoolDestExecutableRejected

/-! ### Fixture 2 (validator/executable half) — only the SOURCE signature becomes Boolean. The
checked plan accepts it (a `bool` source may feed an `f64` destination; the destination selects the
algebra), and the JAX gate rejects it with the exact `.sourceDType none 0 0 .bool` (no node). -/

def boolSourceSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .bool }, { shape := #[3], dtype := .f64 } ]

def boolSourceRaw : RawEvalPlan :=
  { tensorSigs := boolSourceSigs, inputSlots := #[0], steps := #[.local (.assign idAssign)] }

#guard (match checkAssign boolSourceSigs idAssign with | .ok _ => true | .error _ => false)
#guard (match checkPlan boolSourceRaw with | .ok _ => true | .error _ => false)

-- The typed, context-bearing cross-module helper reports the exact locator directly.
#guard (match checkAssign boolSourceSigs idAssign with
  | .error _ => false
  | .ok checked =>
      match checkJaxAssignSupport boolSourceSigs (some 0) checked with
      | .error e => e == JaxSupportError.sourceDType (some 0) 0 0 .bool
      | .ok _ => false)

#guard rejectedBy (.unsupported (.sourceDType none 0 0 .bool))
  (affineOutcome boolSourceSigs idAssign #[#[idTable3]])
#guard rejectedBy (.unsupported (.sourceDType none 0 0 .bool))
  (einsumOutcome boolSourceSigs idAssign #[#[0, 0]] #[0])

-- The Bool-valued validators and the contextual proposition agree with the constructor gate.
def boolSourceAffineCandidate? : Option JaxKernelCandidate :=
  match checkAssign boolSourceSigs idAssign with
  | .error _ => none
  | .ok checked => some (.affineTable { semanticAssignment := checked, tables := #[#[idTable3]] })

#guard (match boolSourceAffineCandidate? with
  | some c => !(kernelWellFormedBool boolSourceSigs c) && !(decide (JaxKernelWellFormed boolSourceSigs c))
  | none => false)

-- ... and the same candidate IS well-formed under the all-real table, proving the rejection is the
-- signature context talking, not a structural defect in the candidate's tables.
#guard (match checkAssign idSigs idAssign with
  | .error _ => false
  | .ok checked =>
      kernelWellFormedBool idSigs (.affineTable { semanticAssignment := checked
                                                , tables := #[#[idTable3]] }))

/-- Executable construction over the Boolean-source plan: same substitution attack as fixture 1. -/
def testBoolSourceExecutableRejected : Bool :=
  match preparedOf boolSourceRaw #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }],
        idAffineKernel? with
  | some prepared, some k => !(executableAccepted prepared #[k])
  | _, _ => false

#guard testBoolSourceExecutableRejected

/-! ### Fixture 3 — tropical max/min algebras are typed unsupported-algebra rejections, not silent
`orderedReference64`. Only the algebra changes; destination and source stay `f64`. -/

def maxAlgebraAssign : AssignPlan := { idAssign with algebra := admittedAlgebraMax }
def minAlgebraAssign : AssignPlan := { idAssign with algebra := admittedAlgebraMin }

#guard (match checkAssign idSigs maxAlgebraAssign with | .ok _ => true | .error _ => false)
#guard (match checkAssign idSigs minAlgebraAssign with | .ok _ => true | .error _ => false)

#guard rejectedBy (.unsupported (.unsupportedAlgebra none admittedAlgebraMax))
  (affineOutcome idSigs maxAlgebraAssign #[#[idTable3]])
#guard rejectedBy (.unsupported (.unsupportedAlgebra none admittedAlgebraMax))
  (einsumOutcome idSigs maxAlgebraAssign #[#[0, 0]] #[0])
#guard rejectedBy (.unsupported (.unsupportedAlgebra none admittedAlgebraMin))
  (affineOutcome idSigs minAlgebraAssign #[#[idTable3]])
#guard rejectedBy (.unsupported (.unsupportedAlgebra none admittedAlgebraMin))
  (einsumOutcome idSigs minAlgebraAssign #[#[0, 0]] #[0])

/-! ### Fixture 4 (validator half) — an inline unary read (`ReadPlan.unary`) is a located rejection.
`checkAssign` and Dense both implement it (`gatherFactorWith` applies the function after the OOB
pad); neither JAX lowering does. -/

def unaryRead : ReadPlan := { idRead with unary := some .exp }

def unaryAssign : AssignPlan :=
  { idAssign with terms := #[{ idAssign.terms[0]! with factors := #[.read unaryRead] }] }

#guard (match checkAssign idSigs unaryAssign with | .ok _ => true | .error _ => false)

#guard rejectedBy (.unsupported (.unaryFactor none 0 0))
  (affineOutcome idSigs unaryAssign #[#[idTable3]])
#guard rejectedBy (.unsupported (.unaryFactor none 0 0))
  (einsumOutcome idSigs unaryAssign #[#[0, 0]] #[0])

-- The shared gate's opt-in: the default refuses (as above), `allowUnary := true` admits the same
-- plan. Only the `affineReference` assignment renderer passes it.
#guard (match checkAssign idSigs unaryAssign with
  | .error _ => false
  | .ok checked =>
      (match checkJaxAssignSupport idSigs (some 0) checked with
        | .error e => e == .unaryFactor (some 0) 0 0
        | .ok _ => false) &&
      (match checkJaxAssignSupport idSigs (some 0) checked (allowUnary := true) with
        | .ok _ => true
        | .error _ => false))

/-! ### Fixture 7 — declared support-check ORDER: a Boolean destination whose source is Boolean too
reports the DESTINATION, not the source. Without a declared order this fixture would be satisfied by
either error, which is exactly why fixture 1 (real source) and this one (Boolean source) are
separate. -/

def boolBothSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .bool }, { shape := #[3], dtype := .bool } ]

#guard (match checkAssign boolBothSigs boolDestAssign with | .ok _ => true | .error _ => false)

#guard rejectedBy (.unsupported (.destinationDType none 1 .bool))
  (affineOutcome boolBothSigs boolDestAssign #[#[idTable3]])
#guard rejectedBy (.unsupported (.destinationDType none 1 .bool))
  (einsumOutcome boolBothSigs boolDestAssign #[#[0, 0]] #[0])

/-! ### Fixture 11 — plan authority attacks (executable half)

(a) F4: a Boolean-source `PreparedPlan` plus a kernel validated under a same-shape ALL-REAL table.
The kernel is genuinely valid on its own terms and its assignment matches the plan's step exactly;
only the stored validation context differs, and that alone must sink executable construction —
otherwise "validated" would mean "validated against some table", not "against this plan's".
`testBoolSourceExecutableRejected` above is that attack; the guard below pins the two halves that
make it non-tautological: the substituted kernel really is valid under its own table, and the same
plan is accepted once its own table matches. -/

def testF4SubstitutionIsotropy : Bool :=
  match preparedOf idRaw #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }],
        idAffineKernel? with
  | some preparedAllReal, some k =>
      -- Same kernel, same assignment: accepted against the all-real plan, rejected against the
      -- Boolean-source plan (`testBoolSourceExecutableRejected`).
      executableAccepted preparedAllReal #[k]
  | _, _ => false

#guard testF4SubstitutionIsotropy

/-! (c) A two-step plan whose Boolean read is only at step 1: step 0 is a perfectly supported
identity assignment, so its kernel validates under the plan's own table. Re-using that cached,
validated step-0 kernel at step 1 must still fail — the per-step tie compares the candidate's
assignment against the checked assignment AT THAT INDEX, so a cached context/result cannot stand in
for a step that was never validated. -/

def step1BoolSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 }
   , { shape := #[3], dtype := .bool }, { shape := #[3], dtype := .f64 } ]

def boolRead2 : ReadPlan :=
  { sourceSlot := 2, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[3], oobPolicy := .zeroPad }

/-- Step 1: `W[i] := V[i]` reading the Boolean external slot 2 into real slot 3. -/
def step1BoolAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 3, outputShape := #[3]
  , terms := #[{ iterationShape := #[3], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read boolRead2] }]
  , algebra := admittedAlgebra }

def step1BoolRaw : RawEvalPlan :=
  { tensorSigs := step1BoolSigs, inputSlots := #[0, 2]
  , steps := #[.local (.assign idAssign), .local (.assign step1BoolAssign)] }

#guard (match checkPlan step1BoolRaw with | .ok _ => true | .error _ => false)

-- Step 0 is supported under the plan's own table; step 1 is not, and names its own factor.
#guard (match affineOutcome step1BoolSigs idAssign #[#[idTable3]] with
  | .ok none => true | _ => false)
#guard rejectedBy (.unsupported (.sourceDType none 0 0 .bool))
  (affineOutcome step1BoolSigs step1BoolAssign #[#[{ idTable3 with source := 2 }]])

/-- The cached step-0 kernel, validated under the two-step plan's OWN table (so the context tie
    cannot be what rejects it), re-used at step 1. -/
def testCachedStep0KernelRejectedAtStep1 : Bool :=
  match preparedOf step1BoolRaw #[{ name := "x", slot := 0 }, { name := "v", slot := 2 }]
          #[{ name := "y", slot := 1 }, { name := "w", slot := 3 }] with
  | none => false
  | some prepared =>
    match checkAssign step1BoolSigs idAssign with
    | .error _ => false
    | .ok checkedStep0 =>
      match validateAndConstructKernel step1BoolSigs
          (.affineTable { semanticAssignment := checkedStep0, tables := #[#[idTable3]] }) with
      | .error _ => false
      | .ok k0 =>
          -- Step 0's kernel is valid; the plan is still rejected, because step 1 is not step 0.
          !(executableAccepted prepared #[k0, k0])

#guard testCachedStep0KernelRejectedAtStep1

/-! ### Re-review fixture 12 — the einsum emitter's three TERM-level preconditions

`validateEinsum` used to check only per-factor operand rows and exact output axes, so a candidate
whose term the einsum lowering cannot render AT ALL was still certified: the re-review reproduced a
factor-free assignment as `validator=accepted; emitter=rejected emptyTerm 0 0`. The validator now
also mirrors `EvalPlanCodegen.lean`'s `lowerTerm` preconditions (`einsumTermRenderable`): non-empty
factors, rank within `einsumLabelLimit`, and no uncovered reduction position (an output one is broadcast).

Each fixture below pairs the unrenderable term with an ACCEPTANCE SIBLING differing in exactly the
one property under test, so a validator that merely rejected more would fail the sibling; and each
rejection is `.invalidCandidate` (the structural verdict), never `.unsupported` — these assignments
are fully supported semantics, they simply have no einsum rendering. Every one of them is still
admitted by `checkAssign`, executed by Dense, and — crucially — still renderable and validatable on
the AFFINE path, which is the path `lowerCheckPlanToCandidate` and the whole 3,832-case corpus
actually use; the guards below pin that scoping. The emitter half (the located
`.emptyTerm`/`.uncoveredPosition`/`.rankTooLarge` each fixture draws, and the two halves agreeing)
is asserted inline in `jax_emit/EvalPlanCodegen.lean`, which this default-build module
cannot import. -/

/-- (a) A factor-free term. `Check.lean` requires no factor at all, so `Y := <empty product>` is a
    checked, Dense-executable assignment (the algebra's factor identity); einsum has no operand list
    to emit for it. Rank 0 keeps the fixture minimal — the only difference from its sibling is the
    presence of a factor. -/
def scalarSigs : Array TensorSignature :=
  #[ { shape := #[], dtype := .f64 }, { shape := #[], dtype := .f64 } ]

def scalarRead : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[], bias := #[] }
  , sourceShape := #[], oobPolicy := .zeroPad }

def factorFreeAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[]
  , terms := #[{ iterationShape := #[], contextPos := #[], outputPos := #[], reductionPos := #[]
               , factors := #[] }]
  , algebra := admittedAlgebra }

/-- The acceptance sibling: the same rank-0 term with ONE scalar read factor. -/
def scalarFactorAssign : AssignPlan :=
  { factorFreeAssign with
    terms := #[{ factorFreeAssign.terms[0]! with factors := #[.read scalarRead] }] }

#guard (match checkAssign scalarSigs factorFreeAssign with | .ok _ => true | .error _ => false)
#guard (match checkAssign scalarSigs scalarFactorAssign with | .ok _ => true | .error _ => false)

#guard rejectedBy .invalidCandidate (einsumOutcome scalarSigs factorFreeAssign #[] #[])
#guard (match einsumOutcome scalarSigs scalarFactorAssign #[#[0]] #[] with
  | .ok none => true | _ => false)

-- Scoping: the SAME factor-free assignment is a valid affine-table candidate (that path renders it
-- as an empty factor list), so the new einsum conjuncts did not tighten the reference path.
#guard (match affineOutcome scalarSigs factorFreeAssign #[#[]] with | .ok none => true | _ => false)

/-- (b) An uncovered iteration position: `Y[i] := Σ_j V[i]` reads only slot 1 through position 0,
    leaving reduction position 1 covered by no factor. The checked plan means "repeat over `j` and
    reduce", which Dense and the affine tables both execute; `jnp.einsum` cannot express a free label
    that appears on no operand. The acceptance sibling contracts the SAME basis with a matrix read
    covering both positions — same destination, same `outputPos`/`reductionPos`, same iteration
    shape, so coverage is the only difference. -/
def covSigs : Array TensorSignature :=
  #[ { shape := #[2, 2], dtype := .f64 }, { shape := #[2], dtype := .f64 }
   , { shape := #[2], dtype := .f64 } ]

def vecRead : ReadPlan :=
  { sourceSlot := 1, map := { coeffs := #[#[1, 0]], bias := #[0] }
  , sourceShape := #[2], oobPolicy := .zeroPad }

def matRead : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1, 0], #[0, 1]], bias := #[0, 0] }
  , sourceShape := #[2, 2], oobPolicy := .zeroPad }

def uncoveredAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 2, outputShape := #[2]
  , terms := #[{ iterationShape := #[2, 2], contextPos := #[], outputPos := #[0]
               , reductionPos := #[1], factors := #[.read vecRead] }]
  , algebra := admittedAlgebra }

def coveredAssign : AssignPlan :=
  { uncoveredAssign with
    terms := #[{ uncoveredAssign.terms[0]! with factors := #[.read matRead] }] }

#guard (match checkAssign covSigs uncoveredAssign with | .ok _ => true | .error _ => false)
#guard (match checkAssign covSigs coveredAssign with | .ok _ => true | .error _ => false)

#guard rejectedBy .invalidCandidate (einsumOutcome covSigs uncoveredAssign #[#[1, 0]] #[0])
#guard (match einsumOutcome covSigs coveredAssign #[#[0, 0, 1]] #[0] with
  | .ok none => true | _ => false)

/-- The nearest public `Bool`/`Prop` validators agree with the constructor gate for the uncovered
    candidate (the operand row is exactly the one `vecRead` means, and `outputAxes` is exactly
    `outputPos` — only renderability rejects it). -/
def uncoveredEinsumCandidate? : Option JaxKernelCandidate :=
  match checkAssign covSigs uncoveredAssign with
  | .error _ => none
  | .ok checked =>
      some (.einsum { semanticAssignment := checked, destination := 2
                    , operands := #[#[1, 0]], outputAxes := #[0] })

#guard (match uncoveredEinsumCandidate? with
  | some c => !(kernelWellFormedBool covSigs c) && !(decide (JaxKernelWellFormed covSigs c))
  | none => false)

/-- The correct affine table for `vecRead` over the `#[2, 2]` basis: row-major coordinates
    `(0,0) (0,1) (1,0) (1,1)` gather source indices `0 0 1 1`, all in bounds. -/
def uncoveredVecTable : AffineTableReadCandidate :=
  { source := 1, safeIndex := #[0, 0, 1, 1], validMask := #[true, true, true, true] }

def uncoveredRaw : RawEvalPlan :=
  { tensorSigs := covSigs, inputSlots := #[0, 1], steps := #[.local (.assign uncoveredAssign)] }

/-- Executable construction over the uncovered plan still SUCCEEDS through the affine path: the
    einsum tightening rejects an einsum candidate, not the assignment, and the plan-level path
    (`lowerCheckPlanToCandidate`, the corpus) routes every step through affine tables. -/
def testUncoveredAffineExecutableAccepted : Bool :=
  match preparedOf uncoveredRaw #[{ name := "m", slot := 0 }, { name := "v", slot := 1 }]
          #[{ name := "y", slot := 2 }] with
  | none => false
  | some prepared =>
    match checkAssign covSigs uncoveredAssign with
    | .error _ => false
    | .ok checked =>
      match validateAndConstructKernel covSigs
          (.affineTable { semanticAssignment := checked, tables := #[#[uncoveredVecTable]] }) with
      | .error _ => false
      | .ok k => executableAccepted prepared #[k]

#guard testUncoveredAffineExecutableAccepted

/-- (c) Label-table overflow: a rank-`n` term over an all-`1` iteration basis whose single read
    projects position `p` with coefficient row `p`. Every position is covered and every row is an
    exact single-`1` projection, so rank is the ONLY thing separating the accepted `n = 26` sibling
    from the rejected `n = 27` — the emitter has exactly 26 subscript letters. -/
def wideShape (rank : Nat) : Array Nat := Array.replicate rank 1

def wideRow (rank p : Nat) : Array Int :=
  (List.range rank).toArray.map (fun q => if q == p then 1 else 0)

def wideRead (rank : Nat) : ReadPlan :=
  { sourceSlot := 0
  , map := { coeffs := (List.range rank).toArray.map (wideRow rank)
           , bias := Array.replicate rank (0 : Int) }
  , sourceShape := wideShape rank, oobPolicy := .zeroPad }

def wideSigs (rank : Nat) : Array TensorSignature :=
  #[ { shape := wideShape rank, dtype := .f64 }, { shape := #[1], dtype := .f64 } ]

def wideAssign (rank : Nat) : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[1]
  , terms := #[{ iterationShape := wideShape rank, contextPos := #[], outputPos := #[0]
               , reductionPos := ((List.range rank).drop 1).toArray
               , factors := #[.read (wideRead rank)] }]
  , algebra := admittedAlgebra }

/-- The exact operand row `wideRead rank` means: its source slot, then positions `0 … rank-1`. -/
def wideOperands (rank : Nat) : Array (Array Nat) := #[#[0] ++ (List.range rank).toArray]

#guard einsumLabelLimit == 26

#guard (match checkAssign (wideSigs 26) (wideAssign 26) with | .ok _ => true | .error _ => false)
#guard (match checkAssign (wideSigs 27) (wideAssign 27) with | .ok _ => true | .error _ => false)

#guard (match einsumOutcome (wideSigs 26) (wideAssign 26) (wideOperands 26) #[0] with
  | .ok none => true | _ => false)
#guard rejectedBy .invalidCandidate
  (einsumOutcome (wideSigs 27) (wideAssign 27) (wideOperands 27) #[0])

/-! ### Re-review fixture 13 — einsum label extents must equal the checked iteration extents

Fixture 12 made acceptance imply the emitter RENDERS the term; it did not make the rendering MEAN
the same function. The re-review reproduced the remaining gap with a zero-padded read whose source
is shorter than its own iteration basis: `Y[i] := V[i]` with `sourceShape = #[2]` and
`iterationShape = outputShape = #[3]` is admitted by `checkAssign` (`.zeroPad` is the ONLY policy it
admits) and executed by Dense to THREE values, the third the zero pad. `lowerTerm` renders it
without complaint as `a->a` — and `jnp.einsum` takes label `a`'s extent from the OPERAND, so the
rendered kernel returns two. `validateEinsum` requires every source extent to equal the iteration
extent of the label it is emitted with, so no `ExecutionEvidence` is issued for it.

The whole-branch review closed the other half: the extent recomputation is now the PUBLIC, located
`einsumTermLabelExtents`, and `EvalPlanCodegen.lean`'s public `lowerAssign` calls it (rather than
copying it) and refuses to emit the program at all, with a located `.labelExtentMismatch`. The
guards below pin this module's half — the verdict values and the validator's rejection; the emitter
half and the two-sided agreement are asserted inline in that file. -/

/-- `Y[i] := V[i]` over a `#[3]` iteration/output basis, reading a source of extent `srcExtent`.
    `srcExtent = 3` is the exact-match acceptance sibling, `srcExtent = 2` the zero-padded mismatch;
    nothing else differs between them — same affine map, same policy, same destination, same output
    shape, same operand row, same output axes. -/
def padSigs (srcExtent : Nat) : Array TensorSignature :=
  #[ { shape := #[srcExtent], dtype := .f64 }, { shape := #[3], dtype := .f64 } ]

def padRead (srcExtent : Nat) : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[srcExtent], oobPolicy := .zeroPad }

def padAssign (srcExtent : Nat) : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[3]
  , terms := #[{ iterationShape := #[3], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read (padRead srcExtent)] }]
  , algebra := admittedAlgebra }

#guard (match checkAssign (padSigs 2) (padAssign 2) with | .ok _ => true | .error _ => false)
#guard (match checkAssign (padSigs 3) (padAssign 3) with | .ok _ => true | .error _ => false)

/-- The semantics at stake, not merely the verdict: Dense zero-pads iteration coordinate 2 (outside
    the extent-2 source) and returns a THREE-element result, while the `a->a` the einsum lowering
    emits is evaluated at the operand's own extent and returns two. That length disagreement is what
    the new conjunct exists to keep out of `ExecutionEvidence`. -/
def padDenseResult : Option (List Nat × Array Float) :=
  match checkAssign (padSigs 2) (padAssign 2) with
  | .error _ => none
  | .ok checked =>
      match runDenseAssign checked
          #[ { shape := [2], data := #[1.0, 2.0] }, { shape := [3], data := #[0.0, 0.0, 0.0] } ] with
      | .error _ => none
      | .ok t => some (t.shape, t.data)

#guard padDenseResult == some ([3], #[1.0, 2.0, 0.0])

-- Whole-branch review: the located verdict the emitter's `.labelExtentMismatch` is derived from.
-- Factor 0's source dimension 0 projects onto iteration position 0, whose extent (3) disagrees with
-- the source's own (2); the exact-match sibling agrees. Both directions are pinned, so neither a
-- verdict that never fires nor one that always fires can pass.
#guard (padAssign 2).terms.map einsumTermLabelExtents == #[.mismatch 0 0 0 2 (some 3)]
#guard (padAssign 3).terms.map einsumTermLabelExtents == #[EinsumLabelExtents.agree]

-- The fail-closed verdict: an `.iverson` factor has no einsum operand at all, so it is `noOperand`
-- (never `agree`) — the shape `validateEinsum`'s `hasIverson` conjunct and `lowerTerm`'s
-- `.iversonFactor` each reject with their own diagnostic.
#guard (match (padAssign 3).terms[0]? with
  | some t => einsumTermLabelExtents { t with factors := t.factors.push (.iverson iversonPred1) }
      == .noOperand 1
  | none => false)

-- The operand row is EXACTLY the one `padRead` means (`#[sourceSlot, 0]`) and `outputAxes` is
-- exactly the term's `outputPos`, so extent agreement is the only thing separating the two.
#guard rejectedBy .invalidCandidate (einsumOutcome (padSigs 2) (padAssign 2) #[#[0, 0]] #[0])
#guard (match einsumOutcome (padSigs 3) (padAssign 3) #[#[0, 0]] #[0] with
  | .ok none => true | _ => false)

/-- The nearest public `Bool`/`Prop` validators agree with the constructor gate for the mismatch. -/
def padEinsumCandidate? (srcExtent : Nat) : Option JaxKernelCandidate :=
  match checkAssign (padSigs srcExtent) (padAssign srcExtent) with
  | .error _ => none
  | .ok checked =>
      some (.einsum { semanticAssignment := checked, destination := 1
                    , operands := #[#[0, 0]], outputAxes := #[0] })

#guard (match padEinsumCandidate? 2 with
  | some c => !(kernelWellFormedBool (padSigs 2) c) && !(decide (JaxKernelWellFormed (padSigs 2) c))
  | none => false)
#guard (match padEinsumCandidate? 3 with
  | some c => kernelWellFormedBool (padSigs 3) c && decide (JaxKernelWellFormed (padSigs 3) c)
  | none => false)

/-- The correct affine table for the mismatch read over the `#[3]` basis: coordinate 2 falls outside
    the extent-2 source, so it is masked invalid with index `0` — the zero-pad einsum cannot express
    but the reference path does. Scoping guard: the new conjunct is einsum-only. -/
def padTable : AffineTableReadCandidate :=
  { source := 0, safeIndex := #[0, 1, 0], validMask := #[true, true, false] }

#guard (match affineOutcome (padSigs 2) (padAssign 2) #[#[padTable]] with
  | .ok none => true | _ => false)

def padRaw : RawEvalPlan :=
  { tensorSigs := padSigs 2, inputSlots := #[0], steps := #[.local (.assign (padAssign 2))] }

private def padPrepared? : Option PreparedPlan :=
  preparedOf padRaw #[{ name := "v", slot := 0 }] #[{ name := "y", slot := 1 }]

/-- Executable construction over the mismatch plan still SUCCEEDS through the affine path — which
    also proves the plan below is genuinely constructible, so the rejection guard that follows
    cannot pass merely because `preparedOf` failed. -/
def testExtentMismatchAffineExecutableAccepted : Bool :=
  match padPrepared?, checkAssign (padSigs 2) (padAssign 2) with
  | some prepared, .ok checked =>
    match validateAndConstructKernel (padSigs 2)
        (.affineTable { semanticAssignment := checked, tables := #[#[padTable]] }) with
    | .error _ => false
    | .ok k => executableAccepted prepared #[k]
  | _, _ => false

#guard testExtentMismatchAffineExecutableAccepted

/-- The exact-match sibling's einsum kernel IS validated, so `optimizationExperiment` evidence
    genuinely exists — for it. -/
def padOkEinsumKernel? : Option SomeJaxKernel :=
  match checkAssign (padSigs 3) (padAssign 3) with
  | .error _ => none
  | .ok checked =>
      match validateAndConstructKernel (padSigs 3)
          (.einsum { semanticAssignment := checked, destination := 1
                   , operands := #[#[0, 0]], outputAxes := #[0] }) with
      | .ok k => some k
      | .error _ => none

#guard (match padOkEinsumKernel? with
  | some k => k.evidence == .optimizationExperiment | none => false)

/-- Executable construction cannot receive that evidence for the MISMATCH step: no einsum kernel can
    be validated for it at all, so the only remaining attempt is to substitute the sibling's — and
    the per-step tie rejects it (its stored context is not this plan's signature table, and its
    candidate assignment is not this step's checked assignment). -/
def testExtentMismatchExecutableRejected : Bool :=
  match padPrepared?, padOkEinsumKernel? with
  | some prepared, some k => !(executableAccepted prepared #[k])
  | _, _ => false

#guard testExtentMismatchExecutableRejected

/-! ### Closure fixture 14 — a CONTEXTFUL assignment has no JAX kernel at all

The last silently-accepted semantics of the Task 4.5 support gate. An `AssignPlan` with a non-empty
`contextShape` is evaluated at a RUNTIME CONTEXT COORDINATE: `Dense.runDenseAssignAt` binds `ctx` at
every term's `contextPos` positions and holds it fixed across the output/reduction loops, so one
checked assignment denotes a FAMILY of results, one per context coordinate. Neither JAX lowering has
a kernel parameter for that coordinate, and neither notices its absence: `einsumOnly` treats the
context position as an ordinary subscript label and CONTRACTS it away (`a->` for the fixture below),
while `affineReference` emits `iteration_shape`/`output_pos`/`reduction_pos` with no `context_pos`
key at all. Both used to be stamped with evidence — `orderedReference64` for the affine one, a
bit-exact reference claim for a kernel that cannot see the coordinate its own semantic source is
indexed by. `checkJaxAssignSupport` now rejects the assignment outright, so no candidate, evidence
label, or Python exists for it.

Where the gate sits, and why here: `checkPlan` already refuses a contextful TOP-LEVEL step
(`topLevelContextNotEmpty`, pinned below), so a contextful assignment reaches this backend only
through the standalone `CheckedAssignPlan` entries — the kernel validators here and the renderers /
candidate conversions in `jax_emit/EvalPlanCodegen.lean` (whose halves of this fixture
live there, including the located `.unsupportedContext`). Both route through the one shared gate, so
neither can drift from the other. -/

def ctxSigs : Array TensorSignature :=
  #[ { shape := #[2], dtype := .f64 }, { shape := #[], dtype := .f64 } ]

def ctxRead : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[2], oobPolicy := .zeroPad }

/-- `Y[] := X[l]` at context coordinate `l`: a scalar destination, one rank-1 term whose single
    iteration position is the CONTEXT position. -/
def ctxAssign : AssignPlan :=
  { contextShape := #[2], destinationSlot := 1, outputShape := #[]
  , terms := #[{ iterationShape := #[2], contextPos := #[0], outputPos := #[], reductionPos := #[]
               , factors := #[.read ctxRead] }]
  , algebra := admittedAlgebra }

/-- The context-free sibling: the SAME read, the same affine map, the same source extent, the same
    algebra. Exactly one thing differs — the single iteration position is classified `outputPos`
    instead of `contextPos`, which is what makes the destination `#[2]`-shaped rather than scalar
    (an output position is written, a context position is not). -/
def ctxFreeSigs : Array TensorSignature :=
  #[ { shape := #[2], dtype := .f64 }, { shape := #[2], dtype := .f64 } ]

def ctxFreeAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[2]
  , terms := #[{ iterationShape := #[2], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read ctxRead] }]
  , algebra := admittedAlgebra }

-- The CHECKED backend admits the contextful donor: this is supported Dense semantics, not a
-- malformed plan.
#guard (match checkAssign ctxSigs ctxAssign with | .ok _ => true | .error _ => false)
#guard (match checkAssign ctxFreeSigs ctxFreeAssign with | .ok _ => true | .error _ => false)

/-- The semantics at stake, not merely the verdict: the same checked assignment run at context `0`
    and context `1` returns DIFFERENT values. Any context-free kernel gets at most one of them
    right, which is why renderability could never have been the standard here. -/
def ctxDenseAt (c : Int) : Option (List Nat × Array Float) :=
  match checkAssign ctxSigs ctxAssign with
  | .error _ => none
  | .ok checked =>
      match runDenseAssignAt checked [c]
          #[ { shape := [2], data := #[10.0, 20.0] }, { shape := [], data := #[0.0] } ] with
      | .error _ => none
      | .ok t => some (t.shape, t.data)

#guard ctxDenseAt 0 == some ([], #[10.0])
#guard ctxDenseAt 1 == some ([], #[20.0])

-- The shared gate reports the exact located cause: the outer step index and the rejected context
-- shape (the assignment-level locator pair, like `unsupportedAlgebra`'s).
#guard (match checkAssign ctxSigs ctxAssign with
  | .error _ => false
  | .ok checked =>
      match checkJaxAssignSupport ctxSigs (some 0) checked with
      | .error e => e == JaxSupportError.contextualAssignment (some 0) #[2]
      | .ok _ => false)

/-- The one correct affine table for a `#[2]`-wide identity read of slot 0 — shared by the
    contextful donor and its context-free sibling, since they read the same source over the same
    iteration basis. The candidates below are therefore structurally PERFECT: before the gate
    existed, both were validated and stamped with evidence. -/
def ctxTable2 : AffineTableReadCandidate :=
  { source := 0, safeIndex := #[0, 1], validMask := #[true, true] }

#guard rejectedBy (.unsupported (.contextualAssignment none #[2]))
  (affineOutcome ctxSigs ctxAssign #[#[ctxTable2]])
#guard rejectedBy (.unsupported (.contextualAssignment none #[2]))
  (einsumOutcome ctxSigs ctxAssign #[#[0, 0]] #[])

-- The `Bool`/`Prop` validators agree with the constructor gate, for both candidate kinds.
def ctxCandidates? : Option (JaxKernelCandidate × JaxKernelCandidate) :=
  match checkAssign ctxSigs ctxAssign with
  | .error _ => none
  | .ok checked =>
      some (.affineTable { semanticAssignment := checked, tables := #[#[ctxTable2]] },
            .einsum { semanticAssignment := checked, destination := 1
                    , operands := #[#[0, 0]], outputAxes := #[] })

#guard (match ctxCandidates? with
  | some (aff, ein) =>
      !(kernelWellFormedBool ctxSigs aff) && !(decide (JaxKernelWellFormed ctxSigs aff)) &&
      !(kernelWellFormedBool ctxSigs ein) && !(decide (JaxKernelWellFormed ctxSigs ein))
  | none => false)

/-- The context-free sibling's SAME table and SAME operand row are accepted, and its affine kernel
    really does carry `orderedReference64` — so the rejection above is the context talking, not a
    structural defect in either candidate. -/
def ctxFreeAffineKernel? : Option SomeJaxKernel :=
  match checkAssign ctxFreeSigs ctxFreeAssign with
  | .error _ => none
  | .ok checked =>
      match validateAndConstructKernel ctxFreeSigs
          (.affineTable { semanticAssignment := checked, tables := #[#[ctxTable2]] }) with
      | .ok k => some k
      | .error _ => none

#guard (match ctxFreeAffineKernel? with
  | some k => k.evidence == .orderedReference64 | none => false)
#guard (match einsumOutcome ctxFreeSigs ctxFreeAssign #[#[0, 0]] #[0] with
  | .ok none => true | _ => false)

/-! #### Executable construction

Two independent reasons a contextful step can never reach a validated executable, both pinned:

* no kernel exists to put in `JaxExecutableCandidate.steps` — `validateAndConstructKernel` refuses
  to build one for either lowering (guards above), and `steps : Array SomeJaxKernel` admits nothing
  else; and
* the plan level cannot even pose the question — `checkPlan` rejects a contextful top-level step
  with `topLevelContextNotEmpty`, so no `PreparedPlan` naming one exists to be the candidate's
  `source`. (A contextful assignment is legal only inside a scan block, and every `.scan` step is
  already a located `unsupportedStep` rejection in the codegen module.)

The acceptance sibling below builds a real executable through the same functions, so neither guard
passes merely because the fixture could not be constructed. -/

def ctxRaw : RawEvalPlan :=
  { tensorSigs := ctxSigs, inputSlots := #[0], steps := #[.local (.assign ctxAssign)] }

#guard (match checkPlan ctxRaw with
  | .error e => e == Located.mk [.node 0] (StepCause.plan .topLevelContextNotEmpty)
  | .ok _ => false)

def ctxFreeRaw : RawEvalPlan :=
  { tensorSigs := ctxFreeSigs, inputSlots := #[0], steps := #[.local (.assign ctxFreeAssign)] }

def testContextFreeSiblingExecutableAccepted : Bool :=
  match preparedOf ctxFreeRaw #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }],
        ctxFreeAffineKernel? with
  | some prepared, some k => executableAccepted prepared #[k]
  | _, _ => false

#guard testContextFreeSiblingExecutableAccepted

/-! #### Declared check ORDER around the new gate

The context check sits between the algebra check and the factor loop, mirroring `checkAssign`'s own
coarse order (destination, algebra, per-term context projection, factors). Both directions are
pinned here, so a reordering breaks a fixture either way: what PRECEDES the context check still wins
over it, and what FOLLOWS it does not. Every variant below differs from `ctxAssign`/`ctxSigs` in
exactly one property. -/

-- Destination dtype precedes: a contextful assignment into a Boolean destination reports the
-- DESTINATION. (Signature dtype and algebra must change together or `checkAssign` rejects first.)
def ctxBoolDestSigs : Array TensorSignature :=
  #[ { shape := #[2], dtype := .f64 }, { shape := #[], dtype := .bool } ]

def ctxBoolDestAssign : AssignPlan := { ctxAssign with algebra := admittedAlgebraBool }

#guard (match checkAssign ctxBoolDestSigs ctxBoolDestAssign with | .ok _ => true | .error _ => false)
#guard rejectedBy (.unsupported (.destinationDType none 1 .bool))
  (affineOutcome ctxBoolDestSigs ctxBoolDestAssign #[#[ctxTable2]])

-- Algebra precedes: a contextful assignment under the tropical max algebra reports the ALGEBRA.
def ctxMaxAssign : AssignPlan := { ctxAssign with algebra := admittedAlgebraMax }

#guard (match checkAssign ctxSigs ctxMaxAssign with | .ok _ => true | .error _ => false)
#guard rejectedBy (.unsupported (.unsupportedAlgebra none admittedAlgebraMax))
  (affineOutcome ctxSigs ctxMaxAssign #[#[ctxTable2]])

-- Source dtype FOLLOWS: a contextful assignment reading a Boolean source reports the CONTEXT.
def ctxBoolSourceSigs : Array TensorSignature :=
  #[ { shape := #[2], dtype := .bool }, { shape := #[], dtype := .f64 } ]

#guard (match checkAssign ctxBoolSourceSigs ctxAssign with | .ok _ => true | .error _ => false)
#guard rejectedBy (.unsupported (.contextualAssignment none #[2]))
  (affineOutcome ctxBoolSourceSigs ctxAssign #[#[ctxTable2]])

-- The unary factor check FOLLOWS too: a contextful assignment with an inline unary read reports the
-- CONTEXT, not `unaryFactor`.
def ctxUnaryAssign : AssignPlan :=
  { ctxAssign with terms := #[{ ctxAssign.terms[0]! with
      factors := #[.read { ctxRead with unary := some .exp }] }] }

#guard (match checkAssign ctxSigs ctxUnaryAssign with | .ok _ => true | .error _ => false)
#guard rejectedBy (.unsupported (.contextualAssignment none #[2]))
  (affineOutcome ctxSigs ctxUnaryAssign #[#[ctxTable2]])

-- The `checkAssign` RE-RUN precedes the whole policy: a contextful assignment handed a standalone
-- table it does not satisfy reports `invalidSignatureContext` with the checker's own `PlanError`,
-- not the context rejection. (`jaxOutcome` checks and validates under one table, so this attack —
-- check under `ctxSigs`, validate under another — is spelled out directly.)
def ctxMismatchedSigs : Array TensorSignature :=
  #[ { shape := #[4], dtype := .f64 }, { shape := #[], dtype := .f64 } ]

#guard (match checkAssign ctxSigs ctxAssign with
  | .error _ => false
  | .ok checked =>
      match validateAndConstructKernel ctxMismatchedSigs
          (.affineTable { semanticAssignment := checked, tables := #[#[ctxTable2]] }) with
      | .error e =>
          e == JaxKernelValidationError.unsupported
            (.invalidSignatureContext none (Located.mk [.term 0, .factor 0] (.sourceShapeMismatch #[2] #[4])))
      | .ok _ => false)

/-! #### `contextPos`/`contextShape` consistency is `checkAssign`'s job, never conflated with this

The gate reads `AssignPlan.contextShape` alone, and codes no parallel `terms.any (·.contextPos ≠
#[])` conjunct, because `checkAssign` — re-run under `sigs` before the policy — already forces
`t.contextProjection == a.contextShape` for every term. A term/assignment disagreement in EITHER
direction is therefore a `contextProjectionMismatch` at CHECK time, so no `CheckedAssignPlan` for it
ever exists to reach the JAX gate at all, and the new rejection cannot absorb a malformed plan. -/

-- Malformed direction (a): the assignment declares no context, but its term binds position 0 as a
-- context position.
def ctxPosWithoutShapeAssign : AssignPlan :=
  { ctxAssign with contextShape := #[] }

#guard (match checkAssign ctxSigs ctxPosWithoutShapeAssign with
  | .error e => e == Located.mk [.term 0] (PlanError.contextProjectionMismatch #[2] #[])
  | .ok _ => false)

-- Malformed direction (b): the assignment declares a context, but its term classifies position 0 as
-- a reduction position instead.
def ctxShapeWithoutPosAssign : AssignPlan :=
  { ctxAssign with terms := #[{ ctxAssign.terms[0]! with
      contextPos := #[], reductionPos := #[0] }] }

#guard (match checkAssign ctxSigs ctxShapeWithoutPosAssign with
  | .error e => e == Located.mk [.term 0] (PlanError.contextProjectionMismatch #[] #[2])
  | .ok _ => false)

/-! ### Whole-branch review round 4 — the prepared BINDINGS must describe the prepared PLAN

`JaxExecutableWellFormed` tied every STEP to its prepared source (stored table, checked assignment,
contextual well-formedness) but ignored `source.bindings` entirely, so the source-name sidecar was
free to describe some other plan: a materialized binding at slot 99 over a three-slot plan, or a
`requiredInputs` validly built by `checkBindings` against a DIFFERENT plan's `inputSlots`, still
received real executable evidence. `checkPreparedBindings` (`Executable.lean`) is the new tie, and
`preparedBindingsTied` is the `Bool` the proposition itself conjoins — so the fixtures below hit both
the reported error and the proposition.

Two donors: `mixedRaw` (3 slots, one input at 0, destinations 1 and 2) for the MATERIALIZED half,
and a two-input plan below for the REQUIRED half (one input is not enough to distinguish a
reordering from a substitution). -/

-- `V[i]` at slot 1, read identically to `X[i]` at slot 0.
def twoInRead1 : ReadPlan :=
  { sourceSlot := 1, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[3], oobPolicy := .zeroPad }

-- `W[i] := X[i] · V[i]`: reads slots 0 and 1, writes slot 2.
def twoInAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 2, outputShape := #[3]
  , terms := #[{ iterationShape := #[3], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read idRead, .read twoInRead1] }]
  , algebra := admittedAlgebra }

def twoInRaw : RawEvalPlan :=
  { tensorSigs := mixedSigs, inputSlots := #[0, 1], steps := #[.local (.assign twoInAssign)] }

def idTable : AffineTableReadCandidate :=
  { source := 0, safeIndex := #[0, 1, 2], validMask := #[true, true, true] }

def twoInTable1 : AffineTableReadCandidate :=
  { source := 1, safeIndex := #[0, 1, 2], validMask := #[true, true, true] }

/-- The two-input fixture's own executable candidate with `bindings` substituted into its prepared
    source, run through the real validator. A tie violation is now refused by `PreparedPlan.ofParts`
    before any candidate exists; it is reported here as `.invalidBindings` so the verdict guards
    below keep one shape. `none` means the fixture's OWN plumbing failed (`checkPlan`/kernel
    validation), which would be a fixture bug rather than a binding verdict. -/
def twoInExecutableWith (bindings : PlanBindings) :
    Option (Except JaxExecutableValidationError SomeJaxExecutable) :=
  match checkPlan twoInRaw with
  | .error _ => none
  | .ok checkedPlan =>
    match (checkedPlan.checkedNodes[0]? : Option CheckedPlanStepEvidence) with
    | some (.local (.assign checkedAssign)) =>
      let kernel : OrderedAffineTableKernelCandidate :=
        { semanticAssignment := checkedAssign, tables := #[#[idTable, twoInTable1]] }
      match validateAndConstructKernel mixedSigs (.affineTable kernel) with
      | .error _ => none
      | .ok someKernel =>
        let steps := #[someKernel]
        match PreparedPlan.ofParts checkedPlan bindings [] with
        | .error e => some (.error (.invalidBindings e))
        | .ok source =>
        some (validateAndConstructExecutable
          { source, steps
          , evidence := aggregateEvidenceList source.plan.storageKind (steps.map (·.evidence))
          , aggregated := rfl })
    | _ => none

/-- Build a `PlanBindings` whose `requiredInputs` is genuinely CHECKED — against `inputSlots`, which
    is not necessarily the raw plan's. That is the whole point: `checkBindings` succeeding proves
    alignment with the array it was given, never with a particular plan's `raw.inputSlots`. -/
def bindingsWith (inputSlots : Array TensorSlot) (required materialized : Array SlotBinding) :
    Option PlanBindings :=
  match checkBindings inputSlots required with
  | .error _ => none
  | .ok requiredInputs => some { requiredInputs, materializedNames := materialized }

def twoInVerdict (inputSlots : Array TensorSlot) (required materialized : Array SlotBinding) :
    Option (Except JaxExecutableValidationError SomeJaxExecutable) :=
  (bindingsWith inputSlots required materialized).bind twoInExecutableWith

-- The VALID two-input candidate: both required bindings, both materialized-free (`W` published at
-- slot 2).
#guard match twoInVerdict #[0, 1] #[{ name := "x", slot := 0 }, { name := "v", slot := 1 }]
    #[{ name := "w", slot := 2 }] with
  | some (.ok _) => true
  | _ => false

-- VALID sibling: the required bindings REORDERED, each name keeping its own slot. `pack` resolves by
-- name, and `RequiredBindings` is `Perm`-based for exactly this reason, so the tie must not demand
-- positional equality.
#guard match twoInVerdict #[0, 1] #[{ name := "v", slot := 1 }, { name := "x", slot := 0 }]
    #[{ name := "w", slot := 2 }] with
  | some (.ok _) => true
  | _ => false

-- ATTACK: a MISSING required binding — checked against `#[0]`, so `checkBindings` itself is happy,
-- but the plan needs slots 0 AND 1.
#guard match twoInVerdict #[0] #[{ name := "x", slot := 0 }] #[{ name := "w", slot := 2 }] with
  | some (.error (.invalidBindings (.requiredInputs (.notAPermutation e o)))) =>
      e == #[0, 1] && o == #[0]
  | _ => false

-- ATTACK: an EXTRA required binding, naming a slot the plan does not take as input (slot 2 is its
-- destination).
#guard match twoInVerdict #[0, 1, 2]
    #[{ name := "x", slot := 0 }, { name := "v", slot := 1 }, { name := "w", slot := 2 }]
    #[{ name := "w", slot := 2 }] with
  | some (.error (.invalidBindings (.requiredInputs (.notAPermutation e o)))) =>
      e == #[0, 1] && o == #[0, 1, 2]
  | _ => false

-- ATTACK: a WRONG-SLOT required binding — the right NUMBER of bindings, every one validly checked,
-- but against slots `#[1, 2]` instead of this plan's `#[0, 1]`. This is also the SAME-SHAPE
-- substitution case: all three signatures here are `#[3]`/`f64`, so nothing about shapes
-- distinguishes the substituted slots — only the plan's own `inputSlots` does.
#guard match twoInVerdict #[1, 2] #[{ name := "x", slot := 1 }, { name := "v", slot := 2 }]
    #[{ name := "w", slot := 2 }] with
  | some (.error (.invalidBindings (.requiredInputs (.notAPermutation e o)))) =>
      e == #[0, 1] && o == #[1, 2]
  | _ => false

-- DOCUMENTED LIMIT, pinned rather than left to surprise: swapping the two NAMES between the two
-- input slots is accepted. `raw` carries no source names at all, so which name belongs to which slot
-- is not re-derivable here (see `checkPreparedBindings`' doc comment) — closing it would mean
-- fabricating names or taking a caller-supplied table, both of which would put the authority for the
-- name↔slot association somewhere other than `prepareEvalPlan`. If a later change closes this gap,
-- this guard fails and the doc comment must be updated with it.
#guard match twoInVerdict #[0, 1] #[{ name := "v", slot := 0 }, { name := "x", slot := 1 }]
    #[{ name := "w", slot := 2 }] with
  | some (.ok _) => true
  | _ => false

-- A duplicate NAME across two slots cannot reach this tie at all: `checkBindings` rejects it at
-- construction (`duplicateName`), so no `RequiredBindings` carrying one exists to substitute.
#guard match checkBindings #[0, 1] #[{ name := "x", slot := 0 }, { name := "x", slot := 1 }] with
  | .error (.duplicateName nm) => nm == "x"
  | _ => false

/-! #### The materialized half, over `mixedRaw` (3 slots, input at 0, destinations 1 and 2) -/

def mixedExecutableWith (bindings : PlanBindings) :
    Option (Except JaxExecutableValidationError SomeJaxExecutable) :=
  match checkPlan mixedRaw with
  | .error _ => none
  | .ok checkedPlan =>
    match (checkedPlan.checkedNodes[0]? : Option CheckedPlanStepEvidence),
          (checkedPlan.checkedNodes[1]? : Option CheckedPlanStepEvidence) with
    | some (.local (.assign checkedAssign0)), some (.local (.assign checkedAssign1)) =>
      let affineKernel : OrderedAffineTableKernelCandidate :=
        { semanticAssignment := checkedAssign0, tables := #[#[idTable]] }
      let einsumKernel : EinsumExperimentKernelCandidate :=
        { semanticAssignment := checkedAssign1, destination := 2
        , operands := #[#[1, 0]], outputAxes := #[0] }
      match validateAndConstructKernel mixedSigs (.affineTable affineKernel),
            validateAndConstructKernel mixedSigs (.einsum einsumKernel) with
      | .ok someAffine, .ok someEinsum =>
        let steps := #[someAffine, someEinsum]
        match PreparedPlan.ofParts checkedPlan bindings [] with
        | .error e => some (.error (.invalidBindings e))
        | .ok source =>
        some (validateAndConstructExecutable
          { source, steps
          , evidence := aggregateEvidenceList source.plan.storageKind (steps.map (·.evidence))
          , aggregated := rfl })
      | _, _ => none
    | _, _ => none

def mixedVerdict (materialized : Array SlotBinding) :
    Option (Except JaxExecutableValidationError SomeJaxExecutable) :=
  (bindingsWith #[0] #[{ name := "x", slot := 0 }] materialized).bind mixedExecutableWith

-- VALID: the plan's own publications, in `prepareEvalPlan`'s order.
#guard match mixedVerdict #[{ name := "y", slot := 1 }, { name := "z", slot := 2 }] with
  | some (.ok _) => true
  | _ => false

-- VALID sibling: a name REASSIGNED — the same name twice, at two increasing slots. This is a
-- hand-built shape (a repeated source assignment now publishes one collected name). The order
-- rule constrains slots, not names.
#guard match mixedVerdict #[{ name := "y", slot := 1 }, { name := "y", slot := 2 }] with
  | some (.ok _) => true
  | _ => false

-- ATTACK: the finding's own case — a materialized slot outside the plan's signature table. Reported
-- through the shared resolution path, so the value is the same `PlanError.slotOutOfRange`
-- `materializedSignatures` and `Adapter.unpack` report for it.
#guard match mixedVerdict #[{ name := "y", slot := 99 }] with
  | some (.error (.invalidBindings (.materializedSlot (.slotOutOfRange 99 3)))) => true
  | _ => false

-- ATTACK: in range, but naming an INPUT slot — an output name publishing an input's own tensor.
#guard match mixedVerdict #[{ name := "y", slot := 0 }] with
  | some (.error (.invalidBindings (.publicationSlots #[1, 2] #[0]))) => true
  | _ => false

-- ATTACK: in range and past the inputs, but DESCENDING — not the fresh-slot publication order
-- `prepareEvalPlan` produces.
#guard match mixedVerdict #[{ name := "z", slot := 2 }, { name := "y", slot := 1 }] with
  | some (.error (.invalidBindings (.publicationSlots #[1, 2] #[2, 1]))) => true
  | _ => false

-- ATTACK: the same destination slot published twice — the non-strict edge of the same rule.
#guard match mixedVerdict #[{ name := "y", slot := 1 }, { name := "z", slot := 1 }] with
  | some (.error (.invalidBindings (.publicationSlots #[1, 2] #[1, 1]))) => true
  | _ => false

/-! #### The PROPOSITION, and the unforgeable source

`PreparedPlan`'s constructor is private, so a candidate whose source violates the bindings tie
cannot be written at all: the builder below is `none` for the malformed bindings because
`PreparedPlan.ofParts` refuses them. The candidate carries its REAL two kernels, so every OTHER
conjunct (step count, per-step tie, aggregation) holds, and the positive control shows the builder
does produce a candidate (satisfying the whole of `JaxExecutableWellFormed`) when the bindings are
the plan's own. -/

def mixedCandidateWith (materialized : Array SlotBinding) : Option JaxExecutableCandidate :=
  match checkPlan mixedRaw with
  | .error _ => none
  | .ok checkedPlan =>
    match (checkedPlan.checkedNodes[0]? : Option CheckedPlanStepEvidence),
          (checkedPlan.checkedNodes[1]? : Option CheckedPlanStepEvidence),
          checkBindings #[0] #[{ name := "x", slot := 0 }] with
    | some (.local (.assign checkedAssign0)), some (.local (.assign checkedAssign1)), .ok requiredInputs =>
      let affineKernel : OrderedAffineTableKernelCandidate :=
        { semanticAssignment := checkedAssign0, tables := #[#[idTable]] }
      let einsumKernel : EinsumExperimentKernelCandidate :=
        { semanticAssignment := checkedAssign1, destination := 2
        , operands := #[#[1, 0]], outputAxes := #[0] }
      match validateAndConstructKernel mixedSigs (.affineTable affineKernel),
            validateAndConstructKernel mixedSigs (.einsum einsumKernel) with
      | .ok someAffine, .ok someEinsum =>
        let steps := #[someAffine, someEinsum]
        match PreparedPlan.ofParts checkedPlan
            { requiredInputs, materializedNames := materialized } [] with
        | .error _ => none
        | .ok source =>
        some { source, steps
             , evidence := aggregateEvidenceList source.plan.storageKind (steps.map (·.evidence))
             , aggregated := rfl }
      | _, _ => none
    | _, _, _ => none

-- The malformed bindings never reach a candidate: `ofParts` refuses them with the located cause
-- (asserted directly, so a builder failing for any OTHER reason cannot satisfy it).
#guard match checkPlan mixedRaw, checkBindings #[0] #[{ name := "x", slot := 0 }] with
  | .ok checkedPlan, .ok requiredInputs =>
      match PreparedPlan.ofParts checkedPlan
          { requiredInputs, materializedNames := #[{ name := "y", slot := 99 }] } [] with
      | .error (.materializedSlot (.slotOutOfRange 99 3)) => true
      | _ => false
  | _, _ => false

-- The same builder with the plan's own bindings satisfies the WHOLE proposition — so the guard
-- above is about the bindings, not about some other part of the fixture.
#guard match mixedCandidateWith #[{ name := "y", slot := 1 }, { name := "z", slot := 2 }] with
  | some c =>
      preparedBindingsTied c.source == true &&
      decide (JaxExecutableWellFormed c) == true &&
      (match validateAndConstructExecutable c with
       | .ok _ => true
       | _ => false)
  | none => false

/-! ### S-A Task 2: the checked/JAX boundary says NO to a scatter step

A scatter (`PlanStep.local (.scatter _)`) is now a fully checked outer step — `checkPlan` publishes real
`CheckedPlanStepEvidence.local (.scatter _)` for it and `runDensePlan` executes it. Since the JAX scatter
slice `EvalPlanCodegen.lean`'s `affineReference` RENDERS a scatter (a source-driven record graded by
`checkJaxScatterSupport`, below); what stays refused is the EVIDENCE path: no `JaxKernelCandidate`
carries a placement map, so no `ExecutionEvidence` is exposed for a scatter step, and the guards
below pin that boundary from the default build target. (`einsumOnly` has no scatter form either.)

`checkJaxAssignSupport` grades ONE assignment's own semantics and cannot be handed a scatter's
compute half (its re-run `checkAssign` would reject the source-shaped output against the destination
signature); `checkJaxScatterSupport` is the scatter-checker re-run plus the same compute-half policy.
The gate that actually enforces the evidence refusal in THIS target is
`JaxExecutableWellFormed`'s per-step tie, which requires the step at index `i` to be an `.assign`
whose checked plan is exactly the candidate's semantic assignment. That is what makes the tempting
wrong move — validating a kernel from `s.compute` and presenting it as step `i` — fail loud here
rather than silently receive `orderedReference64` for a program that computes the source-shaped
result under the destination's name.

The two verdict guards share one compute half and one already-validated kernel; only the STEP KIND
differs, so the rejection is attributable to scatter-ness and nothing else. The placement map is
deliberately the IDENTITY (`outCoeffs = #[#[1]]`, `outBias = #[0]`, `destShape = #[3]`), which is
what lets the same compute half also check as an ordinary assignment against the same signature
table — a strided placement would change the destination signature and confound the comparison. -/

/-- `idAssign` as the compute half of a scatter whose placement map is the identity. -/
def idScatter : ScatterPlan :=
  { compute := idAssign, destShape := #[3], outCoeffs := #[#[1]], outBias := #[0] }

/-- `idRaw` with its one step re-wrapped as a scatter; same slots, same signatures. -/
def idScatterRaw : RawEvalPlan := { idRaw with steps := #[.local (.scatter idScatter)] }

-- The wiring itself: `checkPlan` ADMITS the scatter step (it no longer rejects every one of them)
-- and publishes `.scatter` evidence carrying that very `ScatterPlan` — not `.assign` evidence over
-- its compute half, which is the shape that would make `runDensePlan` publish a source-shaped
-- result under the destination slot.
#guard match checkPlan idScatterRaw with
  | .ok c => (match (c.checkedNodes[0]? : Option CheckedPlanStepEvidence) with
              | some (.local (.scatter s)) => s.plan == idScatter
              | _ => false)
  | .error _ => false

/-- A plan-level JAX candidate over `raw`, carrying one kernel validated from `idAssign` — which IS
    `idScatter`'s compute half, so the same kernel is offered whichever step kind `raw` declares.
    `none` means the fixture's OWN plumbing failed (`checkPlan`/`checkAssign`/kernel validation),
    which would be a fixture bug rather than a plan-level verdict. -/
def idStepCandidate (raw : RawEvalPlan) : Option JaxExecutableCandidate :=
  match checkPlan raw, checkAssign idSigs idAssign,
        checkBindings #[0] #[{ name := "x", slot := 0 }] with
  | .ok checkedPlan, .ok checkedAssign, .ok requiredInputs =>
    let kernel : OrderedAffineTableKernelCandidate :=
      { semanticAssignment := checkedAssign
      , tables := #[#[{ source := 0, safeIndex := #[0, 1, 2]
                      , validMask := #[true, true, true] }]] }
    match validateAndConstructKernel idSigs (.affineTable kernel) with
    | .error _ => none
    | .ok someKernel =>
      let steps := #[someKernel]
      match PreparedPlan.ofParts checkedPlan
          { requiredInputs, materializedNames := #[{ name := "y", slot := 1 }] } [] with
      | .error _ => none
      | .ok source =>
      some { source, steps
           , evidence := aggregateEvidenceList source.plan.storageKind (steps.map (·.evidence))
           , aggregated := rfl }
  | _, _, _ => none

-- JAX rejection. The kernel is genuinely valid — it passed `validateAndConstructKernel`'s own
-- support gate and structural validation to exist at all, and the control below accepts the very
-- same one — but no kernel can be tied to a SCATTER step, so the plan-level proposition is false
-- and the validator refuses to expose evidence.
-- `none` cannot be what makes this guard pass: the `checkPlan idScatterRaw` guard above pins that
-- half, and the control below pins the kernel/bindings half over the same builder.
#guard match idStepCandidate idScatterRaw with
  | some c =>
      decide (JaxExecutableWellFormed c) == false &&
      (match validateAndConstructExecutable c with
       | .error .invalidCandidate => true
       | _ => false)
  | none => false

-- Positive control: the SAME kernel over the SAME compute half, with the step declared `.assign`
-- instead of `.scatter`, satisfies the WHOLE proposition. So the guard above is about the step
-- being a scatter, not about some incidental defect in the kernel, the bindings, or the
-- aggregation — and it would go red if a scatter step were ever made to look JAX-supported.
#guard match idStepCandidate idRaw with
  | some c =>
      decide (JaxExecutableWellFormed c) == true &&
      (match validateAndConstructExecutable c with
       | .ok _ => true
       | _ => false)
  | none => false

-- `checkJaxScatterSupport` (the render path's gate) admits the identity scatter's compute half, and
-- grades it with the SAME policy as an assignment: clone `idScatter`, change the compute algebra
-- only (max-plus) and it is refused as `unsupportedAlgebra`, exactly what `checkJaxAssignSupport`
-- says of the same assignment.
#guard match checkScatter idSigs idScatter with
  | .ok c => (match checkJaxScatterSupport idSigs (some 0) c with | .ok _ => true | .error _ => false)
  | .error _ => false
#guard match checkScatter idSigs { idScatter with compute := { idAssign with algebra := admittedAlgebraMax } } with
  | .ok c => (match checkJaxScatterSupport idSigs (some 0) c with
              | .error (.unsupportedAlgebra (some 0) _) => true | _ => false)
  | .error _ => false
-- A scatter's compute half with an inline unary read stays refused: `allowUnary` is the
-- `affineReference` ASSIGNMENT renderer's opt-in only, and `checkJaxScatterSupport` keeps the default.
-- Clone `idScatter`, change the compute half to `unaryAssign` (fixture 4); the `.ok c` arm of
-- `checkScatter` is what keeps this from passing on a checker rejection.
#guard match checkScatter idSigs { idScatter with compute := unaryAssign } with
  | .ok c => (match checkJaxScatterSupport idSigs (some 0) c with
              | .error (.unaryFactor (some 0) 0 0) => true | _ => false)
  | .error _ => false

/-! ### The scatter gate under each `JaxRenderProfile`

`checkJaxScatterSupport` takes the render profile (default `.realOnly`, unchanged); the render path
(`requireJaxScatterSupport` in `EvalPlanCodegen.lean`) passes `.booleanReach`, which admits exactly the
scatters the Lean evaluator runs and the bridge can render: real, max-plus and min-plus compute halves,
with Boolean SOURCES under a tropical or a real statement. Every verdict below was OBSERVED from a run
of the gate, never derived. Donors: `BoolCastTest` `scatterMax`/`scatterMin` (d1/d2: `Out[2*i] :=
maxreduce(edge[i, j] · X[j])` over a `predicate edge`); here reduced to the identity placement of
`idScatter` with one Boolean-source read (`boolToTropical` for the tropical statements, as the compiler
sets it). `.maxPlus` is NOT enough for the render path: it refuses a real destination reading a Boolean
source (`sourceDType`), which `.booleanReach` admits. -/

def boolSrcSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .bool }, { shape := #[3], dtype := .f64 } ]

/-- `idScatter` whose compute half reads the Boolean source slot 0 under `alg`, with the read's
    `boolToTropical` flag set as the compiler sets it for a tropical statement. -/
def boolSrcScatter (alg : ContractionAlgebra) (flag : Bool) : ScatterPlan :=
  { idScatter with compute :=
      { idAssign with algebra := alg
                    , terms := #[{ idAssign.terms[0]! with factors := #[.read { idRead with boolToTropical := flag }] }] } }

/-- The gate's verdict on `sp` (after the scatter checker) under a profile; `.error none` is a checker refusal. -/
def scatterGate (sigs : Array TensorSignature) (sp : ScatterPlan) (profile : JaxRenderProfile) :
    Option (Except JaxSupportError Unit) :=
  match checkScatter sigs sp with
  | .ok c => some (checkJaxScatterSupport sigs (some 0) c profile)
  | .error _ => none

def gateAccepts (r : Option (Except JaxSupportError Unit)) : Bool :=
  match r with | some (.ok _) => true | _ => false

-- ACCEPT: max-plus and min-plus scatter reading a Boolean source (BoolCastTest d1/d2) under `.maxPlus`
-- and `.booleanReach`; the default policy still refuses the algebra (`.realOnly` is unchanged).
#guard gateAccepts (scatterGate boolSrcSigs (boolSrcScatter admittedAlgebraMax true) .maxPlus)
#guard gateAccepts (scatterGate boolSrcSigs (boolSrcScatter admittedAlgebraMax true) .booleanReach)
#guard gateAccepts (scatterGate boolSrcSigs (boolSrcScatter admittedAlgebraMin true) .maxPlus)
#guard gateAccepts (scatterGate boolSrcSigs (boolSrcScatter admittedAlgebraMin true) .booleanReach)
#guard (match scatterGate boolSrcSigs (boolSrcScatter admittedAlgebraMax true) .realOnly with
        | some (.error (.unsupportedAlgebra (some 0) _)) => true | _ => false)
#guard (match scatterGate boolSrcSigs (boolSrcScatter admittedAlgebraMin true) .realOnly with
        | some (.error (.unsupportedAlgebra (some 0) _)) => true | _ => false)
-- Real-source tropical scatter (the clones of `idScatter` above): same split, both directions.
#guard gateAccepts (scatterGate idSigs { idScatter with compute := { idAssign with algebra := admittedAlgebraMax } } .booleanReach)
#guard gateAccepts (scatterGate idSigs { idScatter with compute := { idAssign with algebra := admittedAlgebraMin } } .booleanReach)
#guard gateAccepts (scatterGate idSigs { idScatter with compute := { idAssign with algebra := admittedAlgebraMin } } .maxPlus)
-- A REAL destination reading a Boolean source (a `predicate` read in a sum-product statement): admitted
-- by `.booleanReach` only; `.realOnly` and `.maxPlus` refuse the source.
#guard gateAccepts (scatterGate boolSrcSigs (boolSrcScatter admittedAlgebra false) .booleanReach)
#guard (match scatterGate boolSrcSigs (boolSrcScatter admittedAlgebra false) .maxPlus with
        | some (.error (.sourceDType (some 0) 0 0 .bool)) => true | _ => false)
#guard (match scatterGate boolSrcSigs (boolSrcScatter admittedAlgebra false) .realOnly with
        | some (.error (.sourceDType (some 0) 0 0 .bool)) => true | _ => false)
-- Accept neighbour: the real scatter is admitted under every profile, as before.
#guard gateAccepts (scatterGate idSigs idScatter .realOnly)
#guard gateAccepts (scatterGate idSigs idScatter .maxPlus)
#guard gateAccepts (scatterGate idSigs idScatter .booleanReach)
-- STILL REFUSED, under every profile. Unary read (real and tropical statement): `unaryFactor`.
#guard [JaxRenderProfile.realOnly, .maxPlus, .booleanReach].all fun pf =>
  (match scatterGate idSigs { idScatter with compute := unaryAssign } pf with
   | some (.error (.unaryFactor (some 0) 0 0)) => true | _ => false)
#guard [JaxRenderProfile.maxPlus, .booleanReach].all fun pf =>
  (match scatterGate boolSrcSigs { idScatter with compute := { unaryAssign with algebra := admittedAlgebraMax } } pf with
   | some (.error (.unaryFactor (some 0) 0 0)) => true | _ => false)
-- Boolean DESTINATION. The Lean compile path admits it (`BoolDestScatterTest`) and `.booleanReach` renders it
-- (accepted, and the real-source case refused, in the section "Boolean-destination scatter" at the end of
-- this file). Without a Boolean-capable profile the destination is still the policy's `destinationDType`
-- refusal: the scatter has no Boolean destination under `.realOnly` or `.maxPlus`.
#guard [JaxRenderProfile.realOnly, .maxPlus].all fun pf =>
  (match scatterGate #[ { shape := #[3], dtype := .bool }, { shape := #[3], dtype := .bool } ]
      (boolSrcScatter admittedAlgebraBool false) pf with
   | some (.error (.destinationDType (some 0) 1 .bool)) => true | _ => false)
-- A REAL source into a Boolean destination: `destinationDType` under `.realOnly`/`.maxPlus`; under
-- `.booleanReach` the SOURCE is what the policy refuses (a `realToBool` read stays refused).
#guard (match scatterGate #[ { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .bool } ]
      { idScatter with compute := { idAssign with algebra := admittedAlgebraBool } } .booleanReach with
   | some (.error (.sourceDType (some 0) 0 0 .f64)) => true | _ => false)
-- Contextful scatter: the scatter checker refuses it before the gate (`contextProjectionMismatch`), so
-- the gate's `contextualAssignment` is behind the checker for a scatter.
#guard (match checkScatter idSigs { idScatter with compute := { idAssign with contextShape := #[2] } } with
   | .error (Located.mk [.term 0] (.contextProjectionMismatch #[] #[2])) => true | _ => false)

/-! ### The same evidence refusal for pointwise and axiswise steps

The scatter block above pins the wildcard arm of `stepTiedToPreparedStep` for a scatter only. A
`.pointwise`/`.axiswise` step has no JAX kernel either (`affineReference` renders it, with no
`ExecutionEvidence`), so a candidate whose validated kernel claims that step's index must also make
`JaxExecutableWellFormed` false. Same builder (`idStepCandidate`) and same kernel as the scatter guard
and its positive control (`idRaw`, accepted): only the declared step kind differs, so the refusal is
attributable to the step kind and nothing else. -/

def idPointwiseRaw : RawEvalPlan :=
  { idRaw with steps := #[.local (.pointwise { sourceSlot := 0, destinationSlot := 1, shape := #[3], fn := .relu })] }

def idAxiswiseStep : RawAxiswisePlan :=
  { sourceSlot := 0, destinationSlot := 1, shape := #[3], axisPos := 0, fn := .softmax, mask := none }

def idAxiswiseRaw : RawEvalPlan := { idRaw with steps := #[.local (.axiswise idAxiswiseStep)] }

/-- Clone `idAxiswiseStep`, change `mask` only (a width-1 always-true positional mask). -/
def idMaskedAxiswiseRaw : RawEvalPlan :=
  { idRaw with steps := #[.local (.axiswise { idAxiswiseStep with
                                      mask := some (.rel .eq (.affine ⟨#[0], 0⟩) (.affine ⟨#[0], 0⟩)) })] }

/-- `none` (the fixture's own plumbing failing, including `checkPlan`) is `false`, so it cannot pass. -/
def evidenceRefusedAtStep (raw : RawEvalPlan) : Bool :=
  match idStepCandidate raw with
  | some c =>
      decide (JaxExecutableWellFormed c) == false &&
      (match validateAndConstructExecutable c with
       | .error .invalidCandidate => true
       | _ => false)
  | none => false

#guard evidenceRefusedAtStep idPointwiseRaw
#guard evidenceRefusedAtStep idAxiswiseRaw
#guard evidenceRefusedAtStep idMaskedAxiswiseRaw

/-! ## f32 slice Task 2, fixtures 23 and 24: `validateAndConstructExecutable`'s plan-level gate

`idRaw` cloned LOCALLY with its only step removed, both slots turned into inputs, and the table
retagged f32 throughout. Zero steps is the load-bearing shape: `emptyPlanCandidate` builds a
candidate whose `steps` is `#[]`, `aggregateEvidenceList #[]` is `orderedReference64` (the identity
of the "all" fold), and every per-step obligation in `JaxExecutableWellFormed` is vacuously
satisfied — so without a PLAN-LEVEL storage gate this candidate validated and handed out a
reference64 executable for a binary32 plan.

Slice F32-JAX replaced that gate with storage-keyed aggregation (`aggregateEvidenceList kind`):
the same zero-step candidate now validates with `orderedReference32`, its own truthful claim, and
fixtures 23 and 24 are re-pointed to pin exactly that (and that binding validation is no longer
skipped for it).

This file deliberately does not import the experimental `JaxEmit` library, so fixture 23's two
halves are built independently there and here, as the plan requires. -/

def f32ZeroStepRaw : RawEvalPlan :=
  { tensorSigs := #[ { shape := #[3], dtype := .f32 }, { shape := #[3], dtype := .f32 } ]
  , inputSlots := #[0, 1], steps := #[] }

def preparedOfLocal (raw : RawEvalPlan) (inputs materialized : Array SlotBinding) :
    Option PreparedPlan :=
  match checkPlan raw, checkBindings raw.inputSlots inputs with
  | .ok plan, .ok requiredInputs =>
      (PreparedPlan.ofParts plan { requiredInputs, materializedNames := materialized } []).toOption
  | _, _ => none

def f32ZeroStepPrepared : Option PreparedPlan :=
  preparedOfLocal f32ZeroStepRaw #[{ name := "x", slot := 0 }, { name := "y", slot := 1 }] #[]

-- The plan really checks, really records `.float32`, and really has a valid binding sidecar — so
-- the rejections below are not vacuous and are not disguised binding failures.
#guard (match f32ZeroStepPrepared with
  | some p => p.plan.storageKind == LeanNCD.StorageKind.float32
              && (checkPreparedBindings p).toOption.isSome
  | none => false)

-- Fixture 23 (re-pointed by F32-JAX): the zero-step f32 candidate validates, and its evidence is
-- the BINARY32 reference claim — never `orderedReference64`. Before F32-JAX a plan-level storage
-- gate refused it; the evidence fold is now keyed off the plan's storage kind instead
-- (`aggregateEvidenceList`), so this is the cell that pins that keying at the one shape where no
-- per-step label exists to carry it.
#guard (match f32ZeroStepPrepared with
  | some p =>
      (match validateAndConstructExecutable (emptyPlanCandidate p) with
       | .ok e => e.evidence == .orderedReference32
       | .error _ => false)
  | none => false)

-- Control: the identical zero-step plan in BINARY64 validates, so fixture 23 is about the storage
-- kind and not about the empty step list.
--
-- RETAINED, with its behavior still required, as f32 slice Task 5 FIXTURE 2's production half. The
-- experimental half is the identically-shaped `f64ZeroStepRaw` control in
-- `jax_emit/EvalPlanCodegen.lean` (fixtures 24 and 25 there), which this module
-- cannot import and therefore covers as a build-only regression target. Together they pin that the
-- plan-level storage gates reject a binary32 CARRIER and never an empty GRAPH: a zero-step plan is
-- the one shape at which every per-node check is vacuous, so it is also the shape at which an
-- over-broad gate would be invisible everywhere except here.
def f64ZeroStepRaw : RawEvalPlan :=
  { tensorSigs := #[ { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 } ]
  , inputSlots := #[0, 1], steps := #[] }

#guard (match preparedOfLocal f64ZeroStepRaw
      #[{ name := "x", slot := 0 }, { name := "y", slot := 1 }] #[] with
  | some p => testValidateExecutable p
  | none => false)

/-- The located refusal `PreparedPlan.ofParts` gives `raw` with the named inputs and materialized
    bindings: `none` when the fixture's own plumbing fails or the bindings are accepted. -/
def refusedBindingsLocal (raw : RawEvalPlan) (inputs materialized : Array SlotBinding) :
    Option PreparedBindingsError :=
  match checkPlan raw, checkBindings raw.inputSlots inputs with
  | .ok plan, .ok requiredInputs =>
      match PreparedPlan.ofParts plan { requiredInputs, materializedNames := materialized } [] with
      | .error e => some e
      | .ok _ => none
  | _, _ => none

-- Fixture 24 (re-pointed by F32-JAX, then D5): the f32 plan with an out-of-range materialized
-- binding (slot 99 over a two-slot table) is refused with the located cause, exactly as its binary64
-- control below — a binary32 plan gets the SAME `materializedSlot` cause, not a free pass. The
-- refusal is the construction's: no such `PreparedPlan` reaches the validator.
#guard refusedBindingsLocal f32ZeroStepRaw
    #[{ name := "x", slot := 0 }, { name := "y", slot := 1 }] #[{ name := "z", slot := 99 }] ==
  some (.materializedSlot (.slotOutOfRange 99 2))

-- Control: the SAME out-of-range binding over the BINARY64 zero-step plan is refused identically,
-- so fixture 24 pins a reachable refusal rather than an unreachable check.
#guard refusedBindingsLocal f64ZeroStepRaw
    #[{ name := "x", slot := 0 }, { name := "y", slot := 1 }] #[{ name := "z", slot := 99 }] ==
  some (.materializedSlot (.slotOutOfRange 99 2))

/-! ## f32 slice Task 5, fixture 1: the standalone gate re-checks in the EVIDENCE'S OWN mode

`boolDestAssign`'s donor shape with three deliberate changes:

* the signature table gains a THIRD slot, so the destination can move off the donor's slot 1 — a
  fixture that left it there could not distinguish a correctly located slot from a hardcoded one;
* the destination moves to slot 2 and the table is retagged `f32` throughout, making this a valid
  BINARY32 assignment rather than a Boolean one;
* the gate is called at node index 7, so the node locator is likewise not the default 0.

The required error is exactly `JaxSupportError.destinationDType 7 2 .f32` — the support policy's own
located refusal of a non-`f64` destination, carrying both changed locators. It is specifically NOT
`invalidSignatureContext`: `checkJaxAssignSupport` re-establishes the assignment checker under the
caller's table before applying the policy, and if that re-check is hardcoded to the binary64
`checkAssign` it refuses `f32` itself (`dtypeNotAdmitted 2 .f32`, pinned below), so this perfectly
well-formed binary32 assignment would be blamed on the caller's signature table instead of on the
backend's reference64-only policy. Both outcomes reject; only one is true, and the standalone
entries' whole contract is that the supplied table is the caller's SEMANTIC AUTHORITY — an
`invalidSignatureContext` here is an accusation against the caller, not a capability statement.

Slice F32-JAX then ADMITTED this assignment (`jaxRealCarrier`): the guards after the two checker
guards below are re-pointed to require support, `orderedReference32` on the affine kernel, and a
refused einsum kernel; the located-refusal claim moves to the Boolean-destination binary32 fixture
that follows them. -/

def f32DestSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f32 }    -- slot 0 — the identity read's source
   , { shape := #[3], dtype := .f32 }    -- slot 1 — the donor's destination slot, now a spectator
   , { shape := #[3], dtype := .f32 } ]  -- slot 2 — the destination

def f32DestAssign : AssignPlan :=
  { idAssign with destinationSlot := 2, algebra := admittedAlgebraF32 }

-- The BINARY32 checker admits it, so the guards below test the JAX support policy and not a
-- malformed fixture.
#guard (match checkAssignF32 f32DestSigs f32DestAssign with
  | .ok _ => true
  | .error _ => false)

-- ... and the BINARY64 checker refuses it at the destination, which is precisely the wrong answer
-- the mode-selected re-check exists to avoid reporting. This is the value fixture 1's required
-- error must NOT be.
#guard (match checkAssign f32DestSigs f32DestAssign with
  | .error e => e == Located.here (PlanError.dtypeNotAdmitted 2 .f32)
  | .ok _ => false)

-- F32-JAX re-point: the binary32 assignment is now SUPPORTED by the policy (`jaxRealCarrier`
-- selects `(.f32, admittedAlgebraF32)` from the evidence's own storage kind) ...
#guard (match checkAssignF32 f32DestSigs f32DestAssign with
  | .error _ => false
  | .ok checked =>
      match checkJaxAssignSupport f32DestSigs (some 7) checked with
      | .ok _ => true
      | .error _ => false)

-- ... its affine-table kernel validates with the BINARY32 reference claim — not
-- `orderedReference64` (`candidateEvidenceLabel` keys off the evidence's storage kind) ...
#guard (match checkAssignF32 f32DestSigs f32DestAssign with
  | .error _ => false
  | .ok checked =>
      match validateAndConstructKernel f32DestSigs
          (.affineTable { semanticAssignment := checked, tables := #[#[idTable3]] }) with
      | .ok k => k.evidence == .orderedReference32
      | .error _ => false)

-- ... and its einsum kernel is REFUSED (`einsumStorageAdmitted`): `einsumOnly` stays binary64-only
-- because `jnp.einsum` is not bit-exact against the binary32 left fold. The operand row
-- `#[0, 0]`/`outputAxes #[0]` is exactly the identity read's correct einsum shape (the binary64
-- control below validates the same row over `idAssign`), so the storage kind is the only reason.
#guard (match checkAssignF32 f32DestSigs f32DestAssign with
  | .error _ => false
  | .ok checked =>
      match validateAndConstructKernel f32DestSigs
          (.einsum { semanticAssignment := checked, destination := 2
                   , operands := #[#[0, 0]], outputAxes := #[0] }) with
      | .error e => e == JaxKernelValidationError.invalidCandidate
      | .ok _ => false)

-- Binary64 control for the einsum refusal: the identical operand row over `idAssign` validates.
#guard (match checkAssign idSigs idAssign with
  | .error _ => false
  | .ok checked =>
      match validateAndConstructKernel idSigs
          (.einsum { semanticAssignment := checked, destination := 1
                   , operands := #[#[0, 0]], outputAxes := #[0] }) with
      | .ok k => k.evidence == .optimizationExperiment
      | .error _ => false)

/-! ### F32-JAX: the shape restrictions stay refused under the binary32 carrier

The original claim of fixture 1 — a refusal is the LOCATED policy error, never
`invalidSignatureContext` — moves onto a binary32 graph whose destination is Boolean (slot 2 retagged
`bool`, algebra `admittedAlgebraBool`, node index 7). The binary32 checker admits it; the policy
refuses it at the changed slot and node. A relaxation that accepted "any non-f64 dtype", or that
dropped the destination check for `.float32` evidence, would let this through. -/

def f32BoolDestSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f32 }, { shape := #[3], dtype := .f32 }
   , { shape := #[3], dtype := .bool } ]

def f32BoolDestAssign : AssignPlan :=
  { idAssign with destinationSlot := 2, algebra := admittedAlgebraBool }

#guard (match checkAssignF32 f32BoolDestSigs f32BoolDestAssign with
  | .error _ => false
  | .ok checked =>
      match checkJaxAssignSupport f32BoolDestSigs (some 7) checked with
      | .error e => e == JaxSupportError.destinationDType (some 7) 2 .bool
      | .ok _ => false)

-- Tropical binary32 max-plus over the same all-f32 table: refused as the located algebra, so
-- the policy compares against binary32 SUM-product (`admittedAlgebraF32`), not "any f32 algebra".
#guard (match checkAssignF32 f32DestSigs { f32DestAssign with algebra := admittedAlgebraF32Max } with
  | .error _ => false
  | .ok checked =>
      match checkJaxAssignSupport f32DestSigs (some 7) checked with
      | .error e => e == JaxSupportError.unsupportedAlgebra (some 7) admittedAlgebraF32Max
      | .ok _ => false)

-- A unary read under binary32: refused at its original term/factor locator.
#guard (match checkAssignF32 f32DestSigs
    { f32DestAssign with terms := #[{ f32DestAssign.terms[0]! with
        factors := #[.read { idRead with unary := some .exp }] }] } with
  | .error _ => false
  | .ok checked =>
      match checkJaxAssignSupport f32DestSigs (some 7) checked with
      | .error e => e == JaxSupportError.unaryFactor (some 7) 0 0
      | .ok _ => false)

/-! ### `checkJaxScanSupport` — the scan gate

Donors are `ScanTest`'s hand-built scans (one real f64 linear self-recurrence with a CONTEXTFUL step
assignment, one accepted Boolean scan). The verdict is `none` for accept, `some e` for a refusal. -/

def scanVerdict (sigs : Array TensorSignature) (raw : RawScanPlan) : Option JaxSupportError :=
  match checkScanPlan sigs raw with
  | .error _ => some (.scanMultiAxis 999)  -- sentinel: the donor itself must check (guarded below)
  | .ok c => match checkJaxScanSupport 5 c with
    | .ok _ => none
    | .error e => some e

def scanChecks (sigs : Array TensorSignature) (raw : RawScanPlan) : Bool :=
  match checkScanPlan sigs raw with | .ok _ => true | .error _ => false

open LeanNCD.Eval.Plan.ScanTest

-- Accept: the real linear scan. Its step assignment is contextful (`contextShape := #[2]`), which the
-- outer gate refuses as `contextualAssignment` — the scan gate admits it.
#guard scanChecks outerSigs linearScan
#guard scanVerdict outerSigs linearScan == none
#guard (match checkScanPlan outerSigs linearScan with
  | .ok c => match c.checkedStep.checkedNodes[0]? with
    | some (CheckedLocalEvidence.assign a) => (match checkJaxAssignSupport c.raw.stepBlock.tensorSigs (some 5) a with
        | .error e => e == .contextualAssignment (some 5) #[2]
        | .ok _ => false)
    | _ => false
  | .error _ => false)

-- Accept neighbour for the unary opt-in: a unary read inside the step block is admitted.
def linearScanUnary : RawScanPlan :=
  { linearScan with stepBlock := { stepBlock with steps := #[.assign
      { stepAssign with terms := #[{ termX with factors := #[.read { stepReadX with unary := some .exp }] }, termS] }] } }
#guard scanChecks outerSigs linearScanUnary
#guard scanVerdict outerSigs linearScanUnary == none

-- Refusal 1 (non-real state): a tropical max-plus scan. Clone `linearScan`; change ONLY the state's
-- `initValue` to `.negInf` and the step assignment's algebra to max-plus (the checker ties the two).
-- The accept neighbour is `linearScan` above. The state check precedes the assignment gate, so the
-- verdict is the state's locator, not `unsupportedAlgebra`.
def tropicalScan : RawScanPlan :=
  { linearScan with
    states := #[{ stateS with initValue := .negInf }]
    stepBlock := { stepBlock with steps := #[.assign { stepAssign with algebra := admittedAlgebraMax }] } }
#guard scanChecks outerSigs tropicalScan
#guard scanVerdict outerSigs tropicalScan == some (.scanNonRealState 5 0)

-- Refusal 3 (multi-axis): the gate's predicate `jaxScanSingleAxis` is pinned on the raw plan here:
-- the donor passes; the donor with ONLY `historyExtents := #[3, 3]` (or `#[]`) fails. The `throw`
-- wiring in `checkJaxScanSupport` is pinned on a real compiled two-axis scan in
-- `ScanJaxGateTest.lean` (`ScanCompileTest.coupledSched`); a hand-built checked two-axis plan is not
-- constructible from `ScanTest`'s donors, and `CheckedScanPlan` has a private constructor.
#guard jaxScanSingleAxis linearScan
#guard !jaxScanSingleAxis { linearScan with historyExtents := #[3, 3] }
#guard !jaxScanSingleAxis { linearScan with historyExtents := #[] }

-- Refusal 2 (assignment gate, BASE block): the accepted Boolean scan's base assignment writes a
-- Boolean slot, refused at the outer step index, slot 1 (the base block's own signature table).
#guard scanChecks outerSigsBool linearScanBool
#guard scanVerdict outerSigsBool linearScanBool == some (.destinationDType (some 5) 1 .bool)

/-! ### The `.booleanReach` render profile — scan gate (hand-built donors)

The compiled Boolean-reachability scan (the accept neighbour) is pinned in `ScanJaxGateTest.lean`. -/

def scanVerdictP (profile : JaxRenderProfile) (sigs : Array TensorSignature) (raw : RawScanPlan) :
    Option JaxSupportError :=
  match checkScanPlan sigs raw with
  | .error _ => some (.scanMultiAxis 999)  -- sentinel: the donor itself must check (guarded below)
  | .ok c => match checkJaxScanSupport 5 c profile with
    | .ok _ => none
    | .error e => some e

-- `linearScanBool` (above): a Boolean-destination scan whose step block reads the REAL `X` in a Boolean
-- statement. The new profile admits the Boolean destinations but refuses that real read (located at
-- term 0, factor 0 of the step block's assignment); `.realOnly`/`.maxPlus` refuse the base block's
-- Boolean destination first.
#guard scanVerdictP .booleanReach outerSigsBool linearScanBool == some (.sourceDType (some 5) 0 0 .f64)
#guard scanVerdictP .maxPlus outerSigsBool linearScanBool == some (.destinationDType (some 5) 1 .bool)
#guard scanVerdictP .realOnly outerSigsBool linearScanBool == some (.destinationDType (some 5) 1 .bool)

-- The tropical half of the superset: `tropicalScan` (`.negInf` state, max-plus step) and its
-- min-plus twin `minPlusScan` (`.posInf` state, min-plus step) are admitted by `.maxPlus` and
-- `.booleanReach`, refused by `.realOnly` at the state (`scanNonRealState`).
#guard scanVerdictP .maxPlus outerSigs tropicalScan == none
#guard scanVerdictP .booleanReach outerSigs tropicalScan == none
#guard scanVerdictP .realOnly outerSigs tropicalScan == some (.scanNonRealState 5 0)
def minPlusScan : RawScanPlan :=
  { tropicalScan with
    states := #[{ stateS with initValue := .posInf }]
    stepBlock := { stepBlock with steps := #[.assign { stepAssign with algebra := admittedAlgebraMin }] } }
#guard scanChecks outerSigs minPlusScan
#guard scanVerdictP .maxPlus outerSigs minPlusScan == none
#guard scanVerdictP .booleanReach outerSigs minPlusScan == none
#guard scanVerdictP .realOnly outerSigs minPlusScan == some (.scanNonRealState 5 0)

-- A Boolean state cannot start at `±∞`: the CHECKER refuses it (`stateInitNotAdmitted`), so no checked
-- Boolean scan with a non-zero `initValue` exists for the gate to see — which is why the gate carries no
-- Boolean-state clause of its own. Donor: `linearScanBool`; ONLY the state's `initValue` changes.
#guard scanChecks outerSigsBool linearScanBool
#guard !scanChecks outerSigsBool { linearScanBool with states := #[{ stateS with initValue := .negInf }] }
#guard !scanChecks outerSigsBool { linearScanBool with states := #[{ stateS with initValue := .posInf }] }
#guard (match checkScanPlan outerSigsBool { linearScanBool with states := #[{ stateS with initValue := .negInf }] } with
  | .error e => e == Located.mk [] (.stateInitNotAdmitted 0 .negInf .bool) | .ok _ => false)
#guard (match checkScanPlan outerSigsBool { linearScanBool with states := #[{ stateS with initValue := .posInf }] } with
  | .error e => e == Located.mk [] (.stateInitNotAdmitted 0 .posInf .bool) | .ok _ => false)

/-! ### The `.booleanReach` render profile — assignment gate

Every pin is an accept/refuse pair: the accept neighbour is the nearest legal program under
`.booleanReach`, and the refusal changes ONE thing. Donors: `idAssign`/`idRead` (the real identity
read), `boolDestAssign`/`boolDestSigs` (Boolean destination, REAL source: Fixture 1 above) and
`boolSourceSigs` (Boolean source, real destination: Fixture 2 above). The default profile
(`.realOnly`) pins earlier in this file are the unchanged control. The verdict is `none` for accept,
`some e` for the gate's located refusal; the sentinel `.scanMultiAxis 999` means the donor itself
failed its checker (and is guarded to check separately). -/

def profVerdict (profile : JaxRenderProfile) (f32 : Bool) (sigs : Array TensorSignature)
    (a : AssignPlan) : Option JaxSupportError :=
  match (if f32 then checkAssignF32 sigs a else checkAssign sigs a) with
  | .error _ => some (.scanMultiAxis 999)
  | .ok c => match checkJaxAssignSupport sigs (some 7) c (profile := profile) with
    | .ok _ => none
    | .error e => some e

def profChecks (f32 : Bool) (sigs : Array TensorSignature) (a : AssignPlan) : Bool :=
  match (if f32 then checkAssignF32 sigs a else checkAssign sigs a) with
  | .ok _ => true | .error _ => false

-- Pin 1 (Boolean destination + Boolean algebra; Boolean source). Slot 0 bool, slot 1 bool.
def boolBoolSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .bool }, { shape := #[3], dtype := .bool } ]
#guard profChecks false boolBoolSigs boolDestAssign
#guard profVerdict .booleanReach false boolBoolSigs boolDestAssign == none
#guard profVerdict .realOnly false boolBoolSigs boolDestAssign == some (.destinationDType (some 7) 1 .bool)
#guard profVerdict .maxPlus false boolBoolSigs boolDestAssign == some (.destinationDType (some 7) 1 .bool)

-- Pin 2 (the `Closed` shape: Boolean SOURCE under the real sum-product algebra, real destination).
-- Donor `idAssign` under `boolSourceSigs`: admitted by the new profile ONLY.
#guard profChecks false boolSourceSigs idAssign
#guard profVerdict .booleanReach false boolSourceSigs idAssign == none
#guard profVerdict .realOnly false boolSourceSigs idAssign == some (.sourceDType (some 7) 0 0 .bool)
#guard profVerdict .maxPlus false boolSourceSigs idAssign == some (.sourceDType (some 7) 0 0 .bool)

-- Pin 3 (the `Reach[i,k,h]·Edge[k,j]` shape: two Boolean reads conjoined under the Boolean algebra,
-- Boolean destination). Donor `boolDestAssign` with its term's factor list doubled.
def boolConjAssign : AssignPlan :=
  { boolDestAssign with terms := #[{ boolDestAssign.terms[0]! with
      factors := #[.read idRead, .read idRead] }] }
#guard profChecks false boolBoolSigs boolConjAssign
#guard profVerdict .booleanReach false boolBoolSigs boolConjAssign == none
#guard profVerdict .realOnly false boolBoolSigs boolConjAssign == some (.destinationDType (some 7) 1 .bool)
-- ... and ONE real source among the Boolean factors is refused (located at its own factor 1).
def boolConjRealSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .bool }, { shape := #[3], dtype := .bool }
   , { shape := #[3], dtype := .f64 } ]
def boolConjMixedAssign : AssignPlan :=
  { boolConjAssign with terms := #[{ boolConjAssign.terms[0]! with
      factors := #[.read idRead, .read { idRead with sourceSlot := 2 }] }] }
#guard profChecks false boolConjRealSigs boolConjMixedAssign
#guard profVerdict .booleanReach false boolConjRealSigs boolConjMixedAssign == some (.sourceDType (some 7) 0 1 .f64)

-- Pin 4 (the `realToBool` cast flag stays refused). Donor `boolDestAssign` over the REAL source
-- `boolDestSigs`, whose read gains `realToBool := true`: the checker admits it (S3b-ii D1) but the
-- cast needs a non-Boolean source, which the new profile refuses in a Boolean statement. The accept
-- neighbour is pin 1 (the same statement over a Boolean source and no flag).
def boolCastAssign : AssignPlan :=
  { boolDestAssign with terms := #[{ boolDestAssign.terms[0]! with
      factors := #[.read { idRead with realToBool := true }] }] }
#guard profChecks false boolDestSigs boolCastAssign
#guard profVerdict .booleanReach false boolDestSigs boolCastAssign == some (.sourceDType (some 7) 0 0 .f64)
#guard profVerdict .realOnly false boolDestSigs boolCastAssign == some (.destinationDType (some 7) 1 .bool)
#guard profVerdict .maxPlus false boolDestSigs boolCastAssign == some (.destinationDType (some 7) 1 .bool)

-- Pin 5 (a REAL source in a Boolean statement, no flag): donor `boolDestAssign` over `boolDestSigs`
-- (Fixture 1). Refused by the new profile at the source; the accept neighbour is pin 1.
#guard profChecks false boolDestSigs boolDestAssign
#guard profVerdict .booleanReach false boolDestSigs boolDestAssign == some (.sourceDType (some 7) 0 0 .f64)
#guard profVerdict .realOnly false boolDestSigs boolDestAssign == some (.destinationDType (some 7) 1 .bool)
-- A Boolean destination under a non-Boolean algebra never reaches the gate: the checker re-run
-- refuses it as `invalidSignatureContext`, under every profile.
#guard !profChecks false boolBoolSigs { boolDestAssign with algebra := admittedAlgebraMax }
#guard (match profVerdict .booleanReach false boolBoolSigs { boolDestAssign with algebra := admittedAlgebraMax } with
  | some (.scanMultiAxis 999) => true | _ => false)
-- The tropical half of the superset, in BOTH directions: a max-plus or min-plus statement, over a
-- real source or a Boolean source (a `boolToTropical` read, spellable in the DSL for either
-- direction), is admitted by `.maxPlus` AND `.booleanReach` and refused by `.realOnly` at the algebra.
#guard profChecks false boolSourceSigs { idAssign with algebra := admittedAlgebraMax }
#guard profVerdict .maxPlus false boolSourceSigs { idAssign with algebra := admittedAlgebraMax } == none
#guard profVerdict .booleanReach false boolSourceSigs { idAssign with algebra := admittedAlgebraMax } == none
#guard profVerdict .realOnly false boolSourceSigs { idAssign with algebra := admittedAlgebraMax }
  == some (.unsupportedAlgebra (some 7) admittedAlgebraMax)
#guard profVerdict .maxPlus false idSigs { idAssign with algebra := admittedAlgebraMin } == none
#guard profVerdict .booleanReach false idSigs { idAssign with algebra := admittedAlgebraMin } == none
#guard profVerdict .realOnly false idSigs { idAssign with algebra := admittedAlgebraMin }
  == some (.unsupportedAlgebra (some 7) admittedAlgebraMin)
#guard profChecks false boolSourceSigs { idAssign with algebra := admittedAlgebraMin }
#guard profVerdict .maxPlus false boolSourceSigs { idAssign with algebra := admittedAlgebraMin } == none
#guard profVerdict .booleanReach false boolSourceSigs { idAssign with algebra := admittedAlgebraMin } == none
#guard profVerdict .realOnly false boolSourceSigs { idAssign with algebra := admittedAlgebraMin }
  == some (.unsupportedAlgebra (some 7) admittedAlgebraMin)
-- Binary32 min-plus: the profile compares against `admittedAlgebraF32Min` (`TropicalDir.algebra .min .float32`),
-- over a real source here and over a Boolean source in Pin 7 below.
#guard profChecks true f32DestSigs { f32DestAssign with algebra := admittedAlgebraF32Min }
#guard profVerdict .maxPlus true f32DestSigs { f32DestAssign with algebra := admittedAlgebraF32Min } == none
#guard profVerdict .realOnly true f32DestSigs { f32DestAssign with algebra := admittedAlgebraF32Min }
  == some (.unsupportedAlgebra (some 7) admittedAlgebraF32Min)
-- A real source under real sum-product keeps being admitted by every profile (the unchanged control).
#guard profVerdict .realOnly false idSigs idAssign == none
#guard profVerdict .maxPlus false idSigs idAssign == none
#guard profVerdict .booleanReach false idSigs idAssign == none

-- Pin 7 (binary32 retag). Boolean constants are the SAME `admittedAlgebraBool` in a binary32 graph;
-- the real algebra of the `Closed` shape is `admittedAlgebraF32` and its real dtype `.f32`.
def boolSourceSigs32 : Array TensorSignature :=
  #[ { shape := #[3], dtype := .bool }, { shape := #[3], dtype := .f32 } ]
def boolDestSigs32 : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f32 }, { shape := #[3], dtype := .bool } ]
def closedAssign32 : AssignPlan := { idAssign with algebra := admittedAlgebraF32 }
#guard profChecks true boolBoolSigs boolDestAssign
#guard profVerdict .booleanReach true boolBoolSigs boolDestAssign == none
#guard profVerdict .realOnly true boolBoolSigs boolDestAssign == some (.destinationDType (some 7) 1 .bool)
#guard profVerdict .maxPlus true boolBoolSigs boolDestAssign == some (.destinationDType (some 7) 1 .bool)
#guard profChecks true boolSourceSigs32 closedAssign32
#guard profVerdict .booleanReach true boolSourceSigs32 closedAssign32 == none
#guard profVerdict .realOnly true boolSourceSigs32 closedAssign32 == some (.sourceDType (some 7) 0 0 .bool)
#guard profVerdict .maxPlus true boolSourceSigs32 closedAssign32 == some (.sourceDType (some 7) 0 0 .bool)
-- The same Boolean source read by a binary32 MIN-plus statement is admitted (`boolToTropical`).
#guard profChecks true boolSourceSigs32 { closedAssign32 with algebra := admittedAlgebraF32Min }
#guard profVerdict .maxPlus true boolSourceSigs32 { closedAssign32 with algebra := admittedAlgebraF32Min }
  == none
-- A binary32 real source in a Boolean statement is refused; an f64 source in the binary32 graph is a
-- checker-level mismatch (never the gate's), and the binary64 sum-product algebra is not the binary32 one.
#guard profVerdict .booleanReach true boolDestSigs32 boolDestAssign == some (.sourceDType (some 7) 0 0 .f32)
#guard !profChecks true boolDestSigs boolDestAssign
#guard profVerdict .booleanReach true boolSourceSigs32 { closedAssign32 with algebra := admittedAlgebra }
  == some (.scanMultiAxis 999)

-- Pin 8 (`TropicalDir.all` exhaustiveness). The compiler checks every `match` on `TropicalDir` but not the
-- list literal `TropicalDir.all`, which the gate (`admitsStateInit`) scans: a direction missing from it would
-- silently have its scan init refused. `tropicalDirListed` is wildcard-free, so a new constructor breaks THIS
-- build until it gets an arm here (and a `#guard` below); the guard then checks the constructor is in `all`.
def tropicalDirListed : TropicalDir → Bool
  | .max => TropicalDir.all.contains .max
  | .min => TropicalDir.all.contains .min
#guard tropicalDirListed .max
#guard tropicalDirListed .min

/-! ### Boolean-destination scatter (Slice B2)

`checkJaxScatterSupport` no longer has a closing destination check: the shared policy decides the destination,
so a Boolean destination reading Boolean sources under the Boolean algebra is ADMITTED under `.booleanReach`
(reused: `scatterGate`, `boolSrcScatter`, `gateAccepts`, `boolBoolSigs`; the all-Boolean plan is the one the
`.realOnly`/`.maxPlus` refusal above uses). Every other profile still refuses it, and a real source into a
Boolean destination is still refused as `sourceDType` (a `realToBool` read has no JAX form; pinned above). -/

#guard gateAccepts (scatterGate boolBoolSigs (boolSrcScatter admittedAlgebraBool false) .booleanReach)

/-! ### Location contract: the same refusal through both doors

One candidate (`boolDestAssign` under `boolDestSigs`, refused for its Boolean destination) is judged twice. The
standalone door `validateAndConstructKernel` sees a candidate with no graph, so its refusal names no node
(`none`); the plan-level gate `checkJaxAssignSupport` is handed the real step index and its refusal carries
exactly that index (3: neither 0 nor the 7 used elsewhere, so a substituted constant or a defaulted 0 fails). -/

#guard rejectedBy (.unsupported (.destinationDType none 1 .bool))
  (affineOutcome boolDestSigs boolDestAssign #[#[idTable3]])

#guard (match checkAssign boolDestSigs boolDestAssign with
  | .error _ => false
  | .ok checked =>
      match checkJaxAssignSupport boolDestSigs (some 3) checked with
      | .error e => e == JaxSupportError.destinationDType (some 3) 1 .bool
      | .ok _ => false)

/-! ### An einsum candidate whose term lacks an output axis

`Y[q, k] := a[q]` has output position 1 (`k`) on no operand. `jnp.einsum` cannot name such a label, but
the emitter einsums over the labels the term covers and broadcasts the result to the term's output
shape, so the validator must certify the candidate (it accepts exactly what `lowerAssign` renders;
the emitter half is in `jax_emit/EvalPlanCodegenTest.lean`). `outputAxes` stays the term's FULL
`outputPos`, broadcast positions included. An uncovered REDUCTION position is still refused. -/

def bcSigs : Array TensorSignature :=
  #[ { shape := #[2], dtype := .f64 }, { shape := #[2, 2], dtype := .f64 } ]

def bcRead : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1, 0]], bias := #[0] }
  , sourceShape := #[2], oobPolicy := .zeroPad }

def bcAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[2, 2]
  , terms := #[{ iterationShape := #[2, 2], contextPos := #[], outputPos := #[0, 1]
               , reductionPos := #[], factors := #[.read bcRead] }]
  , algebra := admittedAlgebra }

#guard (match checkAssign bcSigs bcAssign with | .ok _ => true | .error _ => false)
#guard (match einsumOutcome bcSigs bcAssign #[#[0, 0]] #[0, 1] with | .ok none => true | _ => false)

-- `outputAxes` must still be exactly `outputPos`: the transposed and the broadcast-dropping arrays are refused.
#guard rejectedBy .invalidCandidate (einsumOutcome bcSigs bcAssign #[#[0, 0]] #[1, 0])
#guard rejectedBy .invalidCandidate (einsumOutcome bcSigs bcAssign #[#[0, 0]] #[0])

/-- Uncovered output AND uncovered reduction in one term (clone `bcAssign`: a rank-0 read, output `[0]`,
    reduction `[1]`): the reduction cannot be rendered, so the candidate is refused. -/
def bcRedSigs : Array TensorSignature :=
  #[ { shape := #[], dtype := .f64 }, { shape := #[2], dtype := .f64 } ]

def bcRedAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[2]
  , terms := #[{ iterationShape := #[2, 2], contextPos := #[], outputPos := #[0]
               , reductionPos := #[1], factors := #[.read scalarRead] }]
  , algebra := admittedAlgebra }

#guard (match checkAssign bcRedSigs bcRedAssign with | .ok _ => true | .error _ => false)
#guard rejectedBy .invalidCandidate (einsumOutcome bcRedSigs bcRedAssign #[#[0]] #[0])

/-- Uncovered output plus a zero-pad extent mismatch (clone `bcAssign`: `a` read at position 1, extent 2
    against an iteration extent of 3): refused for the extents; the extent-3 sibling is certified. -/
def bcPadSigs (srcExtent : Nat) : Array TensorSignature :=
  #[ { shape := #[srcExtent], dtype := .f64 }, { shape := #[2, 3], dtype := .f64 } ]

def bcPadAssign (srcExtent : Nat) : AssignPlan :=
  { bcAssign with
    outputShape := #[2, 3]
    terms := #[{ iterationShape := #[2, 3], contextPos := #[], outputPos := #[0, 1]
               , reductionPos := #[]
               , factors := #[.read { bcRead with map := { coeffs := #[#[0, 1]], bias := #[0] }
                                                , sourceShape := #[srcExtent] }] }] }

#guard rejectedBy .invalidCandidate (einsumOutcome (bcPadSigs 2) (bcPadAssign 2) #[#[0, 1]] #[0, 1])
#guard (match einsumOutcome (bcPadSigs 3) (bcPadAssign 3) #[#[0, 1]] #[0, 1] with
  | .ok none => true | _ => false)

/-- The verdict both sides call. A term whose every position is read is `complete`; one missing only
    output positions is `broadcast`, listing them in `outputPos` order (not position order); one with an
    uncovered non-output position is `uncoveredReduction`, naming the first such position even when an
    uncovered output position comes earlier. -/
def bcTerm : TermPlan := bcAssign.terms[0]!

#guard einsumTermCoverage coveredAssign.terms[0]! == .complete
#guard einsumTermCoverage bcTerm == .broadcast #[1]
#guard einsumTermCoverage uncoveredAssign.terms[0]! == .uncoveredReduction 1
#guard einsumTermCoverage bcRedAssign.terms[0]! == .uncoveredReduction 1
-- `outputPos = #[2, 0, 1]` with only position 1 read: positions 2 then 0 are broadcast, in that order.
#guard einsumTermCoverage
    { bcTerm with iterationShape := #[2, 2, 2], outputPos := #[2, 0, 1]
                  factors := #[.read { bcRead with map := { coeffs := #[#[0, 1, 0]], bias := #[0] } }] }
  == .broadcast #[2, 0]
-- a term with no factor covers nothing: every output position is broadcast (the emitter's `emptyTerm`
-- refusal is a separate, earlier check).
#guard einsumTermCoverage { bcTerm with factors := #[] } == .broadcast #[0, 1]

end LeanNCD.Eval.Plan.ExecutableTest
