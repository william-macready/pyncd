import Batteries.Tactic.OpenPrivate
import EvalPlanCodegen
import JaxFixtures

/-!
# JAX generator tests

The `#guard`s that pin `EvalPlanCodegen` (candidate routing, the support gates, the located
rejections, scatter / pointwise / axiswise / scan / Boolean-reach rendering). They were embedded in
the generator before refactor-program B7. This module lives in the non-default `JaxEmit`
library, so the guards run only under `lake build JaxEmit` (the full gate).
-/

namespace JaxBridge

open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan Std

/-! ## Candidate routing tests (Thread 5, Task 5)

Exercises the real (non-`sorry`) lowering + validation functions of `EvalPlanCodegen` against a minimal
identity-copy fixture (`Y[i] := X[i]`, `JaxFixtures.idAssign`), built the same way `test/Eval/Plan/KernelDenseTest.lean`
builds its own. This file lives in the non-default `JaxEmit` library, so these `#guard`s only
run under `lake build JaxEmit`, not the default `lake build` — mirroring
`Eval.Plan.ExecutableTest`'s own hand-built fixtures (which cannot reach these functions, since that
default-build test module deliberately does not import this experimental library).
-/


def idRaw : RawEvalPlan :=
  { tensorSigs := idSigs, inputSlots := #[0]
  , steps := #[PlanStep.local (.assign idAssign)] }

/-- `loweringToAffineTableCandidate` on the identity fixture produces a candidate
    `validateAndConstructKernel` accepts. -/
def testAffineLoweringValid : Bool :=
  match checkAssign idSigs idAssign with
  | .error _ => false
  | .ok checked =>
      match loweringToAffineTableCandidate idSigs 0 checked with
      | .error _ => false
      | .ok candidate =>
        match validateAndConstructKernel idSigs (.affineTable candidate) with
        | .ok _ => true
        | .error _ => false

#guard testAffineLoweringValid

/-- `lowerCheckPlanToCandidate` on a minimal real `PreparedPlan` produces a candidate
    `validateAndConstructExecutable` accepts. -/
def testLowerCheckPlanToCandidateValid : Bool :=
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
      match lowerCheckPlanToCandidate prepared with
      | .error _ => false
      | .ok candidate =>
        match validateAndConstructExecutable candidate with
        | .ok _ => true
        | .error _ => false

#guard testLowerCheckPlanToCandidateValid

/-! ### Prepared-binding and concrete-input boundary coverage -/

def idPreparedWith (materializedNames : Array SlotBinding) : Option PreparedPlan :=
  match checkPlan idRaw, checkBindings #[0] #[{ name := "x", slot := 0 }] with
  | .ok plan, .ok requiredInputs =>
      (PreparedPlan.ofParts plan { requiredInputs, materializedNames } []).toOption
  | _, _ => none

/-- The located refusal `PreparedPlan.ofParts` gives a plan whose materialized bindings are
    `materialized`: `none` when the fixture's own plumbing fails or the bindings are accepted. -/
def refusedBindings (raw : RawEvalPlan) (inputs materialized : Array SlotBinding) :
    Option PreparedBindingsError :=
  match checkPlan raw, checkBindings raw.inputSlots inputs with
  | .ok c, .ok requiredInputs =>
      match PreparedPlan.ofParts c { requiredInputs, materializedNames := materialized } [] with
      | .error e => some e
      | .ok _ => none
  | _, _ => none

-- A missing publication never reaches a door: no `PreparedPlan` carrying one can be built, so the
-- refusal that `generateForward`, `renderAffinePlanNamed` and `lowerCheckPlanToCandidate` each used
-- to report is now the construction's (D5).
#guard refusedBindings idRaw #[{ name := "x", slot := 0 }] #[] ==
  some (.publicationSlots #[1] #[])

def validIdFixtureInputs : HashMap String DenseTensor :=
  HashMap.ofList [("x", { shape := [3], data := #[1.0, 2.0, 3.0] })]

def sameSizeWrongShapeInputs : HashMap String DenseTensor :=
  HashMap.ofList [("x", { shape := [1, 3], data := #[1.0, 2.0, 3.0] })]

def undersizedIdFixtureInputs : HashMap String DenseTensor :=
  HashMap.ofList [("x", { shape := [3], data := #[1.0, 2.0] })]

def oversizedIdFixtureInputs : HashMap String DenseTensor :=
  HashMap.ofList [("x", { shape := [3], data := #[1.0, 2.0, 3.0, 4.0] })]

-- Shape validation is exact, not merely an element-count check.
#guard (match idPreparedWith #[{ name := "y", slot := 1 }] with
  | some p =>
      match renderInputConstants p sameSizeWrongShapeInputs with
      | .error e => e == .fixtureShapeMismatch "x" 0 #[3] [1, 3]
      | .ok _ => false
  | none => false)

-- Both sides of the flat-storage-size invariant are distinguished from shape mismatch.
#guard (match idPreparedWith #[{ name := "y", slot := 1 }] with
  | some p =>
      (match renderInputConstants p undersizedIdFixtureInputs with
       | .error e => e == .fixtureStorageMismatch "x" 0 [3] 2
       | .ok _ => false) &&
      (match renderInputConstants p oversizedIdFixtureInputs with
       | .error e => e == .fixtureStorageMismatch "x" 0 [3] 4
       | .ok _ => false)
  | none => false)

-- A shape- and storage-conforming sibling still renders both constant tables.
#guard (match idPreparedWith #[{ name := "y", slot := 1 }] with
  | some p =>
      match renderInputConstants p validIdFixtureInputs with
      | .ok rendered =>
          rendered.contains "INPUT_SHAPES" && rendered.contains "INPUT_BITS"
      | .error _ => false
  | none => false)

/-! ### Located unsupported-step rejections (Slice 5, Task 5.0)

Three fixtures, each a checked `[assign@0, <unsupported>@1]` graph: a valid identity assignment at
step index 0 and a `.pointwise`/`.axiswise`/`.scan` step at index 1. `lowerCheckPlanToCandidate`
must route the assignment through the affine path, then reject the unsupported step with the one
located `unsupportedStep` error carrying index `1` (NOT `0` — the valid assignment ahead of it is
what makes the required location non-tautological). A `.pointwise`/`.axiswise`/`.scan` step cannot
be a repackaged assignment: each carries its own `RawPointwisePlan`/`RawAxiswisePlan`/`RawScanPlan`
payload, built minimal-but-`checkPlan`-valid here (the scan geometry mirrors
`test/Eval/Plan/ScanTest.lean`'s `linearScan`, which that suite proves `checkScanPlan` admits). -/

def rejectSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 } ]

-- `[assign Y[i]:=X[i] @0, pointwise relu(X)->slot2 @1]`.
def pointwiseStep : RawPointwisePlan :=
  { sourceSlot := 1, destinationSlot := 2, shape := #[3], fn := .relu }

def pointwiseRejectRaw : RawEvalPlan :=
  { tensorSigs := rejectSigs, inputSlots := #[0]
  , steps := #[PlanStep.local (.assign idAssign), PlanStep.local (.pointwise pointwiseStep)] }

-- `[assign Y[i]:=X[i] @0, axiswise softmax(X, axis 0)->slot2 @1]`.
def axiswiseStep : RawAxiswisePlan :=
  { sourceSlot := 1, destinationSlot := 2, shape := #[3], axisPos := 0, fn := .softmax }

def axiswiseRejectRaw : RawEvalPlan :=
  { tensorSigs := rejectSigs, inputSlots := #[0]
  , steps := #[PlanStep.local (.assign idAssign), PlanStep.local (.axiswise axiswiseStep)] }

/-! A minimal linear self-recurrence scan, geometry copied verbatim from `ScanTest.linearScan`:
outer slots `0 = S0` (scalar), `1 = X` (`[3]`), `2 = S` (`[3]`). Base `S[iterAt l 0] := S0`; step
`S[iterNext l] := S[l] + X[l]`. -/

def scanState : StateSlot :=
  { destSlot := 2, advancingDims := #[0], materialization := .completeHistory }

def scanBaseBlock : RawPlanBlock :=
  { contextShape := #[], tensorSigs := #[{ shape := #[], dtype := .f64 }]
  , inputs := #[0], steps := #[], outputs := #[0] }

def scanBaseCapture : BlockCapture := { inputSlot := 0, source := .external 0 }

def scanBaseWrite : StateWriteMap :=
  { outputSlot := 0, stateIndex := 0, map := { coeffs := #[#[]], bias := #[0] } }

def scanStepReadX : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }, sourceShape := #[3], oobPolicy := .zeroPad }

def scanStepReadS : ReadPlan :=
  { sourceSlot := 1, map := { coeffs := #[#[1]], bias := #[0] }, sourceShape := #[3], oobPolicy := .zeroPad }

def scanTermX : TermPlan :=
  { iterationShape := #[2], contextPos := #[0], outputPos := #[], reductionPos := #[], factors := #[.read scanStepReadX] }

def scanTermS : TermPlan :=
  { iterationShape := #[2], contextPos := #[0], outputPos := #[], reductionPos := #[], factors := #[.read scanStepReadS] }

def scanStepAssign : AssignPlan :=
  { contextShape := #[2], destinationSlot := 2, outputShape := #[], terms := #[scanTermX, scanTermS]
  , algebra := admittedAlgebra }

def scanStepBlock : RawPlanBlock :=
  { contextShape := #[2]
  , tensorSigs := #[{ shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 }, { shape := #[], dtype := .f64 }]
  , inputs := #[0, 1], steps := #[.assign scanStepAssign], outputs := #[2] }

def scanStepCaptureX : BlockCapture := { inputSlot := 0, source := .external 1 }
def scanStepCaptureS : BlockCapture := { inputSlot := 1, source := .state 0 }

def scanStepWrite : StateWriteMap :=
  { outputSlot := 2, stateIndex := 0, map := { coeffs := #[#[1]], bias := #[1] } }

def scanPlanStep : RawScanPlan :=
  { states := #[scanState]
  , baseBlock := scanBaseBlock, baseCaptures := #[scanBaseCapture], baseWrites := #[scanBaseWrite]
  , stepBlock := scanStepBlock, stepCaptures := #[scanStepCaptureX, scanStepCaptureS], stepWrites := #[scanStepWrite]
  , historyExtents := #[3]
  , iterationOrder := .axisZeroFastest, boundaryPolicy := .zeroThenBaseOverlay
  , snapshotPolicy := .immutablePreStep }

-- Outer slots `0 = S0`, `1 = X`, `2 = S` (scan dest), plus `3 = Y` (the step-0 assign's dest).
def scanRejectSigs : Array TensorSignature :=
  #[ { shape := #[], dtype := .f64 }, { shape := #[3], dtype := .f64 }
   , { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 } ]

-- `Y[i] := X[i]` reading input slot 1 into a fresh slot 3, so the scan (step 1) is not step 0.
def scanAssignRead : ReadPlan :=
  { sourceSlot := 1, map := { coeffs := #[#[1]], bias := #[0] }, sourceShape := #[3], oobPolicy := .zeroPad }

def scanAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 3, outputShape := #[3]
  , terms := #[{ iterationShape := #[3], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read scanAssignRead] }]
  , algebra := admittedAlgebra }

def scanRejectRaw : RawEvalPlan :=
  { tensorSigs := scanRejectSigs, inputSlots := #[0, 1]
  , steps := #[PlanStep.local (.assign scanAssign), PlanStep.scan scanPlanStep] }

/-- Shared assertion: `checkPlan`-accept, `PreparedPlan`-wrap with the given input bindings, then
    `lowerCheckPlanToCandidate` must reject with `unsupportedStep 1`. -/
def rejectsLocatedAt1 (raw : RawEvalPlan) (inputBindings : Array SlotBinding)
    (materializedSlots : Array TensorSlot) : Bool :=
  match checkPlan raw with
  | .error _ => false
  | .ok checkedPlan =>
    match checkBindings raw.inputSlots inputBindings with
    | .error _ => false
    | .ok requiredInputs =>
      match PreparedPlan.ofParts checkedPlan
          { requiredInputs
          , materializedNames := materializedSlots.map (fun slot => { name := "out", slot }) } [] with
      | .error _ => false
      | .ok prepared =>
      match lowerCheckPlanToCandidate prepared with
      | .error (.unsupportedStep idx) => idx == 1
      | _ => false

/-- A `.pointwise` step at index 1 is rejected with the located error carrying index `1`. -/
def testPointwiseStepRejectedLocated : Bool :=
  rejectsLocatedAt1 pointwiseRejectRaw #[{ name := "x", slot := 0 }] #[2]

#guard testPointwiseStepRejectedLocated

/-- A `.axiswise` step at index 1 is rejected with the located error carrying index `1`. -/
def testAxiswiseStepRejectedLocated : Bool :=
  rejectsLocatedAt1 axiswiseRejectRaw #[{ name := "x", slot := 0 }] #[2]

#guard testAxiswiseStepRejectedLocated

/-! Slice 5.3: a MASKED `.axiswise` step (`RawAxiswisePlan.mask` present) is routed to the SAME
generic located `unsupportedStep` error before any Python emission — the complete-step JAX support
check never special-cases the mask into an emittable path. `maskInclude` is a width-1 always-true
positional mask over the `#[3]`-shaped step, so `checkPlan` admits the step; JAX still rejects it.
A mask with `maskContextRank > 0` (a step mask reading the live scan coordinate) renders only inside a
scan step block, with a stacked include table (`buildAxiswiseInclude`); elsewhere it is refused with
`axiswiseContextMask`. -/

def maskInclude : PosBoolExpr :=
  .rel .eq (.affine ⟨#[0], 0⟩) (.affine ⟨#[0], 0⟩)

-- `[assign Y[i]:=X[i] @0, axiswise softmax(where 0=0)(X, axis 0)->slot2 @1]`.
def maskedAxiswiseStep : RawAxiswisePlan :=
  { sourceSlot := 1, destinationSlot := 2, shape := #[3], axisPos := 0, fn := .softmax
  , mask := some maskInclude }

def maskedAxiswiseRejectRaw : RawEvalPlan :=
  { tensorSigs := rejectSigs, inputSlots := #[0]
  , steps := #[PlanStep.local (.assign idAssign), PlanStep.local (.axiswise maskedAxiswiseStep)] }

/-- A MASKED `.axiswise` step at index 1 is rejected with the same located error carrying index `1` —
    masking does not create a new emittable JAX path. -/
def testMaskedAxiswiseStepRejectedLocated : Bool :=
  rejectsLocatedAt1 maskedAxiswiseRejectRaw #[{ name := "x", slot := 0 }] #[2]

#guard testMaskedAxiswiseStepRejectedLocated

/-- A `.scan` step at index 1 is rejected with the located error carrying index `1`. -/
def testScanStepRejectedLocated : Bool :=
  rejectsLocatedAt1 scanRejectRaw #[{ name := "s0", slot := 0 }, { name := "x", slot := 1 }] #[3, 2]

#guard testScanStepRejectedLocated

/-! ### Slice 5.4 — Iverson factor JAX rejection gate (`idRaw` family)

The predicate/mask parity thread admits a source Iverson factor into the checked plan (Task 5.2), but
this JAX backend lowers an Iverson predicate to a static include table in every affine-reference node (real,
tropical, Boolean: the Iverson lift; see the "Boolean-reach emitter pins" section below). Under `einsumOnly`
and in the candidate conversions a term carrying an Iverson predicate has no JAX lowering and is rejected with the located `JaxCodegenError.iversonFactor`
established in Task 5.1; this section pins the refusal that remains and the flipped affine-reference acceptance (the real-signature
`idSigs` fixture). The fixture inserts an Iverson at factor index 1 of the identity assignment's
single term (`Y[i] := X[i] · [predicate]`, the `idRaw` family), so `checkPlan` admits it (the
predicate leaf has width 1 == the term's `iterationShape.size`) but both JAX lowering entry points —
the einsum body (`generateNamed .einsumOnly` → `lowerTerm`) rejects it with `.iversonFactor 0 0 1`; the affine-reference static data
(`generateNamed .affineReference` → `lowerAffineTerm`) accepts it. Rejected locations:
(node 0, term 0, all-factor index 1, NOT the filtered-read index 0). -/


def idIversonRaw : RawEvalPlan :=
  { tensorSigs := idSigs, inputSlots := #[0]
  , steps := #[PlanStep.local (.assign idIversonAssign)] }

/-- `checkPlan` admits the Iverson-bearing plan (predicate leaf width 1 == `iterationShape.size`). -/
def testIversonPlanChecks : Bool :=
  match checkPlan idIversonRaw with | .ok _ => true | .error _ => false

#guard testIversonPlanChecks

/-- Wrap `idIversonRaw` into a real `PreparedPlan` (via `checkPlan` + `checkBindings`), then generate
    under `mode`; success is a rejection with the located `iversonFactor 0 0 1`. -/
def iversonRejectedUnder (mode : LoweringMode) : Bool :=
  match checkPlan idIversonRaw with
  | .error _ => false
  | .ok checkedPlan =>
    match checkBindings idIversonRaw.inputSlots #[{ name := "x", slot := 0 }] with
    | .error _ => false
    | .ok requiredInputs =>
      match PreparedPlan.ofParts checkedPlan
          { requiredInputs, materializedNames := #[{ name := "y", slot := 1 }] } [] with
      | .error _ => false
      | .ok prepared =>
      match generateNamed mode prepared with
      | .error (.iversonFactor n t f) => n == 0 && t == 0 && f == 1
      | _ => false

/-- The einsum lowering body rejects the Iverson factor with its located `iversonFactor 0 0 1`. -/
def testIversonEinsumRejectedLocated : Bool := iversonRejectedUnder .einsumOnly

#guard testIversonEinsumRejectedLocated

/-- The affine-reference static-plan lowering ACCEPTS the same real-algebra factor (the JAX Iverson lift): the
    module carries the factor's static include table, once. -/
def testIversonAffineAccepted : Bool :=
  match checkPlan idIversonRaw with
  | .error _ => false
  | .ok checkedPlan =>
    match checkBindings idIversonRaw.inputSlots #[{ name := "x", slot := 0 }] with
    | .error _ => false
    | .ok requiredInputs =>
      match PreparedPlan.ofParts checkedPlan
          { requiredInputs, materializedNames := #[{ name := "y", slot := 1 }] } [] with
      | .error _ => false
      | .ok prepared =>
      match generateNamed .affineReference prepared with
      | .ok s => (s.splitOn "{\"tag\": \"iverson\", \"include\": [1, 1, 1]}").length == 2
      | .error _ => false

#guard testIversonAffineAccepted

/-! ### Task 4.5 — the JAX support gate across every public renderer, lowerer, and conversion

Every fixture here is ADMITTED by the checked backend and rejected only by this experimental
backend. `ExecutableTest` covers the same policy at the validator/executable boundary; what is
exercised here and NOT there is the emission surface: both rendering modes, both plan renderers,
`buildAssignFixture`, the candidate conversion, and the located OUTER STEP INDEX that only a
plan-level walk can produce. -/

/-- Rejected with exactly `expected` (the value is irrelevant; only rejection and its locator are). -/
private def rejectedWith {α : Type} (expected : JaxCodegenError) : Except JaxCodegenError α → Bool
  | .error e => e == expected
  | .ok _ => false

/-- Rendered (the value is irrelevant; only acceptance is). -/
private def accepted {α : Type} : Except JaxCodegenError α → Bool
  | .ok _ => true
  | .error _ => false

private def preparedOf (raw : RawEvalPlan) (inputs materialized : Array SlotBinding) :
    Option PreparedPlan :=
  match checkPlan raw with
  | .error _ => none
  | .ok checkedPlan =>
    match checkBindings raw.inputSlots inputs with
    | .error _ => none
    | .ok requiredInputs =>
        (PreparedPlan.ofParts checkedPlan { requiredInputs, materializedNames := materialized } []).toOption

/-! #### Fixture 2 — only the SOURCE signature is Boolean (`bool` slot 0 feeding the real slot 1).
The checked plan accepts it; the einsum and candidate entry points must reject it with the same
located `.unsupportedSourceDType 0 0 0 .bool` (or, at the plan level, that error at the real step
index). The affine-reference renderers now ACCEPT it (the `Closed`-shaped node: a real sum-product
destination reading a Boolean source, admitted by `.booleanReach` only); the default-profile
`checkJaxAssignSupport` keeps refusing it (`ExecutableTest`). -/

def boolSourceSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .bool }, { shape := #[3], dtype := .f64 } ]

def boolSourceRaw : RawEvalPlan :=
  { tensorSigs := boolSourceSigs, inputSlots := #[0], steps := #[PlanStep.local (.assign idAssign)] }

def boolSourceStore : Array DenseTensor :=
  #[ { shape := [3], data := #[1.0, 0.0, 1.0] }, { shape := [3], data := #[0.0, 0.0, 0.0] } ]

def boolSourcePrepared? : Option PreparedPlan :=
  preparedOf boolSourceRaw #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }]

#guard boolSourcePrepared?.isSome

-- The checked backend admits the Boolean source (Task 4.2: the DESTINATION selects the algebra).
#guard (match checkPlan boolSourceRaw with | .ok _ => true | .error _ => false)

private def boolSourceError : JaxCodegenError := .unsupportedSourceDType (some 0) 0 0 .bool

-- Standalone entries, each taking the complete table explicitly.
#guard (match checkAssign boolSourceSigs idAssign with
  | .error _ => false
  | .ok checked =>
      rejectedWith boolSourceError (lowerAssign boolSourceSigs 0 checked) &&
      accepted (renderAffineAssign boolSourceSigs checked) &&
      rejectedWith boolSourceError (loweringToAffineTableCandidate boolSourceSigs 0 checked))

-- Plan-level entries, each DERIVING the table from the checked/prepared plan — none of them can be
-- handed a parallel all-real table by a caller.
#guard (match checkPlan boolSourceRaw, boolSourcePrepared? with
  | .ok checkedPlan, some prepared =>
      rejectedWith boolSourceError (lowerPlan checkedPlan) &&
      accepted (renderAffinePlanPositional checkedPlan) &&
      accepted (renderAffinePlanNamed prepared) &&
      rejectedWith boolSourceError (generateForward prepared) &&
      rejectedWith boolSourceError (generateNamed .einsumOnly prepared) &&
      accepted (generateNamed .affineReference prepared) &&
      rejectedWith boolSourceError (lowerCheckPlanToCandidate prepared)
  | _, _ => false)

-- `buildAssignFixture` is `IO`, so its guard is an `#eval` that throws on the wrong outcome: the
-- fixture builder now builds the Closed-shaped fixture (a Boolean source under a real sum-product
-- destination renders under `.booleanReach`).
#eval show IO Unit from do
  let outcome ← try
      let _ ← buildAssignFixture "boolSource" boolSourceSigs idAssign boolSourceStore
      pure "accepted"
    catch e => pure (toString e)
  unless outcome == "accepted" do
    throw (IO.userError s!"buildAssignFixture did not build the Closed-shaped Boolean source: {outcome}")

/-! #### Fixture 4 (rendering half) — an inline unary read is a located rejection in `einsumOnly` and on
the evidence path; `affineReference` rendering alone admits it. -/

def unaryRead : ReadPlan := { idRead with unary := some .exp }

def unaryAssign : AssignPlan :=
  { idAssign with terms := #[{ idAssign.terms[0]! with factors := #[.read unaryRead] }] }

def unaryRaw : RawEvalPlan :=
  { tensorSigs := idSigs, inputSlots := #[0], steps := #[PlanStep.local (.assign unaryAssign)] }

def unaryPrepared? : Option PreparedPlan :=
  preparedOf unaryRaw #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }]

#guard (match checkPlan unaryRaw with | .ok _ => true | .error _ => false)

#guard (match unaryPrepared? with
  | some prepared =>
      rejectedWith (.unaryFactor (some 0) 0 0) (generateNamed .einsumOnly prepared) &&
      (match generateNamed .affineReference prepared with
        | .ok text => (text.splitOn "\"unary\": \"exp\"").length == 2
        | .error _ => false)
  | none => false)

-- Accept-neighbour: the same plan WITHOUT `unary` still renders, and its record carries no
-- `"unary"` key at all (non-unary factor records are unchanged).
def plainPrepared? : Option PreparedPlan :=
  preparedOf { unaryRaw with steps := #[PlanStep.local (.assign idAssign)] }
    #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }]

#guard (match plainPrepared? with
  | some prepared =>
      (match generateNamed .affineReference prepared with
        | .ok text => (text.splitOn "\"unary\"").length == 1
        | .error _ => false)
  | none => false)

-- The standalone render entry admits it too (it goes through the same `lowerAffineNode` gate).
#guard (match checkAssign idSigs unaryAssign with
  | .error _ => false
  | .ok checked => (match renderAffineAssign idSigs checked with | .ok _ => true | .error _ => false))

#guard (match checkAssign idSigs unaryAssign with
  | .error _ => false
  | .ok checked =>
      rejectedWith (.unaryFactor (some 0) 0 0) (loweringToAffineTableCandidate idSigs 0 checked) &&
      rejectedWith (.unaryFactor (some 0) 0 0) (lowerAssign idSigs 0 checked))

/-! #### Fixture 5 — the Iverson factor keeps its ORIGINAL all-factor index `1` through the new
contextual candidate conversions, exactly as both rendering modes already report it
(`iversonFactor 0 0 1`, asserted above). The read at factor index 0 is what makes the index
non-tautological: a reindexed read-only walk would report `0`. -/

#guard (match checkAssign idSigs idIversonAssign with
  | .error _ => false
  | .ok checked =>
      rejectedWith (.iversonFactor 0 0 1) (loweringToAffineTableCandidate idSigs 0 checked) &&
      rejectedWith (.iversonFactor 0 0 1) (lowerAssign idSigs 0 checked))

/-! #### Fixture 6 — a two-step plan whose step 1 (not step 0) has the Boolean destination. The
rejection must name step `1`: the outer graph index, not "the first assignment" (`0`) and not the
first Boolean thing seen. -/

def mixedBoolDestSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 }
   , { shape := #[3], dtype := .bool } ]

def mixedRead12 : ReadPlan :=
  { sourceSlot := 1, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[3], oobPolicy := .zeroPad }

/-- Step 1: `Z[i] := Y[i]` into the Boolean slot 2, under the Boolean algebra (both must change
    together or `checkAssign` would reject the step before the JAX gate ran). -/
def mixedBoolDestAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 2, outputShape := #[3]
  , terms := #[{ iterationShape := #[3], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read mixedRead12] }]
  , algebra := admittedAlgebraBool }

def mixedBoolDestRaw : RawEvalPlan :=
  { tensorSigs := mixedBoolDestSigs, inputSlots := #[0]
  , steps := #[PlanStep.local (.assign idAssign), PlanStep.local (.assign mixedBoolDestAssign)] }

def mixedBoolDestPrepared? : Option PreparedPlan :=
  preparedOf mixedBoolDestRaw #[{ name := "x", slot := 0 }]
    #[{ name := "y", slot := 1 }, { name := "z", slot := 2 }]

#guard (match checkPlan mixedBoolDestRaw with | .ok _ => true | .error _ => false)

#guard (match checkPlan mixedBoolDestRaw, mixedBoolDestPrepared? with
  | .ok checkedPlan, some prepared =>
      rejectedWith (.unsupportedDestDType (some 1) 2 .bool) (lowerPlan checkedPlan) &&
      rejectedWith (.unsupportedSourceDType (some 1) 0 0 .f64) (renderAffinePlanNamed prepared) &&
      rejectedWith (.unsupportedDestDType (some 1) 2 .bool) (lowerCheckPlanToCandidate prepared)
  | _, _ => false)

/-! #### Fixture 11 — plan authority and standalone context attacks

(a) The plan-level conversion has NO caller table: it derives `PreparedPlan.plan.raw.tensorSigs`, so
the Boolean-source plan above cannot be validated by supplying a same-shape all-real substitute. The
guard is the rejection itself — a caller-selectable table (or a plan API that mapped its derived
table to all-`f64`) would make it accept. -/

def allRealSubstituteSigs : Array TensorSignature :=
  boolSourceSigs.map (fun sig => { sig with dtype := ScalarDType.f64 })

-- The substitute really is same-shape and all-real, so the attack is about AUTHORITY, not shape.
#guard allRealSubstituteSigs == idSigs

def testVariantBPlanAuthoritySubstitutionRejected : Bool :=
  match boolSourcePrepared? with
  | none => false
  | some prepared =>
      rejectedWith boolSourceError (lowerCheckPlanToCandidate prepared) &&
      rejectedWith boolSourceError (generateNamed .einsumOnly prepared)

#guard testVariantBPlanAuthoritySubstitutionRejected

/-! (b) A standalone all-real table whose SHAPES do not match the assignment is rejected by the
re-run `checkAssign`, not silently consulted for its dtype tags. Every standalone entry does this. -/

def mismatchedShapeSigs : Array TensorSignature :=
  #[ { shape := #[4], dtype := .f64 }, { shape := #[3], dtype := .f64 } ]

private def contextError : JaxCodegenError :=
  .invalidSignatureContext (some 0) (Located.mk [.term 0, .factor 0] (.sourceShapeMismatch #[3] #[4]))

#guard (match checkAssign idSigs idAssign with
  | .error _ => false
  | .ok checked =>
      rejectedWith contextError (lowerAssign mismatchedShapeSigs 0 checked) &&
      rejectedWith contextError (renderAffineAssign mismatchedShapeSigs checked) &&
      rejectedWith contextError (loweringToAffineTableCandidate mismatchedShapeSigs 0 checked))

/-! (c) A two-step plan whose Boolean READ is only at step 1. Step 0 is fully supported, so a
per-step decision that cached or reused step 0's context/result would accept the plan; the located
rejection must name step 1. -/

def step1BoolSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 }
   , { shape := #[3], dtype := .bool }, { shape := #[3], dtype := .f64 } ]

def boolRead2 : ReadPlan :=
  { sourceSlot := 2, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[3], oobPolicy := .zeroPad }

def step1BoolAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 3, outputShape := #[3]
  , terms := #[{ iterationShape := #[3], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read boolRead2] }]
  , algebra := admittedAlgebra }

def step1BoolRaw : RawEvalPlan :=
  { tensorSigs := step1BoolSigs, inputSlots := #[0, 2]
  , steps := #[PlanStep.local (.assign idAssign), PlanStep.local (.assign step1BoolAssign)] }

def step1BoolPrepared? : Option PreparedPlan :=
  preparedOf step1BoolRaw #[{ name := "x", slot := 0 }, { name := "v", slot := 2 }]
    #[{ name := "y", slot := 1 }, { name := "w", slot := 3 }]

#guard (match checkPlan step1BoolRaw with | .ok _ => true | .error _ => false)

-- The exact locator: step 1, term 0, factor 0, `bool` — step and slot cannot be confused (the
-- Boolean slot is 2, the step is 1, and the term/factor are both 0).
#guard (match checkPlan step1BoolRaw, step1BoolPrepared? with
  | .ok checkedPlan, some prepared =>
      rejectedWith (.unsupportedSourceDType (some 1) 0 0 .bool) (lowerPlan checkedPlan) &&
      accepted (renderAffinePlanPositional checkedPlan) &&
      rejectedWith (.unsupportedSourceDType (some 1) 0 0 .bool) (generateForward prepared) &&
      rejectedWith (.unsupportedSourceDType (some 1) 0 0 .bool) (lowerCheckPlanToCandidate prepared)
  | _, _ => false)

/-! ### The einsum emitter's TERM-level preconditions

Each assignment below is checked and `lowerAssign` either rejects it with its located error
(`einsumRenderRejects`) or renders it (`einsumRenders`). The acceptance siblings are what keep the
rejections from being satisfiable by an emitter that simply rejects everything. The einsum term
verdicts the emitter calls are pinned in `test/Eval/Plan/ExecutableTest.lean`. -/

/-- The assignment checks and `lowerAssign` rejects it with exactly `expected`. -/
private def einsumRenderRejects (sigs : Array TensorSignature) (a : AssignPlan)
    (expected : JaxCodegenError) : Bool :=
  match checkAssign sigs a with
  | .error _ => false
  | .ok checked => rejectedWith expected (lowerAssign sigs 0 checked)

/-- …and the mirror image: the assignment checks and `lowerAssign` renders it. -/
private def einsumRenders (sigs : Array TensorSignature) (a : AssignPlan) : Bool :=
  match checkAssign sigs a with
  | .error _ => false
  | .ok checked => (match lowerAssign sigs 0 checked with | .ok _ => true | .error _ => false)

-- (a) Factor-free term: `.emptyTerm 0 0` — the case the re-review reproduced.
def scalarSigs : Array TensorSignature :=
  #[ { shape := #[], dtype := .f64 }, { shape := #[], dtype := .f64 } ]


def factorFreeAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[]
  , terms := #[{ iterationShape := #[], contextPos := #[], outputPos := #[], reductionPos := #[]
               , factors := #[] }]
  , algebra := admittedAlgebra }

def scalarFactorAssign : AssignPlan :=
  { factorFreeAssign with
    terms := #[{ factorFreeAssign.terms[0]! with factors := #[.read scalarRead] }] }

#guard einsumRenderRejects scalarSigs factorFreeAssign (.emptyTerm 0 0)
#guard einsumRenders scalarSigs scalarFactorAssign

-- The affine mode still renders the factor-free term (empty factor list), so the tightening is
-- einsum-scoped: the plan-level path and the corpus route through `affineReference`.
#guard (match checkAssign scalarSigs factorFreeAssign with
  | .error _ => false
  | .ok checked => (match renderAffineAssign scalarSigs checked with
      | .ok _ => true | .error _ => false))

-- (b) Uncovered iteration position: `Y[i] := Σ_j V[i]` leaves position 1 on no operand.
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

#guard einsumRenderRejects covSigs uncoveredAssign (.uncoveredPosition 0 0 1)
#guard einsumRenders covSigs coveredAssign

-- (c) Label-table overflow: rank 27 > `einsumLabelLimit`, every position covered, every row an exact
-- single-`1` projection — only the rank separates it from the accepted rank-26 sibling.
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

#guard einsumRenderRejects (wideSigs 27) (wideAssign 27) (.rankTooLarge 0 0 27)
#guard einsumRenders (wideSigs 26) (wideAssign 26)

/-! ### Whole-branch review — label extents: the public einsum lowering must not emit a program it
does not mean

A zero-padded read whose source extent (2) is smaller than its own iteration extent (3) is a
checked, Dense-executable assignment (`ExecutableTest`'s label-extent fixture pins the three-element
zero-padded Dense result). The einsum string it lowers to, `a->a`, is perfectly well-formed — but
`jnp.einsum` takes label `a`'s extent from the OPERAND, so the rendered kernel returns two elements
where Dense returns three. It is a DIFFERENT function.

`lowerAssign` is a public entry, and `generateForward`/the plan renderers reach emitted Python
through it, so returning the program at all would hand a caller a semantically unsupported einsum.
It rejects, through `LeanNCD.Eval.Plan.einsumTermLabelExtents` (called by the emitter, not copied),
and the fixtures below pin the exact located emitter error.

The affine-reference mode still renders the mismatch, and must: its tables carry the zero-pad mask
explicitly, so it computes what the checked plan means. -/


-- The exact located rejection: term 0, factor 0, source dimension 0, iteration position 0, source
-- extent 2 against iteration extent 3.
#guard einsumRenderRejects (padSigs 2) (padAssign 2)
  (.labelExtentMismatch 0 0 0 0 0 2 (some 3))

-- …and the plan-level einsum entries inherit it, since every one routes each `.assign` step through
-- `lowerAssign`. `bit`-for-bit the same located cause, at step 0.
def padRaw : RawEvalPlan :=
  { tensorSigs := padSigs 2, inputSlots := #[0], steps := #[PlanStep.local (.assign (padAssign 2))] }

def padPrepared? : Option PreparedPlan :=
  preparedOf padRaw #[{ name := "v", slot := 0 }] #[{ name := "y", slot := 1 }]

#guard (match checkPlan padRaw, padPrepared? with
  | .ok checkedPlan, some prepared =>
      rejectedWith (.labelExtentMismatch 0 0 0 0 0 2 (some 3)) (lowerPlan checkedPlan) &&
      rejectedWith (.labelExtentMismatch 0 0 0 0 0 2 (some 3)) (generateForward prepared) &&
      rejectedWith (.labelExtentMismatch 0 0 0 0 0 2 (some 3)) (generateNamed .einsumOnly prepared)
  | _, _ => false)

-- The exact-match sibling differs in exactly one number (the source extent) and renders `a->a` —
-- the SAME string the mismatch would have produced — so the rendering cannot be what separates
-- them; the emitter accepts it, and its plan renders end to end in einsum mode.
#guard einsumRenders (padSigs 3) (padAssign 3)

#guard (match checkAssign (padSigs 3) (padAssign 3) with
  | .error _ => false
  | .ok checked =>
      (match lowerAssign (padSigs 3) 0 checked with
       | .error _ => false
       | .ok nl => nl.terms.map (fun tl =>
           String.intercalate "," tl.factorSubscripts.toList ++ "->" ++ tl.outputSubscript)
             == #["a->a"]))

def padOkRaw : RawEvalPlan :=
  { tensorSigs := padSigs 3, inputSlots := #[0], steps := #[PlanStep.local (.assign (padAssign 3))] }

def padOkPrepared? : Option PreparedPlan :=
  preparedOf padOkRaw #[{ name := "v", slot := 0 }] #[{ name := "y", slot := 1 }]

#guard (match padOkPrepared? with
  | some prepared => (match generateForward prepared with | .ok _ => true | .error _ => false)
  | none => false)

-- The affine mode still renders the mismatch (its tables carry the zero-pad mask explicitly), so
-- the extent rule is einsum-scoped, exactly as for the three term preconditions above.
#guard (match checkAssign (padSigs 2) (padAssign 2) with
  | .error _ => false
  | .ok checked => (match renderAffineAssign (padSigs 2) checked with
      | .ok _ => true | .error _ => false))

#guard (match padPrepared? with
  | some prepared => (match generateNamed .affineReference prepared with
      | .ok _ => true | .error _ => false)
  | none => false)

/-! ### Task 4.5 closure — a CONTEXTFUL assignment has no rendering in EITHER mode

The emission half of `test/Eval/Plan/ExecutableTest.lean`'s contextful-assignment fixture. An `AssignPlan` with a
non-empty `contextShape` denotes a family of results indexed by a runtime context coordinate
(`Dense.runDenseAssignAt` binds it at every term's `contextPos`), and neither mode here has a kernel
parameter for that coordinate — nor did either notice: `einsumOnly` used to render the fixture below
as `a->` (the context position treated as an ordinary label and CONTRACTED away) and
`affineReference` used to emit its terms with no `context_pos` key at all, while Dense returns
`10` at context `0` and `20` at context `1`. Both are now the one located
`unsupportedContext` rejection from the shared gate, before any Python.

Unlike the Boolean/tropical/unary fixtures above, there is no plan-level half to assert: `checkPlan`
refuses a contextful top-level step outright (`topLevelContextNotEmpty`, pinned below), so no
`CheckedEvalPlan`/`PreparedPlan` naming one can be built for `lowerPlan`/`renderAffinePlanNamed`/
`generateNamed`/`lowerCheckPlanToCandidate` to be handed. Those entries are covered structurally
instead: each routes every `.assign` step through the same `requireJaxSupport` the standalone
entries below call, so they cannot drift apart. (A contextful assignment is legal only inside a scan
block, and every `.scan` step is already the located `unsupportedStep` rejection asserted above.) -/

def ctxSigs : Array TensorSignature :=
  #[ { shape := #[2], dtype := .f64 }, { shape := #[], dtype := .f64 } ]

def ctxRead : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[2], oobPolicy := .zeroPad }

/-- `Y[] := X[l]` at context coordinate `l`. -/
def ctxAssign : AssignPlan :=
  { contextShape := #[2], destinationSlot := 1, outputShape := #[]
  , terms := #[{ iterationShape := #[2], contextPos := #[0], outputPos := #[], reductionPos := #[]
               , factors := #[.read ctxRead] }]
  , algebra := admittedAlgebra }

/-- The context-free sibling: same read, same affine map, same source extent, same algebra — the one
    iteration position is classified `outputPos` instead of `contextPos`, which is what makes the
    destination `#[2]`-shaped instead of scalar. -/
def ctxFreeSigs : Array TensorSignature :=
  #[ { shape := #[2], dtype := .f64 }, { shape := #[2], dtype := .f64 } ]

def ctxFreeAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[2]
  , terms := #[{ iterationShape := #[2], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read ctxRead] }]
  , algebra := admittedAlgebra }

def ctxStore : Array DenseTensor :=
  #[ { shape := [2], data := #[10.0, 20.0] }, { shape := [], data := #[0.0] } ]

-- The checked backend admits both; only this backend rejects the contextful one.
#guard (match checkAssign ctxSigs ctxAssign with | .ok _ => true | .error _ => false)
#guard (match checkAssign ctxFreeSigs ctxFreeAssign with | .ok _ => true | .error _ => false)

private def ctxError : JaxCodegenError := .unsupportedContext (some 0) #[2]

-- Every standalone entry — both rendering modes and the candidate conversion — rejects with the
-- same located cause under the table the caller supplied as its semantic authority.
#guard (match checkAssign ctxSigs ctxAssign with
  | .error _ => false
  | .ok checked =>
      rejectedWith ctxError (lowerAssign ctxSigs 0 checked) &&
      rejectedWith ctxError (renderAffineAssign ctxSigs checked) &&
      rejectedWith ctxError (loweringToAffineTableCandidate ctxSigs 0 checked))

-- The context-free sibling still renders in BOTH modes and is still certified through the
-- conversion, so the gate rejects the context, not the read.
#guard (match checkAssign ctxFreeSigs ctxFreeAssign with
  | .error _ => false
  | .ok checked =>
      (match lowerAssign ctxFreeSigs 0 checked with
       | .error _ => false
       | .ok nl => nl.terms.map (fun tl =>
           String.intercalate "," tl.factorSubscripts.toList ++ "->" ++ tl.outputSubscript)
             == #["a->a"]) &&
      (match renderAffineAssign ctxFreeSigs checked with | .ok _ => true | .error _ => false))

#guard einsumRenders ctxFreeSigs ctxFreeAssign

#guard (match checkAssign ctxFreeSigs ctxFreeAssign with
  | .error _ => false
  | .ok checked =>
      match loweringToAffineTableCandidate ctxFreeSigs 0 checked with
      | .error _ => false
      | .ok candidate =>
        match validateAndConstructKernel ctxFreeSigs (.affineTable candidate) with
        | .ok k => k.evidence == ExecutionEvidence.orderedReference64
        | .error _ => false)

-- Plan level: the contextful assignment cannot even be posed as a top-level step, while the
-- context-free sibling's plan renders and lowers end to end through the plan-level entries.
def ctxRaw : RawEvalPlan :=
  { tensorSigs := ctxSigs, inputSlots := #[0], steps := #[PlanStep.local (.assign ctxAssign)] }

#guard (match checkPlan ctxRaw with
  | .error e => e == Located.mk [.node 0] (StepCause.plan .topLevelContextNotEmpty)
  | .ok _ => false)

def ctxFreeRaw : RawEvalPlan :=
  { tensorSigs := ctxFreeSigs, inputSlots := #[0], steps := #[PlanStep.local (.assign ctxFreeAssign)] }

def ctxFreePrepared? : Option PreparedPlan :=
  preparedOf ctxFreeRaw #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }]

#guard (match ctxFreePrepared? with
  | some prepared =>
      (match generateNamed .einsumOnly prepared with | .ok _ => true | .error _ => false) &&
      (match generateNamed .affineReference prepared with | .ok _ => true | .error _ => false) &&
      (match lowerCheckPlanToCandidate prepared with | .ok _ => true | .error _ => false)
  | none => false)

-- `buildAssignFixture` cannot emit a contextful fixture either, and fails BEFORE the render gate:
-- it Dense-runs at the empty context coordinate, which a contextful assignment rejects
-- (`validateContext`). The render gate itself is pinned directly by `renderAffineAssign` above; the
-- point here is that no driver can smuggle one in through the shared fixture builder.
#eval show IO Unit from do
  let outcome ← try
      let _ ← buildAssignFixture "ctxAssign" ctxSigs ctxAssign ctxStore
      pure "accepted"
    catch e => pure (toString e)
  unless (outcome.splitOn "Dense run failed").length == 2 do
    throw (IO.userError s!"buildAssignFixture did not reject the contextful assignment: {outcome}")

/-! ## f32 slice Task 2, fixtures 22-25: the JAX storage gates (re-pointed by F32-JAX)

Before slice F32-JAX this backend was reference64-only and refused every `.float32` checked plan
at every candidate/generator/renderer entry, before iterating nodes, validating prepared bindings,
or producing any text. Since F32-JAX the gate is mode-aware (`requireModeStorage`): `einsumOnly`
still refuses binary32 at every door; `affineReference` renders it under `orderedReference32`.

Fixture 22 uses a NONEMPTY f32 plan (`GraphCheckTest`'s fixture-6 graph, rebuilt locally — this
library cannot import the default-build test modules) and pins both halves, at the plan-level and
the standalone doors. Fixture 23 uses the ZERO-STEP, all-input plan, where per-node checks are
vacuous and the empty fold is the plan's own claim (`orderedReference32`). Fixture 24 rebuilds
fixture 23 with an out-of-range materialized binding, now reaching `invalidBindings`. Fixture 25
feeds fixture 23's valid plan to every remaining renderer/generator. -/

/-- Fixture 22's donor: the one-node f32 graph `Y[i] := X[i]`, `i : 2` — `GraphCheckTest`'s
    `f32OneNodePlan`, rebuilt here field for field. -/
def f32OneNodeSigs : Array TensorSignature :=
  #[ { shape := #[2], dtype := .f32 }, { shape := #[2], dtype := .f32 } ]

def f32OneNodeAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[2]
  , terms := #[{ iterationShape := #[2], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }
                                    , sourceShape := #[2], oobPolicy := .zeroPad }] }]
  , algebra := admittedAlgebraF32 }

def f32OneNodeRaw : RawEvalPlan :=
  { tensorSigs := f32OneNodeSigs, inputSlots := #[0]
  , steps := #[PlanStep.local (.assign f32OneNodeAssign)] }

def f32NonemptyPrepared? : Option PreparedPlan :=
  preparedOf f32OneNodeRaw #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }]

/-- Fixture 23's donor: `ExecutableTest.idRaw`'s shape with its only step removed and both slots
    turned into inputs, retagged f32 throughout. Zero steps, so nothing per-node can reject it. -/
def f32ZeroStepRaw : RawEvalPlan :=
  { tensorSigs := #[ { shape := #[3], dtype := .f32 }, { shape := #[3], dtype := .f32 } ]
  , inputSlots := #[0, 1], steps := #[] }

def f32ZeroStepPrepared? : Option PreparedPlan :=
  preparedOf f32ZeroStepRaw #[{ name := "x", slot := 0 }, { name := "y", slot := 1 }] #[]

-- The zero-step f32 plan really does check, and really does record `.float32` — otherwise every
-- rejection below would be vacuous.
#guard (match f32ZeroStepPrepared? with
  | some p => p.plan.storageKind == LeanNCD.StorageKind.float32
  | none => false)

-- ... and its binding sidecar really is valid, so fixture 23's rejections are not disguised
-- `invalidBindings`.
#guard (match f32ZeroStepPrepared? with
  | some p => (checkPreparedBindings p).toOption.isSome
  | none => false)

def codegenErr (r : Except JaxCodegenError String) : Option JaxCodegenError :=
  match r with | .error e => some e | .ok _ => none

/-! ### Fixture 22 (re-pointed by F32-JAX): the gate is MODE-AWARE

The nonempty f32 plan `Y[i] := X[i]`. Every `einsumOnly` door still refuses it with the storage
error — plan-level (`generateForward`, `generateNamed .einsumOnly`, `lowerPlan`,
`renderInputConstants`) AND standalone (`lowerAssign`). The standalone
door needs its OWN reason: the support policy admits binary32, so without
`requireModeStorage .einsumOnly` there, nothing would stop a binary32 assignment reaching
`jnp.einsum`. Every `affineReference` door renders it, and the candidate carries
`orderedReference32`. -/

def f32NonemptyInputs : HashMap String DenseTensor :=
  HashMap.ofList [("x", { shape := [2], data := #[1.0, 2.0] })]

/-- The f32 plan's single checked assignment, and the plan's own table (the plan-level authority). -/
def f32NonemptyAssign? : Option (Array TensorSignature × CheckedAssignPlan) :=
  match f32NonemptyPrepared? with
  | some p =>
      match p.plan.checkedNodes[0]? with
      | some (CheckedPlanStepEvidence.local (.assign a)) => some (p.plan.raw.tensorSigs, a)
      | _ => none
  | none => none

#guard (match f32NonemptyPrepared? with
  | some p =>
      codegenErr (generateForward p) == some (.unsupportedStorageKind .float32) &&
      codegenErr (generateNamed .einsumOnly p) == some (.unsupportedStorageKind .float32) &&
      codegenErr (renderInputConstants p f32NonemptyInputs)
        == some (.unsupportedStorageKind .float32) &&
      (match lowerPlan p.plan with
       | .error e => e == .unsupportedStorageKind .float32
       | .ok _ => false)
  | none => false)

-- The standalone einsum door, refused for the storage kind ALONE: the same assignment passes the
-- support policy (`requireJaxSupport` is `.ok`) and renders through the standalone affine door.
#guard (match f32NonemptyAssign? with
  | some (sigs, a) =>
      (match requireJaxSupport sigs 0 a with | .ok _ => true | .error _ => false) &&
      (match lowerAssign sigs 0 a with
       | .error e => e == .unsupportedStorageKind .float32
       | .ok _ => false) &&
      (match renderAffineAssign sigs a with | .ok _ => true | .error _ => false) &&
      (match loweringToAffineTableCandidate sigs 0 a with | .ok _ => true | .error _ => false)
  | none => false)

-- Every affine door renders the f32 plan; the plan-level candidate is `orderedReference32`, and the
-- production executable validator accepts it with the same claim.
#guard (match f32NonemptyPrepared? with
  | some p =>
      (match renderAffinePlanNamed p with | .ok _ => true | .error _ => false) &&
      (match renderAffinePlanPositional p.plan with | .ok _ => true | .error _ => false) &&
      (match generateNamed .affineReference p with | .ok _ => true | .error _ => false) &&
      (match lowerCheckPlanToCandidate p with
       | .ok c =>
           c.evidence == .orderedReference32 &&
           (match validateAndConstructExecutable c with
            | .ok e => e.evidence == .orderedReference32
            | .error _ => false)
       | .error _ => false)
  | none => false)

-- The f32 affine render equals the f64 sibling's except its `"storage"`: the tables are dtype-free, so
-- the binary32 claim rests on the runtime folding in the inputs' own precision.
def f64OneNodeRaw : RawEvalPlan :=
  { f32OneNodeRaw with tensorSigs := f32OneNodeSigs.map (fun s => { s with dtype := .f64 })
                     , steps := #[PlanStep.local (.assign { f32OneNodeAssign with algebra := admittedAlgebra })] }

#guard (match f32NonemptyPrepared?,
              preparedOf f64OneNodeRaw #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }] with
  | some p32, some p64 =>
      p64.plan.storageKind == .float64 &&
      (renderAffinePlanNamed p32).toOption == (renderAffinePlanNamed p64).toOption.map (·.replace "\"float64\"" "\"float32\"") &&
      (renderAffinePlanNamed p64).toOption.isSome
  | _, _ => false)

/-! ### Fixture 23 (re-pointed by F32-JAX): the zero-step, all-input plan gets ITS OWN claim

`lowerCheckPlanToCandidate` on this plan has no node to visit; the empty fold is the plan's own
reference claim, `orderedReference32` — never `orderedReference64`. -/

#guard (match f32ZeroStepPrepared? with
  | some p =>
      (match lowerCheckPlanToCandidate p with
       | .ok c => c.evidence == .orderedReference32
       | .error _ => false)
  | none => false)

/-! ### Fixture 24 (re-pointed by F32-JAX, then by D5): binding validation is not skipped for binary32

Same zero-step plan with a materialized binding naming slot 99 over a two-slot table. A
`PreparedPlan` with such bindings can no longer be built (its constructor is private and
`PreparedPlan.ofParts` checks them), so no door ever sees one: the refusal is the construction's, and
it is the SAME located cause for binary32 as for the binary64 control below. -/

#guard refusedBindings f32ZeroStepRaw #[{ name := "x", slot := 0 }, { name := "y", slot := 1 }]
    #[{ name := "z", slot := 99 }] == some (.materializedSlot (.slotOutOfRange 99 2))

-- Control: the SAME out-of-range binding over a BINARY64 zero-step plan is refused identically.
def f64ZeroStepRaw : RawEvalPlan :=
  { tensorSigs := #[ { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 } ]
  , inputSlots := #[0, 1], steps := #[] }

#guard refusedBindings f64ZeroStepRaw #[{ name := "x", slot := 0 }, { name := "y", slot := 1 }]
    #[{ name := "z", slot := 99 }] == some (.materializedSlot (.slotOutOfRange 99 2))

/-! ### Fixture 25 (re-pointed by F32-JAX): the zero-step plan through every renderer

Every `einsumOnly` door still refuses the zero-step f32 plan — the case where no per-node check
exists, so only the plan-level `requireModeStorage .einsumOnly` can — and every `affineReference`
door renders it. -/

def f32ZeroStepInputs : HashMap String DenseTensor :=
  HashMap.ofList [("x", { shape := [3], data := #[1.0, 2.0, 3.0] })
                 , ("y", { shape := [3], data := #[4.0, 5.0, 6.0] })]

#guard (match f32ZeroStepPrepared? with
  | some p =>
      codegenErr (generateForward p) == some (.unsupportedStorageKind .float32) &&
      codegenErr (generateNamed .einsumOnly p) == some (.unsupportedStorageKind .float32) &&
      codegenErr (renderInputConstants p f32ZeroStepInputs)
        == some (.unsupportedStorageKind .float32) &&
      (match renderAffinePlanNamed p with | .ok _ => true | .error _ => false) &&
      (match renderAffinePlanPositional p.plan with | .ok _ => true | .error _ => false) &&
      (match generateNamed .affineReference p with | .ok _ => true | .error _ => false)
  | none => false)

-- Control: the binary64 zero-step sibling with a well-formed sidecar renders and lowers in both
-- modes, so none of the einsum refusals above is refusing the zero-step SHAPE.
#guard (match preparedOf f64ZeroStepRaw
      #[{ name := "x", slot := 0 }, { name := "y", slot := 1 }] #[] with
  | some p =>
      (match renderAffinePlanPositional p.plan with | .ok _ => true | .error _ => false) &&
      (match generateForward p with | .ok _ => true | .error _ => false) &&
      (match lowerCheckPlanToCandidate p with
       | .ok c => c.evidence == .orderedReference64
       | .error _ => false)
  | none => false)

/-! ### F32-JAX: the remaining binary32 cells, each a retag of its binary64 donor

`retag32Sigs` turns every `f64` slot `f32` (a `bool` slot stays `bool`); `retag32Assign` swaps the
binary64 sum-product for `admittedAlgebraF32`. Nothing else changes, so each fixture below differs
from its donor in the storage kind ALONE. Every `einsumOnly` door refuses each of them with the
storage error first (`requireModeStorage` precedes the support gate); the `affineReference`
outcome is the donor's own. -/


def retag32Raw (raw : RawEvalPlan) : RawEvalPlan :=
  { raw with tensorSigs := retag32Sigs raw.tensorSigs
           , steps := raw.steps.map (fun s => match s with
               | .local (.assign a) => .local (.assign (retag32Assign a))
               | s => s) }

private def f32StorageError : JaxCodegenError := .unsupportedStorageKind .float32

/-- Bool SOURCE (clone `boolSourceRaw`): a binary32 graph, so the plan records `.float32`; the affine
    door reports the donor's located `unsupportedSourceDType 0 0 0 .bool`. -/
def f32BoolSourcePrepared? : Option PreparedPlan :=
  preparedOf (retag32Raw boolSourceRaw) #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }]

#guard (match f32BoolSourcePrepared? with
  | some p =>
      p.plan.storageKind == .float32 &&
      accepted (generateNamed .affineReference p) &&
      accepted (renderAffinePlanPositional p.plan) &&
      rejectedWith (.unsupportedSourceDType (some 0) 0 0 .bool) (lowerCheckPlanToCandidate p) &&
      rejectedWith f32StorageError (generateNamed .einsumOnly p)
  | none => false)

/-- Iverson factor (clone `idIversonRaw`): the affine door ACCEPTS it (the JAX Iverson lift); the candidate
    conversion keeps the refusal at the ORIGINAL all-factor index `1`. -/
def f32IversonPrepared? : Option PreparedPlan :=
  preparedOf (retag32Raw idIversonRaw) #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }]

#guard (match f32IversonPrepared? with
  | some p =>
      p.plan.storageKind == .float32 &&
      accepted (generateNamed .affineReference p) &&
      rejectedWith (.iversonFactor 0 0 1) (lowerCheckPlanToCandidate p) &&
      rejectedWith f32StorageError (generateNamed .einsumOnly p)
  | none => false)

/-- Contextful assignment (clone `ctxAssign`), through the standalone doors that are the only way a
    contextful assignment reaches this backend (`checkPlan` refuses a contextful top-level step). -/
def f32CtxSigs : Array TensorSignature := retag32Sigs ctxSigs
def f32CtxAssign : AssignPlan := retag32Assign ctxAssign

#guard (match checkAssignF32 f32CtxSigs f32CtxAssign with
  | .error _ => false
  | .ok checked =>
      checked.storageKind == .float32 &&
      rejectedWith ctxError (renderAffineAssign f32CtxSigs checked) &&
      rejectedWith ctxError (loweringToAffineTableCandidate f32CtxSigs 0 checked) &&
      rejectedWith f32StorageError (lowerAssign f32CtxSigs 0 checked))


#guard (match checkAssignF32 f32PadSigs f32PadAssign with
  | .error _ => false
  | .ok checked =>
      rejectedWith f32StorageError (lowerAssign f32PadSigs 0 checked) &&
      (match renderAffineAssign f32PadSigs checked with | .ok _ => true | .error _ => false) &&
      (match loweringToAffineTableCandidate f32PadSigs 0 checked with
       | .error _ => false
       | .ok c => match validateAndConstructKernel f32PadSigs (.affineTable c) with
           | .ok k => k.evidence == .orderedReference32
           | .error _ => false))

-- Donor: B5's declared interleaving geometry, kept local to the experiment.
def b5ScatterScheduled : ScheduledProgram :=
  let i : AxisSpec := { name := "i", uid := 0 }
  let k : AxisSpec := { name := "k", uid := 1 }
  { decls := [.axis i (some 2), .axis k (some 4),
      .typedTensor .f64 "A" [i], .typedTensor .f64 "B" [i], .typedTensor .f64 "S" [k]]
  , stmts := [
      .plain (.scatter "S" [.affine (.scale 2 i)]
        { body := { terms := [{ factors := [.read "A" [.axis i]] }] }, nonlin := .identity }),
      .plain (.scatter "S" [.affine (.affine 1 [(2, i)])]
        { body := { terms := [{ factors := [.read "B" [.axis i]] }] }, nonlin := .identity })]
  , env := {}, extNames := insert "A" (insert "B" ∅)
  , explicitSizes := (({} : HashMap UID Nat).insert 0 2).insert 1 4 }
def b5ScatterInputs : HashMap String DenseTensor :=
  ({} : HashMap String DenseTensor).insert "A" ⟨[2], #[-5, -2]⟩
    |>.insert "B" ⟨[2], #[-7, -3]⟩
def b5ScatterPrepared : Option PreparedPlan :=
  (prepareEvalPlan b5ScatterScheduled (InputSignature.ofDenseInputs b5ScatterInputs)).toOption

#eval b5ScatterPrepared.map fun p => p.plan.raw.steps.map fun
  | .local (.scatter _) => "scatter"
  | .local (.assign _) => "assign"
  | _ => "other"
-- (einsum refusal pin; since the JAX scatter slice only `einsumOnly` refuses, see section 10.)
#eval b5ScatterPrepared.map fun p => match lowerPlan p.plan with
  | .error e => reprStr e
  | .ok _ => "accepted"

def b5ScatterRejectedBeforeEmission : Bool :=
  match b5ScatterPrepared with
  | none => false
  | some p =>
      let kinds := p.plan.raw.steps.map fun
        | .local (.scatter _) => "scatter"
        | .local (.assign _) => "assign"
        | _ => "other"
      kinds == #["scatter", "scatter", "assign"] &&
      match lowerPlan p.plan, generateForward p with
      | .error (.unsupportedStep 0), .error (.unsupportedStep 0) => true
      | _, _ => false
run_cmd do
  unless b5ScatterRejectedBeforeEmission do
    throwError "B5 prepared scatter: lowerPlan and generateForward must reject actual scatter node 0 before emission"


/-! ## 10. Scatter rendering (JAX scatter slice, ordered mode)

`b5ScatterScheduled` above is the donor: a B5 group, i.e. prepared nodes `[scatter, scatter, assign]`
(two writers into private slots, then the collector assignment). `affineReference` now RENDERS the
scatters (`lowerScatterNode`); `einsumOnly` still refuses node 0 (asserted above). -/

/-- The prepared plan's checked scatter payloads, with their node indices, in graph order. -/
def b5Scatters : Array (Nat × CheckedScatterPlan) :=
  match b5ScatterPrepared with
  | none => #[]
  | some p => (p.plan.checkedNodes.mapIdx fun ni n => (ni, n)).filterMap fun (ni, n) =>
      match n with
      | .local (.scatter s) => some (ni, s)
      | _ => none

/-- First checked scatter of the donor, with its node index and the plan's signature table. -/
def b5FirstScatter : Option (Nat × CheckedScatterPlan × Array TensorSignature) :=
  match b5ScatterPrepared, b5Scatters[0]? with
  | some p, some (ni, s) => some (ni, s, p.plan.raw.tensorSigs)
  | _, _ => none

-- Placement tables, observed from a real run (`#eval` over this donor: scatter 0 `S[2*i]` -> flat
-- cells 0,2; scatter 1 `S[2*i+1]` -> 1,3, both over destination extent 4), in source-coordinate order.
#guard b5Scatters.map (fun (ni, s) => (ni, s.plan.destShape, (buildScatterPlacement ni s.plan).toOption))
  == #[(0, #[4], some #[0, 2]), (1, #[4], some #[1, 3])]

-- `affineReference` renders the whole B5 plan: two scatter records then the collector assignment,
-- the private slots 2 and 3 NOT among the materialized names (only `S`, slot 4).
#guard (match b5ScatterPrepared with
  | none => false
  | some p => match renderAffinePlanNamed p with
    | .error _ => false
    | .ok t => (t.splitOn "\"kind\": \"scatter\"").length == 3 &&
        (t.splitOn "\"dest_flat_index\": [0, 2]").length == 2 &&
        (t.splitOn "\"dest_flat_index\": [1, 3]").length == 2 &&
        (t.splitOn "\"materialized\": [(\"S\", 4)]").length == 2)

-- The other two doors stay shut for a scatter: `einsumOnly` (no scatter form) and the evidence
-- candidate (no `JaxKernelCandidate` carries a placement map).
#guard (match b5ScatterPrepared with
  | none => false
  | some p =>
    (match generateNamed .einsumOnly p with | .error (.unsupportedStep 0) => true | _ => false) &&
    (match lowerCheckPlanToCandidate p with | .error (.unsupportedStep 0) => true | _ => false))

-- Fail-loud backstop on a hand-built out-of-range placement (unreachable for a checked plan):
-- clone `b5FirstScatter`'s raw plan, change `outBias` only (`#[0]` -> `#[10]`, then `#[-1]`).
#guard (match b5FirstScatter with
  | none => false
  | some (ni, s, _) =>
    (match buildScatterPlacement ni { s.plan with outBias := #[10] } with
     | .error (.scatterPlacementOutOfRange 0 [10] [0]) => true | _ => false) &&
    (match buildScatterPlacement ni { s.plan with outBias := #[-1] } with
     | .error (.scatterPlacementOutOfRange 0 [-1] [0]) => true | _ => false))

-- The scatter support gate grades the compute half: clone the donor's checked scatter, change the
-- compute algebra only (max-plus) and re-check. Tropical scatter is ADMITTED (the render path passes
-- `.booleanReach`); a `.realOnly` scatter profile would refuse it, located `.unsupportedAlgebra (some ni)`.
#guard (match b5FirstScatter with
  | none => false
  | some (ni, s, sigs) =>
    match checkScatter sigs { s.plan with compute := { s.plan.compute with algebra := admittedAlgebraMax } } with
    | .error _ => false
    | .ok cs => match requireJaxScatterSupport sigs ni cs with
        | .ok () => true
        | _ => false)

-- END-TO-END compute-half gate (found by mutation JS-T1-05: removing the gate from the renderer
-- survived the direct `requireJaxScatterSupport` guard above): clone the donor's raw plan, change the
-- FIRST scatter's compute algebra only (max-plus), re-check, and render the plan. The tropical scatter
-- RENDERS (a `.realOnly` scatter profile would refuse it, located at its node): its record carries
-- the algebra/semantics fields (observed from a real render), and the other scatter and the collector,
-- which stay real, carry none.
#guard (match b5ScatterPrepared with
  | none => false
  | some p =>
    match p.plan.raw.steps[0]? with
    | some (PlanStep.local (.scatter s)) =>
        let tropical : PlanStep :=
          PlanStep.local (.scatter { s with compute := { s.compute with algebra := admittedAlgebraMax } })
        let raw : RawEvalPlan := { p.plan.raw with steps := p.plan.raw.steps.set! 0 tropical }
        match checkPlan raw with
        | .ok c => (match renderAffinePlanPositional c with
                    | .ok t =>
                        (t.splitOn "\"algebra\"").length == 2 &&
                        (t.splitOn "\"algebra\": \"max_plus\", \"semantics\": \"ordered_max_plus_v1\", \"dest_shape\": [4], \"dest_flat_index\": [0, 2]").length == 2
                    | .error _ => false)
        | .error _ => false
    | _ => false)

-- The min-plus twin of the scatter support guard above (the max-plus compute clone): tropical
-- scatter is ADMITTED in BOTH directions (the render path passes `.booleanReach`), like the assignment
-- renderers; one shared gate, so the twin differs from the max-plus guard above only in the algebra.
#guard (match b5FirstScatter with
  | none => false
  | some (ni, s, sigs) =>
    match checkScatter sigs { s.plan with compute := { s.plan.compute with algebra := admittedAlgebraMin } } with
    | .error _ => false
    | .ok cs => match requireJaxScatterSupport sigs ni cs with
        | .ok () => true
        | _ => false)

/-! ## 11. Pointwise and axiswise rendering (JAX pointwise slice, tolerance-compared)

`affineReference` now RENDERS `.pointwise`/`.axiswise` steps (`lowerPointwiseNode`/
`lowerAxiswiseNode`); `einsumOnly` and the evidence door (`lowerCheckPlanToCandidate`) still refuse
them (the three Slice 5 guards above are unchanged). -/

def ntSigs64 (shape : Array Nat) : Array TensorSignature :=
  #[ { shape := shape, dtype := .f64 }, { shape := shape, dtype := .f64 } ]

/-- Input slot 0, one pointwise relu step 0 -> 1 over `[3]`. -/
def ntPointwiseRaw : RawEvalPlan :=
  { tensorSigs := ntSigs64 #[3], inputSlots := #[0]
  , steps := #[PlanStep.local (.pointwise { sourceSlot := 0, destinationSlot := 1, shape := #[3], fn := .relu })] }

/-- Causal mask over the local output coordinate `[q, s]`: `s <= q`. -/
def causalMask : PosBoolExpr :=
  .rel .le (.affine ⟨#[0, 1], 0⟩) (.affine ⟨#[1, 0], 0⟩)

def causalStep : RawAxiswisePlan :=
  { sourceSlot := 0, destinationSlot := 1, shape := #[3, 3], axisPos := 1, fn := .softmax
  , mask := some causalMask }

def ntCausalRaw : RawEvalPlan :=
  { tensorSigs := ntSigs64 #[3, 3], inputSlots := #[0], steps := #[PlanStep.local (.axiswise causalStep)] }

def ntPlainRaw : RawEvalPlan :=
  { tensorSigs := ntSigs64 #[2, 3], inputSlots := #[0]
  , steps := #[PlanStep.local (.axiswise { sourceSlot := 0, destinationSlot := 1, shape := #[2, 3]
                                         , axisPos := 0, fn := .l2normalize })] }

def ntRender (raw : RawEvalPlan) : Option String :=
  match checkPlan raw with
  | .ok c => (renderAffinePlanPositional c).toOption
  | .error _ => none

def ntPrepared (raw : RawEvalPlan) (shapeSlots : Array TensorSlot) : Option PreparedPlan :=
  match checkPlan raw with
  | .error _ => none
  | .ok c => match checkBindings raw.inputSlots #[{ name := "x", slot := 0 }] with
    | .error _ => none
    | .ok requiredInputs =>
        (PreparedPlan.ofParts c
          { requiredInputs
          , materializedNames := shapeSlots.map (fun slot => { name := "out", slot }) } []).toOption

-- Record text, observed from a real run (`#eval ntRender …`): a pointwise node …
#guard ntRender ntPointwiseRaw ==
  some "{\"num_slots\": 2, \"input_slots\": [0], \"storage\": \"float64\", \"input_shapes\": [[3]], \"nodes\": [{\"kind\": \"pointwise\", \"source\": 0, \"dest\": 1, \"shape\": [3], \"fn\": \"relu\"}]}"

-- … a MASKED axiswise node: the include table is the causal `s <= q` mask, row-major over `[3, 3]`
-- (row q = 0 keeps only s = 0, q = 1 keeps s <= 1, q = 2 keeps all) …
#guard ntRender ntCausalRaw ==
  some "{\"num_slots\": 2, \"input_slots\": [0], \"storage\": \"float64\", \"input_shapes\": [[3, 3]], \"nodes\": [{\"kind\": \"axiswise\", \"source\": 0, \"dest\": 1, \"shape\": [3, 3], \"axis_pos\": 1, \"fn\": \"softmax\", \"include\": [1, 0, 0, 1, 1, 0, 1, 1, 1]}]}"

-- … and an UNMASKED axiswise node carries no `include` key at all (every coordinate included).
#guard ntRender ntPlainRaw ==
  some "{\"num_slots\": 2, \"input_slots\": [0], \"storage\": \"float64\", \"input_shapes\": [[2, 3]], \"nodes\": [{\"kind\": \"axiswise\", \"source\": 0, \"dest\": 1, \"shape\": [2, 3], \"axis_pos\": 0, \"fn\": \"l2normalize\"}]}"

-- The tables are dtype-free: the same plan retagged binary32 renders the same text except its `"storage"`.
#guard (ntRender { ntPointwiseRaw with tensorSigs := #[{ shape := #[3], dtype := .f32 }, { shape := #[3], dtype := .f32 }] }
  == (ntRender ntPointwiseRaw).map (·.replace "\"float64\"" "\"float32\"")) && (ntRender ntPointwiseRaw).isSome

-- Include table: clone `causalStep`, change the relation ONLY (`s <= q` -> `s < q`): the diagonal drops.
#guard (buildAxiswiseInclude 0
    { causalStep with mask := some (.rel .lt (.affine ⟨#[0, 1], 0⟩) (.affine ⟨#[1, 0], 0⟩)) }).toOption
  == some (some #[0, 0, 0, 1, 0, 0, 1, 1, 0])

-- The other two doors stay shut: `einsumOnly` (no pointwise/axiswise form) and the evidence candidate
-- (no `JaxKernelCandidate` carries one), both with the located `unsupportedStep 0`.
#guard [ntPointwiseRaw, ntCausalRaw, ntPlainRaw].all fun raw =>
  match ntPrepared raw #[1] with
  | none => false
  | some p =>
    (match generateNamed .einsumOnly p with | .error (.unsupportedStep 0) => true | _ => false) &&
    (match lowerCheckPlanToCandidate p with | .error (.unsupportedStep 0) => true | _ => false) &&
    (renderAffinePlanNamed p).toOption.isSome

-- Fail-loud backstop on a hand-built width-mismatched mask (`maskInclude` is width 1, the step is
-- rank 2): clone `causalStep`, change `mask` only. The checker refuses it (`maskWidthMismatch 2 1`) so
-- no `CheckedAxiswisePlan` can reach the renderer; the table builder refuses it with a located error
-- rather than emit an unmasked or partial table.
#guard (match checkAxiswise (ntSigs64 #[3, 3]) { causalStep with mask := some maskInclude } with
    | .error (.maskWidthMismatch 2 1) => true | _ => false) &&
  (match buildAxiswiseInclude 7 { causalStep with mask := some maskInclude } with
    | .error (.axiswiseIncludeRefused 7 (.predicateWidthMismatch 2 1)) => true | _ => false)

-- Step-aware (rank-1) table: clone `causalStep`, mask `s <= ctx0` over the basis `[q, s, ctx0]`.
-- With step contexts `[[0], [2]]` the table is STACKED step-major: step 0 keeps `s = 0` in every row
-- `q`, step 2 keeps every `s`. Without contexts it is the located `axiswiseContextMask` (rank 1);
-- with a context of the wrong length the worker's own check refuses (`predicateWidthMismatch 3 4`).
def stepAwareMask : PosBoolExpr := .rel .le (.affine ⟨#[0, 1, 0], 0⟩) (.affine ⟨#[0, 0, 1], 0⟩)
def stepAwareStep : RawAxiswisePlan :=
  { causalStep with maskContextRank := 1, mask := some stepAwareMask }
#guard (buildAxiswiseInclude 5 stepAwareStep (some [[0], [2]])).toOption ==
  some (some (#[1, 0, 0, 1, 0, 0, 1, 0, 0] ++ Array.replicate 9 1))
#guard match buildAxiswiseInclude 5 stepAwareStep with
  | .error (.axiswiseContextMask 5 1) => true | _ => false
#guard match buildAxiswiseInclude 5 stepAwareStep (some [[0, 0]]) with
  | .error (.axiswiseIncludeRefused 5 (.predicateWidthMismatch 3 4)) => true | _ => false

/-! ### Cells the slice did not create: a scan step, and non-real storage

A `.scan` has no affine-table form, so `affineReference` and `einsumOnly` both refuse it with the
located `unsupportedStep` (the evidence door is pinned by `testScanStepRejectedLocated` above). And a
pointwise/axiswise step has no render-side gate (D4: `checkPlan` already ran the nonlinearity checkers
under the plan's own table), so the claim that non-real storage never reaches the renderer rests on
the CHECKER alone: `nonlinDtypeFor` admits one real dtype per carrier, a Boolean slot is refused as
`dtypeNotAdmitted`, and mixed binary64/binary32 slots are refused at the graph level. -/

/-- `PreparedPlan` over `raw` with explicit input names and published slots (the shape
    `rejectsLocatedAt1` builds), for the multi-input scan donor. -/
def ntPreparedNamed (raw : RawEvalPlan) (inputs : Array SlotBinding) (published : Array TensorSlot) :
    Option PreparedPlan :=
  match checkPlan raw with
  | .error _ => none
  | .ok c => match checkBindings raw.inputSlots inputs with
    | .error _ => none
    | .ok requiredInputs =>
        (PreparedPlan.ofParts c
          { requiredInputs
          , materializedNames := published.map (fun slot => { name := "out", slot }) } []).toOption

def ntScanInputs : Array SlotBinding := #[{ name := "s0", slot := 0 }, { name := "x", slot := 1 }]

-- A scan at step 1 is still refused by `einsumOnly` and the evidence door with the located
-- `unsupportedStep 1`; `affineReference` now renders it as a `"kind": "scan"` record
-- (donor `scanRejectRaw`, the one plan whose scan the checker admits).
#guard match ntPreparedNamed scanRejectRaw ntScanInputs #[3, 2] with
  | some p =>
    (match renderAffinePlanNamed p with
      | .ok s => (s.splitOn "\"kind\": \"scan\"").length == 2
      | .error _ => false) &&
    (match generateNamed .einsumOnly p with | .error (.unsupportedStep 1) => true | _ => false) &&
    (match lowerCheckPlanToCandidate p with | .error (.unsupportedStep 1) => true | _ => false)
  | none => false

-- Scan refusal fixture (d): clone `scanRejectRaw`'s scan, change ONLY the state `initValue` to `.negInf`
-- and the step algebra to max-plus (the checker ties the two). Only rendering opts in.
def scanTropicalRaw : RawEvalPlan :=
  { scanRejectRaw with
    steps := #[PlanStep.local (.assign scanAssign)
              , PlanStep.scan
                  { scanPlanStep with
                    states := #[{ scanState with initValue := .negInf }]
                    stepBlock := { scanStepBlock with
                      steps := #[.assign { scanStepAssign with algebra := admittedAlgebraMax }] } }] }
run_cmd unless (match ntPreparedNamed scanTropicalRaw ntScanInputs #[3, 2] with
  | some p => (match renderAffinePlanNamed p with
      | .ok s => (s.splitOn "\"state_init\": [\"neg_inf\"]").length == 2
      | _ => false)
  | none => false) do throwError "MAX-T1-SCAN: rendering must accept checked max-plus"

run_cmd unless (match checkAssign idSigs { idAssign with algebra := admittedAlgebraMax } with
  | .ok c => (match checkJaxAssignSupport idSigs (some 7) c with
      | .error (.unsupportedAlgebra (some 7) _) => true | _ => false)
  | _ => false) do throwError "MAX-T1-DEFAULT: shared support must remain real-only"

-- The min-plus twin of `scanTropicalRaw`: the state starts at `.posInf` (the ordered-min identity)
-- and the step algebra is min-plus. The rendered scan record must carry `"pos_inf"`, and its step
-- node the `min_plus` keys and the tropical cast metadata on every read factor: without them the
-- runtime would run the node as REAL (multiply/add) and start the state at `0`, silently.
def scanMinRaw : RawEvalPlan :=
  { scanRejectRaw with
    steps := #[PlanStep.local (.assign scanAssign)
              , PlanStep.scan
                  { scanPlanStep with
                    states := #[{ scanState with initValue := .posInf }]
                    stepBlock := { scanStepBlock with
                      steps := #[.assign { scanStepAssign with algebra := admittedAlgebraMin }] } }] }

/-- The three record fragments a rendered min-plus scan must carry (state marker, node keys, and the
    cast metadata of the step node's two read factors), each counted exactly. -/
def minScanRendered (s : String) (marker : String) : Bool :=
  (s.splitOn marker).length == 2 &&
  (s.splitOn "\"algebra\": \"min_plus\", \"semantics\": \"ordered_min_plus_v1\"").length == 2 &&
  (s.splitOn "\"tag\": \"read\", \"bool_to_tropical\": False, \"real_to_bool\": False").length == 3

run_cmd unless (match ntPreparedNamed scanMinRaw ntScanInputs #[3, 2] with
  | some p => (match renderAffinePlanNamed p with
      | .ok s => minScanRendered s "\"state_init\": [\"pos_inf\"]"
      | _ => false)
  | none => false) do throwError "MAX-T1-SCAN-MIN: rendering must accept checked min-plus"

-- Node keys of a checked max-plus ASSIGNMENT (`TropicalDir.ofAlgebra?` routes them; the scan pins
-- above see only `state_init`): the record carries `"algebra": "max_plus", "semantics":
-- "ordered_max_plus_v1"` exactly once and the `bool_to_tropical` cast key on EACH of its two reads.
def maxPlusTwoReadAssign : AssignPlan :=
  { idAssign with
    terms := #[{ idAssign.terms[0]! with factors := #[.read idRead, .read idRead] }]
    algebra := admittedAlgebraMax }
run_cmd unless (match checkAssign idSigs maxPlusTwoReadAssign with
  | .ok c => (match renderAffineAssign idSigs c with
      | .ok s =>
        (s.splitOn "\"algebra\": \"max_plus\", \"semantics\": \"ordered_max_plus_v1\"").length == 2 &&
        (s.splitOn "\"bool_to_tropical\"").length == 3
      | .error _ => false)
  | .error _ => false) do throwError "MAX-T1-NODE-KEYS: a checked max-plus assignment must carry the max_plus tags once and bool_to_tropical on each read"

run_cmd unless (match checkAssign idSigs { idAssign with algebra := admittedAlgebraMin } with
  | .ok c => (match checkJaxAssignSupport idSigs (some 7) c with
      | .error (.unsupportedAlgebra (some 7) _) => true | _ => false)
  | _ => false) do throwError "MIN-T1-DEFAULT: shared support must refuse min-plus"

-- Binary32 twin: every scan slot `f32`, step algebra `admittedAlgebraF32Min`, the step-0 assign
-- `admittedAlgebraF32`. The record is the binary64 one (dtype is never emitted).
def scanMinRaw32 : RawEvalPlan :=
  { retag32Raw scanRejectRaw with
    steps := #[PlanStep.local (.assign (retag32Assign scanAssign))
              , PlanStep.scan
                  { scanPlanStep with
                    states := #[{ scanState with initValue := .posInf }]
                    baseBlock := { scanBaseBlock with tensorSigs := retag32Sigs scanBaseBlock.tensorSigs }
                    stepBlock := { scanStepBlock with
                      tensorSigs := retag32Sigs scanStepBlock.tensorSigs
                      steps := #[.assign { scanStepAssign with algebra := admittedAlgebraF32Min }] } }] }
def scanMinRaw32Renders : Bool :=
  match ntPreparedNamed scanMinRaw32 ntScanInputs #[3, 2] with
  | some p => p.plan.storageKind == .float32 && (match renderAffinePlanNamed p with
      | .ok s => minScanRendered s "\"state_init\": [\"pos_inf\"]"
      | _ => false)
  | none => false
run_cmd unless scanMinRaw32Renders do
  throwError "MIN-T1-SCAN-F32: rendering must accept checked binary32 min-plus"

-- Mixed directions in ONE scan: state 0 = `S` max-plus (`.negInf`, the `scanTropicalRaw` step) and
-- state 1 = `R` (outer slot 4) min-plus (`.posInf`), stepped `R[l+1] := min(X[l], R[l])`. The
-- `state_init` markers are per state, in state order; a trigger on `.negInf` alone, or a marker that
-- maps every non-`zero` init to one string, renders `"zero"` or `"neg_inf"` for `R`.
def scanMixedRaw : RawEvalPlan :=
  { scanRejectRaw with
    tensorSigs := scanRejectSigs.push { shape := #[3], dtype := .f64 }
    steps := #[PlanStep.local (.assign scanAssign)
              , PlanStep.scan
                  { scanPlanStep with
                    states := #[{ scanState with initValue := .negInf }
                              , { scanState with destSlot := 4, initValue := .posInf }]
                    -- one base output per state (an output feeds at most one state write)
                    baseBlock := { scanBaseBlock with
                      tensorSigs := #[{ shape := #[], dtype := .f64 }, { shape := #[], dtype := .f64 }]
                      inputs := #[0, 1], outputs := #[0, 1] }
                    baseCaptures := #[scanBaseCapture, { inputSlot := 1, source := .external 0 }]
                    baseWrites := #[scanBaseWrite, { scanBaseWrite with outputSlot := 1, stateIndex := 1 }]
                    stepBlock := { scanStepBlock with
                      tensorSigs := scanStepBlock.tensorSigs ++
                        #[{ shape := #[3], dtype := .f64 }, { shape := #[], dtype := .f64 }]
                      inputs := #[0, 1, 3]
                      steps := #[.assign { scanStepAssign with algebra := admittedAlgebraMax }
                               , .assign { scanStepAssign with
                                   destinationSlot := 4, algebra := admittedAlgebraMin
                                   terms := #[scanTermX, { scanTermS with
                                     factors := #[.read { scanStepReadS with sourceSlot := 3 }] }] }]
                      outputs := #[2, 4] }
                    stepCaptures := #[scanStepCaptureX, scanStepCaptureS, { inputSlot := 3, source := .state 1 }]
                    stepWrites := #[scanStepWrite, { scanStepWrite with outputSlot := 4, stateIndex := 1 }] }] }
run_cmd unless (match ntPreparedNamed scanMixedRaw ntScanInputs #[3, 2, 4] with
  | some p => (match renderAffinePlanNamed p with
      | .ok s => (s.splitOn "\"state_init\": [\"neg_inf\", \"pos_inf\"]").length == 2 &&
          (s.splitOn "\"algebra\": \"max_plus\", \"semantics\": \"ordered_max_plus_v1\"").length == 2 &&
          (s.splitOn "\"algebra\": \"min_plus\", \"semantics\": \"ordered_min_plus_v1\"").length == 2
      | _ => false)
  | none => false) do throwError "MIN-T1-SCAN-MIXED: a max-plus and a min-plus state render per state"

-- The min-plus twin of `MAX-T1-NODE-KEYS` (clone of `maxPlusTwoReadAssign`, only the algebra changed):
-- the record carries `"algebra": "min_plus", "semantics": "ordered_min_plus_v1"` exactly once and the
-- `bool_to_tropical` cast key on EACH of its two reads.
def minPlusTwoReadAssign : AssignPlan :=
  { idAssign with
    terms := #[{ idAssign.terms[0]! with factors := #[.read idRead, .read idRead] }]
    algebra := admittedAlgebraMin }
run_cmd unless (match checkAssign idSigs minPlusTwoReadAssign with
  | .ok c => (match renderAffineAssign idSigs c with
      | .ok s =>
        (s.splitOn "\"algebra\": \"min_plus\", \"semantics\": \"ordered_min_plus_v1\"").length == 2 &&
        (s.splitOn "\"bool_to_tropical\"").length == 3
      | .error _ => false)
  | .error _ => false) do throwError "MIN-T2-NODE-KEYS: a checked min-plus assignment must carry the min_plus tags once and bool_to_tropical on each read"

-- Write-index backstop on a hand-built out-of-range write (state `[3]`, bias 3): located error, no
-- table. Accept neighbour: the same write with bias 2 places at 2.
#guard (match buildScanWriteIndex 4 0 [3] [] { scanStepWrite with map := { coeffs := #[#[]], bias := #[3] } } [[]] with
    | .error (.scanWriteOutOfRange 4 0 [3]) => true | _ => false) &&
  (buildScanWriteIndex 4 0 [3] [] { scanStepWrite with map := { coeffs := #[#[]], bias := #[2] } } [[]]).toOption
    == some #[2]

-- Collision backstop on a hand-built write (state `[3]`, output shape `[2]`): the map `oc ↦ 0·oc + 1`
-- sends both output coordinates to cell 1 (located error with the offset); the injective map
-- `oc ↦ oc + 1` renders `#[1, 2]`. The same colliding map over TWO step contexts is still an error
-- (per-step slice), while a map that collides only ACROSS steps (`ctx ↦ ctx`, output rank 0) renders.
#guard (match buildScanWriteIndex 4 0 [3] [2] { scanStepWrite with map := { coeffs := #[#[0]], bias := #[1] } } [[]] with
    | .error (.scanWriteCollision 4 0 1) => true | _ => false) &&
  (match buildScanWriteIndex 4 0 [3] [2] { scanStepWrite with map := { coeffs := #[#[0, 0]], bias := #[1] } } [[0], [1]] with
    | .error (.scanWriteCollision 4 0 1) => true | _ => false) &&
  (buildScanWriteIndex 4 0 [3] [2] { scanStepWrite with map := { coeffs := #[#[1]], bias := #[1] } } [[]]).toOption
    == some #[1, 2] &&
  (buildScanWriteIndex 4 0 [3] [] { scanStepWrite with map := { coeffs := #[#[0]], bias := #[1] } } [[0], [1]]).toOption
    == some #[1, 1]

-- Accept neighbour: clone `scanRejectRaw`, replace ONLY step 1 (the scan) with a pointwise step into
-- the same slot 2. The plan stays checked and `affineReference` now renders it, so the refusal above
-- is attributable to the scan and not to the surrounding plan.
#guard match ntPreparedNamed
    { scanRejectRaw with
      steps := #[PlanStep.local (.assign scanAssign)
                , PlanStep.local (.pointwise { sourceSlot := 3, destinationSlot := 2, shape := #[3], fn := .relu })] }
    ntScanInputs #[2] with
  | some p => (renderAffinePlanNamed p).toOption.isSome
  | none => false

-- Non-real storage: clone `ntPointwiseRaw` / `ntPlainRaw`, change ONLY the signature table. A Boolean
-- slot is refused by the nonlinearity checker itself (destination slot reported first), so no
-- `CheckedEvalPlan` exists for the renderer to see; mixed f64/f32 slots are refused at graph level.
-- The unchanged plans render (guards above), so each refusal is attributable to the dtype alone.
#guard (match checkPlan { ntPointwiseRaw with tensorSigs := #[{ shape := #[3], dtype := .bool }, { shape := #[3], dtype := .bool }] } with
    | .error (Located.mk [.node 0] (.nonlin (.dtypeNotAdmitted 1 .bool))) => true | _ => false) &&
  (match checkPlan { ntPlainRaw with tensorSigs := #[{ shape := #[2, 3], dtype := .bool }, { shape := #[2, 3], dtype := .bool }] } with
    | .error (Located.mk [.node 0] (.nonlin (.dtypeNotAdmitted 1 .bool))) => true | _ => false) &&
  (match checkPlan { ntPointwiseRaw with tensorSigs := #[{ shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f32 }] } with
    | .error (Located.mk [] (.plan (.mixedStorageKinds 1 .f64 .f32))) => true | _ => false) &&
  (match checkPlan { ntPlainRaw with tensorSigs := #[{ shape := #[2, 3], dtype := .f64 }, { shape := #[2, 3], dtype := .f32 }] } with
    | .error (Located.mk [] (.plan (.mixedStorageKinds 1 .f64 .f32))) => true | _ => false)

/-! ### Boolean-reach emitter pins — Iverson include tables (`.booleanReach`)

Donor: `idIversonAssign` (`Y[i] := X[i] · [0 = 0]`, the Slice 5.4 fixture). An Iverson factor lowers to a
static include table in a Boolean-algebra node and, since the Iverson lift, in real and max-plus nodes too. The table itself is decided by `iversonIncludeTable` (the dense
worker's `evalPosBool` over `allCoords iterationShape`); the `scan` side is pinned in
`ScanAffineEmitTest.lean` (`reachProg`, the step-dependent `[j ≤ l]` toy). -/

private def bbSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .bool }, { shape := #[3], dtype := .bool } ]

private def withAlgebra (a : AssignPlan) (alg : ContractionAlgebra) : AssignPlan := { a with algebra := alg }

-- Accept: Boolean algebra over Boolean signatures renders the donor with its read tagged and its Iverson
-- lowered (`[0 = 0]` holds at all three coordinates). Since the Iverson lift the identical factor in a real
-- sum-product node (`idSigs`) and in a max-plus node (the same assignment under `admittedAlgebraMax`)
-- is rendered too, with the same include table (and the max-plus node carries its algebra tags).
#guard (match checkAssign bbSigs (withAlgebra idIversonAssign admittedAlgebraBool) with
    | .error _ => false
    | .ok c => match renderAffineAssign bbSigs c with
      | .error _ => false
      | .ok s =>
        let has := fun (sub : String) => (s.splitOn sub).length == 2
        has "\"algebra\": \"boolean\", \"semantics\": \"ordered_boolean_v1\"" &&
        has "{\"tag\": \"iverson\", \"include\": [1, 1, 1]}" &&
        has "\"tag\": \"read\", \"real_to_bool\": False") &&
  (match checkAssign idSigs idIversonAssign with
    | .error _ => false
    | .ok c => match renderAffineAssign idSigs c with
      | .error _ => false
      | .ok s =>
        let has := fun (sub : String) => (s.splitOn sub).length == 2
        has "{\"tag\": \"iverson\", \"include\": [1, 1, 1]}" &&
        !(has "\"algebra\"")) &&
  (match checkAssign idSigs (withAlgebra idIversonAssign admittedAlgebraMax) with
    | .error _ => false
    | .ok c => match renderAffineAssign idSigs c with
      | .error _ => false
      | .ok s =>
        let has := fun (sub : String) => (s.splitOn sub).length == 2
        has "\"algebra\": \"max_plus\", \"semantics\": \"ordered_max_plus_v1\"" &&
        has "{\"tag\": \"iverson\", \"include\": [1, 1, 1]}")

/-- `D[i, j] := [pred]` on a 3 x 4 grid: a Boolean destination, one Iverson factor and no read. The
    include table is therefore the predicate's truth table over `(i, j)` in row-major (`allCoords`)
    order. -/
private def gridAssign (pred : PosBoolExpr) (alg : ContractionAlgebra) : AssignPlan :=
  { contextShape := #[], destinationSlot := 0, outputShape := #[3, 4]
  , terms := #[{ iterationShape := #[3, 4], contextPos := #[], outputPos := #[0, 1], reductionPos := #[]
               , factors := #[.iverson pred] }]
  , algebra := alg }

private def gridSigs (dt : ScalarDType) : Array TensorSignature := #[ { shape := #[3, 4], dtype := dt } ]

private def gridI : PosPredArith := .affine ⟨#[1, 0], 0⟩        -- i
private def gridJm1 : PosPredArith := .affine ⟨#[0, 1], -1⟩     -- j - 1
private def gridJ : PosPredArith := .affine ⟨#[0, 1], 0⟩        -- j
private def gridC (n : Int) : PosPredArith := .affine ⟨#[0, 0], n⟩

/-- One pin: the Boolean node emits `table` EXACTLY (through the renderer, and through
    `iversonIncludeTable` directly), and the same predicate in a real node emits the same table. -/
private def gridPin (pred : PosBoolExpr) (table : List Nat) : Bool :=
  (match checkAssign (gridSigs .bool) (gridAssign pred admittedAlgebraBool) with
    | .error _ => false
    | .ok c => match renderAffineAssign (gridSigs .bool) c with
      | .error _ => false
      | .ok s => (s.splitOn ("{\"tag\": \"iverson\", \"include\": " ++ pyNatListLit table.toArray ++ "}")).length == 2) &&
  (iversonIncludeTable 0 0 0 #[3, 4] pred).toOption == some table.toArray &&
  (match checkAssign (gridSigs .f64) (gridAssign pred admittedAlgebra) with
    | .error _ => false
    | .ok c => match renderAffineAssign (gridSigs .f64) c with
      | .error _ => false
      | .ok s => (s.splitOn ("{\"tag\": \"iverson\", \"include\": " ++ pyNatListLit table.toArray ++ "}")).length == 2)

-- One table per `PosBoolExpr` family. Every expected table below was computed by an INDEPENDENT python
-- enumeration of the predicate over the grid (`i` in 0..2 outer, `j` in 0..3 inner) and agrees with the
-- emitted one. The six relations compare `i` with `j - 1` (a bias and a negative value are exercised).
#guard gridPin (.rel .lt gridI gridJm1) [0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0]
#guard gridPin (.rel .le gridI gridJm1) [0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1]
#guard gridPin (.rel .eq gridI gridJm1) [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]
#guard gridPin (.rel .ne gridI gridJm1) [1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0]
#guard gridPin (.rel .ge gridI gridJm1) [1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1]
#guard gridPin (.rel .gt gridI gridJm1) [1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0]
-- `mul`: i * j = 2 (so a `+` for `*` would give i + j = 2, a different table).
#guard gridPin (.rel .eq (.mul gridI gridJ) (gridC 2)) [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0]
-- `iabs`: |i - j| = 1.
#guard gridPin (.rel .eq (.iabs (.affine ⟨#[1, -1], 0⟩)) (gridC 1)) [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1]
-- `and` / `or` / `not`: (i <= j) and (j <= 2); (i = 0) or (j = 3); not (i < j).
#guard gridPin (.and (.rel .le gridI gridJ) (.rel .le gridJ (gridC 2))) [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0]
#guard gridPin (.or (.rel .eq gridI (gridC 0)) (.rel .eq gridJ (gridC 3))) [1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1]
#guard gridPin (.not (.rel .lt gridI gridJ)) [1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0]
-- `ieq`: i + j = 3.
#guard gridPin (.ieq (.affine ⟨#[1, 1], 0⟩) (gridC 3)) [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]

-- Backstop: `iversonIncludeTable` on a predicate whose affine width disagrees with the iteration shape
-- (here rank 2) is the located `iversonPredicateFailed`, wherever the bad leaf sits, for a leaf that is
-- too wide and one that is too narrow; no table is built. Accept neighbour: the same call on a width-2
-- predicate (`i = j` on 2 x 2) returns `[1, 0, 0, 1]`. A checked plan never reaches this (`checkAssign`
-- rejects the width mismatch), so the backstop is exercised directly on the helper.
private def widthOk : PosBoolExpr := .rel .eq (.affine ⟨#[1, 0], 0⟩) (.affine ⟨#[0, 1], 0⟩)
private def widthWide : PosBoolExpr := .rel .eq (.affine ⟨#[1, 0, 0], 0⟩) (.affine ⟨#[0, 1], 0⟩)
private def widthNarrow : PosBoolExpr := .rel .eq (.affine ⟨#[1, 0], 0⟩) (.affine ⟨#[0], 0⟩)

#guard (iversonIncludeTable 4 5 6 #[2, 2] widthOk).toOption == some #[1, 0, 0, 1] &&
  rejectedWith (.iversonPredicateFailed 4 5 6) (iversonIncludeTable 4 5 6 #[2, 2] widthWide) &&
  rejectedWith (.iversonPredicateFailed 4 5 6) (iversonIncludeTable 4 5 6 #[2, 2] widthNarrow) &&
  rejectedWith (.iversonPredicateFailed 4 5 6) (iversonIncludeTable 4 5 6 #[2, 2] (.and widthOk widthWide)) &&
  rejectedWith (.iversonPredicateFailed 4 5 6) (iversonIncludeTable 4 5 6 #[2, 2] (.not widthWide))

-- The render path's scatter gate runs under `.booleanReach`, not `.maxPlus` (found by mutation L2 of
-- `papers/tropical_scatter_mutations.json`: every other guard reads a REAL-source or tropical scatter,
-- which `.maxPlus` admits too): a real-destination scatter reading a Boolean source renders only under
-- `.booleanReach` (`.maxPlus` refuses it as `sourceDType`, see `ExecutableTest`'s scatter-gate block).
#guard (match checkScatter boolSourceSigs
    { compute := idAssign, destShape := #[3], outCoeffs := #[#[1]], outBias := #[0] } with
  | .error _ => false
  | .ok cs => (match requireJaxScatterSupport boolSourceSigs 0 cs with | .ok () => true | _ => false))

-- The renderer APPLIES the scatter gate (every other end-to-end guard here renders with or without it, so this
-- one must refuse): a scatter
-- whose compute half reads a REAL source into a Boolean destination without the cast flag, which the gate refuses under every
-- profile, fails to render with the located `unsupportedSourceDType`. Donor: `idScatter`'s plan with the
-- destination slot Boolean and the compute algebra Boolean (the scatter checker admits it).
def boolDestRealSrcScatterRaw : RawEvalPlan :=
  { tensorSigs := #[ { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .bool } ]
    inputSlots := #[0]
    steps := #[PlanStep.local (.scatter
      { compute := { idAssign with algebra := admittedAlgebraBool }
        destShape := #[3], outCoeffs := #[#[1]], outBias := #[0] })] }

#guard (match checkPlan boolDestRealSrcScatterRaw with
  | .error _ => false
  | .ok c => rejectedWith (.unsupportedSourceDType (some 0) 0 0 .f64) (renderAffinePlanPositional c))

-- A scatter whose compute half reads through a unary function renders: the renderer opts into the
-- unary read for a scatter as for an assignment, and the record carries the `"unary"` key. Donor: the
-- real identity scatter (`idAssign` compute half) with the read's `unary` set; the accept neighbour is the
-- same plan without the unary, whose record has no `"unary"` key.
def unaryScatterRaw : RawEvalPlan :=
  { tensorSigs := idSigs, inputSlots := #[0]
    steps := #[PlanStep.local (.scatter
      { compute := { idAssign with terms := #[{ idAssign.terms[0]! with factors := #[.read unaryRead] }] }
        destShape := #[3], outCoeffs := #[#[1]], outBias := #[0] })] }

def plainScatterRaw : RawEvalPlan :=
  { unaryScatterRaw with steps := #[PlanStep.local (.scatter
      { compute := idAssign, destShape := #[3], outCoeffs := #[#[1]], outBias := #[0] })] }

#guard (match checkPlan unaryScatterRaw, checkPlan plainScatterRaw with
  | .ok u, .ok p =>
      (match renderAffinePlanPositional u, renderAffinePlanPositional p with
       | .ok tu, .ok tp => (tu.splitOn "\"unary\": \"exp\"").length == 2 && (tp.splitOn "\"unary\"").length == 1
       | _, _ => false)
  | _, _ => false)

/-! ## `PyLit` and `PlanRec` (D6)

`print` is the one writer of Python punctuation; the records fix key order and the conditional keys the
runtime depends on. Both are total, so none of these can fail by an `Except`. -/

-- `print`: one-element tuple keeps its comma, the empty tuple and list are bare, `True`/`False`,
-- a leading `-`, escaped quotes, and `", "` / `": "` as the only separators.
#guard (PyLit.tuple [.int 2]).print == "(2,)"
#guard (PyLit.tuple []).print == "()"
#guard (PyLit.tuple [.int 2, .int 1]).print == "(2, 1)"
#guard (PyLit.list []).print == "[]"
#guard (PyLit.bools #[true, false]).print == "[True, False]"
#guard (PyLit.int (-3)).print == "-3"
#guard (PyLit.str "a\"b").print == "\"a\\\"b\""
#guard (PyLit.dict [("k", .int 1), ("l", .nats #[2, 3])]).print == "{\"k\": 1, \"l\": [2, 3]}"
#guard pyShapeTuple #[2] == "(2,)" && pyNatListLit #[] == "[]"
-- a table is one list of hundreds of thousands of entries: printing it must not recurse per item.
-- 12,888,890 digits + 1,999,999 separators of two characters + 2 brackets (a one-million list does
-- not overflow a per-item recursion here; two million does).
#guard (pyNatListLit (List.range 2000000).toArray).length == 16888890

private def recAssign (semiring : Option (String × String)) : AssignRec :=
  { dest := 1, outputShape := #[2], terms := #[], semiring }

-- an assignment node has no `"kind"`; a real node has no semiring keys; `"context_pos"` comes last.
#guard (NodeRec.assign (recAssign none) none).encode.print ==
  "{\"dest\": 1, \"output_shape\": [2], \"terms\": []}"
#guard (NodeRec.assign (recAssign (some ("max_plus", "ordered_max_plus_v1"))) (some #[0])).encode.print ==
  "{\"dest\": 1, \"output_shape\": [2], \"terms\": [], \"algebra\": \"max_plus\", " ++
  "\"semantics\": \"ordered_max_plus_v1\", \"context_pos\": [0]}"
-- a scatter's `"kind"` comes first and its `"context_pos"` after `"dest_flat_index"`.
#guard (NodeRec.scatter (recAssign none) #[3] #[0, 2] (some #[0])).encode.print ==
  "{\"kind\": \"scatter\", \"dest\": 1, \"output_shape\": [2], \"terms\": [], " ++
  "\"dest_shape\": [3], \"dest_flat_index\": [0, 2], \"context_pos\": [0]}"
-- an unmasked axiswise step has no `"include"`; the rank marker needs a table and a nonzero rank.
#guard (NodeRec.axiswise 0 1 #[2] 0 "softmax" none 1).encode.print ==
  "{\"kind\": \"axiswise\", \"source\": 0, \"dest\": 1, \"shape\": [2], \"axis_pos\": 0, " ++
  "\"fn\": \"softmax\"}"
#guard (NodeRec.axiswise 0 1 #[2] 0 "softmax" (some #[1, 0]) 0).encode.print ==
  "{\"kind\": \"axiswise\", \"source\": 0, \"dest\": 1, \"shape\": [2], \"axis_pos\": 0, " ++
  "\"fn\": \"softmax\", \"include\": [1, 0]}"
#guard (NodeRec.axiswise 0 1 #[2] 0 "softmax" (some #[1, 0]) 2).encode.print ==
  "{\"kind\": \"axiswise\", \"source\": 0, \"dest\": 1, \"shape\": [2], \"axis_pos\": 0, " ++
  "\"fn\": \"softmax\", \"include\": [1, 0], \"mask_context_rank\": 2}"
-- a read factor's cast keys: none (real), tag + both flags (tropical), tag + one flag (Boolean).
#guard (FactorRec.read 0 #[1] #[true] none none).encode.print ==
  "{\"source_slot\": 0, \"safe_index\": [1], \"mask\": [True]}"
#guard (FactorRec.read 0 #[1] #[true] (some "log") (some (.tropical true))).encode.print ==
  "{\"source_slot\": 0, \"safe_index\": [1], \"mask\": [True], \"unary\": \"log\", " ++
  "\"tag\": \"read\", \"bool_to_tropical\": True, \"real_to_bool\": False}"
#guard (FactorRec.read 0 #[1] #[true] none (some (.boolean false))).encode.print ==
  "{\"source_slot\": 0, \"safe_index\": [1], \"mask\": [True], \"tag\": \"read\", " ++
  "\"real_to_bool\": False}"
-- a capture names an outer slot (`"external"`) or a state (`"state"`); a write names its slots and table.
#guard (CaptureRec.encode { inputSlot := 1, source := .external 0 }).print ==
  "{\"input_slot\": 1, \"external\": 0}"
#guard (CaptureRec.encode { inputSlot := 1, source := .state 2 }).print ==
  "{\"input_slot\": 1, \"state\": 2}"
#guard (WriteRec.encode { outputSlot := 1, state := 0, index := #[4, 5] }).print ==
  "{\"output_slot\": 1, \"state\": 0, \"index\": [4, 5]}"

private def recScan (stateInit : Option (Array String)) : ScanRec :=
  { dests := #[1], stateShapes := #[#[2]], stateInit, stepCount := 6, stepExtents := #[2, 3],
    base := { numSlots := 2, inputSlots := #[0], nodes := #[] }
    baseCaptures := #[{ inputSlot := 0, source := .external 0 }], baseWrites := #[]
    step := { numSlots := 2, inputSlots := #[0], nodes := #[] }
    stepCaptures := #[], stepWrites := #[] }

-- a scan carries `"state_init"` with its `"semantics"` marker only when a state does not start at zero.
#guard (recScan none).encode.print ==
  "{\"kind\": \"scan\", \"dests\": [1], \"state_shapes\": [[2]], \"step_count\": 6, \"step_extents\": [2, 3], " ++
  "\"base\": {\"num_slots\": 2, \"input_slots\": [0], \"nodes\": []}, " ++
  "\"base_captures\": [{\"input_slot\": 0, \"external\": 0}], \"base_writes\": [], " ++
  "\"step\": {\"num_slots\": 2, \"input_slots\": [0], \"nodes\": []}, " ++
  "\"step_captures\": [], \"step_writes\": []}"
#guard (recScan (some #["neg_inf"])).encode.print ==
  "{\"kind\": \"scan\", \"dests\": [1], \"state_shapes\": [[2]], \"state_init\": [\"neg_inf\"], " ++
  "\"semantics\": \"ordered_scan_v1\", \"step_count\": 6, \"step_extents\": [2, 3], " ++
  "\"base\": {\"num_slots\": 2, \"input_slots\": [0], \"nodes\": []}, " ++
  "\"base_captures\": [{\"input_slot\": 0, \"external\": 0}], \"base_writes\": [], " ++
  "\"step\": {\"num_slots\": 2, \"input_slots\": [0], \"nodes\": []}, " ++
  "\"step_captures\": [], \"step_writes\": []}"
-- a plan's bindings sit between its input slots and its nodes, as `(name, slot)` tuples.
#guard (PlanRec.encode { block := { numSlots := 2, inputSlots := #[0], nodes := #[] }
                         storage := .float64, inputShapes := #[#[2]]
                         bindings := some (#[("x", 0)], #[]) }).print ==
  "{\"num_slots\": 2, \"input_slots\": [0], \"storage\": \"float64\", \"input_shapes\": [[2]], " ++
  "\"required_inputs\": [(\"x\", 0)], " ++
  "\"materialized\": [], \"nodes\": []}"
-- The binary32 record names its storage and the checked shape of its one input, read from the plan.
#guard (match f32NonemptyPrepared? with
  | some p => (((renderAffinePlanNamed p).toOption.getD "").splitOn
      "\"storage\": \"float32\", \"input_shapes\": [[2]], \"required_inputs\"").length == 2
  | none => false)

-- `input_shapes` is read by SLOT, not by position: clone `ntPlainRaw`, give it a third slot of another
-- shape and make the inputs `#[0, 2]` (slot 0 shaped `[2, 3]`, slot 2 shaped `[3]`; slot 1, the written
-- slot between them, is `[2, 3]`). The checker requires ascending input slots, so slot order is position order.
#guard (((ntRender { ntPlainRaw with
      tensorSigs := #[ { shape := #[2, 3], dtype := .f64 }, { shape := #[2, 3], dtype := .f64 }
                     , { shape := #[3], dtype := .f64 } ]
      , inputSlots := #[0, 2] }).getD "").splitOn
    "\"input_slots\": [0, 2], \"storage\": \"float64\", \"input_shapes\": [[2, 3], [3]], \"nodes\"").length == 2

/-! ### `einsumOnly` broadcasts a term that lacks an output axis

`S[q, k] := Q[q, d] · K[k, d] + b[k]` has a second term that reads no `q`. `jnp.einsum` cannot name an
output label that is on no operand, so such a term is einsum'd over the labels it covers and then
reshaped (a `1` at each uncovered output position) and broadcast to the term's output shape. The
reshape is required: bare numpy broadcasting aligns trailing axes, so it is silently wrong whenever the
uncovered axis is not the leading one (and a transposed result when the extents happen to be equal).
An uncovered REDUCTION position stays refused. The coverage verdict is pinned in `ExecutableTest`. -/

private def hasText (s sub : String) : Bool := (s.splitOn sub).length == 2

/-- The `einsumOnly` module text of a one-assignment plan; `none` when the plan does not prepare or
    the generator refuses it. -/
private def bcText (sigs : Array TensorSignature) (inputSlots : Array Nat) (a : AssignPlan) :
    Option String :=
  let raw : RawEvalPlan :=
    { tensorSigs := sigs, inputSlots, steps := #[PlanStep.local (.assign a)] }
  let inputs := inputSlots.map (fun s => ({ name := s!"in{s}", slot := s } : SlotBinding))
  match preparedOf raw inputs #[{ name := "y", slot := a.destinationSlot }] with
  | some p => (generateNamed .einsumOnly p).toOption
  | none => none

private def bcRead (slot : Nat) (row : Array Int) (src : Array Nat) : ReadPlan :=
  { sourceSlot := slot, map := { coeffs := #[row], bias := #[0] }
  , sourceShape := src, oobPolicy := .zeroPad }

private def bcReadRows (slot : Nat) (rows : Array (Array Int)) (src : Array Nat) : ReadPlan :=
  { sourceSlot := slot, map := { coeffs := rows, bias := rows.map (fun _ => 0) }
  , sourceShape := src, oobPolicy := .zeroPad }

private def bcTerm (iter out red : Array Nat) (fs : Array ReadPlan) : TermPlan :=
  { iterationShape := iter, contextPos := #[], outputPos := out, reductionPos := red
  , factors := fs.map .read }

private def bcAssign (dest : Nat) (outShape : Array Nat) (terms : Array TermPlan) : AssignPlan :=
  { contextShape := #[], destinationSlot := dest, outputShape := outShape, terms
  , algebra := admittedAlgebra }

private def f64Sig (shape : Array Nat) : TensorSignature := { shape, dtype := .f64 }

-- scores + bias (two terms; Q = slot 0, K = slot 1, b = slot 2, S = slot 3): term 0 is complete and
-- keeps today's text byte for byte; term 1 is `b[k]`, which reads no `q`.
private def bcScoresSigs : Array TensorSignature :=
  #[f64Sig #[2, 2], f64Sig #[3, 2], f64Sig #[3], f64Sig #[2, 3]]
private def bcScores : AssignPlan :=
  bcAssign 3 #[2, 3]
    #[ bcTerm #[2, 3, 2] #[0, 1] #[2]
         #[bcReadRows 0 #[#[1, 0, 0], #[0, 0, 1]] #[2, 2], bcReadRows 1 #[#[0, 1, 0], #[0, 0, 1]] #[3, 2]]
     , bcTerm #[2, 3] #[0, 1] #[] #[bcRead 2 #[0, 1] #[3]] ]

#guard (match bcText bcScoresSigs #[0, 1, 2] bcScores with
  | some s => hasText s "n0_term0 = jnp.einsum(\"ac,bc->ab\", slots[0], slots[1], optimize=False)" &&
      hasText s ("n0_term1 = jnp.broadcast_to(jnp.einsum(\"b->b\", slots[2], optimize=False)" ++
        ".reshape((1, 3)), (2, 3))") &&
      hasText s "slots[3] = n0_term0 + n0_term1"
  | none => false)

-- trailing uncovered position, EQUAL extents (`Y[q, k] := a[q]`, q = k = 2): without the reshape
-- numpy would align `a` with `k` and return the transpose.
private def bcTrailSigs : Array TensorSignature := #[f64Sig #[2], f64Sig #[2, 2]]
private def bcTrail : AssignPlan :=
  bcAssign 1 #[2, 2] #[bcTerm #[2, 2] #[0, 1] #[] #[bcRead 0 #[1, 0] #[2]]]

#guard (match bcText bcTrailSigs #[0] bcTrail with
  | some s => hasText s ("n0_term0 = jnp.broadcast_to(jnp.einsum(\"a->a\", slots[0], optimize=False)" ++
      ".reshape((2, 1)), (2, 2))")
  | none => false)

-- two uncovered output positions, both leading (`Y[p, q, k] := b[k]`).
private def bcTwoSigs : Array TensorSignature := #[f64Sig #[3], f64Sig #[2, 2, 3]]
private def bcTwo : AssignPlan :=
  bcAssign 1 #[2, 2, 3] #[bcTerm #[2, 2, 3] #[0, 1, 2] #[] #[bcRead 0 #[0, 0, 1] #[3]]]

#guard (match bcText bcTwoSigs #[0] bcTwo with
  | some s => hasText s ("n0_term0 = jnp.broadcast_to(jnp.einsum(\"c->c\", slots[0], optimize=False)" ++
      ".reshape((1, 1, 3)), (2, 2, 3))")
  | none => false)

-- an uncovered position BETWEEN two covered ones (`Y[p, q, k] := a[p] · c[k]`).
private def bcMidSigs : Array TensorSignature := #[f64Sig #[2], f64Sig #[3], f64Sig #[2, 2, 3]]
private def bcMid : AssignPlan :=
  bcAssign 2 #[2, 2, 3]
    #[bcTerm #[2, 2, 3] #[0, 1, 2] #[] #[bcRead 0 #[1, 0, 0] #[2], bcRead 1 #[0, 0, 1] #[3]]]

#guard (match bcText bcMidSigs #[0, 1] bcMid with
  | some s => hasText s ("n0_term0 = jnp.broadcast_to(jnp.einsum(\"a,c->ac\", slots[0], slots[1], " ++
      "optimize=False).reshape((2, 1, 3)), (2, 2, 3))")
  | none => false)

-- an uncovered output position AND a contraction in one term (`Y[q, k] := K[k, d] · x[d]`).
private def bcMixSigs : Array TensorSignature := #[f64Sig #[3, 2], f64Sig #[2], f64Sig #[2, 3]]
private def bcMix : AssignPlan :=
  bcAssign 2 #[2, 3]
    #[bcTerm #[2, 3, 2] #[0, 1] #[2]
        #[bcReadRows 0 #[#[0, 1, 0], #[0, 0, 1]] #[3, 2], bcRead 1 #[0, 0, 1] #[2]]]

#guard (match bcText bcMixSigs #[0, 1] bcMix with
  | some s => hasText s ("n0_term0 = jnp.broadcast_to(jnp.einsum(\"bc,c->b\", slots[0], slots[1], " ++
      "optimize=False).reshape((1, 3)), (2, 3))")
  | none => false)

-- the broadcasts also render through the standalone door (`lowerAssign`), not only the plan-level one.
#guard einsumRenders bcTrailSigs bcTrail
#guard einsumRenders bcTwoSigs bcTwo
#guard einsumRenders bcMidSigs bcMid
#guard einsumRenders bcMixSigs bcMix

-- an uncovered REDUCTION is still refused, located at the reduction position even when an uncovered
-- OUTPUT position comes first (`Y[q] := Σ_j c`, positions q = 0 uncovered output, j = 1 uncovered reduction).
private def bcScalarSigs : Array TensorSignature := #[f64Sig #[], f64Sig #[2]]
private def bcRedMix : AssignPlan :=
  bcAssign 1 #[2] #[bcTerm #[2, 2] #[0] #[1] #[bcReadRows 0 #[] #[]]]

#guard einsumRenderRejects bcScalarSigs bcRedMix (.uncoveredPosition 0 0 1)

-- a rank-0 output has nothing to broadcast: its uncovered position is a reduction.
private def bcRank0Sigs : Array TensorSignature := #[f64Sig #[], f64Sig #[]]
private def bcRank0 : AssignPlan :=
  bcAssign 1 #[] #[bcTerm #[2] #[] #[0] #[bcReadRows 0 #[] #[]]]

#guard einsumRenderRejects bcRank0Sigs bcRank0 (.uncoveredPosition 0 0 0)

-- priority: an uncovered output position does not hide a label-extent mismatch (`Y[q, k] := b[k]` with
-- `b` of extent 2 against `k` of extent 3), and the SAME term with extent 3 renders.
private def bcPadSigs (srcExtent : Nat) : Array TensorSignature :=
  #[f64Sig #[srcExtent], f64Sig #[2, 3]]
private def bcPad (srcExtent : Nat) : AssignPlan :=
  bcAssign 1 #[2, 3] #[bcTerm #[2, 3] #[0, 1] #[] #[bcRead 0 #[0, 1] #[srcExtent]]]

#guard einsumRenderRejects (bcPadSigs 2) (bcPad 2) (.labelExtentMismatch 0 0 0 0 1 2 (some 3))
#guard einsumRenders (bcPadSigs 3) (bcPad 3)

-- `outputPos` need not ascend: `Y[k, q] := a[q]` has `outputPos = #[1, 0]` over iteration `[q = 2, k = 3]`,
-- so the uncovered position (1, `k`) comes FIRST in output order. `reshape` and `target` follow
-- `outputPos`, not position order: `(1, 2)` and `(3, 2)`, not `(2, 1)`.
private def bcPermSigs : Array TensorSignature := #[f64Sig #[2], f64Sig #[3, 2]]
private def bcPerm : AssignPlan :=
  bcAssign 1 #[3, 2] #[bcTerm #[2, 3] #[1, 0] #[] #[bcRead 0 #[1, 0] #[2]]]

#guard (match bcText bcPermSigs #[0] bcPerm with
  | some s => hasText s ("n0_term0 = jnp.broadcast_to(jnp.einsum(\"a->a\", slots[0], optimize=False)" ++
      ".reshape((1, 2)), (3, 2))")
  | none => false)
#guard einsumRenders bcPermSigs bcPerm

-- every output position uncovered, through a rank-0 operand (`Y[k] := c`): an empty contraction
-- subscript, reshaped to `(1,)`.
private def bcScalarOperandSigs : Array TensorSignature := #[f64Sig #[], f64Sig #[3]]
private def bcScalarOperand : AssignPlan :=
  bcAssign 1 #[3] #[bcTerm #[3] #[0] #[] #[bcReadRows 0 #[] #[]]]

#guard (match bcText bcScalarOperandSigs #[0] bcScalarOperand with
  | some s => hasText s ("n0_term0 = jnp.broadcast_to(jnp.einsum(\"->\", slots[0], optimize=False)" ++
      ".reshape((1,)), (3,))")
  | none => false)
#guard einsumRenders bcScalarOperandSigs bcScalarOperand

-- The standalone einsum door refuses a Boolean destination under `einsumOnly`'s real-only profile
-- (the plan-level door's refusal of the same assignment is pinned above, at `mixedBoolDestRaw`).
#guard einsumRenderRejects mixedBoolDestSigs mixedBoolDestAssign (.unsupportedDestDType (some 0) 2 .bool)

/-! The Boolean read's cast flag (`ReadPlan.realToBool`), printed and rendered. -/

#guard (FactorRec.read 0 #[1] #[true] none (some (.boolean true))).encode.print ==
  "{\"source_slot\": 0, \"safe_index\": [1], \"mask\": [True], \"tag\": \"read\", " ++
  "\"real_to_bool\": True}"

private def castSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .bool }, { shape := #[3], dtype := .bool }, { shape := #[3], dtype := .f64 } ]

private def castAssign : AssignPlan :=
  { withAlgebra idAssign admittedAlgebraBool with terms := #[{ idAssign.terms[0]! with
      factors := #[.read idRead, .read { idRead with sourceSlot := 2, realToBool := true }] }] }

-- Each Boolean read carries its own cast flag: the Boolean source is not cast, the real one is.
#guard (match checkAssign castSigs castAssign with
  | .error _ => false
  | .ok c => match renderAffineAssign castSigs c with
    | .error _ => false
    | .ok s =>
      (s.splitOn "\"tag\": \"read\", \"real_to_bool\": False").length == 2 &&
      (s.splitOn "\"tag\": \"read\", \"real_to_bool\": True").length == 2)

end JaxBridge
