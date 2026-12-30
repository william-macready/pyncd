-- leanncd/test/Eval/Plan/ScanTest.lean
import LeanNCD.Eval.Plan.Scan

/-!
# Wave F F3 Task 1: write-geometry recognizer + `checkScanPlan` structural-half tests

Four families:

1. The write-geometry recognizer worked examples (face/point-override/collision/two-free-faces),
   reproducing the plan's own hand-verified numbers against a 2-D `dp` state (row axis `r`, column
   axis `c`), independent of any full `RawScanPlan`.
2. `checkScanPlan` over a hand-built linear self-recurrence (`linearScan`: `S[iterAt l 0] := S0`,
   `S[iterNext l] := S[l] + X[l]`, one 1-D state, one advancing axis) — the accept case plus one
   mutation per reachable `ScanPlanError` branch not already exercised by the accept/zeroExtent/
   writeGeometryNotAdmitted trio the plan itself worked out. The four closed-policy `*NotAdmitted`
   branches (`iterationOrderNotAdmitted`, `boundaryPolicyNotAdmitted`, `snapshotPolicyNotAdmitted`,
   `materializationPolicyNotAdmitted`) are unreachable in this Wave: each enum has exactly one
   constructor, so no other value can ever be constructed to trigger them.
3. (Task 2) `stateReadCausal`'s causality certificate: a deep-history accept, the Jacobi/Gauss-Seidel
   discriminator's unsafe constant read now rejected at check time, a look-ahead-bias rejection, and
   a non-advancing-dimension exemption — see Part 4 below.
4. (Task 3) `runDenseScan` execution: six hand-computed fixtures (linear self-recurrence, deep
   history, extent-one, coupled `G`/`H`, face-plus-point-override multi-base-write, asymmetric `2×3`
   rectangular) each asserted against a real numeric target, plus three §11.4 mutations against
   hand-modified worker copies (reversed rank order, decremented step-write bias, stale state
   capture) — see Parts 5-6 below.
-/

namespace LeanNCD.Eval.Plan.ScanTest
open LeanNCD.Eval.Plan

/-! ## Part 1: write-geometry recognizer worked examples

A 2-D `dp` state (rank 2: row axis `r` = dim0, column axis `c` = dim1), matching the plan's own
verification against F0's face-plus-point-override fixture. -/

-- Base write: dp[0, j] = ROWFACE[j] — row pinned to 0, column free.
def faceWrite : StateWriteMap :=
  { outputSlot := 0, stateIndex := 0, map := { coeffs := #[#[0], #[1]], bias := #[0, 0] } }

def faceRows : Array (Option WriteRowKind) := writeRowKinds 2 0 faceWrite

#guard baseWriteRowsOk #[0] 1 faceRows

-- Base write: dp[1, 0] = ONE — a fully-pinned point override, disjoint from the face (r=1 vs r=0).
def pointWrite : StateWriteMap :=
  { outputSlot := 1, stateIndex := 0, map := { coeffs := #[#[], #[]], bias := #[1, 0] } }

def pointRows : Array (Option WriteRowKind) := writeRowKinds 2 0 pointWrite

#guard baseWriteRowsOk #[0, 1] 0 pointRows

#guard writesCollide faceRows pointRows == false

-- A shrunk point override now sharing (0,0) with the face — must be rejected as colliding.
def shrunkPointWrite : StateWriteMap :=
  { outputSlot := 1, stateIndex := 0, map := { coeffs := #[#[], #[]], bias := #[0, 0] } }

def shrunkPointRows : Array (Option WriteRowKind) := writeRowKinds 2 0 shrunkPointWrite

#guard writesCollide faceRows shrunkPointRows == true

-- A second free-axis face (column pinned to 0, row free) — individually well-formed, but never
-- disjoint from the first face (both let one axis range freely, so no dimension can force them
-- apart).
def colFaceWrite : StateWriteMap :=
  { outputSlot := 2, stateIndex := 0, map := { coeffs := #[#[1], #[0]], bias := #[0, 0] } }

def colFaceRows : Array (Option WriteRowKind) := writeRowKinds 2 0 colFaceWrite

#guard baseWriteRowsOk #[1] 1 colFaceRows

#guard writesCollide faceRows colFaceRows == true

-- Step write: dp[r+1, c+1] := dp[r,c] + T[r,c] — both axes advancing.
def dpStepWrite : StateWriteMap :=
  { outputSlot := 3, stateIndex := 0, map := { coeffs := #[#[1, 0], #[0, 1]], bias := #[1, 1] } }

def dpStepRows : Array (Option WriteRowKind) := writeRowKinds 2 2 dpStepWrite

#guard stepWriteRowsOk #[0, 1] 0 dpStepRows

/-! ## Part 2: `checkScanPlan` over a linear self-recurrence

Outer slots: `0 = S0` (scalar), `1 = X` (shape `[3]`), `2 = S` (shape `[3]`). Base: `S[iterAt l 0] :=
S0`. Step: `S[iterNext l] := S[l] + X[l]`. `historyExtents := #[3]` (one advancing axis, size 3),
so `stepExtents = #[2]` (two transitions: l=0 -> S[1], l=1 -> S[2]). -/

def outerSigs : Array TensorSignature :=
  #[{ shape := #[], dtype := .f64 }, { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 }]

def stateS : StateSlot := { destSlot := 2, advancingDims := #[0], materialization := .completeHistory }

-- Base block: a single scalar input that is also its own sole output (no assignment needed — an
-- input slot is already "available", so it counts as produced without a copy step).
def baseBlock : RawPlanBlock :=
  { contextShape := #[], tensorSigs := #[{ shape := #[], dtype := .f64 }]
  , inputs := #[0], steps := #[], outputs := #[0] }

def baseCaptureS0 : BlockCapture := { inputSlot := 0, source := .external 0 }

def baseWriteS : StateWriteMap :=
  { outputSlot := 0, stateIndex := 0, map := { coeffs := #[#[]], bias := #[0] } }

-- Step block: reads X[l] and (a snapshot of) S[l], sums them into a scalar output.
def stepReadX : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }, sourceShape := #[3], oobPolicy := .zeroPad }

def stepReadS : ReadPlan :=
  { sourceSlot := 1, map := { coeffs := #[#[1]], bias := #[0] }, sourceShape := #[3], oobPolicy := .zeroPad }

def termX : TermPlan :=
  { iterationShape := #[2], contextPos := #[0], outputPos := #[], reductionPos := #[], factors := #[.read stepReadX] }

def termS : TermPlan :=
  { iterationShape := #[2], contextPos := #[0], outputPos := #[], reductionPos := #[], factors := #[.read stepReadS] }

def stepAssign : AssignPlan :=
  { contextShape := #[2], destinationSlot := 2, outputShape := #[], terms := #[termX, termS]
  , algebra := admittedAlgebra }

def stepBlock : RawPlanBlock :=
  { contextShape := #[2]
  , tensorSigs := #[{ shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 }, { shape := #[], dtype := .f64 }]
  , inputs := #[0, 1], steps := #[.assign stepAssign], outputs := #[2] }

def stepCaptureX : BlockCapture := { inputSlot := 0, source := .external 1 }
def stepCaptureS : BlockCapture := { inputSlot := 1, source := .state 0 }

def stepWriteS : StateWriteMap :=
  { outputSlot := 2, stateIndex := 0, map := { coeffs := #[#[1]], bias := #[1] } }

def linearScan : RawScanPlan :=
  { states := #[stateS]
  , baseBlock := baseBlock, baseCaptures := #[baseCaptureS0], baseWrites := #[baseWriteS]
  , stepBlock := stepBlock, stepCaptures := #[stepCaptureX, stepCaptureS], stepWrites := #[stepWriteS]
  , historyExtents := #[3]
  , iterationOrder := .axisZeroFastest, boundaryPolicy := .zeroThenBaseOverlay
  , snapshotPolicy := .immutablePreStep }

-- Accept: every obligation holds.
run_cmd do
  match checkScanPlan outerSigs linearScan with
  | .error e => throwError s!"checkScanPlan rejected a well-formed scan: {repr e}"
  | .ok _checked => pure ()

-- Mutation (plan-verified): historyExtents := #[0] -> zeroExtent.
run_cmd do
  match checkScanPlan outerSigs { linearScan with historyExtents := #[0] } with
  | .ok _ => throwError "zero-extent history should have been rejected"
  | .error e => unless e == Located.mk [] (.zeroExtent 0) do throwError s!"zeroExtent: wrong error {repr e}"

-- Mutation (plan-verified): step write bias 1 -> 2 (look-ahead-shaped) -> writeGeometryNotAdmitted.
def lookAheadStepWrite : StateWriteMap := { stepWriteS with map := { stepWriteS.map with bias := #[2] } }

run_cmd do
  match checkScanPlan outerSigs { linearScan with stepWrites := #[lookAheadStepWrite] } with
  | .ok _ => throwError "look-ahead-shaped step write should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block false] (.writeGeometryNotAdmitted 0) do
        throwError s!"writeGeometryNotAdmitted: wrong error {repr e}"

/-! ## Part 3: exhaustive mutation matrix — one fixture per remaining reachable `ScanPlanError`

`emptyBlock` is a placeholder `RawPlanBlock` for mutations whose throw happens before `checkScanPlan`
ever inspects a block's own content (the whole states-validation pass and the two block-context-shape
checks all precede `checkPlanBlock`). -/

def emptyBlock : RawPlanBlock :=
  { contextShape := #[], tensorSigs := #[], inputs := #[], steps := #[], outputs := #[] }

-- noStates
run_cmd do
  match checkScanPlan outerSigs { linearScan with states := #[] } with
  | .ok _ => throwError "empty states should have been rejected"
  | .error e => unless e == Located.mk [] (.noStates) do throwError s!"noStates: wrong error {repr e}"

-- noAdvancingAxes (reachable but not in the brief's enumerated list; added for completeness per
-- the slice's own "every reachable branch" gate).
run_cmd do
  match checkScanPlan outerSigs { linearScan with historyExtents := #[] } with
  | .ok _ => throwError "empty historyExtents should have been rejected"
  | .error e => unless e == Located.mk [] (.noAdvancingAxes) do throwError s!"noAdvancingAxes: wrong error {repr e}"

-- stateDestSlotOutOfRange
def badDestState : StateSlot := { destSlot := 99, advancingDims := #[0], materialization := .completeHistory }

run_cmd do
  match checkScanPlan outerSigs
      { linearScan with states := #[badDestState], baseBlock := emptyBlock, stepBlock := emptyBlock } with
  | .ok _ => throwError "out-of-range state destSlot should have been rejected"
  | .error e =>
      unless e == Located.mk [] (.stateDestSlotOutOfRange 0 99 3) do
        throwError s!"stateDestSlotOutOfRange: wrong error {repr e}"

-- duplicateStateDestSlot
run_cmd do
  match checkScanPlan outerSigs
      { linearScan with states := #[stateS, stateS], baseBlock := emptyBlock, stepBlock := emptyBlock } with
  | .ok _ => throwError "duplicate state destSlot should have been rejected"
  | .error e =>
      unless e == Located.mk [] (.duplicateStateDestSlot 1 0 2) do
        throwError s!"duplicateStateDestSlot: wrong error {repr e}"

-- advancingDimOutOfRange
def outOfRangeDimState : StateSlot := { stateS with advancingDims := #[5] }

run_cmd do
  match checkScanPlan outerSigs
      { linearScan with states := #[outOfRangeDimState], baseBlock := emptyBlock, stepBlock := emptyBlock } with
  | .ok _ => throwError "out-of-range advancing dim should have been rejected"
  | .error e =>
      unless e == Located.mk [] (.advancingDimOutOfRange 0 5 1) do
        throwError s!"advancingDimOutOfRange: wrong error {repr e}"

-- duplicateAdvancingDim (needs a 2-axis scan so a 2-entry advancingDims array can repeat a dim)
def dupDimState : StateSlot := { stateS with advancingDims := #[0, 0] }

run_cmd do
  let dupDimScan := { linearScan with
    states := #[dupDimState], historyExtents := #[3, 3],
    baseBlock := emptyBlock, stepBlock := emptyBlock }
  match checkScanPlan outerSigs dupDimScan with
  | .ok _ => throwError "duplicate advancing dim should have been rejected"
  | .error e =>
      unless e == Located.mk [] (.duplicateAdvancingDim 0 0) do
        throwError s!"duplicateAdvancingDim: wrong error {repr e}"

-- advancingDimCountMismatch
def wrongCountState : StateSlot := { stateS with advancingDims := #[0, 1] }

run_cmd do
  match checkScanPlan outerSigs
      { linearScan with states := #[wrongCountState], baseBlock := emptyBlock, stepBlock := emptyBlock } with
  | .ok _ => throwError "advancing-dim count mismatch should have been rejected"
  | .error e =>
      unless e == Located.mk [] (.advancingDimCountMismatch 0 1 2) do
        throwError s!"advancingDimCountMismatch: wrong error {repr e}"

-- advancingSizeMismatch
run_cmd do
  match checkScanPlan outerSigs
      { linearScan with historyExtents := #[5], baseBlock := emptyBlock, stepBlock := emptyBlock } with
  | .ok _ => throwError "advancing-size mismatch should have been rejected"
  | .error e =>
      unless e == Located.mk [] (.advancingSizeMismatch 0 0 5 3) do
        throwError s!"advancingSizeMismatch: wrong error {repr e}"

-- baseBlockContextNotEmpty
run_cmd do
  match checkScanPlan outerSigs
      { linearScan with baseBlock := { emptyBlock with contextShape := #[1] }, stepBlock := emptyBlock } with
  | .ok _ => throwError "nonempty base-block context should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.baseBlockContextNotEmpty #[1]) do
        throwError s!"baseBlockContextNotEmpty: wrong error {repr e}"

-- stepBlockContextMismatch
run_cmd do
  match checkScanPlan outerSigs
      { linearScan with baseBlock := emptyBlock, stepBlock := { emptyBlock with contextShape := #[9] } } with
  | .ok _ => throwError "mismatched step-block context should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block false] (.stepBlockContextMismatch #[2] #[9]) do
        throwError s!"stepBlockContextMismatch: wrong error {repr e}"

-- block at `Loc.block true` (propagated Located BlockCause from checkPlanBlock, e.g. a duplicate output slot)
def brokenBaseBlock : RawPlanBlock := { baseBlock with outputs := #[0, 0] }

run_cmd do
  match checkScanPlan outerSigs { linearScan with baseBlock := brokenBaseBlock } with
  | .ok _ => throwError "a checkPlanBlock-invalid base block should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.block (.duplicateOutputSlot 0)) do
        throwError s!"block (base): wrong error {repr e}"

-- block at `Loc.block false` (propagated Located BlockCause from checkPlanBlock, e.g. a duplicate output slot)
def brokenStepBlock : RawPlanBlock := { stepBlock with outputs := #[2, 2] }

run_cmd do
  match checkScanPlan outerSigs { linearScan with stepBlock := brokenStepBlock } with
  | .ok _ => throwError "a checkPlanBlock-invalid step block should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block false] (.block (.duplicateOutputSlot 2)) do
        throwError s!"block (step): wrong error {repr e}"

-- captureInputSlotOutOfRange
run_cmd do
  match checkScanPlan outerSigs
      { linearScan with baseCaptures := #[{ baseCaptureS0 with inputSlot := 99 }] } with
  | .ok _ => throwError "out-of-range capture input slot should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.captureInputSlotOutOfRange 0 99) do
        throwError s!"captureInputSlotOutOfRange: wrong error {repr e}"

-- duplicateCaptureInput
run_cmd do
  match checkScanPlan outerSigs { linearScan with baseCaptures := #[baseCaptureS0, baseCaptureS0] } with
  | .ok _ => throwError "duplicate capture input should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.duplicateCaptureInput 0) do
        throwError s!"duplicateCaptureInput: wrong error {repr e}"

-- blockInputNotCaptured
run_cmd do
  match checkScanPlan outerSigs { linearScan with baseCaptures := #[] } with
  | .ok _ => throwError "an uncaptured block input should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.blockInputNotCaptured 0) do
        throwError s!"blockInputNotCaptured: wrong error {repr e}"

-- stateCaptureInBaseBlock
run_cmd do
  match checkScanPlan outerSigs
      { linearScan with baseCaptures := #[{ baseCaptureS0 with source := .state 0 }] } with
  | .ok _ => throwError "a state capture in the base block should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.stateCaptureInBaseBlock 0) do
        throwError s!"stateCaptureInBaseBlock: wrong error {repr e}"

-- captureStateIndexOutOfRange
run_cmd do
  match checkScanPlan outerSigs
      { linearScan with stepCaptures := #[stepCaptureX, { stepCaptureS with source := .state 99 }] } with
  | .ok _ => throwError "out-of-range capture state index should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block false] (.captureStateIndexOutOfRange 1 99 1) do
        throwError s!"captureStateIndexOutOfRange: wrong error {repr e}"

-- captureExternalSlotOutOfRange
run_cmd do
  match checkScanPlan outerSigs
      { linearScan with baseCaptures := #[{ baseCaptureS0 with source := .external 99 }] } with
  | .ok _ => throwError "out-of-range capture external slot should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.captureExternalSlotOutOfRange 0 99 3) do
        throwError s!"captureExternalSlotOutOfRange: wrong error {repr e}"

-- captureSignatureMismatch
run_cmd do
  match checkScanPlan outerSigs
      { linearScan with baseCaptures := #[{ baseCaptureS0 with source := .external 1 }] } with
  | .ok _ => throwError "a mismatched capture signature should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.captureSignatureMismatch 0
          { shape := #[3], dtype := .f64 } { shape := #[], dtype := .f64 }) do
        throwError s!"captureSignatureMismatch: wrong error {repr e}"

-- writeStateIndexOutOfRange
run_cmd do
  match checkScanPlan outerSigs { linearScan with baseWrites := #[{ baseWriteS with stateIndex := 99 }] } with
  | .ok _ => throwError "out-of-range write state index should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.writeStateIndexOutOfRange 0 99 1) do
        throwError s!"writeStateIndexOutOfRange: wrong error {repr e}"

-- writeSourceNotBlockOutput
run_cmd do
  match checkScanPlan outerSigs { linearScan with baseWrites := #[{ baseWriteS with outputSlot := 5 }] } with
  | .ok _ => throwError "a write from a non-output slot should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.writeSourceNotBlockOutput 0 5) do
        throwError s!"writeSourceNotBlockOutput: wrong error {repr e}"

-- blockOutputNotWritten
run_cmd do
  match checkScanPlan outerSigs { linearScan with baseWrites := #[] } with
  | .ok _ => throwError "an unwritten block output should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.blockOutputNotWritten 0) do
        throwError s!"blockOutputNotWritten: wrong error {repr e}"

-- duplicateWriteForOutput
run_cmd do
  match checkScanPlan outerSigs { linearScan with baseWrites := #[baseWriteS, baseWriteS] } with
  | .ok _ => throwError "two writes to the same output should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.duplicateWriteForOutput 0 0 1) do
        throwError s!"duplicateWriteForOutput: wrong error {repr e}"

/-! ### A second base output, for `baseWritesOverlap`

`baseBlockExtra` gives the base block a second scalar output (`slot 1`) that is a trivial identity
copy of its sole input, purely so two DISTINCT base writes can both target the same state. -/

def baseSigsExtra : Array TensorSignature :=
  #[{ shape := #[], dtype := .f64 }, { shape := #[], dtype := .f64 }]

def baseIdRead : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[], bias := #[] }, sourceShape := #[], oobPolicy := .zeroPad }

def baseIdTerm : TermPlan :=
  { iterationShape := #[], contextPos := #[], outputPos := #[], reductionPos := #[], factors := #[.read baseIdRead] }

def baseIdAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[], terms := #[baseIdTerm]
  , algebra := admittedAlgebra }

def baseBlockExtra : RawPlanBlock :=
  { contextShape := #[], tensorSigs := baseSigsExtra, inputs := #[0], steps := #[.assign baseIdAssign]
  , outputs := #[0, 1] }

def overlapWrite1 : StateWriteMap :=
  { outputSlot := 1, stateIndex := 0, map := { coeffs := #[#[]], bias := #[0] } }

-- baseWritesOverlap
run_cmd do
  match checkScanPlan outerSigs
      { linearScan with baseBlock := baseBlockExtra, baseWrites := #[baseWriteS, overlapWrite1] } with
  | .ok _ => throwError "two overlapping base writes to the same state should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.baseWritesOverlap 0 0 1) do
        throwError s!"baseWritesOverlap: wrong error {repr e}"

-- captureTargetsNonInput (a valid, non-input slot of `baseBlockExtra` wrongly captured)
run_cmd do
  let nonInputCaptureScan := { linearScan with
    baseBlock := baseBlockExtra,
    baseCaptures := #[{ baseCaptureS0 with inputSlot := 1 }],
    baseWrites := #[baseWriteS, overlapWrite1] }
  match checkScanPlan outerSigs nonInputCaptureScan with
  | .ok _ => throwError "a capture targeting a non-input slot should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.captureTargetsNonInput 1) do
        throwError s!"captureTargetsNonInput: wrong error {repr e}"

/-! ### A second persistent state, for `noBaseWriteForState`/`noStepWriteForState`

`outerSigsTwoStates` adds a fourth outer slot `U` (shape `[3]`) for a second, independent 1-D
state sharing the same scan axis. -/

def outerSigsTwoStates : Array TensorSignature := outerSigs ++ #[{ shape := #[3], dtype := .f64 }]

def stateU : StateSlot := { destSlot := 3, advancingDims := #[0], materialization := .completeHistory }

-- noBaseWriteForState: state U has neither a base nor a step write; the base check fires first.
run_cmd do
  match checkScanPlan outerSigsTwoStates { linearScan with states := #[stateS, stateU] } with
  | .ok _ => throwError "a state with no base write should have been rejected"
  | .error e =>
      unless e == Located.mk [] (.noBaseWriteForState 1) do
        throwError s!"noBaseWriteForState: wrong error {repr e}"

def stateUBaseWrite : StateWriteMap :=
  { outputSlot := 1, stateIndex := 1, map := { coeffs := #[#[]], bias := #[0] } }

-- noStepWriteForState: state U now has a base write but still no step write.
run_cmd do
  let noStepWriteScan := { linearScan with
    states := #[stateS, stateU], baseBlock := baseBlockExtra,
    baseWrites := #[baseWriteS, stateUBaseWrite] }
  match checkScanPlan outerSigsTwoStates noStepWriteScan with
  | .ok _ => throwError "a state with no step write should have been rejected"
  | .error e =>
      unless e == Located.mk [] (.noStepWriteForState 1) do
        throwError s!"noStepWriteForState: wrong error {repr e}"

/-! ### A second step output, for `multipleStepWritesForState`

`stepBlockExtra` gives the step block a second scalar output (`slot 3`) reusing `termX`'s read of
`X[l]`, so a second, independently-valid step write can also target state 0. -/

def stepExtraAssign : AssignPlan :=
  { contextShape := #[2], destinationSlot := 3, outputShape := #[], terms := #[termX]
  , algebra := admittedAlgebra }

def stepBlockExtra : RawPlanBlock :=
  { stepBlock with
    tensorSigs := stepBlock.tensorSigs ++ #[{ shape := #[], dtype := .f64 }],
    steps := stepBlock.steps ++ #[.assign stepExtraAssign],
    outputs := #[2, 3] }

def stepWriteExtra : StateWriteMap :=
  { outputSlot := 3, stateIndex := 0, map := { coeffs := #[#[1]], bias := #[1] } }

-- multipleStepWritesForState
run_cmd do
  match checkScanPlan outerSigs
      { linearScan with stepBlock := stepBlockExtra, stepWrites := #[stepWriteS, stepWriteExtra] } with
  | .ok _ => throwError "two step writes to the same state should have been rejected"
  | .error e =>
      unless e == Located.mk [] (.multipleStepWritesForState 0 0 1) do
        throwError s!"multipleStepWritesForState: wrong error {repr e}"

/-! ## Part 4: Task 2 — causality certificate

Four fixtures reproducing the brief's worked causality table: a deep-history accept (mirrors F0's
own `G[l+1] := G[l-2]` fixture in `test/Eval/ScanTest.lean`, same axis size 5), the Jacobi/
Gauss-Seidel snapshot-safety discriminator's unsafe constant read (F0's `A[.const 1]`) now rejected
at CHECK time instead of silently misevaluated, a look-ahead-bias rejection, and a non-advancing-
dimension exemption (confirming the certificate does not over-reach into ordinary elementwise
reads). -/

-- Deep-history scan: one state G (shape [5]), advancing dim 0. Base: G[0] := G0 (= 5). Step:
-- G[l+1] := G[l-2] (coeffs=#[1], bias=#[-2] at G's own dimension 0).
def outerSigsDeepHistory : Array TensorSignature :=
  #[{ shape := #[], dtype := .f64 }, { shape := #[5], dtype := .f64 }]

def stateG : StateSlot := { destSlot := 1, advancingDims := #[0], materialization := .completeHistory }

def baseBlockG : RawPlanBlock :=
  { contextShape := #[], tensorSigs := #[{ shape := #[], dtype := .f64 }]
  , inputs := #[0], steps := #[], outputs := #[0] }

def baseCaptureG0 : BlockCapture := { inputSlot := 0, source := .external 0 }

def baseWriteG : StateWriteMap :=
  { outputSlot := 0, stateIndex := 0, map := { coeffs := #[#[]], bias := #[0] } }

-- Step block: reads a snapshot of G at l-2 (deep history), one scalar output.
def stepReadG : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[-2] }, sourceShape := #[5], oobPolicy := .zeroPad }

def termG : TermPlan :=
  { iterationShape := #[4], contextPos := #[0], outputPos := #[], reductionPos := #[], factors := #[.read stepReadG] }

def stepAssignG : AssignPlan :=
  { contextShape := #[4], destinationSlot := 1, outputShape := #[], terms := #[termG]
  , algebra := admittedAlgebra }

def stepBlockG : RawPlanBlock :=
  { contextShape := #[4]
  , tensorSigs := #[{ shape := #[5], dtype := .f64 }, { shape := #[], dtype := .f64 }]
  , inputs := #[0], steps := #[.assign stepAssignG], outputs := #[1] }

def stepCaptureG : BlockCapture := { inputSlot := 0, source := .state 0 }

def stepWriteG : StateWriteMap :=
  { outputSlot := 1, stateIndex := 0, map := { coeffs := #[#[1]], bias := #[1] } }

def deepHistoryScan : RawScanPlan :=
  { states := #[stateG]
  , baseBlock := baseBlockG, baseCaptures := #[baseCaptureG0], baseWrites := #[baseWriteG]
  , stepBlock := stepBlockG, stepCaptures := #[stepCaptureG], stepWrites := #[stepWriteG]
  , historyExtents := #[5]
  , iterationOrder := .axisZeroFastest, boundaryPolicy := .zeroThenBaseOverlay
  , snapshotPolicy := .immutablePreStep }

-- Accept: the deep-history read (coeffs=#[1], bias=#[-2]) is causal — a single unit coefficient at
-- the read's own scan-context position, with non-positive bias.
run_cmd do
  match checkScanPlan outerSigsDeepHistory deepHistoryScan with
  | .error e => throwError s!"checkScanPlan rejected the deep-history scan: {repr e}"
  | .ok _checked => pure ()

def winScan (coeffs : Array Int) (bias : Int) (w : Nat) : RawScanPlan :=
  let read : ReadPlan := { stepReadG with map := { coeffs := #[coeffs], bias := #[bias] } }
  let term : TermPlan := { iterationShape := #[4, w], contextPos := #[0], outputPos := #[], reductionPos := #[1], factors := #[.read read] }
  { deepHistoryScan with stepBlock := { stepBlockG with steps := #[.assign { stepAssignG with terms := #[term] }] } }

#guard (match checkScanPlan outerSigsDeepHistory (winScan #[1, 1] (-1) 2) with
  | .ok _ => true | .error _ => false)
#guard (match checkScanPlan outerSigsDeepHistory (winScan #[1, 1] 0 2) with
  | .error e => e == Located.mk [Loc.block false, .node 0, .term 0, .factor 0] (.causalityFailure 0) | .ok _ => false)
#guard (match checkScanPlan outerSigsDeepHistory (winScan #[1, -1] 0 2) with
  | .ok _ => true | .error _ => false)
#guard (match checkScanPlan outerSigsDeepHistory (winScan #[1, 2] (-2) 2) with
  | .ok _ => true | .error _ => false)
#guard (match checkScanPlan outerSigsDeepHistory (winScan #[1, 2] (-1) 2) with
  | .error e => e == Located.mk [Loc.block false, .node 0, .term 0, .factor 0] (.causalityFailure 0) | .ok _ => false)
#guard (match checkScanPlan outerSigsDeepHistory (winScan #[2, 1] (-3) 2) with
  | .error e => e == Located.mk [Loc.block false, .node 0, .term 0, .factor 0] (.causalityFailure 0) | .ok _ => false)
#guard (match checkScanPlan outerSigsDeepHistory (winScan #[0, 1] 0 2) with
  | .error e => e == Located.mk [Loc.block false, .node 0, .term 0, .factor 0] (.causalityFailure 0) | .ok _ => false)
#guard (match checkScanPlan outerSigsDeepHistory deepHistoryScan with
  | .ok _ => true | .error _ => false)

-- Reject: the Jacobi/Gauss-Seidel discriminator's unsafe read (F0 Task 3's `B[l+1] := A[.const 1]`)
-- reproduced here as a constant read of G's own history, ignoring the loop axis entirely —
-- coeffs=#[0], bias=#[1]. The legacy evaluator's `readsIterAhead`-style syntactic check only
-- matches a positive `.shift`, so it does NOT catch this; `stateReadCausal` does, because the
-- read's sole row then has zero nonzero coefficients.
def constReadG : ReadPlan := { stepReadG with map := { coeffs := #[#[0]], bias := #[1] } }
def termConstG : TermPlan := { termG with factors := #[.read constReadG] }
def stepAssignConstG : AssignPlan := { stepAssignG with terms := #[termConstG] }
def stepBlockConstG : RawPlanBlock := { stepBlockG with steps := #[.assign stepAssignConstG] }

run_cmd do
  match checkScanPlan outerSigsDeepHistory { deepHistoryScan with stepBlock := stepBlockConstG } with
  | .ok _ => throwError "a constant (Jacobi-style unsafe) state read should have been rejected"
  | .error e => unless e == Located.mk [Loc.block false, .node 0, .term 0, .factor 0] (.causalityFailure 0) do
      throwError s!"causalityFailure (constant read): wrong error {repr e}"

-- Reject: a look-ahead-shaped read, coeffs=#[1] bias=#[1] (reads G[l+1] instead of G[l-2] or
-- G[l]) — the same single-unit-coefficient row shape as a causal advancing read, but with a
-- positive bias.
def lookAheadReadG : ReadPlan := { stepReadG with map := { coeffs := #[#[1]], bias := #[1] } }
def termLookAheadG : TermPlan := { termG with factors := #[.read lookAheadReadG] }
def stepAssignLookAheadG : AssignPlan := { stepAssignG with terms := #[termLookAheadG] }
def stepBlockLookAheadG : RawPlanBlock := { stepBlockG with steps := #[.assign stepAssignLookAheadG] }

run_cmd do
  match checkScanPlan outerSigsDeepHistory { deepHistoryScan with stepBlock := stepBlockLookAheadG } with
  | .ok _ => throwError "a look-ahead-shaped state read should have been rejected"
  | .error e => unless e == Located.mk [Loc.block false, .node 0, .term 0, .factor 0] (.causalityFailure 0) do
      throwError s!"causalityFailure (look-ahead read): wrong error {repr e}"

-- Reject, discriminating the `node` segment of the causality path: a step block with TWO
-- assignments, where assignment 0 (`stepAssignG`, unchanged) is an ordinary valid causal
-- computation and assignment 1 is a scratch computation (never a declared block output — Wave F's
-- block-local-scratch construct, so it needs no state write) carrying `constReadG`'s non-causal
-- constant read. Both fixtures above give every segment of the causality path the index
-- `0`, so they cannot tell a correctly-wired `node` segment from a swapped-argument or
-- hardcoded-zero one; this fixture's bad read sits at index 1, not 0, so a correct implementation
-- must report `.node 1` under `block false`.
--
-- What this fixture does NOT discriminate: both its steps are `.assign`, so its block-step index
-- and its filtered-assignment index coincide. `stepBlockNonlinBetweenAssignsG` below is the
-- fixture that separates those two readings.
def stepScratchConstG : AssignPlan :=
  { stepAssignG with destinationSlot := 2, terms := #[termConstG] }

def stepBlockTwoAssignConstG : RawPlanBlock :=
  { stepBlockG with
    tensorSigs := stepBlockG.tensorSigs ++ #[{ shape := #[], dtype := .f64 }],
    steps := #[.assign stepAssignG, .assign stepScratchConstG] }

run_cmd do
  match checkScanPlan outerSigsDeepHistory { deepHistoryScan with stepBlock := stepBlockTwoAssignConstG } with
  | .ok _ => throwError "a second assignment's constant (Jacobi-style unsafe) state read should have been rejected"
  | .error e => unless e == Located.mk [Loc.block false, .node 1, .term 0, .factor 0] (.causalityFailure 0) do
      throwError s!"causalityFailure (second-assignment constant read): wrong error {repr e}"

/-! ### Nonlinear block steps inside a scan's step block (Task 3)

Four fixtures covering the interaction between a step block's nonlinear steps and scan causality.
Two properties are at stake, and they pull in opposite directions:

* **Provenance keeps assignment-only causality complete.** `checkPlanBlock` admits a nonlinear step
  only when its source is a PRECEDING `.assign` step's destination, so a captured state can never
  reach a nonlinearity except through an assignment `checkScanPlan`'s loop already inspects.
  Fixtures 5 and 6 are the two ways to try to evade that, both rejected before causality runs.
* **Skipping nonlinear steps must not weaken or over-tighten causality itself.** Fixture 8 is a
  genuinely causal scan that must still be accepted with a nonlinear step present; fixture 9 is a
  genuinely non-causal one that must still be rejected.

`stepBlockNonlinBetweenAssignsG` then pins what the `node` segment actually indexes. -/

-- Fixture 5. A `.pointwise` step sourcing the captured state slot (input 0) DIRECTLY. Block
-- checking rejects it on provenance grounds before `checkScanPlan` ever reaches causality — the
-- capture is not a preceding `.assign` destination.
def capturedPointwiseBlockG : RawPlanBlock :=
  { stepBlockLookAheadG with
    tensorSigs := #[{ shape := #[5], dtype := .f64 }, { shape := #[5], dtype := .f64 }]
    steps := #[.pointwise { sourceSlot := 0, destinationSlot := 1, shape := #[5], fn := .relu }] }

run_cmd do
  match checkPlanBlock capturedPointwiseBlockG with
  | .ok _ => throwError "a pointwise step sourcing a captured state slot directly should have been rejected"
  | .error e => unless e == Located.mk [.node 0] (.nonlinearSourceNotLocalAssignment 0) do
      throwError s!"captured-pointwise provenance: wrong error {repr e}"

-- Fixture 6. The laundering attempt: a `.pointwise` reads the capture into a scratch slot, and the
-- look-ahead assignment then reads the scratch instead of the capture. The rejection still fires on
-- the pointwise step itself (index 0), so the laundering path never reaches scan causality at all.
def launderedLookAheadReadG : ReadPlan := { lookAheadReadG with sourceSlot := 2 }
def launderedLookAheadTermG : TermPlan := { termLookAheadG with factors := #[.read launderedLookAheadReadG] }
def launderedLookAheadAssignG : AssignPlan :=
  { stepAssignLookAheadG with terms := #[launderedLookAheadTermG] }

def launderingBlockG : RawPlanBlock :=
  { stepBlockLookAheadG with
    tensorSigs := stepBlockLookAheadG.tensorSigs ++ #[{ shape := #[5], dtype := .f64 }]
    steps := #[ .pointwise { sourceSlot := 0, destinationSlot := 2, shape := #[5], fn := .relu }
              , .assign launderedLookAheadAssignG ] }

run_cmd do
  match checkPlanBlock launderingBlockG with
  | .ok _ => throwError "laundering a captured state through a pointwise step should have been rejected"
  | .error e => unless e == Located.mk [.node 0] (.nonlinearSourceNotLocalAssignment 0) do
      throwError s!"laundering provenance: wrong error {repr e}"

-- Fixture 8. Accept: `deepHistoryScan`'s causal read is unchanged, and a scalar `.pointwise` is
-- appended reading that assignment's own destination. Provenance holds (its source IS a preceding
-- assignment's destination) and causality still passes on the assignment.
def deepHistoryThenPointwiseBlockG : RawPlanBlock :=
  { stepBlockG with
    tensorSigs := stepBlockG.tensorSigs ++ #[{ shape := #[], dtype := .f64 }]
    steps := stepBlockG.steps ++ #[
      .pointwise { sourceSlot := 1, destinationSlot := 2, shape := #[], fn := .relu }] }

run_cmd do
  match checkScanPlan outerSigsDeepHistory
      { deepHistoryScan with stepBlock := deepHistoryThenPointwiseBlockG } with
  | .error e => throwError s!"a causal deep-history scan with a trailing pointwise step was rejected: {repr e}"
  | .ok _checked => pure ()

-- Fixture 9. Reject: the same shape, but over the NON-causal look-ahead assignment. Block
-- provenance accepts the chain (the pointwise step's source is a preceding assignment), and then
-- `checkScanPlan` rejects the underlying assignment at its own block-step index 0 — unchanged from
-- before nonlinear steps existed.
def lookAheadThenPointwiseBlockG : RawPlanBlock :=
  { stepBlockLookAheadG with
    tensorSigs := stepBlockLookAheadG.tensorSigs ++ #[{ shape := #[], dtype := .f64 }]
    steps := stepBlockLookAheadG.steps ++ #[
      .pointwise { sourceSlot := 1, destinationSlot := 2, shape := #[], fn := .relu }] }

run_cmd do
  match checkScanPlan outerSigsDeepHistory
      { deepHistoryScan with stepBlock := lookAheadThenPointwiseBlockG } with
  | .ok _ => throwError "a look-ahead read followed by a pointwise step should have been rejected"
  | .error e => unless e == Located.mk [Loc.block false, .node 0, .term 0, .factor 0] (.causalityFailure 0) do
      throwError s!"causalityFailure (look-ahead then pointwise): wrong error {repr e}"

-- Fixture 10. What the `node` segment indexes, pinned. Three steps, with a nonlinear step BETWEEN two
-- assignments: `.assign stepAssignG` (valid, causal) at 0, `.pointwise` reading its destination at
-- 1, and the non-causal constant-read scratch assignment at 2. Slots 2 and 3 are block-local
-- scratch, never declared outputs, so no state write is needed for either.
--
-- `stepBlockTwoAssignConstG` above cannot distinguish a block-step index from a filtered-assignment
-- index, because all its steps are assignments and the two readings coincide. Here they diverge:
-- the offending assignment is block step 2 but filtered assignment 1. A correct implementation
-- reports 2; one that filters `steps` to its `.assign` payloads before enumerating reports 1.
def stepNonlinBetweenAssignsSigsG : Array TensorSignature :=
  stepBlockG.tensorSigs ++ #[{ shape := #[], dtype := .f64 }, { shape := #[], dtype := .f64 }]

def stepScratchConstAt3G : AssignPlan :=
  { stepAssignG with destinationSlot := 3, terms := #[termConstG] }

def stepBlockNonlinBetweenAssignsG : RawPlanBlock :=
  { stepBlockG with
    tensorSigs := stepNonlinBetweenAssignsSigsG
    steps := #[ .assign stepAssignG
              , .pointwise { sourceSlot := 1, destinationSlot := 2, shape := #[], fn := .relu }
              , .assign stepScratchConstAt3G ] }

run_cmd do
  -- block checking must ACCEPT: every nonlinear source is a preceding assignment destination.
  match checkPlanBlock stepBlockNonlinBetweenAssignsG with
  | .error e => throwError s!"nonlin-between-assigns block was rejected by block checking: {repr e}"
  | .ok _ => pure ()
  match checkScanPlan outerSigsDeepHistory
      { deepHistoryScan with stepBlock := stepBlockNonlinBetweenAssignsG } with
  | .ok _ => throwError "the third step's constant state read should have been rejected"
  | .error e => unless e == Located.mk [Loc.block false, .node 2, .term 0, .factor 0] (.causalityFailure 0) do
      throwError s!"causalityFailure node segment: expected block-step index 2, got {repr e}"

-- Task 5.1: checked-scan causality DOUBLE locator. The noncausal scratch assignment's term becomes
-- `[iverson, read(noncausal state)]` (termG iteration basis `#[4]`, size 1, so leaf width 1). The
-- causality walk skips the predicate but keeps the all-factor index, so the causality path
-- reports the all-block-step `.node 2` AND the all-factor `.factor 1` — both diverge from their
-- filtered indexings simultaneously (block step 2 is filtered-assignment 1; the read is filtered-read
-- 0). A migration that reindexed EITHER would miss this.
def scanDoublePred : PosBoolExpr :=
  .rel .lt (.affine { coeffs := #[0], bias := 0 }) (.affine { coeffs := #[0], bias := 1 })

def termConstGIverson : TermPlan :=
  { termG with factors := #[.iverson scanDoublePred, .read constReadG] }

def stepScratchConstAt3GIverson : AssignPlan :=
  { stepAssignG with destinationSlot := 3, terms := #[termConstGIverson] }

def stepBlockNonlinBetweenAssignsGIverson : RawPlanBlock :=
  { stepBlockG with
    tensorSigs := stepNonlinBetweenAssignsSigsG
    steps := #[ .assign stepAssignG
              , .pointwise { sourceSlot := 1, destinationSlot := 2, shape := #[], fn := .relu }
              , .assign stepScratchConstAt3GIverson ] }

run_cmd do
  match checkPlanBlock stepBlockNonlinBetweenAssignsGIverson with
  | .error e => throwError s!"nonlin-between-assigns (Iverson) block was rejected by block checking: {repr e}"
  | .ok _ => pure ()
  match checkScanPlan outerSigsDeepHistory
      { deepHistoryScan with stepBlock := stepBlockNonlinBetweenAssignsGIverson } with
  | .ok _ => throwError "the third step's constant state read (behind an Iverson factor) should have been rejected"
  | .error e => unless e == Located.mk [Loc.block false, .node 2, .term 0, .factor 1] (.causalityFailure 0) do
      throwError s!"causalityFailure double locator: expected (0 2 0 1), got {repr e}"

/-! ### The causality-completeness argument, pinned at the scan level

`checkScanPlan` walks only `.assign` payloads, which is sound only because block checking runs
FIRST and rejects the shapes that would launder a state read past the walk. The three fixtures
above assert at `checkPlanBlock` level; on their own they say nothing about whether `checkScanPlan`
actually invokes block checking, nor about the two guards outside `checkPlanBlock`'s own provenance
rule that the argument depends on. These three close that.

Between them they pin legs 1-3 of the four-guard argument in `checkScanPlan`'s docstring. Leg 4
(`duplicateDestination`) is already pinned by `BlockTest.lean`'s fixture 4. -/

-- Leg 1, at the SCAN level: the laundering block must be rejected by `checkScanPlan`, wrapped as a
-- `.block` at `Loc.block false`. Without this, block checking could be moved after (or out of) the causality
-- walk and no fixture would notice — its causality walk is vacuous, since the laundered read
-- targets a scratch slot that is not a capture.
run_cmd do
  match checkScanPlan outerSigsDeepHistory { deepHistoryScan with stepBlock := launderingBlockG } with
  | .ok _ => throwError "checkScanPlan admitted a block that launders a state read through a pointwise step"
  | .error e => unless e == Located.mk [Loc.block false, .node 0] (.block (.nonlinearSourceNotLocalAssignment 0)) do
      throwError s!"scan-level laundering rejection: wrong error {repr e}"

-- Leg 2: an assignment may never write a slot that is a declared block input. This is what makes
-- `precedingAssignments` disjoint from the captured-state slots — relax it (e.g. to allow in-place
-- update of an input) and a nonlinear step can read the full unwritten state history.
def overwriteCaptureAssignG : AssignPlan :=
  { stepAssignG with destinationSlot := 0, outputShape := #[5] }

def overwriteCaptureBlockG : RawPlanBlock :=
  { stepBlockG with
    tensorSigs := #[{ shape := #[5], dtype := .f64 }, { shape := #[5], dtype := .f64 }]
    steps := #[.assign overwriteCaptureAssignG]
    outputs := #[1] }

run_cmd do
  match checkPlanBlock overwriteCaptureBlockG with
  | .ok _ => throwError "an assignment writing a declared block input should have been rejected"
  | .error e => unless e == Located.mk [.node 0] (.wiring (.inputSlotOverwritten 0)) do
      throwError s!"inputSlotOverwritten (leg 2): wrong error {repr e}"

-- A nonlinear step's result reaching `commitWrite`. Fixture 8 shows such a block is ACCEPTED;
-- nothing yet showed one EXECUTES correctly through a state write. Here the block's declared
-- output is the pointwise destination, so `G[l+1] = relu(G[l-2])` and the nonlinear result flows
-- through `StateWriteMap` into `commitWrite`. This is the composition `commitWrite`'s bounds
-- docstring depends on: a runtime tensor produced by `runDensePointwise`, written into a region
-- bounded against the DECLARED signature.
def stepBlockReluOutG : RawPlanBlock :=
  { stepBlockG with
    tensorSigs := stepBlockG.tensorSigs ++ #[{ shape := #[], dtype := .f64 }]
    steps := stepBlockG.steps ++ #[
      .pointwise { sourceSlot := 1, destinationSlot := 2, shape := #[], fn := .relu }]
    outputs := #[2] }

def reluOutScan : RawScanPlan :=
  { deepHistoryScan with
    stepBlock := stepBlockReluOutG
    stepWrites := #[{ outputSlot := 2, stateIndex := 0
                    , map := { coeffs := #[#[1]], bias := #[1] } }] }

run_cmd do
  match checkScanPlan outerSigsDeepHistory reluOutScan with
  | .error e => throwError s!"a scan whose block output is a pointwise result was rejected: {repr e}"
  | .ok checked =>
      -- seed 3: G[0]=3, G[3]=relu(G[0])=3, the rest zero-padded reads of pre-history.
      let outer3 : Array DenseTensor :=
        #[{ shape := [], data := #[3.0] }, { shape := [5], data := Array.replicate 5 0.0 }]
      match runDenseScan outerSigsDeepHistory checked outer3 with
      | .error e => throwError s!"reluOutScan (seed 3) failed: {repr e}"
      | .ok st => unless st[1]!.data == #[3, 0, 0, 3, 0] do
          throwError s!"reluOutScan (seed 3) wrong: {repr st[1]!.data}"
      -- seed -3: G[0]=-3, and G[3]=relu(-3)=0 — the ReLU is genuinely applied, not a copy.
      let outerNeg : Array DenseTensor :=
        #[{ shape := [], data := #[-3.0] }, { shape := [5], data := Array.replicate 5 0.0 }]
      match runDenseScan outerSigsDeepHistory checked outerNeg with
      | .error e => throwError s!"reluOutScan (seed -3) failed: {repr e}"
      | .ok st => unless st[1]!.data == #[-3, 0, 0, 0, 0] do
          throwError s!"reluOutScan (seed -3) wrong: {repr st[1]!.data}"

/-! ### Non-advancing dimension exemption

A second, independent 2-D state `Gj` (dim0 = `j`, a plain non-advancing elementwise axis, size 2;
dim1 = `l`, the advancing axis, size 3) confirms `stateReadCausal` genuinely ignores non-advancing
rows: the `j` row's affine map is mutated to something arbitrary and non-canonical (`coeffs=#[7,
-3], bias=42` — not a recognized `.free`/`.pinned`/`.advancing` write-row shape at all, and not
even a plausible read of `j`) while the `l` row stays an ordinary causal predecessor read, and
`checkScanPlan` still accepts the scan — proving the certificate checks only `advancingDims`, not
every state dimension. -/

def outerSigsGj : Array TensorSignature :=
  #[{ shape := #[2], dtype := .f64 }, { shape := #[2, 3], dtype := .f64 }]

def stateGj : StateSlot := { destSlot := 1, advancingDims := #[1], materialization := .completeHistory }

def baseBlockGj : RawPlanBlock :=
  { contextShape := #[], tensorSigs := #[{ shape := #[2], dtype := .f64 }]
  , inputs := #[0], steps := #[], outputs := #[0] }

def baseCaptureG0j : BlockCapture := { inputSlot := 0, source := .external 0 }

-- Gj[j, 0] := G0j[j] — j free, l pinned to 0 (touches the lower boundary).
def baseWriteGj : StateWriteMap :=
  { outputSlot := 0, stateIndex := 0, map := { coeffs := #[#[1], #[]], bias := #[0, 0] } }

def stepCaptureGj : BlockCapture := { inputSlot := 0, source := .state 0 }

-- Canonical read: Gj[j, l] (elementwise-j, ordinary predecessor-l) — row0 (j, non-advancing) is a
-- plain free projection; row1 (l, advancing) is causal.
def readGjCanonical : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[0, 1], #[1, 0]], bias := #[0, 0] }
  , sourceShape := #[2, 3], oobPolicy := .zeroPad }

def termGj : TermPlan :=
  { iterationShape := #[2, 2], contextPos := #[0], outputPos := #[1], reductionPos := #[]
  , factors := #[.read readGjCanonical] }

def stepAssignGj : AssignPlan :=
  { contextShape := #[2], destinationSlot := 1, outputShape := #[2], terms := #[termGj]
  , algebra := admittedAlgebra }

def stepBlockGj : RawPlanBlock :=
  { contextShape := #[2]
  , tensorSigs := #[{ shape := #[2, 3], dtype := .f64 }, { shape := #[2], dtype := .f64 }]
  , inputs := #[0], steps := #[.assign stepAssignGj], outputs := #[1] }

-- Gj[j, l+1] := <expr> — j free (output position 0), l advancing (context position 0).
def stepWriteGj : StateWriteMap :=
  { outputSlot := 1, stateIndex := 0, map := { coeffs := #[#[0, 1], #[1, 0]], bias := #[0, 1] } }

def nonAdvancingScan : RawScanPlan :=
  { states := #[stateGj]
  , baseBlock := baseBlockGj, baseCaptures := #[baseCaptureG0j], baseWrites := #[baseWriteGj]
  , stepBlock := stepBlockGj, stepCaptures := #[stepCaptureGj], stepWrites := #[stepWriteGj]
  , historyExtents := #[3]
  , iterationOrder := .axisZeroFastest, boundaryPolicy := .zeroThenBaseOverlay
  , snapshotPolicy := .immutablePreStep }

-- Accept (canonical): both rows well-behaved.
run_cmd do
  match checkScanPlan outerSigsGj nonAdvancingScan with
  | .error e => throwError s!"checkScanPlan rejected the canonical non-advancing-read scan: {repr e}"
  | .ok _checked => pure ()

-- Mutation: replace ONLY the non-advancing (j) row with an arbitrary, non-canonical affine map.
-- `checkScanPlan` must still accept the scan, since `j` is not an advancing dimension of `Gj` and
-- so carries no causality obligation at all.
def readGjWild : ReadPlan :=
  { readGjCanonical with
    map := { coeffs := readGjCanonical.map.coeffs.set! 0 #[7, -3]
           , bias := readGjCanonical.map.bias.set! 0 42 } }

def termGjWild : TermPlan := { termGj with factors := #[.read readGjWild] }
def stepAssignGjWild : AssignPlan := { stepAssignGj with terms := #[termGjWild] }
def stepBlockGjWild : RawPlanBlock := { stepBlockGj with steps := #[.assign stepAssignGjWild] }

run_cmd do
  match checkScanPlan outerSigsGj { nonAdvancingScan with stepBlock := stepBlockGjWild } with
  | .error e =>
      throwError s!"checkScanPlan rejected a scan whose only irregularity is a non-advancing \
dimension's read — the causality certificate must not check non-advancing rows: {repr e}"
  | .ok _checked => pure ()

/-! ## Part 5: Task 3 — `runDenseScan` fixtures and mutation coverage

Six hand-computed fixtures, each asserted directly against `runDenseScan`'s output (not just
`checkScanPlan`'s acceptance). Fixture 1 reuses `linearScan`/`outerSigs`/`stateS` verbatim (Part 2);
Fixture 2 reuses `deepHistoryScan`/`outerSigsDeepHistory`/`stateG` verbatim (Part 4). Fixtures 3-6 are
new `RawScanPlan`s built by the same construction pattern.

**A genuine gap found and fixed while building Fixtures 5/6, not a construction bug**: the first draft
of `commitWrite` (verified only against Fixture 1's fully-pinned/fully-advancing writes) applied
`applyAffine w.map iter` with `iter := []` for every base write and read only `blockStore.getD
w.outputSlot {...}.data.getD 0 0.0` (element 0) — so a base write with a genuine FREE output position
(e.g. a row-face write `dp[0, c] := ROWFACE[c]`) always resolved to one coordinate (its bias
components alone) from one source element, silently dropping every other free-axis value. Confirmed
empirically before any fix: a direct construction of F0's face-write fixture through the ORIGINAL
`runDenseScan` produced `#[0,0,1,1]`, not `#[0,1,1,1]` — `dp[0,1]` (which should be `ROWFACE[1] = 1`)
was never written. `checkScanPlan`'s `baseWriteRowsOk` structurally ACCEPTS free-position base writes
(Part 1's own `faceWrite` fixture) — the gap was in the worker, not the checker. `commitWrite` now
iterates `allCoords out.shape` and commits every element (see `Scan.lean`'s doc comment on
`commitWrite`), reducing to the original single-coordinate behavior exactly when the output is
scalar (`allCoords [] = [[]]`, one iteration). Fixtures 5 and 6 below use GENUINE free-position base
writes (`faceWrite` from Part 1, and an analogous free-over-`r` write for the asymmetric case) —
matching F0's original fixture intent — now that the worker executes them correctly. -/

def outerStoreLinear : Array DenseTensor :=
  #[ { shape := [], data := #[1.0] }
   , { shape := [3], data := #[10.0, 20.0, 30.0] }
   , { shape := [3], data := Array.replicate 3 0.0 } ]

-- Fixture 1: linear self-recurrence. Verified: S = [1, 11, 31].
run_cmd do
  match checkScanPlan outerSigs linearScan with
  | .error e => throwError s!"F1 (linear scan) checkScanPlan rejected: {repr e}"
  | .ok checked =>
      match runDenseScan outerSigs checked outerStoreLinear with
      | .error e => throwError s!"F1 (linear scan) runDenseScan error: {repr e}"
      | .ok result =>
          let S := result.getD 2 { shape := [], data := #[] }
          unless DenseTensor.approxEq S { shape := [3], data := #[1.0, 11.0, 31.0] } do
            throwError s!"F1 (linear scan): wrong result {repr S.data}"

def outerStoreDeepHistory : Array DenseTensor :=
  #[ { shape := [], data := #[5.0] }
   , { shape := [5], data := Array.replicate 5 0.0 } ]

-- Fixture 2: deep history (k=2 look-back). Verified: G = [5, 0, 0, 5, 0].
run_cmd do
  match checkScanPlan outerSigsDeepHistory deepHistoryScan with
  | .error e => throwError s!"F2 (deep history) checkScanPlan rejected: {repr e}"
  | .ok checked =>
      match runDenseScan outerSigsDeepHistory checked outerStoreDeepHistory with
      | .error e => throwError s!"F2 (deep history) runDenseScan error: {repr e}"
      | .ok result =>
          let G := result.getD 1 { shape := [], data := #[] }
          unless DenseTensor.approxEq G { shape := [5], data := #[5.0, 0.0, 0.0, 5.0, 0.0] } do
            throwError s!"F2 (deep history): wrong result {repr G.data}"

/-! ### Fixture 3: extent one (base-only)

Axis size 1 ⇒ `stepExtents = #[0]` ⇒ `mixedRadixDomainSize = 0`: the step loop runs zero times, so
the state must equal exactly its base value. Reuses `baseBlock`'s generic scalar-passthrough shape
(Part 2) — no assignments needed, the captured input is already its own output. -/

def outerSigsExtentOne : Array TensorSignature :=
  #[{ shape := #[], dtype := .f64 }, { shape := #[1], dtype := .f64 }]

def stateSExtentOne : StateSlot :=
  { destSlot := 1, advancingDims := #[0], materialization := .completeHistory }

def baseCaptureS0ExtentOne : BlockCapture := { inputSlot := 0, source := .external 0 }
def baseWriteSExtentOne : StateWriteMap :=
  { outputSlot := 0, stateIndex := 0, map := { coeffs := #[#[]], bias := #[0] } }

def stepReadSExtentOne : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }, sourceShape := #[1], oobPolicy := .zeroPad }
def termSExtentOne : TermPlan :=
  { iterationShape := #[0], contextPos := #[0], outputPos := #[], reductionPos := #[]
  , factors := #[.read stepReadSExtentOne] }
def stepAssignSExtentOne : AssignPlan :=
  { contextShape := #[0], destinationSlot := 1, outputShape := #[], terms := #[termSExtentOne]
  , algebra := admittedAlgebra }
def stepBlockExtentOne : RawPlanBlock :=
  { contextShape := #[0]
  , tensorSigs := #[{ shape := #[1], dtype := .f64 }, { shape := #[], dtype := .f64 }]
  , inputs := #[0], steps := #[.assign stepAssignSExtentOne], outputs := #[1] }
def stepCaptureSExtentOne : BlockCapture := { inputSlot := 0, source := .state 0 }
def stepWriteSExtentOne : StateWriteMap :=
  { outputSlot := 1, stateIndex := 0, map := { coeffs := #[#[1]], bias := #[1] } }

def extentOneScan : RawScanPlan :=
  { states := #[stateSExtentOne]
  , baseBlock := baseBlock, baseCaptures := #[baseCaptureS0ExtentOne], baseWrites := #[baseWriteSExtentOne]
  , stepBlock := stepBlockExtentOne, stepCaptures := #[stepCaptureSExtentOne]
  , stepWrites := #[stepWriteSExtentOne]
  , historyExtents := #[1]
  , iterationOrder := .axisZeroFastest, boundaryPolicy := .zeroThenBaseOverlay
  , snapshotPolicy := .immutablePreStep }

def outerStoreExtentOne : Array DenseTensor :=
  #[ { shape := [], data := #[7.0] }, { shape := [1], data := #[0.0] } ]

-- Fixture 3: extent one. Verified: S = [7].
run_cmd do
  match checkScanPlan outerSigsExtentOne extentOneScan with
  | .error e => throwError s!"F3 (extent one) checkScanPlan rejected: {repr e}"
  | .ok checked =>
      match runDenseScan outerSigsExtentOne checked outerStoreExtentOne with
      | .error e => throwError s!"F3 (extent one) runDenseScan error: {repr e}"
      | .ok result =>
          let S := result.getD 1 { shape := [], data := #[] }
          unless DenseTensor.approxEq S { shape := [1], data := #[7.0] } do
            throwError s!"F3 (extent one): wrong result {repr S.data}"

/-! ### Fixture 4: coupled `G`/`H` (Fibonacci-shaped)

The first real exercise of the multi-state path: TWO `StateSlot`s, a step block with TWO state
captures and TWO state-result outputs, and TWO `StateWriteMap`s in `stepWrites` (`stateIndex := 0`
for `G`, `stateIndex := 1` for `H`). `G[0] := C; H[0] := C; G[l+1] := G[l] + H[l]; H[l+1] := G[l]`. -/

def outerSigsCoupled : Array TensorSignature :=
  #[{ shape := #[], dtype := .f64 }, { shape := #[4], dtype := .f64 }, { shape := #[4], dtype := .f64 }]

def stateGCoupled : StateSlot := { destSlot := 1, advancingDims := #[0], materialization := .completeHistory }
def stateHCoupled : StateSlot := { destSlot := 2, advancingDims := #[0], materialization := .completeHistory }

-- Base block: one captured input C, one assignment producing a second (identical) output, so G's
-- and H's base writes can each target a DISTINCT block output slot (every write's outputSlot must be
-- distinct — `duplicateWriteForOutput`).
def baseIdReadCoupled : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[], bias := #[] }, sourceShape := #[], oobPolicy := .zeroPad }
def baseIdTermCoupled : TermPlan :=
  { iterationShape := #[], contextPos := #[], outputPos := #[], reductionPos := #[]
  , factors := #[.read baseIdReadCoupled] }
def baseIdAssignCoupled : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[], terms := #[baseIdTermCoupled]
  , algebra := admittedAlgebra }
def baseBlockCoupled : RawPlanBlock :=
  { contextShape := #[], tensorSigs := #[{ shape := #[], dtype := .f64 }, { shape := #[], dtype := .f64 }]
  , inputs := #[0], steps := #[.assign baseIdAssignCoupled], outputs := #[0, 1] }

def baseCaptureCCoupled : BlockCapture := { inputSlot := 0, source := .external 0 }
def baseWriteGCoupled : StateWriteMap :=
  { outputSlot := 0, stateIndex := 0, map := { coeffs := #[#[]], bias := #[0] } }
def baseWriteHCoupled : StateWriteMap :=
  { outputSlot := 1, stateIndex := 1, map := { coeffs := #[#[]], bias := #[0] } }

def readGForGCoupled : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }, sourceShape := #[4], oobPolicy := .zeroPad }
def readHForGCoupled : ReadPlan :=
  { sourceSlot := 1, map := { coeffs := #[#[1]], bias := #[0] }, sourceShape := #[4], oobPolicy := .zeroPad }
def readGForHCoupled : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }, sourceShape := #[4], oobPolicy := .zeroPad }

def termGGCoupled : TermPlan :=
  { iterationShape := #[3], contextPos := #[0], outputPos := #[], reductionPos := #[]
  , factors := #[.read readGForGCoupled] }
def termHGCoupled : TermPlan :=
  { iterationShape := #[3], contextPos := #[0], outputPos := #[], reductionPos := #[]
  , factors := #[.read readHForGCoupled] }
def termGHCoupled : TermPlan :=
  { iterationShape := #[3], contextPos := #[0], outputPos := #[], reductionPos := #[]
  , factors := #[.read readGForHCoupled] }

def stepAssignGCoupled : AssignPlan :=
  { contextShape := #[3], destinationSlot := 2, outputShape := #[], terms := #[termGGCoupled, termHGCoupled]
  , algebra := admittedAlgebra }
def stepAssignHCoupled : AssignPlan :=
  { contextShape := #[3], destinationSlot := 3, outputShape := #[], terms := #[termGHCoupled]
  , algebra := admittedAlgebra }

def stepBlockCoupled : RawPlanBlock :=
  { contextShape := #[3]
  , tensorSigs := #[{ shape := #[4], dtype := .f64 }, { shape := #[4], dtype := .f64 }
                  , { shape := #[], dtype := .f64 }, { shape := #[], dtype := .f64 }]
  , inputs := #[0, 1], steps := #[.assign stepAssignGCoupled, .assign stepAssignHCoupled], outputs := #[2, 3] }

def stepCaptureGCoupled : BlockCapture := { inputSlot := 0, source := .state 0 }
def stepCaptureHCoupled : BlockCapture := { inputSlot := 1, source := .state 1 }

def stepWriteGCoupled : StateWriteMap :=
  { outputSlot := 2, stateIndex := 0, map := { coeffs := #[#[1]], bias := #[1] } }
def stepWriteHCoupled : StateWriteMap :=
  { outputSlot := 3, stateIndex := 1, map := { coeffs := #[#[1]], bias := #[1] } }

def coupledScan : RawScanPlan :=
  { states := #[stateGCoupled, stateHCoupled]
  , baseBlock := baseBlockCoupled, baseCaptures := #[baseCaptureCCoupled]
  , baseWrites := #[baseWriteGCoupled, baseWriteHCoupled]
  , stepBlock := stepBlockCoupled, stepCaptures := #[stepCaptureGCoupled, stepCaptureHCoupled]
  , stepWrites := #[stepWriteGCoupled, stepWriteHCoupled]
  , historyExtents := #[4]
  , iterationOrder := .axisZeroFastest, boundaryPolicy := .zeroThenBaseOverlay
  , snapshotPolicy := .immutablePreStep }

def outerStoreCoupled : Array DenseTensor :=
  #[ { shape := [], data := #[1.0] }
   , { shape := [4], data := Array.replicate 4 0.0 }
   , { shape := [4], data := Array.replicate 4 0.0 } ]

-- Fixture 4: coupled G/H. Verified: G = [1,2,3,5], H = [1,1,2,3].
run_cmd do
  match checkScanPlan outerSigsCoupled coupledScan with
  | .error e => throwError s!"F4 (coupled) checkScanPlan rejected: {repr e}"
  | .ok checked =>
      match runDenseScan outerSigsCoupled checked outerStoreCoupled with
      | .error e => throwError s!"F4 (coupled) runDenseScan error: {repr e}"
      | .ok result =>
          let G := result.getD 1 { shape := [], data := #[] }
          let H := result.getD 2 { shape := [], data := #[] }
          unless DenseTensor.approxEq G { shape := [4], data := #[1.0, 2.0, 3.0, 5.0] } do
            throwError s!"F4 (coupled): wrong G {repr G.data}"
          unless DenseTensor.approxEq H { shape := [4], data := #[1.0, 1.0, 2.0, 3.0] } do
            throwError s!"F4 (coupled): wrong H {repr H.data}"

/-! ### Fixture 5: face-plus-point-override multi-base-write

F0's `dp` fixture, unmodified: a row-0 face write `dp[0, c] := ROWFACE[c]` (free over `c`) plus a
point override `dp[1,0] := ONE`. Reuses Part 1's `faceWrite`/`pointWrite` directly (same
`outputSlot`s, same geometry, already independently verified structurally-accepted by
`baseWriteRowsOk`/`writesCollide` in Part 1) — the base block's own outputs are slot 0 (ROWFACE,
passed through whole) and slot 1 (ONE, passed through whole), matching `faceWrite.outputSlot = 0` /
`pointWrite.outputSlot = 1` exactly, so no assignments are needed (both inputs are already their own
outputs, the same "input doubles as output" shape `baseBlock`/`baseBlockCoupled` use elsewhere).
`stepWriteDpMulti` reuses Part 1's `dpStepWrite`'s map (only the outputSlot differs, since this
scan's own step block numbers its output differently). -/

def outerSigsMultiBase : Array TensorSignature :=
  #[{ shape := #[2], dtype := .f64 }, { shape := #[], dtype := .f64 }
  , { shape := #[2,2], dtype := .f64 }, { shape := #[2,2], dtype := .f64 }]

def stateDpMulti : StateSlot :=
  { destSlot := 3, advancingDims := #[0,1], materialization := .completeHistory }

def baseBlockMultiBase : RawPlanBlock :=
  { contextShape := #[]
  , tensorSigs := #[{ shape := #[2], dtype := .f64 }, { shape := #[], dtype := .f64 }]
  , inputs := #[0, 1], steps := #[], outputs := #[0, 1] }

def baseCaptureRowfaceMulti : BlockCapture := { inputSlot := 0, source := .external 0 }
def baseCaptureOneMulti : BlockCapture := { inputSlot := 1, source := .external 1 }

def stepReadDpMulti : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1,0], #[0,1]], bias := #[0,0] }, sourceShape := #[2,2]
  , oobPolicy := .zeroPad }
def stepReadTMulti : ReadPlan :=
  { sourceSlot := 1, map := { coeffs := #[#[1,0], #[0,1]], bias := #[0,0] }, sourceShape := #[2,2]
  , oobPolicy := .zeroPad }
def termDpReadMulti : TermPlan :=
  { iterationShape := #[1,1], contextPos := #[0,1], outputPos := #[], reductionPos := #[]
  , factors := #[.read stepReadDpMulti] }
def termTReadMulti : TermPlan :=
  { iterationShape := #[1,1], contextPos := #[0,1], outputPos := #[], reductionPos := #[]
  , factors := #[.read stepReadTMulti] }
def stepAssignDpMulti : AssignPlan :=
  { contextShape := #[1,1], destinationSlot := 2, outputShape := #[], terms := #[termDpReadMulti, termTReadMulti]
  , algebra := admittedAlgebra }
def stepBlockMultiBase : RawPlanBlock :=
  { contextShape := #[1,1]
  , tensorSigs := #[{ shape := #[2,2], dtype := .f64 }, { shape := #[2,2], dtype := .f64 }, { shape := #[], dtype := .f64 }]
  , inputs := #[0, 1], steps := #[.assign stepAssignDpMulti], outputs := #[2] }
def stepCaptureDpMulti : BlockCapture := { inputSlot := 0, source := .state 0 }
def stepCaptureTMulti : BlockCapture := { inputSlot := 1, source := .external 2 }
def stepWriteDpMulti : StateWriteMap := { dpStepWrite with outputSlot := 2 }

def multiBaseScan : RawScanPlan :=
  { states := #[stateDpMulti]
  , baseBlock := baseBlockMultiBase, baseCaptures := #[baseCaptureRowfaceMulti, baseCaptureOneMulti]
  , baseWrites := #[faceWrite, pointWrite]
  , stepBlock := stepBlockMultiBase, stepCaptures := #[stepCaptureDpMulti, stepCaptureTMulti]
  , stepWrites := #[stepWriteDpMulti]
  , historyExtents := #[2,2]
  , iterationOrder := .axisZeroFastest, boundaryPolicy := .zeroThenBaseOverlay
  , snapshotPolicy := .immutablePreStep }

def outerStoreMultiBase : Array DenseTensor :=
  #[ { shape := [2], data := #[0.0, 1.0] }
   , { shape := [], data := #[1.0] }
   , { shape := [2,2], data := #[1.0,1.0,1.0,1.0] }
   , { shape := [2,2], data := Array.replicate 4 0.0 } ]

/-! #### `writeFreeExtentMismatch`: a free face WIDER than the state's own dimension

The final whole-branch review's Critical finding, reproduced on this fixture. Before the predecessor
of `outputRowExtentsAgree` existed, `checkWrites` compared only free positions' RANK/ORDER against the
block output (`baseWriteRowsOk`'s `outputShapeSize` is `shape.size`, a COUNT), never their SIZE — so
declaring `ROWFACE` as shape `[5]` while `dp`'s own free dimension is size `2` was accepted, and
`runDenseScan` then committed `ROWFACE[2..4]` through `flatIndex` into cells belonging to other rows
(or past the end of `dp.data` entirely).

Only two fields differ from `multiBaseScan`: outer slot 0 and the base block's input-0 signature
both become `[5]` (they must move together, or `captureSignatureMismatch` fires first and the
extent check is never reached). `dp` itself is untouched at `[2,2]`, so `faceWrite`'s free row —
state dim 1, size `2` — now disagrees with the block output's size `5` at free position `0`. -/

def outerSigsFreeExtentMismatch : Array TensorSignature :=
  outerSigsMultiBase.set! 0 { shape := #[5], dtype := .f64 }

def baseBlockFreeExtentMismatch : RawPlanBlock :=
  { baseBlockMultiBase with
    tensorSigs := baseBlockMultiBase.tensorSigs.set! 0 { shape := #[5], dtype := .f64 } }

def freeExtentMismatchScan : RawScanPlan :=
  { multiBaseScan with baseBlock := baseBlockFreeExtentMismatch }

-- The predicate itself, on the exact rows involved: `faceRows`'s free row is state dim 1.
#guard outputRowExtentsAgree #[2,2] #[2] faceRows == true
#guard outputRowExtentsAgree #[2,2] #[5] faceRows == false

-- writeFreeExtentMismatch: accepted before the fix (`checkScanPlan` returned `.ok`, and
-- `runDenseScan` then wrote out of region), rejected now.
run_cmd do
  match checkScanPlan outerSigsFreeExtentMismatch freeExtentMismatchScan with
  | .ok _ =>
      throwError "a base write whose free face is WIDER than the state's own dimension should have \
been rejected — this is the final-review Critical finding"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.writeFreeExtentMismatch 0 0 #[2,2] #[5]) do
        throwError s!"writeFreeExtentMismatch: wrong error {repr e}"

/-! #### `writePinnedLiteralOutOfRange`: a base write PINNED outside the state's own dimension

The sibling of the finding above, same failure class, found while documenting that fix and
independently reproduced by a second reviewer. Geometry admission recognizes a row as `.pinned lit`
without ever inspecting `lit`'s VALUE: `baseWriteRowsOk` requires only that SOME advancing dimension
be pinned to literal `0`, so with `dp`'s `advancingDims = #[0,1]`, `pointWrite`'s dim-1 `0` alone
satisfied that rule and left the dim-0 literal completely unconstrained. `dp[5, 0] := ONE` on a
`[2,2]` state passed `checkScanPlan`, and `commitWrite` then reached `Array.set!` out of range
(`lean_array_set_panic`, or a silent commit to the wrong cell).

One field differs from `multiBaseScan`: `pointWrite`'s dim-0 bias `1 -> 5`. Nothing else moves — the
write is still fully pinned (scalar output, no free rows), still admitted by `baseWriteRowsOk`, and
still non-colliding with `faceWrite` (row `5` vs row `0` are different literals), so the plan
reaches the new check with every earlier check passed. -/

def outOfRangePointWrite : StateWriteMap :=
  { pointWrite with map := { coeffs := #[#[], #[]], bias := #[5, 0] } }

def outOfRangePointRows : Array (Option WriteRowKind) := writeRowKinds 2 0 outOfRangePointWrite

-- Still admitted by the geometry rule — that is exactly why a separate value check is needed.
#guard baseWriteRowsOk #[0, 1] 0 outOfRangePointRows
#guard writesCollide faceRows outOfRangePointRows == false

-- The predicate itself, on the exact rows involved (`pointRows` is the real, in-range fixture).
#guard pinnedLiteralsInRange #[2,2] pointRows == true
#guard pinnedLiteralsInRange #[2,2] outOfRangePointRows == false
-- A NEGATIVE literal is out of range too (`Int.toNat` would silently clamp it to `0`).
#guard pinnedLiteralsInRange #[2,2] (writeRowKinds 2 0
  { pointWrite with map := { coeffs := #[#[], #[]], bias := #[-1, 0] } }) == false

def pinnedOutOfRangeScan : RawScanPlan :=
  { multiBaseScan with baseWrites := #[faceWrite, outOfRangePointWrite] }

-- writePinnedLiteralOutOfRange: accepted before the fix (`checkScanPlan` returned `.ok`, and
-- `runDenseScan` then panicked in `Array.set!`), rejected now. Locator is base write index 1
-- (`faceWrite` at index 0 passes first), state 0, whose shape is `#[2,2]`.
run_cmd do
  match checkScanPlan outerSigsMultiBase pinnedOutOfRangeScan with
  | .ok _ =>
      throwError "a base write PINNED outside the state's own dimension should have been rejected \
— this is the sibling of the final-review Critical free-extent finding"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.writePinnedLiteralOutOfRange 1 0 #[2,2]) do
        throwError s!"writePinnedLiteralOutOfRange: wrong error {repr e}"

-- Fixture 5: face-plus-point-override multi-base-write. Verified: dp = [0,1,1,1] (row-major [2,2]).
run_cmd do
  match checkScanPlan outerSigsMultiBase multiBaseScan with
  | .error e => throwError s!"F5 (multi-base-write) checkScanPlan rejected: {repr e}"
  | .ok checked =>
      match runDenseScan outerSigsMultiBase checked outerStoreMultiBase with
      | .error e => throwError s!"F5 (multi-base-write) runDenseScan error: {repr e}"
      | .ok result =>
          let dp := result.getD 3 { shape := [], data := #[] }
          unless DenseTensor.approxEq dp { shape := [2,2], data := #[0.0, 1.0, 1.0, 1.0] } do
            throwError s!"F5 (multi-base-write): wrong result {repr dp.data}"

/-! ### Fixture 6: asymmetric rectangular `2×3`, all-axis `+1`

`historyExtents := #[2,3]` — two DIFFERENT per-axis extents (`r` size 2, `c` size 3) — so
`stepExtents = #[1,2]`. `G[r,0] := Z[r]` — a genuine free-over-`r` base write (row1/`c` pinned to
`0`) — matching F0's original fixture intent, now that `commitWrite` executes free positions
correctly. The base block passes `Z` straight through as its own output (no assignment needed, same
"input doubles as output" shape used throughout this file). -/

def outerSigsAsym : Array TensorSignature :=
  #[{ shape := #[2], dtype := .f64 }, { shape := #[2,3], dtype := .f64 }, { shape := #[2,3], dtype := .f64 }]

def stateGAsym : StateSlot := { destSlot := 2, advancingDims := #[0,1], materialization := .completeHistory }

def baseBlockAsym : RawPlanBlock :=
  { contextShape := #[], tensorSigs := #[{ shape := #[2], dtype := .f64 }]
  , inputs := #[0], steps := #[], outputs := #[0] }

def baseCaptureZAsym : BlockCapture := { inputSlot := 0, source := .external 0 }

-- G[r, 0] := Z[r] — r free (output position 0), c pinned to 0 (touches the lower boundary).
def baseWriteGFaceAsym : StateWriteMap :=
  { outputSlot := 0, stateIndex := 0, map := { coeffs := #[#[1], #[0]], bias := #[0, 0] } }

def stepReadGAsym : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1,0], #[0,1]], bias := #[0,0] }, sourceShape := #[2,3]
  , oobPolicy := .zeroPad }
def stepReadAAsym : ReadPlan :=
  { sourceSlot := 1, map := { coeffs := #[#[1,0], #[0,1]], bias := #[0,0] }, sourceShape := #[2,3]
  , oobPolicy := .zeroPad }
def termGAsym : TermPlan :=
  { iterationShape := #[1,2], contextPos := #[0,1], outputPos := #[], reductionPos := #[]
  , factors := #[.read stepReadGAsym] }
def termAAsym : TermPlan :=
  { iterationShape := #[1,2], contextPos := #[0,1], outputPos := #[], reductionPos := #[]
  , factors := #[.read stepReadAAsym] }
def stepAssignAsym : AssignPlan :=
  { contextShape := #[1,2], destinationSlot := 2, outputShape := #[], terms := #[termGAsym, termAAsym]
  , algebra := admittedAlgebra }
def stepBlockAsym : RawPlanBlock :=
  { contextShape := #[1,2]
  , tensorSigs := #[{ shape := #[2,3], dtype := .f64 }, { shape := #[2,3], dtype := .f64 }, { shape := #[], dtype := .f64 }]
  , inputs := #[0, 1], steps := #[.assign stepAssignAsym], outputs := #[2] }
def stepCaptureGAsym : BlockCapture := { inputSlot := 0, source := .state 0 }
def stepCaptureAAsym : BlockCapture := { inputSlot := 1, source := .external 1 }
def stepWriteGAsym : StateWriteMap :=
  { outputSlot := 2, stateIndex := 0, map := { coeffs := #[#[1,0], #[0,1]], bias := #[1,1] } }

def asymScan : RawScanPlan :=
  { states := #[stateGAsym]
  , baseBlock := baseBlockAsym, baseCaptures := #[baseCaptureZAsym]
  , baseWrites := #[baseWriteGFaceAsym]
  , stepBlock := stepBlockAsym, stepCaptures := #[stepCaptureGAsym, stepCaptureAAsym]
  , stepWrites := #[stepWriteGAsym]
  , historyExtents := #[2,3]
  , iterationOrder := .axisZeroFastest, boundaryPolicy := .zeroThenBaseOverlay
  , snapshotPolicy := .immutablePreStep }

def outerStoreAsym : Array DenseTensor :=
  #[ { shape := [2], data := #[2.0, 5.0] }
   , { shape := [2,3], data := Array.replicate 6 1.0 }
   , { shape := [2,3], data := Array.replicate 6 0.0 } ]

-- Fixture 6: asymmetric 2x3. Verified: G = [2,0,0, 5,3,1] (row-major [2,3]).
run_cmd do
  match checkScanPlan outerSigsAsym asymScan with
  | .error e => throwError s!"F6 (asymmetric) checkScanPlan rejected: {repr e}"
  | .ok checked =>
      match runDenseScan outerSigsAsym checked outerStoreAsym with
      | .error e => throwError s!"F6 (asymmetric) runDenseScan error: {repr e}"
      | .ok result =>
          let G := result.getD 2 { shape := [], data := #[] }
          unless DenseTensor.approxEq G { shape := [2,3], data := #[2.0,0.0,0.0, 5.0,3.0,1.0] } do
            throwError s!"F6 (asymmetric): wrong result {repr G.data}"

/-! ## Part 6: Task 3 — §11.4 mutation coverage

Three mutations, each a hand-modified COPY of `runDenseScan` (never the shipped function itself),
each demonstrating that a specific piece of the worker's behavior is load-bearing rather than
incidental. `commitWrite` (Scan.lean) is `private`, so each copy commits writes through a local
`commitWriteLocal` rather than reaching across the module boundary.

⚠️ `commitWriteLocal` is NOT a faithful copy of `commitWrite`: it is the SCALAR-OUTPUT-ONLY
specialization, reading element `0` at the single coordinate `applyAffine w.map iter` — which is
exactly the pre-fix `commitWrite` bug Fixtures 5/6 found (a genuine free-position write must place
EVERY element of its output, iterating `allCoords out.shape`). It stays valid only because every
mutation fixture below (`coupledScan`, `deepHistoryScan`, `linearScan`) has scalar step outputs and
no free-position write, where the two agree by `allCoords [] = [[]]`. Any future mutation fixture
with a free-position write must copy the real `commitWrite` equation instead of reusing this. -/

def commitWriteLocal (target : DenseTensor) (w : StateWriteMap) (blockStore : Array DenseTensor)
    (iter : List Int) : DenseTensor :=
  let coord := (applyAffine w.map iter).map Int.toNat
  let v := (blockStore.getD w.outputSlot { shape := [], data := #[] }).data.getD 0 0.0
  { target with data := target.data.set! (flatIndex target.shape coord) v }

/-! ### Mutation A: reverse the mixed-radix rank order

Decode each rank `r` from `domainSize - 1 - r` instead of `r` directly, on the coupled fixture (the
richest ordering: state-to-state coupling makes traversal order visibly observable). If order were
NOT actually load-bearing (e.g. if some other invariant made the result order-independent), this
mutation would still reproduce `[1,2,3,5]`/`[1,1,2,3]` — it does not. -/

def reversedDomainRank (D : Array Nat) (r : Nat) : Nat := mixedRadixDomainSize D - 1 - r

def runDenseScanReversedOrder (sigs : Array TensorSignature) (c : CheckedScanPlan)
    (outerStore : Array DenseTensor) : Except PositionalInputError (Array DenseTensor) := do
  let raw := c.raw
  let mut states : Array DenseTensor := raw.states.map (fun st =>
    let sig := sigs.getD st.destSlot { shape := #[], dtype := .f64 }
    { shape := sig.shape.toList, data := Array.replicate (sig.shape.toList.foldl (· * ·) 1) 0.0 })
  let baseExternalInputs ← raw.baseCaptures.mapM (fun cap => match cap.source with
    | .external slot => pure (outerStore.getD slot { shape := [], data := #[] })
    | .state _ => throw (PositionalInputError.missingSlot cap.inputSlot raw.baseCaptures.size))
  let baseStore ← runDenseBlock c.checkedBase [] baseExternalInputs
  for w in raw.baseWrites do
    let target := states.getD w.stateIndex { shape := [], data := #[] }
    states := states.set! w.stateIndex (commitWriteLocal target w baseStore [])
  let domainSize := mixedRadixDomainSize c.stepExtents
  for r in [0 : domainSize] do
    -- MUTATION: decode from the reversed rank instead of `r` directly (was: `mixedRadixUnrank
    -- c.stepExtents r`).
    let q := mixedRadixUnrank c.stepExtents (reversedDomainRank c.stepExtents r)
    let oldStates := states
    let stepInputs ← raw.stepCaptures.mapM (fun cap => match cap.source with
      | .external slot => pure (outerStore.getD slot { shape := [], data := #[] })
      | .state si => pure (oldStates.getD si { shape := [], data := #[] }))
    let ctx : List Int := q.toList.map Int.ofNat
    let stepStore ← runDenseBlock c.checkedStep ctx stepInputs
    let mut nextStates := states
    for w in raw.stepWrites do
      let target := nextStates.getD w.stateIndex { shape := [], data := #[] }
      nextStates := nextStates.set! w.stateIndex (commitWriteLocal target w stepStore ctx)
    states := nextStates
  let mut result := outerStore
  for h : si in [0 : raw.states.size] do
    result := result.set! raw.states[si].destSlot (states.getD si { shape := [], data := #[] })
  return result

-- Mutated: reversed rank order on the coupled fixture gives G = [1,2,0,0], not the real [1,2,3,5] —
-- ranks 2,3 get processed as if they were ranks 0,1 (mapped through `reversedDomainRank`, domainSize
-- 3 ⇒ r=0↦2, r=1↦1, r=2↦0), so the writes destined for positions 2,3 never actually run in the
-- correct order and the last two Fibonacci steps are lost. Restored (Fixture 4 above, real
-- `runDenseScan`, real rank order): G = [1,2,3,5], H = [1,1,2,3] — correct.
run_cmd do
  match checkScanPlan outerSigsCoupled coupledScan with
  | .error e => throwError s!"MutA checkScanPlan rejected: {repr e}"
  | .ok checked =>
      match runDenseScanReversedOrder outerSigsCoupled checked outerStoreCoupled with
      | .error e => throwError s!"MutA runDenseScan error: {repr e}"
      | .ok result =>
          let G := result.getD 1 { shape := [], data := #[] }
          if DenseTensor.approxEq G { shape := [4], data := #[1.0,2.0,3.0,5.0] } then
            throwError s!"MutA: reversed rank order should NOT reproduce the correct G, got {repr G.data}"
          unless DenseTensor.approxEq G { shape := [4], data := #[1.0,2.0,0.0,0.0] } do
            throwError s!"MutA: expected the specific wrong value [1,2,0,0], got {repr G.data}"

/-! ### Mutation B: change one step-write's `+1` bias

`classifyWriteRow` (Scan.lean) only recognizes `bias == 1` for an advancing row, so mutating a
fixture's OWN write map to any other bias is rejected by `checkScanPlan` itself before ever reaching
`runDenseScan` (structurally unreachable, same reason Part 2's `lookAheadStepWrite` mutation is a
CHECK-time rejection, not a value mismatch). So this mutation targets the WORKER's commit arithmetic
instead: every step write's bias is decremented by 1 before committing (i.e. "commit to `q` instead
of `q+1`"), on the real, unmutated `deepHistoryScan` fixture — simulating a worker that got the
canonical `+1` advancing convention wrong, independent of what the checked plan declares. -/

def runDenseScanBadStepBias (sigs : Array TensorSignature) (c : CheckedScanPlan)
    (outerStore : Array DenseTensor) : Except PositionalInputError (Array DenseTensor) := do
  let raw := c.raw
  let mut states : Array DenseTensor := raw.states.map (fun st =>
    let sig := sigs.getD st.destSlot { shape := #[], dtype := .f64 }
    { shape := sig.shape.toList, data := Array.replicate (sig.shape.toList.foldl (· * ·) 1) 0.0 })
  let baseExternalInputs ← raw.baseCaptures.mapM (fun cap => match cap.source with
    | .external slot => pure (outerStore.getD slot { shape := [], data := #[] })
    | .state _ => throw (PositionalInputError.missingSlot cap.inputSlot raw.baseCaptures.size))
  let baseStore ← runDenseBlock c.checkedBase [] baseExternalInputs
  for w in raw.baseWrites do
    let target := states.getD w.stateIndex { shape := [], data := #[] }
    states := states.set! w.stateIndex (commitWriteLocal target w baseStore [])
  let domainSize := mixedRadixDomainSize c.stepExtents
  for r in [0 : domainSize] do
    let q := mixedRadixUnrank c.stepExtents r
    let oldStates := states
    let stepInputs ← raw.stepCaptures.mapM (fun cap => match cap.source with
      | .external slot => pure (outerStore.getD slot { shape := [], data := #[] })
      | .state si => pure (oldStates.getD si { shape := [], data := #[] }))
    let ctx : List Int := q.toList.map Int.ofNat
    let stepStore ← runDenseBlock c.checkedStep ctx stepInputs
    let mut nextStates := states
    for w in raw.stepWrites do
      let target := nextStates.getD w.stateIndex { shape := [], data := #[] }
      -- MUTATION: decrement every bias by 1 before applying the write map (was: `w.map` unchanged).
      let mutatedMap : AffineMap := { w.map with bias := w.map.bias.map (· - 1) }
      let coord := (applyAffine mutatedMap ctx).map Int.toNat
      let v := (stepStore.getD w.outputSlot { shape := [], data := #[] }).data.getD 0 0.0
      nextStates := nextStates.set! w.stateIndex
        { target with data := target.data.set! (flatIndex target.shape coord) v }
    states := nextStates
  let mut result := outerStore
  for h : si in [0 : raw.states.size] do
    result := result.set! raw.states[si].destSlot (states.getD si { shape := [], data := #[] })
  return result

-- Mutated: every step write now lands one position early (`q` instead of `q+1`), so `q=0`
-- overwrites the freshly-written base value at position 0 with the pre-step (zero) read, and every
-- later position inherits zeros the same way. Deep-history G collapses to all zeros: [0,0,0,0,0].
-- Restored (Fixture 2 above, real `runDenseScan`, real `+1` bias): G = [5,0,0,5,0] — correct.
run_cmd do
  match checkScanPlan outerSigsDeepHistory deepHistoryScan with
  | .error e => throwError s!"MutB checkScanPlan rejected: {repr e}"
  | .ok checked =>
      match runDenseScanBadStepBias outerSigsDeepHistory checked outerStoreDeepHistory with
      | .error e => throwError s!"MutB runDenseScan error: {repr e}"
      | .ok result =>
          let G := result.getD 1 { shape := [], data := #[] }
          if DenseTensor.approxEq G { shape := [5], data := #[5.0,0.0,0.0,5.0,0.0] } then
            throwError s!"MutB: bias-decremented worker should NOT reproduce the correct G, got {repr G.data}"
          unless DenseTensor.approxEq G { shape := [5], data := #[0.0,0.0,0.0,0.0,0.0] } do
            throwError s!"MutB: expected the specific wrong value [0,0,0,0,0], got {repr G.data}"

/-! ### Mutation C: bind a state capture from a stale array

`runDenseScan`'s real step-input construction reads `oldStates`, refreshed at the START of every `r`
iteration from the then-current `states` (which already reflects every PRIOR iteration's committed
writes — the "immutable pre-step snapshot" is per-iteration, not per-scan). This copy instead
snapshots ONCE, before the domain loop begins, and every iteration's state capture reads that same
stale snapshot forever — on the real linear-scan fixture. -/

def runDenseScanStaleCapture (sigs : Array TensorSignature) (c : CheckedScanPlan)
    (outerStore : Array DenseTensor) : Except PositionalInputError (Array DenseTensor) := do
  let raw := c.raw
  let mut states : Array DenseTensor := raw.states.map (fun st =>
    let sig := sigs.getD st.destSlot { shape := #[], dtype := .f64 }
    { shape := sig.shape.toList, data := Array.replicate (sig.shape.toList.foldl (· * ·) 1) 0.0 })
  let baseExternalInputs ← raw.baseCaptures.mapM (fun cap => match cap.source with
    | .external slot => pure (outerStore.getD slot { shape := [], data := #[] })
    | .state _ => throw (PositionalInputError.missingSlot cap.inputSlot raw.baseCaptures.size))
  let baseStore ← runDenseBlock c.checkedBase [] baseExternalInputs
  for w in raw.baseWrites do
    let target := states.getD w.stateIndex { shape := [], data := #[] }
    states := states.set! w.stateIndex (commitWriteLocal target w baseStore [])
  let domainSize := mixedRadixDomainSize c.stepExtents
  -- MUTATION: snapshot ONCE, before the loop, instead of once per iteration (was: `let oldStates :=
  -- states` INSIDE the loop body, refreshed every `r`).
  let staleStates := states
  for r in [0 : domainSize] do
    let q := mixedRadixUnrank c.stepExtents r
    let stepInputs ← raw.stepCaptures.mapM (fun cap => match cap.source with
      | .external slot => pure (outerStore.getD slot { shape := [], data := #[] })
      | .state si => pure (staleStates.getD si { shape := [], data := #[] }))  -- MUTATION: never refreshed
    let ctx : List Int := q.toList.map Int.ofNat
    let stepStore ← runDenseBlock c.checkedStep ctx stepInputs
    let mut nextStates := states
    for w in raw.stepWrites do
      let target := nextStates.getD w.stateIndex { shape := [], data := #[] }
      nextStates := nextStates.set! w.stateIndex (commitWriteLocal target w stepStore ctx)
    states := nextStates
  let mut result := outerStore
  for h : si in [0 : raw.states.size] do
    result := result.set! raw.states[si].destSlot (states.getD si { shape := [], data := #[] })
  return result

-- Mutated: the linear scan's `l=1` step now reads S's STALE (base-only) snapshot at position 1
-- (still 0) instead of the freshly-written 11 from `l=0`'s step, giving S = [1,11,20] (20 = X[1] +
-- 0, not X[1] + S[1] = 20 + 11 = 31). Restored (Fixture 1 above, real `runDenseScan`, refreshed
-- snapshot every iteration): S = [1,11,31] — correct.
run_cmd do
  match checkScanPlan outerSigs linearScan with
  | .error e => throwError s!"MutC checkScanPlan rejected: {repr e}"
  | .ok checked =>
      match runDenseScanStaleCapture outerSigs checked outerStoreLinear with
      | .error e => throwError s!"MutC runDenseScan error: {repr e}"
      | .ok result =>
          let S := result.getD 2 { shape := [], data := #[] }
          if DenseTensor.approxEq S { shape := [3], data := #[1.0,11.0,31.0] } then
            throwError s!"MutC: stale-capture worker should NOT reproduce the correct S, got {repr S.data}"
          unless DenseTensor.approxEq S { shape := [3], data := #[1.0,11.0,20.0] } do
            throwError s!"MutC: expected the specific wrong value [1,11,20], got {repr S.data}"

/-! ## Part 7: Task 1 (F4) — write-map rank checks and capture-order resolution

Two soundness gaps in F3's shipped checker/worker, closed here before F4's Task 3 source compiler
builds on top of them.

**Gap 1**: `checkWrites` never validated that a `StateWriteMap`'s `AffineMap` actually has one
coefficient row and one bias entry per the state's own rank before `writeRowKinds` read it —
`writeRowKinds`/`classifyWriteRow` read row `d` via `Array.getD d ...`, silently substituting a
zero default for a SHORT array rather than rejecting it (and silently ignoring excess rows of an
OVER-length array). `coeffs` and `bias` are checked independently below, since they are separate
arrays that can disagree with the state's rank independently of each other.

**Gap 2**: `runDenseScan` built each block's input-value array by mapping over its OWN capture
array (`raw.baseCaptures`/`raw.stepCaptures`) in whatever order that array happened to be stored,
then passed the result POSITIONALLY into `runDenseBlock`, which binds `inputs[i]` to `raw.inputs[i]`
— `block.inputs`, sorted/deduplicated by `checkPlanBlock`, a SEPARATE order from the capture array's
own storage order. `checkCaptures` only guarantees the capture array is valid as a SET (every input
captured exactly once); nothing ties its storage order to `block.inputs`' order, so a capture array
not already sorted by `inputSlot` silently bound the wrong tensor to the wrong block input. -/

/-! ### Gap 1: coefficient/bias rank mismatch

Reuses Part 5's `multiBaseScan`/`outerSigsMultiBase` (`dp`, a rank-2 state) and Part 1's `faceWrite`
(base write index `0` of `multiBaseScan.baseWrites`) as the write under mutation, so every fixture
below reaches `checkWrites`' new rank checks with every earlier obligation (state index, output
slot, duplicate-output) already satisfied. -/

def shortCoeffsFaceWrite : StateWriteMap :=
  { faceWrite with map := { faceWrite.map with coeffs := #[#[0]] } }
def longCoeffsFaceWrite : StateWriteMap :=
  { faceWrite with map := { faceWrite.map with coeffs := #[#[0], #[1], #[0]] } }
def shortBiasFaceWrite : StateWriteMap :=
  { faceWrite with map := { faceWrite.map with bias := #[0] } }
def longBiasFaceWrite : StateWriteMap :=
  { faceWrite with map := { faceWrite.map with bias := #[0, 0, 0] } }

-- writeCoeffRankMismatch: fewer coefficient rows than `dp`'s rank (2).
run_cmd do
  match checkScanPlan outerSigsMultiBase
      { multiBaseScan with baseWrites := #[shortCoeffsFaceWrite, pointWrite] } with
  | .ok _ =>
      throwError "a write with fewer coefficient rows than the state's rank should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.writeCoeffRankMismatch 0 0 2 1) do
        throwError s!"writeCoeffRankMismatch (short): wrong error {repr e}"

-- writeCoeffRankMismatch: more coefficient rows than `dp`'s rank.
run_cmd do
  match checkScanPlan outerSigsMultiBase
      { multiBaseScan with baseWrites := #[longCoeffsFaceWrite, pointWrite] } with
  | .ok _ =>
      throwError "a write with more coefficient rows than the state's rank should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.writeCoeffRankMismatch 0 0 2 3) do
        throwError s!"writeCoeffRankMismatch (long): wrong error {repr e}"

-- writeBiasRankMismatch: fewer bias entries than `dp`'s rank.
run_cmd do
  match checkScanPlan outerSigsMultiBase
      { multiBaseScan with baseWrites := #[shortBiasFaceWrite, pointWrite] } with
  | .ok _ =>
      throwError "a write with fewer bias entries than the state's rank should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.writeBiasRankMismatch 0 0 2 1) do
        throwError s!"writeBiasRankMismatch (short): wrong error {repr e}"

-- writeBiasRankMismatch: more bias entries than `dp`'s rank.
run_cmd do
  match checkScanPlan outerSigsMultiBase
      { multiBaseScan with baseWrites := #[longBiasFaceWrite, pointWrite] } with
  | .ok _ =>
      throwError "a write with more bias entries than the state's rank should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.writeBiasRankMismatch 0 0 2 3) do
        throwError s!"writeBiasRankMismatch (long): wrong error {repr e}"

-- The same check applies to a STEP write (`Loc.block false`), confirming the rank obligation is not
-- accidentally base-only: `stepWriteDpMulti` (Part 5) with one coefficient row dropped.
def shortCoeffsStepWrite : StateWriteMap :=
  { stepWriteDpMulti with map := { stepWriteDpMulti.map with coeffs := #[#[1, 0]] } }

run_cmd do
  match checkScanPlan outerSigsMultiBase { multiBaseScan with stepWrites := #[shortCoeffsStepWrite] } with
  | .ok _ =>
      throwError
        "a step write with fewer coefficient rows than the state's rank should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block false] (.writeCoeffRankMismatch 0 0 2 1) do
        throwError s!"writeCoeffRankMismatch (step): wrong error {repr e}"

/-! ### Gap 2: capture-array-order resolution

Each fixture below stores its capture array deliberately NOT in sorted-`inputSlot` order (the exact
condition `checkCaptures` never rules out), then compares the REAL `runDenseScan` against
`runDenseScanOldCaptureOrder` — a hand-modified copy reproducing the pre-fix behavior (mapping over
the capture array in its own stored order, `commitWriteLocal`-based per Part 6's convention since
`commitWrite` is `private`). If the fix were not load-bearing, both would agree; they do not. -/

def runDenseScanOldCaptureOrder (sigs : Array TensorSignature) (c : CheckedScanPlan)
    (outerStore : Array DenseTensor) : Except PositionalInputError (Array DenseTensor) := do
  let raw := c.raw
  let mut states : Array DenseTensor := raw.states.map (fun st =>
    let sig := sigs.getD st.destSlot { shape := #[], dtype := .f64 }
    { shape := sig.shape.toList, data := Array.replicate (sig.shape.toList.foldl (· * ·) 1) 0.0 })
  -- MUTATION (the pre-Task-1 bug): map over the capture array in ITS OWN stored order instead of
  -- resolving each of `block.inputs`' slots by lookup — passed positionally into `runDenseBlock`
  -- regardless of whether that order matches `raw.baseBlock.inputs`'/`raw.stepBlock.inputs`' sorted
  -- order.
  let baseExternalInputs ← raw.baseCaptures.mapM (fun cap => match cap.source with
    | .external slot => pure (outerStore.getD slot { shape := [], data := #[] })
    | .state _ => throw (PositionalInputError.missingSlot cap.inputSlot raw.baseCaptures.size))  -- unreachable: checked
  let baseStore ← runDenseBlock c.checkedBase [] baseExternalInputs
  for w in raw.baseWrites do
    let target := states.getD w.stateIndex { shape := [], data := #[] }
    states := states.set! w.stateIndex (commitWriteLocal target w baseStore [])
  let domainSize := mixedRadixDomainSize c.stepExtents
  for r in [0 : domainSize] do
    let q := mixedRadixUnrank c.stepExtents r
    let oldStates := states
    -- MUTATION: same as above, for the step block's captures.
    let stepInputs ← raw.stepCaptures.mapM (fun cap => match cap.source with
      | .external slot => pure (outerStore.getD slot { shape := [], data := #[] })
      | .state si => pure (oldStates.getD si { shape := [], data := #[] }))
    let ctx : List Int := q.toList.map Int.ofNat
    let stepStore ← runDenseBlock c.checkedStep ctx stepInputs
    let mut nextStates := states
    for w in raw.stepWrites do
      let target := nextStates.getD w.stateIndex { shape := [], data := #[] }
      nextStates := nextStates.set! w.stateIndex (commitWriteLocal target w stepStore ctx)
    states := nextStates
  let mut result := outerStore
  for h : si in [0 : raw.states.size] do
    result := result.set! raw.states[si].destSlot (states.getD si { shape := [], data := #[] })
  return result

/-! #### Base-capture reordering (external-only, same-shaped inputs)

Two independent extent-one states `G3`/`H3` (Fixture 3's shape, so the step loop runs zero times and
only the base path is exercised) fed by a two-input base block whose captures are stored in REVERSED
`inputSlot` order — the capture for input `1` listed before the capture for input `0`. Both inputs
share the same scalar shape, so `checkCaptures`'s own signature check cannot distinguish a correct
binding from a swapped one; only positional-vs-lookup resolution can. -/

def outerSigsBaseReorder : Array TensorSignature :=
  #[{ shape := #[], dtype := .f64 }, { shape := #[], dtype := .f64 }
  , { shape := #[1], dtype := .f64 }, { shape := #[1], dtype := .f64 }]

def stateG3 : StateSlot := { destSlot := 2, advancingDims := #[0], materialization := .completeHistory }
def stateH3 : StateSlot := { destSlot := 3, advancingDims := #[0], materialization := .completeHistory }

def baseBlockReorder : RawPlanBlock :=
  { contextShape := #[]
  , tensorSigs := #[{ shape := #[], dtype := .f64 }, { shape := #[], dtype := .f64 }]
  , inputs := #[0, 1], steps := #[], outputs := #[0, 1] }

-- Deliberately reversed: the capture for input slot `1` is stored BEFORE the capture for input
-- slot `0`.
def baseCaptureBReorder : BlockCapture := { inputSlot := 1, source := .external 1 }
def baseCaptureAReorder : BlockCapture := { inputSlot := 0, source := .external 0 }

def baseWriteG3 : StateWriteMap :=
  { outputSlot := 0, stateIndex := 0, map := { coeffs := #[#[]], bias := #[0] } }
def baseWriteH3 : StateWriteMap :=
  { outputSlot := 1, stateIndex := 1, map := { coeffs := #[#[]], bias := #[0] } }

def stepReadG3 : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }, sourceShape := #[1], oobPolicy := .zeroPad }
def stepReadH3 : ReadPlan :=
  { sourceSlot := 1, map := { coeffs := #[#[1]], bias := #[0] }, sourceShape := #[1], oobPolicy := .zeroPad }
def termG3 : TermPlan :=
  { iterationShape := #[0], contextPos := #[0], outputPos := #[], reductionPos := #[], factors := #[.read stepReadG3] }
def termH3 : TermPlan :=
  { iterationShape := #[0], contextPos := #[0], outputPos := #[], reductionPos := #[], factors := #[.read stepReadH3] }
def stepAssignG3 : AssignPlan :=
  { contextShape := #[0], destinationSlot := 2, outputShape := #[], terms := #[termG3], algebra := admittedAlgebra }
def stepAssignH3 : AssignPlan :=
  { contextShape := #[0], destinationSlot := 3, outputShape := #[], terms := #[termH3], algebra := admittedAlgebra }
def stepBlockReorder : RawPlanBlock :=
  { contextShape := #[0]
  , tensorSigs := #[{ shape := #[1], dtype := .f64 }, { shape := #[1], dtype := .f64 }
                  , { shape := #[], dtype := .f64 }, { shape := #[], dtype := .f64 }]
  , inputs := #[0, 1], steps := #[.assign stepAssignG3, .assign stepAssignH3], outputs := #[2, 3] }
def stepCaptureG3 : BlockCapture := { inputSlot := 0, source := .state 0 }
def stepCaptureH3 : BlockCapture := { inputSlot := 1, source := .state 1 }
def stepWriteG3 : StateWriteMap :=
  { outputSlot := 2, stateIndex := 0, map := { coeffs := #[#[1]], bias := #[1] } }
def stepWriteH3 : StateWriteMap :=
  { outputSlot := 3, stateIndex := 1, map := { coeffs := #[#[1]], bias := #[1] } }

def baseReorderScan : RawScanPlan :=
  { states := #[stateG3, stateH3]
  , baseBlock := baseBlockReorder, baseCaptures := #[baseCaptureBReorder, baseCaptureAReorder]
  , baseWrites := #[baseWriteG3, baseWriteH3]
  , stepBlock := stepBlockReorder, stepCaptures := #[stepCaptureG3, stepCaptureH3]
  , stepWrites := #[stepWriteG3, stepWriteH3]
  , historyExtents := #[1]
  , iterationOrder := .axisZeroFastest, boundaryPolicy := .zeroThenBaseOverlay
  , snapshotPolicy := .immutablePreStep }

def outerStoreBaseReorder : Array DenseTensor :=
  #[ { shape := [], data := #[7.0] }, { shape := [], data := #[3.0] }
   , { shape := [1], data := #[0.0] }, { shape := [1], data := #[0.0] } ]

-- The fix: the real `runDenseScan` resolves each block input by `inputSlot` lookup, so the reversed
-- storage order in `baseCaptures` has no effect. G3 = external slot 0 = 7, H3 = external slot 1 = 3.
run_cmd do
  match checkScanPlan outerSigsBaseReorder baseReorderScan with
  | .error e => throwError s!"baseReorder (real) checkScanPlan rejected: {repr e}"
  | .ok checked =>
      match runDenseScan outerSigsBaseReorder checked outerStoreBaseReorder with
      | .error e => throwError s!"baseReorder (real) runDenseScan error: {repr e}"
      | .ok result =>
          let G3 := result.getD 2 { shape := [], data := #[] }
          let H3 := result.getD 3 { shape := [], data := #[] }
          unless DenseTensor.approxEq G3 { shape := [1], data := #[7.0] } do
            throwError s!"baseReorder (real): wrong G3 {repr G3.data}"
          unless DenseTensor.approxEq H3 { shape := [1], data := #[3.0] } do
            throwError s!"baseReorder (real): wrong H3 {repr H3.data}"

-- The bug reproduced: the old, positional-order worker maps over `baseCaptures` in its OWN stored
-- order (`[input-1's capture, input-0's capture]`), so `runDenseBlock` binds slot 0 ↦ external 1
-- (= 3) and slot 1 ↦ external 0 (= 7) — G3 and H3 come out SWAPPED: G3 = 3, H3 = 7.
run_cmd do
  match checkScanPlan outerSigsBaseReorder baseReorderScan with
  | .error e => throwError s!"baseReorder (old) checkScanPlan rejected: {repr e}"
  | .ok checked =>
      match runDenseScanOldCaptureOrder outerSigsBaseReorder checked outerStoreBaseReorder with
      | .error e => throwError s!"baseReorder (old) runDenseScan error: {repr e}"
      | .ok result =>
          let G3 := result.getD 2 { shape := [], data := #[] }
          let H3 := result.getD 3 { shape := [], data := #[] }
          if DenseTensor.approxEq G3 { shape := [1], data := #[7.0] } then
            throwError s!"baseReorder (old): should NOT reproduce the correct G3, got {repr G3.data}"
          unless DenseTensor.approxEq G3 { shape := [1], data := #[3.0] } do
            throwError s!"baseReorder (old): expected the specific wrong value G3 = 3, got {repr G3.data}"
          if DenseTensor.approxEq H3 { shape := [1], data := #[3.0] } then
            throwError s!"baseReorder (old): should NOT reproduce the correct H3, got {repr H3.data}"
          unless DenseTensor.approxEq H3 { shape := [1], data := #[7.0] } do
            throwError s!"baseReorder (old): expected the specific wrong value H3 = 7, got {repr H3.data}"

/-! #### Coupled-state step-capture reordering

Reuses Part 5's `coupledScan` (Fibonacci-shaped `G`/`H`) verbatim except for one field:
`stepCaptures` stores `H`'s capture before `G`'s, though `G`'s `inputSlot` (`0`) is lower. Under the
fix this has no effect (Fixture 4's `G = [1,2,3,5]`, `H = [1,1,2,3]` reproduced exactly). Under the
old positional-order worker, `stepBlockCoupled`'s input slot 0 (meant for `G`) instead receives `H`,
and slot 1 (meant for `H`) receives `G`, EVERY iteration: `H`'s recurrence (`stepAssignHCoupled`
reads ONLY slot 0) becomes `H[l+1] := H[l]` instead of `G[l]`, so `H` freezes at its base value
forever (`[1,1,1,1]`). `G`'s recurrence (`stepAssignGCoupled` sums BOTH slots) is, per iteration,
unaffected by which slot holds which real value — but it still consumes `H`'s value from the
PRECEDING iteration, which is itself already corrupted from iteration 2 onward, so `G` silently
diverges too, one step later than `H` does (`[1,2,3,4]` instead of `[1,2,3,5]`). This is exactly why
the fixture asserts EXACT histories for BOTH states rather than just checking "something changed" —
a capture-order bug can leave one output looking right for a while and still be wrong. -/

def coupledStepReorderScan : RawScanPlan :=
  { coupledScan with stepCaptures := #[stepCaptureHCoupled, stepCaptureGCoupled] }

-- The fix: real `runDenseScan` reproduces Fixture 4 exactly, regardless of `stepCaptures`' order.
run_cmd do
  match checkScanPlan outerSigsCoupled coupledStepReorderScan with
  | .error e => throwError s!"coupledStepReorder (real) checkScanPlan rejected: {repr e}"
  | .ok checked =>
      match runDenseScan outerSigsCoupled checked outerStoreCoupled with
      | .error e => throwError s!"coupledStepReorder (real) runDenseScan error: {repr e}"
      | .ok result =>
          let G := result.getD 1 { shape := [], data := #[] }
          let H := result.getD 2 { shape := [], data := #[] }
          unless DenseTensor.approxEq G { shape := [4], data := #[1.0, 2.0, 3.0, 5.0] } do
            throwError s!"coupledStepReorder (real): wrong G {repr G.data}"
          unless DenseTensor.approxEq H { shape := [4], data := #[1.0, 1.0, 2.0, 3.0] } do
            throwError s!"coupledStepReorder (real): wrong H {repr H.data}"

-- The bug reproduced: H freezes at its base value; G then diverges too, one step later.
run_cmd do
  match checkScanPlan outerSigsCoupled coupledStepReorderScan with
  | .error e => throwError s!"coupledStepReorder (old) checkScanPlan rejected: {repr e}"
  | .ok checked =>
      match runDenseScanOldCaptureOrder outerSigsCoupled checked outerStoreCoupled with
      | .error e => throwError s!"coupledStepReorder (old) runDenseScan error: {repr e}"
      | .ok result =>
          let G := result.getD 1 { shape := [], data := #[] }
          let H := result.getD 2 { shape := [], data := #[] }
          if DenseTensor.approxEq G { shape := [4], data := #[1.0, 2.0, 3.0, 5.0] } then
            throwError s!"coupledStepReorder (old): G should NOT reproduce the correct sequence, got {repr G.data}"
          unless DenseTensor.approxEq G { shape := [4], data := #[1.0, 2.0, 3.0, 4.0] } do
            throwError s!"coupledStepReorder (old): expected the specific wrong value G = [1,2,3,4], got {repr G.data}"
          if DenseTensor.approxEq H { shape := [4], data := #[1.0, 1.0, 2.0, 3.0] } then
            throwError s!"coupledStepReorder (old): H should NOT reproduce the correct sequence, got {repr H.data}"
          unless DenseTensor.approxEq H { shape := [4], data := #[1.0, 1.0, 1.0, 1.0] } do
            throwError s!"coupledStepReorder (old): expected the specific wrong value H = [1,1,1,1], got {repr H.data}"

/-! ## Part 8: F4 final review — a non-`.free` row at a NON-advancing state dimension

The Critical finding of F4's final whole-branch review, and the FOURTH instance of one gap shape
across F3/F4 (free extents, pinned literals, write-map rank, this): a geometry predicate that says
which rows MUST be a given kind without saying which rows MAY NOT be.

Before S-B, `stepWriteRowsOk`'s clause 2 pinned every ADVANCING dimension to `.advancing i`. Its positional-cover
clause then filtered the non-advancing dimensions with `match r with | some (.free p) => some p | _
=> none` — so a non-`.free` row at a non-advancing dimension mapped to `none` and was DROPPED from
the `List.range outputShapeSize` comparison rather than rejected. It was then invisible to both value
checks downstream too: the old free-only extent predicate matched only `.free`, `pinnedLiteralsInRange` only
`.pinned`.

The drop is only unnoticed when the count still matches, which a SCALAR block output guarantees:
`List.range 0 = []`, so `[] == []` holds no matter how many rows were dropped. A non-scalar output
sometimes caught it by accident but not in general — e.g. state rank 3, `advancingDims := #[0]`,
output rank 1, rows `[.advancing 0, .free 0, .advancing 0]`: dim 2 is dropped, `[0] == List.range 1`
still holds, and it was accepted pre-fix. The scalar-output fixtures below are the smallest
reproduction, not the only shape that reached this. (Clause 3 is universally quantified over
non-advancing dimensions, so it rejects that rank-3 case too.) Note that for `stateW` — rank 2, one advancing dimension — a scalar
step output admits NO valid write at all: the one non-advancing dimension must be `.free p`, and
there is no output position for `p` to name. Every scalar-output step write here is therefore
malformed by construction; the question is only whether the checker says so.

The `.advancing`-at-a-non-advancing-dimension case is the memory-unsafe one. Its coordinate is
`ctx[i] + 1`, bounded by `advancingSizeMismatch` only against `stateShape[advancingDims[i]]` — a
DIFFERENT dimension — so it reached `commitWrite`, which deliberately omits `inBoundsPerDim` and
trusts the checker. The review's run of `advancingAtNonAdvancingScan` below reported `"checkScanPlan
ACCEPTED the plan"` and then produced three distinct failures in one execution: `q=0` wrote coord
`[1,1]` (flat 3, in range by luck); `q=1` wrote coord `[2,2]`, out of range on dim 1, but
`flatIndex [4,2] [2,2] = 6` ALIASED onto a valid address and silently committed `5.0` into cell
`(3,0)` with no diagnostic whatsoever; `q=2` wrote coord `[3,3]`, flat `9 ≥ 8`, tripping
`lean_array_set_panic`, which dropped the write and let execution continue and return `.ok`.

The `.pinned`-at-a-non-advancing-dimension case is memory-safe — `pinnedLiteralsInRange` does range
check it — but it is still not the canonical rectangular all-axis `+1` geometry §5.1/§7.3 fixes, and
it leaves whole slices of the state silently unwritten.

Fixed by a third `stepWriteRowsOk` clause requiring every non-advancing dimension to actually BE an
output-bearing row (`.free`, and now `.strided`), rather than merely requiring that the rows which
happen to be present cover `List.range outputShapeSize`. -/

def outerSigsW : Array TensorSignature :=
  #[{ shape := #[2], dtype := .f64 }      -- 0 = E0, the base seed face
  , { shape := #[3], dtype := .f64 }      -- 1 = Xw, a step-time external read over the context axis
  , { shape := #[4, 2], dtype := .f64 }]  -- 2 = W, the state: dim 0 advances, dim 1 does not

def stateW : StateSlot := { destSlot := 2, advancingDims := #[0], materialization := .completeHistory }

def baseBlockW : RawPlanBlock :=
  { contextShape := #[], tensorSigs := #[{ shape := #[2], dtype := .f64 }]
  , inputs := #[0], steps := #[], outputs := #[0] }

def baseCaptureW : BlockCapture := { inputSlot := 0, source := .external 0 }

-- W[0, j] := E0[j] — dim 0 (advancing) pinned to the lower boundary, dim 1 free onto the face.
def baseWriteW : StateWriteMap :=
  { outputSlot := 0, stateIndex := 0, map := { coeffs := #[#[0], #[1]], bias := #[0, 0] } }

/-! ### The canonical control: a face-shaped step output, non-advancing dim genuinely `.free` -/

def stepReadWCanon : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[0, 1]], bias := #[0] }
  , sourceShape := #[2], oobPolicy := .zeroPad }

def stepTermWCanon : TermPlan :=
  { iterationShape := #[3, 2], contextPos := #[0], outputPos := #[1], reductionPos := #[]
  , factors := #[.read stepReadWCanon] }

def stepAssignWCanon : AssignPlan :=
  { contextShape := #[3], destinationSlot := 1, outputShape := #[2], terms := #[stepTermWCanon]
  , algebra := admittedAlgebra }

def stepBlockWCanon : RawPlanBlock :=
  { contextShape := #[3]
  , tensorSigs := #[{ shape := #[2], dtype := .f64 }, { shape := #[2], dtype := .f64 }]
  , inputs := #[0], steps := #[.assign stepAssignWCanon], outputs := #[1] }

def stepCaptureWCanon : BlockCapture := { inputSlot := 0, source := .external 0 }

-- W[l+1, j] := <face> — dim 0 `.advancing 0`, dim 1 `.free 0`. The intended geometry.
def stepWriteWCanon : StateWriteMap :=
  { outputSlot := 1, stateIndex := 0, map := { coeffs := #[#[1, 0], #[0, 1]], bias := #[1, 0] } }

def canonicalWScan : RawScanPlan :=
  { states := #[stateW]
  , baseBlock := baseBlockW, baseCaptures := #[baseCaptureW], baseWrites := #[baseWriteW]
  , stepBlock := stepBlockWCanon, stepCaptures := #[stepCaptureWCanon], stepWrites := #[stepWriteWCanon]
  , historyExtents := #[4]
  , iterationOrder := .axisZeroFastest, boundaryPolicy := .zeroThenBaseOverlay
  , snapshotPolicy := .immutablePreStep }

-- Accept: proves the new clause does not over-reject a legitimate non-advancing `.free` dimension.
-- (`nonAdvancingScan` in Part 4 makes the same point from the read side; this one is the write side,
-- on the very state the two rejections below mutate.)
run_cmd do
  match checkScanPlan outerSigsW canonicalWScan with
  | .error e =>
      throwError s!"checkScanPlan rejected the canonical face-shaped step write over a \
non-advancing dimension: {repr e}"
  | .ok _checked => pure ()

/-! ### The scalar-output step block the two rejections share -/

def stepReadWScalar : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[3], oobPolicy := .zeroPad }

def stepTermWScalar : TermPlan :=
  { iterationShape := #[3], contextPos := #[0], outputPos := #[], reductionPos := #[]
  , factors := #[.read stepReadWScalar] }

def stepAssignWScalar : AssignPlan :=
  { contextShape := #[3], destinationSlot := 1, outputShape := #[], terms := #[stepTermWScalar]
  , algebra := admittedAlgebra }

def stepBlockWScalar : RawPlanBlock :=
  { contextShape := #[3]
  , tensorSigs := #[{ shape := #[3], dtype := .f64 }, { shape := #[], dtype := .f64 }]
  , inputs := #[0], steps := #[.assign stepAssignWScalar], outputs := #[1] }

def stepCaptureWScalar : BlockCapture := { inputSlot := 0, source := .external 1 }

/-! ### Rejection 1 — `.advancing` at a non-advancing dimension (the memory-unsafe one)

Dim 0 is legitimately `.advancing 0`; dim 1 is ALSO `.advancing 0`, bound to the same context
position, so its coordinate runs `1, 2, 3` against a declared extent of `2`. -/

def advancingAtNonAdvancingStepWrite : StateWriteMap :=
  { outputSlot := 1, stateIndex := 0, map := { coeffs := #[#[1], #[1]], bias := #[1, 1] } }

def advancingAtNonAdvancingScan : RawScanPlan :=
  { canonicalWScan with
    stepBlock := stepBlockWScalar, stepCaptures := #[stepCaptureWScalar]
  , stepWrites := #[advancingAtNonAdvancingStepWrite] }

run_cmd do
  match checkScanPlan outerSigsW advancingAtNonAdvancingScan with
  | .ok _ =>
      throwError "a step write with an `.advancing` row at a NON-advancing state dimension should \
have been rejected — it is unbounded at `commitWrite`, which aliases onto an unrelated in-bounds \
cell with no diagnostic and then panics in `Array.set!`"
  | .error e =>
      unless e == Located.mk [Loc.block false] (.writeGeometryNotAdmitted 0) do
        throwError s!"advancing-at-non-advancing-dim: wrong error {repr e}"

/-! ### Rejection 2 — `.pinned` at a non-advancing dimension (memory-safe, still wrong geometry)

Dim 1 is pinned to literal `1`, which `pinnedLiteralsInRange` accepts (`0 ≤ 1 < 2`), so nothing
downstream objects. The write is still not the canonical all-axis `+1` face: it silently leaves
`W[·, 0]` unwritten for every step. -/

def pinnedAtNonAdvancingStepWrite : StateWriteMap :=
  { outputSlot := 1, stateIndex := 0, map := { coeffs := #[#[1], #[0]], bias := #[1, 1] } }

def pinnedAtNonAdvancingScan : RawScanPlan :=
  { canonicalWScan with
    stepBlock := stepBlockWScalar, stepCaptures := #[stepCaptureWScalar]
  , stepWrites := #[pinnedAtNonAdvancingStepWrite] }

run_cmd do
  match checkScanPlan outerSigsW pinnedAtNonAdvancingScan with
  | .ok _ =>
      throwError "a step write with a `.pinned` row at a NON-advancing state dimension should have \
been rejected — it is in range but not the canonical all-axis `+1` face, and leaves a slice of the \
state silently unwritten"
  | .error e =>
      unless e == Located.mk [Loc.block false] (.writeGeometryNotAdmitted 0) do
        throwError s!"pinned-at-non-advancing-dim: wrong error {repr e}"

/-!
## `CheckedScanPlan` construction boundary (compile-time privacy check)

Pins that `checkScanPlan` is the only way to obtain a `CheckedScanPlan`, matching
`CheckedPrivacyTest.lean`'s check for `CheckedAssignPlan` and `BlockTest.lean`'s for
`CheckedPlanBlock`: the structure's constructor is `private mk ::`, so anonymous-constructor
notation (`⟨...⟩`) cannot be used to smuggle an unchecked `RawScanPlan` past `checkScanPlan` from
outside `LeanNCD.Eval.Plan`. This matters more here than for either predecessor, because
`runDenseScan` performs NO bounds recovery of its own (see `commitWrite`'s doc comment): a
`CheckedScanPlan` wrapped around a plan whose write geometry was never checked would write through
`flatIndex` at unvalidated coordinates.

As in both precedents, the negative half is automated: the construction fence
(`scripts/check-sort-fence.py`) requires this refusal. The line below stays commented out; it must never be
uncommented in committed code, because it must NOT compile:

```
-- def smuggledScan : CheckedScanPlan := ⟨freeExtentMismatchScan⟩
```

Note the payload it names: `freeExtentMismatchScan` is the very plan the Critical-finding fixture
above proves `checkScanPlan` REJECTS, so this is exactly the bypass that would matter.

Manually verified (2026-08-15) by uncommenting that exact line (with `freeExtentMismatchScan :
RawScanPlan` already in scope above) and running, from `leanncd/`:

```
lake env lean test/Eval/Plan/ScanTest.lean
```

Observed failure, exit code 1, literal captured stdout/stderr:

```
test/Eval/Plan/ScanTest.lean:1288:38: error: Invalid `⟨...⟩` notation: Constructor for `LeanNCD.Eval.Plan.CheckedScanPlan` is marked as private
```

The line was re-commented immediately after confirming the failure; this file compiles clean with
it commented out, exercising only the positive half (normal construction via `checkScanPlan` works,
already exercised by every fixture above).
-/

/-! ## Task 4.4 — Boolean scan states: a hand-built raw donor + write-dtype equality (fixtures 4-7)

Fixture 4 clones `linearScan`/`outerSigs`/`stateS` (Part 2) into an ACCEPTED Boolean raw donor: the
outer seed `S0` and the state `S` become `.bool` (`X` stays `.f64` — a real source may feed a
Boolean assignment, plan §1.2.2), the step block's captured `S` and its own assignment's algebra
become Boolean (`admittedAlgebraBool`, real `termX`/`termS` reads UNCHANGED), and the base block's
"input-is-output shortcut" (Part 2's single slot serving as both capture and published output, with
no `.assign` step at all) is replaced with a genuine separate input/output pair joined by an
explicit Boolean identity assignment — matching the shape every OTHER base block in this file
already has, and letting fixture 5 corrupt that assignment's OWN output slot independently of the
capture. Fixtures 5-7 corrupt it to exercise `checkWrites`' new `writeDtypeMismatch` check
(Task 4.4), including its precedence over the pre-existing rank checks. -/

def outerSigsBool : Array TensorSignature :=
  #[{ shape := #[], dtype := .bool }, { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .bool }]

-- Base block: input slot 0 (captured seed, Boolean) and output slot 1 (Boolean identity result).
def baseIdentityRead : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[], bias := #[] }, sourceShape := #[], oobPolicy := .zeroPad }

def baseIdentityTerm : TermPlan :=
  { iterationShape := #[], contextPos := #[], outputPos := #[], reductionPos := #[]
  , factors := #[.read baseIdentityRead] }

def baseIdentityAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[], terms := #[baseIdentityTerm]
  , algebra := admittedAlgebraBool }

def baseBlockBool : RawPlanBlock :=
  { contextShape := #[]
  , tensorSigs := #[{ shape := #[], dtype := .bool }, { shape := #[], dtype := .bool }]
  , inputs := #[0], steps := #[.assign baseIdentityAssign], outputs := #[1] }

def baseWriteBoolS : StateWriteMap :=
  { outputSlot := 1, stateIndex := 0, map := { coeffs := #[#[]], bias := #[0] } }

-- Step block: `S`'s capture and result become Boolean; `X`'s capture (real) and the term/read
-- structure are Part 2's `termX`/`termS` verbatim, only the algebra changes.
def stepAssignBool : AssignPlan :=
  { contextShape := #[2], destinationSlot := 2, outputShape := #[], terms := #[termX, termS]
  , algebra := admittedAlgebraBool }

def stepBlockBool : RawPlanBlock :=
  { contextShape := #[2]
  , tensorSigs :=
      #[{ shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .bool }, { shape := #[], dtype := .bool }]
  , inputs := #[0, 1], steps := #[.assign stepAssignBool], outputs := #[2] }

def linearScanBool : RawScanPlan :=
  { states := #[stateS]
  , baseBlock := baseBlockBool, baseCaptures := #[baseCaptureS0], baseWrites := #[baseWriteBoolS]
  , stepBlock := stepBlockBool, stepCaptures := #[stepCaptureX, stepCaptureS], stepWrites := #[stepWriteS]
  , historyExtents := #[3]
  , iterationOrder := .axisZeroFastest, boundaryPolicy := .zeroThenBaseOverlay
  , snapshotPolicy := .immutablePreStep }

-- Fixture 4: accepted Boolean donor. `checkScanPlan` succeeds, and `runDenseScan` computes the
-- Boolean disjunction `S[l+1] := S[l] ∨ X[l]` (both `S0` and `X` are `1.0`/true throughout, so the
-- whole history stays `1.0` — distinguishing this from a real sum, which would strictly grow).
def outerStoreBoolLinear : Array DenseTensor :=
  #[ { shape := [], data := #[1.0] }
   , { shape := [3], data := #[1.0, 1.0, 1.0] }
   , { shape := [3], data := Array.replicate 3 0.0 } ]

run_cmd do
  match checkScanPlan outerSigsBool linearScanBool with
  | .error e => throwError s!"F4.4 fixture 4 (bool linear scan) checkScanPlan rejected: {repr e}"
  | .ok checked =>
      match runDenseScan outerSigsBool checked outerStoreBoolLinear with
      | .error e => throwError s!"F4.4 fixture 4 (bool linear scan) runDenseScan error: {repr e}"
      | .ok result =>
          let S := result.getD 2 { shape := [], data := #[] }
          unless DenseTensor.approxEq S { shape := [3], data := #[1.0, 1.0, 1.0] } do
            throwError s!"F4.4 fixture 4 (bool linear scan): wrong result {repr S.data}"

-- Fixture 5: the base block's output dtype reverts to `f64` and its assignment algebra to admitted
-- real sum-product, while the STATE destination (`outerSigsBool`) stays Boolean. Both fields change
-- together so the LOCAL block check (`checkPlanBlock`/`checkAssign`, which only compares a block's
-- own destination signature against its own algebra) stays internally consistent and the fixture
-- really reaches `checkWrites`' cross-check against the state's own dtype.
def baseBlockDtypeMismatch : RawPlanBlock :=
  { baseBlockBool with
    tensorSigs := #[{ shape := #[], dtype := .bool }, { shape := #[], dtype := .f64 }]
    , steps := #[.assign { baseIdentityAssign with algebra := admittedAlgebra }] }

run_cmd do
  match checkScanPlan outerSigsBool { linearScanBool with baseBlock := baseBlockDtypeMismatch } with
  | .ok _ => throwError "F4.4 fixture 5: base write/state dtype mismatch should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.writeDtypeMismatch 0 0 .bool .f64) do
        throwError s!"F4.4 fixture 5: wrong error {repr e}"

-- Fixture 6: the SAME paired change, only in the step block.
def stepBlockDtypeMismatch : RawPlanBlock :=
  { stepBlockBool with
    tensorSigs :=
      #[{ shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .bool }, { shape := #[], dtype := .f64 }]
    , steps := #[.assign { stepAssignBool with algebra := admittedAlgebra }] }

run_cmd do
  match checkScanPlan outerSigsBool { linearScanBool with stepBlock := stepBlockDtypeMismatch } with
  | .ok _ => throwError "F4.4 fixture 6: step write/state dtype mismatch should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block false] (.writeDtypeMismatch 0 0 .bool .f64) do
        throwError s!"F4.4 fixture 6: wrong error {repr e}"

-- Fixture 7: fixture 5's base dtype/algebra corruption, ADDITIONALLY with a corrupted write-map
-- coefficient rank (0 rows instead of the state's rank 1). Proves dtype checking precedes rank/
-- geometry: if rank were checked first this would report `writeCoeffRankMismatch`, not the dtype
-- error — either check alone would reject this write, so the ORDER is what this fixture pins.
def baseWriteBoolBadRank : StateWriteMap :=
  { baseWriteBoolS with map := { baseWriteBoolS.map with coeffs := #[] } }

run_cmd do
  match checkScanPlan outerSigsBool
      { linearScanBool with baseBlock := baseBlockDtypeMismatch, baseWrites := #[baseWriteBoolBadRank] } with
  | .ok _ => throwError "F4.4 fixture 7: dtype+rank corruption should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.writeDtypeMismatch 0 0 .bool .f64) do
        throwError s!"F4.4 fixture 7: wrong error (expected dtype to precede rank): {repr e}"

/-! ## Task 4 whole-branch review — unsupported dtypes on the scan path, and the signature-context tie

Fixtures 8-10 (`f32` admission) and 11-13 (`runDenseScan`'s stored signature table), both built on
the accepted Boolean donor above so they differ from it in exactly one thing. -/

-- Fixture 8: the STATE's own destination dtype is `f32`. Nothing on the scan path asked before: a
-- state destination is an OUTER slot, so `checkPlanBlock`'s per-step `checkAssign` (which does apply
-- `dtypeAdmitted`) never sees it, and both cross-checks that DO compare it — `checkWrites`'
-- `writeDtypeMismatch` and `checkCaptures`' `captureSignatureMismatch` — are equality checks a
-- matching pair of `f32`s satisfies perfectly. The state loop now rejects it outright, and BEFORE
-- the write check, so the diagnostic names the unsupported dtype rather than a downstream
-- disagreement with the (still Boolean) block output.
def outerSigsF32State : Array TensorSignature :=
  #[{ shape := #[], dtype := .bool }, { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f32 }]

run_cmd do
  match checkScanPlan outerSigsF32State linearScanBool with
  | .ok _ => throwError "review fixture 8: an f32 state destination should have been rejected"
  | .error e =>
      unless e == Located.mk [] (.stateDtypeNotAdmitted 0 2 .f32) do
        throwError s!"review fixture 8: wrong error {repr e}"

-- Fixture 9: an `f32` CAPTURE that no step ever reads. The base block gains a second input slot
-- (block-local slot 2) bound to a new outer slot 3, both `f32` — so the two signatures agree exactly
-- and `captureSignatureMismatch` cannot fire, while no `.assign` step reads the slot so
-- `checkAssign`'s own `dtypeNotAdmitted` never sees it either. Before any of these checks existed
-- the whole plan was accepted and executed, passing an `f32`-tagged tensor through the same
-- `Array Float` storage.
--
-- **The rejection this fixture now pins is `checkPlanBlock`'s, not `checkCaptures`'.** The f32
-- slice's Task 2 gave `checkPlanBlock` (`Block.lean`) a WHOLE-TABLE storage-kind gate that runs
-- before its outputs/wiring/per-step work, and `checkScanPlan` calls `checkPlanBlock` on both blocks
-- (lines above) BEFORE `checkCaptures`. This base block's table is `[bool, bool, f32]`, which
-- derives `.float32`, so the block itself is refused first — a STRICTER verdict reached without
-- consulting the capture list at all, and one that also covers an f32 block slot that is neither
-- read nor captured. `checkCaptures`' own `dtypeAdmitted` clause is retained (see the
-- producer-less naming guard just below) rather than deleted, per this repo's closed-family
-- discipline.
def outerSigsF32Capture : Array TensorSignature :=
  outerSigsBool.push { shape := #[], dtype := .f32 }

def baseBlockF32Capture : RawPlanBlock :=
  { baseBlockBool with
    tensorSigs := baseBlockBool.tensorSigs.push { shape := #[], dtype := .f32 }
    , inputs := #[0, 2] }

def f32CaptureExtra : BlockCapture := { inputSlot := 2, source := .external 3 }

run_cmd do
  match checkScanPlan outerSigsF32Capture
      { linearScanBool with baseBlock := baseBlockF32Capture
                          , baseCaptures := #[baseCaptureS0, f32CaptureExtra] } with
  | .ok _ => throwError "review fixture 9: an f32 capture should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.block (.storageKindNotAdmitted .float32)) do
        throwError s!"review fixture 9: wrong error {repr e}"

/- `captureDtypeNotAdmitted` has no producer left: `dtypeAdmitted` rejects only `.f32`, and any
   block table containing an `f32` slot now derives `.float32` (or, mixed with an `f64` slot,
   `mixedStorageKinds`) at `checkPlanBlock`, which `checkScanPlan` runs first. Retained on
   `ScanPlanError` for the same reason every other shipped closed-family constructor is, and named
   directly here so the payload shape stays exercised. -/
#guard (ScanPlanError.captureDtypeNotAdmitted 1 2 .f32)
  == ScanPlanError.captureDtypeNotAdmitted 1 2 .f32

-- Fixture 10: the acceptance sibling — the SAME extra unread input, `f64` instead of `f32`. One
-- dtype is all that separates it from fixture 9, so the rejection is about the dtype and not about
-- the extra capture, the extra input slot, or the widened outer table.
def outerSigsF64Capture : Array TensorSignature :=
  outerSigsBool.push { shape := #[], dtype := .f64 }

def baseBlockF64Capture : RawPlanBlock :=
  { baseBlockBool with
    tensorSigs := baseBlockBool.tensorSigs.push { shape := #[], dtype := .f64 }
    , inputs := #[0, 2] }

run_cmd do
  match checkScanPlan outerSigsF64Capture
      { linearScanBool with baseBlock := baseBlockF64Capture
                          , baseCaptures := #[baseCaptureS0, f32CaptureExtra] } with
  | .error e => throwError s!"review fixture 10: the f64 sibling was rejected: {repr e}"
  | .ok _ => pure ()

-- Fixtures 11-13: `CheckedScanPlan` now STORES the table it was validated against, and
-- `runDenseScan` runs from that table while requiring the caller's argument to equal it exactly.
-- Before the tie, `checkScanPlan` could validate the `#[3]`-shaped state above and `runDenseScan` be
-- handed a table saying `#[1]`: allocation followed the caller, `commitWrite`'s advancing row then
-- wrote at index 1 of a one-element tensor, and the run returned `.ok` with an `Array.set!` panic
-- message emitted. Both substitutions below are now typed rejections, and fixture 4 above is the
-- valid sibling (same checked plan, its own table, correct Boolean history).

/-- Same SHAPES, different dtypes: every slot is `f64` where the validated table said `bool`. Not a
    shape attack at all — it would allocate identically — which is exactly why the tie is EXACT
    equality of the table rather than a shape comparison. -/
def outerSigsBoolAsReal : Array TensorSignature :=
  outerSigsBool.map (fun s => { s with dtype := .f64 })

/-- Different SHAPE at the state's own destination slot: the shape the panic came from. -/
def outerSigsShortState : Array TensorSignature :=
  outerSigsBool.set! 2 { shape := #[1], dtype := .bool }

run_cmd do
  match checkScanPlan outerSigsBool linearScanBool with
  | .error e => throwError s!"review fixtures 11-13: the donor was rejected: {repr e}"
  | .ok checked =>
      -- 11: the stored table IS the one `checkScanPlan` validated against.
      unless checked.sigs == outerSigsBool do
        throwError s!"review fixture 11: stored signature context drifted: {repr checked.sigs}"
      -- 12: same-shape, different-dtype substitution.
      match runDenseScan outerSigsBoolAsReal checked outerStoreBoolLinear with
      | .ok _ => throwError "review fixture 12: an all-f64 substitute table was accepted"
      | .error e =>
          unless e == .signatureContextMismatch outerSigsBool outerSigsBoolAsReal do
            throwError s!"review fixture 12: wrong error {repr e}"
      -- 13: different-shape substitution — the one that used to panic in `Array.set!`.
      match runDenseScan outerSigsShortState checked outerStoreBoolLinear with
      | .ok _ => throwError "review fixture 13: a shorter-state substitute table was accepted"
      | .error e =>
          unless e == .signatureContextMismatch outerSigsBool outerSigsShortState do
            throwError s!"review fixture 13: wrong error {repr e}"
      -- and the valid sibling still runs, from the stored table, to the Boolean history.
      match runDenseScan outerSigsBool checked outerStoreBoolLinear with
      | .error e => throwError s!"review fixtures 11-13: the honest table was rejected: {repr e}"
      | .ok result =>
          let S := result.getD 2 { shape := [], data := #[] }
          unless DenseTensor.approxEq S { shape := [3], data := #[1.0, 1.0, 1.0] } do
            throwError s!"review fixtures 11-13: wrong result {repr S.data}"

-- Fixtures 14-19: the outer STORE's arity, the other half of the same boundary. The signature tie
-- above pins WHICH table the slots are indexed into; nothing pinned that the store actually HAS
-- those slots. `outerSigsBool` describes three, and every slot this function touches — each
-- capture's `.external slot`, each state's `destSlot` — is an index into it, so a store of length 2
-- sent the final destination loop's `Array.set! 2` out of range: `Array.set!` emits a panic message
-- and returns the array UNCHANGED, so the run reported `.ok` with `S` simply absent from the result.
-- The required length is now derived from `c.sigs` (the stored evidence, never the caller's `sigs`
-- argument) and checked before anything is allocated, read, or committed.
--
-- Equality is EXACT, in both directions and for the same reason as the tie: `runDensePlan` builds
-- the store it hands here at exactly `raw.tensorSigs.size` and checks its own input array with the
-- same exact `arityMismatch` rule, so a store of any other length was built against a different
-- table. Fixtures are ordered short → empty → long → tie-precedence → the two acceptance siblings.

/-- Too SHORT by one: slots 0 and 1 exist, the state's destination slot 2 does not. The exact store
    that reached `Array.set!` out of range and still returned `.ok`. -/
def outerStoreShort : Array DenseTensor := outerStoreBoolLinear.take 2

/-- Empty: the degenerate short case, where the failure would have been a wrong VALUE rather than a
    panic — `getD` resolves the base capture's slot 0 to an empty placeholder tensor, which
    `runDenseBlock` then rejects as a shape mismatch against the block's own signature. Rejected
    here instead, with the same store-level diagnosis as any other wrong length. -/
def outerStoreEmpty : Array DenseTensor := #[]

/-- Too LONG by one: every real slot is present and correct, plus a fourth the table never names. -/
def outerStoreLong : Array DenseTensor :=
  outerStoreBoolLinear.push { shape := [], data := #[0.0] }

/-- Right length, wrong per-tensor shape: slot 0 (the base block's captured seed, declared `#[]`)
    carries a `[2]` tensor. The arity check must not swallow the per-tensor checks that already
    existed — this still reaches `runDenseBlock`'s own `shapeMismatch`, in the BLOCK's slot
    numbering (its input slot 0), not a store-level verdict. -/
def outerStoreBadSeedShape : Array DenseTensor :=
  outerStoreBoolLinear.set! 0 { shape := [2], data := #[1.0, 1.0] }

-- Each fixture is its OWN `run_cmd` (a batched block aborts at its first `throwError`, which would
-- let one regression mask every fixture after it), re-deriving `checked` from the same donor.

-- 14: one slot short — the store the panic came from.
run_cmd do
  match checkScanPlan outerSigsBool linearScanBool with
  | .error e => throwError s!"review fixture 14: the donor was rejected: {repr e}"
  | .ok checked =>
      match runDenseScan outerSigsBool checked outerStoreShort with
      | .ok r => throwError s!"review fixture 14: a two-slot store was accepted: {repr r.size}"
      | .error e =>
          unless e == .storeArityMismatch 3 2 do
            throwError s!"review fixture 14: wrong error {repr e}"

-- 15: empty store.
run_cmd do
  match checkScanPlan outerSigsBool linearScanBool with
  | .error e => throwError s!"review fixture 15: the donor was rejected: {repr e}"
  | .ok checked =>
      match runDenseScan outerSigsBool checked outerStoreEmpty with
      | .ok _ => throwError "review fixture 15: an empty store was accepted"
      | .error e =>
          unless e == .storeArityMismatch 3 0 do
            throwError s!"review fixture 15: wrong error {repr e}"

-- 16: one slot too many.
run_cmd do
  match checkScanPlan outerSigsBool linearScanBool with
  | .error e => throwError s!"review fixture 16: the donor was rejected: {repr e}"
  | .ok checked =>
      match runDenseScan outerSigsBool checked outerStoreLong with
      | .ok _ => throwError "review fixture 16: a four-slot store was accepted"
      | .error e =>
          unless e == .storeArityMismatch 3 4 do
            throwError s!"review fixture 16: wrong error {repr e}"

-- 17: PRECEDENCE, pinned deterministically — a substitute table AND a wrong-length store report the
-- signature tie, because the required length is derived from the stored table and a caller
-- disagreeing about that table has not yet earned a verdict about its store.
run_cmd do
  match checkScanPlan outerSigsBool linearScanBool with
  | .error e => throwError s!"review fixture 17: the donor was rejected: {repr e}"
  | .ok checked =>
      match runDenseScan outerSigsBoolAsReal checked outerStoreLong with
      | .ok _ => throwError "review fixture 17: table + store attack was accepted"
      | .error e =>
          unless e == .signatureContextMismatch outerSigsBool outerSigsBoolAsReal do
            throwError s!"review fixture 17: the store arity check pre-empted the signature tie: {repr e}"

-- 18: the per-tensor shape checks survive, at the BLOCK's own slot numbering.
run_cmd do
  match checkScanPlan outerSigsBool linearScanBool with
  | .error e => throwError s!"review fixture 18: the donor was rejected: {repr e}"
  | .ok checked =>
      match runDenseScan outerSigsBool checked outerStoreBadSeedShape with
      | .ok _ => throwError "review fixture 18: a mis-shaped seed was accepted"
      | .error e =>
          unless e == .shapeMismatch 0 #[] [2] do
            throwError s!"review fixture 18: wrong error {repr e}"

-- 19: the acceptance sibling — the honest store of the honest length still runs to the Boolean
-- history, with the store's own length unchanged.
run_cmd do
  match checkScanPlan outerSigsBool linearScanBool with
  | .error e => throwError s!"review fixture 19: the donor was rejected: {repr e}"
  | .ok checked =>
      match runDenseScan outerSigsBool checked outerStoreBoolLinear with
      | .error e => throwError s!"review fixture 19: the honest store was rejected: {repr e}"
      | .ok result =>
          unless result.size == 3 do
            throwError s!"review fixture 19: store length changed: {repr result.size}"
          let S := result.getD 2 { shape := [], data := #[] }
          unless DenseTensor.approxEq S { shape := [3], data := #[1.0, 1.0, 1.0] } do
            throwError s!"review fixture 19: wrong result {repr S.data}"

/-! ## Part 9: the NEGATIVE half of the two write-geometry predicates

Every pre-existing `#guard` on `baseWriteRowsOk`/`stepWriteRowsOk` in this file is a positive
acceptance, and all three pre-existing plan-level `writeGeometryNotAdmitted` assertions carry
`Loc.block false`. So until this Part, any single clause of either predicate could be weakened to
`true` and the whole suite still passed, and no base-phase geometry rejection was pinned anywhere —
including against a `checkWrites` that reported the constant `false` in place of its own `isBase`
argument. This Part closes both halves: one negated predicate-level guard per clause, each isolated
so exactly ONE clause fails — with the single exception of `stepWriteRowsOk`'s clause 1, which no
rows array can violate alone, explained immediately below — plus three plan-level base-phase
rejections that pin the `Loc.block true` locator through `checkScanPlan`.

**The one clause no fixture can isolate, and why that is redundancy rather than a hole.**
`stepWriteRowsOk`'s first clause (`rows.all Option.isSome`) is implied by its second and third:
clause 2 forces every advancing dimension's row to BE `some (.advancing i)`, and clause 3 forces
every other dimension's row to BE `some (.free _)`, so no `none` row survives both. Any rows array
violating clause 1 therefore violates clause 2 or clause 3 as well, and weakening clause 1 alone
changes no verdict at all — the mutation that does so survives this whole file. Its guard below
records the co-violation rather than pretending to isolate it, and `stepWriteRowsOkNoClause1`'s
exhaustive agreement guard pins the redundancy itself, so "the mutation survives" is a checked claim
here rather than an uncovered clause.
`baseWriteRowsOk`'s own first clause is NOT redundant: its cover clause `filterMap`s a
`none` row away instead of rejecting it, and its boundary clause looks only at advancing dimensions,
so without clause 1 an unrecognized row at a non-advancing dimension is admitted.

**Why no base-phase row below is `.advancing`.** `checkWrites` sets `contextWidth := 0` for a base
write and `classifyWriteRow`'s `.advancing` arm needs `p < contextWidth`, so no base-phase row the
compiler can produce is ever `.advancing`. Every base-phase fixture here is therefore built from a
real `StateWriteMap` through `writeRowKinds`, not hand-assembled from constructors; the two
hand-assembled guards are flagged as such and both stay inside the reachable kinds. -/

/-! ### The chokepoint upstream of both predicates: `classifyWriteRow`'s two `c == 1` tests

Neither predicate can reject a geometry `classifyWriteRow` mis-recognizes, so the unit-coefficient
tests are load-bearing for everything below. Each of the two has its own guard here, because each
fails independently and neither of this Part's `none`-producing fixtures pins the free one — both of
those rows carry bias `1` as well, so they are refused for a second, independent reason and survive
a weakening of the coefficient test.

The free branch is directly adjacent to the strided branch: with its `c == 1` check dropped, a
stride-`k` row is mislabeled `.free 0`, bypassing the shared affine extent check. The guards below
pin the classifier order and keep the advancing half's unit-coefficient rule explicit. -/

-- Stride-2 projections are now recognized as `.strided` in the output half.
#guard classifyWriteRow 0 #[2] 0 == some (.strided 0 2 0)
#guard classifyWriteRow 2 #[0, 0, 2] 0 == some (.strided 0 2 0)
-- The advancing branch's own unit test: stride 2 at a CONTEXT position with the advancing bias.
-- (`unrecognizedStepRows` below is the fixture that catches this one through the predicate.)
#guard classifyWriteRow 2 #[2, 0] 1 == none

/-! ### `baseWriteRowsOk`, one negated guard per clause -/

-- Clause 1 (every row recognized), isolated: `pointWrite`'s dim-0 row gains coefficient `2`, which
-- `classifyWriteRow` refuses as a non-unit coefficient. Clause 2 cannot see the resulting `none` —
-- its `filterMap` drops the row and `[] == List.range 0` still holds — and dim 1 still pins
-- advancing dimension 1 to literal `0`, so clause 1 is the only one that fails.
def unrecognizedPointWrite : StateWriteMap :=
  { pointWrite with map := { coeffs := #[#[-2], #[]], bias := #[1, 0] } }

def unrecognizedPointRows : Array (Option WriteRowKind) := writeRowKinds 2 0 unrecognizedPointWrite

#guard unrecognizedPointRows == #[none, some (.pinned 0)]
#guard baseWriteRowsOk #[0, 1] 0 unrecognizedPointRows == false

-- Clause 2 (the free positions cover `List.range outputShapeSize`), isolated: `faceWrite`'s free
-- column row moves from domain position 0 to position 1, so the cover is `[1]` where
-- `List.range 1 = [0]`. Every row is still recognized and dim 0 is still pinned to literal `0`.
def offsetFaceWrite : StateWriteMap :=
  { faceWrite with map := { coeffs := #[#[0], #[0, 1]], bias := #[0, 0] } }

def offsetFaceRows : Array (Option WriteRowKind) := writeRowKinds 2 0 offsetFaceWrite

#guard offsetFaceRows == #[some (.pinned 0), some (.free 1)]
#guard baseWriteRowsOk #[0] 1 offsetFaceRows == false

-- The ORDER half of the same clause, which the fixture above does not exercise: a rank-3 state whose
-- two free rows cover exactly `{0, 1}` but in DECREASING order, so the equality fails on order
-- alone (`[1, 0]` vs `List.range 2 = [0, 1]`). Hand-assembled — the point is the row sequence, not
-- its provenance — and every kind in it is one a base write can really produce.
#guard baseWriteRowsOk #[2] 2 #[some (.free 1), some (.free 0), some (.pinned 0)] == false

-- Clause 3 (some advancing dimension pinned to literal `0` — the write touches the lower boundary),
-- isolated: `faceWrite`'s pinned row moves off the boundary to literal `1`. Every row is still
-- recognized and the cover is still `[0] == List.range 1`; only the boundary rule fails.
def offBoundaryFaceWrite : StateWriteMap :=
  { faceWrite with map := { coeffs := #[#[0], #[1]], bias := #[1, 0] } }

def offBoundaryFaceRows : Array (Option WriteRowKind) := writeRowKinds 2 0 offBoundaryFaceWrite

#guard offBoundaryFaceRows == #[some (.pinned 1), some (.free 0)]
#guard baseWriteRowsOk #[0] 1 offBoundaryFaceRows == false
-- And NOT a range failure: literal `1` is a valid coordinate for a `[2,2]` state, so
-- `pinnedLiteralsInRange` accepts these very rows. The rejection above is purely geometric — the
-- same division of labour `outOfRangePointRows` documents from the other side.
#guard pinnedLiteralsInRange #[2,2] offBoundaryFaceRows == true

/-! ### `stepWriteRowsOk`, one negated guard per clause -/

-- Clause 1 (every row recognized) at step phase. Co-violating by construction, per the note above:
-- `dpStepWrite`'s dim-1 row gains coefficient `2`, which `classifyWriteRow` refuses, and dim 1 is
-- itself an advancing dimension, so clause 2 fails on the same row. No rows array violates clause 1
-- alone.
--
-- That co-violation is not what makes this pair worth having. These two guards catch a weakened
-- `.advancing` CLASSIFICATION *through the predicate*, which no other fixture in the suite does:
-- dropping `c == 1` from `classifyWriteRow`'s advancing branch fails exactly three assertions and
-- nothing else — this pair, plus the advancing-branch chokepoint guard
-- `#guard classifyWriteRow 2 #[2, 0] 1 == none` above, which asserts the same rule directly on the
-- classifier. (Re-measured against the full default target during the final fix wave; the earlier
-- wording here said "the only assertions anywhere in the suite" and "exactly this pair", which was
-- true when it was written and stopped being true when that third guard was added one fix round
-- later, in this same Part.) So the pair carries the step-phase half of the chokepoint's
-- unit-coefficient rule, not merely a redundant record of clause 1.
def unrecognizedStepWrite : StateWriteMap :=
  { dpStepWrite with map := { coeffs := #[#[1, 0], #[0, 2]], bias := #[1, 1] } }

def unrecognizedStepRows : Array (Option WriteRowKind) := writeRowKinds 2 2 unrecognizedStepWrite

#guard unrecognizedStepRows == #[some (.advancing 0), none]
#guard stepWriteRowsOk #[0, 1] 0 unrecognizedStepRows == false

/-- `stepWriteRowsOk` with its FIRST clause deleted, and nothing else changed. A local oracle copy,
    never called by production code, whose only purpose is to turn the redundancy claim in this
    Part's header from prose into something that can fail: the mutation that weakens clause 1 to
    `true` survives the whole suite, and the honest reason is that clauses 2 and 3 already imply it,
    not that no fixture covers it.

    **The proof, so a reader hitting the failure can re-derive it rather than re-guess.** Two lines,
    for arbitrary rank and arbitrary `advancingDims`: clause 2 forces `rows.getD d none` to be
    `some (.advancing i)` at every `(d, i)` of `advancingDims.zipIdx`, so every advancing dimension's
    row is `some`; clause 3 forces every index NOT in `advancingDims` to be `some (.free _)`. Every
    index of `rows` is in exactly one of those two sets, so clauses 2 ∧ 3 imply
    `rows.all Option.isSome`, which is clause 1.

    **What the agreement check below is and is not.** It is a decidable SPOT CHECK of that proof over
    a finite window — rank-2 rows, `advancingDims ⊆ {0, 1}`, output ranks 0-2 — not a general result.
    The general claim is the two-line argument above; the check exists so that a change invalidating
    the argument is noticed by the build rather than by a later reader.

    Because this copy is FROZEN, the check is also a tripwire on clauses 2-4: any change to them the
    copy does not receive breaks it. That is deliberate and is the notice this file wants — if a
    later slice weakens clause 3 (adding a row kind its fall-through admits, say), clause 1 stops
    being redundant and the claim above stops being true, so the check should break rather than keep
    asserting it. Restoring it means re-deriving this copy from the changed predicate and
    re-checking the argument by hand. -/
def stepWriteRowsOkNoClause1 (advancingDims : Array Nat) (outputShapeSize : Nat)
    (rows : Array (Option WriteRowKind)) : Bool :=
  (advancingDims.toList.zipIdx.all (fun (d, i) => rows.getD d none == some (.advancing i))) &&
  (rows.toList.zipIdx.all (fun (r, d) => advancingDims.contains d ||
    (match r with
      | some (.free _) | some (.strided ..) => true
      | some (.pinned _) | some (.advancing _) | none => false))) &&
  ((rows.toList.zipIdx.filterMap (fun (r, d) =>
      if advancingDims.contains d then none else match r with
        | some (.free p) | some (.strided p ..) => some p
        | some (.pinned _) | some (.advancing _) | none => none))
    == List.range outputShapeSize)

/-- Every row classification reachable in a rank-2 write over a two-position domain, plus `none`.

    **This list is NOT tripwired — extend it by hand the moment `WriteRowKind` gains a
    constructor.** It is a plain list literal, so a new kind leaves it silently narrower than its own
    "every" claim: the agreement check below goes on passing over a window that no longer contains
    the new kind, and the one thing that check exists to notice — clause 1 ceasing to be redundant
    because clause 3's arms now admit the new kind — is precisely what would become invisible. The
    two compile errors inside `stepWriteRowsOkNoClause1` are the only prompt, and discharging them
    without extending this list turns the check into a tautology. -/
def allRowKinds : List (Option WriteRowKind) :=
  [none, some (.pinned 0), some (.pinned 1), some (.free 0), some (.free 1)
  , some (.advancing 0), some (.advancing 1)
  , some (.strided 0 2 0), some (.strided 1 2 1)]

-- The spot check: all 81 rank-2 rows arrays over those kinds x all four `advancingDims` subsets of
-- `{0, 1}` x output ranks 0-2, exactly 972 cases. A `run_cmd` rather than a `#guard` so the diagnostic
-- states the CLAIM — a bare `#guard` failure prints only "Expression evaluated to false", which
-- reads like a stale test rather than the notice it is.
run_cmd do
  unless allRowKinds.length * allRowKinds.length * 4 * 3 == 972 do
    throwError "the clause-1 agreement window must contain exactly 972 cases"
  let agree := allRowKinds.all (fun r0 => allRowKinds.all (fun r1 =>
    ([#[], #[0], #[1], #[0, 1]] : List (Array Nat)).all (fun adv =>
      ([0, 1, 2] : List Nat).all (fun n =>
        stepWriteRowsOk adv n #[r0, r1] == stepWriteRowsOkNoClause1 adv n #[r0, r1]))))
  unless agree do
    throwError "`stepWriteRowsOk`'s clause 1 is no longer implied by clauses 2-3, or clauses 2-4 \
changed without updating `stepWriteRowsOkNoClause1`: re-derive the copy from the current predicate \
and re-check the two-line argument in its docstring. Do NOT weaken this check — if clause 1 has \
become load-bearing, that is a real change to the admitted write geometry and the redundancy claim \
in this Part's header must be retracted with it."

-- Clause 2 (each advancing dimension is `.advancing i` at its OWN context position), isolated:
-- `dpStepWrite`'s dim-0 row becomes a `.free` projection of the block output instead of the
-- advancing successor — coefficient `1` at domain position 2, the first OUTPUT position, bias `0`.
-- Both dimensions advance, so clause 3 is vacuous and clause 4's cover skips them both.
def freeAtAdvancingStepWrite : StateWriteMap :=
  { dpStepWrite with map := { coeffs := #[#[0, 0, 1], #[0, 1]], bias := #[0, 1] } }

def freeAtAdvancingStepRows : Array (Option WriteRowKind) :=
  writeRowKinds 2 2 freeAtAdvancingStepWrite

#guard freeAtAdvancingStepRows == #[some (.free 0), some (.advancing 1)]
#guard stepWriteRowsOk #[0, 1] 0 freeAtAdvancingStepRows == false

-- The "at its OWN context position" half: both rows ARE `.advancing`, at each other's positions.
-- Clause 2 is the only clause that can see the swap — clause 4's cover skips advancing dimensions
-- entirely and clause 3 is vacuous when every dimension advances. Hand-assembled; `dpStepWrite`
-- with its two bias rows swapped would produce the same pair.
#guard stepWriteRowsOk #[0, 1] 0 #[some (.advancing 1), some (.advancing 0)] == false

-- Clause 3 (every non-advancing dimension actually IS `.free`), isolated, on Part 8's `W` state
-- (rank 2, only dimension 0 advancing) with its scalar step output: dim 1 is pinned to literal `1`
-- rather than free. Clause 4 cannot see it — the pinned row is `filterMap`ped away and
-- `[] == List.range 0` holds — which is exactly the F4 finding clause 3 was added for. Part 8
-- rejects this same write through `checkScanPlan`; this is the predicate-level half.
def pinnedAtNonAdvancingStepRows : Array (Option WriteRowKind) :=
  writeRowKinds 2 1 pinnedAtNonAdvancingStepWrite

#guard pinnedAtNonAdvancingStepRows == #[some (.advancing 0), some (.pinned 1)]
#guard stepWriteRowsOk #[0] 0 pinnedAtNonAdvancingStepRows == false

-- Clause 4 (the non-advancing dimensions' free positions cover `List.range outputShapeSize`),
-- isolated, on Part 8's canonical face-shaped step write: dim 1's coefficient moves one domain
-- position later, so it is still `.free` (clause 3 holds) and dim 0 is still `.advancing 0`
-- (clause 2 holds), but the cover is `[1]` against `List.range 1 = [0]`.
def offsetFreeStepWrite : StateWriteMap :=
  { stepWriteWCanon with map := { coeffs := #[#[1, 0], #[0, 0, 1]], bias := #[1, 0] } }

def offsetFreeStepRows : Array (Option WriteRowKind) := writeRowKinds 2 1 offsetFreeStepWrite

#guard offsetFreeStepRows == #[some (.advancing 0), some (.free 1)]
#guard stepWriteRowsOk #[0] 1 offsetFreeStepRows == false

/-! ### Plan-level: `writeGeometryNotAdmitted` with `Loc.block true`

All three pre-existing `writeGeometryNotAdmitted` assertions carry `Loc.block false`, so a
`checkWrites` reporting the constant `false` in place of its own `isBase` argument passed the whole
suite. These three pin the base leg of that locator, one per clause of `baseWriteRowsOk`, each
reached through `checkScanPlan` rather than the predicate directly. All three clauses turn out to be
plan-level constructible; nothing in `checkWrites` upstream of the geometry check inspects a
coefficient row's WIDTH, which is what makes clauses 1 and 2 reachable. -/

-- Clause 3, on Part 2's `linearScan`: the base write's single row pins advancing dimension 0 to
-- literal `1` instead of `0`, so it no longer touches the lower boundary. `S` is `[3]`, so `1` is
-- in range and `pinnedLiteralsInRange` would accept it — but that check never runs, because the
-- geometry verdict comes first. Base write index 0.
def offBoundaryBaseWriteS : StateWriteMap :=
  { baseWriteS with map := { baseWriteS.map with bias := #[1] } }

run_cmd do
  match checkScanPlan outerSigs { linearScan with baseWrites := #[offBoundaryBaseWriteS] } with
  | .ok _ =>
      throwError "a base write pinning its advancing dimension off the lower boundary should have \
been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.writeGeometryNotAdmitted 0) do
        throwError s!"base-phase clause-3 geometry rejection: wrong error {repr e}"

-- Clause 2, on Fixture 5's `multiBaseScan`: `faceWrite` is replaced by `offsetFaceWrite`, whose
-- free row names output position 1 of a rank-1 block output. Base write index 0.
run_cmd do
  match checkScanPlan outerSigsMultiBase
      { multiBaseScan with baseWrites := #[offsetFaceWrite, pointWrite] } with
  | .ok _ =>
      throwError "a base write whose free position does not cover the block output should have been \
rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.writeGeometryNotAdmitted 0) do
        throwError s!"base-phase clause-2 geometry rejection: wrong error {repr e}"

-- Clause 1, on the same donor, with `pointWrite` replaced by `unrecognizedPointWrite`. `faceWrite`
-- at index 0 is admitted first, so the locator is base write index 1 — the other half of the
-- `Loc.block`/`wi` pair, which no assertion in this file previously pinned at base phase.
run_cmd do
  match checkScanPlan outerSigsMultiBase
      { multiBaseScan with baseWrites := #[faceWrite, unrecognizedPointWrite] } with
  | .ok _ =>
      throwError "a base write with an unrecognized affine row should have been rejected"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.writeGeometryNotAdmitted 1) do
        throwError s!"base-phase clause-1 geometry rejection: wrong error {repr e}"

/-! ## Part 10: S-B Task 2 — positive strided scan-write geometry

All plans below are hand-built: they isolate the checked-plan boundary and do not claim source
reachability. Source lowering is Task 6. The accepted execution fixture proves only that an admitted
`StateWriteMap` is safe for the existing generic worker. -/

/-- Match on every constructor so a future row kind makes this witness helper fail to compile. -/
def classifyWitness (expected : WriteRowKind) (contextWidth : Nat)
    (coeffRow : Array Int) (bias : Int) : Bool :=
  match expected with
  | .pinned lit => classifyWriteRow contextWidth coeffRow bias == some (.pinned lit)
  | .free p => classifyWriteRow contextWidth coeffRow bias == some (.free p)
  | .advancing p => classifyWriteRow contextWidth coeffRow bias == some (.advancing p)
  | .strided p scale offset =>
      classifyWriteRow contextWidth coeffRow bias == some (.strided p scale offset)

-- Eight constructor/width witnesses.
#guard classifyWitness (.pinned 3) 0 #[] 3
#guard classifyWitness (.pinned 3) 2 #[0, 0, 0] 3
#guard classifyWitness (.free 0) 0 #[1] 0
#guard classifyWitness (.free 0) 2 #[0, 0, 1] 0
#guard classifyWitness (.advancing 0) 2 #[1, 0] 1
#guard classifyWriteRow 0 #[1] 1 == some (.strided 0 1 1)
#guard classifyWitness (.strided 0 2 1) 0 #[2] 1
#guard classifyWitness (.strided 0 2 1) 2 #[0, 0, 2] 1

-- Three malformed strided rows and the two review-correction witnesses.
#guard classifyWriteRow 0 #[-2] 0 == none
#guard classifyWriteRow 0 #[2] (-1) == none
#guard classifyWriteRow 0 #[2, 1] 0 == none
#guard classifyWriteRow 2 #[1, 0] 0 == none
#guard classifyWriteRow 0 #[1] 1 != some (.free 0)

def stridedBaseRows : Array (Option WriteRowKind) :=
  #[some (.pinned 0), some (.strided 0 2 0)]

def stridedStepRows : Array (Option WriteRowKind) :=
  #[some (.advancing 0), some (.strided 0 2 1)]

-- Base and step both admit a strided row at a non-advancing dimension.
#guard baseWriteRowsOk #[0] 1 stridedBaseRows
#guard stepWriteRowsOk #[0] 1 stridedStepRows

-- Base rows explicitly forbid `.advancing`, even in a hand-assembled width-zero boundary.
#guard baseWriteRowsOk #[0] 0 #[some (.pinned 0), some (.advancing 0)] == false

-- Review-correction donor: this satisfies recognition, cover, and boundary touch. It fails only
-- because the strided row occupies advancing dimension 1.
#guard baseWriteRowsOk #[0, 1] 2
    #[some (.pinned 0), some (.strided 0 2 0), some (.free 1)] == false
-- Moving that strided row to the non-advancing dimension is accepted; `.free` remains legal on an
-- advancing dimension for a multi-axis boundary face.
#guard baseWriteRowsOk #[0, 1] 2
    #[some (.pinned 0), some (.free 0), some (.strided 1 2 0)]

-- A step's advancing dimension still requires its exact `.advancing` row.
#guard stepWriteRowsOk #[0] 1 #[some (.strided 0 2 0), some (.free 0)] == false

def outerSigsStrided : Array TensorSignature :=
  #[{ shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 }
  , { shape := #[4, 6], dtype := .f64 }]

def stateStrided : StateSlot :=
  { destSlot := 2, advancingDims := #[0], materialization := .completeHistory }

def baseBlockStrided : RawPlanBlock :=
  { contextShape := #[], tensorSigs := #[{ shape := #[3], dtype := .f64 }]
  , inputs := #[0], steps := #[], outputs := #[0] }

def baseWriteStrided : StateWriteMap :=
  { outputSlot := 0, stateIndex := 0
  , map := { coeffs := #[#[0], #[2]], bias := #[0, 0] } }

def stepReadStrided : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[0, 1]], bias := #[0] }
  , sourceShape := #[3], oobPolicy := .zeroPad }

def stepTermStrided : TermPlan :=
  { iterationShape := #[3, 3], contextPos := #[0], outputPos := #[1], reductionPos := #[]
  , factors := #[.read stepReadStrided] }

def stepAssignStrided : AssignPlan :=
  { contextShape := #[3], destinationSlot := 1, outputShape := #[3]
  , terms := #[stepTermStrided], algebra := admittedAlgebra }

def stepBlockStrided : RawPlanBlock :=
  { contextShape := #[3]
  , tensorSigs := #[{ shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 }]
  , inputs := #[0], steps := #[.assign stepAssignStrided], outputs := #[1] }

def stepWriteStrided : StateWriteMap :=
  { outputSlot := 1, stateIndex := 0
  , map := { coeffs := #[#[1, 0], #[0, 2]], bias := #[1, 1] } }

def stridedScan : RawScanPlan :=
  { states := #[stateStrided]
  , baseBlock := baseBlockStrided
  , baseCaptures := #[{ inputSlot := 0, source := .external 0 }]
  , baseWrites := #[baseWriteStrided]
  , stepBlock := stepBlockStrided
  , stepCaptures := #[{ inputSlot := 0, source := .external 1 }]
  , stepWrites := #[stepWriteStrided]
  , historyExtents := #[4]
  , iterationOrder := .axisZeroFastest
  , boundaryPolicy := .zeroThenBaseOverlay
  , snapshotPolicy := .immutablePreStep }

def outerStoreStrided : Array DenseTensor :=
  #[{ shape := [3], data := #[10.0, 20.0, 30.0] }
  , { shape := [3], data := #[1.0, 2.0, 3.0] }
  , { shape := [4, 6], data := Array.replicate 24 0.0 }]

-- Both strided phases check and execute through the unchanged generic `commitWrite`.
run_cmd do
  match checkScanPlan outerSigsStrided stridedScan with
  | .error e => throwError s!"strided scan was rejected: {repr e}"
  | .ok checked =>
      match runDenseScan outerSigsStrided checked outerStoreStrided with
      | .error e => throwError s!"strided scan execution failed: {repr e}"
      | .ok result =>
          let actual := result.getD 2 { shape := [], data := #[] }
          let expected : DenseTensor :=
            { shape := [4, 6]
            , data := #[10.0, 0.0, 20.0, 0.0, 30.0, 0.0,
                        0.0, 1.0, 0.0, 2.0, 0.0, 3.0,
                        0.0, 1.0, 0.0, 2.0, 0.0, 3.0,
                        0.0, 1.0, 0.0, 2.0, 0.0, 3.0] }
          unless DenseTensor.approxEq actual expected do
            throwError s!"strided scan produced wrong state: {repr actual}"

-- Exact shared extent agreement for free and strided rows.
#guard outputRowExtentsAgree #[4, 6] #[3] stridedBaseRows
#guard outputRowExtentsAgree #[4, 5] #[3] stridedBaseRows == false
#guard outputRowExtentsAgree #[4, 6] #[3] stridedStepRows

def outerSigsStridedBaseMismatch : Array TensorSignature :=
  outerSigsStrided.set! 2 { shape := #[4, 5], dtype := .f64 }

run_cmd do
  match checkScanPlan outerSigsStridedBaseMismatch stridedScan with
  | .ok _ => throwError "a strided base write with the wrong destination extent was accepted"
  | .error e =>
      unless e == Located.mk [Loc.block true] (.writeFreeExtentMismatch 0 0 #[4, 5] #[3]) do
        throwError s!"strided base extent mismatch: wrong error {repr e}"

def outerSigsStridedStepMismatch : Array TensorSignature :=
  outerSigsStrided.set! 1 { shape := #[2], dtype := .f64 }

def stepReadStridedShort : ReadPlan :=
  { stepReadStrided with sourceShape := #[2] }

def stepTermStridedShort : TermPlan :=
  { stepTermStrided with iterationShape := #[3, 2], factors := #[.read stepReadStridedShort] }

def stepAssignStridedShort : AssignPlan :=
  { stepAssignStrided with outputShape := #[2], terms := #[stepTermStridedShort] }

def stepBlockStridedShort : RawPlanBlock :=
  { stepBlockStrided with
    tensorSigs := #[{ shape := #[2], dtype := .f64 }, { shape := #[2], dtype := .f64 }]
  , steps := #[.assign stepAssignStridedShort] }

def stridedStepExtentMismatchScan : RawScanPlan :=
  { stridedScan with stepBlock := stepBlockStridedShort }

run_cmd do
  match checkScanPlan outerSigsStridedStepMismatch stridedStepExtentMismatchScan with
  | .ok _ => throwError "a strided step write with the wrong destination extent was accepted"
  | .error e =>
      unless e == Located.mk [Loc.block false] (.writeFreeExtentMismatch 0 0 #[4, 6] #[2]) do
        throwError s!"strided step extent mismatch: wrong error {repr e}"

-- Equal-scale different residues are disjoint; all other new pairings stay conservative.
#guard writesCollide #[some (.strided 0 2 0)] #[some (.strided 0 2 1)] == false
#guard writesCollide #[some (.strided 0 2 0)] #[some (.strided 0 2 2)] == true
#guard writesCollide #[some (.strided 0 2 0)] #[some (.strided 0 3 1)] == true
#guard writesCollide #[some (.free 0)] #[some (.strided 0 2 1)] == true

def finiteStridedImage (scale offset : Int) (extent : Nat) : List Int :=
  (List.range extent).map (fun i => scale * Int.ofNat i + offset)

-- Exhaustive finite soundness check: 5·8·8 choices per row, hence 102,400 ordered pairs.
run_cmd do
  let scales : List Int := [1, 2, 3, 4, 5]
  let offsets : List Int := [0, 1, 2, 3, 4, 5, 6, 7]
  let extents : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]
  let mut checked := 0
  for scaleA in scales do
    for offsetA in offsets do
      for extentA in extents do
        for scaleB in scales do
          for offsetB in offsets do
            for extentB in extents do
              checked := checked + 1
              let rowsA := #[some (.strided 0 scaleA offsetA)]
              let rowsB := #[some (.strided 0 scaleB offsetB)]
              if !writesCollide rowsA rowsB then
                let imageA := finiteStridedImage scaleA offsetA extentA
                let imageB := finiteStridedImage scaleB offsetB extentB
                if imageA.any imageB.contains then
                  throwError s!"unsound modular disjointness: ({scaleA},{offsetA},{extentA}) / \
                    ({scaleB},{offsetB},{extentB})"
  unless checked == 102400 do
    throwError s!"collision soundness corpus ran {checked} cases, expected 102400"

/-! ## f32 slice Task 2, fixture 10: `checkScanPlan` stays Float-backed

`linearScan` above — the accepted linear self-recurrence — with its state, its captures, and its
block results all moved to binary32. `checkScanPlan` must STILL reject it, retaining
`stateDtypeNotAdmitted`: binary32 scans are admitted through the sibling `checkScanPlanF32` (added by
F32-C), never through `checkScanPlan` itself, which stays deliberately Float-backed so direct
construction cannot acquire `.float64` evidence for an f32 table — exactly as `checkAssign`/
`checkPointwise`/`checkAxiswise` already do beside their own binary32 siblings. -/

def outerSigsF32 : Array TensorSignature :=
  #[{ shape := #[], dtype := .f32 }, { shape := #[3], dtype := .f32 }, { shape := #[3], dtype := .f32 }]

def baseBlockF32 : RawPlanBlock :=
  { baseBlock with tensorSigs := #[{ shape := #[], dtype := .f32 }] }

def stepBlockF32 : RawPlanBlock :=
  { stepBlock with
    tensorSigs := #[{ shape := #[3], dtype := .f32 }, { shape := #[3], dtype := .f32 }
                   , { shape := #[], dtype := .f32 }]
    , steps := #[.assign { stepAssign with algebra := admittedAlgebraF32 }] }

def linearScanF32 : RawScanPlan :=
  { linearScan with baseBlock := baseBlockF32, stepBlock := stepBlockF32 }

run_cmd do
  match checkScanPlan outerSigsF32 linearScanF32 with
  | .ok _ => throwError "f32 fixture 10: an all-f32 scan should have been rejected"
  | .error e =>
      unless e == Located.mk [] (.stateDtypeNotAdmitted 0 2 .f32) do
        throwError s!"f32 fixture 10: wrong error {repr e}"

/-! ## Extent-aware causality oracle -/

/-- Every point of the box `[0, shape_0) x [0, shape_1) x ...`, position 0 first. -/
def ecBoxPoints : List Nat → List (List Nat)
  | [] => [[]]
  | e :: rest => (List.range e).flatMap fun v => (ecBoxPoints rest).map (v :: ·)

/-- The slot a row addresses at box point `x`. -/
def ecSlotAt (row : Array Int) (bias : Int) (x : List Nat) : Int :=
  x.zipIdx.foldl (fun a (v, p) => a + row.getD p 0 * (v : Int)) bias

/-- SAFE by definition: every box point addresses a slot `<=` its own scan coordinate. -/
def ecBruteSafe (shape : Array Nat) (row : Array Int) (bias : Int) (ctxPos : Nat) : Bool :=
  (ecBoxPoints shape.toList).all fun x => decide (ecSlotAt row bias x ≤ (x.getD ctxPos 0 : Int))

/-- 3 positions (0 = scan axis, 1 and 2 free), scan coefficient in {-1,0,1,2}, free coefficients and
    bias as below, every extent in 1..3. -/
def ecCases : List (Array Nat × Array Int × Int) := Id.run do
  let mut out := []
  for e0 in [1, 2, 3] do
    for e1 in [1, 2, 3] do
      for e2 in [1, 2, 3] do
        for c0 in [(-1 : Int), 0, 1, 2] do
          for c1 in [(-2 : Int), -1, 0, 1, 2] do
            for c2 in [(-2 : Int), -1, 0, 1, 2] do
              for b in [(-4 : Int), -3, -2, -1, 0, 1, 2, 3, 4] do
                out := (#[e0, e1, e2], #[c0, c1, c2], b) :: out
  return out

#guard ecCases.length == 24300
-- SOUNDNESS: whatever the predicate accepts is safe.
#guard ecCases.all fun (shape, row, b) =>
  !causalAdvancingRowIn shape #[0] row b 0 || ecBruteSafe shape row b 0
-- EXACTNESS inside the class it decides (scan coefficient 1): the bound is tight, not merely sufficient.
#guard ecCases.all fun (shape, row, b) =>
  row.getD 0 0 != 1 || (causalAdvancingRowIn shape #[0] row b 0 == ecBruteSafe shape row b 0)
-- NON-VACUITY: the grid has many accepted and many refused rows of that class.
#guard (ecCases.filter fun (shape, row, b) => row.getD 0 0 == 1 && causalAdvancingRowIn shape #[0] row b 0).length > 1000
#guard (ecCases.filter fun (shape, row, b) => row.getD 0 0 == 1 && !causalAdvancingRowIn shape #[0] row b 0).length > 1000
-- CONSERVATIVE outside the class: a scan coefficient other than 1 is always refused (constant, scaled reads).
#guard ecCases.all fun (shape, row, b) =>
  row.getD 0 0 == 1 || !causalAdvancingRowIn shape #[0] row b 0
-- THE STRICT RULE IS A SPECIAL CASE.
#guard ecCases.all fun (shape, row, b) =>
  !causalAdvancingRow row b 0 || causalAdvancingRowIn shape #[0] row b 0
-- ANOTHER context position (multi-axis scans) is never referenced.
#guard ecCases.all fun (shape, row, b) =>
  row.getD 1 0 == 0 || !causalAdvancingRowIn shape #[0, 1] row b 0

/-! ## Guarded causality oracle (`guardCertifiesRow`, the multiplier-1 branch)

A free-axis history read (`Kh[k, s]`, own-context coefficient 0) is causal only where a guard
`g(x) >= 0` holds; the certificate claims `slot <= t` at EVERY box point where the guard holds, for
EVERY extent. Brute force over a box: position 0 = the scan context `t`, 1 = an output position,
2 = a reduction position, extents in {1,3}. Read row: own context 0..1, output -1..2, reduction 0..1,
bias -2..1. Guard row: context {0,1}, output -1..1, reduction {-1,0}, bias -2..1. Measured counts
(stage 1b-i): 3,778 certified, 0 unsound; inside the class the rule decides (own coefficient 0,
guard context coefficient 1) 2,366 refused, of which 569 are brute-safe (the completeness gap). -/

/-- SAFE under a guard: every box point where the guard holds addresses a slot `<=` its scan
    coordinate (position 0). Points where the guard fails are free: the guard removes them. -/
def gcBruteSafe (shape : Array Nat) (row : Array Int) (bias : Int) (g : PosAffine) : Bool :=
  (ecBoxPoints shape.toList).all fun x =>
    decide (ecSlotAt g.coeffs g.bias x < 0) || decide (ecSlotAt row bias x ≤ (x.getD 0 0 : Int))

def gcCases : List (Array Nat × Array Int × Int × PosAffine) := Id.run do
  let mut out := []
  for e0 in [1, 3] do
    for e1 in [1, 3] do
      for e2 in [1, 3] do
        for a in [(0 : Int), 1] do
          for ro in [(-1 : Int), 0, 1, 2] do
            for rr in [(0 : Int), 1] do
              for rb in [(-2 : Int), -1, 0, 1] do
                for gc in [(0 : Int), 1] do
                  for go in [(-1 : Int), 0, 1] do
                    for gr in [(-1 : Int), 0] do
                      for gb in [(-2 : Int), -1, 0, 1] do
                        out := (#[e0, e1, e2], #[a, ro, rr], rb,
                          ({ coeffs := #[gc, go, gr], bias := gb } : PosAffine)) :: out
  return out

/-- A one-state read whose only advancing row is `row`/`bias`. -/
def gcRead (row : Array Int) (bias : Int) : ReadPlan :=
  { stepReadG with map := { coeffs := #[row], bias := #[bias] } }

/-- The guard as a `g >= 0` comparison leaf (`guardLeafRows .ge` returns exactly `g`). -/
def gcLeaf (g : PosAffine) : PosBoolExpr :=
  .rel .ge (.affine g) (.affine { coeffs := #[0, 0, 0], bias := 0 })

-- (5) CASE COUNT: 8 extent boxes x 64 read rows x 48 guards.
#guard gcCases.length == 24576
-- (1) SOUNDNESS, every case: a certified read never addresses a slot after `t` where the guard holds.
#guard gcCases.all fun (sh, r, b, g) => !guardCertifiesRow sh #[0] r b 0 g || gcBruteSafe sh r b g
-- (2) λ = 0 PARITY: with no guard the guarded predicate IS the landed extent-aware rule, and with one
-- `g >= 0` leaf it is exactly that rule OR the guard branch (the normaliser adds nothing else).
#guard gcCases.all fun (sh, r, b, _) =>
  stateReadCausalGuarded sh #[0] #[0] (gcRead r b) [] == causalAdvancingRowIn sh #[0] r b 0
#guard gcCases.all fun (sh, r, b, g) =>
  stateReadCausalGuarded sh #[0] #[0] (gcRead r b) [gcLeaf g] ==
    (causalAdvancingRowIn sh #[0] r b 0 || guardCertifiesRow sh #[0] r b 0 g)
-- (3) NON-VACUITY: exact certified / in-class refused / in-class brute-safe-but-refused counts.
#guard (gcCases.filter fun (sh, r, b, g) => guardCertifiesRow sh #[0] r b 0 g).length == 3778
#guard (gcCases.filter fun (sh, r, b, g) =>
  r.getD 0 0 == 0 && g.coeffs.getD 0 0 == 1 && !guardCertifiesRow sh #[0] r b 0 g).length == 2366
#guard (gcCases.filter fun (sh, r, b, g) => r.getD 0 0 == 0 && g.coeffs.getD 0 0 == 1 &&
  gcBruteSafe sh r b g && !guardCertifiesRow sh #[0] r b 0 g).length == 569
-- (4) A guard with no step coordinate (context coefficient 0, e.g. `[0 = 0]`) never certifies.
#guard gcCases.all fun (sh, r, b, g) => g.coeffs.getD 0 0 != 0 || !guardCertifiesRow sh #[0] r b 0 g
-- (4b) A read that already moves with `t` (own coefficient 1) is never certified by a guard (λ = 2).
#guard gcCases.all fun (sh, r, b, g) => r.getD 0 0 == 0 || !guardCertifiesRow sh #[0] r b 0 g

/-! ## Guarded causality: raw-plan pins (`checkScanPlan`, `causalityFailure si` at `[block false, node ai, term ti, factor fi]`)

Every refusal below has a valid accepting neighbour, so it cannot pass by refusing everything.
Mask neighbours may change both `mask` and `maskContextRank` to remain well-formed. -/

/-- `Some e` when `checkScanPlan` refuses, `none` when it accepts. -/
def gcCheck (sigs : Array TensorSignature) (p : RawScanPlan) : Option (Located ScanPlanError) :=
  match checkScanPlan sigs p with
  | .ok _ => none
  | .error e => some e

/-- The deep-history scan with one term `[g] · r` (Iverson factor at index 0, the read at 1). -/
def ivScan (r : ReadPlan) (g : PosBoolExpr) : RawScanPlan :=
  { deepHistoryScan with stepBlock := { stepBlockG with steps := #[.assign { stepAssignG with
      terms := #[{ termG with factors := #[.iverson g, .read r] }] }] } }

/-- `[1 <= t]`, guard row `t - 1 >= 0`. -/
def ivOneLeT : PosBoolExpr := .rel .le (.affine ⟨#[0], 1⟩) (.affine ⟨#[1], 0⟩)
/-- `[0 <= t]`, guard row `t >= 0`: one less than `constReadG` needs. -/
def ivZeroLeT : PosBoolExpr := .rel .le (.affine ⟨#[0], 0⟩) (.affine ⟨#[1], 0⟩)

-- ACCEPT, the non-vacuity twin of Task 5.1's `scanDoublePred`: `constReadG` reads slot 1 at every
-- step, which step 0 has not written; the factor `[1 <= t]` zeroes the term exactly there.
#guard gcCheck outerSigsDeepHistory (ivScan constReadG ivOneLeT) == none
-- REFUSE: a constant-true guard (no `t` coefficient) removes nothing, so slot 1 at `t = 0` leaks.
#guard gcCheck outerSigsDeepHistory (ivScan constReadG scanDoublePred) == some (Located.mk [Loc.block false, .node 0, .term 0, .factor 1] (.causalityFailure 0))
-- REFUSE: `[0 <= t]` still admits `t = 0`; the guard's BIAS is part of the bound.
#guard gcCheck outerSigsDeepHistory (ivScan constReadG ivZeroLeT) == some (Located.mk [Loc.block false, .node 0, .term 0, .factor 1] (.causalityFailure 0))
-- (viii) REFUSE: the same certified read carrying an inline unary. A unary is evaluated on the guarded
-- read's init value before the guard selects, so a domain error there (`log`, `recip`) would still fail.
-- The Iverson adapter certifies bare reads only.
#guard gcCheck outerSigsDeepHistory (ivScan { constReadG with unary := some .log } ivOneLeT) ==
  some (Located.mk [Loc.block false, .node 0, .term 0, .factor 1] (.causalityFailure 0))

/-! Masked axiswise sole consumer, on the non-advancing scan `Gj[j, l]` (extent 3, two steps):
`Pa[s] := Gj[0, s]` (own-context coefficient 0), `Y[s.] := softmax(where s <= t)(Pa[s])`,
`Gj[j, t+1] := Y[j]`. A guard-false cell of `Pa` reads an unwritten slot, so its value must never
reach the result: the mask may certify only when the masked step is `Pa`'s ONLY way out. -/

/-- `s <= t` in the mask's local basis (output index 0 = `s`, then context index 1 = `t`). -/
def mhMask : PosBoolExpr := .rel .le (.affine ⟨#[1, 0], 0⟩) (.affine ⟨#[0, 1], 0⟩)
/-- `t >= s`, the same guard spelled with `.ge`. -/
def mhMaskGe : PosBoolExpr := .rel .ge (.affine ⟨#[0, 1], 0⟩) (.affine ⟨#[1, 0], 0⟩)
/-- `Gj[0, s]` over iteration positions `[t, s]`. -/
def mhRead : ReadPlan :=
  { readGjCanonical with map := { coeffs := #[#[0, 0], #[0, 1]], bias := #[0, 0] } }
def mhAx : RawAxiswisePlan :=
  { sourceSlot := 1, destinationSlot := 2, shape := #[2], axisPos := 0, fn := .softmax
  , mask := some mhMask, maskContextRank := 1 }
def mhSigs : Array TensorSignature :=
  #[{ shape := #[2, 3], dtype := .f64 }, { shape := #[2], dtype := .f64 }, { shape := #[2], dtype := .f64 }]
def mhBlock (r : ReadPlan) (ax : RawAxiswisePlan) : RawPlanBlock :=
  { stepBlockGj with
    tensorSigs := mhSigs,
    steps := #[.assign { stepAssignGj with terms := #[{ termGj with factors := #[.read r] }] }, .axiswise ax],
    outputs := #[2] }
def mhScan (blk : RawPlanBlock) : RawScanPlan :=
  { nonAdvancingScan with stepBlock := blk, stepWrites := #[{ stepWriteGj with outputSlot := 2 }] }
/-- The block with a second step, an assignment `Z[j] := src[j]` into a new slot 3 (an assignment,
    since a nonlinear step may only read a local assignment, so it could not read `Y`). -/
def mhBlockTwoReaders (src : TensorSlot) : RawPlanBlock :=
  let b := mhBlock mhRead mhAx
  let rd : ReadPlan :=
    { sourceSlot := src, map := { coeffs := #[#[0, 1]], bias := #[0] }, sourceShape := #[2], oobPolicy := .zeroPad }
  { b with
    tensorSigs := mhSigs.push { shape := #[2], dtype := .f64 },
    steps := b.steps.push (.assign { stepAssignGj with
      destinationSlot := 3, terms := #[{ termGj with factors := #[.read rd] }] }) }

-- ACCEPT: the mask `s <= t`, re-indexed onto iteration positions (local 0 -> `outputPos[0]`,
-- local 1 -> `contextPos[0]`), certifies the read. Mapping the local index straight to an
-- iteration position would read it as `t <= s` and refuse.
#guard gcCheck outerSigsGj (mhScan (mhBlock mhRead mhAx)) == none
#guard gcCheck outerSigsGj (mhScan (mhBlock mhRead { mhAx with mask := some mhMaskGe })) == none
-- ACCEPT: the mask EXCLUDES guard-false cells, so an inline unary on the read is harmless (contrast (viii)).
#guard gcCheck outerSigsGj (mhScan (mhBlock { mhRead with unary := some .log } mhAx)) == none
-- (vi) REFUSE: `t >= s` but the read `Gj[0, t + s]` already moves with `t` (λ would be 2).
#guard gcCheck outerSigsGj (mhScan (mhBlock
    { mhRead with map := { coeffs := #[#[0, 0], #[1, 1]], bias := #[0, 0] } } { mhAx with mask := some mhMaskGe })) ==
  some (Located.mk [Loc.block false, .node 0, .term 0, .factor 0] (.causalityFailure 0))
-- (i) REFUSE: a second reader of `Pa` sees the guard-false cells unmasked. Neighbour: the same
-- second step reading `Y` instead is accepted.
#guard gcCheck outerSigsGj (mhScan (mhBlockTwoReaders 1)) == some (Located.mk [Loc.block false, .node 0, .term 0, .factor 0] (.causalityFailure 0))
#guard gcCheck outerSigsGj (mhScan (mhBlockTwoReaders 2)) == none
-- (ii) `Pa` as a block output would escape the mask, but a raw plan refuses it EARLIER (every block
-- output must be written to a state), so the output clause is pinned at function level too.
#guard gcCheck outerSigsGj (mhScan { mhBlock mhRead mhAx with outputs := #[2, 1] }) ==
  some (Located.mk [Loc.block false] (.blockOutputNotWritten 1))
#guard (soleConsumerMask { mhBlock mhRead mhAx with outputs := #[2, 1] } #[] 1).isNone
#guard (soleConsumerMask (mhBlock mhRead mhAx) #[] 1).isSome
-- (iii) A state write from `Pa` is refused EARLIER (a write source must be a block output), so
-- `soleConsumerMask`'s write clause is pinned at function level: a write from the slot loses the mask.
#guard gcCheck outerSigsGj { mhScan (mhBlock mhRead mhAx) with stepWrites := #[{ stepWriteGj with outputSlot := 1 }] } ==
  some (Located.mk [Loc.block false] (.writeSourceNotBlockOutput 0 1))
#guard (soleConsumerMask (mhBlock mhRead mhAx) #[{ stepWriteGj with outputSlot := 1 }] 1).isNone
#guard (soleConsumerMask (mhBlock mhRead mhAx) #[{ stepWriteGj with outputSlot := 2 }] 1).isSome
-- (iv) REFUSE: an unmasked axiswise step excludes nothing (no mask means rank 0 too).
#guard gcCheck outerSigsGj (mhScan (mhBlock mhRead { mhAx with mask := none, maskContextRank := 0 })) ==
  some (Located.mk [Loc.block false, .node 0, .term 0, .factor 0] (.causalityFailure 0))
-- (v) REFUSE: a rank-0 mask (`s <= 0`, tensor coordinates only) has no step coordinate.
#guard gcCheck outerSigsGj (mhScan (mhBlock mhRead
    { mhAx with mask := some (.rel .le (.affine ⟨#[1], 0⟩) (.affine ⟨#[0], 0⟩)), maskContextRank := 0 })) ==
  some (Located.mk [Loc.block false, .node 0, .term 0, .factor 0] (.causalityFailure 0))
-- Leaf width: a mask leaf not `outRank + ctxRank` wide must not certify (its extra coefficient would
-- otherwise be folded onto some iteration position).
#guard (maskGuardOnTerm 1 termGj (.rel .le (.affine ⟨#[1, 0, 0], 0⟩) (.affine ⟨#[0, 1, 0], 0⟩)) 1).isNone
#guard (maskGuardOnTerm 1 termGj mhMask 1).isSome
-- (vii) Two context positions `[t0, t1, s]` (predicate level; no two-axis raw donor exists): the read
-- `G[t0, s]` is certified by `s <= t1` but NOT by `s <= t0 + t1` (another context position: at
-- `t0 = 2, t1 = 0` it admits `s = 2 > t1`), nor without a guard.
def gc2Read : ReadPlan :=
  { stepReadG with map := { coeffs := #[#[1, 0, 0], #[0, 0, 1]], bias := #[0, 0] }, sourceShape := #[5, 5] }
#guard stateReadCausalGuarded #[3, 3, 3] #[0, 1] #[0, 1] gc2Read
  [.rel .le (.affine ⟨#[0, 0, 1], 0⟩) (.affine ⟨#[0, 1, 0], 0⟩)]
#guard !stateReadCausalGuarded #[3, 3, 3] #[0, 1] #[0, 1] gc2Read
  [.rel .le (.affine ⟨#[0, 0, 1], 0⟩) (.affine ⟨#[1, 1, 0], 0⟩)]
#guard !stateReadCausalGuarded #[3, 3, 3] #[0, 1] #[0, 1] gc2Read []

-- `guardCertifies` combinator arms, directly (no raw-plan pin reaches `or`/`and`/`not`/`lt`).
-- Positions `[t, s]`, extents 3; the read row addresses slot `s + b` (own-context coefficient 0).
-- `s ≤ t` certifies the `b = 0` read; `s ≤ t + 1` does not (it admits `s = t + 1`).
def gcS : PosPredArith := .affine ⟨#[0, 1], 0⟩
def gcT (c : Int) : PosPredArith := .affine ⟨#[1, 0], c⟩
def gcOk (b : Int) : PosAffine → Bool := guardCertifiesRow #[3, 3] #[0] #[0, 1] b 0
def gcGood : PosBoolExpr := .rel .le gcS (gcT 0)
def gcBad : PosBoolExpr := .rel .le gcS (gcT 1)
#guard guardCertifies (gcOk 0) gcGood && !guardCertifies (gcOk 0) gcBad
-- `or`: BOTH sides must certify (the guard holds where EITHER side does, so the bad side's points
-- are reachable). Either order of a bad side refuses.
#guard guardCertifies (gcOk 0) (.or gcGood gcGood)
#guard !guardCertifies (gcOk 0) (.or gcGood gcBad) && !guardCertifies (gcOk 0) (.or gcBad gcGood)
-- `and`: EITHER conjunct suffices (the guard holds only where both do). Both bad refuses.
#guard guardCertifies (gcOk 0) (.and gcGood gcBad) && guardCertifies (gcOk 0) (.and gcBad gcGood)
#guard !guardCertifies (gcOk 0) (.and gcBad gcBad)
-- `not` never certifies, even `¬(s > t)` (which means `s ≤ t`: not-over-rel flipping is parked).
#guard !guardCertifies (gcOk 0) (.not (.rel .gt gcS (gcT 0)))
-- `lt` leaf: `s < t` gives `t - s - 1 ≥ 0`, so it certifies the read of slot `s + 1`, which `s ≤ t`
-- does NOT (offset -1 is load-bearing); `s ≤ t + 1` refuses even slot `s`.
#guard guardCertifies (gcOk 1) (.rel .lt gcS (gcT 0)) && !guardCertifies (gcOk 1) gcGood

/-! ## Iverson causality holds for every captured-state initializer

The min-plus history H is finite after completion, but its unwritten cells are +inf. A guard-false term is
the reader's 0_K whatever that cell holds, so a real or max-plus reader is certified under an Iverson guard,
and no +inf reaches its values. The state ordering is D then H, so the read refused without the guard names
captured state 1, assignment 1, term 0, factor 0. -/

def gcInitSigs : Array TensorSignature :=
  #[{ shape := #[], dtype := .f64 }, { shape := #[], dtype := .f64 },
    { shape := #[2], dtype := .f64 }, { shape := #[3], dtype := .f64 },
    { shape := #[3], dtype := .f64 }]

def gcInitBaseTerm (slot : TensorSlot) : TermPlan :=
  { iterationShape := #[], contextPos := #[], outputPos := #[], reductionPos := #[]
  , factors := #[.read
      { sourceSlot := slot, map := { coeffs := #[], bias := #[] }
      , sourceShape := #[], oobPolicy := .zeroPad }] }

def gcInitHistoryTerm : TermPlan :=
  { iterationShape := #[2, 3], contextPos := #[0], outputPos := #[], reductionPos := #[1]
  , factors := #[.read
      { sourceSlot := 0, map := { coeffs := #[#[0, 1]], bias := #[0] }
      , sourceShape := #[3], oobPolicy := .zeroPad },
      .iverson (.rel .le (.affine ⟨#[0, 1], 0⟩) (.affine ⟨#[1, 0], 0⟩))] }

def gcInitScan (historyAlg readerAlg : ContractionAlgebra) : RawScanPlan :=
  let scalar : TensorSignature := { shape := #[], dtype := .f64 }
  { deepHistoryScan with
    states := #[{ destSlot := 4, advancingDims := #[0], materialization := .completeHistory,
                   initValue := algebraStateInit readerAlg },
                 { destSlot := 3, advancingDims := #[0], materialization := .completeHistory,
                   initValue := algebraStateInit historyAlg }],
    historyExtents := #[3],
    baseBlock :=
      { contextShape := #[], tensorSigs := #[scalar, scalar, scalar, scalar]
      , inputs := #[0, 1], outputs := #[2, 3]
      , steps := #[.assign
          { contextShape := #[], destinationSlot := 2, outputShape := #[]
          , terms := #[gcInitBaseTerm 0], algebra := historyAlg },
          .assign
          { contextShape := #[], destinationSlot := 3, outputShape := #[]
          , terms := #[gcInitBaseTerm 1], algebra := readerAlg }] },
    baseCaptures := #[{ inputSlot := 0, source := .external 0 },
                      { inputSlot := 1, source := .external 1 }],
    baseWrites := #[{ outputSlot := 2, stateIndex := 1, map := { coeffs := #[#[]], bias := #[0] } },
                    { outputSlot := 3, stateIndex := 0, map := { coeffs := #[#[]], bias := #[0] } }],
    stepBlock :=
      { contextShape := #[2]
      , tensorSigs := #[{ shape := #[3], dtype := .f64 }, { shape := #[2], dtype := .f64 },
                       scalar, scalar]
      , inputs := #[0, 1], outputs := #[2, 3]
      , steps := #[.assign
          { contextShape := #[2], destinationSlot := 2, outputShape := #[]
          , terms := #[
              { iterationShape := #[2], contextPos := #[0], outputPos := #[]
              , reductionPos := #[], factors := #[.read
                  { sourceSlot := 1, map := { coeffs := #[#[1]], bias := #[0] }
                  , sourceShape := #[2], oobPolicy := .zeroPad }] }]
          , algebra := historyAlg },
          .assign
          { contextShape := #[2], destinationSlot := 3, outputShape := #[]
          , terms := #[gcInitHistoryTerm], algebra := readerAlg }] },
    stepCaptures := #[{ inputSlot := 0, source := .state 1 },
                      { inputSlot := 1, source := .external 2 }],
    stepWrites := #[{ outputSlot := 2, stateIndex := 1, map := { coeffs := #[#[1]], bias := #[1] } },
                    { outputSlot := 3, stateIndex := 0, map := { coeffs := #[#[1]], bias := #[1] } }] }

-- Every history algebra under a real and a max-plus reader executes, not merely passes the checker: only the
-- written prefix of the history reaches the values.
run_cmd do
  let store : Array DenseTensor :=
    #[⟨[], #[1.0]⟩, ⟨[], #[0.0]⟩, ⟨[2], #[2.0, 3.0]⟩,
      ⟨[3], #[0.0, 0.0, 0.0]⟩, ⟨[3], #[0.0, 0.0, 0.0]⟩]
  for historyAlg in [admittedAlgebra, admittedAlgebraMax, admittedAlgebraMin] do
    for (alg, expected) in [(admittedAlgebra, #[0.0, 1.0, 3.0]),
                            (admittedAlgebraMax, #[0.0, 1.0, 2.0])] do
      match checkScanPlan gcInitSigs (gcInitScan historyAlg alg) with
      | .error e => throwError s!"gcInitScan rejected: {repr e}"
      | .ok checked =>
          match runDenseScan gcInitSigs checked store with
          | .error e => throwError s!"gcInitScan execution failed: {repr e}"
          | .ok result =>
              unless DenseTensor.approxEq (result.getD 4 ⟨[], #[]⟩) ⟨[3], expected⟩ do
                throwError "gcInitScan must preserve the finite prefix history"

/-- `gcInitScan` with a Boolean reader of a max-plus history, whose reads are cast (`-inf` would be true). -/
def gcInitBoolScan : RawScanPlan :=
  let s := gcInitScan admittedAlgebraMax admittedAlgebraBool
  let bool := fun sig : TensorSignature => { sig with dtype := .bool }
  { s with
    baseBlock := { s.baseBlock with tensorSigs := (s.baseBlock.tensorSigs.modify 1 bool).modify 3 bool }
    stepBlock := { s.stepBlock with
      tensorSigs := s.stepBlock.tensorSigs.modify 3 bool
      steps := s.stepBlock.steps.modify 1 (fun st => match st with
        | .assign a => .assign { a with terms := a.terms.map fun t =>
            { t with factors := t.factors.map (fun x => match x with
              | .read r => .read { r with realToBool := true } | .iverson b => .iverson b) } }
        | .scatter _ | .pointwise _ | .axiswise _ => st) } }

-- H is `[0, 2, 3]`, so the reader is false until it reads slot 1, at step 1.
run_cmd do
  let bool := fun sig : TensorSignature => { sig with dtype := .bool }
  let sigs := (gcInitSigs.modify 1 bool).modify 4 bool
  let store : Array DenseTensor :=
    #[⟨[], #[0.0]⟩, ⟨[], #[0.0]⟩, ⟨[2], #[2.0, 3.0]⟩,
      ⟨[3], #[0.0, 0.0, 0.0]⟩, ⟨[3], #[0.0, 0.0, 0.0]⟩]
  match checkScanPlan sigs gcInitBoolScan with
  | .error e => throwError s!"gcInitBoolScan rejected: {repr e}"
  | .ok checked =>
      match runDenseScan sigs checked store with
      | .error e => throwError s!"gcInitBoolScan execution failed: {repr e}"
      | .ok result =>
          unless (result.getD 4 ⟨[], #[]⟩).data == #[0.0, 0.0, 1.0] do
            throwError "gcInitBoolScan must read only the written prefix"

/-- `gcInitScan`'s min-plus history and real reader, with the history term changed by `f`. -/
def gcInitWith (f : TermPlan → TermPlan) : RawScanPlan :=
  let s := gcInitScan admittedAlgebraMin admittedAlgebra
  { s with stepBlock := { s.stepBlock with steps := s.stepBlock.steps.modify 1 (fun st => match st with
      | .assign a => .assign { a with terms := a.terms.map f }
      | .scatter _ | .pointwise _ | .axiswise _ => st) } }

-- The nearest refusals: the guard dropped, a guard that admits the slot `t + 1` not yet written, and an
-- inline unary on the guarded read, which is evaluated on the unwritten cell before the select.
#guard gcCheck gcInitSigs (gcInitWith id) == none
def gcInitLookAhead : FactorPlan := .iverson (.rel .le (.affine ⟨#[0, 1], 0⟩) (.affine ⟨#[1, 0], 1⟩))
def gcInitUnary : FactorPlan → FactorPlan
  | .read r => .read { r with unary := some .exp }
  | .iverson b => .iverson b
#guard [fun t : TermPlan => { t with factors := t.factors.pop },
        fun t => { t with factors := t.factors.pop.push gcInitLookAhead },
        fun t => { t with factors := t.factors.map gcInitUnary }].all fun f =>
  gcCheck gcInitSigs (gcInitWith f) ==
    some (Located.mk [Loc.block false, .node 1, .term 0, .factor 0] (.causalityFailure 1))

-- An inline unary removes the Iverson certificate and keeps the exclusion-mask one.
#guard (termCausalityGuards 0 none gcInitHistoryTerm mhRead).length == 1
#guard (termCausalityGuards 0 none gcInitHistoryTerm { mhRead with unary := some .log }).isEmpty
#guard (termCausalityGuards 1 (some (mhMask, 1)) termGj { mhRead with unary := some .log }).length == 1

-- C3: the extent LOCATOR the source compiler reports (`firstExtentMismatch`) and the checker's
-- predicate (`outputRowExtentsAgree`) read the one `outputRowExtent`, so on every computable row
-- they agree: no mismatch exactly when the rows agree, and the first mismatch names the dimension
-- with the state extent and the extent the row implies.
#guard firstExtentMismatch #[2,2] #[2] faceRows == none
#guard firstExtentMismatch #[2,2] #[5] faceRows == some (1, 2, 5)
#guard firstExtentMismatch #[4, 6] #[3] stridedBaseRows == none
#guard firstExtentMismatch #[4, 5] #[3] stridedBaseRows == some (1, 5, 6)
#guard [(#[2,2], #[2]), (#[2,2], #[5])].all fun (st, out) =>
  (firstExtentMismatch st out faceRows).isNone == outputRowExtentsAgree st out faceRows
#guard [(#[4,6], #[3]), (#[4,5], #[3])].all fun (st, out) =>
  (firstExtentMismatch st out stridedBaseRows).isNone == outputRowExtentsAgree st out stridedBaseRows

-- The causality loop never certifies a read of a state the plan does not have. The term below has
-- no scan-context position, which is the shape a phantom state with no advancing dimensions would
-- vacuously certify; `checkScanPlan` refuses such a capture first (`captureStateIndexOutOfRange`),
-- so only a direct call reaches it. The in-range twin and the causal deep-history scan stay as they
-- were: a violation at state 0, and no violation.
def noCtxTermG : TermPlan := { termG with contextPos := #[] }
def noCtxReadScan (si : Nat) : RawScanPlan :=
  { deepHistoryScan with
    stepBlock := { stepBlockG with steps := #[.assign { stepAssignG with terms := #[noCtxTermG] }] }
    stepCaptures := #[{ stepCaptureG with source := .state si }] }
#guard stepCausalityViolation (noCtxReadScan 7) == some (7, 0, 0, 0)
#guard stepCausalityViolation (noCtxReadScan 0) == some (0, 0, 0, 0)
#guard stepCausalityViolation deepHistoryScan == none

-- The `term` segment of the causality path, pinned at a nonzero index. Every pin above has its bad
-- read in term 0, so a path that hard-codes `.term 0` would pass them. Here the third step (block
-- node 2) is a two-term assignment: term 0 is `termG` (causal), term 1 is `[read, iverson, read]`
-- whose LAST factor is the non-causal constant read. Node 2, term 1 and factor 2 are all nonzero;
-- the legal neighbour makes that last read the causal `stepReadG` and is accepted.
def termTwoOffendingG : TermPlan :=
  { termG with factors := #[.read stepReadG, .iverson scanDoublePred, .read constReadG] }

def termTwoCausalG : TermPlan :=
  { termG with factors := #[.read stepReadG, .iverson scanDoublePred, .read stepReadG] }

def stepBlockSecondTermG (second : TermPlan) : RawPlanBlock :=
  { stepBlockG with
    tensorSigs := stepNonlinBetweenAssignsSigsG
    steps := #[ .assign stepAssignG
              , .pointwise { sourceSlot := 1, destinationSlot := 2, shape := #[], fn := .relu }
              , .assign { stepAssignG with destinationSlot := 3, terms := #[termG, second] } ] }

run_cmd do
  match checkScanPlan outerSigsDeepHistory
      { deepHistoryScan with stepBlock := stepBlockSecondTermG termTwoOffendingG } with
  | .ok _ => throwError "a non-causal read in the second term should have been rejected"
  | .error e => unless e == Located.mk [Loc.block false, .node 2, .term 1, .factor 2] (.causalityFailure 0) do
      throwError s!"causalityFailure (second term): wrong error {repr e}"

run_cmd do
  match checkScanPlan outerSigsDeepHistory
      { deepHistoryScan with stepBlock := stepBlockSecondTermG termTwoCausalG } with
  | .error e => throwError s!"the all-causal two-term neighbour was rejected: {repr e}"
  | .ok _ => pure ()

-- A step write sourced from a state capture: `H[l+1, :] := S` copies every slot of `S`, the unwritten
-- ones included, and has no read for the causality walk to certify. The neighbour copies the external
-- input `X` the same way and is accepted.
def passSigs : Array TensorSignature := outerSigs.push { shape := #[3, 3], dtype := .f64 }
def passScan (copied : CaptureSource) : RawScanPlan :=
  { linearScan with
    states := #[stateS, { stateS with destSlot := 3 }]
    baseBlock := { baseBlock with
      tensorSigs := #[{ shape := #[], dtype := .f64 }, { shape := #[3], dtype := .f64 }]
      inputs := #[0, 1], outputs := #[0, 1] }
    baseCaptures := #[baseCaptureS0, { inputSlot := 1, source := .external 1 }]
    baseWrites := #[baseWriteS,
      { outputSlot := 1, stateIndex := 1, map := { coeffs := #[#[0], #[1]], bias := #[0, 0] } }]
    stepBlock := { stepBlock with
      tensorSigs := stepBlock.tensorSigs.push { shape := #[3], dtype := .f64 }
      inputs := #[0, 1, 3], outputs := #[2, 3] }
    stepCaptures := #[stepCaptureX, stepCaptureS, { inputSlot := 3, source := copied }]
    stepWrites := #[stepWriteS,
      { outputSlot := 3, stateIndex := 1, map := { coeffs := #[#[1, 0], #[0, 1]], bias := #[1, 0] } }] }

#guard gcCheck passSigs (passScan (.state 0)) ==
  some (Located.mk [Loc.block false] (.stepWriteCopiesState 1 0))
#guard gcCheck passSigs (passScan (.external 1)) == none

end LeanNCD.Eval.Plan.ScanTest
