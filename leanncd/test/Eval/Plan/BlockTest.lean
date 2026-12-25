-- leanncd/test/Eval/Plan/BlockTest.lean
import LeanNCD.Eval.Plan.Block

/-!
# Wave F F2 block-checker tests

The context-indexed positive fixture reuses `KernelDenseTest.lean`'s `ctxPlan` verbatim (same
assignment, same expected values `ctx=0 -> [1,2,3]`, `ctx=1 -> [4,5,6]`, already independently
observed there) under a `RawPlanBlock` wrapper, so this file adds no new hand-derived numbers.
-/

namespace LeanNCD.Eval.Plan.BlockTest
open LeanNCD.Eval LeanNCD.Eval.Plan

-- One step block, contextShape=#[2]: input X (shape [2,3]), output Y (shape [3]),
-- Y[o] := X[ctx,o] — the exact assignment KernelDenseTest.lean's `ctxPlan` already verifies at
-- ctx=0 -> [1,2,3] and ctx=1 -> [4,5,6], now wrapped in a block with input/output ports.

def blockSigs : Array TensorSignature :=
  #[{ shape := #[2,3], dtype := .f64 }, { shape := #[3], dtype := .f64 }]

def blockReadX : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1,0], #[0,1]], bias := #[0,0] }
  , sourceShape := #[2,3], oobPolicy := .zeroPad }

def blockAssign : AssignPlan :=
  { contextShape := #[2], destinationSlot := 1, outputShape := #[3]
  , terms := #[{ iterationShape := #[2,3], contextPos := #[0], outputPos := #[1], reductionPos := #[]
               , factors := #[.read blockReadX] }]
  , algebra := admittedAlgebra }

def stepBlock : RawPlanBlock :=
  { contextShape := #[2], tensorSigs := blockSigs, inputs := #[0]
  , steps := #[.assign blockAssign], outputs := #[1] }

run_cmd do
  match checkPlanBlock stepBlock with
  | .error e => throwError s!"checkPlanBlock rejected a well-formed block: {repr e}"
  | .ok _checked => pure ()

-- Mutation: duplicate output slot must be rejected with the exact witness, not merely "some error".
def dupOutputBlock : RawPlanBlock :=
  { stepBlock with outputs := #[1, 1] }

run_cmd do
  match checkPlanBlock dupOutputBlock with
  | .ok _ => throwError "duplicate output slot should have been rejected"
  | .error e =>
      unless e == Located.mk [] (.duplicateOutputSlot 1) do
        throwError s!"duplicate output: wrong error {repr e}"

-- Mutation: an assignment whose contextShape disagrees with the block's declared contextShape
-- must be rejected with the exact witness.
def wrongContextAssign : AssignPlan := { blockAssign with contextShape := #[3] }

def wrongContextBlock : RawPlanBlock :=
  { stepBlock with steps := #[.assign wrongContextAssign] }

run_cmd do
  match checkPlanBlock wrongContextBlock with
  | .ok _ => throwError "context-mismatched assignment should have been rejected"
  | .error e =>
      unless e == Located.mk [.node 0] (.blockContextMismatch #[2] #[3]) do
        throwError s!"context mismatch: wrong error {repr e}"

-- Execution: same `stepBlock` as Task 1, run at ctx=0 and ctx=1. Expected values are the same
-- [1,2,3]/[4,5,6] KernelDenseTest.lean's `ctxPlan` already observed for this exact assignment.
run_cmd do
  match checkPlanBlock stepBlock with
  | .error e => throwError s!"checkPlanBlock rejected a well-formed block: {repr e}"
  | .ok checked =>
      let x : DenseTensor := { shape := [2,3], data := #[1,2,3,4,5,6] }
      match runDenseBlock checked [0] #[x] with
      | .error e => throwError s!"ctx=0 failed: {repr e}"
      | .ok store => unless store[1]!.data == #[1,2,3] do
          throwError s!"ctx=0 wrong: {repr store[1]!.data}"
      match runDenseBlock checked [1] #[x] with
      | .error e => throwError s!"ctx=1 failed: {repr e}"
      | .ok store => unless store[1]!.data == #[4,5,6] do
          throwError s!"ctx=1 wrong: {repr store[1]!.data}"

-- Mutation: `runDenseBlock` arity mismatch (checked block expects exactly one input) must be
-- rejected with the same `PositionalInputError.arityMismatch` constructor `runDensePlan` uses.
run_cmd do
  match checkPlanBlock stepBlock with
  | .error e => throwError s!"checkPlanBlock rejected a well-formed block: {repr e}"
  | .ok checked =>
      match runDenseBlock checked [0] #[] with
      | .ok _ => throwError "arity mismatch should have been rejected"
      | .error e =>
          unless e == .arityMismatch 1 0 do
            throwError s!"arity mismatch: wrong error {repr e}"

-- Mutation: reaching `.wiring (.forwardRead ...)` — the seven reused `PlanError` cases
-- wrapped by `BlockCause.wiring` are otherwise untested by this file. A 2-node block with the
-- production order swapped: assignment A (index 0) reads slot 1, but slot 1's producer,
-- assignment B, is placed AFTER it (index 1), so A's read of slot 1 happens before slot 1 is ever
-- available.
def fwdSigs : Array TensorSignature :=
  #[{ shape := #[4], dtype := .f64 }, { shape := #[4], dtype := .f64 }, { shape := #[4], dtype := .f64 }]

def fwdReadSlot0 : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[4], oobPolicy := .zeroPad }

def fwdReadSlot1 : ReadPlan :=
  { sourceSlot := 1, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[4], oobPolicy := .zeroPad }

-- A: writes slot 2, reads slot 1 (not yet produced when A runs).
def fwdAssignA : AssignPlan :=
  { contextShape := #[], destinationSlot := 2, outputShape := #[4]
  , terms := #[{ iterationShape := #[4], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read fwdReadSlot1] }]
  , algebra := admittedAlgebra }

-- B: writes slot 1, reads slot 0 — the true producer of slot 1, placed after A.
def fwdAssignB : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[4]
  , terms := #[{ iterationShape := #[4], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read fwdReadSlot0] }]
  , algebra := admittedAlgebra }

def forwardReadBlock : RawPlanBlock :=
  { contextShape := #[], tensorSigs := fwdSigs, inputs := #[0]
  , steps := #[.assign fwdAssignA, .assign fwdAssignB], outputs := #[2] }

run_cmd do
  match checkPlanBlock forwardReadBlock with
  | .ok _ => throwError "forward read of a not-yet-produced slot should have been rejected"
  | .error e =>
      -- Observed exact witness: node 0 (assignment A), term 0, factor 0, source slot 1.
      unless e == Located.mk [.node 0, .term 0, .factor 0] (.wiring (.forwardRead 1)) do
        throwError s!"forward read: wrong error {repr e}"

-- Task 5.1: block forward-read locator with an Iverson factor BEFORE the failing read. Assignment A's
-- term becomes `[iverson, read(slot 1)]` (iteration basis `#[4]`, size 1, so leaf width 1). Block
-- checking skips the predicate but keeps the all-factor index, so it reports `fi = 1`, NOT filtered-
-- read 0.
def fwdBlockPred : PosBoolExpr :=
  .rel .lt (.affine { coeffs := #[0], bias := 0 }) (.affine { coeffs := #[0], bias := 1 })

def fwdAssignAIverson : AssignPlan :=
  { fwdAssignA with terms := #[{ fwdAssignA.terms[0]! with
      factors := #[.iverson fwdBlockPred, .read fwdReadSlot1] }] }

def forwardReadBlockIverson : RawPlanBlock :=
  { forwardReadBlock with steps := #[.assign fwdAssignAIverson, .assign fwdAssignB] }

run_cmd do
  match checkPlanBlock forwardReadBlockIverson with
  | .ok _ => throwError "forward read (with a preceding Iverson factor) should have been rejected"
  | .error e =>
      unless e == Located.mk [.node 0, .term 0, .factor 1] (.wiring (.forwardRead 1)) do
        throwError s!"forward read (Iverson): wrong error {repr e}"

-- Task 5.1: `BlockStep.sourceSlots` excludes Iverson factors (filterMap reads). An assign whose term
-- is `[read(slot 0), iverson, read(slot 1)]` yields only the two read slots, in order.
def blockSourceSlotIversonAssign : AssignPlan :=
  { fwdAssignA with terms := #[{ fwdAssignA.terms[0]! with
      factors := #[.read fwdReadSlot0, .iverson fwdBlockPred, .read fwdReadSlot1] }] }

#guard (BlockStep.assign blockSourceSlotIversonAssign).sourceSlots == #[0, 1]

-- Mutation: reaching `.wiring (.missingProduction ...)` — a scratch slot (slot 2) is declared in
-- `tensorSigs` but is neither a block input nor produced by any assignment.
def scratchAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[4]
  , terms := #[{ iterationShape := #[4], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read fwdReadSlot0] }]
  , algebra := admittedAlgebra }

def missingProductionBlock : RawPlanBlock :=
  { contextShape := #[], tensorSigs := fwdSigs, inputs := #[0]
  , steps := #[.assign scratchAssign], outputs := #[1] }

run_cmd do
  match checkPlanBlock missingProductionBlock with
  | .ok _ => throwError "undeclared-producer slot should have been rejected"
  | .error e =>
      -- Observed exact witness: slot 2 (never an input, never produced).
      unless e == Located.mk [] (.wiring (.missingProduction 2)) do
        throwError s!"missing production: wrong error {repr e}"

/-! ## Nonlinear block steps (Task 3)

`RawPlanBlock.steps` admits `.pointwise`/`.axiswise` alongside `.assign`. These five fixtures are
the first to exercise that: two positive (checking plus Dense execution, one per nonlinear kind) and
three negative, covering the ordinary wiring failures a nonlinear step can hit and the one
obligation that is specific to it — a nonlinear step's source must be a PRECEDING `.assign` step's
destination.

Expected values are the ones observed from the pre-implementation rehearsal in
`papers/implementation_seeds/nonlinearity_route_fragments/blockstep_migration/`, re-derived here
against the production types.
-/

-- Fixture 1. `stepBlock` plus a ReLU over the assignment's own result. X[ctx,o] at ctx=0 is
-- [1,-2,3], so the ReLU is [1,0,3].
def pointwiseBlock : RawPlanBlock :=
  { contextShape := #[2]
  , tensorSigs := blockSigs ++ #[{ shape := #[3], dtype := .f64 }]
  , inputs := #[0]
  , steps := #[.assign blockAssign,
      .pointwise { sourceSlot := 1, destinationSlot := 2, shape := #[3], fn := .relu }]
  , outputs := #[2] }

run_cmd do
  match checkPlanBlock pointwiseBlock with
  | .error e => throwError s!"checkPlanBlock rejected a well-formed pointwise block: {repr e}"
  | .ok checked =>
      let x : DenseTensor := { shape := [2,3], data := #[1,-2,3,4,-5,6] }
      match runDenseBlock checked [0] #[x] with
      | .error e => throwError s!"pointwise execution failed: {repr e}"
      | .ok store => unless store[2]!.data == #[1,0,3] do
          throwError s!"pointwise wrong result: {repr store[2]!.data}"

-- Fixture 2. The same block with an axiswise `normalize` instead. At ctx=0 the assignment yields
-- [1,2,3], which sum-normalizes to [1/6, 2/6, 3/6] — asserted as an exact sum plus strict
-- monotonicity rather than by pinning three Float literals.
def axiswiseBlock : RawPlanBlock :=
  { contextShape := #[2]
  , tensorSigs := blockSigs ++ #[{ shape := #[3], dtype := .f64 }]
  , inputs := #[0]
  , steps := #[.assign blockAssign,
      .axiswise { sourceSlot := 1, destinationSlot := 2, shape := #[3]
                , axisPos := 0, fn := .normalize }]
  , outputs := #[2] }

run_cmd do
  match checkPlanBlock axiswiseBlock with
  | .error e => throwError s!"checkPlanBlock rejected a well-formed axiswise block: {repr e}"
  | .ok checked =>
      let x : DenseTensor := { shape := [2,3], data := #[1,2,3,4,5,6] }
      match runDenseBlock checked [0] #[x] with
      | .error e => throwError s!"axiswise execution failed: {repr e}"
      | .ok store =>
          let d := store[2]!.data
          unless d.size == 3 && d[0]! < d[1]! && d[1]! < d[2]! &&
              ((d[0]! + d[1]! + d[2]!) - 1.0).abs < 0.000001 do
            throwError s!"axiswise wrong result: {repr d}"

-- Fixture 3. A `.pointwise` step reading a slot whose producer is placed AFTER it — the same
-- forward-read failure `forwardReadBlock` pins for assignments, now reached through a nonlinear
-- step's own source check.
def unproducedPointwiseBlock : RawPlanBlock :=
  { contextShape := #[], tensorSigs := fwdSigs, inputs := #[0]
  , steps := #[
      .pointwise { sourceSlot := 1, destinationSlot := 2, shape := #[4], fn := .relu },
      .assign fwdAssignB]
  , outputs := #[2] }

run_cmd do
  match checkPlanBlock unproducedPointwiseBlock with
  | .ok _ => throwError "a pointwise read of a not-yet-produced slot should have been rejected"
  | .error e => unless e == Located.mk [.node 0] (.wiring (.forwardRead 1)) do
      throwError s!"pointwise forward read: wrong error {repr e}"

-- Fixture 3b. The same forward read through an `.axiswise` step. Availability is checked before
-- provenance, so the report is `forwardRead`, not `nonlinearSourceNotLocalAssignment`.
def readSiteAxiswise : RawAxiswisePlan :=
  { sourceSlot := 1, destinationSlot := 2, shape := #[4], axisPos := 0, fn := .normalize }

def unproducedAxiswiseBlock : RawPlanBlock :=
  { unproducedPointwiseBlock with steps := #[.axiswise readSiteAxiswise, .assign fwdAssignB] }

run_cmd do
  match checkPlanBlock unproducedAxiswiseBlock with
  | .ok _ => throwError "an axiswise read of a not-yet-produced slot should have been rejected"
  | .error e => unless e == Located.mk [.node 0] (.wiring (.forwardRead 1)) do
      throwError s!"axiswise forward read: wrong error {repr e}"

-- Legal neighbour: the producer first.
run_cmd do
  match checkPlanBlock { unproducedAxiswiseBlock with
      steps := #[.assign fwdAssignB, .axiswise readSiteAxiswise] } with
  | .error e => throwError s!"axiswise neighbour rejected: {repr e}"
  | .ok _ => pure ()

-- Fixture 3c. A scatter's forward read, inside a block. `forwardReadBlock` with assignment A as an
-- identity-placement scatter whose compute half gains a second term `X[i] * Y[src][i]`: with
-- `src = 1` (produced by B, placed after) the read sits at term 1, factor 1.
def readSiteScatter (src : TensorSlot) : ScatterPlan :=
  { compute := { fwdAssignA with terms := #[{ fwdAssignA.terms[0]! with
        factors := #[.read fwdReadSlot0] },
      { fwdAssignA.terms[0]! with factors := #[.read fwdReadSlot0,
        .read { fwdReadSlot0 with sourceSlot := src }] }] }
  , destShape := #[4], outCoeffs := #[#[1]], outBias := #[0] }

def scatterForwardReadBlock (src : TensorSlot) : RawPlanBlock :=
  { forwardReadBlock with steps := #[.scatter (readSiteScatter src), .assign fwdAssignB] }

run_cmd do
  match checkPlanBlock (scatterForwardReadBlock 1) with
  | .ok _ => throwError "a scatter forward read should have been rejected"
  | .error e => unless e == Located.mk [.node 0, .term 1, .factor 1] (.wiring (.forwardRead 1)) do
      throwError s!"scatter forward read: wrong error {repr e}"

-- Legal neighbour: the same scatter reading slot 0, a block input.
run_cmd do
  match checkPlanBlock (scatterForwardReadBlock 0) with
  | .error e => throwError s!"scatter neighbour rejected: {repr e}"
  | .ok _ => pure ()

-- Fixture 4. Source production restored, but a later assignment collides on the pointwise step's
-- destination — ordinary duplicate-destination wiring, reported against the nonlinear step as the
-- first producer.
def collidingPointwiseDestinationBlock : RawPlanBlock :=
  { contextShape := #[], tensorSigs := fwdSigs, inputs := #[0]
  , steps := #[.assign fwdAssignB,
      .pointwise { sourceSlot := 1, destinationSlot := 2, shape := #[4], fn := .relu },
      .assign fwdAssignA]
  , outputs := #[2] }

run_cmd do
  match checkPlanBlock collidingPointwiseDestinationBlock with
  | .ok _ => throwError "a duplicate destination on a pointwise step should have been rejected"
  | .error e => unless e == Located.mk [.node 2] (.wiring (.duplicateDestination 2 1)) do
      throwError s!"pointwise duplicate destination: wrong error {repr e}"

-- Fixture 7. Nonlinearity chained directly onto nonlinearity: an axiswise step sourcing the
-- pointwise step's result. Its source IS available and IS produced by a preceding step — but that
-- step is not an `.assign`, so provenance rejects it.
def nonlinearChainBlock : RawPlanBlock :=
  { pointwiseBlock with
    tensorSigs := pointwiseBlock.tensorSigs ++ #[{ shape := #[3], dtype := .f64 }]
    steps := pointwiseBlock.steps ++ #[
      .axiswise { sourceSlot := 2, destinationSlot := 3, shape := #[3]
                , axisPos := 0, fn := .normalize }]
    outputs := #[3] }

run_cmd do
  match checkPlanBlock nonlinearChainBlock with
  | .ok _ => throwError "an axiswise step sourcing a pointwise result should have been rejected"
  | .error e => unless e == Located.mk [.node 2] (.nonlinearSourceNotLocalAssignment 2) do
      throwError s!"nonlinearity-onto-nonlinearity provenance: wrong error {repr e}"

-- `BlockCause.nonlin` reachability. Every fixture above carries a geometrically VALID nonlinear
-- step, so none of them shows that a `checkPointwise`/`checkAxiswise` failure surfaces as
-- `.nonlin e` located at the step rather than being swallowed or mis-wrapped as a `.wiring` cause.
-- This one has a pointwise step whose declared `shape` disagrees with its source slot's signature.
-- It also pins the node index, which is otherwise free to drift to a constant.
def badShapeNonlinBlock : RawPlanBlock :=
  { pointwiseBlock with
    steps := #[.assign blockAssign,
      .pointwise { sourceSlot := 1, destinationSlot := 2, shape := #[7], fn := .relu }] }

run_cmd do
  match checkPlanBlock badShapeNonlinBlock with
  | .ok _ => throwError "a pointwise step with a mismatched declared shape should have been rejected"
  | .error e => unless e == Located.mk [.node 1] (.nonlin (.sourceShapeMismatch #[7] #[3])) do
      throwError s!"BlockCause.nonlin routing: wrong error {repr e}"

-- Check ORDER, pinned. `checkPlanBlock`'s docstring states that provenance is enforced inside
-- `sourceCheck`, hence before the step's own local checker runs. This block's pointwise step
-- violates BOTH — it sources a block input (not a preceding assignment) AND declares a shape its
-- slot does not have. A correct implementation reports the provenance failure; one that ran
-- `localCheck` first would report `.nonlin`.
def badProvenanceAndShapeBlock : RawPlanBlock :=
  { contextShape := #[2]
  , tensorSigs := blockSigs ++ #[{ shape := #[3], dtype := .f64 }]
  , inputs := #[0]
  , steps := #[.assign blockAssign,
      .pointwise { sourceSlot := 0, destinationSlot := 2, shape := #[7], fn := .relu }]
  , outputs := #[2] }

run_cmd do
  match checkPlanBlock badProvenanceAndShapeBlock with
  | .ok _ => throwError "a pointwise step violating both provenance and shape should have been rejected"
  | .error e => unless e == Located.mk [.node 1] (.nonlinearSourceNotLocalAssignment 0) do
      throwError s!"provenance must precede local check: wrong error {repr e}"

/-!
## `CheckedPlanBlock` construction boundary (compile-time privacy check)

Pins that `checkPlanBlock` is the only way to obtain a `CheckedPlanBlock`, matching
`CheckedPrivacyTest.lean`'s check for `CheckedAssignPlan`: the structure's constructor is
`private mk ::`, so anonymous-constructor notation (`⟨...⟩`) cannot be used to smuggle an
unchecked `RawPlanBlock` past `checkPlanBlock` from outside `LeanNCD.Eval.Plan`.

As in `CheckedPrivacyTest.lean`, the negative half of this check is NOT an automated `#guard` — it
is a documented manual verification. The line below is deliberately commented out; it must never be
uncommented in committed code, because it must NOT compile:

```
-- def smuggled : CheckedPlanBlock := ⟨stepBlock⟩
```

Manually verified (2026-08-14) by uncommenting that exact line (with `stepBlock : RawPlanBlock`
already in scope above) and running, from `leanncd/`:

```
lake env lean test/Eval/Plan/BlockTest.lean
```

Observed failure, exit code 1, literal captured stdout/stderr:

```
test/Eval/Plan/BlockTest.lean:194:35: error: Invalid `⟨...⟩` notation: Constructor for `LeanNCD.Eval.Plan.CheckedPlanBlock` is marked as private
```

The line was re-commented immediately after confirming the failure; this file compiles clean with
it commented out, exercising only the positive half (normal construction via `checkPlanBlock`
works, already exercised by the fixtures above).
-/

-- normal construction via the checker succeeds (already exercised above; restated here for
-- parity with CheckedPrivacyTest.lean's structure)
#guard (checkPlanBlock stepBlock).toOption.isSome

-- must NOT compile: def smuggled : CheckedPlanBlock := ⟨stepBlock⟩

/-! ## f32 slice Task 2, fixture 19: the block-level storage-kind gate

`stepBlock` reshaped into an ALL-INPUT, ZERO-STEP block: one signature retained, that slot is both
the sole input and the sole output, and `steps := #[]`. The empty step list is the point — there is
no per-assignment `checkAssign` call for a dtype check to hide inside, so only a whole-table gate
derived before wiring can reject it. Without that gate this block acquires checked evidence for a
carrier `runDenseBlock` does not implement. -/

def f32ZeroStepBlock : RawPlanBlock :=
  { contextShape := #[2], tensorSigs := #[{ shape := #[2, 3], dtype := .f32 }]
  , inputs := #[0], steps := #[], outputs := #[0] }

run_cmd do
  match checkPlanBlock f32ZeroStepBlock with
  | .ok _ => throwError "f32 fixture 19: an all-input zero-step f32 block should have been rejected"
  | .error e =>
      unless e == Located.mk [] (.storageKindNotAdmitted .float32) do
        throwError s!"f32 fixture 19: wrong error {repr e}"

-- Control: the identical zero-step block with an `f64` signature is ACCEPTED, so the rejection is
-- about the storage kind and not about the empty step list or the input-is-output shortcut.
run_cmd do
  match checkPlanBlock { f32ZeroStepBlock with
      tensorSigs := #[{ shape := #[2, 3], dtype := .f64 }] } with
  | .error e => throwError s!"f32 fixture 19 control: f64 zero-step block rejected: {repr e}"
  | .ok _ => pure ()

-- Second case: a WIRING-VALID zero-step block whose table names both real carriers. Both slots are
-- inputs and outputs, so nothing else about this block is wrong — the located
-- `mixedStorageKinds 1 .f32 .f64` is the only available verdict, and it arrives through
-- `BlockCause.wiring` (the per-slot `PlanError` locator) rather than the whole-table
-- `storageKindNotAdmitted`.
def mixedZeroStepBlock : RawPlanBlock :=
  { contextShape := #[]
  , tensorSigs := #[{ shape := #[2], dtype := .f32 }, { shape := #[2], dtype := .f64 }]
  , inputs := #[0, 1], steps := #[], outputs := #[0, 1] }

run_cmd do
  match checkPlanBlock mixedZeroStepBlock with
  | .ok _ => throwError "f32 fixture 19b: a mixed-precision block table should have been rejected"
  | .error e =>
      unless e == Located.mk [] (.wiring (PlanError.mixedStorageKinds 1 .f32 .f64)) do
        throwError s!"f32 fixture 19b: wrong error {repr e}"

/-! ## One path per failing site, with indices that cannot coincide

A path is `[node n]`, `[node n, term t]` or `[node n, term t, factor f]`. Each fixture below fails
at node 3, term 1 or factor 2 of a four-node block with context `#[2]`, so a swapped, dropped or
off-by-one segment differs from the right one. The legal neighbour of every fixture is `tallBlock`,
which differs from it in the one field the fixture names. -/

def blockErrOf (b : RawPlanBlock) : Option (Located BlockCause) :=
  match checkPlanBlock b with
  | .error e => some e
  | .ok _ => none

def tallSigs : Array TensorSignature := Array.replicate 5 { shape := #[4], dtype := .f64 }

/-- Reads the last axis of slot `src`, whatever the context coordinate. -/
def tallRead (src : TensorSlot) : ReadPlan :=
  { sourceSlot := src, map := { coeffs := #[#[0, 1]], bias := #[0] }
  , sourceShape := #[4], oobPolicy := .zeroPad }

def tallTerm (reads : Array ReadPlan) : TermPlan :=
  { iterationShape := #[2, 4], contextPos := #[0], outputPos := #[1], reductionPos := #[]
  , factors := reads.map .read }

def tallAssign (dest : TensorSlot) (terms : Array TermPlan) : AssignPlan :=
  { contextShape := #[2], destinationSlot := dest, outputShape := #[4], terms := terms
  , algebra := admittedAlgebra }

/-- Term 0 reads slot 3; term 1 is a three-factor product whose last factor is `f2`. -/
def tallTerms (f2 : ReadPlan) : Array TermPlan :=
  #[tallTerm #[tallRead 3], tallTerm #[tallRead 3, tallRead 3, f2]]

/-- The step at index 3: it writes slot 4 from slot 3, produced by the copy chain before it. -/
def tallLast : AssignPlan := tallAssign 4 (tallTerms (tallRead 3))

def tallBlockOf (last : AssignPlan) : RawPlanBlock :=
  { contextShape := #[2], tensorSigs := tallSigs, inputs := #[0]
  , steps := #[.assign (tallAssign 1 #[tallTerm #[tallRead 0]])
              , .assign (tallAssign 2 #[tallTerm #[tallRead 1]])
              , .assign (tallAssign 3 #[tallTerm #[tallRead 2]]), .assign last]
  , outputs := #[4] }

def tallBlock : RawPlanBlock := tallBlockOf tallLast

def tallTerm1 : TermPlan := (tallTerms (tallRead 3))[1]!

/-- `tallBlock` with its last step's second term replaced. -/
def tallBlockTerm1 (t : TermPlan) : RawPlanBlock :=
  tallBlockOf (tallAssign 4 #[tallTerm #[tallRead 3], t])

#guard (blockErrOf tallBlock).isNone

-- the table's inputs list slot 0 twice
#guard blockErrOf { tallBlock with inputs := #[0, 0] }
  == some (Located.mk [] (.wiring (.duplicateInputSlot 0)))

-- node 3, term 1, factor 2: the third factor of the second term reads slot 4, its own destination
#guard blockErrOf (tallBlockOf (tallAssign 4 (tallTerms (tallRead 4))))
  == some (Located.mk [.node 3, .term 1, .factor 2] (.wiring (.forwardRead 4)))

-- node 3, term 1, factor 2: a declared source shape that disagrees with the slot's signature
#guard blockErrOf (tallBlockOf (tallAssign 4 (tallTerms { tallRead 3 with sourceShape := #[7] })))
  == some (Located.mk [.node 3, .term 1, .factor 2] (.wiring (.sourceShapeMismatch #[7] #[4])))

-- node 3, term 1: the term's positions no longer partition its iteration basis
#guard blockErrOf (tallBlockTerm1 { tallTerm1 with outputPos := #[] })
  == some (Located.mk [.node 3, .term 1] (.wiring .positionsNotPartition))

-- node 3, term 1: the term's output projection disagrees with the declared output shape
#guard blockErrOf (tallBlockTerm1 { tallTerm1 with iterationShape := #[2, 5] })
  == some (Located.mk [.node 3, .term 1] (.wiring (.outputProjectionMismatch #[5] #[4])))

-- node 3, term 1: the term's context projection disagrees with the declared context
#guard blockErrOf (tallBlockTerm1 { tallTerm1 with iterationShape := #[3, 4] })
  == some (Located.mk [.node 3, .term 1] (.wiring (.contextProjectionMismatch #[3] #[2])))

-- node 3: the step's context differs from the block's
#guard blockErrOf (tallBlockOf { tallLast with contextShape := #[3] })
  == some (Located.mk [.node 3] (.blockContextMismatch #[2] #[3]))

-- node 3: the destination is an input slot
#guard blockErrOf (tallBlockOf (tallAssign 0 (tallTerms (tallRead 3))))
  == some (Located.mk [.node 3] (.wiring (.inputSlotOverwritten 0)))

-- node 3 is the later writer of slot 2, node 1 the first: the path carries the second, the cause the first
#guard blockErrOf (tallBlockOf (tallAssign 2 (tallTerms (tallRead 3))))
  == some (Located.mk [.node 3] (.wiring (.duplicateDestination 2 1)))

-- Payload pin for the pointwise nonlinear-source rule. Every pointwise provenance fixture above
-- sources slot 0, so none sees which slot the cause names. Here the pointwise step sources slot 2,
-- a second block INPUT (available, shape [3], but not a preceding assignment's destination); the
-- report must name slot 2, at node 1.
def pointwiseInputSourceBlock (source : TensorSlot) : RawPlanBlock :=
  { contextShape := #[2]
  , tensorSigs := blockSigs ++ #[{ shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 }]
  , inputs := #[0, 2]
  , steps := #[.assign blockAssign,
      .pointwise { sourceSlot := source, destinationSlot := 3, shape := #[3], fn := .relu }]
  , outputs := #[3] }

run_cmd do
  match checkPlanBlock (pointwiseInputSourceBlock 2) with
  | .ok _ => throwError "a pointwise step sourcing a block input should have been rejected"
  | .error e => unless e == Located.mk [.node 1] (.nonlinearSourceNotLocalAssignment 2) do
      throwError s!"pointwise provenance payload: wrong error {repr e}"

-- Legal neighbour: the same block with the pointwise step sourcing the assignment's destination.
run_cmd do
  match checkPlanBlock (pointwiseInputSourceBlock 1) with
  | .error e => throwError s!"pointwise provenance neighbour rejected: {repr e}"
  | .ok _ => pure ()

end LeanNCD.Eval.Plan.BlockTest

/-! `checkTensorFits`, the one tensor-vs-signature check the five positional entry points share:
the shape is judged first, so a tensor wrong in both shape and buffer length reports the shape. -/
section CheckTensorFitsPins
open LeanNCD.Eval.Plan

#guard checkTensorFits 3 #[2, 3] [2, 3] 6 matches .ok ()
#guard checkTensorFits 3 #[2, 3] [3, 2] 5 matches .error (.shapeMismatch 3 #[2, 3] [3, 2])
#guard checkTensorFits 3 #[2, 3] [2, 3] 5 matches .error (.storageMismatch 3 [2, 3] 5)

end CheckTensorFitsPins

/-! Payload pin for the axiswise nonlinear-source rule, twin of `pointwiseInputSourceBlock`. The
axiswise step sources slot 3, a block INPUT (available, shape [3], not a preceding assignment's
destination), and writes slot 4 at node 1: source slot, destination slot and node are pairwise
different, and none is the 2 that `nonlinearChainBlock` pins, so a cause naming any of them or a
constant fails here. -/
section AxiswiseSourcePayloadPin
open LeanNCD.Eval.Plan LeanNCD.Eval.Plan.BlockTest

def axiswiseInputSourceBlock (source : TensorSlot) : RawPlanBlock :=
  { contextShape := #[2]
  , tensorSigs := blockSigs ++ #[{ shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 },
                                 { shape := #[3], dtype := .f64 }]
  , inputs := #[0, 2, 3]
  , steps := #[.assign blockAssign,
      .axiswise { sourceSlot := source, destinationSlot := 4, shape := #[3]
                , axisPos := 0, fn := .normalize }]
  , outputs := #[4] }

run_cmd do
  match checkPlanBlock (axiswiseInputSourceBlock 3) with
  | .ok _ => throwError "an axiswise step sourcing a block input should have been rejected"
  | .error e => unless e == Located.mk [.node 1] (.nonlinearSourceNotLocalAssignment 3) do
      throwError s!"axiswise provenance payload: wrong error {repr e}"

-- Legal neighbour: the same block with the axiswise step sourcing the assignment's destination.
run_cmd do
  match checkPlanBlock (axiswiseInputSourceBlock 1) with
  | .error e => throwError s!"axiswise provenance neighbour rejected: {repr e}"
  | .ok _ => pure ()

end AxiswiseSourcePayloadPin

/-! Witness pin for `duplicateOutputSlot`: the witness is the FIRST slot that recurs later. Outputs
[1, 0, 1, 0] repeat both 1 and 0, and only 1 is reported (not slot 0, not the repeat a
right-to-left scan would find). -/
section DuplicateOutputWitnessPin
open LeanNCD.Eval.Plan LeanNCD.Eval.Plan.BlockTest

run_cmd do
  match checkPlanBlock { stepBlock with outputs := #[1, 0, 1, 0] } with
  | .ok _ => throwError "two repeated output slots should have been rejected"
  | .error e =>
      unless e == Located.mk [] (.duplicateOutputSlot 1) do
        throwError s!"duplicate output (first of two repeats): wrong error {repr e}"

-- Legal neighbour: the same two slots, each listed once, are accepted.
run_cmd do
  match checkPlanBlock { stepBlock with outputs := #[1, 0] } with
  | .error e => throwError s!"distinct outputs rejected: {repr e}"
  | .ok _ => pure ()

-- Slot 0 recurs at the last position while slot 1 repeats earlier: the witness is the first slot
-- that RECURS LATER (0), not the first position holding a repeat (1).
run_cmd do
  match checkPlanBlock { stepBlock with outputs := #[0, 1, 1, 0] } with
  | .ok _ => throwError "two repeated output slots should have been rejected"
  | .error e =>
      unless e == Located.mk [] (.duplicateOutputSlot 0) do
        throwError s!"duplicate output (first slot with a later repeat): wrong error {repr e}"

end DuplicateOutputWitnessPin

/-! A scatter step run through the block door directly (`runDenseBlock`, no scan). The block has
contextShape `#[2]`, so `runLocalStepOf` receives a non-empty coordinate: `Out[2*i] := X[ctx, i]`
over `i : 3` into a `[6]` destination at slot 1. At `ctx = 1` the source row is `[4,5,6]`, placed at
destinations `0,2,4`; the odd cells keep the identity `0`. Slot 0 (the input) must come back
untouched, so a scatter result written to the source slot fails here too. -/
section ScatterStepBlockDoor
open LeanNCD.Eval LeanNCD.Eval.Plan

def scatterCtxSigs : Array TensorSignature :=
  #[{ shape := #[2,3], dtype := .f64 }, { shape := #[6], dtype := .f64 }]

def scatterCtxRead : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1,0], #[0,1]], bias := #[0,0] }
  , sourceShape := #[2,3], oobPolicy := .zeroPad }

def scatterCtxCompute : AssignPlan :=
  { contextShape := #[2], destinationSlot := 1, outputShape := #[3]
  , terms := #[{ iterationShape := #[2,3], contextPos := #[0], outputPos := #[1], reductionPos := #[]
               , factors := #[.read scatterCtxRead] }]
  , algebra := admittedAlgebra }

/-- Placement `2*i + bias`: bias 0 is the strided upsample, bias 1 its legal neighbour. -/
def scatterCtxBlock (bias : Int) : RawPlanBlock :=
  { contextShape := #[2], tensorSigs := scatterCtxSigs, inputs := #[0]
  , steps := #[.scatter { compute := scatterCtxCompute, destShape := #[6]
                        , outCoeffs := #[#[2]], outBias := #[bias] }]
  , outputs := #[1] }

def scatterCtxX : DenseTensor := { shape := [2,3], data := #[1,2,3,4,5,6] }

/-- The whole store after the run: `(shape, data)` of every slot. -/
def scatterBlockStore (bias : Int) (ctx : List Int) : Option (List (List Nat × Array Float)) :=
  match checkPlanBlock (scatterCtxBlock bias) with
  | .error _ => none
  | .ok checked => match runDenseBlock checked ctx #[scatterCtxX] with
      | .error _ => none
      | .ok store => some (store.toList.map fun t => (t.shape, t.data))

run_cmd do
  unless scatterBlockStore 0 [1] ==
      some [([2,3], #[1,2,3,4,5,6]), ([6], #[4,0,5,0,6,0])] do
    throwError s!"scatter at ctx=1: wrong store {repr (scatterBlockStore 0 [1])}"
  unless scatterBlockStore 0 [0] ==
      some [([2,3], #[1,2,3,4,5,6]), ([6], #[1,0,2,0,3,0])] do
    throwError s!"scatter at ctx=0: wrong store {repr (scatterBlockStore 0 [0])}"

-- Legal neighbour: the same block with the placement shifted by one writes the odd cells.
run_cmd do
  unless scatterBlockStore 1 [1] ==
      some [([2,3], #[1,2,3,4,5,6]), ([6], #[0,4,0,5,0,6])] do
    throwError s!"scatter neighbour (bias 1): wrong store {repr (scatterBlockStore 1 [1])}"

end ScatterStepBlockDoor
