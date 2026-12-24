import LeanNCD.Eval.Plan.EvalPlan

/-!
# Thread 4 (Task 2) dense-worker graph tests

`.pointwise`/`.axiswise` steps chained after an `.assign`, end-to-end through `checkPlan`/
`runDensePlan`. Mirrors `GraphDenseTest.lean`'s `idRead`/`idNode`/`oneNodeSigs`/`oneNodePlan`
shape directly; every expected tensor is hand-computed, not read back from the interpreter.
-/

namespace LeanNCD.Eval.Plan.NonlinDenseTest
open LeanNCD.Eval LeanNCD.Eval.Plan

/-- An identity read: `Y[i] := X[slot][i]`. -/
def idRead (slot : TensorSlot) : ReadPlan :=
  { sourceSlot := slot, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[2], oobPolicy := .zeroPad }

/-- An identity node: destination `dest` copies `src` verbatim. -/
def idNode (dest src : TensorSlot) : AssignPlan :=
  { contextShape := #[], destinationSlot := dest, outputShape := #[2]
  , terms := #[{ iterationShape := #[2], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read (idRead src)] }]
  , algebra := admittedAlgebra }

def runGraph (raw : RawEvalPlan) (inputs : Array DenseTensor) :
    Except String (Array DenseTensor) :=
  match checkPlan raw with
  | .error e => .error s!"check failed: {repr e}"
  | .ok c => match runDensePlan c inputs with
             | .error e => .error s!"run failed: {repr e}"
             | .ok store => .ok store

def dataOf (store : Except String (Array DenseTensor)) (slot : TensorSlot) : Option (Array Float) :=
  match store with
  | .error _ => none
  | .ok s => (s[slot]?).map DenseTensor.data

/-!
## `.assign → .pointwise` chain: `Y := X; Z := relu(Y)`

Donor value: `NonlinTest.lean`'s `reluT (t1 [-1, 2, -3, 4]) == t1 [0, 2, 0, 4]`, same function,
smaller vector.
-/

def oneNodeSigs : Array TensorSignature :=
  #[ { shape := #[2], dtype := .f64 }, { shape := #[2], dtype := .f64 }
   , { shape := #[2], dtype := .f64 } ]

def pointwisePlan : RawEvalPlan :=
  { tensorSigs := oneNodeSigs, inputSlots := #[0]
  , steps := #[.local (.assign (idNode 1 0))
              , .local (.pointwise
                  { sourceSlot := 1, destinationSlot := 2, shape := #[2], fn := .relu })]
  }

def pointwiseInputs : Array DenseTensor := #[ { shape := [2], data := #[-1.0, 2.0] } ]

-- Y := X = [-1, 2]; Z := relu(Y) = [0, 2].
#guard dataOf (runGraph pointwisePlan pointwiseInputs) 2 == some #[0.0, 2.0]

/-!
## `.assign → .axiswise` chain: `Y := X; Z := normalize(Y, axis 1)`

Donor value: `NormTest.lean`'s NM1, `A=[[1,3],[2,2]] ⇒ [[0.25,0.75],[0.5,0.5]]` — the flattened
`1,3,2,2` is `A`'s data in row-major order (not its shape).
-/

def axiswiseSigs : Array TensorSignature :=
  #[ { shape := #[2,2], dtype := .f64 }, { shape := #[2,2], dtype := .f64 }
   , { shape := #[2,2], dtype := .f64 } ]

/-- An identity read over a `#[2,2]`-shaped slot. -/
def idRead22 (slot : TensorSlot) : ReadPlan :=
  { sourceSlot := slot, map := { coeffs := #[#[1,0], #[0,1]], bias := #[0,0] }
  , sourceShape := #[2,2], oobPolicy := .zeroPad }

/-- An identity node over a `#[2,2]`-shaped slot: destination `dest` copies `src` verbatim. -/
def idNode22 (dest src : TensorSlot) : AssignPlan :=
  { contextShape := #[], destinationSlot := dest, outputShape := #[2,2]
  , terms := #[{ iterationShape := #[2,2], contextPos := #[], outputPos := #[0,1]
               , reductionPos := #[], factors := #[.read (idRead22 src)] }]
  , algebra := admittedAlgebra }

def axiswisePlan : RawEvalPlan :=
  { tensorSigs := axiswiseSigs, inputSlots := #[0]
  , steps := #[.local (.assign (idNode22 1 0))
              , .local (.axiswise { sourceSlot := 1, destinationSlot := 2, shape := #[2,2]
                                  , axisPos := 1, fn := .normalize })]
  }

def axiswiseInputs : Array DenseTensor := #[ { shape := [2,2], data := #[1.0, 3.0, 2.0, 2.0] } ]

-- Y := X = [[1,3],[2,2]]; Z := normalize(Y, axis 1) = [[0.25,0.75],[0.5,0.5]].
#guard dataOf (runGraph axiswisePlan axiswiseInputs) 2 == some #[0.25, 0.75, 0.5, 0.5]

/-!
## Runtime trust boundary: the nonlinearity workers re-validate their source slot

`runDensePointwise`/`runDenseAxiswise` re-check the runtime store against the shape the checker
validated before applying the function — the same discipline `runDenseAssignAt`/`validateStore`
(`Dense.lean`) already honor, now applied symmetrically to all three workers. These fixtures drive
the workers directly (not through `runDensePlan`) with a deliberately malformed store, mirroring
`KernelDenseTest.lean`'s `posErrOf` fixtures for `runDenseAssign`. Each expected error is derived by
hand from the mismatch, not read back from the worker.
-/

-- A pointwise op reading slot 0 (shape #[2]) and writing slot 1.
def probePointwise : RawPointwisePlan :=
  { sourceSlot := 0, destinationSlot := 1, shape := #[2], fn := .relu }

/-- Drive `runDensePointwise` with the given checker result as its evidence. `pwErrOf` below is this
    over the binary64 evidence; F32-B fixture 3.4 feeds it binary32 evidence instead. -/
def pwErrWith (checked : Except NonlinPlanError CheckedPointwisePlan) (store : Array DenseTensor) :
    Option PositionalInputError :=
  match checked with
  | .error _ => none
  | .ok c => match runDensePointwise c store with
             | .error e => some e
             | .ok _ => none

def pwErrOf (store : Array DenseTensor) : Option PositionalInputError :=
  pwErrWith (checkPointwise oneNodeSigs probePointwise) store

-- missing slot: an empty store cannot provide source slot 0.
#guard pwErrOf #[] == some (.missingSlot 0 0)

-- wrong runtime shape: slot 0 has runtime shape [3], but the checked shape is #[2].
#guard pwErrOf #[ { shape := [3], data := #[1.0, 2.0, 3.0] } ] == some (.shapeMismatch 0 #[2] [3])

-- malformed storage: slot 0 declares shape [2] but its data array holds only one element.
#guard pwErrOf #[ { shape := [2], data := #[1.0] } ] == some (.storageMismatch 0 [2] 1)

-- well-formed store: no error (the function applies).
#guard pwErrOf #[ { shape := [2], data := #[-1.0, 2.0] } ] == none

-- An axiswise op reading slot 0 (shape #[2,2]) and writing slot 1, reducing axis 1.
def probeAxiswise : RawAxiswisePlan :=
  { sourceSlot := 0, destinationSlot := 1, shape := #[2,2], axisPos := 1, fn := .normalize }

/-- Drive `runDenseAxiswise` with the given checker result as its evidence (see `pwErrWith`). -/
def axErrWith (checked : Except NonlinPlanError CheckedAxiswisePlan) (store : Array DenseTensor) :
    Option PositionalInputError :=
  match checked with
  | .error _ => none
  | .ok c => match runDenseAxiswise c store with
             | .error e => some e
             | .ok _ => none

def axErrOf (store : Array DenseTensor) : Option PositionalInputError :=
  axErrWith (checkAxiswise axiswiseSigs probeAxiswise) store

-- missing slot: an empty store cannot provide source slot 0.
#guard axErrOf #[] == some (.missingSlot 0 0)

-- wrong runtime shape: slot 0 has runtime shape [2,3], but the checked shape is #[2,2].
#guard axErrOf #[ { shape := [2,3], data := #[1.0, 2.0, 3.0, 4.0, 5.0, 6.0] } ]
  == some (.shapeMismatch 0 #[2,2] [2,3])

-- malformed storage: slot 0 declares shape [2,2] but its data array holds only three elements.
#guard axErrOf #[ { shape := [2,2], data := #[1.0, 2.0, 3.0] } ]
  == some (.storageMismatch 0 [2,2] 3)

-- well-formed store: no error (the function applies).
#guard axErrOf #[ { shape := [2,2], data := #[1.0, 3.0, 2.0, 2.0] } ] == none

/-!
## F32-B fixture 3.4: the binary64 workers refuse binary32 evidence FIRST

`pwErrOf`/`axErrOf`'s probes, checked by the BINARY32 checkers over their signature tables retagged
`f32`, handed to the binary64 workers. With an EMPTY store the answer must be `storageKindMismatch
.float64 .float32`, not `missingSlot 0 0` (the first fixture of each pair above): this pins the
guard's ORDER — first statement, before the store is looked at — not only its presence. With a
well-formed binary64 store, where no store check could fire, the answer is the same.
-/

def oneNodeSigs32 : Array TensorSignature := oneNodeSigs.map ({ · with dtype := .f32 })
def axiswiseSigs32 : Array TensorSignature := axiswiseSigs.map ({ · with dtype := .f32 })

#guard pwErrWith (checkPointwiseF32 oneNodeSigs32 probePointwise) #[]
  == some (.storageKindMismatch .float64 .float32)
#guard pwErrWith (checkPointwiseF32 oneNodeSigs32 probePointwise)
    #[ { shape := [2], data := #[-1.0, 2.0] } ]
  == some (.storageKindMismatch .float64 .float32)

#guard axErrWith (checkAxiswiseF32 axiswiseSigs32 probeAxiswise) #[]
  == some (.storageKindMismatch .float64 .float32)
#guard axErrWith (checkAxiswiseF32 axiswiseSigs32 probeAxiswise)
    #[ { shape := [2,2], data := #[1.0, 3.0, 2.0, 2.0] } ]
  == some (.storageKindMismatch .float64 .float32)

/-!
## Masked axiswise Dense adapter: `runDenseAxiswise` honors `RawAxiswisePlan.mask`

The checked adapter builds its `included?` predicate from the positional mask and evaluates it per
output coordinate via `evalPosBool`. A mask `coord[1] ≠ 0` (over the width-2 output basis) excludes
column 0; `normalize` over axis 1 then renormalizes each row's single survivor. Hand-derived:
`[[1,3],[2,2]]` → row0 survivor `3` → `[0,1]`; row1 survivor `2` → `[0,1]` ⇒ `[0,1,0,1]`.
-/

/-- `coord·[0,1] + 0 ≠ 0` — TRUE (included) iff the axis-1 coordinate is nonzero. -/
def maskExcludeCol0 : PosBoolExpr :=
  .rel .ne (.affine ⟨#[0,1], 0⟩) (.affine ⟨#[0,0], 0⟩)

def probeAxiswiseMasked : RawAxiswisePlan :=
  { sourceSlot := 0, destinationSlot := 1, shape := #[2,2], axisPos := 1, fn := .normalize
  , mask := some maskExcludeCol0 }

/-- Drive `runDenseAxiswise` directly on a well-formed store, returning the output data. -/
def maskedAxOut (store : Array DenseTensor) : Option (Array Float) :=
  match checkAxiswise axiswiseSigs probeAxiswiseMasked with
  | .error _ => none
  | .ok c => match runDenseAxiswise c store with
             | .error _ => none
             | .ok t => some t.data

#guard maskedAxOut #[ { shape := [2,2], data := #[1.0, 3.0, 2.0, 2.0] } ] == some #[0.0, 1.0, 0.0, 1.0]

end LeanNCD.Eval.Plan.NonlinDenseTest
