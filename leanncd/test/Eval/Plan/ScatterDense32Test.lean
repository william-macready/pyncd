import LeanNCD.Eval.Plan.Dense
import Eval.Plan.ScatterDenseTest
import Eval.Plan.KernelDense32Test

/-!
# F32-D Task 1: the native binary32 scatter checker and worker

Every plan here is a `ScatterDenseTest` plan with its dtypes and algebra moved to binary32
(donor named per fixture). Values are exact `Float32.toBits` patterns; binary64 contrasts run the
same plan through the Float checker/worker.
-/

namespace LeanNCD.Eval.Plan.ScatterDense32Test
open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan
open LeanNCD.Eval.Plan.KernelDense32Test (t32)

def run32 (sigs : Array TensorSignature) (s : ScatterPlan) (store : Array DenseTensor32) :
    Except String DenseTensor32 :=
  match checkScatterF32 sigs s with
  | .error e => .error s!"check failed: {repr e}"
  | .ok c => match runDenseScatter32 c store with
             | .error e => .error s!"run failed: {repr e}"
             | .ok d => .ok d

def shapeBitsOf : Except String DenseTensor32 → Option (List Nat × Array UInt32)
  | .ok d => some (d.shape, d.data.map Float32.toBits)
  | .error _ => none

def checkErrOf : Except (Located PlanError) CheckedScatterPlan → Option (Located PlanError)
  | .ok _ => none | .error e => some e

def kindOf : Except (Located PlanError) CheckedScatterPlan → Option StorageKind
  | .ok c => some c.storageKind | .error _ => none

/-- `ScatterDenseTest.sigsFor` retagged `f32`. -/
def sigsFor32 (destShape : Array Nat) : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f32 }, { shape := destShape, dtype := .f32 } ]

/-- `ScatterDenseTest.srcCompute` (`:= X[i]`, `i : 3`) under a binary32 algebra. -/
def srcCompute32 (alg : ContractionAlgebra) : AssignPlan :=
  { ScatterDenseTest.srcCompute with algebra := alg }

/-- `ScatterDenseTest.placed #[6] #[#[2]] #[0]` (`Out[2*i] := X[i]`) under `alg`. -/
def upScatter32 (alg : ContractionAlgebra) : ScatterPlan :=
  { ScatterDenseTest.placed #[6] #[#[2]] #[0] with compute := srcCompute32 alg }

/-- `X = [1, 2, 3]` as binary32 bits. -/
def store32 : Array DenseTensor32 :=
  #[ t32 [3] #[0x3f800000, 0x40000000, 0x40400000], t32 [6] #[] ]

/-! ## Fixture 1.1 — `Out[2*i] := X[i]` natively (donor: `ScatterDenseTest` fixture 1) -/
#guard shapeBitsOf (run32 (sigsFor32 #[6]) (upScatter32 admittedAlgebraF32) store32)
  == some ([6], #[1065353216, 0, 1073741824, 0, 1077936128, 0])

/-! ## Fixture 1.2 — evidence records the carrier it was checked for -/
#guard kindOf (checkScatterF32 (sigsFor32 #[6]) (upScatter32 admittedAlgebraF32))
  == some StorageKind.float32
#guard kindOf (checkScatter (ScatterDenseTest.sigsFor #[6]) (ScatterDenseTest.placed #[6] #[#[2]] #[0]))
  == some StorageKind.float64
-- The binary32 checker refuses a binary64 table at the destination, through the shared core.
#guard checkErrOf (checkScatterF32 (ScatterDenseTest.sigsFor #[6]) (ScatterDenseTest.placed #[6] #[#[2]] #[0]))
  == some (Located.here (.dtypeNotAdmitted 1 .f64))

/-! ## Fixture 1.4 — native rounding in the compute half, with an inline unary factor

`Out[2*i] := sqrt(X[i]) + Y[i] + Z[i]`: three terms, each `ScatterDenseTest.srcRead` with its slot
changed, the first carrying `unary := some .sqrt`. Lane 0 is `X = 2^48, Y = 1, Z = -2^24`:
`sqrt = 2^24`, then `2^24 + 1` rounds back to `2^24` in binary32 and `Z` cancels it (`+0`); in
binary64 the lane is `1`, which narrows to `0x3f800000`. Lanes 1-2 (`sqrt 4 + 1 + 0.5 = 3.5`,
`sqrt 9 + 1 + 0.25 = 4.25`) are exact in both. -/
def sumRead (slot : TensorSlot) (u : Option UnaryOp := none) : ReadPlan :=
  { ScatterDenseTest.srcRead with sourceSlot := slot, unary := u }

def sumTerm (r : ReadPlan) : TermPlan :=
  { ScatterDenseTest.srcCompute.terms[0]! with factors := #[.read r] }

def sumCompute (alg : ContractionAlgebra) : AssignPlan :=
  { ScatterDenseTest.srcCompute with
    destinationSlot := 3
    terms := #[sumTerm (sumRead 0 (some .sqrt)), sumTerm (sumRead 1), sumTerm (sumRead 2)]
    algebra := alg }

def sumScatter (alg : ContractionAlgebra) : ScatterPlan :=
  { upScatter32 alg with compute := sumCompute alg }

def sumSigs (d : ScalarDType) : Array TensorSignature :=
  #[ { shape := #[3], dtype := d }, { shape := #[3], dtype := d }, { shape := #[3], dtype := d }
   , { shape := #[6], dtype := d } ]

-- X = [2^48, 4, 9], Y = [1, 1, 1], Z = [-2^24, 0.5, 0.25]
def sumStore32 : Array DenseTensor32 :=
  #[ t32 [3] #[1468006400, 1082130432, 1091567616], t32 [3] #[1065353216, 1065353216, 1065353216]
   , t32 [3] #[3414163456, 1056964608, 1048576000], t32 [6] #[] ]

#guard shapeBitsOf (run32 (sumSigs .f32) (sumScatter admittedAlgebraF32) sumStore32)
  == some ([6], #[0, 0, 1080033280, 0, 1082654720, 0])

-- The binary64 contrast: the same plan and values through `checkScatter`/`runDenseScatter`.
def sumStore64 : Array DenseTensor :=
  sumStore32.map (fun t => { shape := t.shape, data := t.data.map Float32.toFloat })

#guard (match checkScatter (sumSigs .f64) (sumScatter admittedAlgebra) with
  | .error _ => none
  | .ok c => (runDenseScatter c sumStore64).toOption.map (·.data.map Float.toBits))
  == some #[4607182418800017408, 0, 4615063718147915776, 0, 4616471093031469056, 0]
-- ... whose lane 0, narrowed once, is binary32 `1`, not the native `+0` above.
#guard (Float.ofBits 4607182418800017408).toFloat32.toBits == 1065353216

/-! ## Fixture 1.5 — unwritten cells hold the binary32 algebra's `reduceId`: max-plus's `-∞`
(donor: `ScatterDenseTest.maxScatter`) -/
#guard shapeBitsOf (run32 (sigsFor32 #[6]) (upScatter32 admittedAlgebraF32Max) store32)
  == some ([6], #[1065353216, 4286578688, 1073741824, 4286578688, 1077936128, 4286578688])

/-! ## Fixture 1.6 — a binary32 collision is summed natively (S3a ⊕, the same worker)
(donor: `ScatterDenseTest.collisionScatter`, algebra and dtypes moved to binary32) -/
def collisionSigs32 : Array TensorSignature :=
  ScatterDenseTest.collisionSigs.map (fun s => { s with dtype := .f32 })

def collisionScatter32 : ScatterPlan :=
  { ScatterDenseTest.collisionScatter with
    compute := { ScatterDenseTest.collisionCompute with algebra := admittedAlgebraF32 } }

-- X = [1,2,3], Y = [10,100]: each cell is X[i]·10 + X[i]·100 = 110·X[i], exact in binary32.
#guard shapeBitsOf (run32 collisionSigs32 collisionScatter32
    #[ t32 [3] #[0x3f800000, 0x40000000, 0x40400000], t32 [2] #[0x41200000, 0x42c80000], t32 [3] #[] ])
  == some ([3], #[0x42dc0000, 0x435c0000, 0x43a50000])

/-! ## Fixture 1.6c — a binary32 tropical COLLISION folds with max/min; the empty fibre is `∓∞` (S3b)
(donor: `ScatterDenseTest` fixture 7, dtypes and algebra moved to binary32; ⊗ is `+`)
`X = [1,2,3]`, `Y = [10,100]`: cell `i+1` is `max(X[i]+10, X[i]+100) = X[i]+100 = [101,102,103]`
(`0x42ca0000, 0x42cc0000, 0x42ce0000`); cell 0 is `-∞` (`0xff800000`). Min-plus twin from negated data:
`[+∞, -101, -102, -103]`. -/
def tropSigs32 : Array TensorSignature :=
  ScatterDenseTest.tropSigs4.map (fun s => { s with dtype := .f32 })

def tropCollide32 (alg : ContractionAlgebra) : ScatterPlan :=
  { ScatterDenseTest.tropCollide alg with compute := { ScatterDenseTest.collisionCompute with algebra := alg } }

#guard shapeBitsOf (run32 tropSigs32 (tropCollide32 admittedAlgebraF32Max)
    #[ t32 [3] #[0x3f800000, 0x40000000, 0x40400000], t32 [2] #[0x41200000, 0x42c80000], t32 [4] #[] ])
  == some ([4], #[0xff800000, 0x42ca0000, 0x42cc0000, 0x42ce0000])

#guard shapeBitsOf (run32 tropSigs32 (tropCollide32 admittedAlgebraF32Min)
    #[ t32 [3] #[0xbf800000, 0xc0000000, 0xc0400000], t32 [2] #[0xc1200000, 0xc2c80000], t32 [4] #[] ])
  == some ([4], #[0x7f800000, 0xc2ca0000, 0xc2cc0000, 0xc2ce0000])

/-! ## Fixture 1.6b — a binary32 collision folds in SOURCE order (binary32 is not associative)
Same shape as 1.6 with `j : 3`, `Y = [1, 2^24, -2^24]`: cell `i` is the `j`-ordered fold
`((0 + X[i]·1) + X[i]·2^24) + X[i]·(-2^24)`, whose small first term is absorbed by rounding in source
order but survives when the fold is reversed. -/
def collide3Compute32 : AssignPlan :=
  { ScatterDenseTest.collisionCompute with
    outputShape := #[3, 3]
    terms := #[{ ScatterDenseTest.collisionCompute.terms[0]! with
      iterationShape := #[3, 3]
      factors := #[ ScatterDenseTest.collisionCompute.terms[0]!.factors[0]!
                  , .read { sourceSlot := 1, map := { coeffs := #[#[0, 1]], bias := #[0] }
                          , sourceShape := #[3], oobPolicy := .zeroPad } ] }]
    algebra := admittedAlgebraF32 }

def collide3Scatter32 : ScatterPlan :=
  { ScatterDenseTest.collisionScatter with compute := collide3Compute32 }

def collide3Sigs32 : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f32 }, { shape := #[3], dtype := .f32 }, { shape := #[3], dtype := .f32 } ]

-- Observed source-order cells [0.0, 0.0, 4.0]; the reversed fold gives [1.0, 2.0, 3.0].
#guard shapeBitsOf (run32 collide3Sigs32 collide3Scatter32
    #[ t32 [3] #[0x3f800000, 0x40000000, 0x40400000]
     , t32 [3] #[0x3f800000, 0x4b800000, 0xcb800000], t32 [3] #[] ])
  == some ([3], #[0, 0, 0x40800000])

/-! ## Fixture 1.7 — both doors check storage kind FIRST

A compute half with `contextShape := #[1]` (`checkScatter` does not check it; `checkPlan` does), run
with an EMPTY store: it violates the worker's context check AND its store check. Wrong-carrier
evidence must report `storageKindMismatch`; the right carrier reports `contextShapeMismatch`, which
proves the plan really does violate the checks the guard must precede. -/
def ctxCompute (alg : ContractionAlgebra) : AssignPlan :=
  { srcCompute32 alg with
    contextShape := #[1]
    terms := #[{ ScatterDenseTest.srcCompute.terms[0]! with
      iterationShape := #[1, 3], contextPos := #[0], outputPos := #[1]
      factors := #[.read { ScatterDenseTest.srcRead with
        map := { ScatterDenseTest.srcRead.map with coeffs := #[#[0, 1]] } }] }] }

def ctxChecked32 : Option CheckedScatterPlan :=
  (checkScatterF32 (sigsFor32 #[6]) { upScatter32 admittedAlgebraF32 with compute := ctxCompute admittedAlgebraF32 }).toOption

def ctxChecked64 : Option CheckedScatterPlan :=
  (checkScatter (ScatterDenseTest.sigsFor #[6])
    { ScatterDenseTest.placed #[6] #[#[2]] #[0] with compute := ctxCompute admittedAlgebra }).toOption

#guard (ctxChecked32.map (fun c => match runDenseScatter c #[] with
  | .error e => some e | .ok _ => none)) == some (some (.storageKindMismatch .float64 .float32))
#guard (ctxChecked32.map (fun c => match runDenseScatter32 c #[] with
  | .error e => some e | .ok _ => none)) == some (some (.contextShapeMismatch #[1] []))
#guard (ctxChecked64.map (fun c => match runDenseScatter32 c #[] with
  | .error e => some e | .ok _ => none)) == some (some (.storageKindMismatch .float32 .float64))
#guard (ctxChecked64.map (fun c => match runDenseScatter c #[] with
  | .error e => some e | .ok _ => none)) == some (some (.contextShapeMismatch #[1] []))

/-! ## Fixture 1.8 — a Boolean-tagged source rides the binary32 carrier
(donor: `KernelDense32Test` fixture 16's `boolSourceSigs32`/`boolSourceStore32`, as a scatter).
`.bool` is an algebra tag, not a carrier: the source lives in the same `Array Float32` store and is
gathered dtype-blind, so `0.25`/`0.5` are placed unchanged, not rounded to `{0, 1}`. -/
def boolSrcSigs32 : Array TensorSignature :=
  #[ { shape := #[3], dtype := .bool }, { shape := #[6], dtype := .f32 } ]

#guard shapeBitsOf (run32 boolSrcSigs32 (upScatter32 admittedAlgebraF32)
    #[ t32 [3] #[1048576000, 1056964608, 1065353216], t32 [6] #[] ])
  == some ([6], #[1048576000, 0, 1056964608, 0, 1065353216, 0])

end LeanNCD.Eval.Plan.ScatterDense32Test
