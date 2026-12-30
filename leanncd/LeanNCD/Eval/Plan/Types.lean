import Std.Data.HashMap
import LeanNCD.DSL.SortAlgebra   -- the one owner of the per-sort contraction

/-!
# Wave C plan-layer static vocabulary (C1)

`ScalarDType`/`TensorSignature`/`InputSignature` are plan compilation's *specialization input* —
concrete shape and dtype metadata, no tensor values. See `papers/wave_c_evalplan_proposal.md`
§5.1 and Appendix A.5. This file introduces no error type: C1 has no producer for one (see
`Eval/Plan/Signature.lean`'s module doc for why `InputSignatureError` belongs to C4 instead).
-/

namespace LeanNCD.Eval.Plan
open Std

/-- Closed concrete-storage dtype vocabulary. `f64` and `f32` are the two REAL carriers; `bool` is a
    *semantic algebra/signature tag over whichever real carrier its graph selects*, not a third
    carrier (`admittedAlgebraBool`, `Check.lean`). Which real carrier a graph selects is
    `deriveStorageKind`'s answer over the whole signature table (for a bool-only outer table,
    `checkPlan` asks its scan blocks' tables instead, where scan scratch lives), and a table naming
    both is rejected (`PlanError.mixedStorageKinds`) rather than converted.

    `f32` is no longer a reserved tag: the f32 slice's Task 2 gave it a checker (`checkAssignF32`),
    an algebra table (`admittedAlgebrasF32`), and checked evidence stamped `.float32`. It remains
    rejected by every BINARY64 entry — `dtypeAdmitted`, `checkAssign`, `checkScanPlan`,
    `checkPointwise`/`checkAxiswise`, `checkPlanBlock`, and each Float worker/adapter door. -/
inductive ScalarDType
  | f64 | f32 | bool
  deriving DecidableEq, BEq, Repr

/-- A concrete tensor shape and scalar dtype, without element values. `shape` is `Array Nat`
    (not `List Nat`, unlike `DenseTensor.shape`) — this is Plan-layer semantic IR, which uses
    `Array` throughout (it will sit inside `RawEvalPlan.tensorSigs : Array TensorSignature` in a
    later slice); the shape-inference core this feeds still speaks `List Nat` internally, and the
    boundary conversion happens once, in `Signature.lean`. -/
structure TensorSignature where
  shape : Array Nat
  dtype : ScalarDType
  deriving DecidableEq, BEq, Repr

/-- Source-name-keyed specialization input: maps required external tensor names to their concrete
    signatures. Named because it is consumed at the source-facing boundary; the checked semantic
    plan (a later slice) is positional and does not retain these names. -/
structure InputSignature where
  tensors : HashMap String TensorSignature

/-- Index into a plan's `tensorSigs` table and the worker's parallel tensor store. -/
abbrev TensorSlot := Nat

/-- Out-of-range read policy, a closed single-valued one. An out-of-range bare read discards its whole
    term at that point: the factor product is the statement's 0_K (the algebra's `reduceId`: real 0,
    bool false, max-plus `-inf`, min-plus `+inf`), exactly as for a false Iverson factor. A unary read
    does the same in a tropical statement; in a real or Boolean one it is `f(0.0)`, a value. -/
inductive OutOfBoundsPolicy
  | zeroPad
  deriving DecidableEq, BEq, Repr, Inhabited

/-- A scalar literal in dtype-preserving canonical form. `f64` stores `Float.toBits`, never a
    `Float`: `Float.toBits 0.0 ≠ Float.toBits (-0.0)` whereas `(0.0 : Float) == (-0.0 : Float)`
    is `true`, so bits distinguish signed zero and preserve NaN payloads. Verified by `#eval`.

    As with `ScalarDType`, `.f64` and `.bool` are admitted: `checkAssign`'s `algebraNotAdmitted`
    guard forces `a.algebra ∈ admittedAlgebrasFor destDtype` (`Check.lean`) — a real destination
    selects the real sum-product plus the two tropical semirings `AggOp.max`/`.min` select (max-plus
    and min-plus: `factorId = 0.0`, `reduceId = ∓∞`), all of whose constants (`factorId`,
    `reduceId`) are `.f64 _`, and a predicate destination selects
    `admittedAlgebraBool`, whose constants are `.bool true`/`.bool false` (decoded to `1.0`/`0.0` by
    `Carrier.lean`'s `instCarrierFloat.decodeConst`).

    `.f32` is a live tag since the f32 slice's Task 2: `admittedAlgebrasF32` (`Check.lean`) carries
    the binary32 identities `0x3f800000` (real ⊗), `0x00000000` (real ⊕ and the tropical ⊗, `1_K`),
    `0xff800000` (max-plus `0_K`) and `0x7f800000` (min-plus `0_K`), and
    `checkAssignF32` admits exactly those for an `f32` destination. It can still never appear inside
    a `.float64` checked plan's `ContractionAlgebra`: `admittedAlgebrasFor`'s `.f32` row is empty and
    `checkAssign` rejects an `f32` destination outright. -/
inductive ScalarConst
  | f64  (bits : UInt64)
  | f32  (bits : UInt32)
  | bool (value : Bool)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Closed binary scalar operations. `min`/`max` back the tropical-semiring reductions that
    `AggOp.max`/`.min` select (`admittedAlgebraMax`/`admittedAlgebraMin` in `Check.lean`) AND the
    Boolean conjunction/disjunction a predicate destination compiles to (`admittedAlgebraBool`); both
    are NaN-propagating in both carriers (`maxNaN`/`minNaN`, `Eval/Error.lean`). `add` backs the real
    ⊕ and the tropical ⊗ (max-plus / min-plus factors ADD); `mul` backs the real ⊗. `logicalAnd`/`logicalOr` remain absent by design —
    Boolean semantics is exactly Float `min`/`max` over `1.0`/`0.0`, per the reference `Combine.bool`,
    so a dedicated pair of constructors would duplicate an existing semantics rather than add one.
    Adding a constructor here is itself a semantic-version change (§9.2): `min`/`max` were added by
    the max/min-aggregation thread. -/
inductive ScalarBinOp
  | add | mul | min | max
  deriving DecidableEq, BEq, Repr, Inhabited

/-- The operation and identity used within a factor product and across reductions/terms.
    `reduceOp`/`reduceId` intentionally serve BOTH the reduction over a term's contracted
    coordinates and the fold combining completed terms — mirroring the reference evaluator's
    `Combine.combine`/`unit0`, so the format cannot silently permit different operations at the
    two layers (proposal §8.1). -/
structure ContractionAlgebra where
  factorOp : ScalarBinOp
  factorId : ScalarConst
  reduceOp : ScalarBinOp
  reduceId : ScalarConst
  deriving DecidableEq, BEq, Repr, Inhabited

/-! ## Deriving the algebra table from the sort owner

The sort → algebra table is NOT written here. `SortAlgebra.ops.contraction` (`DSL/SortAlgebra.lean`) owns it
as layer-neutral tags; this section is the plan layer's one mapping from those tags to its own
representation. Every named algebra constant (`admittedAlgebra*`, `Check.lean`), selector
(`algebraForAgg*`, `Compile.lean`) and recognizer (`algebraStateInit`, `Scan.lean`) derives from it. -/

namespace ContractionAlgebra

/-- The plan's operation for a neutral contraction op. -/
def binOf : LeanNCD.ContractOp → ScalarBinOp
  | .add => .add | .mul => .mul | .min => .min | .max => .max

/-- The factor identity (`1_K`) in a dtype's constant form. -/
def factorConst : ScalarDType → LeanNCD.FactorId → ScalarConst
  | .f64,  .zero => .f64 (Float.toBits 0.0)
  | .f64,  .one  => .f64 (Float.toBits 1.0)
  | .f32,  .zero => .f32 0x00000000
  | .f32,  .one  => .f32 0x3f800000
  | .bool, .zero => .bool false
  | .bool, .one  => .bool true

/-- The reduce identity (`0_K`) in a dtype's constant form. A predicate sort's `0_K` is `zero`; the infinities
    have no Boolean form, and `.bool` with one is reached only by `algebraForDest` on the pair `checkPredicateOutput`
    refuses (`forDtype` never offers it): accepted as the total fallback, a law test pins that no predicate sort uses them. -/
def reduceConst : ScalarDType → LeanNCD.ZeroKind → ScalarConst
  | .f64,  .zero   => .f64 (Float.toBits 0.0)
  | .f64,  .negInf => .f64 (Float.toBits (-1.0 / 0.0))
  | .f64,  .posInf => .f64 (Float.toBits (1.0 / 0.0))
  | .f32,  .zero   => .f32 0x00000000
  | .f32,  .negInf => .f32 0xff800000
  | .f32,  .posInf => .f32 0x7f800000
  | .bool, _       => .bool false

/-- The contraction algebra of sort `s` over the carrier of `dtype`. -/
def ofSort (dtype : ScalarDType) (s : LeanNCD.SortAlgebra) : ContractionAlgebra :=
  let c := s.ops.contraction
  { factorOp := binOf c.factorOp, factorId := factorConst dtype c.factorId
  , reduceOp := binOf c.reduceOp, reduceId := reduceConst dtype c.reduceId }

/-- The sort an algebra belongs to, recognised by its two operations alone (the same recognition the
    checker has always used; the admitted sorts have pairwise distinct operation pairs, pinned by a law
    test). `none` for any other pair. -/
def sort? (alg : ContractionAlgebra) : Option LeanNCD.SortAlgebra :=
  LeanNCD.SortAlgebra.all.find? fun s =>
    binOf s.ops.contraction.factorOp == alg.factorOp && binOf s.ops.contraction.reduceOp == alg.reduceOp

/-- The destination class a dtype belongs to. -/
def destClassOf : ScalarDType → LeanNCD.DestClass
  | .f64 | .f32 => .numeric
  | .bool       => .predicate

/-- Every algebra whose sort runs on destination dtype `dtype`, in `SortAlgebra.all` order. -/
def forDtype (dtype : ScalarDType) : List ContractionAlgebra :=
  (LeanNCD.SortAlgebra.all.filter (·.ops.destClass == destClassOf dtype)).map (ofSort dtype)

end ContractionAlgebra

end LeanNCD.Eval.Plan
