import LeanNCD.Eval.Plan.EvalPlan
import Common.Except

/-!
# Wave C C2 checker tests

One mutation per `PlanError` branch, plus the reference plan's acceptance. Mutations assert the
exact error constructor AND payload, so a checker that rejects for the wrong reason fails here.
-/

namespace LeanNCD.Eval.Plan.KernelCheckTest
open LeanNCD.Eval.Plan TestCommon

def sigs : Array TensorSignature :=
  #[ { shape := #[4], dtype := .f64 }
   , { shape := #[3], dtype := .f64 }
   , { shape := #[4], dtype := .f64 } ]

def readA : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1, 0]], bias := #[0] }
  , sourceShape := #[4], oobPolicy := .zeroPad }

def readB : ReadPlan :=
  { sourceSlot := 1, map := { coeffs := #[#[0, 1]], bias := #[0] }
  , sourceShape := #[3], oobPolicy := .zeroPad }

def goodPlan : AssignPlan :=
  { contextShape := #[], destinationSlot := 2, outputShape := #[4]
  , terms := #[{ iterationShape := #[4, 3], contextPos := #[], outputPos := #[0], reductionPos := #[1]
               , factors := #[.read readA, .read readB] }]
  , algebra := admittedAlgebra }

-- the reference plan is accepted
#guard isOk (checkAssign sigs goodPlan)

-- source slot outside the signature table
#guard errOf (checkAssign sigs
  { goodPlan with terms := #[{ goodPlan.terms[0]! with
      factors := #[.read { readA with sourceSlot := 99 }] }] }) == some (Located.here (.slotOutOfRange 99 3))

-- destination slot outside the signature table
#guard errOf (checkAssign sigs { goodPlan with destinationSlot := 99 })
  == some (Located.here (.slotOutOfRange 99 3))

-- coefficient row no longer matches the term-basis width
#guard errOf (checkAssign sigs
  { goodPlan with terms := #[{ goodPlan.terms[0]! with
      factors := #[.read { readA with map := { coeffs := #[#[1]], bias := #[0] } }] }] })
  == some (Located.mk [.term 0, .factor 0] (.affineWidthMismatch 2 1))

-- positions no longer partition the iteration basis
#guard errOf (checkAssign sigs
  { goodPlan with terms := #[{ goodPlan.terms[0]! with reductionPos := #[] }] })
  == some (Located.mk [.term 0] .positionsNotPartition)

-- declared source shape disagrees with the signature table
#guard errOf (checkAssign sigs
  { goodPlan with terms := #[{ goodPlan.terms[0]! with
      factors := #[.read { readA with sourceShape := #[7] }] }] })
  == some (Located.mk [.term 0, .factor 0] (.sourceShapeMismatch #[7] #[4]))

-- a non-admitted algebra
#guard errOf (checkAssign sigs
  { goodPlan with algebra := { admittedAlgebra with factorOp := .add } })
  == some (Located.here (.algebraNotAdmitted { admittedAlgebra with factorOp := .add }))

-- destination signature dtype not admitted (f32)
#guard errOf (checkAssign
  #[ { shape := #[4], dtype := .f64 }, { shape := #[3], dtype := .f64 }
   , { shape := #[4], dtype := .f32 } ] goodPlan)
  == some (Located.here (.dtypeNotAdmitted 2 .f32))

-- source factor's signature dtype not admitted (f32), distinct from the destination case above
#guard errOf (checkAssign
  #[ { shape := #[4], dtype := .f32 }, { shape := #[3], dtype := .f64 }
   , { shape := #[4], dtype := .f64 } ] goodPlan)
  == some (Located.here (.dtypeNotAdmitted 0 .f32))

-- destination signature's declared shape disagrees with the AssignPlan's outputShape (not the
-- term's outputPos projection, which stays consistent with outputShape here)
#guard errOf (checkAssign
  #[ { shape := #[4], dtype := .f64 }, { shape := #[3], dtype := .f64 }
   , { shape := #[6], dtype := .f64 } ] goodPlan)
  == some (Located.here (.destinationShapeMismatch #[4] #[6]))

-- affine map rank does not match source rank (2 coeff rows for a rank-1 source)
#guard errOf (checkAssign sigs
  { goodPlan with terms := #[{ goodPlan.terms[0]! with
      factors := #[.read { readA with map := { coeffs := #[#[1, 0], #[0, 1]], bias := #[0] } }
                 , .read readB] }] })
  == some (Located.mk [.term 0, .factor 0] (.affineRankMismatch 1 2))

-- a term's outputPos projects extents that disagree with the declared outputShape
#guard errOf (checkAssign sigs
  { goodPlan with terms := #[{ goodPlan.terms[0]! with iterationShape := #[5, 3] }] })
  == some (Located.mk [.term 0] (.outputProjectionMismatch #[5] #[4]))

/- Fixture 11: `dtypeMismatch` is no longer produced by `checkAssign` AT ALL — assignment checking
   intentionally dropped source/destination dtype equality as an obligation (Task 4.2): the
   DESTINATION selects the algebra and gathering is dtype-blind, so `bool → f64` and `f64 → bool`
   reads are both admitted (fixtures 2 and 1 above). It is retained as a producer-less compatibility
   constructor. Nonlinearity checking is unaffected and keeps its own separate dtype-equality error,
   `NonlinPlanError.dtypeMismatch` (`Nonlin.lean`, exercised by `NonlinCheckTest`). Named directly
   instead. -/
#guard (PlanError.dtypeMismatch .f64 .f32) == PlanError.dtypeMismatch .f64 .f32

/- `constDtypeMismatch` is unreachable via `checkAssign` as written: reaching either
   `constMatchesDtype` check requires `(admittedAlgebrasFor destSig.dtype).contains a.algebra` to
   have already succeeded, and every algebra in a row carries exactly that row's dtype constants —
   `.f64` identities in the `f64` row, `.bool` identities in the `bool` row — so
   `constMatchesDtype destSig.dtype algebra.factorId/reduceId` is always `true` by the time either
   check runs. Confirmed empirically: an algebra with `factorId := .bool true` under an `f64`
   destination is rejected by `algebraNotAdmitted` (it is in no `f64` row), never
   `constDtypeMismatch`. Named directly instead. -/
#guard (PlanError.constDtypeMismatch .f64 (.bool true)) == PlanError.constDtypeMismatch .f64 (.bool true)

/- `policyNotAdmitted` is unreachable via `checkAssign`: Wave C's `OutOfBoundsPolicy` has exactly
   one constructor (`zeroPad`), so every value of the type already equals `.zeroPad` and
   `f.oobPolicy == .zeroPad` is a tautology — there is no other constructor to supply as input.
   Named directly instead. -/
#guard (PlanError.policyNotAdmitted .zeroPad) == PlanError.policyNotAdmitted .zeroPad

def sigs2 : Array TensorSignature := #[{ shape := #[2,3], dtype := .f64 }, { shape := #[3], dtype := .f64 }]

def readX2 : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1,0], #[0,1]], bias := #[0,0] }
  , sourceShape := #[2,3], oobPolicy := .zeroPad }

-- Mutation: declared contextShape (#[3]) disagrees with the term's actual context projection
-- (iterationShape[0] = 2). Verified: checkAssign rejects with contextProjectionMismatch #[2] #[3] at term 0.
def badContextPlan : AssignPlan :=
  { contextShape := #[3], destinationSlot := 1, outputShape := #[3]
  , terms := #[{ iterationShape := #[2,3], contextPos := #[0], outputPos := #[1], reductionPos := #[]
               , factors := #[.read readX2] }]
  , algebra := admittedAlgebra }

#guard errOf (checkAssign sigs2 badContextPlan)
  == some (Located.mk [.term 0] (.contextProjectionMismatch #[2] #[3]))

-- Mutation: a top-level RawEvalPlan step with nonempty context. Verified: checkPlan rejects with
-- topLevelContextNotEmpty at node 0.
def topLevelBadAssign : AssignPlan :=
  { contextShape := #[2], destinationSlot := 1, outputShape := #[3]
  , terms := #[{ iterationShape := #[2,3], contextPos := #[0], outputPos := #[1]
               , reductionPos := #[], factors := #[.read readX2] }]
  , algebra := admittedAlgebra }

def topLevelBadPlan : RawEvalPlan :=
  { tensorSigs := sigs2, inputSlots := #[0]
  , steps := #[.local (.assign topLevelBadAssign)]
   }

def checkPlanErrOf : Except (Located StepCause) CheckedEvalPlan → Option (Located StepCause)
  | .ok _ => none | .error e => some e

#guard checkPlanErrOf (checkPlan topLevelBadPlan)
  == some (Located.mk [.node 0] (.plan .topLevelContextNotEmpty))

/-! ## Task 5.1: positional Iverson factors in the checker

Direct hand-built checked-plan fixtures (source Iverson stays rejected; these carry
`FactorPlan.iverson` in a hand-built `AssignPlan`). `goodPlan`'s iteration basis is `#[4, 3]`
(size 2), so a correctly-sized predicate leaf has coefficient width 2. Each locator fixture places a
NON-read factor BEFORE the failing read, so the all-factor index diverges from any filtered-read (or
filtered-predicate) index — today the two coincide in every read-only fixture, so a migration that
reindexed filtered factors would pass silently. -/

-- A predicate true at every coordinate (`0 < 1`), both leaves of the correct width (2).
def truePred2 : PosBoolExpr :=
  .rel .lt (.affine { coeffs := #[0, 0], bias := 0 }) (.affine { coeffs := #[0, 0], bias := 1 })

-- Same predicate, but its FIRST leaf has width 1 (≠ iterationShape.size = 2).
def badWidthPred : PosBoolExpr :=
  .rel .lt (.affine { coeffs := #[0], bias := 0 }) (.affine { coeffs := #[0, 0], bias := 1 })

-- Fixture: accepted positional Iverson. A correctly-sized predicate inserted BETWEEN the two reads
-- (all-factor index 1) — the checker's predicate arm accepts it.
#guard isOk (checkAssign sigs
  { goodPlan with terms := #[{ goodPlan.terms[0]! with
      factors := #[.read readA, .iverson truePred2, .read readB] }] })

-- Fixture: predicate-width locator. The mis-sized predicate sits at all-factor index 1; the checker
-- reports `affineWidthMismatch 2 1` at term 0, `.factor 1` (all-factor), NOT a filtered-predicate
-- index 0.
#guard errOf (checkAssign sigs
  { goodPlan with terms := #[{ goodPlan.terms[0]! with
      factors := #[.read readA, .iverson badWidthPred, .read readB] }] })
  == some (Located.mk [.term 0, .factor 1] (.affineWidthMismatch 2 1))

-- Fixture: read-after-predicate locator. Term is `[iverson(ok), read(bad shape)]`; the failing read
-- sits at all-factor index 1, so `sourceShapeMismatch #[7] #[4]` is reported at term 0, `.factor 1`
-- (all-factor), NOT filtered-read 0.
#guard errOf (checkAssign sigs
  { goodPlan with terms := #[{ goodPlan.terms[0]! with
      factors := #[.iverson truePred2, .read { readA with sourceShape := #[7] }] }] })
  == some (Located.mk [.term 0, .factor 1] (.sourceShapeMismatch #[7] #[4]))

/-! ## Paths relative to the checker: term and factor indices that cannot coincide

`checkAssign` reports `[term t]` or `[term t, factor f]`, never a node. Each fixture fails at term 1
or 2 and factor 1 or 2; the legal neighbour `threeTermPlan` is `goodPlan`'s term repeated three times
with a third factor on terms 1 and 2. -/

def threeTermPlan : AssignPlan :=
  let t0 := goodPlan.terms[0]!
  { goodPlan with terms := #[t0, { t0 with factors := #[.read readA, .read readB, .read readA] }
                            , { t0 with factors := #[.read readA, .read readB, .read readA] }] }

#guard isOk (checkAssign sigs threeTermPlan)

-- two coefficient rows, for a rank-1 source
def twoRowMap : AffineMap := { coeffs := #[#[0, 1], #[0, 1]], bias := #[0] }

-- term 1, factor 2: the third factor's declared source shape disagrees with the signature table
#guard errOf (checkAssign sigs
  { threeTermPlan with terms := threeTermPlan.terms.modify 1 fun t =>
      { t with factors := t.factors.set! 2 (.read { readA with sourceShape := #[7] }) } })
  == some (Located.mk [.term 1, .factor 2] (.sourceShapeMismatch #[7] #[4]))

-- term 2, factor 1: the second factor's affine map has too many rows for its rank-1 source
#guard errOf (checkAssign sigs
  { threeTermPlan with terms := threeTermPlan.terms.modify 2 fun t =>
      { t with factors := t.factors.set! 1 (.read { readB with map := twoRowMap }) } })
  == some (Located.mk [.term 2, .factor 1] (.affineRankMismatch 1 2))

-- term 2: the term's output projection disagrees with the declared output shape
#guard errOf (checkAssign sigs
  { threeTermPlan with terms := threeTermPlan.terms.modify 2 fun t =>
      { t with iterationShape := #[5, 3] } })
  == some (Located.mk [.term 2] (.outputProjectionMismatch #[5] #[4]))

/-! ## Task 4.2: Boolean destinations, mixed source dtypes, and `f32` still rejected

`goodPlan` unchanged except for the one field each fixture names. `sigs` is
`[0: A f64 #[4], 1: B f64 #[3], 2: Y f64 #[4]]`; the Boolean variants below retag exactly one slot.
Acceptance means `checkAssign` returns evidence — the Dense semantics these algebras denote are
pinned separately, in `KernelDenseTest`. -/

-- Slot 2 (the destination) retagged `bool`; sources stay `f64`.
def boolDestSigs : Array TensorSignature :=
  #[ { shape := #[4], dtype := .f64 }
   , { shape := #[3], dtype := .f64 }
   , { shape := #[4], dtype := .bool } ]

-- Slot 0 (a source) retagged `bool`; destination stays `f64`.
def boolSrcSigs : Array TensorSignature :=
  #[ { shape := #[4], dtype := .bool }
   , { shape := #[3], dtype := .f64 }
   , { shape := #[4], dtype := .f64 } ]

-- Slot 0 AND slot 2 retagged `bool`.
def boolBothSigs : Array TensorSignature :=
  #[ { shape := #[4], dtype := .bool }
   , { shape := #[3], dtype := .f64 }
   , { shape := #[4], dtype := .bool } ]

def boolPlan : AssignPlan := { goodPlan with algebra := admittedAlgebraBool }

-- Fixture 1: destination signature and assignment algebra Boolean, both sources still `f64`.
-- A real source feeding a predicate destination is admitted — the destination selects the algebra.
#guard isOk (checkAssign boolDestSigs boolPlan)

-- Fixture 2: source slot 0 Boolean, destination `f64`, real sum-product retained. A predicate
-- source feeding a real destination is admitted; source dtype does not change gathering.
#guard isOk (checkAssign boolSrcSigs goodPlan)

-- Fixture 3: Boolean source into the Boolean destination of fixture 1. Fixture 1 is this same plan
-- with source slot 0 restored to `f64`, so the pair pins that BOTH source dtypes reach a predicate
-- destination.
#guard isOk (checkAssign boolBothSigs boolPlan)

-- Fixture 4: fixture 1 with the assignment algebra restored to real sum-product. Algebra admission
-- is destination-specific, so `admittedAlgebra` is NOT admitted at a Boolean destination.
#guard errOf (checkAssign boolDestSigs goodPlan)
  == some (Located.here (.algebraNotAdmitted admittedAlgebra))

-- Fixture 4b, the other direction: the Boolean algebra is not admitted at an `f64` destination.
-- Without this, "admit every algebra everywhere" would still pass fixtures 1-4.
#guard errOf (checkAssign sigs boolPlan)
  == some (Located.here (.algebraNotAdmitted admittedAlgebraBool))

-- Fixture 5: the two `f32` guards above (destination slot 2, source slot 0) are retained unchanged
-- with their exact `dtypeNotAdmitted` slot payloads. Here is the third, Boolean-path case: `f32` is
-- rejected at a source of a Boolean destination too, i.e. widening reads to `bool` did not widen
-- them to "anything but f64".
#guard errOf (checkAssign
  #[ { shape := #[4], dtype := .f32 }, { shape := #[3], dtype := .f64 }
   , { shape := #[4], dtype := .bool } ] boolPlan)
  == some (Located.here (.dtypeNotAdmitted 0 .f32))

-- ... and at a Boolean-algebra destination itself: `f32` admits no algebra at all, but the earlier
-- destination-dtype guard is what reports it, naming the slot.
#guard errOf (checkAssign
  #[ { shape := #[4], dtype := .f64 }, { shape := #[3], dtype := .f64 }
   , { shape := #[4], dtype := .f32 } ] boolPlan)
  == some (Located.here (.dtypeNotAdmitted 2 .f32))

/-! ## f32 slice Task 2: `checkAssignF32`, the binary32 sibling of `checkAssign`

Fixtures 1-5. Every one is `goodPlan` (or, for fixture 4, `KernelDenseTest.unaryPlan`'s read shape)
with exactly the fields each case names changed, so a difference in outcome is attributable to the
dtype/algebra/unary change and nothing else. Acceptance means `checkAssignF32` returns evidence AND
that evidence records `.float32`; the binary32 Dense semantics are Task 3's, not pinned here. -/

/-- The all-f32 counterpart of `sigs`: same three shapes, every dtype `f32`. -/
def f32Sigs : Array TensorSignature :=
  #[ { shape := #[4], dtype := .f32 }
   , { shape := #[3], dtype := .f32 }
   , { shape := #[4], dtype := .f32 } ]

/-- `goodPlan` with the binary32 sum-product algebra. Reads, shapes, positions, and policies are
    `goodPlan`'s own, untouched. -/
def f32Plan : AssignPlan := { goodPlan with algebra := admittedAlgebraF32 }

def storageOf : Except (Located PlanError) CheckedAssignPlan → Option LeanNCD.StorageKind
  | .ok c => some c.storageKind | .error _ => none

-- Fixture 1: the all-f32 reference plan is accepted, and its evidence records `.float32`.
#guard isOk (checkAssignF32 f32Sigs f32Plan)
#guard storageOf (checkAssignF32 f32Sigs f32Plan) == some LeanNCD.StorageKind.float32

-- ... while the binary64 checker's evidence over the ORIGINAL table records `.float64`. Without
-- this control an implementation that stamped `.float32` on everything would pass fixture 1.
#guard storageOf (checkAssign sigs goodPlan) == some LeanNCD.StorageKind.float64

-- Fixture 1 control: the f64 algebra under f32 destinations is NOT admitted. This is what fails if
-- `algebraForDest`/`admittedAlgebrasForF32` ever hands an f32 destination the binary64 identities.
#guard errOf (checkAssignF32 f32Sigs goodPlan)
  == some (Located.here (.algebraNotAdmitted admittedAlgebra))

-- Fixture 2, forward direction: fixture 1 with ONLY read source slot 0 changed back to f64. The
-- binary32 checker reports the revived `dtypeMismatch .f32 .f64` — the graph's real carrier against
-- this read's — not a bare `dtypeNotAdmitted`.
#guard errOf (checkAssignF32
  #[ { shape := #[4], dtype := .f64 }, { shape := #[3], dtype := .f32 }
   , { shape := #[4], dtype := .f32 } ] f32Plan)
  == some (Located.here (.dtypeMismatch .f32 .f64))

-- ... and slot 1, the SECOND read, reports the same thing: the rule is about the source dtype, not
-- about which factor happens to come first.
#guard errOf (checkAssignF32
  #[ { shape := #[4], dtype := .f32 }, { shape := #[3], dtype := .f64 }
   , { shape := #[4], dtype := .f32 } ] f32Plan)
  == some (Located.here (.dtypeMismatch .f32 .f64))

-- Fixture 2, reversed roles through the ORDINARY checker: an f64 destination reading an f32 source
-- still reports `dtypeNotAdmitted` at the source slot — the Float-backed checker's own diagnostic,
-- unchanged in kind and in ORDER (the destination guard passes first, so the source guard is what
-- reports).
#guard errOf (checkAssign
  #[ { shape := #[4], dtype := .f32 }, { shape := #[3], dtype := .f64 }
   , { shape := #[4], dtype := .f64 } ] goodPlan)
  == some (Located.here (.dtypeNotAdmitted 0 .f32))

-- Fixture 2 completeness: `.bool` sources ARE admitted in an f32 graph, exactly as in an f64 one —
-- a Boolean tensor is an algebra tag over the graph's selected real carrier, not a third carrier.
#guard isOk (checkAssignF32
  #[ { shape := #[4], dtype := .bool }, { shape := #[3], dtype := .f32 }
   , { shape := #[4], dtype := .f32 } ] f32Plan)

-- Fixture 3: `constMatchesDtype` pinned DIRECTLY, in both directions. `.f32` accepts an `.f32`
-- payload and rejects the two exact cross-tag payloads.
#guard constMatchesDtype .f32 (.f32 0x3f800000) == true
#guard constMatchesDtype .f32 (.f64 (Float.toBits 1.0)) == false
#guard constMatchesDtype .f32 (.bool true) == false

/- Deliberately NOT claimed: that `checkAssignF32` reaches `constDtypeMismatch` for a locally
   altered algebra. Algebra MEMBERSHIP is checked first, and every member of `admittedAlgebrasForF32
   .f32` carries `.f32` constants, so an algebra with a cross-tag identity is not in the row at all
   and is reported as `algebraNotAdmitted` carrying the COMPLETE malformed algebra — the same shape
   `KernelCheckTest`'s binary64 `constDtypeMismatch` note above records for `checkAssign`. -/
def f32AlgebraWithF64Id : ContractionAlgebra :=
  { admittedAlgebraF32 with reduceId := .f64 (Float.toBits 0.0) }

#guard errOf (checkAssignF32 f32Sigs { f32Plan with algebra := f32AlgebraWithF64Id })
  == some (Located.here (.algebraNotAdmitted f32AlgebraWithF64Id))

/-! ### Fixture 4: inline unary in an f32 graph

`KernelDenseTest.unaryPlan`'s read shape (`sourceSlot 0`, coefficient row `#[1]`, source shape
`#[4]`, `unary := some op`) cloned here over a rank-1 iteration basis, all-f32, with an Iverson
factor placed BEFORE the unary read so the required all-factor index is 1 while an
Iverson-filtered read index would be 0. -/

-- A predicate true at every coordinate, both leaves of the correct width for a rank-1 basis.
def truePred1 : PosBoolExpr :=
  .rel .lt (.affine { coeffs := #[0], bias := 0 }) (.affine { coeffs := #[0], bias := 1 })

def unaryF32Sigs : Array TensorSignature :=
  #[ { shape := #[4], dtype := .f32 }, { shape := #[4], dtype := .f32 } ]

def unaryF32Plan (unary : Option UnaryOp) : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[4]
  , terms := #[{ iterationShape := #[4], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[ .iverson truePred1
                             , .read { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }
                                     , sourceShape := #[4], oobPolicy := .zeroPad, unary } ] }]
  , algebra := admittedAlgebraF32 }

/-- f32 slice Task 2: an inline unary read is now admitted for every `UnaryOp`, not just rejected at
    its all-factor index. Acceptance, and the evidence records `.float32`, for all six ops — the
    Iverson-before-unary shape survives from the donor unchanged, though there is no rejection
    locator for it to pin. -/
def unaryOpsAll : List UnaryOp := [.log, .exp, .sin, .cos, .sqrt, .recip]

#guard unaryOpsAll.all fun op =>
  storageOf (checkAssignF32 unaryF32Sigs (unaryF32Plan (some op)))
    == some LeanNCD.StorageKind.float32

-- Control: the SAME plan with the unary removed is ALSO accepted — admission does not depend on a
-- factor happening to carry `unary`.
#guard isOk (checkAssignF32 unaryF32Sigs (unaryF32Plan none))

-- Control: an inline unary in a BINARY64 graph stays admitted — this slice narrowed nothing there.
#guard isOk (checkAssign
  #[ { shape := #[4], dtype := .f64 }, { shape := #[4], dtype := .f64 } ]
  { unaryF32Plan (some .log) with algebra := admittedAlgebra })

/-! ### Fixture 5: the legacy destination guard was not widened

The pre-existing `f32` destination guard (`dtypeNotAdmitted 2 .f32`, above) called through ORDINARY
`checkAssign`, on the plan that fixture 1 accepts through `checkAssignF32`. Same signature table,
same assignment shape — only the entry point differs — so this pins that admitting binary32 through
a sibling checker did not relax the binary64 one. -/
#guard errOf (checkAssign f32Sigs f32Plan) == some (Located.here (.dtypeNotAdmitted 2 .f32))

-- ... and with the f64 algebra restored, so the rejection cannot be attributed to the algebra:
-- the destination-dtype guard runs before the algebra clause and still reports.
#guard errOf (checkAssign f32Sigs goodPlan) == some (Located.here (.dtypeNotAdmitted 2 .f32))

end LeanNCD.Eval.Plan.KernelCheckTest
