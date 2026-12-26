import LeanNCD.Eval.Plan.Check
import Common.Except

/-!
# S-A Task 3: `checkScatter` and the `checkAssign` destination-shape extraction

Same discipline as `KernelCheckTest`: one mutation per new `PlanError` branch, asserting the exact
error constructor AND payload, so a checker that rejects for the wrong reason fails here.

Two things are pinned that a value-comparing test would otherwise miss:

* **the extraction's reason for existing** — `checkAssign` on a scatter's compute half fails with
  `destinationShapeMismatch #[3] #[6]` (the source iteration domain against the destination
  extent), and no public checker accepts a destination-shape override that would let it succeed
  and mint assignment evidence. Only `checkScatter` compares against the destination extent; if it
  stopped doing so, every strided acceptance fixture below would flip;
* **no fill/reduce clause** (S3a) — `ScatterPlan` carries no `fill` or collision policy; the
  worker folds collisions with the destination algebra's `reduceOp` and unwritten cells hold its
  `reduceId`, so there is no policy field for the checker to cohere or reject.

Every acceptance fixture's `destShape` is the `LHSSlot.outExtent` convention's answer, NOT
max-coordinate + 1 and NOT the rejected memory-sufficient bound. Rejection fixture 4 pins the
strided case where all three disagree: it declares the value those two alternatives produce, with
the signature table mutated to agree with it, and asserts `scatterDestExtentMismatch`.
-/

namespace LeanNCD.Eval.Plan.ScatterCheckTest
open LeanNCD.Eval.Plan TestCommon

/-! ## `Out[2*i] := X[i]`, `X : [3]` — the reference strided upsample (extent 6) -/

/-- Slot 0 is the source `X : [3]`; slot 1 is the scattered destination `Out : [6]`. -/
def upSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f64 }
   , { shape := #[6], dtype := .f64 } ]

/-- The compute half: one value per SOURCE coordinate `i`, so `outputShape` is `#[3]` — the source
    iteration domain — and NOT the destination's `#[6]`. -/
def upCompute : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[3]
  , terms := #[{ iterationShape := #[3], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }
                                    , sourceShape := #[3], oobPolicy := .zeroPad }] }]
  , algebra := admittedAlgebra }

def upScatter : ScatterPlan :=
  { compute := upCompute, destShape := #[6], outCoeffs := #[#[2]], outBias := #[0] }

/- The destination-shape extraction. `checkAssign` compares the registered destination signature
   (`#[6]`) against the compute half's own `outputShape` (`#[3]`) and rejects: an assignment's
   iteration domain and the tensor it writes into are the same array. Only `checkScatter` checks a
   compute half against the DESTINATION extent, and it does so without minting assignment evidence,
   because a `CheckedAssignPlan` over a scatter's compute half would run through `runDenseAssign`
   and publish the `#[3]` source-shaped result as a `#[6]` destination. So the public checkers take
   no destination-shape override at all: the three-argument form must not elaborate. -/
#guard errOf (checkAssign upSigs upCompute) == some (Located.here (.destinationShapeMismatch #[3] #[6]))
#check_failure checkAssign upSigs upCompute (some #[6])
#check_failure checkAssignF32 upSigs upCompute (some #[6])

/- Acceptance 1: the strided upsample. `outExtent` gives `6`, while max-coordinate + 1 and the
   forbidden memory-sufficient bound both give `5` for this placement map. This is the case the
   deleted `scatterOutDim` duplicate got wrong, sizing a downstream reader to `5`; rejection 4 below
   pins that `5` is now refused. -/
#guard isOk (checkScatter upSigs upScatter)

#guard upScatter.destShape == #[6]

/- A scatter's compute half reports its term and factor relative to the checker, as `checkAssign`
   does. `upScatter` with a second term of three reads: the third read's declared source shape is
   wrong, so the path is term 1, factor 2; the neighbour with the right shape is accepted. -/
def threeReadTerm (shape : Array Nat) : TermPlan :=
  { (upCompute.terms[0]!) with factors :=
      #[upCompute.terms[0]!.factors[0]!, upCompute.terms[0]!.factors[0]!
       , .read { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }
               , sourceShape := shape, oobPolicy := .zeroPad }] }

def threeReadScatter (shape : Array Nat) : ScatterPlan :=
  { upScatter with compute := { upCompute with
      terms := #[upCompute.terms[0]!, threeReadTerm shape] } }

#guard isOk (checkScatter upSigs (threeReadScatter #[3]))
#guard errOf (checkScatter upSigs (threeReadScatter #[7]))
  == some (Located.mk [.term 1, .factor 2] (.sourceShapeMismatch #[7] #[3]))

/-! ## `Out[2*i+1] := X[i]` — a stride-aligned nonzero placement bias (extent 6) -/

def offsetSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f64 }
   , { shape := #[6], dtype := .f64 } ]

/- Acceptance 2: the same placement scale with a nonzero bias. The aligned extent remains `6`: the
   values land at `1,3,5`, with no unreachable trailing cell. The bias is still carried into the
   placement map. -/
#guard isOk (checkScatter offsetSigs
  { upScatter with destShape := #[6], outBias := #[1] })

/-! ## `Y[i,i] := V[i]` — the diagonal trigger, a rank-2 destination -/

def diagSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f64 }
   , { shape := #[3, 3], dtype := .f64 } ]

/- Acceptance 3: two destination dimensions, each placement row spanning the single source axis.
   Both extents come from `outExtent` on their own row, giving `#[3, 3]` — the reference
   evaluator's measured shape for the diagonal write. -/
#guard isOk (checkScatter diagSigs
  { upScatter with destShape := #[3, 3], outCoeffs := #[#[1], #[1]], outBias := #[0, 0] })

/-! ## A tropical destination — the checker takes the destination algebra from the compute half -/

def maxScatter : ScatterPlan :=
  { upScatter with
    compute := { upCompute with algebra := admittedAlgebraMax } }

/- Acceptance 4: tropical max-plus, whose `reduceId` is `-∞`, not `0.0`. The checker takes the
   algebra from the compute half rather than hard-coding real sum-product — a checker hard-coding
   `0.0` would reject this. -/
#guard isOk (checkScatter upSigs maxScatter)

/-! ## Rejections — one per new clause -/

/- Rejection 3 (placement-row width — unchecked on the existing write path). The source iteration
   basis is `#[3]`, width 1; a two-wide row names a source position that does not exist. -/
#guard errOf (checkScatter upSigs { upScatter with outCoeffs := #[#[2, 0]] })
  == some (Located.here (.scatterPlacementWidthMismatch 0 1 2))

/- Rejection 4 (destination extent, via `outExtent`). `destShape := #[5]` is exactly what both
   max-coordinate + 1 and the forbidden tighter bound produce for this placement map, and the
   signature table is mutated to agree with it — so the plan is internally consistent everywhere
   EXCEPT against the convention, which is the precise shape of the `scatterOutDim` soundness bug
   (a reader sized to `5` while the evaluator materialises `6`). -/
#guard errOf (checkScatter
  #[ { shape := #[3], dtype := .f64 }, { shape := #[5], dtype := .f64 } ]
  { upScatter with destShape := #[5] })
  == some (Located.here (.scatterDestExtentMismatch 0 5 6))

/- Rejection 5 (placement-map rank). `outBias` carries two entries for a rank-1 destination; all
   three counts are reported because `outCoeffs` and `outBias` are separate fields and a single
   "actual" would hide which one disagrees. -/
#guard errOf (checkScatter upSigs { upScatter with outBias := #[0, 0] })
  == some (Located.here (.scatterPlacementRankMismatch 1 1 2))

/- `scatterDestExtentUnknown` is unreachable via `checkScatter` as written: reaching the extent
   derivation requires the width clause above to have already forced `row.size ==
   compute.outputShape.size`, and `scatterPlacementSlot` mints one synthetic axis per row position
   with `uid` equal to that position — so `compute.outputShape[uid]?` is total and `outExtent`'s
   `.affine` arm always returns `some`. Named directly instead, the same way `KernelCheckTest` names
   `constDtypeMismatch` and `policyNotAdmitted`. -/
#guard (PlanError.scatterDestExtentUnknown 0) == PlanError.scatterDestExtentUnknown 0

/-! ## Direct `LHSSlot.outExtent` contract

These fourteen guards port the complete §3.1 design-probe table. They pin the narrow aligned case,
UID normalization, resolution-before-normalization, and every legacy fallback independently of
`scatterDestExtent`'s positional reconstruction. -/

def extentI : AxisSpec := { name := "i", uid := 40 }
def extentJ : AxisSpec := { name := "j", uid := 41 }
def extentSizes : UID → Option Nat
  | 40 => some 3
  | 41 => some 4
  | _ => none
def zeroExtentSizes : UID → Option Nat
  | 40 => some 0
  | _ => none

#guard (LHSSlot.affine (.scale 2 extentI)).outExtent extentSizes == some 6
#guard (LHSSlot.affine (.affine 1 [(2, extentI)])).outExtent extentSizes == some 6
#guard (LHSSlot.affine (.affine 3 [(2, extentI)])).outExtent extentSizes == some 8
#guard (LHSSlot.affine (.shift extentI 2)).outExtent extentSizes == some 5
#guard (LHSSlot.affine (.affine 1 [(1, extentI), (1, extentI)])).outExtent extentSizes == some 6
#guard (LHSSlot.affine (.affine 1 [(1, extentI), (-1, extentI)])).outExtent extentSizes == some 1
-- M1: a row naming two axes has its exact reach `max image + 1` (`1 + 2*2 + 1*3 = 8`, so 9); the legacy
-- linear boundary `1 + 2*3 + 1*4` gave 11.
#guard (LHSSlot.affine (.affine 1 [(2, extentI), (1, extentJ)])).outExtent extentSizes == some 9
#guard (LHSSlot.affine (.affine (-1) [(2, extentI)])).outExtent extentSizes == some 5
#guard (LHSSlot.affine (.affine 1 [(-2, extentI)])).outExtent extentSizes == some 0
#guard (LHSSlot.affine (.affine 1 [(2, extentI)])).outExtent zeroExtentSizes == some 1
#guard (LHSSlot.affine (.scale 0 extentI)).outExtent extentSizes == some 0
#guard (LHSSlot.affine (.affine 3 [(0, extentI)])).outExtent extentSizes == some 3
#guard (LHSSlot.affine (.affine 0 [(0, extentJ)])).outExtent (fun _ => none) == none
#guard (LHSSlot.iterAt extentI 3).outExtent extentSizes == some 4

/-! ### The multi-axis extent table (M1: `max image + 1`)

A row naming two or more distinct nonzero-coefficient axes is sized by its EXACT REACH, not by the
legacy `c0 + Σ c·n` (which over-approximated positive rows and under-approximated negative ones). The
single-axis stride-aligned arm and the zero-coefficient arm are deliberately unchanged: the control
rows at the end pin that. Sizes: `i : 3`, `j : 4`, `k : 2`. Every value below was observed from a real
`lean-file.sh` run of this file, then checked by hand against the corner formula. -/

def extentK : AxisSpec := { name := "k", uid := 42 }
def tripleSizes : UID → Option Nat
  | 40 => some 3
  | 41 => some 4
  | 42 => some 2
  | _ => none
def emptyAxisSizes : UID → Option Nat
  | 40 => some 0
  | 41 => some 4
  | _ => none

def multiExtent (c0 : Int) (cf : List (Int × AxisSpec)) (sz : UID → Option Nat := extentSizes) :
    Option Nat :=
  (LHSSlot.affine (.affine c0 cf)).outExtent sz

-- `i + j`: reach 0..(2+3), so 6 (the legacy sum is 7).
#guard multiExtent 0 [(1, extentI), (1, extentJ)] == some 6
-- With a bias: `i + j + 3` reaches 3..8, extent 9 (legacy 10).
#guard multiExtent 3 [(1, extentI), (1, extentJ)] == some 9
-- A coefficient: `4i + j` reaches 0..(8+3), extent 12 (legacy 16) -- the `a+4b` convolution shape.
#guard multiExtent 0 [(4, extentI), (1, extentJ)] == some 12
-- Three axes: `i + j + k` reaches 0..(2+3+1), extent 7 (legacy 9).
#guard multiExtent 0 [(1, extentI), (1, extentJ), (1, extentK)] tripleSizes == some 7
-- A repeated axis is densified first: `i + j + i` is `2i + j`, reaching 0..(4+3), extent 8.
#guard multiExtent 0 [(1, extentI), (1, extentJ), (1, extentI)] == some 8
-- Mixed sign, non-negative minimum: `2i - j + 3` reaches 0..7, extent 8 (legacy 5 sat BELOW the
-- reach: M1 widens acceptance for such rows).
#guard multiExtent 3 [(2, extentI), (-1, extentJ)] == some 8
-- Mixed sign, NEGATIVE minimum: `i - j` reaches -3..2, extent 3 (legacy clamped to 0). The row is
-- still an out-of-range write (min -3), reported by the range clause, not hidden by the extent.
#guard multiExtent 0 [(1, extentI), (-1, extentJ)] == some 3
-- All-negative: `-i - j` reaches -5..0, extent 1 (legacy 0).
#guard multiExtent 0 [(-1, extentI), (-1, extentJ)] == some 1
-- A zero-size named axis keeps the LEGACY value (the box is empty, there is no corner to reach):
-- `i + j` with `|i| = 0, |j| = 4` is `0 + 0 + 4`.
#guard multiExtent 0 [(1, extentI), (1, extentJ)] emptyAxisSizes == some 4
-- ... and the negative-coefficient twin, where a corner of the EMPTY box would add a spurious
-- `-1 * -1` (`-i + j`: legacy `0 + 0 + 4 = 4`; reach without the guard would be 5).
#guard multiExtent 0 [(-1, extentI), (1, extentJ)] emptyAxisSizes == some 4
-- An unsized named axis is still `none`.
#guard multiExtent 0 [(1, extentI), (1, extentK)] extentSizes == none
-- CONTROLS, unchanged by M1. Single-axis stride-aligned: `2i` is 6, `2i + 3` is 8.
#guard multiExtent 0 [(2, extentI)] == some 6
#guard multiExtent 3 [(2, extentI)] == some 8
-- Zero coefficient next to ONE nonzero axis: the nonzero axis alone decides (`j`, stride-aligned 4).
#guard multiExtent 0 [(0, extentI), (1, extentJ)] == some 4
-- Zero coefficient on the only axes: the bias alone (`3 + 0·n`), the documented degeneracy.
#guard multiExtent 3 [(0, extentI), (0, extentJ)] == some 3
-- The constant constructor keeps `n + 1`.
#guard (LHSSlot.affine (.const 3)).outExtent extentSizes == some 4
-- ONE corner formula: the extent is `max + 1` of the SAME bounds the B6 range rule uses.
#guard scatterImageBounds #[3, 4] #[1, 1] 0 == (0, 5)
#guard scatterDestExtent #[3, 4] #[1, 1] 0 == some 6
#guard scatterDestExtent #[3, 4] #[4, 1] 0 == some 12

/-! ## The zero-coefficient degeneracy, pinned

An all-zero placement row is reconstructed as `outExtent`'s `.affine` arm, never its `.const` arm:
`scatterPlacementSlot` constructs that expression directly. `Out[0*i]` therefore keeps the reference
evaluator's documented `.toNat` degeneracy — extent `0`, an empty destination — rather than being
re-read as the constant coordinate `0` with extent `1`. -/
#guard scatterDestExtent #[3] #[0] 0 == some 0
#guard scatterDestExtent #[3] #[2] 0 == some 6
#guard scatterDestExtent #[3] #[2] 1 == some 6
#guard scatterDestExtent #[3] #[-1] 0 == some 0

/-! ## B6 T1b: the static placement-RANGE clause (`scatterWriteOutOfRange`)

A placement slot's image over the source box `bias + Σ c_k·x_k`, `x_k ∈ [0, n_k)`, has its extremes
at the corners (`min = bias + Σ min 0 (c_k·(n_k-1))`, `max = bias + Σ max 0 (c_k·(n_k-1))`), and the
plan is rejected when either leaves `[0, destShape[d])` — an out-of-range write is an error in BOTH
backends (decision note §B6), so the checked plan refuses it at check time and the worker's old
silent skip is unreachable.

Because the extent clause (`scatterDestExtentMismatch`) runs first and forces `destShape[d]` to be at
least `outExtent`'s answer, a destination extent below is the DERIVED one unless a case says it is wider
(the scan scratch scatter, allocated at its declared extent). A single positive-coefficient
axis always fits its derived extent, so the corner off-by-one pairs use a two-axis row with a negative
coefficient, where the derived (legacy-linear) extent `bias + Σ c_k·n_k` can sit exactly at `max + 1`
or `max`. Every payload below was observed from a real run. Source box: `X : [3,2]`. -/

def boxSigs (dest : Array Nat) : Array TensorSignature :=
  #[ { shape := #[3, 2], dtype := .f64 }, { shape := dest, dtype := .f64 } ]

def boxCompute : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[3, 2]
  , terms := #[{ iterationShape := #[3, 2], contextPos := #[], outputPos := #[0, 1]
               , reductionPos := #[]
               , factors := #[.read { sourceSlot := 0
                                    , map := { coeffs := #[#[1, 0], #[0, 1]], bias := #[0, 0] }
                                    , sourceShape := #[3, 2], oobPolicy := .zeroPad }] }]
  , algebra := admittedAlgebra }

/-- One destination dimension, placement row over the `[3,2]` box, destination extent `dest`. -/
def boxScatter (dest : Nat) (row : Array Int) (bias : Int) : ScatterPlan :=
  { compute := boxCompute, destShape := #[dest], outCoeffs := #[row], outBias := #[bias] }

def boxCheck (row : Array Int) (bias : Int) : Except (Located PlanError) CheckedScatterPlan :=
  match scatterDestExtent #[3, 2] row bias with
  | some e => checkScatter (boxSigs #[e]) (boxScatter e row bias)
  | none => .error (Located.here (.scatterDestExtentUnknown 0))

-- The derived extents the cases below rely on (so a change to `outExtent` fails HERE, not obscurely).
#guard scatterDestExtent #[3, 2] #[3, -1] 1 == some 8
#guard scatterDestExtent #[3, 2] #[3, -1] 0 == some 7
-- M1: `2a - b + 1` over `[3,2]` reaches [0,5], so its derived extent is 6 (the legacy boundary 5 sat
-- AT the max image and made this row a B6 error; the row is now in range, see the direct
-- `scatterRangeViolation` guards below for the corner off-by-one it used to carry).
#guard scatterDestExtent #[3, 2] #[2, -1] 1 == some 6

-- Rejections. Negative bias `Out[i-1]`: image [-1, 1] in extent 2.
#guard errOf (boxCheck #[1, 0] (-1)) == some (Located.here (.scatterWriteOutOfRange 0 (-1) 1 2))
-- Negative coefficient `Out[-i]`: extent clamps to 0, image [-2, 0].
#guard errOf (boxCheck #[-1, 0] 0) == some (Located.here (.scatterWriteOutOfRange 0 (-2) 0 0))
-- Zero coefficient with a bias, `Out[0*i+5]`: extent 5, every write at 5.
#guard errOf (boxCheck #[0, 0] 5) == some (Located.here (.scatterWriteOutOfRange 0 5 5 5))
-- Surface `Out[0*i]`: extent 0, every write at 0.
#guard errOf (boxCheck #[0, 0] 0) == some (Located.here (.scatterWriteOutOfRange 0 0 0 0))

-- Corner off-by-one pairs (two-axis row `3a - b + bias`, box `[3,2]`):
-- ACCEPT: min is exactly 0 AND max is exactly extent-1 (image [0,7] in extent 8).
#guard isOk (boxCheck #[3, -1] 1)
-- MIN corner one below: bias 0 makes the min -1 (image [-1,6] in extent 7); max is still in range.
#guard errOf (boxCheck #[3, -1] 0) == some (Located.here (.scatterWriteOutOfRange 0 (-1) 6 7))
-- MAX corner: under M1 a 2-axis row's derived extent is always `max + 1`, so the MAX off-by-one can no
-- longer be built through `checkScatter` (its extent clause forces `destShape` to the derived value).
-- `2a - b + 1` (image [0,5]) is now ACCEPTED at its derived extent 6 ...
#guard isOk (boxCheck #[2, -1] 1)
-- ... and the shared range rule is pinned directly with an explicit `destShape`: extent 5 is exactly
-- `max` (one over) and is rejected with the same payload the checker used to report; extent 6 passes.
#guard scatterRangeViolation #[3, 2] #[#[2, -1]] #[1] #[5] == some (0, 0, 5, 5)
#guard scatterRangeViolation #[3, 2] #[#[2, -1]] #[1] #[6] == none
-- MIN corner through the same direct door: bias 0 gives min -1 whatever the extent.
#guard scatterRangeViolation #[3, 2] #[#[2, -1]] #[0] #[6] == some (0, -1, 4, 6)

-- `destShape` one too small is NOT a range error: the extent clause fires first, which pins the order.
#guard errOf (checkScatter (boxSigs #[7]) (boxScatter 7 #[3, -1] 1))
  == some (Located.here (.scatterDestExtentMismatch 0 7 8))

-- Order across dimensions: dim 0 is out of range (`i-1`, extent 2 correct) while dim 1 has a TOO SMALL
-- declared extent (1 vs derived 2). Every width/extent clause precedes any range clause, so the
-- extent mismatch at dim 1 wins over the earlier-dimension range error.
#guard errOf (checkScatter (boxSigs #[2, 1])
    { compute := boxCompute, destShape := #[2, 1]
    , outCoeffs := #[#[1, 0], #[0, 1]], outBias := #[-1, 0] })
  == some (Located.here (.scatterDestExtentMismatch 1 1 2))
-- A destination WIDER than the derived extent is admitted (the scan-scratch scatter at its declared
-- extent; the worker fills it with `reduceId`), and the range clause still runs against that wider extent.
#guard isOk (checkScatter (boxSigs #[3, 7])
    { compute := boxCompute, destShape := #[3, 7]
    , outCoeffs := #[#[1, 0], #[0, 1]], outBias := #[0, 0] })
#guard errOf (checkScatter (boxSigs #[2, 7])
    { compute := boxCompute, destShape := #[2, 7]
    , outCoeffs := #[#[1, 0], #[0, 1]], outBias := #[-1, 0] })
  == some (Located.here (.scatterWriteOutOfRange 0 (-1) 1 2))
-- ... and the same plan with the right dim-1 extent reports the dim-0 range error.
#guard errOf (checkScatter (boxSigs #[2, 2])
    { compute := boxCompute, destShape := #[2, 2]
    , outCoeffs := #[#[1, 0], #[0, 1]], outBias := #[-1, 0] })
  == some (Located.here (.scatterWriteOutOfRange 0 (-1) 1 2))

-- Accept neighbours: identity, stride 2 (`2*i`, derived extent 6, image [0,4]), offset `i+1`
-- (extent 4, image [1,3]), and a two-axis positive slot `i+j` (extent 4 under M1, image [0,3]).
#guard isOk (boxCheck #[1, 0] 0)
#guard isOk (boxCheck #[2, 0] 0)
#guard isOk (boxCheck #[1, 0] 1)
#guard isOk (boxCheck #[1, 1] 0)

-- Empty source box: no write happens, so even a zero row with a bias is vacuously in range
-- (`Out[0*i+5]` over `X : [0,2]`, extent 5). The same row over the non-empty box is rejected above.
#guard isOk (checkScatter
  #[ { shape := #[0, 2], dtype := .f64 }, { shape := #[5], dtype := .f64 } ]
  { compute := { boxCompute with
      outputShape := #[0, 2]
      terms := #[{ iterationShape := #[0, 2], contextPos := #[], outputPos := #[0, 1]
                 , reductionPos := #[]
                 , factors := #[.read { sourceSlot := 0
                                      , map := { coeffs := #[#[1, 0], #[0, 1]], bias := #[0, 0] }
                                      , sourceShape := #[0, 2], oobPolicy := .zeroPad }] }] }
  , destShape := #[5], outCoeffs := #[#[0, 0]], outBias := #[5] })

/-! ## f32 slice Task 2, fixture 9: `checkScatter` stays the binary64 checker

`upSigs`/`upScatter` above — the accepted strided upsample — with every signature and every scalar
constant moved to binary32. `checkScatter` must STILL reject it: `checkScatter` is the binary64
checker; binary32 evidence comes only from its sibling `checkScatterF32` (`ScatterDense32Test`),
and each worker door refuses the other carrier's evidence. (This "no binary32 worker" rationale no
longer generalizes to any other checker: `checkPointwiseF32`/`checkAxiswiseF32` exist since F32-B,
and `checkPlanBlockF32`/`checkScanPlanF32` exist since F32-C — every local/graph checker now has a
binary32 sibling, `checkScatterF32` included.)

The rejection comes from the shared checker core on the compute half (`dtypeNotAdmitted` at
the DESTINATION slot, which `checkScatter` reaches first), not from a scatter-specific clause —
which is exactly right: `checkScatter` runs the shared core at `.float64`. -/

def upSigsF32 : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f32 }
   , { shape := #[6], dtype := .f32 } ]

def upComputeF32 : AssignPlan := { upCompute with algebra := admittedAlgebraF32 }

def upScatterF32 : ScatterPlan :=
  { upScatter with compute := upComputeF32 }

#guard errOf (checkScatter upSigsF32 upScatterF32) == some (Located.here (.dtypeNotAdmitted 1 .f32))

-- The source-side half: destination restored to `f64` (with the f64 algebra it commits to), only the READ source retagged `f32`. Still rejected, now at the source slot — so the
-- Float-backed checker's f32 refusal covers both ends of a scatter, not just its destination.
#guard errOf (checkScatter
  #[ { shape := #[3], dtype := .f32 }, { shape := #[6], dtype := .f64 } ] upScatter)
  == some (Located.here (.dtypeNotAdmitted 0 .f32))

/- B6 T1b: the range clause lives in the shared core, so `checkScatterF32` has it too. `Out[2*i-1]`
   over `X : [3]` (derived extent `-1 + 6 = 5`, image [-1,3]) is rejected; the unshifted upsample
   is still accepted by the f32 checker. -/
#guard errOf (checkScatterF32
    #[ { shape := #[3], dtype := .f32 }, { shape := #[5], dtype := .f32 } ]
    { upScatterF32 with destShape := #[5], outBias := #[-1] })
  == some (Located.here (.scatterWriteOutOfRange 0 (-1) 3 5))
#guard isOk (checkScatterF32 upSigsF32 upScatterF32)

end LeanNCD.Eval.Plan.ScatterCheckTest
