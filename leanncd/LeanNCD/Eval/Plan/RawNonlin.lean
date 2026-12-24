import LeanNCD.Eval.Plan.Kernel

/-!
# Raw nonlinearity records

The UID-free, position-based records for one pointwise and one axiswise nonlinearity operation,
the payloads of the `.pointwise` and `.axiswise` cases of `BlockStep` (`RawStep.lean`), which
`PlanStep.local` carries.
This module owns the vocabulary only. Geometry checkers, error types, and dense workers live in
`Nonlin.lean`, which imports this module; the scalar carrier (`Carrier.lean`) is not reachable from
here, so naming a nonlinearity node never depends on a choice of carrier.
-/

namespace LeanNCD.Eval.Plan

-- Manual BEq instances for PointwiseFn and AxiswiseFn, built from their existing DecidableEq.
instance : BEq LeanNCD.PointwiseFn := ⟨fun a b => decide (a = b)⟩
instance : BEq LeanNCD.AxiswiseFn := ⟨fun a b => decide (a = b)⟩

/-- One pointwise (elementwise) nonlinearity operation. -/
structure RawPointwisePlan where
  sourceSlot      : TensorSlot
  destinationSlot : TensorSlot
  shape           : Array Nat
  fn              : LeanNCD.PointwiseFn
  deriving DecidableEq, BEq, Repr, Inhabited

/-- One axiswise (reduction along one axis) nonlinearity operation. `axisPos` is the position
    (0-indexed) of the reduction axis within the tensor's shape. `mask`, when present, is a UID-free
    positional predicate over the LOCAL output coordinate (its non-seeded output basis) whose leaves
    are each `shape.size + maskContextRank` wide (`checkAxiswise`'s mask width check); a coordinate the mask evaluates
    TRUE is INCLUDED in the reduction, one FALSE is excluded. There is no mask-axis-UID field: the
    positional width is exactly `shape.size + maskContextRank`. `maskContextRank` is the number of
    enclosing-block context coordinates (a scan step's live iteration coordinates, in block-context
    order) the mask reads, APPENDED after the tensor coordinates; `0` (the default) is a mask over
    the tensor coordinates alone. Only `0` or the enclosing block's context rank is admitted
    (`maskContextRankMismatch`); a plan with NO mask must have rank `0`
    (`maskContextRankMismatch 0 actual`). -/
structure RawAxiswisePlan where
  sourceSlot      : TensorSlot
  destinationSlot : TensorSlot
  shape           : Array Nat
  axisPos         : Nat
  fn              : LeanNCD.AxiswiseFn
  mask            : Option PosBoolExpr := none
  maskContextRank : Nat := 0
  deriving DecidableEq, BEq, Repr, Inhabited

end LeanNCD.Eval.Plan
