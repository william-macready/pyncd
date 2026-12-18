import LeanNCD.Eval.Plan.Tables

/-!
# Static coordinate table tests

Pins `Tables.lean` with hand-computed tables, independently of `Dense.lean`'s workers and of the
JAX emitter/validator (`jax_emit/`, `Executable.lean`), which now both build their tables with these
very functions: a defect in one of them can no longer be caught by comparing the two sides, so each
guard below states the expected table literally. The out-of-range and aliasing fixtures follow the
bounds-before-flatten rule (proposal §8.3).
-/

namespace LeanNCD.Eval.Plan.TablesTest
open LeanNCD.Eval.Plan

/-! ## `rowProjectionTarget` -/

#guard rowProjectionTarget #[0, 1, 0] == some 1
#guard rowProjectionTarget #[1] == some 0
-- a coefficient other than `1`, two nonzero entries, a zero row and a negative unit are not projections.
#guard rowProjectionTarget #[0, 2] == none
#guard rowProjectionTarget #[1, 1] == none
#guard rowProjectionTarget #[0, 0] == none
#guard rowProjectionTarget #[-1] == none

/-! ## `einsumLabels` / `einsumLabelLimit` -/

#guard einsumLabelLimit == 26
#guard einsumLabels[0]? == some 'a' && einsumLabels[25]? == some 'z' && einsumLabels[26]? == none

/-! ## `buildFactorTable` -/

/-- A zero-padded read of source slot `0` through the given map, over the given source shape. -/
def readOf (coeffs : Array (Array Int)) (bias : Array Int) (sourceShape : Array Nat) : ReadPlan :=
  { sourceSlot := 0, map := { coeffs, bias }, sourceShape, oobPolicy := .zeroPad }

-- a shift read `X[i - 1]` over `i : 3`: the first coordinate is out of range, the rest are valid.
#guard buildFactorTable #[3] (readOf #[#[1]] #[-1] #[3]) == (#[0, 0, 1], #[false, true, true])

-- row-major flattening of a two-dimensional source: `X[i, j]` over a `2 × 3` iteration.
#guard buildFactorTable #[2, 3] (readOf #[#[1, 0], #[0, 1]] #[0, 0] #[2, 3]) ==
  (#[0, 1, 2, 3, 4, 5], #[true, true, true, true, true, true])

-- the alias fixture: against source shape `[2, 3]`, iteration `i : 2` reading `X[i, -3*i]` gives
-- coordinate `[1, -3]` at `i = 1`, whose naive flat offset (`1*3 - 3 = 0`) equals the valid cell
-- `[0, 0]`'s. The table must mask it out, not alias it onto address 0.
#guard buildFactorTable #[2] (readOf #[#[1], #[-3]] #[0, 0] #[2, 3]) == (#[0, 0], #[true, false])

-- a coordinate AT the extent is out of range (the upper bound is exclusive): `X[i + 2]` over
-- `i : 2` and source extent `3` reads cell `2`, then cell `3`.
#guard buildFactorTable #[2] (readOf #[#[1]] #[2] #[3]) == (#[2, 0], #[true, false])

/-! ## `iversonIncludeEntries` -/

/-- The leaf `coeffs · iter`. -/
def leaf (coeffs : Array Int) : PosPredArith := .affine { coeffs, bias := 0 }

-- `i < j` over a `2 × 2` basis, row-major: (0,0) no, (0,1) yes, (1,0) no, (1,1) no.
#guard iversonIncludeEntries #[2, 2] (.rel .lt (leaf #[1, 0]) (leaf #[0, 1])) == some #[0, 1, 0, 0]

-- a leaf whose width is not the basis rank is the evaluator's one failure: no table, never a guess.
#guard iversonIncludeEntries #[2, 2] (.rel .lt (leaf #[1]) (leaf #[0, 1])) == none

/-! ## `scatterPlacementIndices` -/

/-- A scatter over a `3`-extent source into a `6`-extent destination through `dest = 2*i + bias`. -/
def scatterOf (bias : Int) : ScatterPlan :=
  { compute := { (default : AssignPlan) with outputShape := #[3] }
  , destShape := #[6], outCoeffs := #[#[2]], outBias := #[bias] }

#guard (scatterPlacementIndices (scatterOf 0)).toOption == some #[0, 2, 4]
#guard (scatterPlacementIndices (scatterOf 1)).toOption == some #[1, 3, 5]

-- out of range: `2*2 + 2 = 6` is the first coordinate past the destination; reported with its source.
#guard match scatterPlacementIndices (scatterOf 2) with
  | .error (dc, sc) => dc == [6] && sc == [2]
  | .ok _ => false

-- a negative placement is out of range too (and is the first failure, at source coordinate 0).
#guard match scatterPlacementIndices (scatterOf (-1)) with
  | .error (dc, sc) => dc == [-1] && sc == [0]
  | .ok _ => false

/-! ## `scanWriteIndices` -/

/-- One state write through `coeffs · (ctx ++ slice) + bias`. -/
def writeOf (coeffs : Array (Array Int)) (bias : Array Int) : StateWriteMap :=
  { outputSlot := 0, stateIndex := 0, map := { coeffs, bias } }

-- a step write `state[t] = out` over three step contexts: the table is step-major (one entry per step).
#guard (scanWriteIndices [3] [] (writeOf #[#[1]] #[0]) [[0], [1], [2]]).toOption == some #[0, 1, 2]

-- a base write (`[[]]` context) of a rank-1 slice into the front of the state.
#guard (scanWriteIndices [3] [2] (writeOf #[#[1]] #[1]) [[]]).toOption == some #[1, 2]

-- out of range: a constant coordinate `3` against extent `3`.
#guard match scanWriteIndices [3] [] (writeOf #[#[0]] #[3]) [[]] with
  | .error e => e == .outOfRange [3]
  | .ok _ => false

-- a collision inside ONE slice (both slice coordinates land on cell 1) is refused with its flat offset.
#guard match scanWriteIndices [3] [2] (writeOf #[#[0]] #[1]) [[]] with
  | .error e => e == .collision 1
  | .ok _ => false

-- the same cell written by DIFFERENT steps is a different carry each time, so it is allowed.
#guard (scanWriteIndices [3] [] (writeOf #[#[0]] #[1]) [[0], [1]]).toOption == some #[1, 1]

end LeanNCD.Eval.Plan.TablesTest
