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

/-! ## An independent oracle (the validator no longer has its own builder)

`Executable.lean`'s validator and the JAX emitter both build their tables with `Tables.lean`, so a
defect in these functions cannot be caught by comparing the two sides. These oracles recompute the
tables from the definition with their own odometer, their own dot product and their own Horner
flattening, sharing nothing with `Coordinates.lean`, and the grids below compare every table
entry-for-entry, including the out-of-range and negative-coordinate cases. -/

/-- Row-major coordinates of a shape, the first axis slowest (an odometer written out by recursion). -/
def oCoords : List Nat → List (List Nat)
  | [] => [[]]
  | n :: ns => (List.range n).flatMap fun i => (oCoords ns).map (i :: ·)

def oDot (row : Array Int) (xs : List Int) : Int :=
  (row.toList.zip xs).foldl (fun acc (c, x) => acc + c * x) 0

def oInRange (shape : List Nat) (coord : List Int) : Bool :=
  coord.length == shape.length && (coord.zip shape).all fun (c, n) => 0 ≤ c && c < (n : Int)

/-- Horner row-major flattening of an in-range coordinate. -/
def oFlat (shape : List Nat) (coord : List Int) : Nat :=
  (shape.zip coord).foldl (fun acc (n, c) => acc * n + c.toNat) 0

def oImage (m : AffineMap) (iter : List Int) : List Int :=
  (List.range m.coeffs.size).map fun d => oDot m.coeffs[d]! iter + m.bias.getD d 0

def oFactor (iterShape : Array Nat) (f : ReadPlan) : Array Nat × Array Bool :=
  let rows := (oCoords iterShape.toList).map fun it =>
    let src := oImage f.map (it.map Int.ofNat)
    if oInRange f.sourceShape.toList src then (oFlat f.sourceShape.toList src, true) else (0, false)
  (rows.map (·.1) |>.toArray, rows.map (·.2) |>.toArray)

/-- Every coefficient matrix with `rows` rows of width `width`, entries in `[-1, 2]` (negative, zero,
unit and strided). -/
def coeffGrid (rows width : Nat) : List (Array (Array Int)) :=
  let entries : List Int := [-1, 0, 1, 2]
  let row : List (Array Int) :=
    (List.range width).foldl (fun acc _ => acc.flatMap fun r => entries.map r.push) [#[]]
  (List.range rows).foldl (fun acc _ => acc.flatMap fun m => row.map m.push) [#[]]

def biasGrid (rows : Nat) : List (Array Int) :=
  let entries : List Int := [-1, 0, 2]
  (List.range rows).foldl (fun acc _ => acc.flatMap fun b => entries.map b.push) [#[]]

-- every factor table over iteration ranks 1 and 2, source ranks 1 and 2, three source shapes
#guard
  let cases : List (Array Nat × Nat × Array Nat) :=
    [(#[3], 1, #[3]), (#[3], 1, #[2]), (#[2, 3], 1, #[4]), (#[3], 2, #[2, 3]), (#[2, 3], 2, #[3, 2]),
     (#[2, 3], 2, #[2, 3])]
  cases.all fun (iterShape, srcRank, srcShape) =>
    (coeffGrid srcRank iterShape.size).all fun cs => (biasGrid srcRank).all fun bs =>
      let f := readOf cs bs srcShape
      buildFactorTable iterShape f == oFactor iterShape f

/-- The scatter oracle: the first source coordinate (row-major) whose image leaves the destination fails,
carrying `(destination coordinate, source coordinate)`; otherwise the flat offsets in order. -/
def oScatter (outShape destShape : Array Nat) (cs : Array (Array Int)) (bs : Array Int) :
    Except (List Int × List Int) (Array Nat) :=
  (oCoords outShape.toList).foldl
    (fun (acc : Except (List Int × List Int) (Array Nat)) sc =>
      match acc with
      | .error e => .error e
      | .ok idxs =>
          let sc' := sc.map Int.ofNat
          let dc := oImage { coeffs := cs, bias := bs } sc'
          if oInRange destShape.toList dc then .ok (idxs.push (oFlat destShape.toList dc))
          else .error (dc, sc'))
    (.ok #[])

def scatterShown : Except (List Int × List Int) (Array Nat) → Sum (List Int × List Int) (Array Nat)
  | .ok a => .inr a
  | .error e => .inl e

#guard
  let cases : List (Array Nat × Nat × Array Nat) :=
    [(#[3], 1, #[6]), (#[3], 1, #[2]), (#[2, 2], 1, #[5]), (#[2, 3], 2, #[4, 3]), (#[3], 2, #[3, 3])]
  cases.all fun (outShape, destRank, destShape) =>
    (coeffGrid destRank outShape.size).all fun cs => (biasGrid destRank).all fun bs =>
      let s : ScatterPlan :=
        { compute := { (default : AssignPlan) with outputShape := outShape }
        , destShape, outCoeffs := cs, outBias := bs }
      scatterShown (scatterPlacementIndices s) == scatterShown (oScatter outShape destShape cs bs)

/-- The scan-write oracle: per context, the slice's coordinates in order; an out-of-range one fails with
that coordinate; otherwise the smallest flat offset occurring twice in one slice is a collision. -/
def oScanWrite (stateShape outShape : List Nat) (w : AffineMap) (ctxs : List (List Int)) :
    Except ScanWriteIndexError (Array Nat) :=
  ctxs.foldl
    (fun (acc : Except ScanWriteIndexError (Array Nat)) ctx =>
      match acc with
      | .error e => .error e
      | .ok idxs =>
          let coords := (oCoords outShape).map fun oc => oImage w (ctx ++ oc.map Int.ofNat)
          match coords.find? (fun c => !oInRange stateShape c) with
          | some bad => .error (.outOfRange bad)
          | none =>
              let flats := coords.map (oFlat stateShape)
              match (flats.filter fun v => flats.count v ≥ 2).min? with
              | some dup => .error (.collision dup)
              | none => .ok (idxs ++ flats.toArray))
    (.ok #[])

def scanShown : Except ScanWriteIndexError (Array Nat) → Sum ScanWriteIndexError (Array Nat)
  | .ok a => .inr a
  | .error e => .inl e

#guard
  let ctxs : List (List Int) := [[0], [1], [2]]
  let cases : List (List Nat × List Nat × Nat) :=
    [([3], [2], 1), ([3], [], 1), ([2, 3], [2], 2), ([4], [2], 1)]
  cases.all fun (stateShape, outShape, stateRank) =>
    (coeffGrid stateRank (1 + outShape.length)).all fun cs => (biasGrid stateRank).all fun bs =>
      let w := writeOf cs bs
      scanShown (scanWriteIndices stateShape outShape w ctxs) ==
        scanShown (oScanWrite stateShape outShape w.map ctxs)

end LeanNCD.Eval.Plan.TablesTest
