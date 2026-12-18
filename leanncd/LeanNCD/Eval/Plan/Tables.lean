import LeanNCD.Eval.Plan.Coordinates
import LeanNCD.Eval.Plan.RawStep

/-!
# Target-neutral static coordinate tables

The tables a static renderer precomputes from a plan's own affine geometry: one factor's gather
table, an Iverson factor's include table, a scatter's placement table, a scan write's index table,
and the einsum subscript alphabet. Each composes ONLY the shared row-major primitives of
`Coordinates.lean` (`allCoords`, `applyAffine`, `inBoundsPerDim`, `flatIndex`, `evalPosBool`), in
the same order and with the same bounds-test-before-flatten discipline as the dense workers, so a
renderer and the workers cannot drift apart.

Nothing here names a target. The failures are plain data (`Option`, a coordinate pair,
`ScanWriteIndexError`); a renderer adds its own locator (`jax_emit/EvalPlanCodegen.lean` maps them
into `JaxCodegenError`), and the evidence validator in `Executable.lean` recomputes a candidate's
table from the same functions instead of keeping a copy.
-/

namespace LeanNCD.Eval.Plan

/-- Whether one `AffineMap` row is a pure single-`1` projection, and onto which iteration position.
    `none` covers every non-projection shape at once (a zero row, a non-unit coefficient, or more
    than one nonzero entry). -/
def rowProjectionTarget (row : Array Int) : Option Nat :=
  let nonzero := (List.range row.size).zip row.toList |>.filter (fun (_, c) => c != 0)
  match nonzero with
  | [(p, 1)] => some p
  | _ => none

/-- The einsum subscript alphabet: labels are assigned to iteration positions `0, 1, …` in order, one
    term at a time (each term restarts from `a`). -/
def einsumLabels : Array Char := "abcdefghijklmnopqrstuvwxyz".toList.toArray

/-- How many distinct subscript labels one einsum term may use: the size of `einsumLabels`. -/
def einsumLabelLimit : Nat := einsumLabels.size

/-- For one factor and its term's iteration basis, enumerate the basis in Dense row-major order
    (`allCoords`) and precompute, per iteration coordinate:

    * a safe in-range flat source index (`flatIndex`) when EVERY source dimension is in range
      (`inBoundsPerDim`), or the placeholder `0` otherwise; and
    * a parallel validity mask, `true` exactly when the entry is in range.

    Composes only the shared coordinate primitives, byte-for-byte the pullback
    `Dense.gatherFactorWith` computes — the per-dimension bounds test happens BEFORE flattening, so
    a distinct invalid coordinate can never alias a valid flat address (proposal §8.3). The runtime
    gathers only through safe indices and re-zeros via the mask, so it never depends on JAX's own
    out-of-bounds gather (which may clamp rather than zero-pad). -/
def buildFactorTable (iterationShape : Array Nat) (f : ReadPlan) : Array Nat × Array Bool :=
  (allCoords iterationShape.toList).foldl
    (fun (acc : Array Nat × Array Bool) iter =>
      let (idxs, masks) := acc
      let src := applyAffine f.map iter
      let shape := f.sourceShape.toList
      if inBoundsPerDim shape src then
        (idxs.push (flatIndex shape (src.map Int.toNat)), masks.push true)
      else
        (idxs.push 0, masks.push false))
    (#[], #[])

/-- One Iverson factor's static include table: for every coordinate of its term's FULL iteration basis
    (`allCoords` over `iterationShape`, in the term's own positional order — for a compiled plan the
    compiler builds that basis as context, then output, then reduction positions, but
    `positionsPartition` lets a hand-built raw plan use any permutation; exactly the order and length
    of every sibling `buildFactorTable` table, so a step block's table is stacked step-major like
    theirs), `1` where the predicate holds and `0` where it does not, decided by the dense worker's
    own evaluator (`evalPosBool`, the very call `Dense`'s Iverson arm makes). The evaluator's only
    error (`predicateWidthMismatch`) is unreachable for a checked plan; it yields `none` rather than
    a guessed entry. -/
def iversonIncludeEntries (iterationShape : Array Nat) (b : PosBoolExpr) : Option (Array Nat) := do
  let mut out : Array Nat := #[]
  for iter in allCoords iterationShape.toList do
    match evalPosBool iter b with
    | .ok true => out := out.push 1
    | .ok false => out := out.push 0
    | .error _ => none
  return out

/-- A scatter's static placement table: for every SOURCE coordinate, in the dense worker's own order
    (`allCoords s.compute.outputShape`, row-major), the flat offset of its destination cell. Composed
    from the very primitives `runDenseScatterWith` composes — `applyAffine` over the placement map,
    `inBoundsPerDim` BEFORE `flatIndex` (a flat-offset test can alias distinct invalid coordinates,
    proposal §8.3). An out-of-range placement is unreachable for a checked plan (`checkScatter`'s
    `scatterRangeViolation`); here it fails with the offending `(destination coordinate, source
    coordinate)` rather than emit an index the runtime would silently clamp or alias. Takes the raw
    `ScatterPlan` so the backstop is testable on a hand-built out-of-range plan. -/
def scatterPlacementIndices (s : ScatterPlan) : Except (List Int × List Int) (Array Nat) := do
  let destShape := s.destShape.toList
  let placement : AffineMap := { coeffs := s.outCoeffs, bias := s.outBias }
  let mut idxs : Array Nat := #[]
  for sc in allCoords s.compute.outputShape.toList do
    let dc := applyAffine placement sc
    unless inBoundsPerDim destShape dc do
      throw (dc, sc)
    idxs := idxs.push (flatIndex destShape (dc.map Int.toNat))
  return idxs

/-- Why a scan write has no static index table. -/
inductive ScanWriteIndexError
  /-- A write lands outside the complete state; carries the offending state coordinate. -/
  | outOfRange (coord : List Int)
  /-- Two cells of ONE step's (or the base write's) slice share a flat offset; carries it. -/
  | collision (flat : Nat)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- A scan write's static placement table: for every context coordinate in `ctxs` (in the order given:
    `[[]]` for a base write, every step context in rank order for a step write), then every
    coordinate `oc` of the write's block output tensor (`outShape`, `allCoords` order), the flat offset
    in the complete state (`stateShape`) of `applyAffine w.map (ctx ++ oc)` — the very composition
    `commitWrite` (`Plan/Scan.lean`) performs, `inBoundsPerDim` BEFORE `flatIndex` (a flat-offset test
    can alias distinct invalid coordinates, proposal §8.3). An out-of-range placement is unreachable
    for a `CheckedScanPlan` (`checkWrites`' extent and range checks); here it fails as `outOfRange`
    rather than emit an index the runtime would silently clamp or alias. One step's (or the base
    write's) slice must also be injective — a scatter with duplicate indices is unspecified on a
    parallel target — so a repeated offset inside one slice fails as `collision`; duplicates ACROSS
    steps are different carries and are fine. Takes the raw `StateWriteMap` so the backstop is
    testable on a hand-built out-of-range write. -/
def scanWriteIndices (stateShape outShape : List Nat) (w : StateWriteMap)
    (ctxs : List (List Int)) : Except ScanWriteIndexError (Array Nat) := do
  let mut idxs : Array Nat := #[]
  for ctx in ctxs do
    let mut slice : Array Nat := #[]
    for oc in allCoords outShape do
      let coord := applyAffine w.map (ctx ++ oc)
      unless inBoundsPerDim stateShape coord do
        throw (.outOfRange coord)
      slice := slice.push (flatIndex stateShape (coord.map Int.toNat))
    let sorted := slice.qsort (· < ·)
    for i in [1 : sorted.size] do
      if sorted[i]! == sorted[i - 1]! then
        throw (.collision sorted[i]!)
    idxs := idxs ++ slice
  return idxs

end LeanNCD.Eval.Plan
