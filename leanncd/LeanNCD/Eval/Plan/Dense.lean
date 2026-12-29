import LeanNCD.Eval.Tensor
import LeanNCD.Eval.Plan.Check
import LeanNCD.Eval.Plan.Carrier
import LeanNCD.Eval.Plan.Coordinates

/-!
# Wave C Dense interpretation of one checked operation (C2)

The pullback-product-pushforward semantics of proposal §8, over positional `DenseTensor` storage.
Independent of the legacy evaluator by construction — this module imports neither `Gather` nor
`Contract`, builds no `HashMap UID Int`, and knows no source names — so the two implementations can
serve as each other's oracle in C4's differential matrix. Row-major coordinate enumeration, affine
application, flattening, and the per-dimension bounds predicate live in `Coordinates.lean`.
-/

namespace LeanNCD.Eval.Plan
open LeanNCD.Eval

/-! ## The shared traversal (f32 slice, Task 3; D7)

Everything ABOVE the scalar level is carrier-independent integer/Boolean work and is SHARED verbatim
from `Coordinates.lean`: row-major coordinate enumeration (`allCoords`), affine application
(`applyAffine`), flattening (`flatIndex`), the per-dimension bounds predicate (`inBoundsPerDim`), and
the positional predicate evaluator (`evalPosBool`). Everything AT the scalar level is the `Carrier α`
class (`Carrier.lean`); the doors below take CHECKED evidence and guard its storage kind against
`Carrier.kind α` first, so there is no unchecked public door pairing an arbitrary plan with a carrier.
-/

/-- Gather one factor. Every source dimension is range-tested BEFORE flattening (`inBoundsPerDim`,
    `Coordinates.lean`): testing the flat offset instead can alias distinct invalid coordinates onto
    a valid address (proposal §8.3). A `unary` function is applied to the gathered value AFTER the
    out-of-bounds pad in a real or Boolean statement (so an out-of-bounds read contributes `f(0.0)`,
    matching the reference `gather`), but NOT in a tropical statement (`tropical`, the algebra's
    `factorOp = .add`): there the out-of-bounds factor is `pad` (0_K) itself, `f` is not applied, and
    `f(0)` can never win the reduction. A unary function can fail loud on a domain violation (`log`/`sqrt`/`recip`) in EITHER carrier —
    binary64 via `unaryDomain`, binary32 via `unaryDomain32` — since both `Carrier`
    instances supply a real `applyUnary` today; there is no current carrier that takes a "no unary
    implementation" branch.

    A BARE read is padded with `pad`, the statement's 0_K (its algebra's decoded `reduceId`: real
    0, bool false, max-plus -inf, min-plus +inf), so a padded cell is the identity of the reduction
    it flows into and never beats a valid cell. A `unary` read in a real or Boolean statement is
    padded with the carrier's real zero (`ops.zero`) instead, because the primitive takes real
    input (`pad` is that zero there anyway); in a tropical statement it is `pad` too, unapplied.
    A missing slot cannot occur
    past `validateStore` (it is `missingSlot` there); the branch pads like an out-of-bounds read.

    A read with `boolToTropical` set casts an IN-BOUNDS gathered value (S3b design §3): stored true
    -> `one` (the algebra's decoded `factorId`, 1_K), stored false -> `pad` (its `reduceId`, 0_K).
    The out-of-bounds/missing-slot pad is already 0_K and is not cast.

    A read with `realToBool` set (S3b-ii D1) casts the same way: an in-bounds value that
    `ops.isTrue` (nonzero, NaN included) reads as `one`, else `pad` (the bool algebra's 1 / 0). Both
    carriers share this path (f32 tests the stored bits through its own `isTrue`). -/
private def gatherFactorWith {α : Type} [ops : Carrier α] (tropical : Bool) (pad one : α)
    (store : Array (DenseTensorOf α)) (f : ReadPlan) (iter : List Int) :
    Except PositionalInputError α :=
  -- `none` is an out-of-bounds (or missing-slot) read, `some v` the stored value (after any cast).
  let cell : Option α :=
    match store[f.sourceSlot]? with
    | none => none
    | some t =>
        let src := applyAffine f.map iter
        let shape := f.sourceShape.toList
        if inBoundsPerDim shape src then
          (t.data[flatIndex shape (src.map Int.toNat)]?).map (fun v =>
            if f.boolToTropical || f.realToBool then (if ops.isTrue v then one else pad) else v)
        else none
  match f.unary, cell with
  | none, _ => .ok (cell.getD pad)
  | some op, some v => ops.applyUnary op v f.sourceSlot
  | some op, none => if tropical then .ok pad else ops.applyUnary op ops.zero f.sourceSlot

/-- The ONE left-associated scalar fold behind all three of architecture doc §2.2's fold equations —
    a term's factor product, a term's reduction over its contracted coordinates, and the combination
    of completed terms. The three differ ONLY in which operation/identity pair the checked algebra
    supplies and in which list they consume, so they are three CALL SITES (in `termProduct` and
    `denseValueAtWith`, each named at its use) rather than three identical functions.

    `op` and `seed` are pre-selected and pre-decoded by the caller, which is why this is total while
    the carrier seam is fallible: selection can fail, application cannot. Left-associated in the given
    order is the whole semantic content — floating-point addition and multiplication are not
    associative, and the fixtures pin the declared order at every one of the three sites. -/
private def foldScalars {α : Type} (op : α → α → α) (seed : α) (xs : List α) : α :=
  xs.foldl op seed

example {α : Type} (op : α → α → α) (seed : α) : foldScalars op seed [] = seed := rfl

example {α : Type} (op : α → α → α) (seed : α) (xs : List α) (x : α) :
    foldScalars op seed (xs ++ [x]) = op (foldScalars op seed xs) x := by
  simp [foldScalars, List.foldl_append]

/-- ONE term's value at one iteration point, from its evaluated factors in stored order; `none` is a
    factor that annihilates the term, which only a false `.iverson` factor yields. Any such factor
    selects `reduceId` whatever the other factors hold (`inf`, NaN); otherwise this is the factor fold
    from `factorId`. Guardness comes from the `none`, never from comparing a value with an identity.

    The reference evaluator's `gatherProduct` (`Eval/Gather.lean`) and the JAX runtime's `_run_term`
    (`jax_emit/evalplan_affine_runtime.py`) implement the same rule. It is deliberately not shared with
    `gatherProduct`: plan and reference are independent oracles for each other. -/
private def termProduct {α : Type} (factorOp : α → α → α) (factorId reduceId : α)
    (factors : List (Option α)) : α :=
  match factors.mapM id with
  | some vals => foldScalars factorOp factorId vals
  | none => reduceId

/-- Validate the positional store against the shapes `checkAssign` already validated. Runtime
    values are a separate trust boundary from plan structure, so this is a value check, not a
    re-validation of the plan.

    Takes a raw `AssignPlan`, matching `validateContext` beside it: both read plan FIELDS only and
    neither consults the checked wrapper, so the `Checked` guarantee belongs at the public API
    boundary, not on a private helper. `runDenseScatter` validates a scatter's compute half — a raw
    `AssignPlan` reached through `CheckedScatterPlan`, which deliberately stores no
    `CheckedAssignPlan` for it — through this same function rather than a second copy. -/
private def validateStore {α : Type} (a : AssignPlan) (store : Array (DenseTensorOf α)) :
    Except PositionalInputError Unit := do
  for t in a.terms do
    for (_, f) in t.readFactorsIndexed do
      match store[f.sourceSlot]? with
      | none => throw (.missingSlot f.sourceSlot store.size)
      | some d => checkTensorFits f.sourceSlot f.sourceShape d.shape d.data.size

/-- Validate a runtime context coordinate against the checked context shape: same rank, and every
    component in range. A separate check from `checkAssign`'s structural work — `ctx` is a runtime
    value supplied per call, not plan data (proposal §7.1). -/
private def validateContext (a : AssignPlan) (ctx : List Int) : Except PositionalInputError Unit :=
  let inRange := (ctx.zip a.contextShape.toList).all (fun (v, d) => 0 ≤ v && v < (d : Int))
  if ctx.length == a.contextShape.size && inRange then pure ()
  else throw (.contextShapeMismatch a.contextShape ctx)

/-- ONE output coordinate's value under a raw `AssignPlan`, at a fixed context coordinate, over ANY
    carrier's scalar runtime. Fold order is source-declared and preserved exactly: factors first,
    then that term's reduction coordinates, then completed terms in term-array order — matching
    architecture doc §2.2's three fold equations one-for-one (the factor fold is `termProduct`, which
    a false guard replaces by `reduceId` at that reduction coordinate). The inner reduction fold and
    the outer term fold are NOT flattened — `Y[i] := A[i] + P[i,j]` must add `A[i]` once, not once per
    `j` (proposal §8.2). `ctx` is bound at every term's `contextPos` positions and held fixed here — it
    does not get enumerated like `outputPos`/`reductionPos` do.

    The four scalar facts the algebra names — both operations and both identities — are selected and
    decoded ONCE, at the top, before any coordinate is enumerated. That is where the carrier seam's
    fallibility is discharged, which is what lets the three folds themselves be total.

    Carrier-generic but NOT public, and no public entry exposes it: every door below takes CHECKED
    evidence and guards its recorded storage kind against `Carrier.kind α` before reaching here. A
    raw-`AssignPlan` entry over a chosen carrier would be exactly the unguarded door the guards
    exist to prevent.

    Takes a raw `AssignPlan` and not a `CheckedAssignPlan` for the reason `validateStore` above does:
    the body reads plan fields only, so the checked wrapper's guarantee lives at the public API
    boundary rather than on this helper, and every caller is already past that boundary.
    `runDenseAssignAt`/`runDenseAssignAt32` enumerate `outputShape` and map this over it (the
    output-driven case); `runDenseScatter` enumerates the same array as its SOURCE domain and places
    each value through a separate map, reaching the compute half through `CheckedScatterPlan`, which
    deliberately stores no `CheckedAssignPlan` for it. Shared rather than duplicated so no two
    workers — and now no two CARRIERS — can drift in fold order, zero-pad behavior, or predicate
    handling. -/
private def denseValueAtWith {α : Type} [ops : Carrier α] (a : AssignPlan) (ctx : List Int)
    (store : Array (DenseTensorOf α)) (oc : List Int) : Except PositionalInputError α := do
  let alg := a.algebra
  let factorOp ← ops.binOp alg.factorOp
  let reduceOp ← ops.binOp alg.reduceOp
  let factorId ← ops.decodeConst alg.factorId
  let reduceId ← ops.decodeConst alg.reduceId
  let termAccs ← a.terms.toList.mapM (fun t => do
    let redShape := t.reductionPos.toList.filterMap (fun p => t.iterationShape[p]?)
    let prods ← (allCoords redShape).mapM (fun rc => do
      let iter : Array Int := Id.run do
        let mut iter : Array Int := Array.replicate t.iterationShape.size 0
        for (p, v) in t.contextPos.toList.zip ctx do iter := iter.set! p v
        for (p, v) in t.outputPos.toList.zip oc do iter := iter.set! p v
        for (p, v) in t.reductionPos.toList.zip rc do iter := iter.set! p v
        return iter
      let factorVals ← t.factors.toList.mapM (fun f => match f with
        | .read r =>
            (gatherFactorWith (alg.factorOp == .add) reduceId factorId store r iter.toList).map some
        | .iverson b =>
            (evalPosBool iter.toList b
              |>.mapError (fun e => match e with
                | .affineWidthMismatch exp act => PositionalInputError.predicateWidthMismatch exp act)).map
              (fun v => if v then some factorId else none))
      -- §2.2 fold 1: this term's FACTORS (`termProduct`), every one already evaluated above.
      return termProduct factorOp factorId reduceId factorVals)
    -- §2.2 fold 2: this term's REDUCTION coordinates, left to right in row-major order, seeded with
    -- `reduceId`. Each value is that coordinate's factor product, not a raw factor value.
    return foldScalars reduceOp reduceId prods)
  -- §2.2 fold 3: the completed TERMS, left to right in term-array order. Uses `reduceOp`/`reduceId`
  -- again, not a coincidence: `ContractionAlgebra`'s own doc comment (`Types.lean`) states that term
  -- combination and reduction intentionally share one op/identity pair, mirroring the reference
  -- evaluator's `Combine.combine`/`unit0`.
  return foldScalars reduceOp reduceId termAccs

/-- Execute one checked operation at a fixed context coordinate over carrier `α`: `denseValueAtWith`
    at every output coordinate, in row-major order, into a tensor of the plan's own `outputShape`.

    **The storage-kind guard is first, before the context and store checks.** This is the deepest
    public assignment door, and it is where evidence checked for the OTHER precision must stop:
    executing binary32 evidence over `Float` (or binary64 over `Float32`) would answer one
    precision's question in the other with no diagnostic anywhere — silently losing 29 bits of
    significand in the second direction. Guarding `runDenseAssignOf` alone would be insufficient —
    that is a wrapper, and `runDenseBlockOf` (`Block.lean`) calls THIS entry directly. -/
def runDenseAssignAtOf {α : Type} [ops : Carrier α] (c : CheckedAssignPlan) (ctx : List Int)
    (store : Array (DenseTensorOf α)) : Except PositionalInputError (DenseTensorOf α) := do
  unless c.storageKind == ops.kind do
    throw (.storageKindMismatch ops.kind c.storageKind)
  validateContext c.plan ctx
  validateStore c.plan store
  let a := c.plan
  let out ← (allCoords a.outputShape.toList).mapM (denseValueAtWith a ctx store)
  return { shape := a.outputShape.toList, data := out.toArray }

/-- The empty-context wrapper every scan-free call site uses; inherits the guard above. -/
def runDenseAssignOf {α : Type} [Carrier α] (c : CheckedAssignPlan)
    (store : Array (DenseTensorOf α)) : Except PositionalInputError (DenseTensorOf α) :=
  runDenseAssignAtOf c [] store

/-- The binary64 door: `runDenseAssignAtOf` over `Float`. -/
def runDenseAssignAt (c : CheckedAssignPlan) (ctx : List Int) (store : Array DenseTensor) :
    Except PositionalInputError DenseTensor :=
  runDenseAssignAtOf c ctx store

/-- The binary64 empty-context door. -/
def runDenseAssign (c : CheckedAssignPlan) (store : Array DenseTensor) :
    Except PositionalInputError DenseTensor :=
  runDenseAssignOf c store

/-- The binary32 door: `runDenseAssignAtOf` over `Float32`, native throughout. -/
def runDenseAssignAt32 (c : CheckedAssignPlan) (ctx : List Int) (store : Array DenseTensor32) :
    Except PositionalInputError DenseTensor32 :=
  runDenseAssignAtOf c ctx store

/-- The binary32 empty-context door. -/
def runDenseAssign32 (c : CheckedAssignPlan) (store : Array DenseTensor32) :
    Except PositionalInputError DenseTensor32 :=
  runDenseAssignOf c store

/-! ## The dense scatter worker (S-A Task 4)

`runDensePlan`'s `.scatter` arm (`EvalPlan.lean`) calls `runDenseScatter` and writes its result to
`c.plan.compute.destinationSlot` — the scatter's only destination slot (S-A Task 2 wired this). It
reaches this worker with a `CheckedScatterPlan`, never the compute half's `CheckedAssignPlan`, which
is the point of `CheckedScatterPlan` storing no such evidence. A scatter step is still unreachable
from source syntax; that is Task 5.
-/

/-- Execute one checked scatter over a positional store. SOURCE-driven, which is the whole structural
    difference from `runDenseAssignAt`: that worker enumerates its DESTINATION and pulls one value per
    destination cell, while this one enumerates `compute.outputShape` — the source iteration domain —
    evaluates the compute half there through the shared `denseValueAtWith`, and PUSHES the value to
    `outCoeffs · sourceCoordinate + outBias`. Unwritten destination cells keep `compute.algebra.reduceId`.

    Reproduces `Eval/Scatter.lean`'s `evalScatter` equation for equation **for the real sum-product
    algebra**, because differential parity against that evaluator is this feature's correctness gate
    (plan §2.1) — including the two places where matching it means NOT improving it:

    * **An out-of-range destination coordinate is an ERROR (B6), rejected statically.** The reference
      raises `EvalError.scatterWriteOutOfRange` and `checkScatter` rejects the plan
      (`PlanError.scatterWriteOutOfRange`), so a checked plan never places a write outside
      `[0, destShape)`; the `inBoundsPerDim` test here (`Coordinates.lean`) is the unreachable
      backstop and fails loud with `PositionalInputError.scatterPlacementOutOfRange` rather than
      skipping. It runs BEFORE `flatIndex`: a flat-offset test can alias distinct invalid
      coordinates onto a valid address (proposal §8.3), and `Int.toNat` on the destination
      coordinate is never lossy because every component is already known non-negative.
    * **The `.toNat` extent degeneracies are rejections, not empty destinations.** A zero or
      negative placement coefficient makes `LHSSlot.outExtent` clamp that dimension's extent to
      `0`, and with a non-empty source box every write is then out of range — `checkScatter`
      rejects it, as the reference does. Only an EMPTY source box reaches this worker with such a
      slot, and it writes nothing.

    **A tropical-algebra scatter's unwritten cells hold `∓∞`** (`reduceId` of `admittedAlgebraMax`/
    `Min`), not `0.0`: filling with `0.0` under max-plus would let a spurious zero win the
    reduction over an all-negative cell. Since S3b the reference `evalScatter` starts from the same
    `∓∞` (its `Combine.unit0`) and folds colliding writes with the same `max`/`min` (its
    `Combine.combine`), so a top-level tropical scatter from source, a direct `evalScatter` call
    (including a contracted source axis, e.g. `maxreduce(X[i,j])`) and a raw plan agree, empty
    fibres included.

    **Collisions are folded, not rejected (S3a).** Every in-range write is combined into its cell
    with the destination algebra's `reduceOp`, starting from `reduceId` (0_K): `+`/`0` for the real
    algebras (binary32 rides this same worker over its `Carrier`), `max`/`false` for a Boolean one,
    `max`/`min` from `∓∞` for a tropical one. The empty fibre is therefore `reduceId` and a
    collision is a sum; `ScatterPlan` carries no fill or collision-policy field, so `reduceId` and
    `reduceOp` come from `compute.algebra` alone.

    `ctx` is the enclosing context coordinate: `[]` for a top-level scatter (`runDenseScatter`), the
    scan step coordinate for an in-block scratch scatter (`runDenseBlockOf`). The placement map's
    domain is the SOURCE iteration coordinate only; `ctx` binds the compute half's context positions
    and is never placed. The destination is rebuilt from `reduceId` on every call.

    **The storage-kind guard is first**, before the context and store checks: evidence checked for
    the other precision executed here would answer that precision's question in this one with no
    diagnostic anywhere. -/
def runDenseScatterAtOf {α : Type} [ops : Carrier α] (c : CheckedScatterPlan)
    (ctx : List Int) (store : Array (DenseTensorOf α)) :
    Except PositionalInputError (DenseTensorOf α) := do
  unless c.storageKind == ops.kind do
    throw (.storageKindMismatch ops.kind c.storageKind)
  let s := c.plan
  let a := s.compute
  -- Validated rather than assumed: `checkScatter` deliberately does not check
  -- `compute.contextShape` (the caller's `contextCheck` owns that), so a mismatch must fail loud
  -- here instead of silently binding no context position.
  validateContext a ctx
  validateStore a store
  let destShape := s.destShape.toList
  -- The placement map's fields already ARE `AffineMap`'s, row per destination dimension and width per
  -- source position, so `applyAffine` applies as-is — no second affine evaluator.
  let placement : AffineMap := { coeffs := s.outCoeffs, bias := s.outBias }
  let reduceId ← ops.decodeConst a.algebra.reduceId
  let reduceOp ← ops.binOp a.algebra.reduceOp
  let mut data : Array α := Array.replicate (destShape.foldl (· * ·) 1) reduceId
  for sc in allCoords a.outputShape.toList do
    let val ← denseValueAtWith a ctx store sc
    let dc := applyAffine placement sc
    unless inBoundsPerDim destShape dc do
      throw (.scatterPlacementOutOfRange dc sc)
    let fi := flatIndex destShape (dc.map Int.toNat)
    data := data.set! fi (reduceOp (data.getD fi reduceId) val)
  return { shape := destShape, data := data }

/-- A top-level scatter: `runDenseScatterAtOf` at the empty context, the coordinate
    `runDenseAssignOf` supplies. -/
def runDenseScatterOf {α : Type} [Carrier α] (c : CheckedScatterPlan)
    (store : Array (DenseTensorOf α)) : Except PositionalInputError (DenseTensorOf α) :=
  runDenseScatterAtOf c [] store

/-- The binary64 doors, `Float` — the guard is the one in `runDenseScatterAtOf`. -/
def runDenseScatterAt (c : CheckedScatterPlan) (ctx : List Int) (store : Array DenseTensor) :
    Except PositionalInputError DenseTensor :=
  runDenseScatterAtOf c ctx store

def runDenseScatter (c : CheckedScatterPlan) (store : Array DenseTensor) :
    Except PositionalInputError DenseTensor :=
  runDenseScatterOf c store

/-- The binary32 doors, `Float32`, native throughout. -/
def runDenseScatterAt32 (c : CheckedScatterPlan) (ctx : List Int) (store : Array DenseTensor32) :
    Except PositionalInputError DenseTensor32 :=
  runDenseScatterAtOf c ctx store

def runDenseScatter32 (c : CheckedScatterPlan) (store : Array DenseTensor32) :
    Except PositionalInputError DenseTensor32 :=
  runDenseScatterOf c store

-- `runDensePlan` used to live here (C3), but now that a checked outer graph can contain a `.scan`
-- node (whose worker is `runDenseScan`, `Scan.lean`), it relocated to `EvalPlan.lean` — the only
-- module that can see both this file's `runDenseAssign` and `Scan.lean`'s `runDenseScan` without a
-- circular import. See `EvalPlan.lean`.

end LeanNCD.Eval.Plan
