-- leanncd/LeanNCD/Eval/Plan/Scan.lean (part 1 of several in this plan)
import LeanNCD.Eval.Plan.Block

namespace LeanNCD.Eval.Plan

/-- One recognized shape for a write-map row: pinned to a literal, an order-preserving projection
    of the block's own output slice, a positive affine placement of one output position, or bound to
    `context[p] + 1` (step writes only). Anything else is an unrecognized affine geometry and must
    be rejected.

    **Every consumer matches exhaustively over its constructors — on purpose.** Adding a
    constructor here is meant to be a compile error at each site that would otherwise silently
    exempt the new kind. **Nine such sites, seven of them production:** six in this file
    (`baseWriteRowsOk`'s dimension-class clause, `outputPosOfRow`, `stepWriteRowsOk`'s
    non-advancing clause, `outputRowExtentsAgree`, `pinnedLiteralsInRange`, `writesCollide`), one in `Compile.lean` (its
    base-write placement loop), and two in the test suite — the two matches inside `ScanTest.lean`'s
    frozen `stepWriteRowsOkNoClause1` oracle. They do not all appear in one build: this file's six
    are reported together, and the `Compile.lean` and `ScanTest.lean` ones surface only once those
    six are discharged, since a module that fails to compile blocks its dependents. That tripwire is
    what the write-geometry surface's history of "says which rows MUST be a kind, never which rows
    MAY NOT" cost. Do not restore a `| _ =>` arm at any of them. What the tripwire buys is a
    DECISION at each value check, not a constraint on it: discharging all nine with
    `| some (.strided ..) => true`, mirroring the neighbouring arms, compiles clean and re-creates
    the very defect. Two sites in this file are NOT covered by that tripwire and never can be:
    `classifyWriteRow` *produces* the kinds (its catch-all is over the nonzero-coefficient list,
    not over `WriteRowKind`), and `causalAdvancingRow` classifies read rows and never mentions this
    type — a new kind must be admitted in `classifyWriteRow` deliberately, since nothing will
    remind you.

    The boundary rule is the one place the surface decides by EQUALITY rather than by matching:
    `baseWriteTouchesBoundary` compares a row against `some (.pinned 0)`. No exhaustiveness
    obligation attaches to a comparison, so a new kind is simply unequal and the write is rejected
    — safe by default, but no compiler will point at this site. -/
inductive WriteRowKind
  | pinned    (lit : Int)
  | free      (outputPos : Nat)
  | advancing (contextPos : Nat)
  | strided   (outputPos : Nat) (scale offset : Int)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Classify one complete-state dimension's write row. `contextWidth` is `0` for a base write and
    `advancingDims.size` for a step write — the same `AffineMap` shape serves both, distinguished
    only by how many leading domain positions are scan-context rather than output-slice. -/
def classifyWriteRow (contextWidth : Nat) (coeffRow : Array Int) (bias : Int) : Option WriteRowKind :=
  let nz := coeffRow.toList.zipIdx.filter (fun (c, _) => c != 0)
  match nz with
  | [] => some (.pinned bias)
  | [(c, p)] =>
      if c == 1 && p < contextWidth && bias == 1 then some (.advancing p)
      else if c == 1 && p ≥ contextWidth && bias == 0 then some (.free (p - contextWidth))
      else if p ≥ contextWidth && c > 0 && bias ≥ 0 then
        some (.strided (p - contextWidth) c bias)
      else none
  | _ :: _ :: _ => none

/-- Row classifications for one write against one state, given the complete state's rank and the
    write's declared context width (`0` for base, `advancingDims.size` for step). -/
def writeRowKinds (stateRank contextWidth : Nat) (w : StateWriteMap) : Array (Option WriteRowKind) :=
  (Array.range stateRank).map (fun d =>
    classifyWriteRow contextWidth (w.map.coeffs.getD d #[]) (w.map.bias.getD d 0))

/-- The block-output position carried by an output-bearing row kind. -/
def outputPosOfRow : Option WriteRowKind → Option Nat
  | some (.free p) | some (.strided p ..) => some p
  | some (.pinned _) | some (.advancing _) | none => none

/-- A base write touches the scan boundary when an advancing state dimension is pinned to zero. -/
def baseWriteTouchesBoundary (advancingDims : Array Nat)
    (rows : Array (Option WriteRowKind)) : Bool :=
  advancingDims.any (fun d => rows.getD d none == some (.pinned 0))

/-- A base write's rows must all be recognized, every row must have a base-admitted dimension class,
    its free/strided positions must cover `0 .. outputShape)` in increasing order, and it must touch
    the lower boundary. Strided placement is forbidden on an advancing state dimension. -/
def baseWriteRowsOk (advancingDims : Array Nat) (outputShapeSize : Nat)
    (rows : Array (Option WriteRowKind)) : Bool :=
  rows.all Option.isSome &&
  rows.toList.zipIdx.all (fun (r, d) => match r with
    | some (.pinned _) | some (.free _) => true
    | some (.strided ..) => !advancingDims.contains d
    | some (.advancing _) => false
    | none => false) &&
  rows.toList.filterMap outputPosOfRow == List.range outputShapeSize &&
  baseWriteTouchesBoundary advancingDims rows

/-- A step write's rows: every advancing dimension must be `.advancing` at its own context position
    (dimension `advancingDims[i]` at context position `i`), every other dimension must be `.free` or
    `.strided` in increasing order onto the block's own output axes, and no row may be unrecognized.

    The third clause states the "must BE `.free`" half explicitly rather than leaving it implied by
    the fourth clause's positional cover. Without it the fourth clause's `filterMap` maps a
    non-`.free` row at a non-advancing dimension to `none` and DROPS it from the
    `List.range outputShapeSize` comparison entirely — so an `.advancing i` row sitting at a
    dimension that is not `advancingDims[i]` (indeed at no advancing dimension at all) was admitted,
    and was then invisible to both value checks downstream: `freeExtentsAgree` matches only `.free`
    and `pinnedLiteralsInRange` only `.pinned`. Such a row reached `commitWrite` completely
    unbounded — its coordinate is `ctx[i] + 1`, bounded only by the extent of a DIFFERENT dimension
    (`advancingSizeMismatch` relates `stateShape[advancingDims[i]]` to `historyExtents[i]` and says
    nothing about a dimension outside `advancingDims`). The final F4 review's repro, state `#[4,2]`
    with `advancingDims := #[0]` and dim 1 also `.advancing 0`, produced all three failure modes in
    one run: an in-range write by luck, a silent aliasing write into an unrelated cell, and an
    out-of-range `Array.set!` that panicked and dropped the write with no diagnostic. The same hole
    admitted a `.pinned` row at a non-advancing dimension too — memory-safe, since
    `pinnedLiteralsInRange` range-checks it, but still not the canonical rectangular all-axis `+1`
    geometry §5.1/§7.3 fix, and it leaves slices of the state silently unwritten. This is the fourth
    instance of one gap shape across F3/F4 (free extents, pinned literals, write-map rank, this):
    a geometry predicate that says which rows MUST be a given kind without saying which rows MAY
    NOT be. -/
def stepWriteRowsOk (advancingDims : Array Nat) (outputShapeSize : Nat)
    (rows : Array (Option WriteRowKind)) : Bool :=
  rows.all Option.isSome &&
  (advancingDims.toList.zipIdx.all (fun (d, i) => rows.getD d none == some (.advancing i))) &&
  (rows.toList.zipIdx.all (fun (r, d) => advancingDims.contains d ||
    (match r with
     | some (.free _) | some (.strided ..) => true
     | some (.pinned _) | some (.advancing _) | none => false))) &&
  ((rows.toList.zipIdx.filterMap (fun (r, d) =>
      if advancingDims.contains d then none else outputPosOfRow r))
    == List.range outputShapeSize)

/-- The state-dimension extent an output-bearing write row implies, over the write's output tensor
    shape: a free row takes its output axis's extent, a strided row delegates to `scatterDestExtent`;
    a pinned, advancing or unclassified row implies none. The ONE place this is decided: both
    `outputRowExtentsAgree` (the checker) and `firstExtentMismatch` (the source compiler's locator)
    read it. -/
def outputRowExtent (outputShape : Array Nat) : Option WriteRowKind → Option Nat
  | some (.free p) => some (outputShape.getD p 0)
  | some (.strided p scale offset) =>
      let row := (Array.range outputShape.size).map (fun q => if q == p then scale else 0)
      scatterDestExtent outputShape row offset
  | some (.pinned _) | some (.advancing _) | none => none

/-- Every output-bearing row must imply exactly its state dimension's extent. Free rows use the
    identity extent; strided rows delegate to `scatterDestExtent`, which in turn delegates to the
    global `LHSSlot.outExtent` contract. This runs only after geometry admission has proved the
    output positions form an ordered cover. -/
def outputRowExtentsAgree (stateShape : Array Nat) (outputShape : Array Nat)
    (rows : Array (Option WriteRowKind)) : Bool :=
  rows.toList.zipIdx.all (fun (r, d) => match r with
    | some (.free _) | some (.strided ..) => outputRowExtent outputShape r == some (stateShape.getD d 0)
    | some (.pinned _) | some (.advancing _) | none => true)

/-- The first dimension whose output-bearing row implies an extent different from the state's, as
    `(dimension, state extent, implied extent)`: the LOCATOR the source compiler reports
    (`inconsistentStateExtent`). A strided row whose extent is not computable has no implied extent
    here, though `outputRowExtentsAgree` still refuses it, so `(firstExtentMismatch …).isNone` is
    weaker than `outputRowExtentsAgree`; the checker uses the latter. -/
def firstExtentMismatch (stateShape : Array Nat) (outputShape : Array Nat)
    (rows : Array (Option WriteRowKind)) : Option (Nat × Nat × Nat) :=
  (rows.toList.zipIdx.filterMap (fun (r, d) =>
    match outputRowExtent outputShape r with
    | some actual => if stateShape.getD d 0 == actual then none else some (d, stateShape.getD d 0, actual)
    | none => none)).head?

/-- Every `.pinned` row's literal must be a valid in-range coordinate for its own state dimension —
    proposal §7.3's write-result signature agreement extended to pinned (not just free) positions.
    `.free`/`.advancing`/`.strided` rows are vacuously fine (their range is already bounded by the
    checked output/context shapes and exact extent equality elsewhere). Sibling of
    `outputRowExtentsAgree`, same failure class: geometry
    admission recognizes a row as `.pinned lit` without ever looking at `lit`'s VALUE, so
    `baseWriteRowsOk`'s "some advancing dimension is pinned to `0`" rule leaves every OTHER pinned
    literal — and any pinned literal on a non-advancing dimension — completely unconstrained. A base
    write like `dp[5, 0] := ONE` on a `[2,2]` state was accepted, and `runDenseScan` then either
    panicked in `Array.set!` or committed to the wrong cell.

    **Callable one row at a time — a contract this function owes its second caller.** `stateShape` is
    indexed by each row's own POSITION in `rows`, so a single-row call
    `pinnedLiteralsInRange #[extent] #[row]` is exactly this predicate's clause for the one dimension
    whose extent is `extent`. `Compile.lean`'s base-write placement loop relies on precisely that: it
    calls the rule per dimension so its rejection can still name the offending dimension, while the
    RULE stays here. Any change to how this function pairs a row with an extent (positionally, today)
    must preserve the one-row reading, or that caller silently range-checks against the wrong
    extent — a wrong verdict no value-comparing test at this predicate's own arity can see. -/
def pinnedLiteralsInRange (stateShape : Array Nat) (rows : Array (Option WriteRowKind)) : Bool :=
  rows.toList.zipIdx.all (fun (r, d) => match r with
    | some (.pinned lit) => 0 ≤ lit && lit.toNat < stateShape.getD d 0
    | some (.free _) | some (.advancing _) | some (.strided ..) | none => true)

/-- A plain statement's read of one dimension of a scan state is a PINNED literal outside the
    dimension's `[0, extent)`. `coeffs` and `bias` are that dimension's row of the read's
    `AffineMap` (an all-zero coefficient row is a pinned literal, `bias`); the range rule itself is
    `pinnedLiteralsInRange`'s, called on the one row. Free and shifted rows (some nonzero
    coefficient) are never flagged: they zero-pad out of range by design. -/
def statePinOutOfRange (coeffs : Array Int) (bias : Int) (extent : Nat) : Bool :=
  coeffs.all (· == 0) && !pinnedLiteralsInRange #[extent] #[some (.pinned bias)]

/-- Two writes' declared regions collide iff no dimension forces them apart. Different pinned
    literals separate a dimension. Two positive strided rows also separate it when their scales are
    equal and their offsets have different residues modulo that scale. Every other pairing remains
    conservatively colliding. -/
def writesCollide (rowsA rowsB : Array (Option WriteRowKind)) : Bool :=
  ¬ (List.range rowsA.size).any (fun d =>
      match rowsA.getD d none, rowsB.getD d none with
      | some (.pinned a), some (.pinned b) => a != b
      | some (.strided _ scaleA offsetA), some (.strided _ scaleB offsetB) =>
          scaleA > 0 && scaleA == scaleB && offsetA % scaleA != offsetB % scaleB
      | some (.pinned _), some (.free _)
      | some (.pinned _), some (.advancing _)
      | some (.pinned _), some (.strided ..)
      | some (.pinned _), none
      | some (.free _), _
      | some (.advancing _), _
      | some (.strided ..), _
      | none, _ => false)

/-- Whether one read row (for state dimension `d`, whose scan-context position is `ctxPos`) is
    causal: exactly one nonzero coefficient, equal to `1`, at `ctxPos`, and non-positive bias. This
    single row-shape rule captures all three cases of proposal §7.4's causality obligation
    uniformly — out-of-bounds zero-padding, initialized-boundary reads, and a strictly-earlier
    recurrence producer are not case-split here: a canonical `q + 1` successor write makes every row
    satisfying this shape resolve to one of those three automatically, regardless of the concrete
    bias value or declared extents (the checker "tests this implication directly over the canonical
    geometry," per §7.4, rather than leaving it as worker folklore). -/
def causalAdvancingRow (row : Array Int) (bias : Int) (ctxPos : Nat) : Bool :=
  let nz := row.toList.zipIdx.filter (fun (c, _) => c != 0)
  match nz with
  | [(c, p)] => c == 1 && p == ctxPos && bias ≤ 0
  | [] | _ :: _ :: _ => false

/-- Every advancing dimension of a captured state's read must be causal at its own scan-context
    position; non-advancing dimensions are ordinary reads and carry no causality obligation. -/
def stateReadCausal (advancingDims : Array Nat) (contextPos : Array Nat) (f : ReadPlan) : Bool :=
  advancingDims.size == contextPos.size &&
  (Array.range advancingDims.size).all (fun i =>
    causalAdvancingRow (f.map.coeffs.getD (advancingDims.getD i 0) #[])
      (f.map.bias.getD (advancingDims.getD i 0) 0) (contextPos.getD i 0))

/-- The LARGEST slot-offset a read row can address above the scan position over the term's iteration
    box: `bias + sum over positions p /= ctxPos with c_p > 0 of c_p * (shape_p - 1)`. Every position
    ranges over `[0, shape_p)`, so a non-positive coefficient only lowers the slot and a positive one
    contributes at most `c_p * (shape_p - 1)`. -/
def maxSlotOffset (shape : Array Nat) (row : Array Int) (bias : Int) (ctxPos : Nat) : Int :=
  (List.range row.size).foldl (fun acc p =>
    if p != ctxPos && row.getD p 0 > 0
    then acc + row.getD p 0 * (Int.ofNat (shape.getD p 1) - 1) else acc) bias

/-- Extent-aware causality of one read row (the strict `causalAdvancingRow` is the special case of no
    other nonzero coefficient): the coefficient at the row's own context position is exactly `1`, no
    OTHER context position is referenced, and `maxSlotOffset <= 0`, so every slot the read can address
    is `<= t` (already written, or below `0` and zero-padded). -/
def causalAdvancingRowIn (shape : Array Nat) (ctxAll : Array Nat) (row : Array Int) (bias : Int)
    (ctxPos : Nat) : Bool :=
  row.getD ctxPos 0 == 1 &&
  (List.range row.size).all (fun p => p == ctxPos || row.getD p 0 == 0 || !ctxAll.contains p) &&
  decide (maxSlotOffset shape row bias ctxPos ≤ 0)

/-- `stateReadCausal` with the term's iteration extents: the rule the two production call sites use. -/
def stateReadCausalIn (shape : Array Nat) (advancingDims : Array Nat) (contextPos : Array Nat)
    (f : ReadPlan) : Bool :=
  advancingDims.size == contextPos.size &&
  (Array.range advancingDims.size).all (fun i =>
    causalAdvancingRowIn shape contextPos (f.map.coeffs.getD (advancingDims.getD i 0) #[])
      (f.map.bias.getD (advancingDims.getD i 0) 0) (contextPos.getD i 0))

/-- Guard normaliser, one comparison leaf: the rows `g` with `g · x + g.bias >= 0` IMPLIED by
    `a op b` over integer iteration coordinates. Only affine-vs-affine leaves of equal width
    normalise: `a <= b` gives `b - a`, `a < b` gives `b - a - 1`, `a >= b` gives `a - b`,
    `a > b` gives `a - b - 1`, and `a = b` gives both directions. `ne`, and any `mul`/`iabs`
    operand, give no row. -/
def guardLeafRows (op : RelOp) (a b : PosPredArith) : List PosAffine :=
  match a, b with
  | .affine x, .affine y =>
      if x.coeffs.size != y.coeffs.size then [] else
      let diff (p q : PosAffine) (k : Int) : PosAffine :=
        { coeffs := (p.coeffs.zip q.coeffs).map (fun (c, d) => c - d), bias := p.bias - q.bias - k }
      match op with
      | .le => [diff y x 0]
      | .lt => [diff y x 1]
      | .ge => [diff x y 0]
      | .gt => [diff x y 1]
      | .eq => [diff y x 0, diff x y 0]
      | .ne => []
  | .mul .., _ | .iabs _, _
  | .affine _, .mul .. | .affine _, .iabs _ => []

/-- Whether a guard implies some row `ok` accepts, at every point where the guard holds: ANY conjunct
    of an `and` may certify, BOTH sides of an `or` must, a comparison leaf certifies through one of its
    `guardLeafRows`, and `not` never certifies (`ieq` is integer equality, as in `evalPosBool`). -/
def guardCertifies (ok : PosAffine → Bool) : PosBoolExpr → Bool
  | .rel op a b => (guardLeafRows op a b).any ok
  | .ieq a b => (guardLeafRows .eq a b).any ok
  | .and a b => guardCertifies ok a || guardCertifies ok b
  | .or a b => guardCertifies ok a && guardCertifies ok b
  | .not _ => false

/-- Guarded causality of one read row (the multiplier-1 branch of the Farkas certificate): where the
    guard row `g(x) = t + sum_{p /= ctxPos} g_p x_p + g_b >= 0` holds, a read row with own-context
    coefficient `0` addresses `slot - t <= slot - t + g(x) = (row + g) . x' + bias + g_b` (`x'` the
    non-context positions), whose box maximum is `maxSlotOffset` of the SUM row. So the row must not
    mention its own context position, the guard must mention it with coefficient exactly `1`, neither
    may mention ANOTHER context position, and `maxSlotOffset (row + g) (bias + g_b) <= 0`. -/
def guardCertifiesRow (shape : Array Nat) (ctxAll : Array Nat) (row : Array Int) (bias : Int)
    (ctxPos : Nat) (g : PosAffine) : Bool :=
  let width := max row.size g.coeffs.size
  row.getD ctxPos 0 == 0 && g.coeffs.getD ctxPos 0 == 1 &&
  (List.range width).all (fun p =>
    p == ctxPos || !ctxAll.contains p || (row.getD p 0 == 0 && g.coeffs.getD p 0 == 0)) &&
  decide (maxSlotOffset shape ((Array.range width).map (fun p => row.getD p 0 + g.coeffs.getD p 0))
    (bias + g.bias) ctxPos ≤ 0)

/-- `stateReadCausalIn` OR the guard branch, decided per advancing dimension: each row passes
    `causalAdvancingRowIn`, or some guard in `guards` certifies it (`guardCertifies` over
    `guardCertifiesRow`). Every guard in `guards` must hold at every iteration point whose read can
    reach the result (an Iverson factor of the same term, or the exclusion mask of the term's sole
    consumer), so they hold simultaneously and each dimension may use a different one. With
    `guards = []` this is exactly `stateReadCausalIn`. -/
def stateReadCausalGuarded (shape : Array Nat) (advancingDims : Array Nat) (contextPos : Array Nat)
    (f : ReadPlan) (guards : List PosBoolExpr) : Bool :=
  advancingDims.size == contextPos.size &&
  (Array.range advancingDims.size).all (fun i =>
    let row := f.map.coeffs.getD (advancingDims.getD i 0) #[]
    let bias := f.map.bias.getD (advancingDims.getD i 0) 0
    let cp := contextPos.getD i 0
    causalAdvancingRowIn shape contextPos row bias cp ||
      guards.any (guardCertifies (guardCertifiesRow shape contextPos row bias cp)))

/-- Rewrite every affine leaf of positional predicate arithmetic. -/
def PosPredArith.mapAffine (h : PosAffine → PosAffine) : PosPredArith → PosPredArith
  | .affine a => .affine (h a)
  | .mul x y => .mul (x.mapAffine h) (y.mapAffine h)
  | .iabs x => .iabs (x.mapAffine h)

/-- Rewrite every affine leaf of a positional Boolean predicate. -/
def PosBoolExpr.mapAffine (h : PosAffine → PosAffine) : PosBoolExpr → PosBoolExpr
  | .rel op a b => .rel op (a.mapAffine h) (b.mapAffine h)
  | .and a b => .and (a.mapAffine h) (b.mapAffine h)
  | .or a b => .or (a.mapAffine h) (b.mapAffine h)
  | .not a => .not (a.mapAffine h)
  | .ieq a b => .ieq (a.mapAffine h) (b.mapAffine h)

/-- Mask adapter: re-index an axiswise mask (leaves `outRank + ctxRank` wide: local output index `i`,
    then block-context index `j`) onto term `t`'s ITERATION positions (`i -> t.outputPos[i]`,
    `j -> t.contextPos[j]`). `none` — the mask cannot certify — for a rank-0 mask (it has no step
    coordinate), when some leaf is not exactly `outRank + ctxRank` wide, or when the term's
    classification does not match the mask's basis. -/
def maskGuardOnTerm (outRank : Nat) (t : TermPlan) (mask : PosBoolExpr) (ctxRank : Nat) :
    Option PosBoolExpr :=
  let width := t.iterationShape.size
  let posOf : Array Nat := t.outputPos ++ t.contextPos
  if ctxRank == 0 || mask.affineWidths.any (· != outRank + ctxRank) ||
      t.outputPos.size != outRank || t.contextPos.size != ctxRank ||
      !posOf.all (· < width) then none
  else some (mask.mapAffine (fun a =>
    { coeffs := (Array.range a.coeffs.size).foldl (fun acc k =>
        acc.modify (posOf.getD k 0) (· + a.coeffs.getD k 0)) (Array.replicate width 0)
      bias := a.bias }))

/-- The `StateInit` (`0_K` of its sort) an algebra implies: max-plus (`+`, `max`) starts at
    `negInf`, min-plus (`+`, `min`) at `posInf`, and every other admitted algebra (real sum-product,
    Boolean) at `zero`. Keyed on the two operations, the same recognition `checkAssign`'s scatter
    arm uses for a tropical algebra; the algebra tables admit exactly these shapes. -/
def algebraStateInit (alg : ContractionAlgebra) : StateInit :=
  match alg.sort? with
  | some s => match s.ops.contraction.reduceId with
      | .negInf => .negInf | .posInf => .posInf | .zero => .zero
  | none => .zero

/-- Iverson adapter plus mask adapter: the guards that may certify read `f` of term `t`, each
    holding at every iteration point of `t` whose value can reach the result. A false Iverson factor
    of `t` selects `reduceId` for the WHOLE term, whatever its reads hold. The certificate nevertheless
    admits an Iverson guard only when the captured state's initialization is finite `zero` or the
    reading algebra's own `0_K`, and only for a BARE read: a read carrying an inline unary maps the
    unwritten slot's init value through the function before the select, so a domain error there
    (real `log 0`, `1/0`) still fails loud. ANY factor may certify.
    `mask?` is the (mask, context rank) of the step that excludes this assignment's
    preactivation cells, present only when that step is the preactivation's SOLE consumer; an
    excluded cell never reaches the result, so it certifies any read. -/
def termCausalityGuards (outRank : Nat) (mask? : Option (PosBoolExpr × Nat)) (t : TermPlan)
    (f : ReadPlan) (alg : ContractionAlgebra) (initValue : StateInit) : List PosBoolExpr :=
  (mask?.bind (fun (m, r) => maskGuardOnTerm outRank t m r)).toList ++
    (if f.unary.isSome || !(initValue == .zero || initValue == algebraStateInit alg) then [] else
      t.factors.toList.filterMap (fun x => match x with | .iverson b => some b | .read _ => none))

/-- The single-consumer check of the mask adapter on a raw block: `slot`'s mask when EXACTLY ONE
    step of `blk` reads `slot`, that step is a masked `.axiswise`, and `slot` is neither a block
    output nor a state write's source (so no unmasked copy of a guard-false cell escapes). -/
def soleConsumerMask (blk : RawPlanBlock) (writes : Array StateWriteMap) (slot : TensorSlot) :
    Option (PosBoolExpr × Nat) :=
  if blk.outputs.contains slot || writes.any (·.outputSlot == slot) then none else
  match (blk.steps.filter (fun s => s.sourceSlots.contains slot)).toList with
  | [.axiswise ax] => ax.mask.map (fun m => (m, ax.maskContextRank))
  | [] | _ :: _ :: _ | [.assign _] | [.pointwise _] | [.scatter _] => none

/-- The state that step-block input slot `inputSlot` captures; `none` when it captures an outer
    tensor or is not a capture target. -/
def stepStateCapture? (raw : RawScanPlan) (inputSlot : TensorSlot) : Option Nat :=
  (raw.stepCaptures.find? (fun c => c.inputSlot == inputSlot)).bind (fun c => match c.source with
    | .state si => some si | .external _ => none)

/-- The first step-block read of a captured state that guarded causality does not certify, as
    `(state index, block step index, term index, factor index)`; `none` when every such read is
    certified. The ONE causality loop: `checkScanCore` throws `causalityFailure` from it, and the
    source compiler (`compileScan`) calls it on its own emitted plan and re-keys the block step
    index to the recurrence index. The loop enumerates the UNFILTERED `steps` array (so the step
    index is a position in `stepBlock.steps`) and walks an assignment and a scratch scatter's
    compute half alike; the mask guard comes from the step that is the preactivation's sole
    consumer (`soleConsumerMask`), the initialization guard from the state's `initValue`. -/
def stepCausalityViolation (raw : RawScanPlan) : Option (Nat × Nat × Nat × Nat) := Id.run do
  for h : ai in [0 : raw.stepBlock.steps.size] do
    match raw.stepBlock.steps[ai] with
    | .pointwise _ | .axiswise _ => pure ()
    -- a scratch scatter's compute half reads captures exactly like an assignment does.
    | .assign a | .scatter { compute := a, .. } =>
        let mask? := soleConsumerMask raw.stepBlock raw.stepWrites a.destinationSlot
        for h2 : ti in [0 : a.terms.size] do
          let t := a.terms[ti]
          for (fi, f) in t.readFactorsIndexed do
            match stepStateCapture? raw f.sourceSlot with
            | none => pure ()
            | some si =>
                let some st := raw.states[si]? | return some (si, ai, ti, fi)  -- no such state: not causal
                let guards := termCausalityGuards a.outputShape.size mask? t f a.algebra st.initValue
                unless stateReadCausalGuarded t.iterationShape st.advancingDims t.contextPos f guards do
                  return some (si, ai, ti, fi)
  return none

/-- A raw `RawScanPlan` violates a scan-level invariant. Indices identify the offending
    state/write/capture so a failure is locatable without re-deriving it (proposal §7.5). -/
inductive ScanPlanError
  | noStates
  | noAdvancingAxes
  | zeroExtent                    (axisIndex : Nat)
  | stateDestSlotOutOfRange       (stateIndex : Nat) (slot : TensorSlot) (tableSize : Nat)
  /-- A persistent state's own destination signature names a dtype no worker implements (`f32`).
      Distinct from `writeDtypeMismatch`, which is a DISAGREEMENT between a write's block-local
      output dtype and the state's: this one is about the state's dtype being unsupported outright,
      which no equality check can catch (a matching pair of `f32`s agrees perfectly). Checked at the
      state loop, so it precedes every write/capture obligation that compares against this dtype. -/
  | stateDtypeNotAdmitted         (stateIndex : Nat) (slot : TensorSlot) (dtype : ScalarDType)
  | duplicateStateDestSlot        (stateIndex firstStateIndex : Nat) (slot : TensorSlot)
  | advancingDimOutOfRange        (stateIndex dim rank : Nat)
  | duplicateAdvancingDim         (stateIndex dim : Nat)
  | advancingDimCountMismatch     (stateIndex expected actual : Nat)
  | advancingSizeMismatch         (stateIndex axisIndex expected actual : Nat)
  | baseBlockContextNotEmpty      (actual : Array Nat)
  | stepBlockContextMismatch      (expected actual : Array Nat)
  /-- The block checker refused the base or the step block; which one is the `Loc.block` segment. -/
  | block                         (cause : BlockCause)
  | captureInputSlotOutOfRange    (captureIndex : Nat) (slot : TensorSlot)
  | duplicateCaptureInput         (slot : TensorSlot)
  | captureTargetsNonInput        (slot : TensorSlot)
  | blockInputNotCaptured         (slot : TensorSlot)
  | stateCaptureInBaseBlock       (captureIndex : Nat)
  | captureStateIndexOutOfRange   (captureIndex stateIndex numStates : Nat)
  | captureExternalSlotOutOfRange (captureIndex : Nat) (slot tableSize : Nat)
  /-- A capture binds a block input whose own signature names a dtype no worker implements
      (`f32`). Distinct from `captureSignatureMismatch`, which is a DISAGREEMENT between two
      signatures that are each individually executable: this one fires when both sides agree on a
      dtype the backend cannot execute at all, which agreement-checking alone can never catch. -/
  | captureDtypeNotAdmitted       (captureIndex : Nat) (inputSlot : TensorSlot) -- backstop: unreachable while the block storage gate refuses first
                                  (dtype : ScalarDType)
  | captureSignatureMismatch      (captureIndex : Nat)
                                  (expected actual : TensorSignature)
  | noBaseWriteForState           (stateIndex : Nat)
  | noStepWriteForState           (stateIndex : Nat)
  | multipleStepWritesForState    (stateIndex firstWriteIndex secondWriteIndex : Nat)
  | writeStateIndexOutOfRange     (writeIndex stateIndex numStates : Nat)
  | writeSourceNotBlockOutput     (writeIndex : Nat) (slot : TensorSlot)
  | blockOutputNotWritten         (outputSlot : TensorSlot)
  | duplicateWriteForOutput       (outputSlot : TensorSlot)
                                  (firstWriteIndex secondWriteIndex : Nat)
  | writeDtypeMismatch            (writeIndex stateIndex : Nat)
                                  (expected actual : ScalarDType)
  | writeCoeffRankMismatch        (writeIndex stateIndex expected actual : Nat)
  | writeBiasRankMismatch         (writeIndex stateIndex expected actual : Nat)
  | writeGeometryNotAdmitted      (writeIndex : Nat)
  | writeFreeExtentMismatch       (writeIndex stateIndex : Nat)
                                  (stateShape outputShape : Array Nat)
  | writePinnedLiteralOutOfRange  (writeIndex stateIndex : Nat)
                                  (stateShape : Array Nat)
  | baseWritesOverlap             (stateIndex firstWriteIndex secondWriteIndex : Nat)
  | iterationOrderNotAdmitted     (order : ScanIterationOrder) -- unreachable: closed single-valued policy, checkScanCore guards fail-closed
  | boundaryPolicyNotAdmitted     (policy : ScanBoundaryPolicy) -- unreachable: closed single-valued policy, checkScanCore guards fail-closed
  | snapshotPolicyNotAdmitted     (policy : ScanSnapshotPolicy) -- unreachable: closed single-valued policy, checkScanCore guards fail-closed
  | materializationPolicyNotAdmitted (stateIndex : Nat) (policy : MaterializationPolicy) -- unreachable: closed single-valued policy, checkScanCore guards fail-closed
  | stateInitNotAdmitted          (stateIndex : Nat) (init : StateInit) (dtype : ScalarDType)
  | stateInitAlgebraMismatch      (stateIndex : Nat) (init expected : StateInit)
  /-- A step-block read of state `stateIndex` is not certified causal; the step, term and factor of
      the read are the path's `node`/`term`/`factor` segments under `block false`. -/
  | causalityFailure              (stateIndex : Nat)
  /-- A step write's source is the captured state `stateIndex` itself, which would copy slots no step
      has written yet. -/
  | stepWriteCopiesState          (writeIndex stateIndex : Nat)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- One scan write the checker accepted, with its geometry PARSED: `rows[d]` is the recognised kind of state dimension
    `d`'s row (`writeRowKinds` with no `Option` left: `checkWrites` threw `writeGeometryNotAdmitted` for any
    unrecognised row). The runner commits from these rows, never from the raw `AffineMap` the kinds were read off. -/
structure CheckedWrite where
  stateIndex : Nat
  outputSlot : Nat
  rows       : Array WriteRowKind
  deriving Repr

/-- The state coordinate one row places an output element at, given the scan context `ctx` and the output coordinate
    `oc`: a pinned row is its literal, a free row the output coordinate at its position, an advancing row the context
    coordinate at its position plus one, a strided row `scale * oc[p] + offset`. These are the kinds' own definitions
    (`classifyWriteRow`), so this equals `applyAffine` of the map the row was classified from, PROVIDED `ctx`
    has one entry per advancing dimension (`advancingDimCountMismatch` in `checkScanCore`; `ctx = []` for base
    writes) and `oc` the output rank the checker saw. -/
def WriteRowKind.coord (ctx oc : List Int) : WriteRowKind → Int
  | .pinned lit => lit
  | .free p => oc.getD p 0
  | .advancing i => ctx.getD i 0 + 1
  | .strided p scale offset => scale * oc.getD p 0 + offset

/-- Evidence that one `RawScanPlan` is a sound checked scan: both blocks are checked, every
    capture/write obligation in proposal §7.3 holds, and causality holds for every state read.
    `stepExtents` is retained rather than recomputed by every consumer.

    `sigs` is the complete OUTER signature table `checkScanPlan` (binary64) or `checkScanPlanF32`
    (binary32) validated this plan against, stored
    here for the same reason `Executable.lean`'s `JaxKernel.signatureContext` stores its own: every
    fact this evidence asserts — each state's complete shape, each capture's signature agreement,
    each write's free extents and pinned literals — is a fact about THAT table and about no other.
    A worker handed a different table would allocate and index against extents nothing checked
    (`runDenseScan`/`runDenseScan32` read state shapes straight out of it), so the table is part of
    the evidence rather than a runtime parameter the caller re-chooses. The field is readable but,
    like every other field here, only WRITABLE through `checkScanPlan`/`checkScanPlanF32` — both
    thin applications of the one `checkScanCore` (`private mk ::`).

    There is deliberately no separate `CausalityCertificate` type or field: the certificate IS
    `checkScanCore`'s own extent-aware causality loop over `stateReadCausalIn`, and a `CheckedScanPlan` value's
    existence — obtainable only through `checkScanPlan`/`checkScanPlanF32`, since `mk` is
    `private` — is itself the
    evidence a worker relies on. Storing a redundant marker field would add a second thing to keep
    in sync with the check that already ran. -/
structure CheckedScanPlan where private mk ::
  raw         : RawScanPlan
  sigs        : Array TensorSignature
  checkedBase : CheckedPlanBlock
  checkedStep : CheckedPlanBlock
  stepExtents : Array Nat
  /-- The accepted writes with their geometry parsed, in `raw.baseWrites`/`raw.stepWrites` order: what the runner commits
      from. -/
  baseWrites  : Array CheckedWrite
  stepWrites  : Array CheckedWrite
  /-- The carrier this scan was checked for, set only by `checkScanPlan` (`.float64`) and
      `checkScanPlanF32` (`.float32`); both blocks carry the same kind. `runDenseScan`/
      `runDenseScan32` refuse a mismatch as their FIRST statement. -/
  storageKind : LeanNCD.StorageKind
  deriving Repr

/-- The per-slot dtype admission rule for one carrier: `dtypeAdmitted` (binary64) or
    `dtypeAdmittedF32` (binary32), both from `Check.lean`. -/
private def scanDtypeAdmitted (kind : LeanNCD.StorageKind) (dt : ScalarDType) : Bool :=
  match kind with
  | .float64 => dtypeAdmitted dt
  | .float32 => dtypeAdmittedF32 dt

/-- Validate a block's captures against its own declared `inputs`: every capture's `inputSlot` is
    one of the block's inputs, every input has exactly one capture, every capture's own block-local
    input signature names an ADMITTED dtype, and (for the base block) no capture may be a state
    capture. `numStates`/`states`/`isBase` parameterize the two call sites identically rather than
    duplicating this function.

    **Dtype admission — CURRENTLY PRODUCER-LESS, and retained deliberately.** The carrier's own
    admission predicate, `scanDtypeAdmitted kind` (`dtypeAdmitted` for binary64,
    `dtypeAdmittedF32` for binary32, both `Check.lean` — the same predicates
    `checkAssign`/`checkAssignF32` apply to a destination and to every read), is checked here, on
    the block-local input signature, before the capture's source-specific obligations. It is a
    property of the capture itself, not of where the value comes from, and it is an obligation the
    signature EQUALITY below cannot express: a capture whose outer and block-local signatures are
    both `f32` agrees with itself perfectly while naming a dtype no binary64 worker implements
    (and, under binary32, both `f64` likewise).

    **But `captureDtypeNotAdmitted` can no longer fire under EITHER carrier, and a future author
    must not treat this clause as a live backstop.** The f32 slice's Task 2 gave the block checker
    (`Block.lean`) a WHOLE-TABLE storage-kind gate (`deriveStorageKind`) that runs before its
    outputs, wiring, and per-step work — and `checkScanCore` below calls the kind's block checker
    (`checkPlanBlockCore kind`) on BOTH blocks before it
    calls this function. Any block table containing a real slot of the OTHER carrier's dtype
    (`f32` under binary64, `f64` under binary32) therefore derives that other kind (or, mixed,
    `mixedStorageKinds`) and is refused first, as `ScanPlanError.block` under `Loc.block`. Since each
    carrier's predicate rejects exactly the other carrier's real dtype (`dtypeAdmitted` only
    `.f32`, `dtypeAdmittedF32` only `.f64`), nothing reaches the throw below any more.

    That block-level verdict is STRICTLY STRONGER than this clause was: it needs no capture list at
    all, so it also covers a wrong-carrier block slot that is neither read nor captured — including
    the shape this clause was originally written for, a block input that is only captured (never
    read, or serving as the block's own output through the input-is-output shortcut) and so
    reaches no per-step assignment check. `ScanTest.lean`'s review fixture 9 pins that stronger
    verdict (for binary64), and names `captureDtypeNotAdmitted` directly so the payload shape stays
    exercised; the constructor is a backstop with a throw site, unreachable while that gate refuses first.

    **Do not relax or relocate the block checker's storage gate on the belief that this clause
    still catches unread wrong-carrier captures — it does not.** If that gate ever moves, restore a
    real producer here (and a fixture for it) in the same change. -/
private def checkCaptures (kind : LeanNCD.StorageKind) (sigs : Array TensorSignature) (block : RawPlanBlock)
    (captures : Array BlockCapture) (numStates : Nat) (states : Array StateSlot) (isBase : Bool) :
    Except ScanPlanError Unit := do
  let mut boundInputs : Array Bool := Array.replicate block.tensorSigs.size false
  for h : i in [0 : captures.size] do
    let c := captures[i]
    unless c.inputSlot < block.tensorSigs.size do
      throw (.captureInputSlotOutOfRange i c.inputSlot)
    unless block.inputs.contains c.inputSlot do
      throw (.captureTargetsNonInput c.inputSlot)
    if boundInputs.getD c.inputSlot false then throw (.duplicateCaptureInput c.inputSlot)
    boundInputs := boundInputs.set! c.inputSlot true
    let actual := block.tensorSigs.getD c.inputSlot { shape := #[], dtype := .f64 }
    unless scanDtypeAdmitted kind actual.dtype do
      throw (.captureDtypeNotAdmitted i c.inputSlot actual.dtype)
    match c.source with
    | .external outerSlot =>
        unless outerSlot < sigs.size do
          throw (.captureExternalSlotOutOfRange i outerSlot sigs.size)
        let expected := sigs.getD outerSlot { shape := #[], dtype := .f64 }
        unless expected == actual do throw (.captureSignatureMismatch i expected actual)
    | .state stateIndex =>
        if isBase then throw (.stateCaptureInBaseBlock i)
        unless stateIndex < numStates do
          throw (.captureStateIndexOutOfRange i stateIndex numStates)
        let st := states.getD stateIndex default
        let expected := sigs.getD st.destSlot { shape := #[], dtype := .f64 }
        unless expected == actual do throw (.captureSignatureMismatch i expected actual)
  for inputSlot in block.inputs do
    unless boundInputs.getD inputSlot false do throw (.blockInputNotCaptured inputSlot)

/-- Validate one block's writes against its own declared `outputs` and against `states`: every
    write's `stateIndex` is in range, every write's `outputSlot` is a declared block output, every
    declared output is written by exactly one write, every write's `AffineMap` has exactly one
    coefficient ROW and one bias ENTRY per the state's own rank (checked here, BEFORE
    `writeRowKinds` ever reads either array: `writeRowKinds`/`classifyWriteRow` read row `d` via
    `Array.getD d ...`, which silently substitutes a zero-row/zero-bias default for a SHORT array
    rather than rejecting it, so an under-length `coeffs`/`bias` would otherwise be admitted as if
    its missing rows were all-zero; an OVER-length array would instead have its excess rows silently
    ignored — both checked here independently, since `coeffs` and `bias` are separate arrays that
    can disagree with the state's rank independently of each other), base-write geometry is admitted
    and pairwise disjoint across each state's FULL write list, step-write geometry is admitted, and
    every
    admitted write's output-bearing rows agree in SIZE with the state's own dimensions
    (`outputRowExtentsAgree` — geometry admission covers only rank/position) and every pinned row's LITERAL is an in-range
    coordinate of that dimension (`pinnedLiteralsInRange` — geometry admission never inspects a
    pinned literal's value beyond the single "some advancing dimension is `0`" rule). Returns, per
    state, the accepted row
    classifications PAIRED with each write's original global index `wi` (so a caller needing a real
    locator — e.g. `multipleStepWritesForState`'s first/second write index — doesn't have to
    re-derive it), so the caller can additionally require exactly one step write and at least one
    base write.

    **Dtype equality (Task 4.4)**: a write's own block-local output-slot dtype must equal the
    state's own destination dtype. `checkCaptures` above already compares COMPLETE
    `TensorSignature`s (shape AND dtype) for a capture; before this task `checkWrites` compared only
    shape/geometry for a write, so a Boolean state could accept a block output whose destination
    signature had silently reverted to `f64` (or vice versa) with no rejection anywhere on the write
    side. Checked FIRST, before `writeCoeffRankMismatch`/`writeBiasRankMismatch` and before any
    geometry predicate — a corrupted coefficient rank on a dtype-mismatched write must still surface
    as the dtype error, not a rank error, so a caller always sees the more fundamental disagreement
    first.

    **Why no write-side dtype ADMISSION check.** `checkScanCore`'s state loop runs first and rejects
    any state whose own dtype the scan's carrier does not admit (`scanDtypeAdmitted kind`:
    `dtypeAdmitted` or `dtypeAdmittedF32`; `stateDtypeNotAdmitted`), and the equality just
    described forces every write's block-local output dtype to equal its state's; `blockOutputNotWritten`
    forces every declared block output to have such a write. So "every block output dtype is admitted"
    already holds for anything reaching here, and coding the check anyway would be logic no fixture
    can reach — the same judgement recorded for the unreachable conjuncts in `Executable.lean`. -/
private def checkWrites (sigs : Array TensorSignature) (block : RawPlanBlock)
    (writes : Array StateWriteMap) (states : Array StateSlot) (isBase : Bool) :
    Except ScanPlanError (Array (Array (Nat × Array (Option WriteRowKind))) × Array CheckedWrite) := do
  let mut writtenOutputs : Array (Option Nat) := Array.replicate block.tensorSigs.size none
  let mut rowsByState : Array (Array (Nat × Array (Option WriteRowKind))) :=
    Array.replicate states.size #[]
  let mut checked : Array CheckedWrite := #[]
  for h : wi in [0 : writes.size] do
    let w := writes[wi]
    unless w.stateIndex < states.size do
      throw (.writeStateIndexOutOfRange wi w.stateIndex states.size)
    unless block.outputs.contains w.outputSlot do
      throw (.writeSourceNotBlockOutput wi w.outputSlot)
    match writtenOutputs.getD w.outputSlot none with
    | some firstWi => throw (.duplicateWriteForOutput w.outputSlot firstWi wi)
    | none => writtenOutputs := writtenOutputs.set! w.outputSlot (some wi)
    let st := states.getD w.stateIndex default
    let stateSig := sigs.getD st.destSlot { shape := #[], dtype := .f64 }
    let stateShape := stateSig.shape
    let outputDtype := (block.tensorSigs.getD w.outputSlot { shape := #[], dtype := .f64 }).dtype
    unless stateSig.dtype == outputDtype do
      throw (.writeDtypeMismatch wi w.stateIndex stateSig.dtype outputDtype)
    let contextWidth := if isBase then 0 else st.advancingDims.size
    unless w.map.coeffs.size == stateShape.size do
      throw (.writeCoeffRankMismatch wi w.stateIndex stateShape.size w.map.coeffs.size)
    unless w.map.bias.size == stateShape.size do
      throw (.writeBiasRankMismatch wi w.stateIndex stateShape.size w.map.bias.size)
    let rows := writeRowKinds stateShape.size contextWidth w
    let outputShape := (block.tensorSigs.getD w.outputSlot { shape := #[], dtype := .f64 }).shape
    let admitted := if isBase then baseWriteRowsOk st.advancingDims outputShape.size rows
                    else stepWriteRowsOk st.advancingDims outputShape.size rows
    unless admitted do throw (.writeGeometryNotAdmitted wi)
    unless outputRowExtentsAgree stateShape outputShape rows do
      throw (.writeFreeExtentMismatch wi w.stateIndex stateShape outputShape)
    unless pinnedLiteralsInRange stateShape rows do
      throw (.writePinnedLiteralOutOfRange wi w.stateIndex stateShape)
    -- admission already required every row recognised (`rows.all Option.isSome`), so the parse cannot fail here
    let some parsed := rows.mapM id | throw (.writeGeometryNotAdmitted wi)
    checked := checked.push { stateIndex := w.stateIndex, outputSlot := w.outputSlot, rows := parsed }
    rowsByState := rowsByState.set! w.stateIndex (rowsByState.getD w.stateIndex #[] |>.push (wi, rows))
  for outputSlot in block.outputs do
    unless writtenOutputs.getD outputSlot none |>.isSome do
      throw (.blockOutputNotWritten outputSlot)
  -- pairwise disjointness across each state's FULL base-write list (proposal §7.3: not just
  -- checked between an arbitrarily chosen pair; index into each state's own accumulated write
  -- list, not the raw `writes` array — deliberately per-state-local indices `a`/`b`, not the
  -- global `wi`s now carried alongside each entry's rows, confirmed correct and intentional by
  -- review: `baseWritesOverlap`'s locator is "which of this state's own writes collided", not
  -- "which raw write index", so `.2` (the rows) is all this loop needs).
  if isBase then
    for h : si in [0 : rowsByState.size] do
      let stateRows := rowsByState[si]
      for h2 : a in [0 : stateRows.size] do
        for h3 : b in [0 : stateRows.size] do
          if a < b then
            if writesCollide stateRows[a].2 stateRows[b].2 then throw (.baseWritesOverlap si a b)
  return (rowsByState, checked)

/-- Tie each state's `initValue` to the algebra of every assignment that writes it: a state cell
    that no write has reached must hold the `0_K` of the algebra later writes fold into, so a state
    written under max-plus must start at `negInf`, under min-plus at `posInf`, and under real or
    Boolean at `zero`. Looks only at the `.assign` step that produces a write's output slot; a
    nonlinear step producing the output, or a base write passed straight through from a block input,
    has no algebra of its own and imposes nothing. Run after
    `checkWrites`, which has already bounded every `stateIndex`. -/
private def checkStateInitTie (raw : RawScanPlan) : Except ScanPlanError Unit := do
  for (blk, writes) in [(raw.baseBlock, raw.baseWrites), (raw.stepBlock, raw.stepWrites)] do
    for w in writes do
      let st := raw.states.getD w.stateIndex default
      for step in blk.steps do
        match step with
        | .assign a | .scatter { compute := a, .. } =>
            if a.destinationSlot == w.outputSlot then
              let expected := algebraStateInit a.algebra
              unless st.initValue == expected do
                throw (.stateInitAlgebraMismatch w.stateIndex st.initValue expected)
        | .pointwise _ | .axiswise _ => pure ()

/-- Validate an unchecked scan node (proposal §7.3), INCLUDING causality: the final loop before
    `return` walks every `.assign` step-block factor that reads a captured state and requires
    `stateReadCausalIn` over the term's iteration extents. Each advancing row must have its own
    context coefficient exactly one, no other context coefficient, and maximum free-axis offset
    `bias + sum (c_p * (extent_p - 1))` over positive coefficients at most zero. Window/lag reads
    are therefore already written or below zero and padded; look-ahead and loop-axis-ignoring
    rows remain rejected. The strict `stateReadCausal` pair stays for the indexed profile door.

    **Guarded causality.** The loop actually applies `stateReadCausalGuarded`, which also accepts a
    row with own-context coefficient `0` (a free-axis history read such as `Kh[k, s]`) when a GUARD
    certifies it (`guardCertifiesRow`, the multiplier-1 branch: `maxSlotOffset` of read row PLUS
    guard row `t - L(x) + c >= 0`). Two adapters supply guards (`termCausalityGuards`): every Iverson
    factor of the SAME term (a false factor selects `reduceId` for the term; bare reads only, since an
    inline unary is evaluated on the unwritten slot's init value and can fail there, and the captured
    initializer must be zero or the reading algebra's own `0_K`), and the mask of the masked
    `.axiswise` step that is the preactivation's sole consumer (`soleConsumerMask`: exactly one
    reader, not a block output, not a write source; a masked-out cell is EXCLUDED), re-indexed onto
    the term's iteration positions by `maskGuardOnTerm`. A guard with no step coordinate (`[0 = 0]`)
    never certifies.

    **Why walking only `.assign` steps is complete.** A block's nonlinear steps
    (`.pointwise`/`.axiswise`) have no term/factor structure and so no state read to classify, but
    that alone would not justify skipping them — a nonlinear step reading a captured state
    directly, or an assignment reading a nonlinear step that read one, would launder a non-causal
    read past this loop.

    Neither is reachable, but **the argument needs four guards, not one**, and three of them live
    outside this function. `checkPlanBlock` (`Block.lean`) runs first, above; then:

    1. its `nonlinearSourceNotLocalAssignment` admits a nonlinear step only when its source is a
       PRECEDING `.assign` step's destination;
    2. `checkStepGraph`'s `inputSlotOverwritten` stops an assignment ever writing a declared block
       input, so `.assign` destinations are disjoint from `block.inputs`;
    3. `checkCaptures`' `captureTargetsNonInput` (this file, above) forces every state capture's
       `inputSlot` to BE a declared block input;
    4. `checkStepGraph`'s `duplicateDestination` stops a nonlinear step aliasing a preceding
       assignment's destination.

    (1)∧(2)∧(3) is what actually yields "a nonlinear step's source is never a capture" — (1) alone
    does not. (4) yields "never another nonlinear step's result." Given those, every path from a
    captured state into a nonlinearity passes through an assignment this loop inspects, and an
    assignment reading a nonlinear result reads a non-capture slot, so no obligation is dropped.
    **Weakening any one of the four reopens the hole**, including in files this one does not
    mention — see `checkPlanBlock`'s own docstring for the worked failure scenario. The block-level
    fixtures pinning legs (1) and (2), and the scan-level fixture pinning that block checking runs
    before this loop at all, are in `test/Eval/Plan/ScanTest.lean` and `BlockTest.lean`.

    **A write is the other way a step observes a state.** A block output may be a block input, so a
    step write sourced from a state capture would copy the whole state with no read to classify:
    `stepWriteCopiesState` refuses it. Together with the reads above, a step's values then depend
    only on slots componentwise at or before it, so they do not depend on which order, among those
    running componentwise-earlier steps first, a worker visits the steps in.

    The loop enumerates the UNFILTERED `steps` array, so the `node` segment under `block false` is a
    position in `stepBlock.steps` — NOT a position in a filtered assignment sublist. The two
    coincide in any block whose steps are all assignments, which is why every pre-existing fixture
    passes either way; `ScanTest.lean`'s `stepBlockNonlinBetweenAssignsG` is the one that pins the
    difference, by putting a nonlinear step between two assignments so the offending assignment sits
    at block-step index 2 and filtered index 1. -/
def checkScanCore (kind : LeanNCD.StorageKind) (sigs : Array TensorSignature)
    (raw : RawScanPlan) : Except (Located ScanPlanError) CheckedScanPlan := do
  if raw.states.isEmpty then throw (.here .noStates) else pure ()
  if raw.historyExtents.isEmpty then throw (.here .noAdvancingAxes) else pure ()
  for h : i in [0 : raw.historyExtents.size] do
    if raw.historyExtents[i] == 0 then throw (.here (.zeroExtent i)) else pure ()
  let stepExtents : Array Nat := raw.historyExtents.map (· - 1)
  let numAxes := raw.historyExtents.size
  let mut destSeen : Array (Option Nat) := Array.replicate sigs.size none
  for h : si in [0 : raw.states.size] do
    let st := raw.states[si]
    unless st.destSlot < sigs.size do
      throw (.here (.stateDestSlotOutOfRange si st.destSlot sigs.size))
    match destSeen.getD st.destSlot none with
    | some firstSi => throw (.here (.duplicateStateDestSlot si firstSi st.destSlot))
    | none => destSeen := destSeen.set! st.destSlot (some si)
    unless st.advancingDims.size == numAxes do
      throw (.here (.advancingDimCountMismatch si numAxes st.advancingDims.size))
    let stateSig := sigs.getD st.destSlot { shape := #[], dtype := .f64 }
    -- The state's own dtype must be one the scan's carrier (`kind`) implements, checked HERE —
    -- before any write or capture obligation compares against it. `checkWrites`'
    -- `writeDtypeMismatch` and `checkCaptures`' `captureSignatureMismatch` are both EQUALITY
    -- checks: a state and its block output that are both `f32` satisfy them exactly while naming a
    -- dtype `Dense` would execute as binary64 over its `Array Float` storage (and, under
    -- `.float32`, two `f64`s likewise for `Dense32`'s binary32 storage). Nothing else on the scan
    -- path asks: a state destination is an OUTER slot, so the block checker's per-step
    -- `checkAssign`/`checkAssignF32` (which do apply the carrier's admission predicate) never sees
    -- it. Because this runs first, an admitted state dtype plus the
    -- existing write equality gives every block output dtype admission transitively — that
    -- write-side check would be unreachable, so it is documented rather than coded (see
    -- `checkWrites`).
    unless scanDtypeAdmitted kind stateSig.dtype do
      throw (.here (.stateDtypeNotAdmitted si st.destSlot stateSig.dtype))
    let mut dimSeen : Array Bool := Array.replicate stateSig.shape.size false
    for h2 : i in [0 : st.advancingDims.size] do
      let d := st.advancingDims[i]
      unless d < stateSig.shape.size do
        throw (.here (.advancingDimOutOfRange si d stateSig.shape.size))
      if dimSeen.getD d false then throw (.here (.duplicateAdvancingDim si d))
      dimSeen := dimSeen.set! d true
      unless stateSig.shape.getD d 0 == raw.historyExtents.getD i 0 do
        throw (.here (.advancingSizeMismatch si i (raw.historyExtents.getD i 0) (stateSig.shape.getD d 0)))
    unless st.materialization == .completeHistory do
      throw (.here (.materializationPolicyNotAdmitted si st.materialization))
    -- A tropical `0_K` (`±∞`) is a float value: a Boolean state holds `{0,1}` and cannot start at it.
    -- (`scanDtypeAdmitted` above already admits only the carrier's own float dtype or `bool`.)
    unless st.initValue == .zero || stateSig.dtype != .bool do
      throw (.here (.stateInitNotAdmitted si st.initValue stateSig.dtype))
  unless raw.iterationOrder == .axisZeroFastest do
    throw (.here (.iterationOrderNotAdmitted raw.iterationOrder))
  unless raw.boundaryPolicy == .zeroThenBaseOverlay do
    throw (.here (.boundaryPolicyNotAdmitted raw.boundaryPolicy))
  unless raw.snapshotPolicy == .immutablePreStep do
    throw (.here (.snapshotPolicyNotAdmitted raw.snapshotPolicy))
  unless raw.baseBlock.contextShape == #[] do
    underBlock true (throw (.here (.baseBlockContextNotEmpty raw.baseBlock.contextShape)))
  unless raw.stepBlock.contextShape == stepExtents do
    underBlock false (throw (.here (.stepBlockContextMismatch stepExtents raw.stepBlock.contextShape)))
  let checkedBase ← underBlock true ((checkPlanBlockCore kind raw.baseBlock).mapError (Located.map .block))
  let checkedStep ← underBlock false ((checkPlanBlockCore kind raw.stepBlock).mapError (Located.map .block))
  underBlock true ((checkCaptures kind sigs raw.baseBlock raw.baseCaptures raw.states.size raw.states true).mapError Located.here)
  underBlock false ((checkCaptures kind sigs raw.stepBlock raw.stepCaptures raw.states.size raw.states false).mapError Located.here)
  let (baseRowsByState, baseChecked) ← underBlock true ((checkWrites sigs raw.baseBlock raw.baseWrites raw.states true).mapError Located.here)
  let (stepRowsByState, stepChecked) ← underBlock false ((checkWrites sigs raw.stepBlock raw.stepWrites raw.states false).mapError Located.here)
  (checkStateInitTie raw).mapError Located.here
  for h : si in [0 : raw.states.size] do
    if (baseRowsByState.getD si #[]).size == 0 then throw (.here (.noBaseWriteForState si)) else pure ()
    let stateStepWrites := stepRowsByState.getD si #[]
    match stateStepWrites.size with
    | 0 => throw (.here (.noStepWriteForState si))
    | 1 => pure ()
    | _ =>
        throw (.here (.multipleStepWritesForState si (stateStepWrites.getD 0 (0, #[])).1
          (stateStepWrites.getD 1 (0, #[])).1))
  for h : wi in [0 : raw.stepWrites.size] do
    if let some si := stepStateCapture? raw raw.stepWrites[wi].outputSlot then
      underBlock false (throw (.here (.stepWriteCopiesState wi si)))
  match stepCausalityViolation raw with
  | some (si, ai, ti, fi) =>
      underBlock false (throw ⟨[.node ai, .term ti, .factor fi], .causalityFailure si⟩)
  | none => pure ()
  return CheckedScanPlan.mk raw sigs checkedBase checkedStep stepExtents baseChecked stepChecked kind

/-- Check a scan for the binary64 carrier. -/
def checkScanPlan (sigs : Array TensorSignature) (raw : RawScanPlan) :
    Except (Located ScanPlanError) CheckedScanPlan :=
  checkScanCore .float64 sigs raw

/-- Check a scan for the binary32 carrier: the same core, under `.float32`. -/
def checkScanPlanF32 (sigs : Array TensorSignature) (raw : RawScanPlan) :
    Except (Located ScanPlanError) CheckedScanPlan :=
  checkScanCore .float32 sigs raw

/-- Decode a scan coordinate with axis `0` fastest-varying, matching
    `ScanIterationOrder.axisZeroFastest`, independently of the local kernel's
    last-index-fastest `allCoords`. -/
def mixedRadixUnrank (D : Array Nat) (r : Nat) : Array Nat := Id.run do
  let mut rem := r
  let mut q : Array Nat := #[]
  for d in D do
    q := q.push (rem % d)
    rem := rem / d
  return q

def mixedRadixDomainSize (D : Array Nat) : Nat := D.foldl (· * ·) 1

/-- Place one write's value(s) into a complete-state tensor. `ctx` is the write's context portion
    (empty for base, the current recurrence coordinate for step); the write's full domain is
    `ctx ++ outputCoord` for every coordinate `outputCoord` of the block's own output tensor at
    `w.outputSlot` (proposal §6.5) — a write with a genuinely FREE position (e.g. a face write like
    `dp[0, j] := ROWFACE[j]`) has a non-scalar output and must place every one of its elements, not
    just element `0`. Reduces to the scalar case cleanly: `allCoords [] = [[]]` (one iteration),
    `flatIndex [] [] = 0`, so a fully-pinned/advancing write (no free positions, scalar output)
    behaves exactly as a single-coordinate commit.

    The rows it commits from are `CheckedWrite.rows`, the checker's parsed output; the raw
    `StateWriteMap` is no longer read here, and the row arguments below are about those rows.

    **Bounds obligation this relies on.** Unlike `gatherFactorWith` (`Dense.lean`) and
    `Executable.lean`, this function does NOT call `inBoundsPerDim` before `flatIndex`: it performs
    no bounds recovery, trusting `checkScanPlan` the same way the base/step phases of
    `runDenseScan` below trust it.

    **First, a premise the row analysis below silently assumes: `out.shape` is a RUNTIME value, and
    every checker that bounds it reasons over the DECLARED `block.tensorSigs[w.outputSlot].shape`.**
    The two must agree. Before block steps generalized, that was one short step — `runDenseAssignAt`
    returns exactly `a.outputShape` and `checkAssign` forces `destSig.shape == a.outputShape`. A
    block output may now be produced by a `.pointwise`/`.axiswise` step instead, and the agreement
    then rests on a longer chain that lives in another file: `checkNonlinIO` (`Nonlin.lean`) forcing
    `srcSig.shape == declared shape == destSig.shape`, AND every arm of `PointwiseFn.apply`/
    `AxiswiseFn.apply` (`Eval/Nonlin.lean`) being shape-preserving — the axiswise arms via
    `perRowCoreWith`, which only writes into an existing `acc` and never rebuilds a shape. All arms
    were audited and the invariant holds today.

    **If a future `AxiswiseFn` constructor ever reduces along its axis** (a `sum`/`argmax` that drops
    a dimension), that change looks entirely local to `Nonlin.lean` and `checkNonlinIO`'s
    shape-equality clause — and it would silently break this function: a step write whose output slot
    is that step's destination would enumerate a runtime shape smaller than the declared region the
    row checks approved, writing into another row's cells or panicking in `Array.set!`. That is
    verbatim the F3 free-extent / F4 advancing-row bug class. `checkNonlinIO`'s shape equality is
    therefore load-bearing for scan writes, not merely local geometry.

    Given that premise, row by row, per `writeRowKinds`/`baseWriteRowsOk`/`stepWriteRowsOk`:
    - a `.free p` row ranges over exactly `out.shape[p]`, which `outputRowExtentsAgree` forces to equal
      the state's own extent at that dimension (this was the gap the final F3 review found: before
      it, only the free positions' RANK/ORDER was checked, so a wider output face wrote into other
      rows' cells or past the end of the tensor);
    - a `.strided p scale offset` row is positive by classification, and
      `outputRowExtentsAgree` requires the shared `scatterDestExtent` to equal the state extent, so
      every affine image coordinate is in range;
    - an `.advancing i` row is `ctx[i] + 1`, with `ctx` from `mixedRadixUnrank c.stepExtents` and
      `stepExtents = historyExtents - 1`. `advancingSizeMismatch` ties `historyExtents[i]` to
      `stateShape[advancingDims[i]]` — and ONLY to that dimension — so this argument holds exactly
      because `stepWriteRowsOk` now forbids an `.advancing` row anywhere outside `advancingDims`
      (its third clause) while requiring the row at `advancingDims[i]` to be `.advancing i` (its
      second). Given both, the row's dimension IS `advancingDims[i]` and it stays within
      `[1, extent)`. This was the gap the final F4 review found: the third clause did not exist, an
      `.advancing` row at a non-advancing dimension was dropped from the positional cover instead of
      rejected, and the resulting coordinate was bounded by the wrong dimension's extent — aliasing
      into an unrelated in-bounds cell, or panicking in `Array.set!`;
    - a `.pinned lit` row is `lit` verbatim, and `pinnedLiteralsInRange` forces `0 ≤ lit` and
      `lit < stateShape[d]`. This was the SIBLING gap of the free-extent one, found while
      documenting that fix: `baseWriteRowsOk` requires only that SOME advancing dimension be pinned
      to `0`, leaving every other pinned literal unconstrained, so a hand-built base write
      `dp[5, 0] := ONE` on a `[2,2]` state was accepted here and reached `Array.set!` out of range
      (`lean_array_set_panic`, or a silent commit to the wrong cell). A guard HERE could not have
      fixed it (this function returns a `DenseTensor`, not an `Except`, so it could only silently
      drop the write) — it belongs in `checkWrites` beside `outputRowExtentsAgree`, which is where it
      now lives. -/
private def commitWrite {α : Type} (zero : α) (target : DenseTensorOf α) (w : CheckedWrite)
    (blockStore : Array (DenseTensorOf α)) (ctx : List Int) : DenseTensorOf α := Id.run do
  let out := blockStore.getD w.outputSlot { shape := [], data := #[] }
  let mut target := target
  let rows := w.rows.toList
  for oc in allCoords out.shape do
    let coord := (rows.map (·.coord ctx oc)).map Int.toNat
    let v := out.data.getD (flatIndex out.shape (oc.map Int.toNat)) zero
    target := { target with data := target.data.set! (flatIndex target.shape coord) v }
  return target

/-- The general Dense scan worker (proposal §9): allocate, apply every checked base write, then for
    each recurrence coordinate in increasing mixed-radix rank, bind an immutable pre-step snapshot,
    run the checked step block, and commit every designated next-state slice simultaneously.
    Independent of `Eval.evalScan`/`evalScheduled` by construction — imports neither, builds no
    `HashMap UID Int`, knows no source names (proposal §9.1).

    **Signature authority.** Each state's declared complete shape comes from `c.sigs` — the table
    `checkScanPlan` validated this very plan against, stored in the checked evidence — never from
    the caller's `sigs` argument. That argument is retained as the caller's ASSERTION about which
    table it believes it is running under and must equal the stored one EXACTLY; a disagreement is
    the typed `signatureContextMismatch`, thrown before a single slot is indexed. Both halves matter:
    running from the stored table is what makes the checked geometry apply to the shapes actually
    allocated, and rejecting a differing argument is what stops a caller silently believing it
    supplied the authority. Before this tie existed, `checkScanPlan` could validate a plan whose
    state is `#[2]`-shaped and `runDenseScan` be handed a table saying `#[1]` — allocation followed
    the caller, `commitWrite`'s advancing row then wrote at index 1 of a 1-element tensor, and the
    result was an `Array.set!` panic message with an `.ok` value still returned.

    **Capture-order obligation.** `runDenseBlock` treats its `inputs : Array DenseTensor` argument as
    POSITIONAL against `block.inputs` — `inputs[i]` binds to `raw.inputs[i]` — and `block.inputs` is
    sorted/deduplicated by `checkPlanBlock`. Each block's input-value array below is therefore built
    by resolving, for every slot in `raw.baseBlock.inputs`/`raw.stepBlock.inputs` (in THAT order), the
    unique capture whose `inputSlot` matches it — a lookup, not a positional pass-through — rather
    than by mapping over `raw.baseCaptures`/`raw.stepCaptures` in their own stored order. A capture
    array is only guaranteed order-INSENSITIVE-valid by `checkCaptures` (every input captured exactly
    once, as a set); nothing ties its storage order to `block.inputs`' sorted order, so a caller
    supplying captures in any other order would otherwise have this function silently bind the wrong
    tensor to the wrong `runDenseBlock` input position.

    **Store arity.** The outer store's LENGTH is checked against `c.sigs.size` — the stored table,
    the same authority the state shapes come from — immediately after the signature tie and BEFORE
    anything is allocated, read, or committed. Every slot this function touches (each capture's
    `.external slot`, each state's `destSlot`) is an index INTO that table, so a store of any other
    length is not a store for this plan: a shorter one sent the final destination loop's
    `Array.set!` out of range, which emits a panic message and returns the array UNCHANGED — an
    `.ok` result whose destination slot was never written. Equality is exact rather than
    "long enough", matching both `runDensePlan`'s `arityMismatch` boundary (whose own store is
    built at exactly `raw.tensorSigs.size` and handed here unchanged) and the signature tie above:
    a differently-sized store is evidence the caller built it against a different table, which is
    the same lie the tie rejects. -/
def runDenseScanOf {α : Type} [ops : Carrier α]
    (sigs : Array TensorSignature) (c : CheckedScanPlan) (outerStore : Array (DenseTensorOf α)) :
    Except PositionalInputError (Array (DenseTensorOf α)) := do
  unless c.storageKind == ops.kind do
    throw (.storageKindMismatch ops.kind c.storageKind)
  unless sigs == c.sigs do throw (.signatureContextMismatch c.sigs sigs)
  unless outerStore.size == c.sigs.size do
    throw (.storeArityMismatch c.sigs.size outerStore.size)
  let raw := c.raw
  let mut states : Array (DenseTensorOf α) := raw.states.map (fun st =>
    let sig := c.sigs.getD st.destSlot { shape := #[], dtype := .f64 }
    let init := match st.initValue with
      | .zero => ops.zero
      | .negInf => ops.negInf
      | .posInf => ops.posInf
    { shape := sig.shape.toList, data := Array.replicate (sig.shape.toList.foldl (· * ·) 1) init })
  let baseExternalInputs ← raw.baseBlock.inputs.mapM (fun inputSlot =>
    match raw.baseCaptures.find? (fun cap => cap.inputSlot == inputSlot) with
    | none => throw (.missingSlot inputSlot raw.baseCaptures.size)  -- checkCaptures: every input captured
    | some cap => match cap.source with
      | .external slot => pure (outerStore.getD slot { shape := [], data := #[] })
      | .state _ => throw (.missingSlot inputSlot raw.baseCaptures.size))  -- checkCaptures: no base state
  let baseStore ← runDenseBlockOf c.checkedBase [] baseExternalInputs
  for w in c.baseWrites do
    let target := states.getD w.stateIndex { shape := [], data := #[] }
    states := states.set! w.stateIndex (commitWrite ops.zero target w baseStore [])
  let domainSize := mixedRadixDomainSize c.stepExtents
  for r in [0 : domainSize] do
    let q := mixedRadixUnrank c.stepExtents r
    let oldStates := states
    let stepInputs ← raw.stepBlock.inputs.mapM (fun inputSlot =>
      match raw.stepCaptures.find? (fun cap => cap.inputSlot == inputSlot) with
      | none => throw (.missingSlot inputSlot raw.stepCaptures.size)  -- checkCaptures: every input captured
      | some cap => match cap.source with
        | .external slot => pure (outerStore.getD slot { shape := [], data := #[] })
        | .state si => pure (oldStates.getD si { shape := [], data := #[] }))
    let ctx : List Int := q.toList.map Int.ofNat
    let stepStore ← runDenseBlockOf c.checkedStep ctx stepInputs
    let mut nextStates := states
    for w in c.stepWrites do
      let target := nextStates.getD w.stateIndex { shape := [], data := #[] }
      nextStates := nextStates.set! w.stateIndex (commitWrite ops.zero target w stepStore ctx)
    states := nextStates
  let mut result := outerStore
  for h : si in [0 : raw.states.size] do
    result := result.set! raw.states[si].destSlot (states.getD si { shape := [], data := #[] })
  return result

/-- The binary64 scan door, `Float`; the storage-kind guard (first, before the signature tie) is the
    one in `runDenseScanOf`. -/
def runDenseScan (sigs : Array TensorSignature) (c : CheckedScanPlan) (outerStore : Array DenseTensor) :
    Except PositionalInputError (Array DenseTensor) :=
  runDenseScanOf sigs c outerStore

/-- The binary32 scan door: the same worker over `Float32`, native state and per-state `initValue`
    initialization (`+0`, or the binary32 `0xff800000`/`0x7f800000` `0_K` its `Carrier` names). -/
def runDenseScan32 (sigs : Array TensorSignature) (c : CheckedScanPlan)
    (outerStore : Array DenseTensor32) : Except PositionalInputError (Array DenseTensor32) :=
  runDenseScanOf sigs c outerStore

end LeanNCD.Eval.Plan
