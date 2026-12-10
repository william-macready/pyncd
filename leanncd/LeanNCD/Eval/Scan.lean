import LeanNCD.Eval.Contract
import LeanNCD.Eval.Error
import LeanNCD.Eval.Nonlin
import LeanNCD.Eval.Slots
import LeanNCD.Eval.SizeSolve
import LeanNCD.DSL.Pipeline.Types
namespace LeanNCD.Eval
open Std

/-- All iteration slots `(uid, position)` of a base/recur stmt, in slot order
    (ascending position). One entry per `.iterAt`/`.iterNext` slot — multi-axis scans yield
    several. -/
def iterSlotPositions (s : Stmt) : List (UID × Nat) :=
  s.iterInfo.map (fun it => (it.axis.uid, it.pos))

/-- Cartesian product of a list of index ranges → list of tuples (each tuple a `List Nat`), in
    reverse-lexicographic order (last axis slowest). This order is a linear extension of the
    componentwise ≤ order, so a cell writing at `+1` on every advancing axis (reading only cells at
    offset ≤ 0 — the causality guarantee) always sees its dependencies already computed. -/
def cartesianList : List (List Nat) → List (List Nat)
  | []      => [[]]
  | r :: rs => (cartesianList rs).flatMap (fun tail => r.map (fun x => x :: tail))

/-- Normalized nonzero LHS source axes for scan-scatter computation, de-duplicated by UID in
    first-seen order. Raw canceled axes remain sizing obligations through `LHSSlot.outExtent`, but
    they are contractions rather than dense output coordinates. -/
def scanScatterSourceAxes (slots : List LHSSlot) : List AxisSpec :=
  (slots.flatMap (fun sl =>
    let rawAxes :=
      (IdxExpr.traverseAxes (f := ConstL (List AxisSpec)) (fun a => ⟨[a]⟩) sl.outIdx).run
    let (_, coeffs) := idxAffineForm sl.outIdx
    let normalized := SizeSolve.normalizeCoeffs coeffs
    rawAxes.filter (fun a => normalized.any (fun (_, u) => u == a.uid)))).foldl
    (fun acc a =>
      if acc.any (fun seen => seen.uid == a.uid) then acc else acc ++ [a]) []

/-- The extent a step-local scratch scatter's image must stay within, per dimension: the DECLARED
    extent (the size of the declared axis, when it has one), else the slots' own derived extent
    (`derived`, the shape the scatter is placed onto). A scratch's shape is derived from its own
    slots, so without this limit an image WIDER than the declaration was silently truncated by the
    reads of the declared extent; the top-level twin is refused by size inference
    (`axis size conflict`). An image NARROWER than the declaration stays legal (the uncovered cells
    hold the identity). Shared by the reference (`checkScratchScatters`) and the checked plan
    (`compileScan`), so the two refuse the same programs. -/
def scratchImageLimit (decl : Option Decl) (sizes : HashMap UID Nat) (derived : List Nat) : List Nat :=
  match decl with
  | some (.tensor _ axes) | some (.typedTensor _ _ axes) =>
      if axes.length == derived.length then
        (axes.zip derived).map (fun (a, n) => (sizes[a.uid]?).getD n)
      else derived
  | _ => derived

/-- Evaluate ONE stmt with a SET of iteration axes pinned (`seed : uid ↦ value`), over its
    remaining dense source axes, returning `(name, slice)`. Reads gather from `env`, which holds the
    partial state at ALL iterations, so a read `G[…,l]` works. The seeded axes are pinned via
    `evalAssignSeeded`. A scatter is computed as a plain projection over its non-seeded LHS source
    axes; its original affine slots are used only later, when placing the completed dense slice.

    The slice's axes are the NON-seeded free slots in slot order (see `evalAssignSeeded`), so the
    softmax/normalize reduction axis is the position of the output slot marked `m.` (the norm flag
    lives on the output slot — see `normAxisUidOf`) within that slice-axis list. This holds uniformly
    whether or not the stmt is itself a scan-state; pinned by the `!seed.contains ·` filter, which
    drops every seeded axis exactly as `evalAssignSeeded` does.

    The storage refusal (`rejectUnsupportedStorage`, `Contract.lean`) is installed at the ENTRY for
    the same reason it is on `evalPlain`: the `.scatter` arm reaches its own
    `unsupportedScatterNonlin` check and rebuilds its slots before delegating, so an f32 scatter
    would otherwise be reported as a nonlinearity failure rather than a dtype one.

    `maskContext` (default empty) binds axes outside the slice for a `where` mask: a scan STEP
    statement passes its live step `seed`, so a mask over the scan axis reads the current step. A
    BASE statement passes nothing, so a mask over its pinned axis reads coordinate 0, exactly as the
    checked plan's base block (rank-0 mask, empty pins) does. -/
def evalStmtSliceSeeded (decls : List Decl) (env : HashMap String DenseTensor) (sizes : HashMap UID Nat)
    (seed : HashMap UID Int) (s : Stmt) (maskContext : HashMap UID Int := {}) :
    Except EvalError (String × DenseTensor) := do
  rejectUnsupportedStorage decls (stmtStorageNames s)
  -- Marker agreement covers the scatter arm too, which never reaches `resolveNonlin`.
  match s with
  | .assign nm slots rhs | .scatter nm slots rhs => checkNormMarkers nm rhs.nonlin slots
  | .recurMorphism .. => pure ()
  match s with
  | .assign nm slots rhs =>
      let (_, slice) ← evalAssignDtypedSeeded decls env sizes seed nm slots rhs
      let sliceUids := (slots.filterMap (·.axisUID?)).filter (fun u => ! seed.contains u)
      let rn ← resolveNonlin rhs.nonlin slots sliceUids
      return (nm, applyNonlin rn sliceUids slice maskContext)
  | .scatter nm slots rhs =>
      if rhs.nonlin ≠ Nonlin.identity then
        throw (.unsupportedScatterNonlin nm)
      let sourceAxes := (scanScatterSourceAxes slots).filter (fun a => ! seed.contains a.uid)
      evalAssignDtypedSeeded decls env sizes seed nm (sourceAxes.map LHSSlot.free) rhs
  | .recurMorphism _ _ _ => throw (.invalidScanNode .onlyAssignInSlice)

/-- Full persistent-state shape for one scan statement. Iteration slots retain their declared
    history extent; every other slot uses the shared scatter-output extent rule. -/
def scanStateShape (sizes : HashMap UID Nat) (slots : List LHSSlot) :
    Except EvalError (List Nat) :=
  slots.mapM (fun sl => match sl with
    | .iterAt a _ | .iterNext a =>
        match sizes[a.uid]? with
        | some n => pure n
        | none   => throw (.shape (.unsizedAxis a.uid (.scanIteration a.name)))
    | _ =>
        match sl.outExtent (fun u => sizes[u]?) with
        | some n => pure n
        | none   => throw (.shape (.unsizedScatterOutput sl)))

/-- Place a completed dense source slice into a persistent scan state. Ordinary assignments retain
    their slot-order source basis; scatters use their first-seen LHS source-axis basis. In both cases
    every original LHS expression is evaluated only after RHS contraction has produced `slice`.

    Like the top-level `evalScatter` (S3a, B6; scatter-geometry F3-a closed the scan-local gap): a write
    ⊕-folds into its cell with the STATE's own `Combine` (`stateCombine` in `evalScan`: real `+`,
    boolean `∃`, tropical `max`/`min`), and a write that lands outside `out` is an ERROR
    (`scatterWriteOutOfRange`), never a silent skip or an overwrite. A cell starts at the state's
    `0_K`. A cell whose bits still equal `0_K` is untouched and the write COPIES onto it. That is
    value-equivalent to `⊕` from `0_K` except for the sign of a zero (real sort: `0.0 + -0.0 = +0.0`),
    and it keeps the reference bit-identical to the checked path, which copies a single write; every
    later write to the cell is folded with `⊕`, except that a cell whose written value is bitwise
    `0_K` still looks untouched, so the next write copies (value-equivalent: `0_K ⊕ w = w`).

    The checked scan path admits only injective, in-range placements (`multiAxisScatterLhs`,
    `duplicateAxisInLhs`, `classifyWriteRow`), so for the programs both backends accept (audited, not
    proved) a cell is written at most once; a zero scale is refused up front by `checkScanStructure`
    (zero-scale write rule). Only hand-built programs that the checked path refuses reach a collision
    here, and they now sum. In-call collisions (one call writes a cell twice): a slot naming two source
    axes such as `S[j+q]` (`multiAxisScatterLhs`), and a repeated axis UID in an `.assign`
    (`duplicateAxisInLhs`). Cross-call collisions (two calls write the same cell): a step that writes
    the cell it reads, `S[l] := S[l]·X` (the pipeline refuses it with `scanProjectionUnsupported`),
    and a 2-D scan whose state omits an advancing axis (refused by `inconsistentScanAxes` and
    `advancingAxisNotInLhs`), whose sum depends on the loop order. A CONSTANT slot never reaches this
    write: the reference refuses it first (`checkStatePlacements`, `affineWithoutSource`,
    `scanWriteRowNotAdmitted`), because the slot names no source axis. A slot count that differs from
    the state's rank also raises `scatterWriteOutOfRange` (the pipeline refuses it with `rankMismatch`;
    the error message names the top-level scatter, a known wart). Hand-built out-of-range scan writes
    (negative base or bias, `ScanCompileTest` `s6NegBase` and `s6NegBiasBase`) are refused by the
    checked path and are now an error in the reference too. -/
def writeScanStmtSlice (c : Combine) (nm : String) (out : DenseTensor) (seed : HashMap UID Int)
    (s : Stmt) (slice : DenseTensor) : Except EvalError DenseTensor :=
  let sliceUids : List UID := match s with
    | .assign _ slots _ =>
        (slots.filterMap LHSSlot.axisUID?).filter (fun u => ! seed.contains u)
    | .scatter _ slots _ =>
        ((scanScatterSourceAxes slots).filter
          (fun a => ! seed.contains a.uid)).map AxisSpec.uid
    | .recurMorphism _ _ _ => []
  (DenseTensor.allCoords slice.shape).foldlM (fun cur scoord => do
    let coord := (sliceUids.zip scoord).foldl
      (fun m (u, v) => m.insert u (Int.ofNat v)) seed
    let outCoordZ := s.slots.map (fun sl => evalIdx coord sl.outIdx)
    if outCoordZ.length == out.shape.length &&
        (outCoordZ.zip out.shape).all (fun (z, d) => 0 ≤ z && z < (d : Int)) then
      let oc := outCoordZ.map Int.toNat
      -- A cell still at its `0_K` bits is untouched: COPY the value onto it. That equals `⊕` from `0_K`
      -- (`0_K` is the identity) except for the sign of a zero (real sort: `0.0 + -0.0 = +0.0`), and it
      -- keeps the reference bit-identical to the checked path, which copies a single write. No
      -- written-mask is kept, so a cell whose WRITTEN value is bitwise `0_K` still looks untouched and
      -- the next write COPIES over it; that is value-equivalent (`0_K ⊕ w = w`).
      let v := slice.get! scoord
      let prev := cur.get! oc
      pure (cur.set! oc (if prev.toBits == c.unit0.toBits then v else c.combine prev v))
    else
      throw (.scatterWriteOutOfRange nm outCoordZ scoord)) out

/-- One state dimension of a base write, read off its LHS slot. This is the reference's OWN
    classification (it deliberately does not call the checked backend's `classifyWriteRow`): a
    pinned literal, a free face spanning the dimension, a positive-scale strided placement, or
    anything else (never separates two writes). -/
private inductive BaseDim
  | pinned (lit : Int)
  | face
  | strided (scale offset : Int)
  | other

private def baseDimOf : LHSSlot → BaseDim
  | .iterAt _ n => .pinned n
  | .free _ | .freeNorm _ | .iterNext _ => .face
  | .affine e =>
      let (c0, cf) := idxAffineForm e
      match SizeSolve.normalizeCoeffs cf with
      | []        => .pinned c0
      | [(c, _)]  => if c > 0 && c0 ≥ 0 then .strided c c0 else .other
      | _         => .other

/-- Whether one dimension forces two base writes apart: different pinned literals, or two strided
    placements of equal positive scale whose offsets differ modulo that scale. Everything else is
    conservatively overlapping. -/
private def baseDimsSeparate : BaseDim → BaseDim → Bool
  | .pinned a, .pinned b => a != b
  | .strided sa oa, .strided sb ob => sa > 0 && sa == sb && oa % sa != ob % sb
  | _, _ => false

/-- A base write touches a scan boundary iff the slot carrying some scan axis is `.iterAt _ 0`.
    A base that omits a scan axis from its LHS altogether is a different fault (the checked
    backend's `advancingAxisNotInLhs`) and is left alone here. -/
private def baseTouchesBoundary (axUids : List UID) (slots : List LHSSlot) : Bool :=
  let dims := axUids.map (fun u => slots.findIdx? (fun sl => sl.axisUID? == some u))
  dims.any Option.isNone ||
    dims.any (fun d? => match d?.bind (fun d => slots[d]?) with
      | some (.iterAt _ n) => n == 0
      | _ => false)

/-- Shapes 6 and 7: producers of one scan's recurrence block, counted over the WHOLE `recur` list
    in order (reads in between do not reset the count), the first repeat winning. A statement whose
    destination is a state (an assign OR a scatter) is that state's result; any other destination is
    a per-step scratch. Each may be produced once. -/
private def checkRecurProducers (scanName : String) (stateNames : List String)
    (recur : List Stmt) : Except EvalError Unit := do
  let mut results : List (String × Nat) := []
  let mut scratch : List (String × Nat) := []
  for (s, ri) in recur.zipIdx do
    let nm := s.lhsName
    if stateNames.contains nm then
      match results.lookup nm with
      | some first => throw (.duplicateStateResult scanName nm first ri)
      | none => results := (nm, ri) :: results
    else
      match scratch.lookup nm with
      | some first => throw (.duplicateScratchProducer scanName nm first ri)
      | none => scratch := (nm, ri) :: scratch

/-- Whether a slot is an affine placement with no source axis (`S[0*j, 0]`: its normalized
    coefficients are empty, so it names no output axis and writes a single fixed row). -/
private def affineWithoutSource : LHSSlot → Bool
  | .affine e => (SizeSolve.normalizeCoeffs (idxAffineForm e).2).isEmpty
  | _ => false

/-- Shapes 9 and 8: per-state geometry. Each state's placements are its base statements in `base`
    order, then its (first) result statement. For each placement, in that order:
    9. every `.affine` slot must name a source axis (`scanWriteRowNotAdmitted`; the old reference
       allocated an empty `[0, ..]` state for `S[0*j,0]`). `stmtIndex` is the position in `base`
       (`isBase`) or `recur`; `dim` is the slot's position in the LHS;
    8. its declared extents (`scanStateShape`: history extent on scan-axis slots, the shared
       LHS-slot extent elsewhere, e.g. `2*n` for a stride-2 write) must equal the FIRST
       placement's, dimension by dimension (`inconsistentStateExtent`). The old reference
       allocated each base's shape in turn, so a later base overwrote an earlier one's zeros and a
       mismatched extent silently cropped writes. This needs the inferred `sizes`, which `evalScan`
       already holds when it calls the check, so it is still raised before any state is allocated.
       Placements of different rank are skipped (the checked backend's `inconsistentStateRank`,
       not in scope). -/
private def checkStatePlacements (scanName : String) (sizes : HashMap UID Nat)
    (stateNames : List String) (base recur : List Stmt) : Except EvalError Unit := do
  for st in stateNames do
    let result := (recur.zipIdx.filter (fun (s, _) => s.lhsName == st && match s with
      | .recurMorphism .. => false
      | _ => true)).take 1
    let placements : List (Bool × Nat × Stmt) :=
      (base.zipIdx.filter (fun (s, _) => s.lhsName == st)).map (fun (s, i) => (true, i, s)) ++
      result.map (fun (s, i) => (false, i, s))
    let mut expected : Option (List Nat) := none
    for (isBase, idx, s) in placements do
      for (sl, d) in s.slots.zipIdx do
        if affineWithoutSource sl then
          throw (.scanWriteRowNotAdmitted scanName st isBase idx d)
      let shape ← scanStateShape sizes s.slots
      match expected with
      | none => expected := some shape
      | some prev =>
          if prev.length == shape.length then
            for ((p, a), d) in (prev.zip shape).zipIdx do
              if p != a then throw (.inconsistentStateExtent scanName st d p a)

/-- Shape 10: no base statement may read a scan state (the checked backend's
    `stateReadInBaseBlock`). The first offending base in `base` order wins, then its first state
    read in right-hand-side order. -/
private def checkBaseReads (scanName : String) (stateNames : List String)
    (base : List Stmt) : Except EvalError Unit := do
  for (s, bi) in base.zipIdx do
    for (rn, _) in s.readFactors do
      if stateNames.contains rn then
        throw (.stateReadInBaseBlock scanName bi rn)

/-- Shape 1c: the slot discipline of a step-local SCRATCH scatter (a recurrence `.scatter` whose
    name is no state), mirroring the checked backend's refusals for its rows. Per statement in
    `recur` order, slots left to right: an `.iterAt`/`.iterNext` slot names an iteration axis the
    step seeds (`scanSeededAxisAsOutput`; checked `iterAtInStepBlock` / `orphanAdvancingResult`); an
    `.affine` slot naming no source axis, a constant `T[3, j]` or a zero scale
    (`scanWriteRowNotAdmitted`; checked `scatterOrAffineLhs`). Then the whole write image is
    range-checked STATICALLY against the scratch's DECLARED extent where its axis has a size (`scratchImageLimit`, else the
    slots' own derived extent) (`scatterWriteOutOfRange`, the first out-of-range source coordinate
    in row-major order, iteration axes at 0), as the checked backend's `scatterRangeOrFail` does at
    prepare time: the step-loop write check alone never runs when the scan takes no step (history
    extent 1). A repeated axis (`T[2*j, j]`) is a diagonal placement and is admitted here AND by the
    checked plan (`compileScan` Phase 1 skips `duplicateAxisInLhs` for a scratch scatter); a STATE
    row still refuses it. -/
private def checkScratchScatters (scanName : String) (axUids : List UID) (sizes : HashMap UID Nat)
    (denv : DeclEnv) (stateNames : List String) (recur : List Stmt) : Except EvalError Unit := do
  for (s, ri) in recur.zipIdx do
    match s with
    | .scatter nm slots _ =>
        if stateNames.contains nm then continue
        for (sl, d) in slots.zipIdx do
          match sl with
          | .iterAt a _ | .iterNext a => throw (.scanSeededAxisAsOutput scanName nm false ri a.uid)
          | _ => if affineWithoutSource sl then throw (.scanWriteRowNotAdmitted scanName nm false ri d)
        let shape ← scanStateShape sizes slots
        let limit := scratchImageLimit denv[nm]? sizes shape
        let srcAxes := (scanScatterSourceAxes slots).filter (fun a => !axUids.contains a.uid)
        let seed0 : HashMap UID Int := axUids.foldl (fun m u => m.insert u 0) {}
        for sc in DenseTensor.allCoords (srcAxes.map (fun a => sizes.getD a.uid 0)) do
          let coord := (srcAxes.zip sc).foldl (fun m (a, v) => m.insert a.uid (Int.ofNat v)) seed0
          let oc := slots.map (fun sl => evalIdx coord sl.outIdx)
          unless (oc.zip limit).all (fun (z, n) => 0 ≤ z && z < (n : Int)) do
            throw (.scatterWriteOutOfRange nm oc sc)
    | _ => pure ()

/-- Static structural validation of a scan, run by `evalScan` BEFORE any state is allocated, so
    every rejection precedes evaluation. A scan with several faults reports the FIRST of these, in
    this order (it mirrors the checked backend's phase order in `Plan/Compile.lean`: recurrence
    classification, then per-state geometry, then base-block reads, then base-write placement):
    0. a non-assign base statement (`baseMustBeAssign`, hoisted here so it keeps precedence);
    1. `duplicateStateResult` / `duplicateScratchProducer`, over the `recur` list in order (the
       repeat at the lowest later index wins, whichever kind it is);
    1b. `scanSeededAxisAsOutput`, over `base` then `recur` in order: a `.free`/`.freeNorm` slot on
       an axis the reference seeds for that statement (a base's own `.iterAt` pins, any iteration
       axis of a step);
    1c. step-local scratch scatters (`checkScratchScatters`), in `recur` order;
    2. `scanWriteRowNotAdmitted` then `inconsistentStateExtent`, states in first-base order, each
       placement in turn (bases, then the result; the extent against the state's first placement,
       lowest dimension first);
    3. `stateReadInBaseBlock`, in `base` order;
    4. `baseWriteNotAtBoundary`, in `base` order;
    5. `baseWritesOverlap`, states in first-base order, then the first pair `(a, b)`, `a < b`, in
       `base` order.

    One ordering differs from the checked backend and is deliberately left so. The reduction-
    marker checks (`checkNormMarkers`) run at statement evaluation, AFTER this structure check: a
    scan with both a marker fault and a structure fault reports the structure constructor first,
    while the checked backend reports the marker fault first. -/
def checkScanStructure (scanName : String) (axes : List AxisSpec) (sizes : HashMap UID Nat)
    (denv : DeclEnv) (stateNames : List String) (base recur : List Stmt) : Except EvalError Unit := do
  let axUids := axes.map (·.uid)
  for s in base do
    match s with
    | .recurMorphism .. => throw (.invalidScanNode .baseMustBeAssign)
    | _ => pure ()
  checkRecurProducers scanName stateNames recur
  -- A `.free`/`.freeNorm` slot on an axis the reference seeds for that statement (its own base
  -- pins, any iteration axis of a step) would be dropped from the slice and written at the seed.
  for (s, bi) in base.zipIdx do
    let pins := s.slots.filterMap (fun | .iterAt a _ => some a.uid | _ => none)
    for sl in s.slots do
      match sl with
      | .free a | .freeNorm a =>
          if pins.contains a.uid then
            throw (.scanSeededAxisAsOutput scanName s.lhsName true bi a.uid)
      | _ => pure ()
  for (s, ri) in recur.zipIdx do
    for sl in s.slots do
      match sl with
      | .free a | .freeNorm a =>
          if axUids.contains a.uid then
            throw (.scanSeededAxisAsOutput scanName s.lhsName false ri a.uid)
      | _ => pure ()
  checkScratchScatters scanName axUids sizes denv stateNames recur
  checkStatePlacements scanName sizes stateNames base recur
  checkBaseReads scanName stateNames base
  for (s, bi) in base.zipIdx do
    unless baseTouchesBoundary axUids s.slots do
      throw (.baseWriteNotAtBoundary scanName s.lhsName bi)
  for st in stateNames do
    let mine := base.zipIdx.filter (fun (s, _) => s.lhsName == st)
    for (sa, ia) in mine do
      for (sb, ib) in mine do
        if ia < ib &&
            !((sa.slots.zip sb.slots).any
              (fun (x, y) => baseDimsSeparate (baseDimOf x) (baseDimOf y))) then
          throw (.baseWritesOverlap scanName st ia ib)

/-- The advancing dimensions of each state a scan publishes: for every recurrence statement that
    writes one of `stateNames` and has `iterNext` slots, the LHS positions of those slots (the
    state's history dimensions). The checked backend's `advancingDims` for the same state. -/
def scanStateAdvancingDims (stateNames : List String) (recur : List Stmt) :
    List (String × List Nat) :=
  recur.filterMap (fun s =>
    let adv := (s.iterInfo.filter (·.isRecur)).map (·.pos)
    if stateNames.contains s.lhsName && !adv.isEmpty then some (s.lhsName, adv) else none)

/-- The literal when `idx` is a PINNED read (no axis coefficient other than zero) of a state
    dimension of extent `extent` and that literal lies outside `[0, extent)`. Free and shifted
    reads (some nonzero coefficient) zero-pad out of range and return `none`. The reference keeps its
    own copy of this one-line range test rather than calling the checked plan's
    `statePinOutOfRange`: the reference does not import the plan layer. -/
def pinnedReadOutOfRange (idx : IdxExpr) (extent : Nat) : Option Int :=
  let (bias, coeffs) := idxAffineForm idx
  if coeffs.all (·.1 == 0) && (bias < 0 || bias ≥ (extent : Int)) then some bias else none

/-- A plain statement's read of a scan state at a literal outside `[0, extent)` on an advancing
    dimension is an error (`plainStatePinOutOfRange`), the reference twin of the checked backend's
    rule. The rule covers a plain statement AND the base/step statements of a LATER scan reading an
    earlier scan's state (`evalScheduled` calls this per block statement before `evalScan`; the
    constructor name predates the block case). `stateAdv` maps a published state to its advancing dimensions; `env` supplies the state's
    extents. The first offending read in right-hand-side order wins, then its lowest dimension. -/
def checkPlainStateReads (stateAdv : HashMap String (List Nat)) (env : HashMap String DenseTensor)
    (s : Stmt) : Except EvalError Unit := do
  for (rn, idxs) in s.readFactors do
    match stateAdv[rn]?, env[rn]? with
    | some advDims, some t =>
        for d in advDims do
          match idxs[d]? with
          | some idx =>
              match pinnedReadOutOfRange idx (t.shape.getD d 0) with
              | some lit => throw (.plainStatePinOutOfRange rn s.lhsName d lit (t.shape.getD d 0))
              | none => pure ()
          | none => pure ()
    | _, _ => pure ()

/-- Evaluate a ScanStmt → the scanned state tensors. Multi-axis (n-D) scans iterate the cartesian
    product of `[0 … L_a − 2]` over every advancing axis. Boundary semantics (`0_K`-default): the
    step writes only fully-advanced cells (every advancing index `+1 ≥ 1`); boundary cells (any
    advancing index `= 0`) keep the allocated state, except where an explicit base stmt pins
    a slice at index 0. Every allocated cell starts at `0_K` of the STATE's sort (S3b design §3:
    real `0`, max-plus `-∞`, min-plus `+∞`), the sort being `scanStateAlgebra` over the scan's
    own statements — so a cell no base or step ever writes reads as the state's additive identity.
    A sort-neutral statement (`scanStateStmts`) is evaluated in that same sort.

    The storage refusal (`rejectUnsupportedStorage`, `Contract.lean`) is installed at this public
    ENTRY, over every base and recurrence statement's names in `base ++ recur` order, BEFORE the
    scan-structure and iteration-extent checks below — those would otherwise report an f32 scan's
    unrelated structural or sizing defect first, and a well-formed f32 scan would never reach a
    guard at all until `evalStmtSliceSeeded` (after state allocation). -/
def evalScan (decls : List Decl) (env : HashMap String DenseTensor) (sizes : HashMap UID Nat) :
    ScanStmt → Except EvalError (List (String × DenseTensor))
  | .plain _      => .error (.invalidScanNode .plainNotHandledHere)
  | .scanPre nm _ _ => .error (.unsupportedRecurMorphism .evalScanNode nm)
  | .scan scanName axes base recur _ => do
      rejectUnsupportedStorage decls ((base ++ recur).flatMap stmtStorageNames)
      -- Sort-neutral writers adopt their destination's sort (`scanStateStmts`); the state init
      -- below reads the same sort. `rejectUnsupportedStorage` has already built this env once.
      let denv : DeclEnv ← match buildDeclEnv decls with
        | .ok e    => pure e
        | .error e => throw (.compile e)
      let (base, recur) := scanStateStmts denv base recur
      if axes.isEmpty then .error (.invalidScanNode .noIterationAxis) else
      let axUids := axes.map (·.uid)
      -- Per-axis length, in `axes` order. FAIL LOUD on an unsized iteration axis: an unspecified
      -- extent is NOT an extent of zero. The former `(sizes[u]?).getD 0` conflated the two, which
      -- made `List.range (L-1)` run no recurrence steps AND drove an unchecked `Array.set!` in the
      -- base-slice write below — so a plain surface program with no `axis l` pin
      -- (`tensor X(j); G[j,0] := X[j]; G[j,l+1] := G[j,l]`) PANICKED with "index out of bounds"
      -- instead of returning an error. Reproduced 2026-07-30; see `papers/semantic_payload_audit.md`
      -- finding #5. This reverses the `RJ6` entry in `test/Eval/Portfolio/RejectTest.lean`, which
      -- recorded "do NOT reject" without knowing the path panicked.
      -- NOTE (untested adjacent case): an axis pinned explicitly to `0` still yields `L = 0`; that is
      -- a stated intent rather than a sizing gap, and is not covered by this check.
      let Ls ← axes.mapM (fun a =>
        match sizes[a.uid]? with
        | some n => pure n
        | none   => throw (.shape (.unsizedAxis a.uid (.scanIteration a.name))))
      let stateNames := (base.map Stmt.lhsName).eraseDups
      -- A scatter into step-local SCRATCH is admitted in the real (sum) sort only, as on the
      -- checked path (`ScanCompileError.scatterScratchNotAdmitted`); a tropical or predicate one
      -- is refused.
      for s in recur do
        if !(stateNames.contains s.lhsName) then
          match s with
          | .scatter nm _ _ =>
              unless scanStateAlgebra denv (base ++ recur) nm == .real do
                throw (.invalidScanNode .onlyAssignInSlice)
          | _ => pure ()
      checkScanStructure scanName axes sizes denv stateNames base recur
      -- The state's own sort: its `unit0` allocates a cell, its `combine` is the ⊕ a write folds in.
      let stateCombine : String → Combine := fun nm =>
        combineFor decls nm (scanStateAlgebra denv (base ++ recur) nm).stateAgg
      -- 1. allocate each state tensor (every cell at the state's `0_K`, full shape) from its base slots.
      let mut work := env
      for s in base do
        match s with
        | .assign nm slots _ | .scatter nm slots _ =>
            let stateShape ← scanStateShape sizes slots
            let zeroK := (stateCombine nm).unit0
            work := work.insert nm ⟨stateShape, Array.replicate (DenseTensor.sizeOf stateShape) zeroK⟩
        | _ => throw (.invalidScanNode .baseMustBeAssign)
      -- 2. fill boundaries from base stmts: each base pins a subset of axes to their literal index
      --    and fills that slice over its free axes (e.g. `G[r,0]` fills the c=0 column for all r).
      for s in base do
        let seed : HashMap UID Int := ((s.slots).filterMap (fun
            | .iterAt a n => some (a.uid, n) | _ => none)).foldl (fun m (u, n) => m.insert u n) {}
        let (nm, slice) ← evalStmtSliceSeeded decls work sizes seed s
        let priorState := (work[nm]?).getD (DenseTensor.zeros [])
        work := work.insert nm (← writeScanStmtSlice (stateCombine nm) nm priorState seed s slice)
      -- 3. nested loop over ∏ [0 … L_a − 2]: run the recur list at each tuple; intermediates into
      --    the step env; write final state slices at (position, index+1) per advancing axis.
      let ranges := Ls.map (fun L => List.range (L - 1))
      for tup in cartesianList ranges do          -- tup : one index per axis, in `axes` order
        let seed : HashMap UID Int := (axUids.zip tup).foldl (fun m (u, v) => m.insert u (Int.ofNat v)) {}
        let mut stepEnv := work
        for s in recur do
          let (nm, slice) ← evalStmtSliceSeeded decls stepEnv sizes seed s (maskContext := seed)
          -- classify by NAME: only the allocated scan states (`stateNames`) are written into `work`.
          -- A per-step intermediate may itself carry an iteration slot (a recurrence-only
          -- destination with the same all-axis `+1` shape as a state result — nothing in the
          -- production chain manufactures this today, but a hand-built schedule still can), and it
          -- is NOT an allocated state — keep it as a raw slice in the step env only. (This is the
          -- crucial distinction from a slot-based test.)
          if stateNames.contains nm then
            let updated ← writeScanStmtSlice (stateCombine nm) nm
              ((work[nm]?).getD (DenseTensor.zeros [])) seed s slice
            work := work.insert nm updated
            stepEnv := stepEnv.insert nm updated
          else match s with
            | .scatter _ slots _ =>
                -- Scratch scatter: placed by the scan-local placement `writeScanStmtSlice` (⊕ fold,
                -- out-of-range error) onto a FRESH `0_K` tensor every step, so nothing carries
                -- across steps; its extent is the shared slot extent rule (`scanStateShape`).
                let c := stateCombine nm
                let shape ← scanStateShape sizes slots
                let fresh : DenseTensor := ⟨shape, Array.replicate (DenseTensor.sizeOf shape) c.unit0⟩
                stepEnv := stepEnv.insert nm (← writeScanStmtSlice c nm fresh seed s slice)
            | _ => stepEnv := stepEnv.insert nm slice
      -- 4. return the scanned state tensors
      return stateNames.filterMap (fun nm => (work[nm]?).map (fun t => (nm, t)))

end LeanNCD.Eval
