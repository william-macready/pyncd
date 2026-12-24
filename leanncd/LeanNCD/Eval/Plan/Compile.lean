import LeanNCD.DSL.Ast
import LeanNCD.DSL.Pipeline.Types
import LeanNCD.Eval.Plan.Error
import LeanNCD.Eval.Plan.Prepared
import LeanNCD.Eval.Plan.EvalPlan
import LeanNCD.Eval.Plan.Signature
import LeanNCD.Eval.Contract
import LeanNCD.Eval.Scatter   -- `scatterSourceAxes`: ONE definition of a scatter's source axes,
                              -- shared with the reference evaluator (see Step D's scatter branch)
import LeanNCD.DSL.Pipeline.ScheduledValidation
import LeanNCD.Eval.CollectorShape
import LeanNCD.Eval.Scan   -- `scanScatterSourceAxes`: the reference scan's scatter source basis

/-!
# Checked source compiler

Owns specialization of a `ScheduledProgram` and concrete `InputSignature` into a `PreparedPlan`:
a checked positional graph, source-name bindings and shape-inference warnings.
`prepareEvalPlan` re-establishes source invariants, checks capability and input signatures, infers
shapes over plain and scan statements, specializes in source order, checks the emitted graph, and
validates bindings, in that order. Refusals are `PlanCompileFailure`s: source, capability,
signature, shape, scan and nonlinearity errors describe the input; `invalidPlan` means the checker
rejected compiler output. Warnings are attached once after inference.

`residualizeAssignment` shares assignment lowering across top-level and scan blocks.
`compileScan` adds state/scratch classification, geometry, captures and write maps. Source-facing
scan validation precedes the independent `checkScanPlan` re-check so user errors do not masquerade
as compiler bugs.
-/

namespace LeanNCD.Eval.Plan

/-- Axis declarations (`.axis`, `.iter`) are structurally accepted regardless of use — rejection for
    scan usage happens at the `ScanStmt` check below, not at the declaring axis. `.freeNorm` usage is
    likewise checked at the `LHSSlot` check below and admitted by `checkLHSSlot` and
    `checkScanLHSSlot`; agreement with the nonlinearity is checked at compile tier. A `.predicate`
    declaration is structurally admitted: `prepareEvalPlan` derives its Boolean
    destination signature/algebra from `dtypeOfDecl` (`Signature.lean`) instead of rejecting it here. -/
def checkDecl : Decl → Except CapabilityError Unit
  | .tensor ..    => pure ()
  -- An explicit element type is decided by `isComplex`, so a FUTURE complex type fails closed here.
  -- A COMPLEX element type is a per-declaration rejection, used or not: no backend has a complex
  -- carrier. Unreachable inside `prepareEvalPlan` (Step 0's `buildDeclEnv` rejects it first, as
  -- `sourceInvariant (.unsupportedElementType …)`); reachable from a direct `capabilityPreflight`
  -- call, which must not report a complex schedule as admitted. A REAL element type is a
  -- SCHEDULE-wide question (which precision does this whole graph run in), not a per-declaration
  -- one: an f32 declaration nothing uses constrains nothing. Mixed precision is rejected by
  -- `prepareEvalPlan`'s Step 0b storage derivation, which needs the schedule-wide kind this
  -- per-declaration pass cannot see.
  | .typedTensor ty nm _ | .typedLinear ty nm _ _ =>
      if ty.isComplex then throw (.unsupportedDtype s!"{nm}: {ty.spelling} element type")
      else pure ()
  | .linear ..    => pure ()
  | .predicate .. => pure ()
  | .axis ..      => pure ()
  | .iter ..      => pure ()

/-- `.freeNorm` is admitted structurally here: a plain statement's LHS may carry a
    `·`-marked reduction axis. Whether that marker actually agrees with the statement's own
    `Nonlin` (present exactly once, only on an unmasked `.axiswise`) is NOT this checker's job — it
    needs the whole slot list against the statement's `Nonlin`, which preflight (per-slot, no
    `Nonlin` in scope) cannot see. That agreement is `resolveNonlinAxis`'s job, at compile tier. -/
def checkLHSSlot (stmtName : String) : LHSSlot → Except CapabilityError Unit
  | .free _     => pure ()
  | .freeNorm _ => pure ()
  | .iterAt a _ => throw (.unsupportedLhsSlot s!"{stmtName}: iterAt {a.name}")
  | .iterNext a => throw (.unsupportedLhsSlot s!"{stmtName}: iterNext {a.name}")
  | .affine _   => throw (.scatterOrAffineLhs s!"{stmtName}: affine LHS slot")

/-- The SCATTER-statement analogue of `checkLHSSlot`, and the one place a top-level affine LHS form is
    admitted. Deliberately a sibling rather than a relaxation of `checkLHSSlot`: that function
    serves a plain `Stmt.assign`, whose Step D destructuring (`freeUidOrFail`) genuinely has no
    meaning for an `.affine` slot, and relaxing it there would only move the same rejection later
    and strip its locator (`"{nm}: affine LHS slot"` degrades to `freeUidOrFail`'s bare `"lhs"`).
    The pairing mirrors `checkScanLHSSlot`'s own reason for existing: which rule applies is decided
    by the STATEMENT's constructor, not by inspecting the slot.

    `.free`/`.freeNorm` are admitted because a scatter's LHS need not be affine at all — a diagonal
    write (`Y[i,i] := V[i]`) is reclassified to `Stmt.scatter` by `lowerArith`'s
    `slotsBecomeScatter` on a REPEATED free axis, with no `.affine` slot anywhere. `.iterAt` and
    `.iterNext` stay rejected here because a top-level statement has no scan context; the
    scan-block sibling below admits them.

    The `.affine` arm admits every form whose destination extent this file can derive in agreement
    with both of the other two derivations of it. At top level it rejects exactly ONE shape (the
    constant slot, below); a row naming more than one source axis (`Out[i+j]`) is admitted:
    `LHSSlot.outExtent` is the exact reach, computed from the same corner
    formula as the range check, and the scan-block sibling refuses it for state writes.

    **`.affine (.const n)` (`Out[3]`) — `scatterOrAffineLhs`.** The rejection is decided on the index
    expression's own CONSTRUCTOR, deliberately, because that is precisely what the divergence turns
    on: `.const` is the single `LHSSlot.outExtent` arm that is not `bias + Σ coeff · size` — it
    answers `n + 1`, a constant COORDINATE re-read as an extent. The reference evaluator's
    `scatterOutShape` calls `outExtent` on the source slot and so gets `n + 1`; this emitter derives
    `destShape` through `scatterDestExtent`, the reconstruction `checkScatter` validates against,
    which always takes the `.affine` arm and so gets `n`. Admitting the form would ship that silent
    disagreement. `lowerArith` never lets the form through: it lowers a constant slot
    (on both the `.assign` and the `.scatter` arm) to the unit-axis placement `n + 1·u`
    (`lowerConstSlots`), whose extent both derivations agree on. This arm therefore means "a
    hand-built `ScheduledProgram` that bypassed `lowerArith` handed the preflight a raw constant"
    rather than a source-produced schedule.

    **A row naming more than one source axis (`Out[i+j]`) — `multiAxisScatterLhs`, scan-local only**
    (`multiAxisAdmitted := false`), classified by `scatterAffineClass`, which calls `idxAffineForm`
    rather than re-reading constructors. Top level admits it: the placement row already carries one
    coefficient per source axis and the extent and range checks share one corner formula.

    **A ZERO coefficient is NOT a rejection, and is not the `.const` case.** `Out[0*i]` elaborates to
    `.affine (.scale 0 i)` (`elabTLLHSSlot`'s `n*x` arm, `n = 0`), is surface-reachable, passes
    `lowerArith` (`lowerConstSlots` rewrites only `.affine (.const _)`), and is the empty-destination
    degeneracy `ScatterCheckTest` pins. Both extent derivations agree on it —
    `outExtent`'s `.scale` arm gives `0 · size = 0` and the placement-row reconstruction gives the
    same `0` — so the placement has `destShape = #[0]`, which `prepareEvalPlan` rejects with
    `ShapeError.scatterImageOutOfRange`: every write is outside the empty destination. This is why the
    `.const` test above is on the constructor and not on "the normalised coefficient list is empty":
    `normalizeCoeffs` DROPS zero coefficients (`addCoeff`), so an emptiness test conflates
    `.scale 0 i` and `.affine c₀ [(0, i)]` with `.const n` and would reject all three under a locator
    naming only the last. `CompileTest`'s `Out[0*i]` fixture and
    `ScatterCompileTest`'s zero-scale fixture pin the distinction from both ends. -/
private def checkScatterAffineExpr (multiAxisAdmitted : Bool) (stmtName : String) (e : IdxExpr) :
    Except CapabilityError Unit :=
  match scatterAffineClass e with
  | .constant => throw (.scatterOrAffineLhs s!"{stmtName}: constant affine LHS slot")
  | .multiAxis =>
      if multiAxisAdmitted then pure ()
      else throw (.multiAxisScatterLhs s!"{stmtName}: affine LHS slot")
  | .bounded => pure ()

def checkScatterLHSSlot (stmtName : String) : LHSSlot → Except CapabilityError Unit
  | .free _     => pure ()
  | .freeNorm _ => pure ()
  | .iterAt a _ => throw (.unsupportedLhsSlot s!"{stmtName}: iterAt {a.name}")
  | .iterNext a => throw (.unsupportedLhsSlot s!"{stmtName}: iterNext {a.name}")
  | .affine e   => checkScatterAffineExpr true stmtName e

/-- The scan-block scatter analogue of `checkScatterLHSSlot`. Iteration slots are meaningful inside
    a scan and are therefore admitted in addition to free and single-axis affine forms.
    Normalized multi-axis state rows are refused here. A multi-axis row can collide inside
    one statement, and the checked scan path cannot place a colliding scan-local write yet, while
    the reference sums it. The top-level sibling admits a multi-axis row. A
    RAW constant affine slot is also refused here, but a surface program never reaches this
    preflight with one: `lowerArith` (`lowerConstSlots`) rewrites it to a single-axis unit-axis row
    first, so only a hand-built schedule that bypasses `lowerArith` carries one.

    `scratch := true` (a recurrence scatter into step-local SCRATCH, not a state) admits multi-axis
    rows exactly as the top-level sibling does: scratch is placed by the top-level `ScatterPlan`
    worker, which ⊕-folds collisions. A STATE row keeps the refusal (`classifyWriteRow` unchanged); a surface multi-axis state row never reaches it, `desugarStateScatter` rewrites it to a scratch scatter plus a commit. -/
def checkScanScatterLHSSlot (stmtName : String) (scratch : Bool := false) :
    LHSSlot → Except CapabilityError Unit
  | .free _     => pure ()
  | .freeNorm _ => pure ()
  | .iterAt ..  => pure ()
  | .iterNext _ => pure ()
  | .affine e   => checkScatterAffineExpr scratch stmtName e

/-- A scatter's own nonlinearity admission. Only `.identity` is admitted, matching the reference evaluator
    exactly: `evalScatter` (`Eval/Scatter.lean`) rejects a non-identity `rhs.nonlin` outright rather
    than silently dropping it, and `checkScatterNonlin` (`DSL/Pipeline/Structural.lean`) is the
    source path's primary gate for the same rule. Step D's scatter emitter applies no nonlinearity,
    so anything admitted here would be silently erased — the precise defect the reference's own
    defensive check exists to prevent. Unlike an assignment, whose `.pointwise`/`.axiswise` the plain
    branch compiles into a real step chain (so `checkStmt` has no nonlinearity check at all). -/
def checkNonlinScatter (stmtName : String) : Nonlin → Except CapabilityError Unit
  | .identity    => pure ()
  | .pointwise _ => throw (.unsupportedNonlin s!"{stmtName}: scatter nonlinearity")
  | .axiswise .. => throw (.unsupportedNonlin s!"{stmtName}: scatter nonlinearity")

/-- One `Stmt`'s capability check: LHS slots first, then a scatter's nonlinearity.
    Assignments admit aggregation, nonlinearity and factors unchecked at this tier; scatters
    require identity nonlinearity. The first rejected sub-construct determines the category.
    Collisions fold with the destination ⊕, so there is no scatter-options check. -/
def checkStmt : Stmt → Except CapabilityError Unit
  | .assign nm slots _ => do
      for s in slots do checkLHSSlot nm s
  | .scatter nm slots rhs => do
      for s in slots do checkScatterLHSSlot nm s
      checkNonlinScatter nm rhs.nonlin

/-- The scan-context analogue of `checkLHSSlot`: inside a `.scan` node's own `base`/`recur` lists,
    `.iterAt`/`.iterNext` are the very constructors that MAKE it a scan, so both are admitted here.
    `.affine` stays rejected for an `.assign`, exactly as for a plain `.assign` (`checkLHSSlot`);
    scan `.scatter` statements use `checkScanScatterLHSSlot` instead. `.freeNorm` is
    admitted here too, identically to the top-level `checkLHSSlot`: a `·`-marked axis is a real
    output axis on a nonlinear scan statement, which `compileScan` lowers.

    Deliberately does NOT replace `checkLHSSlot`: a genuinely plain (non-scan) statement using
    `.iterAt`/`.iterNext` is `unsupportedLhsSlot`, since outside a scan node there is
    no recurrence context to give either slot a meaning. The two rules coexist; which one applies is
    decided by `checkScanStmt`'s constructor, not by inspecting the slot. -/
def checkScanLHSSlot (stmtName : String) : LHSSlot → Except CapabilityError Unit
  | .free _     => pure ()
  | .freeNorm _ => pure ()
  | .iterAt ..  => pure ()
  | .iterNext _ => pure ()
  | .affine _   => throw (.scatterOrAffineLhs s!"{stmtName}: affine LHS slot")

/-- One base/recurrence statement's capability check: the same sub-construct order `checkStmt`
    applies (LHS slots, then `agg`, then `nonlin`, then factors). Assignments
    use `checkScanLHSSlot`; scatters use `checkScanScatterLHSSlot` and the identity-only
    `checkNonlinScatter`. An assignment's `nonlin`, `agg` and factors are admitted unchecked,
    identically to `checkStmt`.

    **Necessary, not sufficient** — and deliberately so. This is applied
    uniformly to `base ++ recur`, so it does NOT check that a base statement uses `.iterAt` rather
    than `.iterNext` (or vice versa for recurrence), nor that each state has exactly one all-axis
    `.iterNext` result, nor that a `·`-marked axis agrees with the statement's `Nonlin`. Those need
    the scan's context-axis list and, for extents/geometry, inferred sizes — neither available at
    preflight — so they belong to `compileScan`'s `ScanCompileError`/`resolveNonlinAxis` tier further
    down this file, not here. -/
def checkScanBlockStmt (scratch : Bool := false) : Stmt → Except CapabilityError Unit
  | .assign nm slots _ => do
      for s in slots do checkScanLHSSlot nm s
  | .scatter nm slots rhs => do
      for s in slots do checkScanScatterLHSSlot nm scratch s
      checkNonlinScatter nm rhs.nonlin

/-- Whole-`ScanStmt` capability check. `.plain` delegates to `checkStmt`. A scan is admitted
    syntactically when it declares at least one advancing axis and every base/recurrence
    statement individually passes `checkScanBlockStmt` — `base ++ recur` in that order, so the first
    rejected statement in source order wins. -/
def checkScanStmt : ScanStmt → Except CapabilityError Unit
  | .plain s      => checkStmt s
  | .node n => do
      if n.axes.isEmpty then throw (.noAdvancingAxis n.name)
      for s in n.base do checkScanBlockStmt false s
      -- a recurrence statement whose name no base statement writes is step-local scratch.
      for s in n.recur do checkScanBlockStmt (!n.stateNames.contains s.lhsName) s

/-- Capability preflight over a whole `ScheduledProgram`: decls in order, then stmts in order, first
    failure wins. `unsupportedDtype` is thrown here only by `checkDecl`, for a complex element type.

    After the per-`ScanStmt` checks, one further pass over every source statement, including scan
    base and recurrence lists, rejects any `Stmt.assign` whose LHS `slotsBecomeScatter`
    (`unloweredScatterAssign`), REGARDLESS of dtype — such an assign is a scatter-shaped write that
    was never lowered to `Stmt.scatter`. `lowerArith` reclassifies every such assign on the source
    path, so this fires only on a hand-built `ScheduledProgram`; an unlowered scatter-shaped assign
    has no agreed semantics between the two backends, so it is refused rather than run.

    A well-formed `Stmt.scatter` is admitted whatever its destination dtype. A `predicate`/`bool`
    destination runs the Boolean `(∧, ∃)` algebra (`algebraForDest`), which agrees with the
    reference `evalScatter` (dtype-aware through `combineFor`): collisions OR, an unwritten cell is
    `0` (`BoolDestScatterTest`).

    Placed AFTER the per-statement sub-construct checks so a program violating both (e.g.
    `predicate Out(i)` with a raw constant `Out[3]` that bypassed `lowerArith`) is reported by the
    FORM error (`scatterOrAffineLhs`) rather than by the later check, preserving the
    sub-construct-first precedence the rest of this file's fixtures rely on. See the constructor
    docstring on `CapabilityError.unloweredScatterAssign` for why that form is a rejection and not
    an admission. -/
def capabilityPreflight (sched : ScheduledProgram) : Except CapabilityError Unit := do
  for d in sched.decls do checkDecl d
  for s in sched.stmts do checkScanStmt s
  -- Post-pass over the statements: a scatter-shaped `.assign` (LHS `slotsBecomeScatter`) is an
  -- UNLOWERED scatter — `lowerArith` turns every such assign into `Stmt.scatter` on the source
  -- path, so this fires only on a hand-built schedule — and is refused regardless of dtype, since
  -- neither backend agrees on an unlowered scatter-shaped assign.
  for sc in sched.stmts do
    for s in sc.sourceStmts do
      match s with
      | .scatter .. => pure ()
      | .assign nm slots _ =>
          if slotsBecomeScatter slots then
            throw (.unloweredScatterAssign s!"{nm}: scatter-shaped LHS reached as an unlowered assign")

open Std
open LeanNCD.Eval (ShapeError EvalWarning EvalError EvalFailure termAxisUIDs)

/-- A pinned literal on a scan state's ADVANCING dimension names a history slot, so outside
    `[0, extent)` it is an error rather than a zero-pad (free, shifted and non-advancing-dimension
    reads keep the pad). `statePinOutOfRange` is the pure rule. The rule covers a plain statement AND
    a LATER scan's base/step block reading an earlier scan's published state. Shared by the general `.plain` branch and the
    `.plain (.scatter …)` branch of `prepareEvalPlan`, which range-check the `AssignPlan` of the
    statement's own compute half (a read's `sourceSlot` is already an outer slot: `outerSlot` is
    `some`), and by `checkScanBlockStatePins`, whose block-local read `sourceSlot` is a capture input
    index that `outerSlot` maps to the outer slot it captures (`none`: not an outer slot). -/
private def checkPlainStatePins
    (stateSlotInfo : HashMap TensorSlot (String × Array Nat)) (stmtIdx : Nat)
    (plan : AssignPlan) (outerSlot : TensorSlot → Option TensorSlot := some) :
    Except PlanCompileCause Unit := do
  for ti in [0 : plan.terms.size] do
    let t := plan.terms.getD ti default
    for (fi, f) in t.readFactorsIndexed do
      match outerSlot f.sourceSlot >>= (stateSlotInfo[·]?) with
      | none => pure ()
      | some (stateName, advDims) =>
          for d in advDims do
            let bias := f.map.bias.getD d 0
            let extent := f.sourceShape.getD d 0
            if statePinOutOfRange (f.map.coeffs.getD d #[]) bias extent then
              throw (PlanCompileCause.scan
                (.plainStatePinOutOfRange stateName stmtIdx ti fi d bias extent))

/-- The block half of the pinned-read rule (`checkPlainStatePins`): a scan's base block and step block
    read an EARLIER scan's published state through an `.external` capture. Each block's assignments
    are checked in order (base, then step); `termIndex`/`factorIndex` index within the offending
    assignment, and `stmtIdx` is the `.scan`'s statement index. Called before this scan's own states
    enter `stateSlotInfo`, so only earlier scans' states are consulted; the scan's own states are
    `.state` captures (not `.external`), checked by `stateReadCausalGuarded`. -/
private def checkScanBlockStatePins
    (stateSlotInfo : HashMap TensorSlot (String × Array Nat)) (stmtIdx : Nat)
    (raw : RawScanPlan) : Except PlanCompileCause Unit := do
  for (blk, caps) in [(raw.baseBlock, raw.baseCaptures), (raw.stepBlock, raw.stepCaptures)] do
    let outer (s : TensorSlot) : Option TensorSlot :=
      (caps.find? (·.inputSlot == s)).bind (fun c =>
        match c.source with | .external g => some g | .state _ => none)
    for step in blk.steps do
      -- A scratch scatter's reads live in its `compute` half (`BlockStep.assign?` is `none` for it).
      let a? := match step with | .scatter s => some s.compute | _ => step.assign?
      if let some a := a? then
        checkPlainStatePins stateSlotInfo stmtIdx a outer

/-- External names in first-seen-read order, DERIVED from `sched.stmts` (reads minus produced) by
    the shared `orderedExternalNames` (`DSL/Pipeline/ScheduledValidation.lean`) — the same calculation
    `schedule` caches into `ScheduledProgram.extNames`.

    It is deliberately NOT filtered through `sched.extNames`: that field is a cached pipeline
    product, and a hand-built schedule can present a missing entry (the read would then never be
    allocated an input slot, and `resolveSource`'s `getD` would silently resolve it to slot ZERO —
    aliasing a same-shaped input) or an extra one (a signature demanded for a name nothing reads).
    A direct schedule must behave exactly like the structurally equivalent source-produced one.
    `sched.extNames` is retained for compatibility; this preparation path is no longer one of its
    consumers.

    **Precondition: `sched.stmts` is in producer-before-consumer order.** "Reads minus produced" does
    not look at WHERE a name is produced, so on an out-of-order list a read whose producer comes
    later is classified internal — no input slot, no signature — and `resolveSource` then aliases it
    to slot zero. `prepareEvalPlan`'s Step 0 rejects such a list (`isTopoOrdered` ⇒
    `sourceInvariant (.cyclicDataflow …)`) before this function is ever called on it. -/
def orderedExtNames (sched : ScheduledProgram) : List String :=
  orderedExternalNames sched.stmts

/-- The retained placement axis of a plain statement's LHS slot — `.free` and
    `.freeNorm` alike (a `·`-marked axis is a real output axis;
    `resolveNonlinAxis` is what checks its marking agrees with the statement's `Nonlin`, not this
    function). `.iterAt`/`.iterNext`/`.affine` remain unreachable post-preflight **at this
    function's only call site**, `prepareEvalPlan`'s PLAIN-statement branch: `checkLHSSlot`
    (Step A) already rejects them for a plain statement (`iterAt`/`iterNext` via
    `unsupportedLhsSlot`, `affine` via `scatterOrAffineLhs`) before `prepareEvalPlan` ever calls
    this. Deliberately NOT reused by `compileScan`: inside a scan block `.iterAt`/`.iterNext` are
    admitted (`checkScanLHSSlot`) and carry real meaning, so a scan's LHS slots are destructured
    there against the scan's own context axes rather than collapsed to "free UID or fail". Kept
    total for the same reason as `assignPartsOrFail` below. -/
private def freeUidOrFail (context : String) : LHSSlot → Except CapabilityError UID
  | .free a => pure a.uid
  | .freeNorm a => pure a.uid
  | .iterAt .. | .iterNext _ => throw (.unsupportedLhsSlot context)
  | .affine _ => throw (.scatterOrAffineLhs context)

/-- The `.scatter` arm is unreachable for this helper's top-level plain-assignment caller:
    `compileSteps` matches scatters first and hands them to the scatter emitter.
    Scan blocks use `scanPartsOrFail` instead.

    Kept total (rather than assuming `.assign` via a partial match) so a future `Stmt` constructor is
    a compile error here, not a silent fallthrough. -/
private def assignPartsOrFail (context : String) : Stmt →
    Except CapabilityError (String × List LHSSlot × RHSExpr)
  | .assign nm slots rhs => pure (nm, slots, rhs)
  | .scatter .. => throw (.scatterOrAffineLhs context)

private def scanPartsOrFail (context : String) : Stmt →
    Except CapabilityError (String × List LHSSlot × RHSExpr × Bool)
  | .assign nm slots rhs => pure (nm, slots, rhs, false)
  | .scatter nm slots rhs => pure (nm, slots, rhs, true)

/-- The output axes a scan LHS places, per slot ascending UID (`slotsPlacedUids`): these are the
    columns of the placement rows. -/
private def scanOutputUids (slots : List LHSSlot) : List UID := slotsPlacedUids slots

/-- The axes the `duplicateAxisInLhs` check counts: the output axes plus the iteration axes. -/
private def scanPlacementUids (slots : List LHSSlot) : List UID :=
  slots.flatMap (fun sl => match sl.view with
    | .iterAt u _ | .iterNext u => [u]
    | v => v.placedUids)

private def scanPlacementRows (ctxUids outputUids : List UID) (isBase : Bool)
    (slots : List LHSSlot) : Array (Array Int) × Array Int :=
  let contextWidth := if isBase then 0 else ctxUids.length
  let width := contextWidth + outputUids.length
  let rows := slots.map (fun sl =>
    match sl with
    | .iterAt _ lit => (Array.replicate width 0, lit)
    | .iterNext a =>
        let i := (ctxUids.findIdx? (· == a.uid)).getD 0
        ((Array.range width).map (fun p => if p == i then 1 else 0), 1)
    | .free _ | .freeNorm _ | .affine _ =>
        let (row, bias) := idxToRow outputUids sl.outIdx
        let ctxPrefix := if isBase then #[] else Array.replicate contextWidth 0
        (ctxPrefix ++ row.toArray, bias))
  (rows.map (·.1) |>.toArray, rows.map (·.2) |>.toArray)

/-- One top-level scatter's placement map AND destination extent, in LHS-slot order: the scatter
    analogue of `freeUidOrFail`, and deliberately not an extension of it. A plain assignment's slot
    list collapses to ONE retained axis UID per slot (`freeUidOrFail`); a scatter's collapses to one
    coefficient ROW per slot over the whole source basis, plus the extent that row implies — a
    different shape of computation over the same list.

    `srcUids` is the source iteration basis (`scatterSourceAxes`), so row position `k` is the
    coefficient of `srcUids[k]` — the same column order `residualizeAssignment` gives the compute
    half's `outputShape`, which is what makes `outCoeffs · sourceCoordinate + outBias` meaningful.
    Rows come from `idxToRow`, the same affine-lowering primitive every read row in this file uses,
    so a placement coordinate and a read coordinate over the same basis agree by construction.

    **The extent comes from `scatterDestExtent` (`Check.lean`), which calls `LHSSlot.outExtent` —
    the ONE home of the `scale · n + offset` convention.** No arithmetic of that shape is restated
    here, and `LHSSlot.outExtent` is deliberately NOT called on the source slot directly: the
    reconstruction `checkScatter` will validate this plan against is `scatterDestExtent`'s, so
    deriving `destShape` any other way could disagree with the very checker that has to accept it —
    a `scatterDestExtentMismatch` reported through the compiler-bug channel. Going through the
    checker's own derivation makes the two agree by construction rather than by coincidence.

    Fails loud on an unsized source axis rather than defaulting the extent to `0`, which would
    silently produce an empty destination tensor. `ShapeError.unsizedScatterOutput` is the same
    constructor the reference evaluator's `scatterOutShape` (`Eval/Eval.lean`) raises for the same
    condition, carrying the same offending slot. Unreachable in practice — `srcShape` is built from
    `srcUids` by `resolveSizeOrFail`, so every row position it indexes is present — and kept for the
    same reason the reference keeps it. -/
private def scatterPlacementOrFail (srcUids : List UID) (srcShape : Array Nat)
    (slots : List LHSSlot) : Except ShapeError (Array (Array Int) × Array Int × Array Nat) := do
  let mut coeffsAcc : Array (Array Int) := #[]
  let mut biasAcc : Array Int := #[]
  let mut shapeAcc : Array Nat := #[]
  for sl in slots do
    let (row, bias) := idxToRow srcUids sl.outIdx
    let rowA := row.toArray
    match scatterDestExtent srcShape rowA bias with
    | some n =>
        coeffsAcc := coeffsAcc.push rowA
        biasAcc := biasAcc.push bias
        shapeAcc := shapeAcc.push n
    | none => throw (.unsizedScatterOutput sl)
  return (coeffsAcc, biasAcc, shapeAcc)

/-- The source-facing out-of-range placement rejection. A scatter write outside the destination
    is a user error in both backends; `checkScatterCore` rejects the same placements at Step E, but
    there the failure would travel as `invalidPlan`, the compiler-bug channel. This reports it first,
    as `ShapeError.scatterImageOutOfRange` naming the tensor and destination dimension, using the
    SAME rule (`scatterRangeViolation`) so the Step E check stays an unreachable safety net. -/
private def scatterRangeOrFail (nm : String) (srcShape : Array Nat)
    (coeffs : Array (Array Int)) (bias : Array Int) (destShape : Array Nat) :
    Except ShapeError Unit :=
  match scatterRangeViolation srcShape coeffs bias destShape with
  | some (d, lo, hi, extent) => throw (.scatterImageOutOfRange nm d lo hi extent)
  | none => pure ()

/-- First UID that recurs later in the list. Mirrors `Prepared.lean`'s `firstDuplicateName` and
    `Block.lean`'s `firstDuplicateSlot` (same shape, different element type) so a duplicate-axis
    rejection can name the offending axis rather than merely reporting that one exists. -/
private def firstDuplicateUID : List UID → Option UID
  | [] => none
  | u :: rest => if rest.contains u then some u else firstDuplicateUID rest

/-- Fail loud on an unsized axis rather than defaulting to 0 — a naive `sizes[uid]?.getD 0` would
    silently produce a wrong-shaped (usually zero-extent) plan on a program the legacy evaluator
    correctly fails on. -/
private def resolveSizeOrFail (sizes : HashMap UID Nat) (site : UnsizedAxisSite) (uid : UID) :
    Except ShapeError Nat :=
  match sizes[uid]? with
  | some n => pure n
  | none => throw (.unsizedAxis uid site)

/-- Fold every pinned axis's contribution into `row`'s bias and drop it from both the coefficient
    row and the basis, preserving the relative order of the remaining positions. `row` must be
    `idxToRow basis e` for some `e` — one coefficient per `basis` position.
    `residualizeAssignment` uses this for both empty-pin plain statements and pinned scan bases. -/
private def substitutePins (pins : HashMap UID Int) (basis : List UID) (row : List Int × Int) :
    List Int × Int :=
  let (coeffs, bias) := row
  let indexed := basis.zip coeffs
  let extraBias := indexed.foldl (fun acc (u, c) => acc + (pins[u]?).getD 0 * c) 0
  let residualCoeffs := indexed.filterMap (fun (u, c) => if (pins[u]?).isSome then none else some c)
  (residualCoeffs, bias + extraBias)

/-- Pin substitution sanity check: pinning `u := 5` into
    `7 + 2u - 3v + 4u` over basis `[u, v]` leaves residual basis `[v]`, coefficient row `[-3]`
    (`2 + 4 = 6` on `u`, dropped), bias `7 + 6·5 = 37`. -/
private def pinCheckU : AxisSpec := { name := "u", uid := 9001 }
private def pinCheckV : AxisSpec := { name := "v", uid := 9002 }
#guard substitutePins (({} : HashMap UID Int).insert pinCheckU.uid 5) [pinCheckU.uid, pinCheckV.uid]
    (idxToRow [pinCheckU.uid, pinCheckV.uid]
      (.affine 7 [(2, pinCheckU), (-3, pinCheckV), (4, pinCheckU)]))
  == ([-3], 37)

/-- The private recursive `PredArith → PosPredArith` half of the shared predicate-lowering core.
    Each `.embed`ded source `IdxExpr` becomes a positional affine leaf: `idxToRow basis e` densifies
    it over the ordered `basis` (one coefficient per basis position), then `substitutePins` folds
    every pinned axis into the leaf bias and drops its column — the very arithmetic a `.read` factor's
    affine row uses in `residualizeAssignment` below, so a predicate coordinate and a read coordinate
    over the same basis agree by construction. The produced `PosAffine` is UID-free: it carries only
    positional coefficients, never an `AxisSpec`/UID/axis name. Reached only through
    `lowerFactorPredicate` and `lowerMaskPredicate`, never directly. -/
private def lowerPredArithPos (pins : HashMap UID Int) (basis : List UID) :
    PredArith → PosPredArith
  | .embed e =>
      let (coeffs, bias) := substitutePins pins basis (idxToRow basis e)
      .affine { coeffs := coeffs.toArray, bias }
  | .mul a b => .mul (lowerPredArithPos pins basis a) (lowerPredArithPos pins basis b)
  | .iabs a => .iabs (lowerPredArithPos pins basis a)

/-- The private recursive `BoolExpr → PosBoolExpr` core: the single lowering shared by
    `lowerFactorPredicate` (factor policy: `context ++ output ++ reduction`, real pins) and
    `lowerMaskPredicate` (mask policy). Both entry points build the ordered `basis` and `pins` and
    then hand off here; no compiler call site reaches this core (or `lowerPredArithPos`) directly.
    Structural over the Boolean connectives, delegating every arithmetic operand to
    `lowerPredArithPos`; the `RelOp` label is preserved verbatim, so identity by basis position is the
    only place UIDs are resolved. -/
private def lowerBoolExprPos (pins : HashMap UID Int) (basis : List UID) :
    BoolExpr → PosBoolExpr
  | .rel op a b => .rel op (lowerPredArithPos pins basis a) (lowerPredArithPos pins basis b)
  | .and a b => .and (lowerBoolExprPos pins basis a) (lowerBoolExprPos pins basis b)
  | .or a b => .or (lowerBoolExprPos pins basis a) (lowerBoolExprPos pins basis b)
  | .not a => .not (lowerBoolExprPos pins basis a)
  | .ieq a b => .ieq (lowerPredArithPos pins basis a) (lowerPredArithPos pins basis b)

/-- Factor-policy predicate lowering — one of the TWO public entry points to the private
    `BoolExpr → PosBoolExpr` core (`lowerBoolExprPos`); the other is `lowerMaskPredicate`,
    which reuses the same core with the mask policy (local non-seeded output basis, empty pins; the
    scan-step site appends the enclosing scan's iteration-axis uids (`contextUids`) after the
    output uids). The factor policy is `context ++ output ++ reduction` with the real pins folded into every leaf
    — the SAME ordered basis `residualizeAssignment` builds for that term's `.read` factors, so the
    caller passes its already-derived `basisUids` here rather than this function re-deriving it from
    a `ProdTerm`. Identity is by basis position (via `idxToRow`), never by axis name — two
    same-named axes with distinct UIDs occupy distinct basis positions. -/
def lowerFactorPredicate (pins : HashMap UID Int) (basisUids : List UID) (pred : BoolExpr) :
    PosBoolExpr :=
  lowerBoolExprPos pins basisUids pred

/-- Mask-policy predicate lowering — the SECOND public entry point to the private
    `BoolExpr → PosBoolExpr` core (`lowerBoolExprPos`), beside `lowerFactorPredicate`. The mask
    policy is a LOCAL NON-SEEDED OUTPUT basis (`outputUids`, the statement's `.free`/`.freeNorm`
    axes — a seeded `.iterAt`/`.iterNext` scan axis is deliberately NOT among them) with EMPTY pins,
    BOTH supplied INTERNALLY here: a caller passes only its non-seeded output UIDs and the source
    mask `BoolExpr`, and so cannot inject factor context or base pins the way `lowerFactorPredicate`
    does. Consequences pinned by fixtures: a UID absent from the basis (a seeded scan axis)
    densifies to no column (`idxToRow`), so it evaluates as coordinate 0 at every step; that holds
    for base and top-level masks (empty context), while at the scan-step site the context UIDs ARE in
    the basis and evaluate as the live step coordinate; and every
    output axis — including an eliminated `.free`/`.freeNorm` reduction axis — keeps its own column,
    so the mask sees its ACTUAL enumerated coordinate, never zero. Identity is by basis position.
    `contextUids` (default empty) extends the basis AFTER the output axes: a scan STEP statement
    passes its enclosing scan's iteration-axis UIDs in block-context order, so a mask over the live
    scan axis reads the step coordinate (the plan's `maskContextRank`) instead of coordinate 0. -/
def lowerMaskPredicate (outputUids : List UID) (mask : BoolExpr) (contextUids : List UID := []) :
    PosBoolExpr :=
  lowerBoolExprPos ({} : HashMap UID Int) (outputUids ++ contextUids) mask

/-- Select the checked contraction algebra a source statement's aggregation op compiles to. `sum`
    is real sum-product; `max`/`min` are the tropical semirings max-plus / min-plus
    (`⊗ = +` with identity `0`; `⊕` = NaN-propagating `max`/`min` with identity `−∞`/`+∞`), matching
    the reference `Combine.max`/`Combine.min`. The `zeroPad` out-of-bounds pad of a bare read is
    the algebra's `reduceId` (0_K: `-inf` for max-plus, `+inf` for min-plus); a unary read pads with `0` (then applies its function) in a real or Boolean statement, and with that same 0_K, unapplied, in a tropical one. -/
def algebraForAgg (agg : AggOp) : ContractionAlgebra := ContractionAlgebra.ofSort .f64 agg.algebra

/-- The binary32 counterpart of `algebraForAgg`: the same three aggregations over the `f32` algebra
    table (`admittedAlgebrasF32`, `Check.lean`), whose identities are `ScalarConst.f32` bit patterns.
    A separate function rather than a dtype parameter on `algebraForAgg` so each table stays
    independently readable against `checkAssignF32`'s own admission list. -/
def algebraForAggF32 (agg : AggOp) : ContractionAlgebra := ContractionAlgebra.ofSort .f32 agg.algebra

/-- Select the checked contraction algebra a destination compiles to: the
    DESTINATION's dtype (`dtypeOfDecl`, `Signature.lean`) selects the algebra, not any source
    factor's — a `bool` destination always compiles to `admittedAlgebraBool` regardless of `agg`
    (`checkPredicateOutput`, re-established at `prepareEvalPlan`'s Step 0, already forces a predicate
    destination's own statement to carry `agg = .sum`, so `agg` genuinely never disagrees for one);
    an `f64` destination selects `algebraForAgg agg`, and an `f32`
    destination selects the corresponding BINARY32 algebra
    (`algebraForAggF32`), never the `f64` one. That arm is the single point where a homogeneous-f32
    schedule's real algebra is chosen; selecting `algebraForAgg` there would build an `AssignPlan`
    carrying `.f64` identities under an `.f32` destination, which `checkAssignF32` then rejects as
    `algebraNotAdmitted` at Step E — the compiler-bug channel — rather than executing it, but the
    honest fix is to select the right table here. `residualizeAssignment` calls it with its destination's
    dtype, so every `AssignPlan` it builds carries the destination's algebra (the sort is
    `SortAlgebra.select`, the priority the reference's `combineFor` shares: annotation first).

    The `.bool` arm is reached from the scatter branch with a `bool` destination too: a
    `predicate`-declared scatter destination runs `admittedAlgebraBool`, matching the reference's
    `Combine.bool`. -/
def algebraForDest (destDtype : ScalarDType) (agg : AggOp) : ContractionAlgebra :=
  ContractionAlgebra.ofSort destDtype (SortAlgebra.select (destDtype == .bool) agg)

/-- Where a statement sits for `residualizeAssignment`: its scan context (empty outside a scan step),
    its output (retained) basis and its validated pins. -/
structure ResidualSite where
  contextUids  : List UID := []
  contextShape : Array Nat := #[]
  outputUids   : List UID
  pins         : HashMap UID Int := {}

/-- The destination `residualizeAssignment` fills: an already-allocated slot, its shape and its dtype
    (which selects the algebra and the real -> bool read cast). -/
structure ResidualDest where
  slot  : TensorSlot
  shape : Array Nat
  dtype : ScalarDType

/-- The common per-statement assignment residualization core: given a
    statement's scan context (empty outside a scan step), its output (retained) basis, validated
    pins, a source-name-to-`(slot, shape)` resolver, and an already-allocated destination
    slot/shape/dtype (the dtype selects the plan's algebra, `algebraForDest`), lower the statement's
    terms into an `AssignPlan`. Each
    term's basis is `context ++ output ++ reduction`, where `reduction` is THAT TERM's own
    contracted axes (`termAxisUIDs` minus context/output — per-term, not per-statement, exactly as
    `prepareEvalPlan`'s Step D always computed it) with any pinned axis substituted out via
    `substitutePins`.

    Constructs only the `AssignPlan` value. It deliberately does NOT touch the caller's name
    environment (`slotOf`/`tensorSigsAcc`/`materializedAcc`): the plain-assignment caller below and
    scan base/step callers publish produced names under different rules (a scan
    step's coupled-state results, for instance, must not be visible to each other mid-block), so
    publication policy stays with each caller, not this shared core.

    Precondition (caller's responsibility, not re-validated here): `pins`' keys are disjoint from
    both `contextUids` and `outputUids` — a "validated pin" is exactly one that names neither a
    scan-context nor an output axis, by construction of whoever builds the pin set. Violating this
    would desync `outputPos`/`reductionPos` (computed from `outputUids`/`reduction`'s own lengths)
    from `iterationShape` (computed from the pin-filtered residual basis). -/
private def residualizeAssignment (sizes : HashMap UID Nat)
    (stmtName : String) (site : ResidualSite)
    (resolveSource : String → TensorSlot × Array Nat) (isBoolSlot : TensorSlot → Bool)
    (dest : ResidualDest) (rhs : RHSExpr) :
    Except PlanCompileCause AssignPlan := do
  let { contextUids, contextShape, outputUids, pins } := site
  let terms := rhs.body.terms
  let destIsBool := dest.dtype == .bool
  -- A statement is tropical iff its sort is (the same selector `algebraForDest`
  -- uses), and a BARE read of a `.bool` source slot in such a statement is cast
  -- (`ReadPlan.boolToTropical`). A `.unaryFn` read is never cast (it takes real input).
  let tropical : Bool := (SortAlgebra.select destIsBool rhs.agg).isTropical
  -- A bare read of a NON-`.bool` source slot into a `.bool` DESTINATION (a Boolean
  -- statement; `agg = .sum` is forced by `checkPredicateOutput`) is the real -> bool cast
  -- (`ReadPlan.realToBool`: stored != 0). Never a `.unaryFn` read, never the out-of-range pad.
  let mut termsAcc : Array TermPlan := #[]
  for term in terms do
    let termUids := (termAxisUIDs term).eraseDups
    let contractedUids :=
      termUids.filter (fun u => !contextUids.contains u && !outputUids.contains u)
    let basisUids := contextUids ++ outputUids ++ contractedUids
    let reductionUids := contractedUids.filter (fun u => (pins[u]?).isNone)
    let residualUids := contextUids ++ outputUids ++ reductionUids
    let iterationShape ←
      Except.mapError PlanCompileCause.shape (residualUids.toArray.mapM (resolveSizeOrFail sizes (.assignContracted stmtName)))
    let contextPos : Array Nat := Array.range contextUids.length
    let outputPos : Array Nat := (Array.range outputUids.length).map (· + contextUids.length)
    let reductionPos : Array Nat :=
      (Array.range reductionUids.length).map (· + contextUids.length + outputUids.length)
    let mut factorsAcc : Array FactorPlan := #[]
    for factor in term.factors do
      match factor with
      | .read name idxs =>
          -- resolved against the caller's name environment as it stood BEFORE this statement's
          -- destination slot was allocated — see the caller for why `getD`/its resolver default is
          -- never actually reached.
          let (sourceSlot, sourceShape) := resolveSource name
          let rows := idxs.map (fun e => substitutePins pins basisUids (idxToRow basisUids e))
          let coeffs : Array (Array Int) := (rows.map (fun r => r.1.toArray)).toArray
          let biasArr : Array Int := (rows.map (fun r => r.2)).toArray
          factorsAcc := factorsAcc.push
            (.read { sourceSlot, map := { coeffs, bias := biasArr }, sourceShape, oobPolicy := .zeroPad
                   , boolToTropical := tropical && isBoolSlot sourceSlot
                   , realToBool := destIsBool && !isBoolSlot sourceSlot })
      | .iverson pred =>
          -- A source Iverson predicate lowers to a positional `PosBoolExpr` over the SAME ordered
          -- basis a `.read` factor uses here (`context ++ output ++ reduction`, real pins folded in),
          -- through the shared `lowerFactorPredicate`. A true predicate contributes `1.0` and a false
          -- one annihilates the term (Dense's `evalPosBool`); `checkAssign`'s `.iverson` width check
          -- forces every leaf to span the term's iteration basis.
          factorsAcc := factorsAcc.push
            (.iverson (lowerFactorPredicate pins basisUids pred))
      | .unaryFn op name idxs =>
          -- Reads exactly like `.read name idxs` (same slot resolution, same affine rows, same
          -- zero-pad), then carries the unary function so `gatherFactorWith` applies it after the
          -- pad (real/Boolean statement; in a tropical one an out-of-range factor is 0_K, unapplied).
          let (sourceSlot, sourceShape) := resolveSource name
          let rows := idxs.map (fun e => substitutePins pins basisUids (idxToRow basisUids e))
          let coeffs : Array (Array Int) := (rows.map (fun r => r.1.toArray)).toArray
          let biasArr : Array Int := (rows.map (fun r => r.2)).toArray
          factorsAcc := factorsAcc.push
            (.read { sourceSlot, map := { coeffs, bias := biasArr }, sourceShape
                   , oobPolicy := .zeroPad, unary := some op })
    termsAcc := termsAcc.push
      { iterationShape, contextPos, outputPos, reductionPos, factors := factorsAcc }
  return { contextShape, destinationSlot := dest.slot, outputShape := dest.shape, terms := termsAcc
          , algebra := algebraForDest dest.dtype rhs.agg }

/-- Resolve which output-slot position (if any) is the axiswise reduction axis, checking it
    agrees with the statement's own `Nonlin`. `slots` is the statement's LHS slot list — the
    returned position indexes directly into it. For a plain statement it also indexes 1:1 into the
    `outputShape`/`retainedUids` a `.free`/`.freeNorm`-only slot list produces (`freeUidOrFail` drops
    no slots); for a scan statement, whose slot list also carries `.iterAt`/`.iterNext`, the caller
    remaps this all-slots index to the output-axis index with `retainedAxisPos`. -/
def resolveNonlinAxis (stmtName : String) (nonlin : Nonlin) (slots : List LHSSlot) :
    Except NonlinCompileError (Option Nat) := do
  let normPositions : List Nat :=
    slots.zipIdx.filterMap (fun (sl, i) => match sl with | .freeNorm _ => some i | _ => none)
  match nonlin with
  | .axiswise _ _ =>
      -- Masked and unmasked axiswise alike resolve their marked reduction axis here; the mask (if
      -- any) is lowered separately via `lowerMaskPredicate` at each construction site.
      match normPositions with
      | [] => throw (.noMarkedReductionAxis stmtName)
      | [p] => pure (some p)
      | p1 :: p2 :: _ => throw (.multipleMarkedReductionAxes stmtName p1 p2)
  | .identity | .pointwise _ =>
      match normPositions with
      | [] => pure none
      | p :: _ => throw (.unmarkedReductionAxis stmtName p)

/-- The output-axis position of the LHS slot at all-slots index `p`: the count of preceding retained
    (`.free`/`.freeNorm`) slots, excluding `.iterAt`/`.iterNext` iteration slots. This is what maps
    the all-slots index `resolveNonlinAxis` returns into the axis position of the local output tensor
    (which only carries the retained axes), for a scan statement whose LHS interleaves iteration and
    retained slots. -/
def retainedAxisPos (slots : List LHSSlot) (p : Nat) : Nat :=
  (slots.take p).countP (fun sl => sl.freeUID?.isSome)

/-- One compiled source scan: the raw scan node, plus the persistent states' source names and
    complete-history SIGNATURES (shape AND dtype) in
    persistent-state order. The two arrays are returned rather than the outer signature/name-
    environment updates themselves because publication is the CALLER's policy (same division of
    labour `residualizeAssignment` already establishes): `compileScan` fixes the state destination
    slots as `outerSigs.size + i` and the caller must append exactly those signatures, in exactly
    this order, immediately after the scan step. A desync would not be silent — `checkPlan`/
    `checkScanPlan` reject it (`slotOutOfRange`, `missingProduction`, or `advancingSizeMismatch`) —
    but the coupling is stated here rather than left to be rediscovered.

    `stateSigs`' dtype and the caller's published complete-history signature are established
    TOGETHER, not by two independently-drifting derivations: `prepareEvalPlan` reads
    `compiled.stateSigs` directly rather than re-deriving a state's dtype from `declEnv` a second
    time. -/
private structure CompiledScan where
  raw         : RawScanPlan
  stateNames  : Array String
  stateSigs   : Array TensorSignature

/-- One persistent scan state, established ONCE by `analyzeScan` (phase 2) and read by every later
    phase: its source name, its declared dtype (shared by the state capture and the published
    complete-history signature), its complete-history shape, its advancing dimensions
    (`advDims[i]` is the state dimension carrying context axis `i`) and the `0_K` it starts from
    (the destination sort's `reduceId`, through `scanStateAlgebra`). -/
structure StateInfo where
  name    : String
  dtype   : ScalarDType
  shape   : Array Nat
  advDims : Array Nat
  init    : StateInit

instance : Inhabited StateInfo :=
  ⟨{ name := "", dtype := .f32, shape := #[], advDims := #[], init := .zero }⟩

/-- The complete-history signature of a state, as published after its scan. -/
def StateInfo.sig (s : StateInfo) : TensorSignature := { shape := s.shape, dtype := s.dtype }

/-- One scan statement destructured: destination, LHS slots, right-hand side, and whether it is a scatter. -/
abbrev ScanPart := String × List LHSSlot × RHSExpr × Bool

/-- What `analyzeScan` knows about a source scan before any step is emitted: its context axes and extents (`stepSizes`
    is `sizes` with every context axis at its `N - 1` step extent), its destructured base and recurrence statements, the
    classification of each recurrence statement (`resultOf`: a state's one result, `(index, LHS slots)`; `scratchOf`: a
    block-local scratch's one producer index) and one `StateInfo` per persistent state, in persistent-state order. -/
structure ScanSourceAnalysis where
  scanName       : String
  axes           : Array AxisSpec
  ctxUids        : List UID
  historyExtents : Array Nat
  stepExtents    : Array Nat
  stepSizes      : HashMap UID Nat
  baseParts      : Array ScanPart
  recurParts     : Array ScanPart
  resultOf       : HashMap String (Nat × List LHSSlot)
  scratchOf      : HashMap String Nat
  states         : Array StateInfo

/-- The persistent-state names, in persistent-state order (`ScanNode.stateNames`). -/
def ScanSourceAnalysis.stateNames (a : ScanSourceAnalysis) : Array String := a.states.map (·.name)

/-- Phases 0-2 of `compileScan`: the pure source analysis of one admitted source scan.
    Nothing is emitted here; every rejection that needs only the scan's own statements and the inferred `sizes`
    (context axes and extents, slot discipline, state/scratch classification, per-state geometry) is thrown here.

    **Classification is name-blind and accessor-blind**. `scanName` is the scheduled
    scan's representative name; it is used ONLY as a diagnostic label inside `ScanCompileError`
    values and never to decide what a state is. `ScanStmt.outputs`/`ScanStmt.writes` are likewise
    never consulted: `.outputs` keeps only names written by BOTH lists (dropping a state whose
    recurrence result was renamed) and both `eraseDups` away the multiplicity a state split across
    several base writes needs. Persistent state is derived here from `base`/`recur` directly — every
    base destination name, in source order, is a state candidate; each needs exactly one recurrence
    result whose LHS advances EVERY context axis.

    **Preflight is necessary, not sufficient**, which is why this function exists at all:
    `checkScanBlockStmt` admits `.iterAt`/`.iterNext` uniformly across `base ++ recur` without
    knowing which list a statement came from, how many context axes there are, or any extent. Base/
    recurrence slot discipline, state pairing, geometry, base-write placement, and causality are all
    settled here, at `ScanCompileError` tier, against inferred `sizes`.

    **Two size maps, deliberately.** `sizes` holds each axis's SOURCE extent; a scan context axis's
    source extent is its full history length `N`, but a step assignment iterates the `N - 1`
    transitions. Step lowering therefore runs against `stepSizes` — `sizes` with every context axis
    overridden to `stepExtents` — so each term's `iterationShape` at a context position is `N - 1`
    and `checkAssign`'s `contextProjection == contextShape` holds. Base lowering keeps plain `sizes`:
    a base block has no context, and a base write's free face over a context axis (`dp[0, c]`)
    genuinely spans the FULL history extent. Reads are unaffected either way — affine rows come from
    `idxToRow`, not from sizes — so an external read `X[l]` still gathers `X` at the current
    coordinate with its own declared `sourceShape`. -/
def analyzeScan (sizes : HashMap UID Nat) (declEnv : DeclEnv) (n : ScanNode) :
    Except PlanCompileCause ScanSourceAnalysis := do
  let scanName := n.name
  let axes := n.axes
  ---------------------------------------------------------------------------
  -- Phase 0: context axes and extents.
  ---------------------------------------------------------------------------
  let axesA : Array AxisSpec := axes.toArray
  let ctxUids : List UID := axes.map (·.uid)
  match firstDuplicateUID ctxUids with
  | some u =>
      throw (PlanCompileCause.scan
        (.duplicateContextAxis scanName ((ctxUids.findIdx? (· == u)).getD 0) u))
  | none => pure ()
  let historyExtents : Array Nat ←
    Except.mapError PlanCompileCause.shape (axesA.mapM (fun a => resolveSizeOrFail sizes (.scanIteration a.name) a.uid))
  for h : i in [0 : historyExtents.size] do
    if historyExtents[i] == 0 then
      throw (PlanCompileCause.scan (.scanAxisZeroExtent scanName i ((axesA.getD i default).uid)))
  let stepExtents : Array Nat := historyExtents.map (· - 1)
  let numAxes := axesA.size
  let stepSizes : HashMap UID Nat := (Array.range numAxes).foldl
    (fun m i => m.insert (axesA.getD i default).uid (stepExtents.getD i 0)) sizes
  -- context-axis index of a slot's placement axis, if it names one.
  let ctxIndexOf : UID → Option Nat := fun u => ctxUids.findIdx? (· == u)
  ---------------------------------------------------------------------------
  -- Phase 1: destructure, per-statement slot discipline, and state/scratch classification.
  ---------------------------------------------------------------------------
  -- A sort-neutral writer is evaluated in its destination's sort, so its algebra
  -- (`algebraForDest`) and its bool -> tropical read cast (`residualizeAssignment`'s `agg`) below
  -- both follow the state's sort; `Phase 6`'s `initValue` reads the same `scanStateAlgebra`.
  let (base, recur) := scanStateStmts declEnv n.base n.recur
  let baseParts : Array ScanPart ←
    Except.mapError PlanCompileCause.capability (base.toArray.mapM (scanPartsOrFail "scan base"))
  let recurParts : Array ScanPart ←
    Except.mapError PlanCompileCause.capability (recur.toArray.mapM (scanPartsOrFail "scan recurrence"))
  let stateNames : Array String := n.stateNames.toArray
  if stateNames.isEmpty then throw (PlanCompileCause.scan (.noPersistentState scanName))
  -- base slot discipline: no `.iterNext`, every pin names a context axis, no repeated axis.
  let mut baseOf : HashMap String (Array (Nat × List LHSSlot)) := {}
  for h : bi in [0 : baseParts.size] do
    let (nm, slots, _, _) := baseParts[bi]
    for sl in slots do
      match sl with
      | .iterNext a => throw (PlanCompileCause.scan (.iterNextInBaseBlock scanName nm bi a.uid))
      | .iterAt a _ =>
          unless (ctxIndexOf a.uid).isSome do
            throw (PlanCompileCause.scan (.pinnedAxisNotContext scanName nm bi a.uid))
      | .affine e =>
          let (_, cs) := idxAffineForm e
          for (_, u) in cs do
            if (ctxIndexOf u).isSome then
              throw (PlanCompileCause.scan (.contextAxisAsAffineOutput scanName nm true bi u))
      | .free _ | .freeNorm _ => pure ()
    match firstDuplicateUID (scanPlacementUids slots) with
    | some u => throw (PlanCompileCause.scan (.duplicateAxisInLhs scanName nm true bi u))
    | none => pure ()
    baseOf := baseOf.insert nm ((baseOf.getD nm #[]).push (bi, slots))
  -- recurrence classification: state result (all-axis `.iterNext`) vs block-local scratch.
  let mut resultOf : HashMap String (Nat × List LHSSlot) := {}
  let mut scratchOf : HashMap String Nat := {}
  for h : ri in [0 : recurParts.size] do
    let (nm, slots, rhs, isScatter) := recurParts[ri]
    for sl in slots do
      match sl with
      | .iterAt a _ => throw (PlanCompileCause.scan (.iterAtInStepBlock scanName nm ri a.uid))
      | .affine e =>
          let (_, cs) := idxAffineForm e
          for (_, u) in cs do
            if (ctxIndexOf u).isSome then
              throw (PlanCompileCause.scan (.contextAxisAsAffineOutput scanName nm false ri u))
      | .free _ | .freeNorm _ | .iterNext _ => pure ()
    -- A repeated axis (`Up[2*j, j]`) is a diagonal placement, admitted for a SCRATCH scatter only:
    -- the top-level `ScatterPlan` placement handles it (`scatterPlacementOrFail`) and a scatter's
    -- ⊕ fold defines its collisions. A state row or a non-scatter statement still refuses it.
    unless isScatter && !stateNames.contains nm do
      match firstDuplicateUID (scanPlacementUids slots) with
      | some u => throw (PlanCompileCause.scan (.duplicateAxisInLhs scanName nm false ri u))
      | none => pure ()
    let advancing : List UID :=
      slots.filterMap (fun sl => match sl with | .iterNext a => some a.uid | _ => none)
    if stateNames.contains nm then
      if advancing.isEmpty then
        throw (PlanCompileCause.scan (.stateResultNotAdvancing scanName nm ri))
      unless advancing.length == numAxes && ctxUids.all (fun u => advancing.contains u) do
        throw (PlanCompileCause.scan (.partialAdvancingResult scanName nm ri advancing.length numAxes))
      match resultOf[nm]? with
      | some (firstRi, _) =>
          throw (PlanCompileCause.scan (.duplicateStateResult scanName nm firstRi ri))
      | none => resultOf := resultOf.insert nm (ri, slots)
    else
      unless advancing.isEmpty do
        throw (PlanCompileCause.scan (.orphanAdvancingResult scanName nm ri))
      for sl in slots do
        match sl with
        | .free a | .freeNorm a =>
            -- A scratch's retained axis (`.free` or a `.freeNorm` marker) may never
            -- name a scan context axis. The sibling roles need no
            -- `.freeNorm`-specific guard, but for DIFFERENT reasons: a state result carries `.iterNext`
            -- on every context axis, so a `.freeNorm` on one duplicates it (`firstDuplicateUID`) or
            -- leaves it non-advancing (`partialAdvancingResult`) — forbidden; a base statement, by
            -- contrast, may LEGITIMATELY leave a context axis free (a boundary face spanning the full
            -- history extent, e.g. `dp[0, c]`), so a free/freeNorm
            -- context axis is admitted there by design, not a case needing rejection (only a base
            -- write anchored nowhere at the boundary is rejected, in Phase 5).
            if (ctxIndexOf a.uid).isSome then
              throw (PlanCompileCause.scan (.contextAxisAsFreeOutput scanName nm ri a.uid))
        | .iterAt .. | .iterNext _ | .affine _ => pure ()
      match scratchOf[nm]? with
      | some firstRi => throw (PlanCompileCause.scan (.duplicateScratchProducer scanName nm firstRi ri))
      | none => scratchOf := scratchOf.insert nm ri
  for st in stateNames do
    unless (resultOf[st]?).isSome do throw (PlanCompileCause.scan (.orphanBaseState scanName st))
  ---------------------------------------------------------------------------
  -- Phase 2: per-state geometry — rank, UID-to-dimension mapping, complete-history shape.
  ---------------------------------------------------------------------------
  -- one `StateInfo` per state, in persistent-state order. Its dtype is the one-time-per-state
  -- derivation, shared unchanged by state capture (Phase 4) and the published
  -- complete-history signature the caller reads off `CompiledScan.stateSigs` — there is no second,
  -- independently-drifting derivation of a state's dtype anywhere else.
  let mut states : Array StateInfo := #[]
  for h : si in [0 : stateNames.size] do
    let st := stateNames[si]
    -- every placement of this state, in source order: its base statements first (so the BASE list
    -- establishes rank/geometry and the result is checked against it), then its one result.
    let placements : Array (Bool × Nat × List LHSSlot) :=
      ((baseOf.getD st #[]).map (fun (bi, slots) => (true, bi, slots))).push
        (false, (resultOf.getD st (0, [])).1, (resultOf.getD st (0, [])).2)
    let mut rank? : Option Nat := none
    let mut advDims? : Option (Array Nat) := none
    let mut shape? : Option (Array Nat) := none
    for h2 : pi in [0 : placements.size] do
      let (isBase, sidx, slots) := placements[pi]
      match rank? with
      | none => rank? := some slots.length
      | some r =>
          unless r == slots.length do
            throw (PlanCompileCause.scan
              (.inconsistentStateRank scanName st isBase sidx r slots.length))
      let outputUids := scanOutputUids slots
      let (placementCoeffs, placementBias) :=
        scanPlacementRows ctxUids outputUids isBase slots
      for h3 : d in [0 : placementCoeffs.size] do
        let kind := classifyWriteRow (if isBase then 0 else numAxes)
          placementCoeffs[d] (placementBias.getD d 0)
        let affineWithoutSource := match slots.toArray[d]? with
          | some sl => sl.affineWithoutSource
          | none => false
        if kind.isNone || affineWithoutSource then
          throw (PlanCompileCause.scan (.scanWriteRowNotAdmitted scanName st isBase sidx d
            placementCoeffs[d] (placementBias.getD d 0)))
      let slotsA := slots.toArray
      let slotUids : Array (Option UID) := slotsA.map (fun sl => sl.axisUID?)
      -- UID-to-dimension mapping: each context axis occupies exactly one LHS position (uniqueness
      -- already established by Phase 1's `duplicateAxisInLhs` guard).
      let mut dims : Array Nat := #[]
      for h3 : i in [0 : numAxes] do
        let u := (axesA.getD i default).uid
        match slotUids.findIdx? (· == some u) with
        | none => throw (PlanCompileCause.scan (.advancingAxisNotInLhs scanName st isBase sidx u))
        | some p => dims := dims.push p
      match advDims? with
      | none => advDims? := some dims
      | some prev =>
          for h3 : i in [0 : numAxes] do
            unless prev.getD i 0 == dims.getD i 0 do
              throw (PlanCompileCause.scan (.inconsistentAdvancingDim scanName st
                ((axesA.getD i default).uid) (prev.getD i 0) (dims.getD i 0)))
      -- complete-history extent per dimension: the reference evaluator's own rule
      -- (`scanStateShapeOrFail`): an iteration slot keeps its declared history extent (a context
      -- axis was sized in Phase 0, so `historyExtents` agrees with `sizes`), every other slot
      -- uses the shared LHS-slot extent contract.
      let dimShape : Array Nat ←
        Except.mapError PlanCompileCause.shape ((scanStateShapeOrFail sizes slots).map List.toArray)
      match shape? with
      | none => shape? := some dimShape
      | some prev =>
          for h3 : p in [0 : prev.size] do
            unless prev.getD p 0 == dimShape.getD p 0 do
              throw (PlanCompileCause.scan
                (.inconsistentStateExtent scanName st p (prev.getD p 0) (dimShape.getD p 0)))
    states := states.push
      { name := st, dtype := dtypeOfDecl (declEnv[st]?), shape := shape?.getD #[]
      , advDims := advDims?.getD #[]
      , init := match (scanStateAlgebra declEnv (base ++ recur) st).ops.contraction.reduceId with
          | .negInf => .negInf
          | .posInf => .posInf
          | .zero => .zero }
  return { scanName, axes := axesA, ctxUids, historyExtents, stepExtents, stepSizes, baseParts, recurParts
         , resultOf, scratchOf, states }

/-- The emission tail shared by every assignment statement (top level, scan base, scan step): allocate the
    preactivation slot `sigs.size` (the destination of `plan`), then, for a nonlinearity, a result slot, and emit
    `.assign` followed by the `.pointwise`/`.axiswise` step reading the preactivation. Returns the new signature
    table, the steps in order, and the PUBLISHED slot (the result slot, or the preactivation for `.identity`).
    The step type is the caller's (`PlanStep` or `BlockStep`): the caller passes the three constructors,
    each wrapped in `.local` for `PlanStep`.

    The destination's own declaration (`destDtype`, never a source factor's) types both slots. `axisPos?` is
    `resolveNonlinAxis`'s answer, remapped by `retainedAxisPos` (the identity on a top-level, all-free slot list).
    Mask policy: the basis is `outputUids` (the statement's local retained axes) and the mask is step-aware, with
    context `ctxUids` and `maskContextRank := ctxUids.length`, only when it mentions an iteration axis of the scan;
    top level and base blocks pass `ctxUids = []`, so their masks keep rank 0. -/
private def emitChain {σ : Type} (mkAssign : AssignPlan → σ) (mkPointwise : RawPointwisePlan → σ)
    (mkAxiswise : RawAxiswisePlan → σ) (sigs : Array TensorSignature) (plan : AssignPlan) (nonlin : Nonlin)
    (slots : List LHSSlot) (axisPos? : Option Nat) (outputShape : Array Nat) (destDtype : ScalarDType)
    (outputUids ctxUids : List UID) : Array TensorSignature × Array σ × TensorSlot :=
  let preSlot := sigs.size
  let sigs := sigs.push { shape := outputShape, dtype := destDtype }
  match nonlin with
  | .identity => (sigs, #[mkAssign plan], preSlot)
  | .pointwise pf =>
      let resSlot := sigs.size
      ( sigs.push { shape := outputShape, dtype := destDtype }
      , #[ mkAssign plan
         , mkPointwise { sourceSlot := preSlot, destinationSlot := resSlot, shape := outputShape, fn := pf } ]
      , resSlot )
  | .axiswise fn m =>
      let resSlot := sigs.size
      -- `axisPos?` is `some _` here (`resolveNonlinAxis`'s `.axiswise` branch never returns `none`).
      let axisPos := retainedAxisPos slots (axisPos?.getD 0)
      -- a mask over the live scan axis reads the step coordinate, which the block runner appends after the tensor
      -- coordinate (`maskContextRank`); a mask mentioning none of the iteration axes keeps rank 0.
      let stepAware := m.any (fun e =>
        (BoolExpr.traverseAxes (f := ConstL (List AxisSpec)) (fun a => ⟨[a]⟩) e).run.any
          (fun a => ctxUids.contains a.uid))
      let maskCtx := if stepAware then ctxUids else []
      ( sigs.push { shape := outputShape, dtype := destDtype }
      , #[ mkAssign plan
         , mkAxiswise { sourceSlot := preSlot, destinationSlot := resSlot, shape := outputShape, axisPos, fn
                      , mask := m.map (fun e => lowerMaskPredicate outputUids e maskCtx)
                      , maskContextRank := maskCtx.length } ]
      , resSlot )

/-- The placement tail shared by the top-level scatter and the scan-scratch scatter: place the compute half's source
    axes (`srcUids`, extents `srcShape`) by the LHS `slots`, check the image against `limitOf destShape` (the
    placement's own extent at top level, `id`; the declared scratch extent in a scan step), and build the
    `ScatterPlan` with `destShape := limitOf destShape`. -/
private def scatterPlanOf (nm : String) (computePlan : AssignPlan) (srcUids : List UID) (srcShape : Array Nat)
    (slots : List LHSSlot) (limitOf : Array Nat → Array Nat) : Except PlanCompileCause ScatterPlan := do
  let (outCoeffs, outBias, placed) ←
    Except.mapError PlanCompileCause.shape (scatterPlacementOrFail srcUids srcShape slots)
  let destShape := limitOf placed
  Except.mapError PlanCompileCause.shape (scatterRangeOrFail nm srcShape outCoeffs outBias destShape)
  return { compute := computePlan, destShape, outCoeffs, outBias }

/-- The base block of one scan, emitted: its captured outer names (`capNames`, in first-read order; the block's input
    count is their number), its tensor signatures, steps, result slots (one per base statement) and one
    `StateWriteMap` per base statement. -/
private structure BaseEmission where
  capNames    : Array String
  sigs        : Array TensorSignature
  steps       : Array BlockStep
  resultSlots : Array TensorSlot
  writes      : Array StateWriteMap

/-- Phase 3 of `compileScan`: the base block, from the analysis. The read-availability rejections
    (`stateReadInBaseBlock`, `blockReadNotAvailable`) stay here, at the head of the emission, not in `analyzeScan`:
    they fire after every analysis rejection and before any base-emission shape error, and moving them would reorder
    programs with both defects. -/
private def emitBase (sizes : HashMap UID Nat) (declEnv : DeclEnv) (outerSigs : Array TensorSignature)
    (slotOf : HashMap String TensorSlot) (a : ScanSourceAnalysis) : Except PlanCompileCause BaseEmission := do
  let scanName := a.scanName
  let ctxUids := a.ctxUids
  let stateNames := a.stateNames
  let baseParts := a.baseParts
  ---------------------------------------------------------------------------
  -- Phase 3: base block — captures, assignments, and one `StateWriteMap` per base statement.
  ---------------------------------------------------------------------------
  -- Every base destination is a state candidate, so a base block has no scratch and
  -- therefore no block-local production to read: base reads from persistent state are rejected,
  -- and everything else must already be
  -- an outer name.
  let mut baseCapNames : Array String := #[]
  for h : bi in [0 : baseParts.size] do
    let (_, _, rhs, _) := baseParts[bi]
    for (rn, _) in rhs.readFactors do
      if stateNames.contains rn then
        throw (PlanCompileCause.scan (.stateReadInBaseBlock scanName bi rn))
      match slotOf[rn]? with
      | none => throw (PlanCompileCause.scan (.blockReadNotAvailable scanName true bi rn .unknownName))
      | some _ => unless baseCapNames.contains rn do baseCapNames := baseCapNames.push rn
  let baseInputCount := baseCapNames.size
  let baseLocalOf : HashMap String TensorSlot := (Array.range baseInputCount).foldl
    (fun m i => m.insert (baseCapNames.getD i "") i) {}
  let mut baseSigs : Array TensorSignature := baseCapNames.map (fun rn =>
    outerSigs.getD (slotOf.getD rn 0) { shape := #[], dtype := .f64 })
  let mut baseSteps : Array BlockStep := #[]
  let mut baseResultSlots : Array TensorSlot := #[]
  let mut baseWrites : Array StateWriteMap := #[]
  for h : bi in [0 : baseParts.size] do
    let (nm, slots, rhs, _) := baseParts[bi]
    let si := (stateNames.findIdx? (· == nm)).getD 0
    -- A `·`-marked axis is a real output axis, so `.freeNorm` joins `.free` in the
    -- output-tensor basis exactly as the top-level `freeUidOrFail` does.
    let outputUids := scanOutputUids slots
    let outputShape ←
      Except.mapError PlanCompileCause.shape (outputUids.toArray.mapM (resolveSizeOrFail sizes (.assignOutput nm)))
    -- The `.iterAt` literals seed RHS evaluation as pins, not just write placement.
    let pins : HashMap UID Int := slots.foldl (fun m sl => match sl with
      | .iterAt a lit => m.insert a.uid lit | _ => m) ({} : HashMap UID Int)
    -- resolve the `Nonlin` against the whole LHS slot list before allocating anything, so a
    -- rejection (missing or mismatched marker) throws before any slot/step is built.
    let axisPos? ← Except.mapError PlanCompileCause.nonlin (resolveNonlinAxis nm rhs.nonlin slots)
    let preSlot := baseSigs.size
    let sigsNow := baseSigs
    let resolveSource (name : String) : TensorSlot × Array Nat :=
      let s := baseLocalOf.getD name 0
      (s, (sigsNow.getD s { shape := #[], dtype := .f64 }).shape)
    -- This base statement's destination is a state and may be `.predicate`-declared.
    -- `destDtype` selects the preactivation/result slots' dtype AND (via `algebraForDest`
    -- inside `residualizeAssignment`) the assignment's algebra. `checkPredicateOutput`,
    -- re-established for every base/recurrence statement, forces a predicate destination to
    -- `nonlin = .identity`, so a nonlinear chain cannot carry `destDtype = .bool`.
    let destDtype := dtypeOfDecl (declEnv[nm]?)
    let plan ← residualizeAssignment sizes nm { outputUids, pins } resolveSource
      (fun s => (sigsNow[s]?).any (·.dtype == .bool))
      { slot := preSlot, shape := outputShape, dtype := destDtype } rhs
    -- the chain (`emitChain`): the preactivation slot is `preSlot`; only the published result slot is ever
    -- written to a state. Base masks use the local non-seeded output basis (`outputUids`; the seeded `.iterAt`
    -- scan axis is absent) and no scan context.
    let (sigs', chain, resultSlot) := emitChain BlockStep.assign BlockStep.pointwise BlockStep.axiswise baseSigs plan
      rhs.nonlin slots axisPos? outputShape destDtype outputUids []
    baseSigs := sigs'
    baseSteps := baseSteps ++ chain
    baseResultSlots := baseResultSlots.push resultSlot
    -- Build placement from the same dense output basis used by the assignment. Base rows have no
    -- context prefix; affine rows remain placement-only and never enter the compute plan.
    let (coeffs, biasArr) := scanPlacementRows ctxUids outputUids true slots
    baseWrites := baseWrites.push
      { outputSlot := resultSlot, stateIndex := si, map := { coeffs, bias := biasArr } }
  return { capNames := baseCapNames, sigs := baseSigs, steps := baseSteps, resultSlots := baseResultSlots
         , writes := baseWrites }

/-- The step block of one scan, emitted: its captures (`capNames`, in first-read order; the block's input count is
    their number), tensor signatures, steps, one output slot per state and one `StateWriteMap` per state. -/
private structure StepEmission where
  capNames : Array (String × CaptureSource)
  sigs     : Array TensorSignature
  steps    : Array BlockStep
  outputs  : Array TensorSlot
  writes   : Array StateWriteMap

/-- Phase 4 of `compileScan`: the step block, from the analysis; its read-availability rejection
    (`blockReadNotAvailable`) stays at the head, for the reason `emitBase` gives. -/
private def emitStep (declEnv : DeclEnv) (outerSigs : Array TensorSignature)
    (slotOf : HashMap String TensorSlot) (a : ScanSourceAnalysis) : Except PlanCompileCause StepEmission := do
  let scanName := a.scanName
  let ctxUids := a.ctxUids
  let stepExtents := a.stepExtents
  let stepSizes := a.stepSizes
  let stateNames := a.stateNames
  let recurParts := a.recurParts
  let resultOf := a.resultOf
  let scratchOf := a.scratchOf
  let states := a.states
  ---------------------------------------------------------------------------
  -- Phase 4: step block — captures, assignments in source order, one write per state.
  ---------------------------------------------------------------------------
  -- A state name resolves to its immutable pre-step capture for the WHOLE block; a scratch
  -- name resolves only after its producer. The two name sets are disjoint by Phase 1 (a recurrence
  -- destination sharing a base name is the state's result, never scratch), so no next-state result
  -- slot can ever shadow a state capture.
  let mut stepCapNames : Array (String × CaptureSource) := #[]
  for h : ri in [0 : recurParts.size] do
    let (_, _, rhs, _) := recurParts[ri]
    for (rn, _) in rhs.readFactors do
      match stateNames.findIdx? (· == rn) with
      | some si =>
          unless (stepCapNames.map Prod.fst).contains rn do
            stepCapNames := stepCapNames.push (rn, .state si)
      | none =>
          match scratchOf[rn]? with
          | some producer =>
              unless producer < ri do
                throw (PlanCompileCause.scan (.blockReadNotAvailable scanName false ri rn
                  (if producer == ri then .selfRead else .forwardReference)))
          | none =>
              match slotOf[rn]? with
              | none => throw (PlanCompileCause.scan (.blockReadNotAvailable scanName false ri rn .unknownName))
              | some outerSlot =>
                  unless (stepCapNames.map Prod.fst).contains rn do
                    stepCapNames := stepCapNames.push (rn, .external outerSlot)
  let stepInputCount := stepCapNames.size
  let stepCaptureOf : HashMap String TensorSlot := (Array.range stepInputCount).foldl
    (fun m i => m.insert (stepCapNames.getD i ("", .state 0)).1 i) {}
  let mut stepSigs : Array TensorSignature := stepCapNames.map (fun (_, src) => match src with
    -- A captured STATE's dtype comes from the shared per-state derivation (Phase 2's
    -- `StateInfo.dtype`), not a hardcoded `.f64` — a Boolean state's pre-step snapshot must itself
    -- carry `.bool`, or `checkCaptures`' full-`TensorSignature` comparison against the
    -- (later-published) outer state signature would reject every predicate-state recurrence as
    -- `captureSignatureMismatch`.
    | .state si => (states.getD si default).sig
    | .external outerSlot => outerSigs.getD outerSlot { shape := #[], dtype := .f64 })
  let mut stepSteps : Array BlockStep := #[]
  let mut resultSlotOf : HashMap String TensorSlot := {}
  let mut scratchSlotOf : HashMap String TensorSlot := {}
  for h : ri in [0 : recurParts.size] do
    let (nm, slots, rhs, isScatter) := recurParts[ri]
    if isScatter && !stateNames.contains nm then
      -- A scatter into step-local SCRATCH: the top-level `ScatterPlan` lowering
      -- (`residualizeAssignment` + `scatterPlacementOrFail` + `scatterRangeOrFail`), with the
      -- scan context passed through. The source basis `srcUids` is `scanScatterSourceAxes slots`
      -- (LHS source axes only, no RHS axes) minus the scan context: the same list the reference's
      -- `evalStmtSliceSeeded` `.scatter` arm passes as `.free` slots to `evalAssignDtypedSeeded`
      -- (minus its step seed, the iteration axes). An RHS-only axis is in neither list, so each
      -- path contracts it per term in its compute (`residualizeAssignment` here, the reference's
      -- `evalAssignDtypedSeeded` there) before placement. Its `Nonlin` is `.identity`
      -- (`checkNonlinScatter`), so the destination slot is the result slot; the slot markers are
      -- still checked against it (`resolveNonlinAxis`, as the top-level scatter does), so a
      -- `.freeNorm` slot is refused as the reference's `checkNormMarkers` refuses it.
      let _ ← Except.mapError PlanCompileCause.nonlin (resolveNonlinAxis nm rhs.nonlin slots)
      let srcUids : List UID := ((scanScatterSourceAxes slots).map (·.uid)).filter
        (fun u => !ctxUids.contains u)
      let srcShape ←
        Except.mapError PlanCompileCause.shape (srcUids.toArray.mapM (resolveSizeOrFail stepSizes (.assignOutput nm)))
      let destSlot := stepSigs.size
      let sigsNow := stepSigs
      let scratchNow := scratchSlotOf
      let resolveSource (name : String) : TensorSlot × Array Nat :=
        let s := match stepCaptureOf[name]? with
          | some c => c
          | none => scratchNow.getD name 0
        (s, (sigsNow.getD s { shape := #[], dtype := .f64 }).shape)
      let destDtype := dtypeOfDecl (declEnv[nm]?)
      let computePlan ← residualizeAssignment stepSizes nm
        { contextUids := ctxUids, contextShape := stepExtents, outputUids := srcUids }
        resolveSource (fun s => (sigsNow[s]?).any (·.dtype == .bool))
        { slot := destSlot, shape := srcShape, dtype := destDtype } rhs
      -- the image must stay within the DECLARED extent (`scratchImageLimit`, shared with the reference),
      -- and the scratch IS allocated at that extent: an uncovered cell, tail included, holds the
      -- destination sort's `0_K` (`checkScatter` admits a destination at least as wide as the image)
      let sp ← scatterPlanOf nm computePlan srcUids srcShape slots
        (fun placed => (scratchImageLimit (declEnv[nm]?) stepSizes placed.toList).toArray)
      stepSigs := stepSigs.push { shape := sp.destShape, dtype := destDtype }
      stepSteps := stepSteps.push (.scatter sp)
      scratchSlotOf := scratchSlotOf.insert nm destSlot
      continue
    let outputUids := scanOutputUids slots
    let outputShape ←
      Except.mapError PlanCompileCause.shape (outputUids.toArray.mapM (resolveSizeOrFail stepSizes (.assignOutput nm)))
    let axisPos? ← Except.mapError PlanCompileCause.nonlin (resolveNonlinAxis nm rhs.nonlin slots)
    let preSlot := stepSigs.size
    let sigsNow := stepSigs
    let scratchNow := scratchSlotOf
    let resolveSource (name : String) : TensorSlot × Array Nat :=
      -- captures first: a state's capture slot can never be displaced by a later scratch binding.
      -- a scratch resolves to its RESULT slot (post-nonlinearity), so a consumer reads the
      -- nonlinear output, never the preactivation.
      let s := match stepCaptureOf[name]? with
        | some c => c
        | none => scratchNow.getD name 0
      (s, (sigsNow.getD s { shape := #[], dtype := .f64 }).shape)
    -- Same per-statement destination-dtype derivation as the base block above — `nm`
    -- here may be a persistent state's recurrence result OR block-local scratch (classification is
    -- `stateNames.contains nm`, with publication decided below, AFTER this push — "shared by recurrence and
    -- scratch" means one allocation site serving both, since a scratch destination may
    -- ALSO be `.predicate`-declared, e.g. `ScanCompileTest.scratchPredicateSched`'s `T`).
    let destDtype := dtypeOfDecl (declEnv[nm]?)
    let plan ← residualizeAssignment stepSizes nm
      { contextUids := ctxUids, contextShape := stepExtents, outputUids }
      resolveSource (fun s => (sigsNow[s]?).any (·.dtype == .bool))
      { slot := preSlot, shape := outputShape, dtype := destDtype } rhs
    -- the chain (`emitChain`), with the scan's iteration axes as the mask context
    let (sigs', chain, resultSlot) := emitChain BlockStep.assign BlockStep.pointwise BlockStep.axiswise stepSigs plan
      rhs.nonlin slots axisPos? outputShape destDtype outputUids ctxUids
    stepSigs := sigs'
    stepSteps := stepSteps ++ chain
    if stateNames.contains nm then resultSlotOf := resultSlotOf.insert nm resultSlot
    else scratchSlotOf := scratchSlotOf.insert nm resultSlot
  -- Step writes use the same builder as base writes, with the scan-context prefix prepended.
  let mut stepOutputs : Array TensorSlot := #[]
  let mut stepWrites : Array StateWriteMap := #[]
  for h : si in [0 : stateNames.size] do
    let st := stateNames[si]
    let (_, slots) := resultOf.getD st (0, [])
    let outSlot := resultSlotOf.getD st 0
    let outputShape := (stepSigs.getD outSlot { shape := #[], dtype := .f64 }).shape
    stepOutputs := stepOutputs.push outSlot
    let (coeffs, biasArr) := scanPlacementRows ctxUids (scanOutputUids slots) false slots
    stepWrites := stepWrites.push
      { outputSlot := outSlot, stateIndex := si, map := { coeffs, bias := biasArr } }
  return { capNames := stepCapNames, sigs := stepSigs, steps := stepSteps, outputs := stepOutputs
         , writes := stepWrites }

/-- Phase 5 of `compileScan`: source-facing validation of base-write placement and state extents, over the two
    emitted blocks. (Step-read causality is the last check, in `assembleScan`, after the plan exists.) -/
private def checkScanWrites (a : ScanSourceAnalysis) (b : BaseEmission) (s : StepEmission) :
    Except PlanCompileCause Unit := do
  let scanName := a.scanName
  let stateNames := a.stateNames
  let states := a.states
  let numAxes := a.axes.size
  let baseSigs := b.sigs
  let baseWrites := b.writes
  let stepSigs := s.sigs
  let stepWrites := s.writes
  ---------------------------------------------------------------------------
  -- Phase 5: source-facing validation of base-write placement and state extents. (Step-read
  -- causality is the last check, after Phase 6 has assembled the plan: it runs the checker's own
  -- `stepCausalityViolation` on it.)
  ---------------------------------------------------------------------------
  -- Reuses the checker's recognizers (`writeRowKinds`/`writesCollide`/`firstExtentMismatch`) rather than
  -- restating their rules: what this pass adds is SOURCE locators. `checkScanPlan` re-checks all of
  -- it later (Step E) as the internal safety net — a rejection there is a compiler bug reported as
  -- `invalidPlan`, which is exactly why the source-facing rejection has to happen here first.
  -- One classification per base write, shared by the placement loop and the collision loop below:
  -- `writeRowKinds` is total, so computing every write's rows up front cannot change which
  -- rejection fires first.
  let baseWriteRows : Array (Array (Option WriteRowKind)) := baseWrites.map (fun w =>
    writeRowKinds (states.getD w.stateIndex default).shape.size 0 w)
  for h : wi in [0 : baseWrites.size] do
    let w := baseWrites[wi]
    let state := states.getD w.stateIndex default
    let st := state.name
    let stateShape := state.shape
    let rows := baseWriteRows.getD wi #[]
    unless baseWriteTouchesBoundary state.advDims rows do
      throw (PlanCompileCause.scan (.baseWriteNotAtBoundary scanName st wi))
    let outputShape :=
      (baseSigs.getD w.outputSlot { shape := #[], dtype := .f64 }).shape
    if let some (d, expected, actual) := firstExtentMismatch stateShape outputShape rows then
      throw (PlanCompileCause.scan (.inconsistentStateExtent scanName st d expected actual))
    for d in [0 : rows.size] do
      match rows.getD d none with
      | some (.pinned lit) =>
          -- the RULE is `Scan.lean`'s `pinnedLiteralsInRange`, called one row at a time so the
          -- rejection can still name the offending dimension: the predicate indexes `stateShape`
          -- by each row's own position, so a one-row slice paired with that row's own extent is
          -- exactly the predicate's clause for dimension `d`. Only the LOCATOR lives here.
          unless pinnedLiteralsInRange #[stateShape.getD d 0] #[rows.getD d none] do
            throw (PlanCompileCause.scan
              (.baseWritePinOutOfRange scanName st wi d lit (stateShape.getD d 0)))
      -- no range obligation: `pinnedLiteralsInRange` is vacuously true on these rows, whose
      -- coordinates are bounded by the checked output/context shapes instead. Spelled out rather
      -- than caught by `| _ =>` so a new `WriteRowKind` constructor is a compile error here too.
      | some (.free _) | some (.advancing _) | some (.strided ..) | none => pure ()
  for h : si in [0 : stateNames.size] do
    let st := stateNames[si]
    let mine : Array (Nat × Array (Option WriteRowKind)) :=
      (Array.range baseWrites.size).filterMap (fun wi =>
        if (baseWrites.getD wi default).stateIndex == si then some (wi, baseWriteRows.getD wi #[])
        else none)
    for a in [0 : mine.size] do
      for b in [0 : mine.size] do
        if a < b then
          let wa := mine.getD a (0, #[])
          let wb := mine.getD b (0, #[])
          if writesCollide wa.2 wb.2 then
            throw (PlanCompileCause.scan (.baseWritesOverlap scanName st wa.1 wb.1))
  for wi in [0 : stepWrites.size] do
    let w := stepWrites.getD wi default
    let state := states.getD w.stateIndex default
    let outputShape :=
      (stepSigs.getD w.outputSlot { shape := #[], dtype := .f64 }).shape
    let rows := writeRowKinds state.shape.size numAxes w
    if let some (d, expected, actual) := firstExtentMismatch state.shape outputShape rows then
      throw (PlanCompileCause.scan (.inconsistentStateExtent scanName state.name d expected actual))

/-- Phase 6 of `compileScan`: assemble the `RawScanPlan` from the analysis and the two blocks, then run the checker's
    own causality loop over it to attach source locators. -/
private def assembleScan (outerSigs : Array TensorSignature) (slotOf : HashMap String TensorSlot)
    (a : ScanSourceAnalysis) (b : BaseEmission) (s : StepEmission) : Except PlanCompileCause CompiledScan := do
  let scanName := a.scanName
  let stateNames := a.stateNames
  let states := a.states
  let historyExtents := a.historyExtents
  let stepExtents := a.stepExtents
  let baseCapNames := b.capNames
  let baseInputCount := baseCapNames.size
  let baseSigs := b.sigs
  let baseSteps := b.steps
  let baseResultSlots := b.resultSlots
  let baseWrites := b.writes
  let stepCapNames := s.capNames
  let stepInputCount := stepCapNames.size
  let stepSigs := s.sigs
  let stepSteps := s.steps
  let stepOutputs := s.outputs
  let stepWrites := s.writes
  ---------------------------------------------------------------------------
  -- Phase 6: assemble with axis-zero-fastest iteration and immutable pre-step snapshots.
  ---------------------------------------------------------------------------
  let stateSlots : Array StateSlot := states.mapIdx (fun si s =>
    { destSlot := outerSigs.size + si, advancingDims := s.advDims
    , materialization := .completeHistory
    , initValue := s.init })
  let raw : RawScanPlan :=
    { states := stateSlots
    , baseBlock :=
        { contextShape := #[], tensorSigs := baseSigs, inputs := Array.range baseInputCount
        , steps := baseSteps
        , outputs := baseResultSlots }
    , baseCaptures := (Array.range baseInputCount).map (fun i =>
        { inputSlot := i, source := .external (slotOf.getD (baseCapNames.getD i "") 0) })
    , baseWrites
    , stepBlock :=
        { contextShape := stepExtents, tensorSigs := stepSigs
        , inputs := Array.range stepInputCount
        , steps := stepSteps, outputs := stepOutputs }
    , stepCaptures := (Array.range stepInputCount).map (fun i =>
        { inputSlot := i, source := (stepCapNames.getD i ("", .state 0)).2 })
    , stepWrites
    , historyExtents
    , iterationOrder := .axisZeroFastest
    , boundaryPolicy := .zeroThenBaseOverlay
    , snapshotPolicy := .immutablePreStep }
  -- Guarded causality, over the plan just assembled: the checker's own loop
  -- (`stepCausalityViolation`), run here only to attach SOURCE locators. It reports the offending
  -- BLOCK step; each recurrence statement emits exactly one `.assign`/`.scatter`, so the
  -- recurrence index is the number of such steps before it.
  if let some (si, ai, ti, fi) := stepCausalityViolation raw then
    let ri := (stepSteps.extract 0 ai).foldl (fun n s => match s with
      | .assign _ | .scatter _ => n + 1
      | .pointwise _ | .axiswise _ => n) 0
    throw (PlanCompileCause.scan (.stateReadNotCausal scanName (states.getD si default).name ri ti fi))
  return { raw, stateNames, stateSigs := states.map StateInfo.sig }

/-- Specialize one admitted source `.scan` node into a `RawScanPlan`: `analyzeScan`, then the base and step blocks,
    then the source-facing write checks, then assembly. `sizes`/`stepSizes` and the order of the rejections are
    explained at `analyzeScan` and `emitBase`. -/
private def compileScan (sizes : HashMap UID Nat) (declEnv : DeclEnv) (n : ScanNode)
    (outerSigs : Array TensorSignature) (slotOf : HashMap String TensorSlot) :
    Except PlanCompileCause CompiledScan := do
  let a ← analyzeScan sizes declEnv n
  let b ← emitBase sizes declEnv outerSigs slotOf a
  let s ← emitStep declEnv outerSigs slotOf a
  checkScanWrites a b s
  assembleScan outerSigs slotOf a b s

/-- Steps D-F of `prepareEvalPlan`: slot allocation, per-statement compilation, `checkPlan`, bindings.
    Everything here fails with a bare `PlanCompileCause`; `prepareEvalPlan` attaches the shape-inference
    warnings once, at this boundary, instead of every helper threading them to every `throw`. -/
private def compileSteps (sched : ScheduledProgram) (sig : InputSignature) (declEnv : DeclEnv)
    (sizes : HashMap UID Nat) (extOrder : List String)
    (definedNames : List String) (checked : CheckedScheduledProgram) :
    Except PlanCompileCause (CheckedEvalPlan × PlanBindings) := do
  -- Step D: slot allocation + per-statement/per-term compilation, interleaved.
  let mut slotOf : HashMap String TensorSlot := {}
  let mut tensorSigsAcc : Array TensorSignature := #[]
  let mut inputSlotsAcc : Array TensorSlot := #[]
  let mut requiredInputsAcc : Array SlotBinding := #[]
  for nm in extOrder do
    -- validated present + admitted + declaration-agreeing in Step B; `getD` avoids needing
    -- `Inhabited TensorSignature` (mirrors `runDensePlan`'s identical idiom in `Dense.lean`).
    -- `dtype := ts.dtype` carries the VALIDATED signature dtype through, rather than
    -- hard-coding `.f64`: Step B already forced `ts.dtype == dtypeOfDecl (declEnv[nm]?)`, so this is
    -- never anything OTHER than what the declaration commits to — but it must be read from `ts`,
    -- not re-derived or defaulted, or a `bool`-declared external input would silently carry an
    -- `f64` tensor signature into the checked plan.
    let ts := sig.tensors.getD nm { shape := #[], dtype := .f64 }
    let slot := tensorSigsAcc.size
    tensorSigsAcc := tensorSigsAcc.push { shape := ts.shape, dtype := ts.dtype }
    slotOf := slotOf.insert nm slot
    inputSlotsAcc := inputSlotsAcc.push slot
    requiredInputsAcc := requiredInputsAcc.push { name := nm, slot := slot }
  -- Additive collection: `checked.program` is the COLLECTED schedule, so a
  -- multi-writer `T` is compiled as private per-writer tensors `T#k` plus a collector. They are
  -- published like any other statement (the raw plan is unchanged) but are not persistent outputs:
  -- Step F splits `materializedAcc` into the public bindings and the private slots. Both lists are
  -- fixed here because `checked` is shadowed by Step E's checked plan.
  let privateNames := checked.privateNames
  let mut stepsAcc : Array PlanStep := #[]
  let mut materializedAcc : Array SlotBinding := #[]
  -- Published scan-state slots, with the state's name and advancing dimensions: a later plain
  -- statement's pinned read of an advancing dimension is range-checked against these.
  let mut stateSlotInfo : HashMap TensorSlot (String × Array Nat) := {}
  -- Branches on `ScanStmt`'s constructors directly rather than funnelling through a
  -- `plainStmtOrFail`-style narrowing: plain statements and scans need different compilation.
  for (sc, stmtIdx) in sched.stmts.zipIdx do
    match sc with
    | .plain (.scatter nm slots rhs) =>
        -- Scatter emitter. Matched BEFORE the general `.plain s` branch below, which is what
        -- keeps `assignPartsOrFail` rejecting `.scatter` and the
        -- scatter/assignment boundary structural — see that helper's own doc comment.
        --
        -- The SOURCE iteration domain is `scatterSourceAxes` (`Eval/Scatter.lean`), the very
        -- function the reference evaluator enumerates its source coordinates with. Reused rather
        -- than recomputed: an independently-derived "source axes" set here could drift from the
        -- reference's on which axes are source, and differential parity against it is this
        -- feature's correctness gate. Note what follows from `scatterSourceAxes` unioning the LHS
        -- axes with EVERY RHS axis: no axis is left over to contract, so `residualizeAssignment`'s
        -- per-term reduction basis is empty here and each source coordinate carries exactly one
        -- value — which is the reference's own equation, not a coincidence of this call.
        let srcUids := scatterSourceAxes slots rhs
        let srcShape ←
          Except.mapError PlanCompileCause.shape (srcUids.toArray.mapM (resolveSizeOrFail sizes (.assignOutput nm)))
        -- A scatter's `Nonlin` is `.identity` (Step A's `checkNonlinScatter`), so this can only
        -- reject a `·`-marked slot on an unmarked statement — the same `unmarkedReductionAxis` the
        -- plain branch raises for the same LHS, rather than a marker silently ignored here.
        let _ ← Except.mapError PlanCompileCause.nonlin (resolveNonlinAxis nm rhs.nonlin slots)
        for (rn, _) in rhs.readFactors do
          unless slotOf.contains rn do
            throw (.sourceInvariant (.undeclaredName rn))
        -- ONE slot for the whole statement, allocated before the compute half is built and carrying
        -- the DESTINATION extent: `ScatterPlan.compute.destinationSlot` IS the scatter's real
        -- destination (`PlanStep.destinationSlots`, `EvalPlan.lean`), and there is no internal
        -- preactivation slot to allocate because a scatter carries its compute half nested rather
        -- than as a separate preceding step.
        let destSlot := tensorSigsAcc.size
        let sigsNow := tensorSigsAcc
        let slotsNow := slotOf
        let resolveSource (name : String) : TensorSlot × Array Nat :=
          let sourceSlot := slotsNow.getD name 0
          (sourceSlot, (sigsNow.getD sourceSlot { shape := #[], dtype := .f64 }).shape)
        -- Destination dtype and algebra are selected exactly as the plain branch selects them: by
        -- the DESTINATION's own declaration, never by a source factor's.
        let destDtype := dtypeOfDecl (declEnv[nm]?)
        let computePlan ←
          residualizeAssignment sizes nm { outputUids := srcUids }
            resolveSource (fun s => (sigsNow[s]?).any (·.dtype == .bool))
            { slot := destSlot, shape := srcShape, dtype := destDtype } rhs
        -- The compute half's reads are range-checked exactly as the plain branch checks its own
        -- (the reference checks every `.plain` statement, scatters included).
        checkPlainStatePins stateSlotInfo stmtIdx computePlan
        let sp ← scatterPlanOf nm computePlan srcUids srcShape slots id
        tensorSigsAcc := tensorSigsAcc.push { shape := sp.destShape, dtype := destDtype }
        stepsAcc := stepsAcc.push (.local (.scatter sp))
        materializedAcc := materializedAcc.push { name := nm, slot := destSlot }
        slotOf := slotOf.insert nm destSlot
    | .plain s =>
        let (nm, slots, rhs) ← Except.mapError PlanCompileCause.capability (assignPartsOrFail "stmt" s)
        let retainedUids ← Except.mapError PlanCompileCause.capability (slots.mapM (freeUidOrFail "lhs"))
        let outputShape ←
          Except.mapError PlanCompileCause.shape (retainedUids.toArray.mapM (resolveSizeOrFail sizes (.assignOutput nm)))
        -- Resolve the statement's `Nonlin` against its own LHS slots BEFORE allocating
        -- any slot, so a rejection (no/multiple markers, a marker on a non-
        -- axiswise statement) throws before any `PlanStep`/`TensorSignature` is built at all —
        -- `some p` indexes directly into `outputShape`/`retainedUids` per `resolveNonlinAxis`'s own
        -- doc comment (`freeUidOrFail` drops no slots, so the two lists stay 1:1 with `slots`).
        let axisPos? ← Except.mapError PlanCompileCause.nonlin (resolveNonlinAxis nm rhs.nonlin slots)
        -- Every read name must ALREADY be resolvable in `slotOf`, checked before the destination
        -- slot is allocated and before `residualizeAssignment` builds anything — otherwise
        -- `resolveSource`'s `getD` below would silently resolve it to slot ZERO, aliasing whatever
        -- tensor happens to live there. Step 0's shared topology guard covers both later
        -- producers and earlier scans' unpublished recurrence scratch; this remains the local
        -- fail-loud assertion that its checked invariant agrees with actual slot publication.
        for (rn, _) in rhs.readFactors do
          unless slotOf.contains rn do
            throw (.sourceInvariant (.undeclaredName rn))
        -- name-environment mutation (`slotOf`/`tensorSigsAcc`/`materializedAcc`) is this plain
        -- caller's own publication policy — `residualizeAssignment` only builds the `AssignPlan`
        -- value, per its own doc comment.
        let destSlot := tensorSigsAcc.size
        let sigsNow := tensorSigsAcc
        let slotsNow := slotOf
        let resolveSource (name : String) : TensorSlot × Array Nat :=
          -- resolved against `slotOf` as it stands BEFORE this statement's destination slot is
          -- allocated. Every read name is either external (allocated above) or produced AND
          -- published by an earlier statement — `ScheduledProgram.stmts`'s own doc ("producers
          -- precede consumers"), no longer merely assumed of a direct schedule but ENFORCED by
          -- Step 0's `isTopoOrdered` guard (which tracks published outputs, not all scan writes)
          -- together with the `slotOf.contains` assertion just above. The `getD` default is therefore
          -- unreachable and is a totality formality, not a fallback.
          let sourceSlot := slotsNow.getD name 0
          (sourceSlot, (sigsNow.getD sourceSlot { shape := #[], dtype := .f64 }).shape)
        -- Plain assignment: empty scan context, no pins.
        let assignPlan ←
          residualizeAssignment sizes nm { outputUids := retainedUids }
            resolveSource (fun s => (sigsNow[s]?).any (·.dtype == .bool))
            { slot := destSlot, shape := outputShape, dtype := dtypeOfDecl (declEnv[nm]?) } rhs
        -- A pinned literal on a scan state's ADVANCING dimension names a history slot, so outside
        -- `[0, extent)` it is an error rather than a zero-pad (free, shifted and non-advancing-
        -- dimension reads keep the pad). `statePinOutOfRange` is the pure rule.
        checkPlainStatePins stateSlotInfo stmtIdx assignPlan
        -- the chain (`emitChain`): the destination's OWN declaration (never any source factor's) types the
        -- internal slot, the published slot and the preactivation algebra; `nm` resolves to the published
        -- slot for every later reader. A predicate destination is forced to `nonlin = .identity`
        -- (`checkPredicateOutput`), so a nonlinear chain's `destDtype` is never `.bool`. A top-level
        -- statement has no seeded scan axes, so its mask basis is exactly its output axes (`retainedUids`)
        -- and its mask context is empty.
        let (sigs', chain, publishedSlot) := emitChain (fun a => PlanStep.local (.assign a))
          (fun p => PlanStep.local (.pointwise p)) (fun a => PlanStep.local (.axiswise a))
          tensorSigsAcc assignPlan rhs.nonlin slots axisPos? outputShape (dtypeOfDecl (declEnv[nm]?))
          retainedUids []
        tensorSigsAcc := sigs'
        stepsAcc := stepsAcc ++ chain
        materializedAcc := materializedAcc.push { name := nm, slot := publishedSlot }
        slotOf := slotOf.insert nm publishedSlot
    | .node n =>
        let compiled ←
          compileScan sizes declEnv n tensorSigsAcc slotOf
        -- a pinned out-of-range read of an EARLIER scan's state from this scan's blocks (this scan's
        -- own states are not in `stateSlotInfo` yet)
        checkScanBlockStatePins stateSlotInfo stmtIdx compiled.raw
        stepsAcc := stepsAcc.push (.scan compiled.raw)
        -- All state histories publish together, AFTER the scan step: the outer signatures
        -- must land at exactly the destination slots `compileScan` already fixed
        -- (`tensorSigsAcc.size + i`, in persistent-state order), and no state name is visible to the
        -- scan's own base/step reads. The published signature's dtype comes straight off
        -- `compiled.stateSigs` (established together with the state's own capture dtype inside
        -- `analyzeScan`/`assembleScan`) — never re-derived or hardcoded here.
        for h : si in [0 : compiled.stateNames.size] do
          let nm := compiled.stateNames[si]
          let destSlot := tensorSigsAcc.size
          tensorSigsAcc :=
            tensorSigsAcc.push (compiled.stateSigs.getD si { shape := #[], dtype := .f32 })
          materializedAcc := materializedAcc.push { name := nm, slot := destSlot }
          slotOf := slotOf.insert nm destSlot
          stateSlotInfo := stateSlotInfo.insert destSlot
            (nm, (compiled.raw.states[si]?.map (·.advancingDims)).getD #[])
  -- Step E: assemble and check. This should ALWAYS succeed for a schedule that passed capability
  -- preflight AND `compileScan`'s own source-facing validation — if `checkPlan` ever rejects a
  -- compiler-generated plan, that is a bug in the compiler above, not a legitimate rejection.
  -- This is also where every compiled scan meets `checkScanPlan`: `checkPlan` already dispatches
  -- `.scan` steps to it and reports a failure as `PlanStepError.scan stepIndex cause`, which
  -- `Except.mapError PlanCompileCause.invalidPlan` tags `invalidPlan` — the internal-bug channel,
  -- with the step locator already attached. Calling `checkScanPlan` a second time inside
  -- `compileScan` would duplicate that check without adding a locator it does not already carry.
  let raw : RawEvalPlan :=
    { tensorSigs := tensorSigsAcc, inputSlots := inputSlotsAcc
    , steps := stepsAcc }
  let checked ← Except.mapError PlanCompileCause.invalidPlan (checkPlan raw)
  -- Step F: assemble PreparedPlan. `requiredInputsAcc`/`inputSlotsAcc` were built positionally
  -- (hence also as a permutation) in lockstep by the same Step D loop above, so `checkBindings`
  -- should never actually reject compiler-produced input — same "this should ALWAYS succeed" spirit
  -- as `checkPlan` just above, wired through the same `Except.mapError PlanCompileCause.<arm>` pattern regardless.
  let requiredInputs ← Except.mapError PlanCompileCause.bindings (checkBindings inputSlotsAcc requiredInputsAcc)
  -- Every publication site above pushes into `materializedAcc` unconditionally; the split of the
  -- collector's private names off it is made once, here, so no push site can forget it.
  let isPrivate (b : SlotBinding) : Bool := privateNames.contains b.name
  return (checked, { requiredInputs
                   , materializedNames := materializedAcc.filter (fun b => !isPrivate b)
                   , privateSlots := (materializedAcc.filter isPrivate).map (·.slot)
                   , definedNames := definedNames.toArray })

/-- A failure raised before shape inference has produced any warnings. -/
private def bare (cause : PlanCompileCause) : PlanCompileFailure := { cause, warnings := [] }

private def prepareEvalPlanCore (sched : ScheduledProgram) (sig : InputSignature) :
    Except PlanCompileFailure PreparedPlan := do
  -- Step 0: source invariants, defensively re-established for a DIRECT schedule.
  -- `sched.decls` and `sched.stmts` are authoritative; `sched.env` and `sched.explicitSizes` are
  -- cached pipeline products and are never consulted. This runs BEFORE capability preflight, shape
  -- inference, and signature validation: an invalid source combination (a name declared
  -- tensor-bearing twice, a read whose arity contradicts its declaration, or a predicate output carrying a nonlinearity or a non-sum
  -- aggregation) is not a valid-but-unsupported backend capability, so it must not surface as one.
  -- The ORDER of the four checks below is the source
  -- pipeline's own — `resolveDecls`, `checkReadRanks`, `checkDtypes`, `schedule` (`DSL/Compile.lean`)
  -- — so a schedule violating several reports what the source compiler would report: a duplicate
  -- declaration before a rank mismatch, then each statement's predicate check, followed by the
  -- statement-order invariant. This preserves source
  -- order and scan `base ++ recur` order exactly as `checkDtypes` does; within a predicate statement,
  -- nonlinearity still precedes aggregation. All scheduled statement-level checks share
  -- `ScanStmt.sourceStmts`.
  let checked ← match validateScheduled sched with
    | .ok checked => pure checked
    | .error e => throw (bare (.sourceInvariant e))
  let sched := checked.program
  let declEnv := checked.declEnv
  -- The pinned axis sizes Step C seeds shape inference with are `checked.explicitSizes`, DERIVED
  -- from `sched.decls` by `validateScheduled` (the `declaredAxisSizes` rule `schedule` itself uses),
  -- never read out of the cached `sched.explicitSizes` field: on a hand-built `ScheduledProgram`
  -- nothing ties the cached map to the declarations, so a stale `i ↦ 4` against `axis i : ℕ = 3`
  -- would silently size every `i`-shaped tensor wrong. `sizeSchedule` consumes it.
  -- Read ARITY is the second source invariant, in the source pipeline's own position: `resolveDecls`
  -- (duplicate declarations) then `checkReadRanks` then `checkDtypes` (the predicate rule below),
  -- so a schedule violating both a rank rule and a predicate rule reports the rank. A
  -- `tensor X(i, j)` declaration read as `X[i]` must not compile against a rank-1 supplied signature
  -- when the source pipeline rejects it (`CompileError.rankMismatch`). The
  -- shared `checkScheduledReadRanks` (`Structural.lean`) is the same rule AND the same
  -- `.plain`/scan-`base ++ recur` traversal `checkScheduledDtypes` uses, over `sched.stmts`
  -- as presented, with `extNames` re-derived rather than read from the cached field.
  -- Statement ORDER is the third source invariant, and the one `orderedExtNames` below silently
  -- depends on: "reads minus produced" is order-INSENSITIVE, so a read whose producer comes LATER
  -- is classified internal (no input slot, no signature demanded) while `resolveSource`'s `getD`
  -- then resolves it to slot ZERO — a same-shaped input aliased, a wrong answer, no diagnostic.
  -- `schedule` establishes the order (`topoSort`) and fails loud on what it cannot order
  -- (`isTopoOrdered` ⇒ `cyclicDataflow`); a hand-built schedule bypasses both, so re-establish it
  -- here with the SAME predicate and the same error, over `sched.stmts` as presented. Rejecting is
  -- the whole point: reordering here would silently accept a schedule whose statement order —
  -- `ScheduledProgram.stmts`' own documented "producers precede consumers" — is already wrong.
  -- Step 0b: schedule-wide STORAGE KIND, derived from the same authoritative `sched.decls` through
  -- `scheduleStorageKind` (`DSL/Pipeline/ScheduledValidation.lean`) — one scan in USED-NAME order
  -- (external reads first, then every written name, scan scratch included), never declaration
  -- order, and never `ScanStmt.outputs` (which omits a scan's recurrence-only scratch).
  --
  -- A MIXED f32/f64 schedule is rejected outright, naming the first used name that disagrees with
  -- the kind an earlier used name established: nothing in this compiler or either worker expresses
  -- a per-tensor precision boundary, so a mixed graph has no defined meaning to compile. An
  -- UNDECLARED external is a real f32 tensor (`storageConstraintOfName?`, `DSL/Ast.lean`, mirroring
  -- `dtypeOfDecl none = .f32`), so an f64 graph reading one is mixed and is rejected here — every
  -- real external in an f64 graph must be declared `tensor f64`.
  --
  -- A HOMOGENEOUS f32 schedule is admitted and specialized through the binary32 checker.
  -- `storage` selects Step B's
  -- signature-admission rule below, Step D's destination algebra (`algebraForDest`), and Step E's
  -- graph checker (`checkPlan` derives the same kind from the plan it builds: its outer signature
  -- table, or — when that table is bool-only — its scan blocks' tables, where scan scratch lives).
  let storage ← match scheduleStorageKind declEnv sched.stmts with
    | .error nm =>
        -- A private per-writer clone `T#k` is reported as the user's tensor `T` (as `evalScheduled`).
        let shown := if checked.privateNames.contains nm then collectorOwner nm else nm
        throw (bare (.capability
                  (.unsupportedDtype s!"{shown}: mixed f32/f64 storage in one schedule")))
    | .ok k => pure k
  -- Step A: capability preflight.
  match capabilityPreflight sched with
  | .error e => throw (bare (.capability e))
  | .ok () => pure ()
  -- Step B: storage-aware input signature validation, in first-seen-read order.
  --
  -- For a `.float64` schedule the rule is unchanged: every dtype the binary64 checker admits at all
  -- (`dtypeAdmitted`, `Check.lean`) is checked first, THEN the declaration-derived expectation
  -- (`dtypeOfDecl declEnv[nm]?`). The two checks are deliberately separate: an
  -- inadmissible dtype (`f32`, which has no checked binary64 carrier) is
  -- `dtypeNotAdmitted` regardless of what the declaration expects,
  -- while an admitted-but-wrong dtype (e.g. `bool` supplied for a non-predicate name) is
  -- `dtypeMismatch`, carrying both dtypes so a caller does not have to re-derive either.
  --
  -- For a `.float32` schedule the admission gate is SKIPPED, not re-pointed at `dtypeAdmittedF32`.
  -- Every real external of an f32 schedule is declared `tensor f32`, declared plain `tensor`, or
  -- undeclared, and every Boolean one is `predicate`-declared, so `dtypeOfDecl` commits every
  -- name here to `.f32` or `.bool` and the expectation check below is already exhaustive. Pointing the gate at
  -- `dtypeAdmittedF32` would only relabel the one interesting case, a supplied `.f64` signature for
  -- an f32-declared name, from the informative `dtypeMismatch nm .f32 .f64` (two known sides
  -- disagreeing about precision) to a bare "not admitted", losing the expectation.
  -- A signature entry naming a tensor the program DEFINES is refused FIRST,
  -- before any required-input check, mirroring the run-time `inputIsDefined` refusals. `sched` is the
  -- COLLECTED schedule, so this covers public outputs, private `T#k` clones, collectors and scan
  -- scratch. Iterated in schedule write order (not the signature map) so the first offender is
  -- deterministic; the final `PlanBindings` construction reuses this binding for `definedNames`.
  let definedNames := (sched.stmts.flatMap ScanStmt.writes).eraseDups
  match firstDefinedName definedNames.toArray (fun nm => sig.tensors.contains nm) with
  | some nm => throw (bare (.inputSignature (.definedName nm)))
  | none => pure ()
  let extOrder := checked.extNames
  for nm in extOrder do
    match sig.tensors[nm]? with
    | none => throw (bare (.inputSignature (.missingSignature nm)))
    | some ts =>
        match storage with
        | .float64 =>
            unless dtypeAdmitted ts.dtype do
              throw (bare (.inputSignature (.dtypeNotAdmitted nm ts.dtype)))
        | .float32 => pure ()
        let expected := dtypeOfDecl (declEnv[nm]?)
        unless ts.dtype == expected do
          throw (bare (.inputSignature (.dtypeMismatch nm expected ts.dtype)))
  -- Step C: shape inference, then the collector shape obligations — `sizeSchedule`
  -- (`Eval/CollectorShape.lean`), the pipeline `evalScheduled` sizes with too. It flattens
  -- `sched.stmts` in SOURCE order and presents scan-local scatters to inference as
  -- assignments; its collector-shape failures carry the inference warnings like an inference
  -- failure does.
  let (sizes, warnings) ← match sizeSchedule checked sig.shapeOf with
    | .ok r => pure r
    | .error f =>
        match f.error with
        | .shape cause => throw { cause := .shape cause, warnings := f.warnings }
        | .compile _ | .unknownTensor .. | .invalidSeed .. | .unaryDomain ..
        | .invalidNormAxis _ | .scatterWriteOutOfRange .. | .unsupportedScatterNonlin _
        | .invalidScanNode _ | .unsupportedDtype _ | .baseWriteNotAtBoundary ..
        | .baseWritesOverlap .. | .duplicateStateResult .. | .duplicateScratchProducer ..
        | .inconsistentStateExtent .. | .scanWriteRowNotAdmitted .. | .scanSeededAxisAsOutput ..
        | .stateReadInBaseBlock .. | .plainStatePinOutOfRange ..
        | .unmarkedReductionAxis .. | .multipleMarkedReductionAxes .. | .inputIsDefined _ =>
            -- Unreachable given the current implementation (every throw site in `SizeInfer.lean`/
            -- `SizeSolve.lean`/`sizeSchedule` is `.shape`-tagged; a non-shape error added to
            -- `sizeSchedule` must get its own arm here, not this relabelling) — narrow fallback rather than widening
            -- `PlanCompileCause.shape`'s field type, which would destroy `DecidableEq`/`BEq` on
            -- every `PlanCompileCause` arm, not just this one.
            throw { cause := .shape (.solveFailure { kind := .inconsistent, detail? := some "unreachable: non-.shape EvalError from shape inference" })
                   , warnings := f.warnings }
  -- Steps D-F fail with a bare cause; the warnings from shape inference are attached once, here
  let (plan, bindings) ←
    (compileSteps sched sig declEnv sizes extOrder definedNames checked).mapError
      (fun cause => { cause, warnings })
  (PreparedPlan.ofParts plan bindings warnings).mapError
    (fun cause => { cause := .preparedBindings cause, warnings })

/-- THE entry point: every refusal, from whichever step raised it, names the user's tensor and not a generated state-scatter
scratch (`<state>__scatter`, recorded in `sched.scratchOwners`). Renamed once, here, over every cause
and warning, so no step has to remember to do it. -/
def prepareEvalPlan (sched : ScheduledProgram) (sig : InputSignature) :
    Except PlanCompileFailure PreparedPlan :=
  let own := scratchOwnerName sched.scratchOwners
  match prepareEvalPlanCore sched sig with
  | .ok pp => .ok (pp.mapWarnings (·.renameScratch own))
  | .error f => .error (f.renameScratch own)

end LeanNCD.Eval.Plan
