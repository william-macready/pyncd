import LeanNCD.DSL.Ast
import LeanNCD.DSL.Pipeline.Types
import LeanNCD.Eval.Plan.Error
import LeanNCD.Eval.Plan.Prepared
import LeanNCD.Eval.Plan.EvalPlan
import LeanNCD.Eval.Plan.Signature
import LeanNCD.Eval.Contract
import LeanNCD.Eval.Scatter   -- `scatterSourceAxes`: ONE definition of a scatter's source axes,
                              -- shared with the reference evaluator (see Step D's scatter branch)
import LeanNCD.DSL.Pipeline.Lowering
import LeanNCD.DSL.Pipeline.ScheduledValidation
import LeanNCD.Eval.CollectorShape
import LeanNCD.Eval.Scan   -- `scanScatterSourceAxes`: the reference scan's scatter source basis

/-!
# Source compiler: capability preflight (Wave C C4) and scan specialization (Wave F F4)

Ports C0's already-verified classification logic (`PlanContract.classify*`,
`test/Eval/Plan/ContractTest.lean`) and F0's scan classification
(`PlanContract.WaveF.classifyScan*`, `test/Eval/Plan/ScanContractTest.lean`) from test-only
`Classification`-valued classifiers into real production entry points that throw `CapabilityError`.

`prepareEvalPlan` runs the phases proposal §7.5 fixes, in this order and no other: source-invariant
re-establishment for a direct schedule (0 — declaration environment and predicate-output rules,
shared with the source pipeline), capability preflight (A), external signature validation (B), static shape inference over plain AND scan
base/recurrence assignments (C), source-ordered specialization (D), checked-plan validation (E),
and bindings (F). Per-statement assignment residualization is shared by all three assignment kinds
through `residualizeAssignment` (F4 Task 2); `compileScan` (F4 Task 3) adds everything a scan needs
around it — state/scratch classification, geometry, captures, write maps, and the source-facing
`ScanCompileError` validation that must precede `checkScanPlan` so a checker rejection stays what it
is meant to be: a compiler bug, reported as `invalidPlan`.
-/

namespace LeanNCD.Eval.Plan

/-- Axis declarations (`.axis`, `.iter`) are structurally accepted regardless of use — rejection for
    scan usage happens at the `ScanStmt` check below, not at the declaring axis. `.freeNorm` usage is
    likewise checked at the `LHSSlot` check below, but (Thread 4) only rejected there for a
    scan-block statement — a top-level `.freeNorm` is now admitted (`checkLHSSlot`). A `.predicate`
    declaration is now (Task 4.3) structurally ADMITTED too: `prepareEvalPlan` derives its Boolean
    destination signature/algebra from `dtypeOfDecl` (`Signature.lean`) instead of rejecting it here.
    `booleanOutput` has no producer left in this file, retained on `CapabilityError` for the same
    reason `scanNode`/`unaryFactor`/`maskOrPredicate` are — a serialized rejection from before this
    thread may still carry it, and deleting a shipped closed-family constructor is itself a semantic
    version change (§9.2). -/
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

/-- `.freeNorm` is admitted structurally here (Thread 4): a plain statement's LHS may now carry a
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

/-- The SCATTER-statement analogue of `checkLHSSlot`, and the one place S-A's affine LHS form is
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
    constant slot, below); a row naming more than one source axis (`Out[i+j]`) is ADMITTED since the
    multi-axis extent rule (M1: `LHSSlot.outExtent` is the exact reach, computed from the same corner
    formula as the range check), and only the scan-block sibling still refuses it.

    **`.affine (.const n)` (`Out[3]`) — `scatterOrAffineLhs`.** The rejection is decided on the index
    expression's own CONSTRUCTOR, deliberately, because that is precisely what the divergence turns
    on: `.const` is the single `LHSSlot.outExtent` arm that is not `bias + Σ coeff · size` — it
    answers `n + 1`, a constant COORDINATE re-read as an extent. The reference evaluator's
    `scatterOutShape` calls `outExtent` on the source slot and so gets `n + 1`; this emitter derives
    `destShape` through `scatterDestExtent`, the reconstruction `checkScatter` validates against,
    which always takes the `.affine` arm and so gets `n`. Admitting the form would ship that silent
    disagreement. Since slice A T3 `lowerArith` never lets the form through: it lowers a constant slot
    (on both the `.assign` and the `.scatter` arm) to the unit-axis placement `n + 1·u`
    (`lowerConstSlots`), whose extent both derivations agree on. This arm therefore means "a
    hand-built `ScheduledProgram` that bypassed `lowerArith` handed the preflight a raw constant"
    (or a scan statement, which `lowerConstSlots` leaves alone).

    **A row naming more than one source axis (`Out[i+j]`) — `multiAxisScatterLhs`, scan-local only**
    (`multiAxisAdmitted := false`), classified by `scatterAffineClass`, which calls `idxAffineForm`
    rather than re-reading constructors. Top level admits it: the placement row already carries one
    coefficient per source axis and the extent and range checks share one corner formula.

    **A ZERO coefficient is NOT a rejection, and is not the `.const` case.** `Out[0*i]` elaborates to
    `.affine (.scale 0 i)` (`elabTLLHSSlot`'s `n*x` arm, `n = 0`), is surface-reachable, passes
    `lowerArith` (`lowerConstSlots` rewrites only `.affine (.const _)`), and is the empty-destination
    degeneracy Task 3 designed for and `ScatterCheckTest` pins. Both extent derivations agree on it —
    `outExtent`'s `.scale` arm gives `0 · size = 0` and the placement-row reconstruction gives the
    same `0` — so it compiles to a real `ScatterPlan` with `destShape = #[0]` (since B6 `prepareEvalPlan` then rejects it with `ShapeError.scatterImageOutOfRange`: every write is outside the empty destination). This is why the
    `.const` test above is on the constructor and not on "the normalised coefficient list is empty":
    `normalizeCoeffs` DROPS zero coefficients (`addCoeff`), so an emptiness test conflates
    `.scale 0 i` and `.affine c₀ [(0, i)]` with `.const n` and would reject all three under a locator
    naming only the last. It did, briefly; `CompileTest`'s `Out[0*i]` fixture and
    `ScatterCompileTest`'s S9 now pin the distinction from both ends. -/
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
    a scan and are therefore admitted in addition to S-A's free and single-axis affine forms.
    Normalized multi-axis rows are still refused here (F3-b). A multi-axis row can collide inside
    one statement, and the checked scan path cannot place a colliding scan-local write yet, while
    the reference already sums it (F3-a). Only the top-level sibling admits a multi-axis row. A
    RAW constant affine slot is also still refused here, but a surface program never reaches this
    preflight with one: `lowerArith` (`lowerConstSlots`) rewrites it to a single-axis unit-axis row
    first (F3-b stage 1), so only a hand-built schedule that bypasses `lowerArith` carries one.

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

/-- A scatter's own nonlinearity admission, and the one restored producer of the retained
    `unsupportedNonlin` constructor. Only `.identity` is admitted, matching the reference evaluator
    exactly: `evalScatter` (`Eval/Scatter.lean`) rejects a non-identity `rhs.nonlin` outright rather
    than silently dropping it, and `checkScatterNonlin` (`DSL/Pipeline/Structural.lean`) is the
    source path's primary gate for the same rule. Step D's scatter emitter applies no nonlinearity,
    so anything admitted here would be silently erased — the precise defect the reference's own
    defensive check exists to prevent. Deliberately NOT `checkNonlinTopLevel`, which admits
    `.pointwise`/`.axiswise` because the plain branch compiles them into a real step chain. -/
def checkNonlinScatter (stmtName : String) : Nonlin → Except CapabilityError Unit
  | .identity    => pure ()
  | .pointwise _ => throw (.unsupportedNonlin s!"{stmtName}: scatter nonlinearity")
  | .axiswise .. => throw (.unsupportedNonlin s!"{stmtName}: scatter nonlinearity")

/-- `.unaryFn` is now structurally admitted (unary-factor thread): `residualizeAssignment` lowers it
    to a `ReadPlan` carrying `unary := some op`, and Dense's `gatherFactorWith` applies the function
    after the out-of-bounds pad. This diverges from C0's frozen `classifyFactor`
    (`test/Eval/Plan/ContractTest.lean`), which still classifies `.unaryFn` as `.rejected
    "unaryFactor"` — the same deliberate divergence `checkNonlinTopLevel`/`checkAggOp` carry for the
    constructs their threads admitted. The `unaryFactor` `CapabilityError` constructor is retained
    producer-less (like `scanNode`), since a serialized Wave C rejection may still carry it.

    `.iverson` is likewise now structurally admitted (predicate/mask parity thread):
    `residualizeAssignment` lowers a source Iverson `BoolExpr` into a positional `PosBoolExpr` factor
    through `lowerFactorPredicate`. This preflight's `.iverson` arm was one of the two
    `CapabilityError.maskOrPredicate` producers removed in that thread; the constructor is retained
    producer-less, same discipline as `unaryFactor`/`scanNode`. -/
def checkFactor (_stmtName : String) : Factor → Except CapabilityError Unit
  | .read ..       => pure ()
  | .iverson _     => pure ()
  | .unaryFn _ _ _ => pure ()

/-- Top-level (`.plain`) statement admission (Thread 4): `.pointwise`/`.axiswise` are now
    structurally admitted — `prepareEvalPlan`'s `.plain` branch compiles them into a real
    `.assign → .pointwise`/`.axiswise` chain. Whether a given statement's LHS slots actually agree
    with its `Nonlin` (a `·`-marked axis present exactly once, masked or not — Slice 5 admitted
    masked axiswise too) is NOT checked here — that needs the whole slot list, checked once by
    `resolveNonlinAxis` at compile tier, not duplicated at preflight. -/
def checkNonlinTopLevel (_stmtName : String) : Nonlin → Except CapabilityError Unit
  | .identity    => pure ()
  | .pointwise _ => pure ()
  | .axiswise .. => pure ()

/-- Scan-block (`base`/`recur`) statement admission (Thread 4 Task 4): `.pointwise`/`.axiswise` are
    now structurally admitted, identically to `checkNonlinTopLevel` above — `compileScan` compiles a
    nonlinear base/recurrence statement into the same `.assign → .pointwise`/`.axiswise` block-step
    chain the plain path builds. Whether the slot list agrees with the `Nonlin` (a `·`-marked axis
    present exactly once, masked or not) is again NOT checked here — `resolveNonlinAxis` at compile
    tier does it, once, against the whole slot list. Masked axiswise is admitted there too (Slice 5),
    lowered via `lowerMaskPredicate`; `NonlinCompileError.maskedAxiswiseNotSupported` has no producer
    left. -/
def checkNonlinScanBlock (_stmtName : String) : Nonlin → Except CapabilityError Unit
  | .identity    => pure ()
  | .pointwise _ => pure ()
  | .axiswise .. => pure ()

/-- Aggregation-op admission. `.max`/`.min` are now admitted — they compile to the tropical
    semirings max-plus / min-plus (`algebraForAgg`) the reference `Combine.max`/`Combine.min` evaluate. Like
    `checkNonlinTopLevel`'s admission of `.pointwise`/`.axiswise`, this diverges from C0's frozen
    `classifyAggOp` (`test/Eval/Plan/ContractTest.lean`), which still classifies `.max`/`.min` as
    `unsupportedAgg`; the divergence is deliberate and documented, not a stale mirror. The
    `stmtName` parameter is retained (unused now) so the signature stays uniform with the other
    per-statement sub-checks. -/
def checkAggOp (_stmtName : String) : AggOp → Except CapabilityError Unit
  | .sum => pure ()
  | .max => pure ()
  | .min => pure ()

/-- One `Stmt`'s capability check. Sub-construct order (LHS slots, then `agg`, then `nonlin`, then
    factors) mirrors C0's `classifyStmt` (`test/Eval/Plan/ContractTest.lean`) — the first rejected
    sub-construct determines the reported category. This is no longer an exact mirror for the
    `nonlin` sub-construct specifically: C0's frozen `classifyNonlin` still rejects
    `.pointwise`/`.axiswise` outright, while this function's own `checkNonlinTopLevel` (Thread 4)
    admits both at top level. It is also no longer an exact mirror for `.scatter`: C0's frozen
    `classifyStmt` rejects a scatter statement outright without inspecting its payload, while S-A
    admits a TOP-LEVEL one and checks its sub-constructs in the same order an assignment's are
    checked (slots, `agg`, `nonlin`, factors), with `checkScatterLHSSlot`/`checkNonlinScatter` in
    place of the assignment's own two (collisions fold with the destination ⊕, so there is no
    scatter-options check). `recurMorphism` is still rejected outright. -/
def checkStmt : Stmt → Except CapabilityError Unit
  | .assign nm slots rhs => do
      for s in slots do checkLHSSlot nm s
      checkAggOp nm rhs.agg
      checkNonlinTopLevel nm rhs.nonlin
      for t in rhs.body.terms do
        for f in t.factors do checkFactor nm f
  | .scatter nm slots rhs => do
      for s in slots do checkScatterLHSSlot nm s
      checkAggOp nm rhs.agg
      checkNonlinScatter nm rhs.nonlin
      for t in rhs.body.terms do
        for f in t.factors do checkFactor nm f
  | .recurMorphism nm .. => throw (.recurrenceOrCallback nm)

/-- The scan-context analogue of `checkLHSSlot`: inside a `.scan` node's own `base`/`recur` lists,
    `.iterAt`/`.iterNext` are the very constructors that MAKE it a scan, so both are admitted here.
    `.affine` stays rejected for an `.assign`, exactly as for a plain `.assign` (`checkLHSSlot`);
    scan `.scatter` statements use `checkScanScatterLHSSlot` instead. `.freeNorm` is now (Thread 4 Task 4)
    admitted here too, identically to the top-level `checkLHSSlot`: a `·`-marked axis is a real
    output axis on a nonlinear scan statement, which `compileScan` now lowers. Ported from F0's
    verified `PlanContract.WaveF.classifyScanLHSSlot` (`test/Eval/Plan/ScanContractTest.lean`), same
    constructor order, `Classification` replaced by a real `CapabilityError`.

    Deliberately does NOT replace `checkLHSSlot`: a genuinely plain (non-scan) statement using
    `.iterAt`/`.iterNext` is still Wave C's `unsupportedLhsSlot`, since outside a scan node there is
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
    `checkNonlinScatter`. The `nonlin` sub-check `checkNonlinScanBlock` for assignments
    (Thread 4 Task 4) admits `.pointwise`/`.axiswise` identically to `checkStmt`'s
    `checkNonlinTopLevel` — `agg` and factor checking stay identical. Ported from F0's
    `classifyScanBlockStmt`.

    **Necessary, not sufficient** — and deliberately so. Like F0's classifier, this is applied
    uniformly to `base ++ recur`, so it does NOT check that a base statement uses `.iterAt` rather
    than `.iterNext` (or vice versa for recurrence), nor that each state has exactly one all-axis
    `.iterNext` result, nor that a `·`-marked axis agrees with the statement's `Nonlin`. Those need
    the scan's context-axis list and, for extents/geometry, inferred sizes — neither available at
    preflight — so they belong to `compileScan`'s `ScanCompileError`/`resolveNonlinAxis` tier further
    down this file, not here. -/
def checkScanBlockStmt (scratch : Bool := false) : Stmt → Except CapabilityError Unit
  | .assign nm slots rhs => do
      for s in slots do checkScanLHSSlot nm s
      checkAggOp nm rhs.agg
      checkNonlinScanBlock nm rhs.nonlin
      for t in rhs.body.terms do
        for f in t.factors do checkFactor nm f
  | .scatter nm slots rhs => do
      for s in slots do checkScanScatterLHSSlot nm scratch s
      checkAggOp nm rhs.agg
      checkNonlinScatter nm rhs.nonlin
      for t in rhs.body.terms do
        for f in t.factors do checkFactor nm f
  | .recurMorphism nm .. => throw (.recurrenceOrCallback nm)

/-- Whole-`ScanStmt` capability check. `.plain` is unchanged Wave C. A `.scan` is now admitted
    syntactically (F4) when it declares at least one advancing axis and every base/recurrence
    statement individually passes `checkScanBlockStmt` — `base ++ recur` in that order, so the first
    rejected statement in source order wins. `.scanPre` remains rejected, but as
    `recurrenceOrCallback` rather than `scanNode`: its payload is a pre-built step morphism (the
    `Stmt.recurMorphism` escape hatch), which is precisely what that existing constructor already
    names for the un-grouped form — reusing it rather than adding a second constructor for the same
    concept (proposal §5.2, plan §4.1).

    `scanNode` therefore has no producer left in this file. It is retained on `CapabilityError`
    because a `RawEvalPlan`/`PreparedPlan` consumer may still hold a serialized Wave C rejection
    carrying it, and because deleting a shipped closed-family constructor is itself a semantic
    version change (§9.2's discipline). -/
def checkScanStmt : ScanStmt → Except CapabilityError Unit
  | .plain s      => checkStmt s
  | .scan nm axes base recur _ => do
      if axes.isEmpty then throw (.noAdvancingAxis nm)
      for s in base do checkScanBlockStmt false s
      -- a recurrence statement whose name no base statement writes is step-local scratch.
      let stateNames := base.map Stmt.lhsName
      for s in recur do checkScanBlockStmt (!stateNames.contains s.lhsName) s
  | .scanPre nm .. => throw (.recurrenceOrCallback nm)

/-- Capability preflight over a whole `ScheduledProgram`: decls in order, then stmts in order, first
    failure wins. `dynamicShape` is never thrown below (see `CapabilityError`'s doc comment);
    `unsupportedDtype` is thrown here only by `checkDecl`, for a complex element type.

    After the per-`ScanStmt` checks, one further pass over every source statement, including scan
    base and recurrence lists, rejects any `Stmt.assign` whose LHS `slotsBecomeScatter`
    (`unloweredScatterAssign`), REGARDLESS of dtype — such an assign is a scatter-shaped write that
    was never lowered to `Stmt.scatter`. `lowerArith` reclassifies every such assign on the source
    path, so this fires only on a hand-built `ScheduledProgram`; an unlowered scatter-shaped assign
    has no agreed semantics between the two backends, so it is refused rather than run.

    A well-formed `Stmt.scatter` is admitted whatever its destination dtype. A `predicate`/`bool`
    destination runs the Boolean `(∧, ∃)` algebra (`algebraForDest`), which agrees with the
    reference `evalScatter` (dtype-aware through `combineFor`): collisions OR, an unwritten cell is
    `0` (`BoolDestScatterTest`). It was refused until that agreement was verified.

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
      | .recurMorphism .. => pure ()

open Std
open LeanNCD.Eval (ShapeError EvalWarning EvalError EvalFailure termAxisUIDs)

private def liftCapability (warnings : List EvalWarning) :
    Except CapabilityError α → Except PlanCompileFailure α
  | .ok a => .ok a
  | .error e => .error { cause := .capability e, warnings }

private def liftShape (warnings : List EvalWarning) :
    Except ShapeError α → Except PlanCompileFailure α
  | .ok a => .ok a
  | .error e => .error { cause := .shape e, warnings }

private def liftPlanError (warnings : List EvalWarning) :
    Except PlanStepError α → Except PlanCompileFailure α
  | .ok a => .ok a
  | .error e => .error { cause := .invalidPlan e, warnings }

private def liftBindings (warnings : List EvalWarning) :
    Except BindingsError α → Except PlanCompileFailure α
  | .ok a => .ok a
  | .error e => .error { cause := .bindings e, warnings }

private def liftNonlin (warnings : List EvalWarning) :
    Except NonlinCompileError α → Except PlanCompileFailure α
  | .ok a => .ok a
  | .error e => .error { cause := .nonlin e, warnings }

/-- The `throw`-site counterpart of the `lift*` family above, for the one phase that raises its own
    errors directly rather than adapting another checker's `Except`: `compileScan` builds a
    `ScanCompileError` at dozens of sites and has no upstream `Except` to lift, so a value
    constructor reads better there than a `lift` wrapper around `throw`. -/
private def scanErr (warnings : List EvalWarning) (e : ScanCompileError) : PlanCompileFailure :=
  { cause := .scan e, warnings }

/-- A pinned literal on a scan state's ADVANCING dimension names a history slot, so outside
    `[0, extent)` it is an error rather than a zero-pad (free, shifted and non-advancing-dimension
    reads keep the pad). `statePinOutOfRange` is the pure rule. The rule covers a plain statement AND
    a LATER scan's base/step block reading an earlier scan's published state (the constructor keeps
    its `plain` name, which predates the block case). Shared by the general `.plain` branch and the
    `.plain (.scatter …)` branch of `prepareEvalPlan`, which range-check the `AssignPlan` of the
    statement's own compute half (a read's `sourceSlot` is already an outer slot: `outerSlot` is
    `some`), and by `checkScanBlockStatePins`, whose block-local read `sourceSlot` is a capture input
    index that `outerSlot` maps to the outer slot it captures (`none`: not an outer slot). -/
private def checkPlainStatePins (warnings : List EvalWarning)
    (stateSlotInfo : HashMap TensorSlot (String × Array Nat)) (stmtIdx : Nat)
    (plan : AssignPlan) (outerSlot : TensorSlot → Option TensorSlot := some) :
    Except PlanCompileFailure Unit := do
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
              throw (scanErr warnings
                (.plainStatePinOutOfRange stateName stmtIdx ti fi d bias extent))

/-- The block half of the pinned-read rule (`checkPlainStatePins`): a scan's base block and step block
    read an EARLIER scan's published state through an `.external` capture. Each block's assignments
    are checked in order (base, then step); `termIndex`/`factorIndex` index within the offending
    assignment, and `stmtIdx` is the `.scan`'s statement index. Called before this scan's own states
    enter `stateSlotInfo`, so only earlier scans' states are consulted; the scan's own states are
    `.state` captures (not `.external`), checked by `stateReadCausalGuarded`. -/
private def checkScanBlockStatePins (warnings : List EvalWarning)
    (stateSlotInfo : HashMap TensorSlot (String × Array Nat)) (stmtIdx : Nat)
    (raw : RawScanPlan) : Except PlanCompileFailure Unit := do
  for (blk, caps) in [(raw.baseBlock, raw.baseCaptures), (raw.stepBlock, raw.stepCaptures)] do
    let outer (s : TensorSlot) : Option TensorSlot :=
      (caps.find? (·.inputSlot == s)).bind (fun c =>
        match c.source with | .external g => some g | .state _ => none)
    for step in blk.steps do
      -- A scratch scatter's reads live in its `compute` half (`BlockStep.assign?` is `none` for it).
      let a? := match step with | .scatter s => some s.compute | _ => step.assign?
      if let some a := a? then
        checkPlainStatePins warnings stateSlotInfo stmtIdx a outer

/-- External names in first-seen-read order, DERIVED from `sched.stmts` (reads minus produced) by
    the shared `orderedExternalNames` (`DSL/Pipeline/Lowering.lean`) — the same calculation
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

/-- The retained placement axis of a plain statement's LHS slot — `.free` and, since Thread 4's
    `checkLHSSlot` relaxation, `.freeNorm` alike (a `·`-marked axis is still a real output axis;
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

/-- Unreachable post-preflight for BOTH of its call sites, but for two different reasons now that
    S-A admits a top-level scatter.

    `.recurMorphism` is rejected outright by `checkStmt`/`checkScanBlockStmt` (Step A) before
    `prepareEvalPlan` ever calls this — for a plain statement AND for every base/recurrence statement
    inside an admitted `.scan`, which is why `compileScan` reuses this same helper rather than
    repeating the destructuring.

    At top level a scatter never reaches here because Step D's `.plain` branch matches it first and
    hands it to the scatter emitter. Scan blocks use `scanPartsOrFail` instead, so their admitted
    scatters cannot be mistaken for plain assignments.

    Kept total (rather than assuming `.assign` via a partial match) so a future `Stmt` constructor is
    a compile error here, not a silent fallthrough. -/
private def assignPartsOrFail (context : String) : Stmt →
    Except CapabilityError (String × List LHSSlot × RHSExpr)
  | .assign nm slots rhs => pure (nm, slots, rhs)
  | .scatter .. => throw (.scatterOrAffineLhs context)
  | .recurMorphism .. => throw (.recurrenceOrCallback context)

private def scanPartsOrFail (context : String) : Stmt →
    Except CapabilityError (String × List LHSSlot × RHSExpr × Bool)
  | .assign nm slots rhs => pure (nm, slots, rhs, false)
  | .scatter nm slots rhs => pure (nm, slots, rhs, true)
  | .recurMorphism .. => throw (.recurrenceOrCallback context)

private def scanOutputUids (slots : List LHSSlot) : List UID :=
  slots.flatMap (fun sl => match sl with
    | .iterAt .. | .iterNext _ => []
    | _ =>
        let (_, coeffs) := idxAffineForm sl.outIdx
        (SizeSolve.normalizeCoeffs coeffs).map (·.2))

private def scanPlacementUids (slots : List LHSSlot) : List UID :=
  slots.flatMap (fun sl => match sl with
    | .affine e =>
        let (_, coeffs) := idxAffineForm e
        (SizeSolve.normalizeCoeffs coeffs).map (·.2)
    | _ => sl.axisUID?.toList)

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

private def scanOutputRowExtent (outputShape : Array Nat) : Option WriteRowKind → Option Nat
  | some (.free p) => some (outputShape.getD p 0)
  | some (.strided p scale offset) =>
      let row := (Array.range outputShape.size).map (fun q => if q == p then scale else 0)
      scatterDestExtent outputShape row offset
  | some (.pinned _) | some (.advancing _) | none => none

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

/-- The source-facing out-of-range placement rejection (B6). A scatter write outside the destination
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
    correctly fails on. Not in the original algorithm sketch; added while verifying this task. -/
private def resolveSizeOrFail (sizes : HashMap UID Nat) (site : UnsizedAxisSite) (uid : UID) :
    Except ShapeError Nat :=
  match sizes[uid]? with
  | some n => pure n
  | none => throw (.unsizedAxis uid site)

/-- Fold every pinned axis's contribution into `row`'s bias and drop it from both the coefficient
    row and the basis, preserving the relative order of the remaining positions. `row` must be
    `idxToRow basis e` for some `e` — one coefficient per `basis` position. This is proposal
    §4.4's base-assignment pin substitution ("substitute every `iterAt` pin into every normalized
    RHS affine row; add every pinned coefficient's contribution to the bias; remove pinned UIDs
    from the residual basis"), generalized over any pin set so `residualizeAssignment` below can
    serve both an empty-pin plain caller (this task) and a future non-empty-pin base caller
    (Task 3) with the same code. -/
private def substitutePins (pins : HashMap UID Int) (basis : List UID) (row : List Int × Int) :
    List Int × Int :=
  let (coeffs, bias) := row
  let indexed := basis.zip coeffs
  let extraBias := indexed.foldl (fun acc (u, c) => acc + (pins[u]?).getD 0 * c) 0
  let residualCoeffs := indexed.filterMap (fun (u, c) => if (pins[u]?).isSome then none else some c)
  (residualCoeffs, bias + extraBias)

/-- Hand-worked sanity check (proposal §4.4's own worked example): pinning `u := 5` into
    `7 + 2u - 3v + 4u` over basis `[u, v]` leaves residual basis `[v]`, coefficient row `[-3]`
    (`2 + 4 = 6` on `u`, dropped), bias `7 + 6·5 = 37`. Checked directly here (`substitutePins` is
    `private`, so only this file can reach it) rather than deferred to Task 3, whose base-write
    caller is the first real, non-empty-pin CALLER of `residualizeAssignment` — but not the first
    correctness check of the substitution arithmetic itself. -/
private def pinCheckU : AxisSpec := { name := "u", uid := 9001, kind := .nat }
private def pinCheckV : AxisSpec := { name := "v", uid := 9002, kind := .nat }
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
    `lowerFactorPredicate` (and Task 5.3's `lowerMaskPredicate`), never directly. -/
private def lowerPredArithPos (pins : HashMap UID Int) (basis : List UID) :
    PredArith → PosPredArith
  | .embed e =>
      let (coeffs, bias) := substitutePins pins basis (idxToRow basis e)
      .affine { coeffs := coeffs.toArray, bias }
  | .mul a b => .mul (lowerPredArithPos pins basis a) (lowerPredArithPos pins basis b)
  | .iabs a => .iabs (lowerPredArithPos pins basis a)

/-- The private recursive `BoolExpr → PosBoolExpr` core: the single lowering shared by
    `lowerFactorPredicate` (factor policy: `context ++ output ++ reduction`, real pins) and Task 5.3's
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
    `BoolExpr → PosBoolExpr` core (`lowerBoolExprPos`); the other is Task 5.3's `lowerMaskPredicate`,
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
    is Wave C's real sum-product; `max`/`min` are the tropical semirings max-plus / min-plus
    (`⊗ = +` with identity `0`; `⊕` = NaN-propagating `max`/`min` with identity `−∞`/`+∞`), matching
    the reference `Combine.max`/`Combine.min`. The `zeroPad` out-of-bounds pad of a bare read is
    the algebra's `reduceId` (0_K: `-inf` for max-plus, `+inf` for min-plus); a unary read pads with `0` (then applies its function) in a real or Boolean statement, and with that same 0_K, unapplied, in a tropical one. -/
def algebraForAgg : AggOp → ContractionAlgebra
  | .sum => admittedAlgebra
  | .max => admittedAlgebraMax
  | .min => admittedAlgebraMin

/-- The binary32 counterpart of `algebraForAgg`: the same three aggregations over the `f32` algebra
    table (`admittedAlgebrasF32`, `Check.lean`), whose identities are `ScalarConst.f32` bit patterns.
    A separate function rather than a dtype parameter on `algebraForAgg` so each table stays
    independently readable against `checkAssignF32`'s own admission list. -/
def algebraForAggF32 : AggOp → ContractionAlgebra
  | .sum => admittedAlgebraF32
  | .max => admittedAlgebraF32Max
  | .min => admittedAlgebraF32Min

/-- Select the checked contraction algebra a TOP-LEVEL destination compiles to (Task 4.3): the
    DESTINATION's dtype (`dtypeOfDecl`, `Signature.lean`) selects the algebra, not any source
    factor's — a `bool` destination always compiles to `admittedAlgebraBool` regardless of `agg`
    (`checkPredicateOutput`, re-established at `prepareEvalPlan`'s Step 0, already forces a predicate
    destination's own statement to carry `agg = .sum`, so `agg` genuinely never disagrees for one);
    an `f64` destination falls back to `algebraForAgg agg` exactly as before this task, and an `f32`
    destination — live since the f32 slice's Task 2 — selects the corresponding BINARY32 algebra
    (`algebraForAggF32`), never the `f64` one. That arm is the single point where a homogeneous-f32
    schedule's real algebra is chosen; selecting `algebraForAgg` there would build an `AssignPlan`
    carrying `.f64` identities under an `.f32` destination, which `checkAssignF32` then rejects as
    `algebraNotAdmitted` at Step E — the compiler-bug channel — rather than executing it, but the
    honest fix is to select the right table here. Kept as a separate function, applied by OVERRIDING
    `residualizeAssignment`'s returned
    `AssignPlan.algebra` at its top-level call site, rather than threading a `destDtype` parameter
    through `residualizeAssignment` itself — the scan base/step call sites stay byte-for-byte
    unchanged (Task 4.4 scope, not this one), and this function's own selection logic stays
    independently mutation-testable from the destination-dtype DERIVATION it consumes.

    Called on the plain-`.assign` branch AND the `.plain (.scatter …)` branch. The `.bool` arm is
    Reached from the scatter branch with a `bool` destination too: a `predicate`-declared scatter
    destination runs `admittedAlgebraBool`, matching the reference's `Combine.bool`. -/
def algebraForDest (destDtype : ScalarDType) (agg : AggOp) : ContractionAlgebra :=
  match destDtype with
  | .bool => admittedAlgebraBool
  | .f64  => algebraForAgg agg
  | .f32  => algebraForAggF32 agg

/-- The common per-statement assignment residualization core (Wave F F4 Task 2): given a
    statement's scan context (empty outside a scan step), its output (retained) basis, validated
    pins, a source-name-to-`(slot, shape)` resolver, and an already-allocated destination
    slot/shape, lower `terms` into an `AssignPlan`. Per proposal §4.4's ordered-basis table, each
    term's basis is `context ++ output ++ reduction`, where `reduction` is THAT TERM's own
    contracted axes (`termAxisUIDs` minus context/output — per-term, not per-statement, exactly as
    `prepareEvalPlan`'s Step D always computed it) with any pinned axis substituted out via
    `substitutePins`.

    Constructs only the `AssignPlan` value. It deliberately does NOT touch the caller's name
    environment (`slotOf`/`tensorSigsAcc`/`materializedAcc`): the plain-assignment caller below and
    Task 3's future scan base/step callers publish produced names under different rules (a scan
    step's coupled-state results, for instance, must not be visible to each other mid-block), so
    publication policy stays with each caller, not this shared core.

    Precondition (caller's responsibility, not re-validated here): `pins`' keys are disjoint from
    both `contextUids` and `outputUids` — a "validated pin" is exactly one that names neither a
    scan-context nor an output axis, by construction of whoever builds the pin set. Violating this
    would desync `outputPos`/`reductionPos` (computed from `outputUids`/`reduction`'s own lengths)
    from `iterationShape` (computed from the pin-filtered residual basis). -/
private def residualizeAssignment (sizes : HashMap UID Nat) (warnings : List EvalWarning)
    (stmtName : String) (contextUids : List UID) (contextShape : Array Nat)
    (outputUids : List UID) (pins : HashMap UID Int)
    (resolveSource : String → TensorSlot × Array Nat) (isBoolSlot : TensorSlot → Bool)
    (destIsBool : Bool) (destSlot : TensorSlot) (outputShape : Array Nat) (agg : AggOp) (terms : List ProdTerm) :
    Except PlanCompileFailure AssignPlan := do
  -- S3b design §3: a statement is tropical iff its aggregation is `max`/`min` (the same selector
  -- `algebraForAgg` uses), and a BARE read of a `.bool` source slot in such a statement is cast
  -- (`ReadPlan.boolToTropical`). A `.unaryFn` read is never cast (it takes real input).
  let tropical : Bool := match agg with | .sum => false | .max | .min => true
  -- S3b-ii D1: a bare read of a NON-`.bool` source slot into a `.bool` DESTINATION (a Boolean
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
      liftShape warnings (residualUids.toArray.mapM (resolveSizeOrFail sizes (.assignContracted stmtName)))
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
          -- forces every leaf to span the term's iteration basis. This is where the two Task 5.1
          -- `.iverson` rejection producers (this arm and `checkFactor`) are replaced by real lowering.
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
  return { contextShape, destinationSlot := destSlot, outputShape, terms := termsAcc
          , algebra := algebraForAgg agg }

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
      -- any) is lowered separately via `lowerMaskPredicate` at each construction site. The masked
      -- rejection producer for `NonlinCompileError.maskedAxiswiseNotSupported` was removed with
      -- Slice 5's mask parity; the constructor is kept producer-less as a compatibility marker.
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
    retained slots. Rehearsed over leading/interleaved/trailing marker positions in the Task-4
    admission seed (`papers/implementation_seeds/nonlinearity_route_fragments/nonlinear_scan_admission/NonlinearScanAdmissionSeed.lean`). -/
def retainedAxisPos (slots : List LHSSlot) (p : Nat) : Nat :=
  (slots.take p).countP (fun sl => match sl with
    | .free _ | .freeNorm _ => true
    | _ => false)

/-- One compiled source scan: the raw scan node, plus the persistent states' source names and
    complete-history SIGNATURES (shape AND dtype — Task 4.4; previously shape-only) in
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

/-- Specialize one admitted source `.scan` node into a `RawScanPlan` (proposal §8.3-§8.5).

    **Classification is name-blind and accessor-blind** (plan §4.2). `scanName` is the scheduled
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
private def compileScan (sizes : HashMap UID Nat) (warnings : List EvalWarning)
    (declEnv : DeclEnv) (scanName : String) (axes : List AxisSpec) (base recur : List Stmt)
    (outerSigs : Array TensorSignature) (slotOf : HashMap String TensorSlot) :
    Except PlanCompileFailure CompiledScan := do
  ---------------------------------------------------------------------------
  -- Phase 0: context axes and extents.
  ---------------------------------------------------------------------------
  let axesA : Array AxisSpec := axes.toArray
  let ctxUids : List UID := axes.map (·.uid)
  match firstDuplicateUID ctxUids with
  | some u =>
      throw (scanErr warnings
        (.duplicateContextAxis scanName ((ctxUids.findIdx? (· == u)).getD 0) u))
  | none => pure ()
  let historyExtents : Array Nat ←
    liftShape warnings (axesA.mapM (fun a => resolveSizeOrFail sizes (.scanIteration a.name) a.uid))
  for h : i in [0 : historyExtents.size] do
    if historyExtents[i] == 0 then
      throw (scanErr warnings (.scanAxisZeroExtent scanName i ((axesA.getD i default).uid)))
  let stepExtents : Array Nat := historyExtents.map (· - 1)
  let numAxes := axesA.size
  let stepSizes : HashMap UID Nat := (Array.range numAxes).foldl
    (fun m i => m.insert (axesA.getD i default).uid (stepExtents.getD i 0)) sizes
  -- context-axis index of a slot's placement axis, if it names one.
  let ctxIndexOf : UID → Option Nat := fun u => ctxUids.findIdx? (· == u)
  ---------------------------------------------------------------------------
  -- Phase 1: destructure, per-statement slot discipline, and state/scratch classification.
  ---------------------------------------------------------------------------
  -- S3b design §3: a sort-neutral writer is evaluated in its destination's sort, so its algebra
  -- (`algebraForDest`) and its bool -> tropical read cast (`residualizeAssignment`'s `agg`) below
  -- both follow the state's sort; `Phase 6`'s `initValue` reads the same `scanStateAlgebra`.
  let (base, recur) := scanStateStmts declEnv base recur
  let baseParts ← liftCapability warnings (base.toArray.mapM (scanPartsOrFail "scan base"))
  let recurParts ←
    liftCapability warnings (recur.toArray.mapM (scanPartsOrFail "scan recurrence"))
  let mut stateNames : Array String := #[]
  for h : bi in [0 : baseParts.size] do
    let (nm, _, _, _) := baseParts[bi]
    unless stateNames.contains nm do stateNames := stateNames.push nm
  if stateNames.isEmpty then throw (scanErr warnings (.noPersistentState scanName))
  -- base slot discipline: no `.iterNext`, every pin names a context axis, no repeated axis.
  let mut baseOf : HashMap String (Array (Nat × List LHSSlot)) := {}
  for h : bi in [0 : baseParts.size] do
    let (nm, slots, _, _) := baseParts[bi]
    for sl in slots do
      match sl with
      | .iterNext a => throw (scanErr warnings (.iterNextInBaseBlock scanName nm bi a.uid))
      | .iterAt a _ =>
          unless (ctxIndexOf a.uid).isSome do
            throw (scanErr warnings (.pinnedAxisNotContext scanName nm bi a.uid))
      | .affine e =>
          let (_, cs) := idxAffineForm e
          for (_, u) in cs do
            if (ctxIndexOf u).isSome then
              throw (scanErr warnings (.contextAxisAsAffineOutput scanName nm true bi u))
      | _ => pure ()
    match firstDuplicateUID (scanPlacementUids slots) with
    | some u => throw (scanErr warnings (.duplicateAxisInLhs scanName nm true bi u))
    | none => pure ()
    baseOf := baseOf.insert nm ((baseOf.getD nm #[]).push (bi, slots))
  -- recurrence classification: state result (all-axis `.iterNext`) vs block-local scratch.
  let mut resultOf : HashMap String (Nat × List LHSSlot) := {}
  let mut scratchOf : HashMap String Nat := {}
  for h : ri in [0 : recurParts.size] do
    let (nm, slots, rhs, isScatter) := recurParts[ri]
    for sl in slots do
      match sl with
      | .iterAt a _ => throw (scanErr warnings (.iterAtInStepBlock scanName nm ri a.uid))
      | .affine e =>
          let (_, cs) := idxAffineForm e
          for (_, u) in cs do
            if (ctxIndexOf u).isSome then
              throw (scanErr warnings (.contextAxisAsAffineOutput scanName nm false ri u))
      | _ => pure ()
    -- A repeated axis (`Up[2*j, j]`) is a diagonal placement, admitted for a SCRATCH scatter only:
    -- the top-level `ScatterPlan` placement handles it (`scatterPlacementOrFail`) and a scatter's
    -- ⊕ fold defines its collisions. A state row or a non-scatter statement still refuses it.
    unless isScatter && !stateNames.contains nm do
      match firstDuplicateUID (scanPlacementUids slots) with
      | some u => throw (scanErr warnings (.duplicateAxisInLhs scanName nm false ri u))
      | none => pure ()
    let advancing : List UID :=
      slots.filterMap (fun sl => match sl with | .iterNext a => some a.uid | _ => none)
    if stateNames.contains nm then
      if advancing.isEmpty then
        throw (scanErr warnings (.stateResultNotAdvancing scanName nm ri))
      unless advancing.length == numAxes && ctxUids.all (fun u => advancing.contains u) do
        throw (scanErr warnings (.partialAdvancingResult scanName nm ri advancing.length numAxes))
      match resultOf[nm]? with
      | some (firstRi, _) =>
          throw (scanErr warnings (.duplicateStateResult scanName nm firstRi ri))
      | none => resultOf := resultOf.insert nm (ri, slots)
    else
      -- A scratch scatter is admitted in the real (sum) sort only; a tropical or predicate one is
      -- refused (design note §5, parked).
      if isScatter && (rhs.agg != .sum || dtypeOfDecl (declEnv[nm]?) == .bool) then
        throw (scanErr warnings (.scatterScratchNotAdmitted scanName nm ri))
      unless advancing.isEmpty do
        throw (scanErr warnings (.orphanAdvancingResult scanName nm ri))
      for sl in slots do
        match sl with
        | .free a | .freeNorm a =>
            -- a scratch's retained axis (`.free` or, since Task 4, a `.freeNorm` marker) may never
            -- name a scan context axis. `.free` was already guarded; the `.freeNorm` case was the one
            -- silently-ignored cell of the retained-vs-context audit. The sibling roles need no
            -- `.freeNorm`-specific guard, but for DIFFERENT reasons: a state result carries `.iterNext`
            -- on every context axis, so a `.freeNorm` on one duplicates it (`firstDuplicateUID`) or
            -- leaves it non-advancing (`partialAdvancingResult`) — forbidden; a base statement, by
            -- contrast, may LEGITIMATELY leave a context axis free (a boundary face spanning the full
            -- history extent, e.g. `dp[0, c]` — see §2.7 and `multiBaseSched`), so a free/freeNorm
            -- context axis is admitted there by design, not a case needing rejection (only a base
            -- write anchored nowhere at the boundary is rejected, in Phase 5).
            if (ctxIndexOf a.uid).isSome then
              throw (scanErr warnings (.contextAxisAsFreeOutput scanName nm ri a.uid))
        | _ => pure ()
      match scratchOf[nm]? with
      | some firstRi => throw (scanErr warnings (.duplicateScratchProducer scanName nm firstRi ri))
      | none => scratchOf := scratchOf.insert nm ri
  for st in stateNames do
    unless (resultOf[st]?).isSome do throw (scanErr warnings (.orphanBaseState scanName st))
  ---------------------------------------------------------------------------
  -- Phase 2: per-state geometry — rank, UID-to-dimension mapping, complete-history shape.
  ---------------------------------------------------------------------------
  let mut stateAdvDims : Array (Array Nat) := #[]
  let mut stateShapes : Array (Array Nat) := #[]
  -- one-time-per-state dtype derivation (Task 4.4), shared unchanged by state capture (Phase 4)
  -- and the published complete-history signature the caller reads off `CompiledScan.stateSigs` —
  -- there is no second, independently-drifting derivation of a state's dtype anywhere else.
  let mut stateDtypes : Array ScalarDType := #[]
  for h : si in [0 : stateNames.size] do
    let st := stateNames[si]
    stateDtypes := stateDtypes.push (dtypeOfDecl (declEnv[st]?))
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
            throw (scanErr warnings
              (.inconsistentStateRank scanName st isBase sidx r slots.length))
      let outputUids := scanOutputUids slots
      let (placementCoeffs, placementBias) :=
        scanPlacementRows ctxUids outputUids isBase slots
      for h3 : d in [0 : placementCoeffs.size] do
        let kind := classifyWriteRow (if isBase then 0 else numAxes)
          placementCoeffs[d] (placementBias.getD d 0)
        let affineWithoutSource := match slots.toArray[d]? with
          | some sl@(.affine _) => (scanOutputUids [sl]).isEmpty
          | _ => false
        if kind.isNone || affineWithoutSource then
          throw (scanErr warnings (.scanWriteRowNotAdmitted scanName st isBase sidx d
            placementCoeffs[d] (placementBias.getD d 0)))
      let slotsA := slots.toArray
      let slotUids : Array (Option UID) := slotsA.map (fun sl => sl.axisUID?)
      -- UID-to-dimension mapping: each context axis occupies exactly one LHS position (uniqueness
      -- already established by Phase 1's `duplicateAxisInLhs` guard).
      let mut dims : Array Nat := #[]
      for h3 : i in [0 : numAxes] do
        let u := (axesA.getD i default).uid
        match slotUids.findIdx? (· == some u) with
        | none => throw (scanErr warnings (.advancingAxisNotInLhs scanName st isBase sidx u))
        | some p => dims := dims.push p
      match advDims? with
      | none => advDims? := some dims
      | some prev =>
          for h3 : i in [0 : numAxes] do
            unless prev.getD i 0 == dims.getD i 0 do
              throw (scanErr warnings (.inconsistentAdvancingDim scanName st
                ((axesA.getD i default).uid) (prev.getD i 0) (dims.getD i 0)))
      -- complete-history extent per dimension: a context axis contributes its FULL history extent,
      -- every other placement dimension uses the shared LHS-slot extent contract.
      let mut dimShape : Array Nat := #[]
      for p in [0 : slotsA.size] do
        match slotsA[p]? with
        | none => pure ()
        | some sl =>
            match sl.axisUID?.bind ctxIndexOf with
            | some i =>
                match sl with
                | .iterAt .. | .iterNext _ =>
                    dimShape := dimShape.push (historyExtents.getD i 0)
                | _ =>
                    match sl.outExtent (fun uid => sizes[uid]?) with
                    | some n => dimShape := dimShape.push n
                    | none => liftShape warnings (throw (.unsizedScatterOutput sl))
            | none =>
                match sl.outExtent (fun uid => sizes[uid]?) with
                | some n => dimShape := dimShape.push n
                | none => liftShape warnings (throw (.unsizedScatterOutput sl))
      match shape? with
      | none => shape? := some dimShape
      | some prev =>
          for h3 : p in [0 : prev.size] do
            unless prev.getD p 0 == dimShape.getD p 0 do
              throw (scanErr warnings
                (.inconsistentStateExtent scanName st p (prev.getD p 0) (dimShape.getD p 0)))
    stateAdvDims := stateAdvDims.push (advDims?.getD #[])
    stateShapes := stateShapes.push (shape?.getD #[])
  ---------------------------------------------------------------------------
  -- Phase 3: base block — captures, assignments, and one `StateWriteMap` per base statement.
  ---------------------------------------------------------------------------
  -- Every base destination is a state candidate (§4.2 rule 2), so a base block has no scratch and
  -- therefore no block-local production to read: a base read of a state is exactly proposal §8.4's
  -- "base reads from persistent state are rejected initially", and everything else must already be
  -- an outer name.
  let mut baseCapNames : Array String := #[]
  for h : bi in [0 : baseParts.size] do
    let (_, _, rhs, _) := baseParts[bi]
    for (rn, _) in rhs.readFactors do
      if stateNames.contains rn then
        throw (scanErr warnings (.stateReadInBaseBlock scanName bi rn))
      match slotOf[rn]? with
      | none => throw (scanErr warnings (.blockReadNotAvailable scanName true bi rn .unknownName))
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
    -- a `·`-marked axis is a real output axis (Task 4), so `.freeNorm` joins `.free` in the
    -- output-tensor basis exactly as the top-level `freeUidOrFail` does.
    let outputUids := scanOutputUids slots
    let outputShape ←
      liftShape warnings (outputUids.toArray.mapM (resolveSizeOrFail sizes (.assignOutput nm)))
    -- §4.4: the `.iterAt` literals seed RHS evaluation as pins, not just write placement.
    let pins : HashMap UID Int := slots.foldl (fun m sl => match sl with
      | .iterAt a lit => m.insert a.uid lit | _ => m) ({} : HashMap UID Int)
    -- resolve the `Nonlin` against the whole LHS slot list before allocating anything, so a
    -- rejection (masked axiswise, mismatched marker) throws before any slot/step is built.
    let axisPos? ← liftNonlin warnings (resolveNonlinAxis nm rhs.nonlin slots)
    let preSlot := baseSigs.size
    let sigsNow := baseSigs
    let resolveSource (name : String) : TensorSlot × Array Nat :=
      let s := baseLocalOf.getD name 0
      (s, (sigsNow.getD s { shape := #[], dtype := .f64 }).shape)
    let plan ← residualizeAssignment sizes warnings nm [] #[] outputUids pins resolveSource
      (fun s => (sigsNow[s]?).any (·.dtype == .bool)) (dtypeOfDecl (declEnv[nm]?) == .bool)
      preSlot outputShape rhs.agg rhs.body.terms
    -- Task 4.4: this statement's OWN destination (`nm`, a state or block-local scratch —
    -- classification happens later, once `stateNames.contains nm` is checked in Phase 1 above) may
    -- be `.predicate`-declared exactly like a top-level destination (`Compile.lean`'s `prepareEvalPlan`
    -- Step D, Task 4.3). `destDtype` selects the preactivation slot's dtype AND (via `algebraForDest`)
    -- the `.assign` step's own algebra — `checkPredicateOutput` (re-established at `prepareEvalPlan`'s
    -- Step 0 for every base/recurrence statement) already forces a predicate destination's own
    -- statement to `nonlin = .identity`, so the `.pointwise`/`.axiswise` branches below can never
    -- actually be reached with `destDtype = .bool`. Their OWN result-slot pushes also take
    -- `destDtype` since F32-C (so an `.f32` destination gets an `.f32` result slot; an `f64` one
    -- still gets `.f64` — the common case, reached by every `enumScanCases` template-2/relu-scan
    -- fixture).
    let destDtype := dtypeOfDecl (declEnv[nm]?)
    let plan := { plan with algebra := algebraForDest destDtype rhs.agg }
    baseSigs := baseSigs.push { shape := outputShape, dtype := destDtype }
    -- identity emits one `.assign` publishing under `preSlot`; a nonlinear statement emits the
    -- preactivation `.assign` (internal `preSlot`) followed by one `.pointwise`/`.axiswise` step
    -- into a freshly allocated result slot. Only the result slot is ever written or published.
    let resultSlot : TensorSlot ← match rhs.nonlin with
      | .identity => do
          baseSteps := baseSteps.push (.assign plan)
          pure preSlot
      | .pointwise pf => do
          let resSlot := baseSigs.size
          baseSigs := baseSigs.push { shape := outputShape, dtype := destDtype }
          baseSteps := baseSteps.push (.assign plan)
          baseSteps := baseSteps.push (.pointwise
            { sourceSlot := preSlot, destinationSlot := resSlot, shape := outputShape, fn := pf })
          pure resSlot
      | .axiswise fn m => do
          -- `axisPos?` is `some _` here (`resolveNonlinAxis`'s `.axiswise` branch never
          -- returns `none`); `retainedAxisPos` maps its all-slots index to the output-axis index.
          let axisPos := retainedAxisPos slots (axisPos?.getD 0)
          let resSlot := baseSigs.size
          baseSigs := baseSigs.push { shape := outputShape, dtype := destDtype }
          baseSteps := baseSteps.push (.assign plan)
          -- Mask policy: local non-seeded output basis (`outputUids` — this base block's
          -- `.free`/`.freeNorm` axes; the seeded `.iterAt` scan axis is absent), empty pins,
          -- both supplied internally by `lowerMaskPredicate`.
          baseSteps := baseSteps.push (.axiswise
            { sourceSlot := preSlot, destinationSlot := resSlot, shape := outputShape, axisPos, fn
            , mask := m.map (lowerMaskPredicate outputUids) })
          pure resSlot
    baseResultSlots := baseResultSlots.push resultSlot
    -- Build placement from the same dense output basis used by the assignment. Base rows have no
    -- context prefix; affine rows remain placement-only and never enter the compute plan.
    let (coeffs, biasArr) := scanPlacementRows ctxUids outputUids true slots
    baseWrites := baseWrites.push
      { outputSlot := resultSlot, stateIndex := si, map := { coeffs, bias := biasArr } }
  ---------------------------------------------------------------------------
  -- Phase 4: step block — captures, assignments in source order, one write per state.
  ---------------------------------------------------------------------------
  -- A state name resolves to its immutable pre-step capture for the WHOLE block (§4.2); a scratch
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
                throw (scanErr warnings (.blockReadNotAvailable scanName false ri rn
                  (if producer == ri then .selfRead else .forwardReference)))
          | none =>
              match slotOf[rn]? with
              | none => throw (scanErr warnings (.blockReadNotAvailable scanName false ri rn .unknownName))
              | some outerSlot =>
                  unless (stepCapNames.map Prod.fst).contains rn do
                    stepCapNames := stepCapNames.push (rn, .external outerSlot)
  let stepInputCount := stepCapNames.size
  let stepCaptureOf : HashMap String TensorSlot := (Array.range stepInputCount).foldl
    (fun m i => m.insert (stepCapNames.getD i ("", .state 0)).1 i) {}
  let mut stepSigs : Array TensorSignature := stepCapNames.map (fun (_, src) => match src with
    -- Task 4.4: a captured STATE's dtype comes from the shared per-state derivation (Phase 2's
    -- `stateDtypes`), not a hardcoded `.f64` — a Boolean state's pre-step snapshot must itself carry
    -- `.bool`, or `checkCaptures`' full-`TensorSignature` comparison against the (later-published)
    -- outer state signature would reject every predicate-state recurrence as `captureSignatureMismatch`.
    | .state si => { shape := stateShapes.getD si #[], dtype := stateDtypes.getD si .f32 }
    | .external outerSlot => outerSigs.getD outerSlot { shape := #[], dtype := .f64 })
  let mut stepSteps : Array BlockStep := #[]
  let mut stepAssignPlans : Array AssignPlan := #[]
  -- Per recurrence (same index as `stepAssignPlans`): the LOWERED mask and its context rank when the
  -- recurrence is a masked axiswise statement, for Phase 5's guarded causality. Its preactivation's
  -- sole consumer is that masked step by construction (`resolveSource` maps a scratch name to its
  -- RESULT slot, and write maps use result slots).
  let mut stepMaskOf : Array (Option (PosBoolExpr × Nat)) := #[]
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
      let _ ← liftNonlin warnings (resolveNonlinAxis nm rhs.nonlin slots)
      let srcUids : List UID := ((scanScatterSourceAxes slots).map (·.uid)).filter
        (fun u => !ctxUids.contains u)
      let srcShape ←
        liftShape warnings (srcUids.toArray.mapM (resolveSizeOrFail stepSizes (.assignOutput nm)))
      let destSlot := stepSigs.size
      let sigsNow := stepSigs
      let scratchNow := scratchSlotOf
      let resolveSource (name : String) : TensorSlot × Array Nat :=
        let s := match stepCaptureOf[name]? with
          | some c => c
          | none => scratchNow.getD name 0
        (s, (sigsNow.getD s { shape := #[], dtype := .f64 }).shape)
      let destDtype := dtypeOfDecl (declEnv[nm]?)
      let computePlan ← residualizeAssignment stepSizes warnings nm ctxUids stepExtents srcUids
        ({} : HashMap UID Int) resolveSource (fun s => (sigsNow[s]?).any (·.dtype == .bool))
        (destDtype == .bool) destSlot srcShape rhs.agg rhs.body.terms
      let computePlan := { computePlan with algebra := algebraForDest destDtype rhs.agg }
      let (outCoeffs, outBias, destShape) ←
        liftShape warnings (scatterPlacementOrFail srcUids srcShape slots)
      -- the image must stay within the DECLARED extent (`scratchImageLimit`, shared with the reference)
      let limit := (scratchImageLimit (declEnv[nm]?) stepSizes destShape.toList).toArray
      liftShape warnings (scatterRangeOrFail nm srcShape outCoeffs outBias limit)
      stepSigs := stepSigs.push { shape := destShape, dtype := destDtype }
      stepAssignPlans := stepAssignPlans.push computePlan
      stepSteps := stepSteps.push (.scatter { compute := computePlan, destShape, outCoeffs, outBias })
      stepMaskOf := stepMaskOf.push none
      scratchSlotOf := scratchSlotOf.insert nm destSlot
      continue
    let outputUids := scanOutputUids slots
    let outputShape ←
      liftShape warnings (outputUids.toArray.mapM (resolveSizeOrFail stepSizes (.assignOutput nm)))
    let axisPos? ← liftNonlin warnings (resolveNonlinAxis nm rhs.nonlin slots)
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
    let plan ← residualizeAssignment stepSizes warnings nm ctxUids stepExtents outputUids
      ({} : HashMap UID Int) resolveSource (fun s => (sigsNow[s]?).any (·.dtype == .bool))
      (dtypeOfDecl (declEnv[nm]?) == .bool) preSlot outputShape rhs.agg rhs.body.terms
    -- Task 4.4: same per-statement destination-dtype derivation as the base block above — `nm`
    -- here may be a persistent state's recurrence result OR block-local scratch (classification is
    -- still `stateNames.contains nm`, decided below, AFTER this push — "shared by recurrence and
    -- scratch" is exactly this: one allocation site serving both, since a scratch destination may
    -- ALSO be `.predicate`-declared, e.g. `ScanCompileTest.scratchPredicateSched`'s `T`).
    let destDtype := dtypeOfDecl (declEnv[nm]?)
    let plan := { plan with algebra := algebraForDest destDtype rhs.agg }
    stepSigs := stepSigs.push { shape := outputShape, dtype := destDtype }
    stepAssignPlans := stepAssignPlans.push plan
    -- one `.assign` for identity (published under `preSlot`); preactivation `.assign` plus one
    -- nonlinear step for pointwise/axiswise (published under a freshly allocated result slot).
    let resultSlot : TensorSlot ← match rhs.nonlin with
      | .identity => do
          stepSteps := stepSteps.push (.assign plan)
          stepMaskOf := stepMaskOf.push none
          pure preSlot
      | .pointwise pf => do
          let resSlot := stepSigs.size
          stepSigs := stepSigs.push { shape := outputShape, dtype := destDtype }
          stepSteps := stepSteps.push (.assign plan)
          stepSteps := stepSteps.push (.pointwise
            { sourceSlot := preSlot, destinationSlot := resSlot, shape := outputShape, fn := pf })
          stepMaskOf := stepMaskOf.push none
          pure resSlot
      | .axiswise fn m => do
          let axisPos := retainedAxisPos slots (axisPos?.getD 0)
          let resSlot := stepSigs.size
          stepSigs := stepSigs.push { shape := outputShape, dtype := destDtype }
          stepSteps := stepSteps.push (.assign plan)
          -- Mask policy: basis is now `outputUids ++ ctxUids` (local non-seeded output basis —
          -- this recurrence's `.free`/`.freeNorm` axes — followed by the scan's iteration axes,
          -- block-context order), empty pins; the rank is set only when the mask mentions an
          -- iteration axis of this scan: a mask over the live scan axis reads the step coordinate, which the
          -- block runner appends after the tensor coordinate (`maskContextRank`). A mask that
          -- mentions none of the iteration axes keeps rank 0, so its plan is unchanged.
          let stepAware := m.any (fun e =>
            (BoolExpr.traverseAxes (f := ConstL (List AxisSpec)) (fun a => ⟨[a]⟩) e).run.any
              (fun a => ctxUids.contains a.uid))
          let maskCtx := if stepAware then ctxUids else []
          let lowered := m.map (fun e => lowerMaskPredicate outputUids e maskCtx)
          stepSteps := stepSteps.push (.axiswise
            { sourceSlot := preSlot, destinationSlot := resSlot, shape := outputShape, axisPos, fn
            , mask := lowered
            , maskContextRank := maskCtx.length })
          stepMaskOf := stepMaskOf.push (lowered.map (fun e => (e, maskCtx.length)))
          pure resSlot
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
  let stateInitOf (si : Nat) : StateInit :=
    match scanStateAlgebra declEnv (base ++ recur) (stateNames.getD si "") with
    | .maxPlus => .negInf
    | .minPlus => .posInf
    | .real | .bool => .zero
  ---------------------------------------------------------------------------
  -- Phase 5: source-facing validation of base-write placement and step-read causality.
  ---------------------------------------------------------------------------
  -- Reuses F3's own recognizers (`writeRowKinds`/`writesCollide`/`stateReadCausalGuarded`) rather than
  -- restating their rules: what this pass adds is SOURCE locators. `checkScanPlan` re-checks all of
  -- it later (Step E) as the internal safety net — a rejection there is a compiler bug reported as
  -- `invalidPlan`, which is exactly why the source-facing rejection has to happen here first.
  -- One classification per base write, shared by the placement loop and the collision loop below:
  -- both used to call `writeRowKinds` over the same writes and the same state shapes in the same
  -- pass. `writeRowKinds` is total, so computing every write's rows up front cannot change which
  -- rejection fires first.
  let baseWriteRows : Array (Array (Option WriteRowKind)) := baseWrites.map (fun w =>
    writeRowKinds (stateShapes.getD w.stateIndex #[]).size 0 w)
  for h : wi in [0 : baseWrites.size] do
    let w := baseWrites[wi]
    let st := stateNames.getD w.stateIndex ""
    let stateShape := stateShapes.getD w.stateIndex #[]
    let rows := baseWriteRows.getD wi #[]
    unless baseWriteTouchesBoundary (stateAdvDims.getD w.stateIndex #[]) rows do
      throw (scanErr warnings (.baseWriteNotAtBoundary scanName st wi))
    let outputShape :=
      (baseSigs.getD w.outputSlot { shape := #[], dtype := .f64 }).shape
    unless outputRowExtentsAgree stateShape outputShape rows do
      for d in [0 : rows.size] do
        match scanOutputRowExtent outputShape (rows.getD d none) with
        | some actual =>
            unless stateShape.getD d 0 == actual do
              throw (scanErr warnings
                (.inconsistentStateExtent scanName st d (stateShape.getD d 0) actual))
        | none => pure ()
    for d in [0 : rows.size] do
      match rows.getD d none with
      | some (.pinned lit) =>
          -- the RULE is `Scan.lean`'s `pinnedLiteralsInRange`, called one row at a time so the
          -- rejection can still name the offending dimension: the predicate indexes `stateShape`
          -- by each row's own position, so a one-row slice paired with that row's own extent is
          -- exactly the predicate's clause for dimension `d`. Only the LOCATOR lives here.
          unless pinnedLiteralsInRange #[stateShape.getD d 0] #[rows.getD d none] do
            throw (scanErr warnings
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
            throw (scanErr warnings (.baseWritesOverlap scanName st wa.1 wb.1))
  for wi in [0 : stepWrites.size] do
    let w := stepWrites.getD wi default
    let st := stateNames.getD w.stateIndex ""
    let stateShape := stateShapes.getD w.stateIndex #[]
    let outputShape :=
      (stepSigs.getD w.outputSlot { shape := #[], dtype := .f64 }).shape
    let rows := writeRowKinds stateShape.size numAxes w
    unless outputRowExtentsAgree stateShape outputShape rows do
      for d in [0 : rows.size] do
        match scanOutputRowExtent outputShape (rows.getD d none) with
        | some actual =>
            unless stateShape.getD d 0 == actual do
              throw (scanErr warnings
                (.inconsistentStateExtent scanName st d (stateShape.getD d 0) actual))
        | none => pure ()
  let capturedState : Array (Option Nat) := stepCapNames.map (fun (_, src) => match src with
    | .state si => some si | .external _ => none)
  for ri in [0 : stepAssignPlans.size] do
    let a := stepAssignPlans.getD ri default
    for ti in [0 : a.terms.size] do
      let t := a.terms.getD ti default
      -- guarded causality (`stateReadCausalGuarded`): this term's Iverson factors (bare reads
      -- with compatible state initialization), plus the recurrence's own mask.
      for (fi, f) in t.readFactorsIndexed do
        match (capturedState.getD f.sourceSlot none) with
        | none => pure ()
        | some si =>
            let guards := termCausalityGuards a.outputShape.size (stepMaskOf.getD ri none) t f a.algebra (stateInitOf si)
            unless stateReadCausalGuarded t.iterationShape (stateAdvDims.getD si #[]) t.contextPos f
                guards do
              throw (scanErr warnings
                (.stateReadNotCausal scanName (stateNames.getD si "") ri ti fi))
  ---------------------------------------------------------------------------
  -- Phase 6: assemble. Every closed policy is Wave F's single admitted value.
  ---------------------------------------------------------------------------
  let states : Array StateSlot := (Array.range stateNames.size).map (fun si =>
    { destSlot := outerSigs.size + si, advancingDims := stateAdvDims.getD si #[]
    , materialization := .completeHistory
    , initValue := stateInitOf si })
  let raw : RawScanPlan :=
    { states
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
  let stateSigs : Array TensorSignature := (Array.range stateNames.size).map (fun si =>
    { shape := stateShapes.getD si #[], dtype := stateDtypes.getD si .f32 })
  return { raw, stateNames, stateSigs }

def prepareEvalPlan (sched : ScheduledProgram) (sig : InputSignature) :
    Except PlanCompileFailure PreparedPlan := do
  -- Step 0: source invariants, defensively re-established for a DIRECT schedule.
  -- `sched.decls` and `sched.stmts` are authoritative; `sched.env` and `sched.explicitSizes` are
  -- cached pipeline products and are never consulted. This runs BEFORE capability preflight, shape
  -- inference, and signature validation: an invalid source combination (a name declared
  -- tensor-bearing twice, a read whose arity contradicts its declaration, a wrongly-kinded
  -- iteration/normalization LHS axis, or a predicate output carrying a nonlinearity or a non-sum
  -- aggregation) is not a valid-but-unsupported backend capability, so it must not surface as one.
  -- The ORDER of the four checks below is the source
  -- pipeline's own — `resolveDecls`, `checkReadRanks`, `checkDtypes`, `schedule` (`DSL/Compile.lean`)
  -- — so a schedule violating several reports what the source compiler would report: a duplicate
  -- declaration before a rank mismatch, then each statement's LHS axis-kind check before that
  -- statement's predicate check, followed by the statement-order invariant. This preserves source
  -- order and scan `base ++ recur` order exactly as `checkDtypes` does; within a predicate statement,
  -- nonlinearity still precedes aggregation. All scheduled statement-level checks share
  -- `ScanStmt.sourceStmts`.
  let checked ← match validateScheduled sched with
    | .ok checked => pure checked
    | .error e => throw { cause := .sourceInvariant e, warnings := [] }
  let sched := checked.program
  let declEnv := checked.declEnv
  -- The pinned axis sizes Step C seeds shape inference with are DERIVED from `sched.decls` here,
  -- through the same `declaredAxisSizes` rule `schedule` itself uses, rather than read out of the
  -- cached `sched.explicitSizes` field. Same authority rule, and same reason, as `orderedExtNames`
  -- below (which re-derives instead of filtering through `sched.extNames`) and Step 0's own
  -- `buildDeclEnv` (which ignores `sched.env`): on a hand-built `ScheduledProgram` nothing ties the
  -- cached map to the declarations, so `axis i : ℕ = 3` paired with a cached `i ↦ 4` would seed
  -- inference with an extent the source never declares — silently allocating and indexing every
  -- `i`-shaped tensor at the WRONG size wherever no input shape contradicts it, with no diagnostic.
  -- Re-deriving is preferred to comparing-and-rejecting for the same reason it is there: the
  -- declarations already say everything the map can say, so a disagreement has no information to
  -- report, and an entry with no declaration behind it (an unsized `axis a : ℕ` with a cached size)
  -- is dropped rather than honored — leaving that axis to ordinary inference, which fails loud if it
  -- cannot be determined.
  let explicitSizes := checked.explicitSizes
  -- Read ARITY is the second source invariant, in the source pipeline's own position: `resolveDecls`
  -- (duplicate declarations) then `checkReadRanks` then `checkDtypes` (the predicate rule below),
  -- so a schedule violating both a rank rule and a predicate rule reports the rank. Neither direct
  -- entry checked it before: a `tensor X(i, j)` declaration read as `X[i]` reached Step D, which
  -- resolved the read against whatever rank-1 signature the caller supplied for `X` and compiled a
  -- plan the source pipeline rejects outright (`CompileError.rankMismatch`) — the two entries
  -- disagreeing about the same program, which is the defect class this Step exists to close. The
  -- shared `checkScheduledReadRanks` (`Structural.lean`) is the same rule AND the same
  -- `.plain`/scan-`base ++ recur` traversal `checkPredicateOutputs` below uses, over `sched.stmts`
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
  -- A HOMOGENEOUS f32 schedule is now ADMITTED and specialized through the binary32 checker (the f32
  -- slice's Task 2 replaced Task 1's temporary blanket stop here). `storage` selects Step B's
  -- signature-admission rule below, Step D's destination algebra (`algebraForDest`), and Step E's
  -- graph checker (`checkPlan` derives the same kind from the plan it builds: its outer signature
  -- table, or — when that table is bool-only — its scan blocks' tables, where scan scratch lives).
  let storage ← match scheduleStorageKind declEnv sched.stmts with
    | .error nm =>
        -- A private per-writer clone `T#k` is reported as the user's tensor `T` (as `evalScheduled`).
        let shown := if checked.privateNames.contains nm then collectorOwner nm else nm
        throw { cause := .capability
                  (.unsupportedDtype s!"{shown}: mixed f32/f64 storage in one schedule")
              , warnings := [] }
    | .ok k => pure k
  -- Step A: capability preflight.
  match capabilityPreflight sched with
  | .error e => throw { cause := .capability e, warnings := [] }
  | .ok () => pure ()
  -- Step B: input signature validation, in first-seen-read order, now STORAGE-AWARE.
  --
  -- For a `.float64` schedule the rule is unchanged: every dtype the binary64 checker admits at all
  -- (`dtypeAdmitted`, `Check.lean`) is checked first, THEN the declaration-derived expectation
  -- (`dtypeOfDecl declEnv[nm]?`, Task 4.3). The two checks are deliberately separate: an
  -- inadmissible dtype (`f32` — which has no checked binary64 carrier and, until the f32 slice's
  -- Task 3, no worker at all) is `dtypeNotAdmitted` regardless of what the declaration expects,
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
  -- B3 (prepare-time half): a signature entry naming a tensor the program DEFINES is refused FIRST,
  -- before any required-input check, mirroring the run-time `inputIsDefined` refusals. `sched` is the
  -- COLLECTED schedule, so this covers public outputs, private `T#k` clones, collectors and scan
  -- scratch. Iterated in schedule write order (not the signature map) so the first offender is
  -- deterministic; the final `PlanBindings` construction reuses this binding for `definedNames`.
  let definedNames := (sched.stmts.flatMap ScanStmt.writes).eraseDups
  match definedNames.find? (fun nm => sig.tensors.contains nm) with
  | some nm => throw { cause := .inputSignature (.definedName nm), warnings := [] }
  | none => pure ()
  let extOrder := checked.extNames
  for nm in extOrder do
    match sig.tensors[nm]? with
    | none => throw { cause := .inputSignature (.missingSignature nm), warnings := [] }
    | some ts =>
        match storage with
        | .float64 =>
            unless dtypeAdmitted ts.dtype do
              throw { cause := .inputSignature (.dtypeNotAdmitted nm ts.dtype), warnings := [] }
        | .float32 => pure ()
        let expected := dtypeOfDecl (declEnv[nm]?)
        unless ts.dtype == expected do
          throw { cause := .inputSignature (.dtypeMismatch nm expected ts.dtype), warnings := [] }
  -- Step C: shape inference.
  -- Plain, base, and recurrence assignments in SOURCE order (plan §4.5), interleaved exactly as
  -- `sched.stmts` presents them. Scan-local scatters are presented to size inference as assignments:
  -- their LHS describes placement into persistent state, not a standalone scatter-produced tensor
  -- whose `.iterAt` extent should constrain a later state read. Their RHS reads still contribute the
  -- same size constraints. Top-level scatters remain unchanged so downstream scatter-output shape
  -- inference continues to work. `.scanPre` stays unreachable (Step A rejects it).
  let padded := boxedScratchNames checked.shapeObligations
  let flatStmts : List Stmt := sched.stmts.flatMap (fun
    | .plain s => [sizingView padded s]
    | .scan _ _ base recur _ =>
        (base ++ recur).map (fun
          | .scatter nm slots rhs => .assign nm slots rhs
          | s => s)
    | .scanPre .. => [])   -- unreachable post-preflight (Step A already rejected this)
  let (sizes, warnings) ← match inferAxisSizesFromSignature explicitSizes sig flatStmts with
    | .ok r => pure r
    | .error f =>
        match f.error with
        | .shape cause => throw { cause := .shape cause, warnings := f.warnings }
        | _ =>
            -- Unreachable given the current implementation (every throw site in `SizeInfer.lean`/
            -- `SizeSolve.lean` is `.shape`-tagged) — narrow fallback rather than widening
            -- `PlanCompileCause.shape`'s field type, which would destroy `DecidableEq`/`BEq` on
            -- every `PlanCompileCause` arm, not just this one.
            throw { cause := .shape (.solveFailure { kind := .inconsistent, detail? := some "unreachable: non-.shape EvalError from shape inference" })
                   , warnings := f.warnings }
  liftShape warnings (checkCollectorShapes checked.shapeObligations sizes)
  -- Step D: slot allocation + per-statement/per-term compilation, interleaved.
  let mut slotOf : HashMap String TensorSlot := {}
  let mut tensorSigsAcc : Array TensorSignature := #[]
  let mut inputSlotsAcc : Array TensorSlot := #[]
  let mut requiredInputsAcc : Array SlotBinding := #[]
  for nm in extOrder do
    -- validated present + admitted + declaration-agreeing in Step B; `getD` avoids needing
    -- `Inhabited TensorSignature` (mirrors `runDensePlan`'s identical idiom in `Dense.lean`).
    -- `dtype := ts.dtype` (Task 4.3) carries the VALIDATED signature dtype through, rather than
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
  -- Additive collection (decision note §C.8): `checked.program` is the COLLECTED schedule, so a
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
  -- `plainStmtOrFail`-style narrowing: `.scan` is no longer "unreachable post-preflight" (F4's
  -- whole point), so the two admitted kinds need genuinely different compilation, and `.scanPre`
  -- keeps the unreachable-post-preflight throw that used to cover all three.
  for (sc, stmtIdx) in sched.stmts.zipIdx do
    match sc with
    | .plain (.scatter nm slots rhs) =>
        -- S-A's scatter emitter. Matched BEFORE the general `.plain s` branch below, which is what
        -- keeps `assignPartsOrFail` (shared with `compileScan`) rejecting `.scatter` and the
        -- S-A/S-B boundary structural — see that helper's own doc comment.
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
          liftShape warnings (srcUids.toArray.mapM (resolveSizeOrFail sizes (.assignOutput nm)))
        -- A scatter's `Nonlin` is `.identity` (Step A's `checkNonlinScatter`), so this can only
        -- reject a `·`-marked slot on an unmarked statement — the same `unmarkedReductionAxis` the
        -- plain branch raises for the same LHS, rather than a marker silently ignored here.
        let _ ← liftNonlin warnings (resolveNonlinAxis nm rhs.nonlin slots)
        for (rn, _) in rhs.readFactors do
          unless slotOf.contains rn do
            throw { cause := .sourceInvariant (.undeclaredName rn), warnings }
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
        let computePlan ←
          residualizeAssignment sizes warnings nm [] #[] srcUids ({} : HashMap UID Int)
            resolveSource (fun s => (sigsNow[s]?).any (·.dtype == .bool))
            (dtypeOfDecl (declEnv[nm]?) == .bool) destSlot srcShape rhs.agg rhs.body.terms
        -- Destination dtype and algebra are selected exactly as the plain branch selects them: by
        -- the DESTINATION's own declaration, never by a source factor's.
        let destDtype := dtypeOfDecl (declEnv[nm]?)
        let computePlan := { computePlan with algebra := algebraForDest destDtype rhs.agg }
        -- The compute half's reads are range-checked exactly as the plain branch checks its own
        -- (the reference checks every `.plain` statement, scatters included).
        checkPlainStatePins warnings stateSlotInfo stmtIdx computePlan
        let (outCoeffs, outBias, destShape) ←
          liftShape warnings (scatterPlacementOrFail srcUids srcShape slots)
        liftShape warnings (scatterRangeOrFail nm srcShape outCoeffs outBias destShape)
        tensorSigsAcc := tensorSigsAcc.push { shape := destShape, dtype := destDtype }
        stepsAcc := stepsAcc.push (.scatter
          { compute := computePlan, destShape, outCoeffs, outBias })
        materializedAcc := materializedAcc.push { name := nm, slot := destSlot }
        slotOf := slotOf.insert nm destSlot
    | .plain s =>
        let (nm, slots, rhs) ← liftCapability warnings (assignPartsOrFail "stmt" s)
        let retainedUids ← liftCapability warnings (slots.mapM (freeUidOrFail "lhs"))
        let outputShape ←
          liftShape warnings (retainedUids.toArray.mapM (resolveSizeOrFail sizes (.assignOutput nm)))
        -- Thread 4: resolve the statement's `Nonlin` against its own LHS slots BEFORE allocating
        -- any slot, so a rejection (masked axiswise, no/multiple markers, a marker on a non-
        -- axiswise statement) throws before any `PlanStep`/`TensorSignature` is built at all —
        -- `some p` indexes directly into `outputShape`/`retainedUids` per `resolveNonlinAxis`'s own
        -- doc comment (`freeUidOrFail` drops no slots, so the two lists stay 1:1 with `slots`).
        let axisPos? ← liftNonlin warnings (resolveNonlinAxis nm rhs.nonlin slots)
        -- Every read name must ALREADY be resolvable in `slotOf`, checked before the destination
        -- slot is allocated and before `residualizeAssignment` builds anything — otherwise
        -- `resolveSource`'s `getD` below would silently resolve it to slot ZERO, aliasing whatever
        -- tensor happens to live there. Step 0's shared topology guard now covers both later
        -- producers and earlier scans' unpublished recurrence scratch; this remains the local
        -- fail-loud assertion that its checked invariant agrees with actual slot publication.
        for (rn, _) in rhs.readFactors do
          unless slotOf.contains rn do
            throw { cause := .sourceInvariant (.undeclaredName rn), warnings }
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
        -- plain assignment: empty scan context, no pins — reproduces this Step D's pre-extraction
        -- behavior exactly (Task 2's whole point; see `residualizeAssignment`'s doc comment).
        let assignPlan ←
          residualizeAssignment sizes warnings nm [] #[] retainedUids ({} : HashMap UID Int)
            resolveSource (fun s => (sigsNow[s]?).any (·.dtype == .bool))
            (dtypeOfDecl (declEnv[nm]?) == .bool) destSlot outputShape rhs.agg rhs.body.terms
        -- A pinned literal on a scan state's ADVANCING dimension names a history slot, so outside
        -- `[0, extent)` it is an error rather than a zero-pad (free, shifted and non-advancing-
        -- dimension reads keep the pad). `statePinOutOfRange` is the pure rule.
        checkPlainStatePins warnings stateSlotInfo stmtIdx assignPlan
        match rhs.nonlin with
        | .identity =>
            -- Byte-for-byte unchanged for a REAL destination (Thread 4 regression gate): single
            -- `.assign`, published directly under `nm`'s own destination slot — no internal slot
            -- allocated. Task 4.3: the destination's OWN declaration (never any source factor's)
            -- selects both its `TensorSignature.dtype` and its `AssignPlan.algebra` — a `.predicate`
            -- declaration compiles to `bool`/`admittedAlgebraBool`, everything else to `f64`/
            -- `algebraForAgg rhs.agg` exactly as before this task. `checkPredicateOutput`
            -- (re-established at Step 0) already forces a predicate destination's own statement to
            -- have `agg = .sum`, so `algebraForDest` never has to reconcile a predicate `nm` with a
            -- disagreeing `agg` here.
            let destDtype := dtypeOfDecl (declEnv[nm]?)
            tensorSigsAcc := tensorSigsAcc.push { shape := outputShape, dtype := destDtype }
            stepsAcc := stepsAcc.push (.assign { assignPlan with algebra := algebraForDest destDtype rhs.agg })
            materializedAcc := materializedAcc.push { name := nm, slot := destSlot }
            slotOf := slotOf.insert nm destSlot
        | .pointwise pf =>
            -- Two-step chain (§3): `.assign` publishes into the INTERNAL slot `destSlot`, not
            -- `nm`'s eventual published slot; `.pointwise` reads it and writes `publishedSlot`,
            -- which is what `nm` resolves to for every later reader. Task 4 (F32-B): the
            -- DESTINATION's own declaration (never any source factor's) selects the internal
            -- slot's dtype, the published slot's dtype, AND (via `algebraForDest`) the
            -- preactivation `.assign`'s algebra — exactly the `.identity` arm's derivation,
            -- extended across the two-step chain. A predicate destination can never reach this
            -- branch (`checkPredicateOutput` forces `nonlin = .identity` for one), so `destDtype`
            -- is always `.f64` or `.f32` here, never `.bool`.
            let destDtype := dtypeOfDecl (declEnv[nm]?)
            tensorSigsAcc := tensorSigsAcc.push { shape := outputShape, dtype := destDtype }
            let publishedSlot := tensorSigsAcc.size
            tensorSigsAcc := tensorSigsAcc.push { shape := outputShape, dtype := destDtype }
            stepsAcc := stepsAcc.push (.assign { assignPlan with algebra := algebraForDest destDtype rhs.agg })
            stepsAcc := stepsAcc.push (.pointwise
              { sourceSlot := destSlot, destinationSlot := publishedSlot
              , shape := outputShape, fn := pf })
            materializedAcc := materializedAcc.push { name := nm, slot := publishedSlot }
            slotOf := slotOf.insert nm publishedSlot
        | .axiswise fn m =>
            -- `axisPos?` is provably `some _` here: `resolveNonlinAxis`'s `.axiswise` branch never
            -- returns `none`. `getD 0` is a totality formality, not a real fallback, matching this
            -- file's own `getD`-on-an-already-validated-value idiom elsewhere.
            let axisPos := axisPos?.getD 0
            -- Task 4 (F32-B): same destination-dtype derivation as the `.pointwise` arm above —
            -- internal slot, published slot, and preactivation algebra all follow `nm`'s own
            -- declaration through `dtypeOfDecl`/`algebraForDest`.
            let destDtype := dtypeOfDecl (declEnv[nm]?)
            tensorSigsAcc := tensorSigsAcc.push { shape := outputShape, dtype := destDtype }
            let publishedSlot := tensorSigsAcc.size
            tensorSigsAcc := tensorSigsAcc.push { shape := outputShape, dtype := destDtype }
            stepsAcc := stepsAcc.push (.assign { assignPlan with algebra := algebraForDest destDtype rhs.agg })
            -- Mask policy: local non-seeded output basis (`retainedUids` — a top-level statement has
            -- no seeded scan axes, so these are exactly its output axes), empty pins, both internal
            -- to `lowerMaskPredicate`.
            stepsAcc := stepsAcc.push (.axiswise
              { sourceSlot := destSlot, destinationSlot := publishedSlot
              , shape := outputShape, axisPos, fn := fn
              , mask := m.map (lowerMaskPredicate retainedUids) })
            materializedAcc := materializedAcc.push { name := nm, slot := publishedSlot }
            slotOf := slotOf.insert nm publishedSlot
    | .scan scanName axes base recur _ =>
        let compiled ←
          compileScan sizes warnings declEnv scanName axes base recur tensorSigsAcc slotOf
        -- a pinned out-of-range read of an EARLIER scan's state from this scan's blocks (this scan's
        -- own states are not in `stateSlotInfo` yet)
        checkScanBlockStatePins warnings stateSlotInfo stmtIdx compiled.raw
        stepsAcc := stepsAcc.push (.scan compiled.raw)
        -- All state histories publish together, AFTER the scan step (§4.6): the outer signatures
        -- must land at exactly the destination slots `compileScan` already fixed
        -- (`tensorSigsAcc.size + i`, in persistent-state order), and no state name is visible to the
        -- scan's own base/step reads. Task 4.4: the published signature's dtype comes straight off
        -- `compiled.stateSigs` (established together with the state's own capture dtype inside
        -- `compileScan`, Phase 2/6) — never re-derived or hardcoded here.
        for h : si in [0 : compiled.stateNames.size] do
          let nm := compiled.stateNames[si]
          let destSlot := tensorSigsAcc.size
          tensorSigsAcc :=
            tensorSigsAcc.push (compiled.stateSigs.getD si { shape := #[], dtype := .f32 })
          materializedAcc := materializedAcc.push { name := nm, slot := destSlot }
          slotOf := slotOf.insert nm destSlot
          stateSlotInfo := stateSlotInfo.insert destSlot
            (nm, (compiled.raw.states[si]?.map (·.advancingDims)).getD #[])
    | .scanPre nm .. =>
        -- unreachable post-preflight (`checkScanStmt` rejects `.scanPre` as `recurrenceOrCallback`)
        throw { cause := .capability (.recurrenceOrCallback nm), warnings }
  -- Step E: assemble and check. This should ALWAYS succeed for a schedule that passed capability
  -- preflight AND `compileScan`'s own source-facing validation — if `checkPlan` ever rejects a
  -- compiler-generated plan, that is a bug in the compiler above, not a legitimate rejection.
  -- This is also where every compiled scan meets `checkScanPlan`: `checkPlan` already dispatches
  -- `.scan` steps to it and reports a failure as `PlanStepError.scan stepIndex cause`, which
  -- `liftPlanError` tags `invalidPlan` — exactly the internal-bug channel proposal §7.5 specifies,
  -- with the step locator already attached. Calling `checkScanPlan` a second time inside
  -- `compileScan` would duplicate that check without adding a locator it does not already carry.
  let raw : RawEvalPlan :=
    { tensorSigs := tensorSigsAcc, inputSlots := inputSlotsAcc
    , steps := stepsAcc }
  let checked ← liftPlanError warnings (checkPlan raw)
  -- Step F: assemble PreparedPlan. `requiredInputsAcc`/`inputSlotsAcc` were built positionally
  -- (hence also as a permutation) in lockstep by the same Step D loop above, so `checkBindings`
  -- should never actually reject compiler-produced input — same "this should ALWAYS succeed" spirit
  -- as `checkPlan` just above, wired through the same `lift*` pattern regardless.
  let requiredInputs ← liftBindings warnings (checkBindings inputSlotsAcc requiredInputsAcc)
  -- Every publication site above pushes into `materializedAcc` unconditionally; the split of the
  -- collector's private names off it is made once, here, so no push site can forget it.
  let isPrivate (b : SlotBinding) : Bool := privateNames.contains b.name
  return { plan := checked
         , bindings := { requiredInputs
                       , materializedNames := materializedAcc.filter (fun b => !isPrivate b)
                       , privateSlots := (materializedAcc.filter isPrivate).map (·.slot)
                       , definedNames := definedNames.toArray }
         , warnings }

end LeanNCD.Eval.Plan
