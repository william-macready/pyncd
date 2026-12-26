import LeanNCD.Eval.Scan        -- (transitively brings Contract/Nonlin/Gather/Slots/Tensor)
import LeanNCD.Eval.Scatter
import LeanNCD.Eval.Error
import LeanNCD.Eval.CollectorShape
import LeanNCD.Eval.Report      -- `EvalReport` (C4): moved to a neutral leaf shared with `Plan/Adapter.lean`
import LeanNCD.DSL.Pipeline.ScheduledValidation
namespace LeanNCD.Eval
open Std

/-- The declared output shape for a scatter `nm[slots] := …`, computed from the inferred source
    axis sizes (`sizes`): each affine slot's output extent is its affine map applied to the source
    sizes, by `LHSSlot.outExtent` (the single home of the convention): a positive one-axis placement
    uses the stride-aligned boundary (e.g. upsample `Out[2·i]` ⇒ `2·size(i)`), a placement naming two
    or more nonzero-coefficient axes its exact reach `max image + 1` (`Out[i+j]` ⇒ `size(i)+size(j)-1`),
    `n+1` for a `.const n`, `size(a)` for a bare axis, and every other form the legacy linear
    `c0 + Σ cᵢ·size(aᵢ)`. (`sizes[u]` defaults to 0 for an unseen UID.) -/
def scatterOutShape (sizes : HashMap UID Nat) (slots : List LHSSlot) : Except EvalError (List Nat) :=
  -- Every axis in a scatter output coordinate must have an inferred size. An unsized axis means
  -- it is unbound by any read (an upstream sizing gap), so FAIL LOUD rather than defaulting its
  -- size to 0 (which would silently produce a wrong-shaped, usually empty, output tensor).
  slots.mapM (fun sl => match sl.outExtent (fun u => sizes[u]?) with
    | some n => pure n
    | none   => throw (.shape (.unsizedScatterOutput sl)))

/-- Evaluate one `.plain` stmt → (name, tensor).

    The storage refusal (`rejectUnsupportedStorage`, `Contract.lean`) is installed at the ENTRY,
    not left to the assignment arm's deeper `evalAssignDtypedSeeded` guard: the `.scatter` arm
    computes `scatterOutShape` and runs `evalScatter` without ever reaching that function, so an
    f32 scatter would otherwise be reported as a shape failure — or executed in `Float`. -/
def evalPlain (decls : List Decl) (env : HashMap String DenseTensor) (sizes : HashMap UID Nat)
    (s : Stmt) : Except EvalError (String × DenseTensor) := do
  rejectUnsupportedStorage decls (stmtStorageNames s)
  -- Marker agreement covers BOTH arms: the scatter arm never reaches `resolveNonlin`.
  match s with
  | .assign nm slots rhs | .scatter nm slots rhs => checkNormMarkers nm rhs.nonlin slots
  match s with
  | .assign nm slots rhs =>
      let (_, pre) ← evalAssignDtyped decls env sizes nm slots rhs    -- contract (dtype-aware)
      let axisUids := slots.filterMap (·.axisUID?)
      let rn ← resolveNonlin rhs.nonlin slots axisUids
      return (nm, applyNonlin rn axisUids pre)
  | .scatter nm slots rhs =>
      let outShape ← scatterOutShape sizes slots
      evalScatter decls env sizes nm slots rhs outShape

/-- The first supplied input, in used-name order (`scheduleStorageNames`), whose buffer length differs
    from the cell count of its header, with that header and length. Inputs the program does not use
    are not examined. -/
private def firstMalformedInput? (stmts : List ScanStmt) (inputs : HashMap String DenseTensor) :
    Option (String × List Nat × Nat) :=
  (scheduleStorageNames stmts).findSome? fun nm =>
    (inputs[nm]?).bind fun t =>
      if t.data.size == DenseTensor.sizeOf t.shape then none else some (nm, t.shape, t.data.size)

/-- Evaluate a `ScheduledProgram` on concrete inputs. This worker is compiler-independent: callers
    that start from a source `TLProgram` use `Entry.lean`, while future plan/backend work can invoke
    this scheduled boundary without importing the source compiler.

    **Declaration validity first.** `sched.decls` is not merely carried along: `combineFor`
    (`Contract.lean`) selects a statement's whole contraction algebra by scanning it for the
    destination's declaration, taking the FIRST tensor-bearing match. On a list declaring one
    tensor-bearing name twice — `tensor Y` then `predicate Y` — that first match silently decides
    real-vs-Boolean semantics for `Y`, while a `DeclEnv` built from the same list would see the
    LAST. The source pipeline rules that list out (`resolveDecls` → `buildDeclEnv` →
    `duplicateTensorDecl`) and so does the checked backend (`prepareEvalPlan`'s Step 0), but this
    boundary accepts a hand-built `ScheduledProgram` that never passed either. `buildDeclEnv` is
    therefore re-run here, over `sched.decls` as presented, BEFORE size inference or any statement
    executes — the same shared rule, reporting the same `CompileError` in source order, nested in
    the existing `EvalError.compile` constructor (`Entry.lean` already reports source-compile
    failures that way, so no new error shape is introduced and no cause is stringified). `sched.env`
    is a cached pipeline product and stays unconsulted, exactly as in `prepareEvalPlan`.
    `.axis`/`.iter` declarations are a separate namespace and are skipped by `buildDeclEnv`, so an
    axis sharing a predicate's name is still legal here and still resolves to the predicate.

    **Read arity likewise.** A read's index count must agree with its name's declaration (`tensor
    X(i, j)` read as `X[i]`), with the other reads of the same external name, and with its
    producer's published rank. The source pipeline enforces that in `checkReadRanks`, between
    `resolveDecls` and `checkDtypes`; a hand-built schedule bypasses it, and this worker then
    evaluated the malformed read anyway — `evalAssignDtyped` resolves a short read against whatever
    the input's real rank is — while the checked backend rejected the same program. The shared
    `checkScheduledReadRanks` (`Structural.lean`) — the same rule AND the same
    `.plain`/scan-`base ++ recur` traversal as the predicate check below — therefore runs here too,
    in the source pipeline's own position: AFTER `buildDeclEnv` (a declaration is what a declared
    read's arity is checked against) and BEFORE the predicate rule, so a program violating both
    reports `rankMismatch`, exactly as `TLProgram.compile` would.

    **Predicate-output invariants likewise.** A `predicate`-declared destination carries {0,1}
    values, so its statement may carry neither a nonlinearity (`applyNonlin` would map `relu`/
    `softmax`/`normalize` over Boolean data) nor a non-`sum` aggregation (`combineFor` selects the
    Boolean `(∧, ∃)` algebra from the DECLARATION, so a `.max`/`.min` `agg` is silently ignored
    rather than honoured). The source pipeline rules both out (`checkDtypes`), and so does
    `prepareEvalPlan`'s Step 0 — but this boundary used to EXECUTE them, so the same malformed
    schedule was a typed `sourceInvariant (.predicateNonlin/.predicateAgg)` on the checked backend
    and a silently-wrong answer here. The shared `checkScheduledDtypes` (`Structural.lean`, via `validateScheduled`) — the
    same rule AND the same traversal both direct entries use — therefore runs here too, over
    `sched.stmts` as presented: every `.plain` statement and every `.scan` node's base and
    recurrence statements, in source order. It runs AFTER `buildDeclEnv` (a duplicate declaration
    makes "which declaration is `Y`" ambiguous, so the predicate obligation is not even
    well-defined until the env is) and BEFORE size inference and execution, exactly as in Step 0.

    **Pinned sizes likewise.** `sched.explicitSizes` is the OTHER cached pipeline product, and size
    inference seeds from it: a seeded UID is treated as already known (`inferAxisSizesCore`'s
    `let mut sizes := seed`), so a free LHS axis that no read constrains takes its extent from the
    seed unchallenged. On a hand-built schedule declaring `axis i : ℕ = 3` with a cached `i ↦ 4`,
    that silently allocates and indexes every `i`-shaped tensor at 4. The seed is therefore
    re-derived here from `sched.decls` through the shared `declaredAxisSizes`, the same rule
    `schedule` used to build the cached field and the same rule `prepareEvalPlan`'s Step 0 applies —
    which is what keeps the reference and checked backends answering identically for a schedule
    whose cache disagrees with its declarations, rather than trading one silent wrong answer for a
    silent disagreement.

    **Storage kind likewise, and schedule-wide.** Every worker below computes in `Float`
    (binary64), so a tensor an explicit `tensor f32 …` declaration commits to binary32 cannot be
    evaluated at its declared precision here. The schedule-wide derivation
    (`scheduleFloat32Name?`, `DSL/Pipeline/ScheduledValidation.lean`) therefore runs over
    `sched.stmts` in USED-NAME order — external reads first, then every written name, scan scratch
    included — and the FIRST f32 name is refused, BEFORE size inference, the environment, or any
    statement executes. It runs AFTER `validateScheduled` for the same reason the predicate rule
    does: a duplicate tensor-bearing declaration makes "which declaration is `Y`" ambiguous, so the
    storage question is not well-defined until the environment is. Unlike the checked backend's
    stop, this one is NOT temporary and is not limited to mixed schedules: a homogeneous f32
    schedule has no correct binary64 reading either. A refusal that would name a private
    per-writer clone `T#k` (below) names the user's tensor `T` instead (`collectorOwner`).

    **Collection, B3 and hidden names.** `validateScheduled` also collects multi-writer tensors
    (`collectDefinitions`, `DSL/Pipeline/Collect.lean`): every statement below the validation step
    runs on the COLLECTED program (`checked.program`), in which each name has one writer and the
    private tensors `T#k` of the writers are listed in `checked.privateNames`. The source checks
    above (declarations, read ranks, dtypes, topological order) ran on the program as written; the
    f32 refusal, size inference and execution all see the collected one. After the f32 refusal a
    supplied input that names ANY name the collected program writes (a plain output, a private
    `T#k`, a collector output, scan scratch) is refused as `EvalError.inputIsDefined` (decision
    note B3): inputs and defined tensors are disjoint, so an input never silently stands in for a
    write. On success the private names are erased from the reported environment.

    **Buffer length likewise.** Every worker sizes from a tensor's HEADER and reads a cell the buffer
    does not hold as `0.0`, so an input whose stored buffer disagrees with its header would be
    zero-extended (short) or cropped (long) unseen; the checked backend refuses it too
    (`InputBindingError.storageMismatch`). The first such input in used-name order is refused as
    `EvalError.inputBufferMismatch` after `inputIsDefined` and before size inference, so a program
    that is also mis-ranked reports the buffer first. -/
private def evalScheduledCore (sched : ScheduledProgram) (inputs : HashMap String DenseTensor) :
    Except EvalFailure EvalReport :=
  match validateScheduled sched with
  | .error e => .error { error := .compile e, warnings := [] }
  | .ok checked =>
  let sched := checked.program
  match scheduleFloat32Name? checked.declEnv sched.stmts with
  -- A private per-writer clone `T#k` is reported as the user's tensor `T`.
  | some nm =>
      let shown := if checked.privateNames.contains nm then collectorOwner nm else nm
      .error { error := .unsupportedDtype shown, warnings := [] }
  | none =>
  -- Inputs and defined tensors are disjoint (decision note B3): a supplied value for a written name
  -- (a private `T#k` included) used to be silently replaced by the first write.
  match (sched.stmts.flatMap ScanStmt.writes).find? inputs.contains with
  | some nm => .error { error := .inputIsDefined nm, warnings := [] }
  | none =>
  -- A supplied buffer must hold exactly the cells its header implies: the workers read a missing
  -- cell as `0.0`, which would zero-extend a short buffer (an out-of-DOMAIN coordinate, a padded
  -- read, is a different and legal case and is untouched).
  match firstMalformedInput? sched.stmts inputs with
  | some (nm, shape, size) => .error { error := .inputBufferMismatch nm shape size, warnings := [] }
  | none =>
  -- Sizing (inference, then the collector shape obligations) is the one pipeline `sizeSchedule`
  -- shares with `prepareEvalPlan`.
  match sizeSchedule checked (fun nm => (inputs[nm]?).map (·.shape)) with
  | .error failure => .error failure
  | .ok (sizes, warnings) =>
      -- Execute under the workers' narrow `Except EvalError` type, then attach the already-known
      -- inference warnings to either outcome at this orchestration boundary.
      let execution : Except EvalError (HashMap String DenseTensor) := do
        let mut env := inputs
        -- published scan state -> its advancing dimensions, for the plain-read pin check below
        let mut stateAdv : HashMap String (List Nat) := {}
        for sc in sched.stmts do
          match sc with
          | .plain s =>
              checkPlainStateReads stateAdv env s
              let (nm, t) ← evalPlain sched.decls env sizes s
              env := env.insert nm t
          | .scan _ _ base recur _ =>
              -- a later scan's blocks reading an EARLIER scan's state: `stateAdv` holds only earlier
              -- scans' states here, so the scan's own states are never checked by this call
              for s in base ++ recur do checkPlainStateReads stateAdv env s
              let outs ← evalScan sched.decls env sizes sc
              for (nm, t) in outs do env := env.insert nm t
              for (nm, adv) in scanStateAdvancingDims (outs.map (·.1)) recur do
                stateAdv := stateAdv.insert nm adv
        return env
      match execution with
      -- Private per-writer tensors of additive collection are not part of the reported result.
      | .ok env => .ok { env := checked.privateNames.foldl (·.erase ·) env, warnings }
      | .error error => .error { error, warnings }

/-- `evalScheduledCore`, with every failure showing the user's tensor and not a generated state-scatter scratch
(`<state>__scatter`, recorded in `sched.scratchOwners`) in the error and in the warnings. Renamed once, here, over whichever step
raised it (C8b for two diagnostics; C9 for all of them). A successful report's warnings are renamed too. -/
def evalScheduled (sched : ScheduledProgram) (inputs : HashMap String DenseTensor) :
    Except EvalFailure EvalReport :=
  let own := scratchOwnerName sched.scratchOwners
  match evalScheduledCore sched inputs with
  | .ok report => .ok { report with warnings := report.warnings.map (·.renameScratch own) }
  | .error failure => .error (failure.renameScratch own)

end LeanNCD.Eval
