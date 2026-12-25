-- leanncd/LeanNCD/Eval/Plan/Block.lean
import LeanNCD.Eval.Plan.Dense
import LeanNCD.Eval.Plan.Nonlin

/-!
# Wave F checked plan-block vertical slice (F2), generalized to `BlockStep`

A local, acyclic, context-parameterized dataflow graph — the base block or the step block of a
scan (`papers/wave_f_scanplan_proposal.md` §6.2). A block's steps are `BlockStep`s
(`RawStep.lean`): an ordinary `AssignPlan` sharing this block's `contextShape`, or one of the two
nonlinearity operations. F2 shipped this file assignment-only; Task 3 of
`papers/nonlinearity_split_pair_direct_lowering.md` (§3.5) generalized it so a block can express
the `assign → pointwise/axiswise` chain a nonlinear statement lowers to — without introducing a
second local-operation representation, since all three kinds are the node types the outer graph
already uses (`Graph.lean`'s `RawEvalPlan.steps`).
`checkPlanBlock` is the local-graph analogue of `checkPlan` (proposal §7.2), not a special
evaluator convention: it reuses `checkAssign`/`checkPointwise`/`checkAxiswise` per node and the
identical availability/production-order wiring loop `checkPlan` already applies to the outer graph.
`runDenseBlock` is the corresponding analogue of `runDensePlan`, dispatching each checked step to
`runDenseAssignAt`/`runDensePointwise`/`runDenseAxiswise`. No scan constructor exists in this file
— `RawEvalPlan` is untouched by it.
-/

namespace LeanNCD.Eval.Plan

/-- Evidence that one `BlockStep` — a step that touches no other block — passed the local checker
    for its own kind, tagged by kind so `runDenseBlock` and `runDensePlan` can dispatch
    exhaustively without re-inspecting the raw step. It is the payload of
    `CheckedPlanStepEvidence.local` and the element type of `CheckedPlanBlock.checkedNodes`. Each
    payload's own constructor is `private mk ::` in its defining module (`CheckedAssignPlan` in
    `Check.lean`, the pointwise/axiswise ones in `Nonlin.lean`), so a value of this type cannot be
    assembled around `checkAssign`/`checkPointwise`/`checkAxiswise`/`checkScatter`. -/
inductive CheckedLocalEvidence
  | assign (c : CheckedAssignPlan)
  | pointwise (c : CheckedPointwisePlan)
  | axiswise (c : CheckedAxiswisePlan)
  /-- A scratch scatter, checked by the top-level `checkScatter`/`checkScatterF32` unchanged. -/
  | scatter (c : CheckedScatterPlan)
  deriving Repr

/-- Why a raw `RawPlanBlock` violates a local-graph invariant; it travels as a `Located BlockCause`
    whose path says which step (and, for an assignment, which term/factor) it applies to. `wiring`
    reuses `PlanError` verbatim for every failure mode `checkPlanBlock`'s wiring loop shares with
    `checkPlan`'s outer-graph loop (slot range, input uniqueness/order, overwrite, duplicate
    destination, missing production, forward read, and per-node `checkAssign` failure) — no second
    copy of those constructors. The remaining four are the obligations a block has and the outer
    plan does not: declared-output uniqueness, per-step context agreement (`blockContextMismatch`),
    a nonlinear step's own local-checker failure (`nonlin`, wrapping `NonlinPlanError` rather than
    flattening it), and nonlinear-source provenance (`nonlinearSourceNotLocalAssignment` — a
    `.pointwise`/`.axiswise` step may read only a PRECEDING `.assign` step's destination, never a
    block input/capture and never another nonlinear step's result). The last three carry path
    `[node ni]`, attached by `checkStepGraph`. -/
inductive BlockCause
  | wiring                (cause : PlanError)
  | duplicateOutputSlot   (slot : TensorSlot)
  | blockContextMismatch  (expected actual : Array Nat)
  | nonlin (cause : NonlinPlanError)
  | nonlinearSourceNotLocalAssignment (sourceSlot : TensorSlot)
  /-- This block's own signature table derives a storage kind that does not match the kind being
      checked for. Both `.float64` (`checkPlanBlock`/`runDenseBlock`) and `.float32`
      (`checkPlanBlockF32`/`runDenseBlock32`) are implemented block workers since F32-C; an all-`bool`
      table is exempted (`checkPlanBlockCore`'s gate below) because it constrains no carrier.

      Its own constructor rather than a `wiring (.dtypeNotAdmitted ...)`: this is a WHOLE-TABLE
      verdict, not a statement about one slot, and it is load-bearing exactly where no per-slot
      check can speak — an all-input, zero-step block, whose `checkAssign` calls are vacuous because
      there are no steps at all. A MIXED table is a different failure and keeps the per-slot locator,
      reported as `wiring (.mixedStorageKinds ...)`. -/
  | storageKindNotAdmitted (kind : LeanNCD.StorageKind)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- First slot in `slots` that recurs later in the list, if any. Mirrors `Prepared.lean`'s
    `firstDuplicateName`, generalized to `TensorSlot` so `duplicateOutputSlot` can carry a
    witness. -/
private def firstDuplicateSlot : List TensorSlot → Option TensorSlot
  | [] => none
  | s :: rest => if rest.contains s then some s else firstDuplicateSlot rest

/-- Evidence that one `RawPlanBlock` is a sound local graph: every `.assign` step is checked
    against `block.contextShape` and every nonlinear step against its own signature obligations,
    every nonlinear step reads a preceding `.assign` step's destination, inputs are
    in-range/unique/ordered, outputs are in-range/unique, no step overwrites an input, and every
    non-input local slot — outputs included — is produced exactly once. -/
structure CheckedPlanBlock where private mk ::
  raw          : RawPlanBlock
  checkedNodes : Array CheckedLocalEvidence
  /-- The carrier this block was checked for, set only by `checkPlanBlock` (`.float64`) and
      `checkPlanBlockF32` (`.float32`). `runDenseBlock`/`runDenseBlock32` refuse a mismatch as their
      FIRST statement. -/
  storageKind  : LeanNCD.StorageKind
  deriving Repr

/-- One node of a shared availability/production-order wiring loop, generalized from `checkPlan`'s
    and `checkPlanBlock`'s near-identical loops (see this module's own `checkPlanBlock` and
    `EvalPlan.lean`'s `checkPlan`, both built on this). Every genuinely shared `PlanError`-shaped
    failure (slot range, input ordering, overwrite, duplicate destination, missing production) is
    embedded through exactly one caller-supplied function, `liftWiring : PlanError → K`
    (`checkStepGraph`'s own parameter, not a `WiringNode` field); what varies per call site and per
    node is the context obligation (`contextCheck`), which slots this node writes
    (`destinationSlots`), how its reads are validated against the current availability snapshot
    (`sourceCheck`), and its own local checker's result (`localCheck`). The three callbacks fail
    with a `Located K` whose path is relative to the node: they never name the node's own
    position, which `checkStepGraph` prepends. -/
structure WiringNode (K C : Type) where
  contextCheck     : Except (Located K) Unit
  destinationSlots : Array TensorSlot
  sourceCheck      : Array Bool → Except (Located K) Unit
  localCheck       : Except (Located K) C

/-- Place a failure of node `ni` under that node: the construction of the OUTER `Loc.node` of a
    graph or block-step node. -/
private def underNode {K α : Type} (ni : Nat) (r : Except (Located K) α) : Except (Located K) α :=
  r.mapError (·.under (.node ni))

/-- Shared availability/production-order wiring loop: validate `inputs` (in-range, unique, ordered),
    then for each node in sequence — context check, destination-availability check (every declared
    destination, none already produced), source check against the availability snapshot as it
    stands BEFORE this node's own destinations are marked produced (so a self-aliasing
    source-equals-destination read is rejected via `sourceCheck`, never silently satisfied), the
    node's own local check, then a destination the node lists twice (`duplicateDestination dest ni`
    at path `[node ni]`, the node as both first and second writer), then mark every declared
    destination produced together — and finally confirm every non-input slot ended up produced. The
    per-node order is context → destination → source → local-check → own-duplicate, so a node's own
    checker (a scan's `duplicateStateDestSlot`) reports a repeated destination before the graph
    does; a node past the first failure is never reached by the `for` loop.

    This is the only place a graph or block-step node is attached (a scan's causality check builds
    the node of a read it locates itself): a failure of node `ni` — one of its four callbacks, or a
    destination fault found here (the later writer of a `duplicateDestination`, whose cause names
    the first) — leaves under `[node ni]` then the callback's relative path (`underNode`). The input
    table and `missingProduction` are not a node's: path `[]`. -/
def checkStepGraph {K C : Type} (n : Nat) (inputs : Array TensorSlot)
    (liftWiring : PlanError → K) (nodes : Array (WiringNode K C)) :
    Except (Located K) (Array C) := do
  for h : i in [0 : inputs.size] do
    let s := inputs[i]
    unless s < n do throw (.here (liftWiring (.slotOutOfRange s n)))
    if h2 : i + 1 < inputs.size then
      let s2 := inputs[i + 1]
      if s == s2 then throw (.here (liftWiring (.duplicateInputSlot s)))
      else if s2 < s then throw (.here (liftWiring (.inputSlotsNotOrdered i)))
  let mut available : Array Bool := Array.replicate n false
  let mut producedBy : Array (Option Nat) := Array.replicate n none
  for s in inputs do available := available.set! s true
  let mut checkedNodes : Array C := #[]
  for h : ni in [0 : nodes.size] do
    let node := nodes[ni]
    underNode ni node.contextCheck
    for dest in node.destinationSlots do
      match available[dest]? with
      | none => underNode ni (throw (.here (liftWiring (.slotOutOfRange dest n))))
      | some isAvail =>
          if isAvail then
            match producedBy[dest]?.join with
            | none => underNode ni (throw (.here (liftWiring (.inputSlotOverwritten dest))))
            | some firstNode =>
                underNode ni
                  (throw (.here (liftWiring (.duplicateDestination dest firstNode))))
    underNode ni (node.sourceCheck available)
    let c ← underNode ni node.localCheck
    for h : j in [0 : node.destinationSlots.size] do
      let dest := node.destinationSlots[j]
      if (node.destinationSlots.extract 0 j).contains dest then
        underNode ni (throw (.here (liftWiring (.duplicateDestination dest ni))))
    checkedNodes := checkedNodes.push c
    for dest in node.destinationSlots do
      available := available.set! dest true
      producedBy := producedBy.set! dest (some ni)
  for h : i in [0 : n] do
    unless available[i]! do throw (.here (liftWiring (.missingProduction i)))
  return checkedNodes

/-- What a checker supplies to `localNode`: the storage kind its local checkers run under, its
    signature table, the context rank an `.axiswise` step is checked against (`0` for the outer
    graph, the block's context size inside a block), and how a `PlanError` (wiring or an
    assignment/scatter checker failure) and a `NonlinPlanError` (a pointwise/axiswise checker
    failure) embed into its own cause type `K`. The failures `localNode` raises are located
    relative to the step: the node's own segment is `checkStepGraph`'s. -/
structure LocalCheckEnv (K : Type) where
  kind        : LeanNCD.StorageKind
  sigs        : Array TensorSignature
  contextRank : Nat
  liftWiring  : PlanError → K
  liftNonlin  : NonlinPlanError → K

/-- Read availability, in `reads` order: a slot outside the `n`-slot table is `slotOutOfRange` at
    `[]`, a slot not yet available is `forwardRead` at the read's own site (`ReadAt`):
    `[term t, factor f]` for an assignment/scatter factor, `[]` for a read that has no term/factor
    structure. The paths are relative to the reading node. -/
def checkReadSites {K : Type} (liftWiring : PlanError → K) (n : Nat)
    (available : Array Bool) (reads : Array ReadSite) : Except (Located K) Unit := do
  for r in reads do
    match available[r.slot]? with
    | none => throw (.here (liftWiring (.slotOutOfRange r.slot n)))
    | some true => pure ()
    | some false =>
        match r.site with
        | .factor t f => throw ⟨[.term t, .factor f], liftWiring (.forwardRead r.slot)⟩
        | .whole => throw (.here (liftWiring (.forwardRead r.slot)))

/-- The `WiringNode` of one `BlockStep`, shared by `checkPlan` (`EvalPlan.lean`) and
    `checkPlanBlockCore` below: the caller's `contextCheck`, the step's `destinationSlots`, read
    availability over `BlockStep.reads` (`checkReadSites`), and the step's own local checker under
    `env`. Its failures are located relative to the step (the checkers' own `Located PlanError`
    path, or `[]` for a nonlinear checker's failure); `checkStepGraph` places them under the node.
    The caller keeps what differs between the two graphs: the context rule it passes in, and any
    extra source rule, which it adds by wrapping `sourceCheck`. -/
def localNode {K : Type} (env : LocalCheckEnv K) (step : BlockStep)
    (contextCheck : Except (Located K) Unit) : WiringNode K CheckedLocalEvidence :=
  { contextCheck
  , destinationSlots := step.destinationSlots
  , sourceCheck := fun available => checkReadSites env.liftWiring env.sigs.size available step.reads
  , localCheck := match step with
      -- `checkScatterCore` runs the compute half through `checkAssignCore` under the destination's
      -- own extent, and returns `.scatter` evidence, never the compute half's `.assign` evidence.
      | .assign a =>
          match checkAssignCore env.kind env.sigs a none with
          | .error e => throw (e.map env.liftWiring)
          | .ok c => pure (.assign c)
      | .scatter s =>
          match checkScatterCore env.kind env.sigs s with
          | .error e => throw (e.map env.liftWiring)
          | .ok c => pure (.scatter c)
      | .pointwise p =>
          match checkPointwiseCore env.kind env.sigs p with
          | .error e => throw (.here (env.liftNonlin e))
          | .ok c => pure (.pointwise c)
      | .axiswise a =>
          match checkAxiswiseCore env.kind env.sigs a env.contextRank with
          | .error e => throw (.here (env.liftNonlin e))
          | .ok c => pure (.axiswise c) }

/-- Validate one local block graph. Each step is a `localNode` under this block's own storage kind,
    `tensorSigs` and context rank, the same per-step reads and local checkers `checkPlan`
    (`EvalPlan.lean`) applies to the outer graph, and both run the shared `checkStepGraph` above
    over their own inputs, plus the two block-specific obligations `checkPlan` has no analogue for.

    First, every `.assign` step's `contextShape` must equal the block's declared `contextShape`
    (`checkPlan` instead requires empty context, via `topLevelContextNotEmpty`); the nonlinearity
    operations carry no context of their own, so `BlockStep.contextShape?` yields `none` and the
    obligation is vacuous for them rather than silently compared against a default.

    Second, a `.pointwise`/`.axiswise` step's source must be the destination of a PRECEDING
    `.assign` step in this same block — enforced by wrapping the node's `sourceCheck`, after the
    shared read-availability check and before the step's own local checker runs, against a snapshot
    taken before this node's destinations are marked produced (so a nonlinear step can never
    source its own result). A nonlinear step's `forwardRead` is located at the node alone, its
    `ReadSite` being `.whole` (`RawStep.lean`): these steps have no term/factor structure to point
    into. The block-level context and provenance obligations are likewise located at the node
    alone: they are raised relative to the step, and `checkStepGraph` places them under `[node ni]`.

    **This obligation is one of FOUR guards that together keep assignment-only scan causality
    complete. Do not read it as sufficient on its own** — the conclusion "a nonlinear step can
    never read a captured state" does NOT follow from this check alone:

    1. this obligation — a nonlinear source is some preceding `.assign` step's destination;
    2. `checkStepGraph`'s `inputSlotOverwritten` — an assignment can never write a slot that is a
       declared block input, so the set of `.assign` destinations is disjoint from `inputs`;
    3. `Scan.lean`'s `checkCaptures`/`captureTargetsNonInput` — every state capture's `inputSlot`
       IS a declared block input;
    4. `checkStepGraph`'s `duplicateDestination` — a nonlinear step cannot alias a preceding
       assignment's destination, which is what rules out "never another nonlinear step's result."

    (1)∧(2)∧(3) is what gives "never a capture"; all four run before `checkScanPlan`'s causality
    loop. **Weakening any one of them reopens the hole**, including guards that live in this file's
    shared wiring loop or in `Scan.lean` rather than here — e.g. relaxing `inputSlotOverwritten` to
    permit an in-place update of a block input would let an assignment write the captured-state slot,
    admit that slot into `precedingAssignments`, and hand a nonlinear step the full unwritten history
    with no diagnostic anywhere.

    The rule is also deliberately STRICTER than soundness strictly requires, and a future author
    should not mistake the strictness for necessity. The precise requirement is "the transitive read
    root is not a state capture"; this is a conservative one-step approximation of it. Consequences:
    a base block cannot compute `relu(externalInput)` directly (base blocks cannot have state
    captures at all, per `stateCaptureInBaseBlock`), and neither can a step block read an *external*
    capture into a nonlinearity, though externals carry no causality obligation either. Both cost one
    extra copy assignment. This is acceptable today because the source lowering
    (`papers/nonlinearity_split_pair_direct_lowering.md` §3.5) always emits `assign → pointwise/
    axiswise` anyway, so the compiler never wants the direct form.

    The `outputs`-range/uniqueness check has no analogue in `checkStepGraph` either — there is no
    "declared outputs" concept at the outer-graph level — so it stays a separate step here, run
    before the shared loop.

    Before any of that, the block's COMPLETE signature table must derive a single admitted storage
    kind (`deriveStorageKind`, `Check.lean`): a mixed table is `wiring (.mixedStorageKinds ...)`, and
    a table whose derived kind does not match the kind being checked for is `storageKindNotAdmitted
    <derived kind>` — except an all-`bool` table, which constrains no carrier and is admitted under
    either kind. See the inline comment at the top of the body for why this cannot be delegated to
    the per-node checks. -/
def checkPlanBlockCore (kind : LeanNCD.StorageKind) (block : RawPlanBlock) :
    Except (Located BlockCause) CheckedPlanBlock := do
  -- STORAGE KIND FIRST, from this block's COMPLETE signature table, before outputs, wiring, or any
  -- per-step local check. Two reasons it cannot be left to the per-node `checkAssign` calls below:
  -- an all-input, zero-step block has no per-node check at all (nothing would reject it, and the
  -- block would acquire checked evidence for a carrier no block worker implements), and a MIXED
  -- table is a whole-table fact no single node's destination/source clause can see. `checkPlan`
  -- (`EvalPlan.lean`) derives its own graph-level kind the same way, from the same shared
  -- `deriveStorageKind`.
  let n := block.tensorSigs.size
  match deriveStorageKind block.tensorSigs with
  | .error e => throw (e.map .wiring)
  -- A table with no real (non-`bool`) slot constrains no carrier (`deriveStorageKind` reports its
  -- `.float64` default), so it is admitted under either kind: an all-predicate block inside an
  -- f32 scan rides the binary32 carrier exactly as a `[f32, bool]` graph does.
  | .ok k =>
      unless k == kind || block.tensorSigs.all (·.dtype == .bool) do
        throw (.here (.storageKindNotAdmitted k))
  for h : i in [0 : block.outputs.size] do
    let s := block.outputs[i]
    unless s < n do throw (.here (.wiring (.slotOutOfRange s n)))
  match firstDuplicateSlot block.outputs.toList with
  | some s => throw (.here (.duplicateOutputSlot s))
  | none => pure ()
  let env : LocalCheckEnv BlockCause :=
    { kind, sigs := block.tensorSigs, contextRank := block.contextShape.size
    , liftWiring := .wiring, liftNonlin := .nonlin }
  let mut nodes : Array (WiringNode BlockCause CheckedLocalEvidence) := #[]
  let mut precedingAssignmentDestinations : Array TensorSlot := #[]
  for h : ni in [0 : block.steps.size] do
    let step := block.steps[ni]
    let precedingAssignments := precedingAssignmentDestinations
    let node := localNode env step (match step.contextShape? with
      | some actual =>
          unless actual == block.contextShape do
            throw (.here (.blockContextMismatch block.contextShape actual))
      | none => pure ())
    -- Nonlinear-source provenance, after read availability and before the local check.
    nodes := nodes.push { node with sourceCheck := fun available => do
      node.sourceCheck available
      match step with
      | .pointwise p =>
          unless precedingAssignments.contains p.sourceSlot do
            throw (.here (.nonlinearSourceNotLocalAssignment p.sourceSlot))
      | .axiswise a =>
          unless precedingAssignments.contains a.sourceSlot do
            throw (.here (.nonlinearSourceNotLocalAssignment a.sourceSlot))
      | .assign _ | .scatter _ => pure () }
    match step with
    | .assign a => precedingAssignmentDestinations :=
        precedingAssignmentDestinations.push a.destinationSlot
    -- A scratch scatter's destination is deliberately NOT a nonlinear source (conservative: the
    -- compiler never emits a nonlinearity over one; a scatter's own `Nonlin` is `.identity`).
    | .pointwise _ | .axiswise _ | .scatter _ => pure ()
  let checkedNodes ← checkStepGraph n block.inputs .wiring nodes
  return CheckedPlanBlock.mk block checkedNodes kind

/-- Check a block for the binary64 carrier. -/
def checkPlanBlock (block : RawPlanBlock) : Except (Located BlockCause) CheckedPlanBlock :=
  checkPlanBlockCore .float64 block

/-- Check a block for the binary32 carrier: the same core, under `.float32`. -/
def checkPlanBlockF32 (block : RawPlanBlock) : Except (Located BlockCause) CheckedPlanBlock :=
  checkPlanBlockCore .float32 block

/-- Evaluate one checked local step at context coordinate `ctx` against `store`: the destination
    slot it writes and the tensor that lands there. The one place the four local kinds are
    dispatched to their Dense workers (`Dense.lean`, `Nonlin.lean`) — `runDenseBlockOf` at its
    enclosing scan's coordinate, `runDensePlanOf` at `[]`; no Dense math is defined here. A scatter
    rebuilds its destination from the identity on every call, so nothing carries across steps. -/
def runLocalStepOf {α : Type} [Carrier α] (ctx : List Int) (e : CheckedLocalEvidence)
    (store : Array (DenseTensorOf α)) : Except PositionalInputError (Nat × DenseTensorOf α) :=
  match e with
  | .assign a => do return (a.plan.destinationSlot, ← runDenseAssignAtOf a ctx store)
  | .pointwise p => do return (p.raw.destinationSlot, ← runDensePointwiseOf p store)
  | .axiswise a => do return (a.raw.destinationSlot, ← runDenseAxiswiseAtOf a ctx store)
  | .scatter s => do return (s.plan.compute.destinationSlot, ← runDenseScatterAtOf s ctx store)

/-- Execute one checked block at a fixed enclosing-scan context coordinate. Positional store is
    local to this invocation — sized to the block's own `tensorSigs`, not the outer plan's. After
    its storage-kind, arity and input-fit guards, runs each checked step through `runLocalStepOf` at
    `ctx` and stores the result at the step's destination slot. -/
def runDenseBlockOf {α : Type} [ops : Carrier α]
    (c : CheckedPlanBlock) (ctx : List Int) (inputs : Array (DenseTensorOf α)) :
    Except PositionalInputError (Array (DenseTensorOf α)) := do
  unless c.storageKind == ops.kind do
    throw (.storageKindMismatch ops.kind c.storageKind)
  let raw := c.raw
  unless inputs.size == raw.inputs.size do
    throw (.arityMismatch raw.inputs.size inputs.size)
  let n := raw.tensorSigs.size
  let placeholder : DenseTensorOf α := { shape := [], data := #[] }
  let mut store : Array (DenseTensorOf α) := Array.replicate n placeholder
  for h : i in [0 : raw.inputs.size] do
    let slot := raw.inputs[i]
    let t := inputs[i]!
    let sig := raw.tensorSigs.getD slot { shape := #[], dtype := .f64 }
    checkTensorFits slot sig.shape t.shape t.data.size
    store := store.set! slot t
  for node in c.checkedNodes do
    let (slot, t) ← runLocalStepOf ctx node store
    store := store.set! slot t
  return store

/-- The binary64 block door, `Float`; the storage-kind guard is the one in `runDenseBlockOf`. -/
def runDenseBlock (c : CheckedPlanBlock) (ctx : List Int) (inputs : Array DenseTensor) :
    Except PositionalInputError (Array DenseTensor) :=
  runDenseBlockOf c ctx inputs

/-- The binary32 block door, `Float32`, native throughout. -/
def runDenseBlock32 (c : CheckedPlanBlock) (ctx : List Int) (inputs : Array DenseTensor32) :
    Except PositionalInputError (Array DenseTensor32) :=
  runDenseBlockOf c ctx inputs

end LeanNCD.Eval.Plan
