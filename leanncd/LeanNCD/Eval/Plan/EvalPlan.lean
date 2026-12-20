-- leanncd/LeanNCD/Eval/Plan/EvalPlan.lean
import LeanNCD.Eval.Plan.Scan

/-!
# Wave F outer-graph integration (F3, Task 4)

Relocates `checkPlan`/`CheckedEvalPlan` (previously `Check.lean`) and `runDensePlan` (previously
`Dense.lean`) here, generalized to `PlanStep`, and adds real multi-output dispatch to
`checkScanPlan`/`runDenseScan` (`Scan.lean`). This is the only module that can see both the
local-kernel checker/worker (`Check.lean`/`Dense.lean`) and the scan checker/worker (`Scan.lean`)
without a cycle: `Scan.lean` imports `Block.lean` imports `Dense.lean` imports `Check.lean`, so a
module downstream of `Scan.lean` is the first point where both halves are simultaneously visible.

Also relocates `PlanCompileCause`/`PlanCompileFailure` from `Error.lean`: `invalidPlan`'s payload is
now `PlanStepError`, which depends on `ScanPlanError` (`Scan.lean`) — the same acyclic-import
constraint one layer up, so both types move here too.
-/

namespace LeanNCD.Eval.Plan

/-- One outer step's checked meaning: a local assignment, a scatter (S-A), a scan, or one of the
    two nonlinearity operations (Thread 4). Replaces `CheckedEvalPlan.checkedNodes`'s previous
    element type, `CheckedAssignPlan`, now that outer nodes are no longer uniformly
    assignments. Constructor order mirrors `PlanStep`'s own.

    `.scatter` carries a `CheckedScatterPlan` and NOT the `CheckedAssignPlan` `checkScatter`'s own
    compute-half check produced — that is `CheckedScatterPlan`'s own deliberate omission (see its
    doc comment), and it is what stops `runDensePlan` below from being able to hand a scatter's
    compute half to `runDenseAssign` and publish the SOURCE-shaped result under the destination's
    name. -/
inductive CheckedPlanStepEvidence
  | assign    (c : CheckedAssignPlan)
  | scatter   (c : CheckedScatterPlan)
  | scan      (c : CheckedScanPlan)
  | pointwise (c : CheckedPointwisePlan)
  | axiswise  (c : CheckedAxiswisePlan)
  deriving Repr

/-- A `PlanStep`'s outer-graph-visible source/destination slots — derived, not stored (proposal
    §6.6: "These are derived functions, not stored fields"). An assignment reads every factor's
    source slot (flattened across all its terms) and has one destination; a scan reads every
    EXTERNAL base/step capture (a state capture is not an outer-graph read — it is satisfied
    entirely inside the checked scan, from the scan's own persistent state) and has one destination
    per state; a `.pointwise`/`.axiswise` step (Thread 4) has exactly one source and one
    destination, its own `sourceSlot`/`destinationSlot` field; a scatter (S-A) reads and writes
    exactly what its compute half does, because the placement map is arithmetic on the source
    iteration coordinate and touches no slot. These are general-purpose accessors
    for any future consumer that needs a step's slots without caring which kind it is (proposal
    §6.6's own stated purpose); `checkPlan` below does NOT route its own per-`.assign`-step or
    per-`.scatter`-step forward-read check through `sourceSlots` — that check needs the original
    per-term/per-factor locators (`ti`, `fi`) for `invalidForwardRead`, which flattening this array
    away loses. The `.scan`/`.pointwise`/`.axiswise` forward-read check DOES use `sourceSlots`
    directly (see `checkPlan`'s own comment below). -/
def PlanStep.sourceSlots : PlanStep → Array TensorSlot
  | .assign a => a.terms.flatMap TermPlan.readSourceSlots
  -- Every slot a scatter reads is read by its compute half: `outCoeffs`/`outBias` are integer
  -- arithmetic on the source iteration coordinate, so the placement map touches no store slot.
  | .scatter s => s.compute.terms.flatMap TermPlan.readSourceSlots
  | .scan s => (s.baseCaptures ++ s.stepCaptures).filterMap (fun c => match c.source with
      | .external slot => some slot | .state _ => none)
  | .pointwise p => #[p.sourceSlot]
  | .axiswise a => #[a.sourceSlot]

/-- One destination per state for a scan; the single destination slot for an assignment, a scatter,
    or a nonlinearity step. -/
def PlanStep.destinationSlots : PlanStep → Array TensorSlot
  | .assign a => #[a.destinationSlot]
  -- A scatter writes exactly one tensor, and that tensor's slot is the nested compute plan's own
  -- `destinationSlot` — A-nested carries no second destination field. Only the SHAPE differs from
  -- an assignment's (`ScatterPlan.destShape`, not `compute.outputShape`); the slot does not.
  | .scatter s => #[s.compute.destinationSlot]
  | .scan s => s.states.map (·.destSlot)
  | .pointwise p => #[p.destinationSlot]
  | .axiswise a => #[a.destinationSlot]

/-- Evidence that a `RawEvalPlan`'s wiring is sound, generalized to `PlanStep`: every step is
    locally checked (via `checkAssign`/`checkAssignF32`, `checkScanPlan`, and
    `checkPointwise`/`checkAxiswise` or their binary32 siblings `checkPointwiseF32`/
    `checkAxiswiseF32`, selected by the graph's storage kind), input slots are
    in-range/unique/ordered, no step's destination overwrites an existing slot,
    every read is from an input or an earlier destination, and every non-input slot is produced
    exactly once. A scan step's MULTIPLE destination slots are all marked produced together,
    atomically with respect to this outer-graph tracking — matching the scan's own atomic commit
    semantics one level up. -/
structure CheckedEvalPlan where private mk ::
  raw          : RawEvalPlan
  checkedNodes : Array CheckedPlanStepEvidence
  /-- The single storage kind this plan's COMPLETE signature table commits to
      (`deriveStorageKind`, `Check.lean`), derived before any step is checked — or, when that table
      is bool-only, the kind of the first real slot in any scan block's table (scan-local scratch;
      see `checkPlan`), so a graph whose only real tensor is scan scratch is not mis-stamped with
      `deriveStorageKind`'s `.float64` default. Recorded on the
      evidence rather than re-derived per consumer so a plan-level door can gate on it without a
      signature table in hand — which is what the experimental JAX entries and the JAX evidence
      fold (`aggregateEvidenceList`) need: an all-input, zero-step plan has no node for a per-node
      check to inspect, so only this field can select its storage-specific gate or reference
      claim (`orderedReference32` for a zero-step `.float32` plan, never `orderedReference64`). -/
  storageKind  : LeanNCD.StorageKind
  deriving Repr

/-- `checkPlan`'s error type, generalized from bare `PlanError` now that an outer step can fail
    as a malformed assignment (unchanged `PlanError`, including its existing `nodeError` wrapper),
    a malformed scan (`ScanPlanError`, not representable inside `PlanError` itself — see this
    plan's Architecture section for why), or a malformed nonlinearity operation
    (`NonlinPlanError`, Thread 4 — likewise not a `PlanError`, since it carries
    `checkPointwise`/`checkAxiswise`'s own
    geometry-check causes, not a graph-level wiring failure). **`.assign` names the ERROR'S OWN
    SHAPE, not the failing step's kind:** every graph-level `PlanError` this checker can throw —
    slot-range, input-ordering, forward-read, overwrite, duplicate-destination, missing-production,
    and the per-node `checkAssign` failures the `nodeError` wrapper already carried — is a
    `PlanError` regardless of whether the OFFENDING step is itself a `.assign`, a `.scatter`, a
    `.scan`, a `.pointwise`, or an `.axiswise` (any of these can just as well overwrite an input
    slot or collide on a destination via the shared graph-level checks). **A `checkScatter` failure
    is `.assign (.nodeError ni e)` too, and for exactly that reason, not by oversight:**
    `checkScatter` returns a plain `PlanError` (its scatter-specific causes —
    `scatterPlacementRankMismatch`,
    `scatterPlacementWidthMismatch`, `scatterDestExtentUnknown`, `scatterDestExtentMismatch`, `scatterWriteOutOfRange` — are
    all `PlanError`
    constructors), so the error's own shape is the `PlanError` this constructor names, and a
    scatter's two graph-level obligations (`topLevelContextNotEmpty`, `invalidForwardRead`) already
    report through here. A dedicated per-kind `scatter` constructor would tag by STEP KIND, which is
    `.scan`/`.nonlin`'s rule and not this one. `.scan`/`.nonlin`, by contrast,
    ARE step-kind-specific: a `checkScanPlan` failure always becomes `.scan ni e` and a
    `checkPointwise`/`checkAxiswise` failure always becomes `.nonlin ni e` — for these two, the
    failing step's own local checker is genuinely the only source, so the constructor doubles as
    "which step kind rejected this," unlike `.assign`'s "which checker layer rejected this: the
    graph-level PlanError checks, or checkAssign itself." Derives the same four classes
    `PlanError`/`ScanPlanError`/`NonlinPlanError` all already carry (`DecidableEq, BEq, Repr,
    Inhabited`), not just `Repr`, so downstream types built on top of it (`PlanCompileCause` below)
    can keep their own existing `DecidableEq`/`BEq`/`Inhabited` derivations. -/
inductive PlanStepError
  | assign (cause : PlanError)
  | scan   (stepIndex : Nat) (cause : ScanPlanError)
  | nonlin (stepIndex : Nat) (cause : NonlinPlanError)
  /-- A `.float32` graph contains a step kind binary32 execution does not admit. Since F32-C, every
      top-level statement kind a `.float32` schedule can name is admitted; this constructor is
      retained producer-less (closed-family discipline, `PlanStepKind.scatter`'s F32-D precedent).
      Carries the ORIGINAL outer step
      index — not an index into the assignments-only sublist — and a closed `PlanStepKind`
      (`Error.lean`) rather than a rendered string.

      Step-kind-specific like `.scan`/`.nonlin`, and for the same reason: the offending step's own
      kind IS the rejection, so the constructor doubles as "which step kind was refused." It is a
      CAPABILITY verdict, not a wiring or local-checker failure — the step may be perfectly
      well-formed, as `checkPlan` never gets far enough to find out. -/
  | f32UnsupportedStep (stepIndex : Nat) (kind : PlanStepKind)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Which constructor a `PlanStep` is, as the closed diagnostic payload `f32UnsupportedStep`
    carries. Total over `PlanStep`; the `.assign`, `.pointwise`, `.axiswise`, and `.scatter` answers
    are never actually reported by that error, since those are exactly the kinds a binary32 graph
    admits. Since F32-C, `.scan` joins them: `f32UnsupportedStep` has no live producer at all. -/
def PlanStep.kind : PlanStep → PlanStepKind
  | .assign _    => .assign
  | .scatter _   => .scatter
  | .scan _      => .scan
  | .pointwise _ => .pointwise
  | .axiswise _  => .axiswise

/-- Validate an open evaluation graph. Generalizes Wave C's `checkPlan` (previously in `Check.lean`)
    to `PlanStep`: an ordinary node still uses `checkAssign` verbatim and requires empty context
    exactly as before; a scan node uses `checkScanPlan` and requires ALL of its declared destination
    slots to be currently unavailable (so none can already be produced) before checking, then marks
    all of them available together afterward; a `.pointwise`/`.axiswise` node (Thread 4) requires no
    top-level context (like an ordinary node, but skips `checkAssign`'s specific check since it has
    no `contextShape` field at all) and uses `checkPointwise`/`checkAxiswise` respectively (their
    `checkPointwiseF32`/`checkAxiswiseF32` siblings in a `.float32` graph). A
    `.scatter` node is checked for the same empty top-level context and the same forward reads as an
    ordinary node (both obligations live on its compute half), then validated by `checkScatter`
    (`Check.lean`), whose `CheckedScatterPlan` becomes `.scatter` evidence. That evidence is NOT the
    compute half's `CheckedAssignPlan`, which is what keeps `runDensePlan` below from publishing a
    source-shaped result under the destination's name. Every
    `PlanError`-shaped failure from the loop below is wrapped as `.assign (...)` — INCLUDING
    `checkScatter`'s, which is a plain `PlanError` like `checkAssign`'s (see `PlanStepError`'s own
    doc comment for why that constructor is about the error's shape, not the step's kind); a
    `checkScanPlan` failure becomes `.scan ni e` directly, and a
    `checkPointwise`/`checkAxiswise` failure becomes
    `.nonlin ni e` directly (no double-wrapping through `nodeError` for either, since
    `ScanPlanError`/`NonlinPlanError` already carry their own internal locators). The forward-read
    check for a `.assign` step is a direct per-term/per-factor loop (the same shape the original
    pre-Wave-F `checkPlan` used), NOT routed through the generic `PlanStep.sourceSlots` accessor:
    flattening across terms/factors loses the `ti`/`fi` locators `invalidForwardRead` needs to
    report exactly where a bad read sits. A `.scan`/`.pointwise`/`.axiswise` step's forward-read
    check DOES use `sourceSlots` (none of these have term/factor structure to preserve — `ti`/`fi`
    are a genuine `0 0` placeholder there, not a lost locator). -/
def checkPlan (raw : RawEvalPlan) : Except PlanStepError CheckedEvalPlan := do
  let n := raw.tensorSigs.size
  -- STORAGE KIND FIRST, from the COMPLETE signature table, before outer graph wiring and before any
  -- per-step local check. A mixed f32/f64 table is `.assign (.mixedStorageKinds slot first actual)`
  -- at its first conflicting slot — reported ahead of wiring on purpose, so a table that is BOTH
  -- mixed and wiring-invalid reports the precision conflict rather than a `missingProduction` that
  -- is a consequence of nothing in particular.
  let storageKind ← match deriveStorageKind raw.tensorSigs with
    | .ok k => pure k
    | .error e => throw (.assign e)
  -- An outer table with no real (non-`bool`) slot constrains no carrier (`deriveStorageKind`'s
  -- `.float64` is only its default), but the graph may still hold real content the outer table
  -- cannot see: a scan's block-local SCRATCH lives only in that scan's own block tables. Such a
  -- graph takes its kind from the FIRST real slot of any scan block (steps in order, base block
  -- before step block) — the graph-level generalization of `checkPlanBlockCore`'s bool-only
  -- exemption (`Block.lean`), and the same answer `prepareEvalPlan`'s Step 0b (`Compile.lean`)
  -- gives, since it counts scan scratch too. Without it, a predicate-only outer graph whose only
  -- real tensor is `tensor f32` scratch was checked as `.float64` and its own step block then
  -- refused (`storageKindNotAdmitted .float32`) through the compiler-bug channel. An outer table
  -- WITH a real slot stays authoritative, so this never overrides it: a block disagreeing with it
  -- (or with the kind a bool-only outer graph took from an earlier block) is still refused by that
  -- block's own storage-kind gate inside the scan checker.
  let storageKind :=
    if raw.tensorSigs.all (·.dtype == .bool) then
      (raw.steps.findSome? fun
        | .scan s => (s.baseBlock.tensorSigs ++ s.stepBlock.tensorSigs).findSome?
            (fun sig => storageConstraintOfDtype sig.dtype)
        | _ => none).getD storageKind
    else storageKind
  let mut nodes : Array (WiringNode PlanStepError CheckedPlanStepEvidence) := #[]
  for h : ni in [0 : raw.steps.size] do
    let step := raw.steps[ni]
    nodes := nodes.push
      -- order matches Wave C's original checkPlan exactly for `.assign`: context -> destination ->
      -- source -> checkAssign, preserved by `checkStepGraph`'s own fixed per-node call order. (An
      -- earlier draft of this function reordered these during the PlanStep generalization —
      -- caught by Task 4's own review as a real, if silent, regression; this is the corrected
      -- order, not the order that first shipped.)
      { contextCheck := match step with
          | .assign a =>
              unless a.contextShape == #[] do throw (.assign (.topLevelContextNotEmpty ni))
          -- A scatter carries a `contextShape` of its own (its compute half's) and S-A admits a
          -- scatter only as a TOP-LEVEL step, evaluated at no runtime context coordinate — so the
          -- obligation is the same one `.assign` discharges, on the nested plan's field. The
          -- `pure ()` exemption below is NOT transferable: `.scan` owns its blocks' context
          -- internally, and the nonlinearity steps have no `contextShape` field at all.
          | .scatter s =>
              unless s.compute.contextShape == #[] do throw (.assign (.topLevelContextNotEmpty ni))
          | .scan _ | .pointwise _ | .axiswise _ => pure ()
      , destinationSlots := step.destinationSlots
      , sourceCheck := fun available =>
          -- A scatter's reads are exactly its compute half's read factors, carrying the same
          -- `ti`/`fi` locators `invalidForwardRead` reports — so it takes this term/factor
          -- traversal, NOT the flattened `sourceSlots` path below (which is honest only for the
          -- three step kinds that have no term/factor structure to lose). One traversal, two
          -- callers, rather than a second copy that could drift.
          let readCheck (terms : Array TermPlan) : Except PlanStepError Unit := do
            for h2 : ti in [0 : terms.size] do
              let t := terms[ti]
              for (fi, f) in t.readFactorsIndexed do
                match available[f.sourceSlot]? with
                | none => throw (.assign (.nodeError ni (.slotOutOfRange f.sourceSlot n)))
                | some true => pure ()
                | some false => throw (.assign (.invalidForwardRead ni ti fi f.sourceSlot))
          match step with
          | .assign a => readCheck a.terms
          | .scatter s => readCheck s.compute.terms
          | .scan _ | .pointwise _ | .axiswise _ => do
              for src in step.sourceSlots do
                match available[src]? with
                | none => throw (.assign (.nodeError ni (.slotOutOfRange src n)))
                | some true => pure ()
                | some false => throw (.assign (.invalidForwardRead ni 0 0 src))
      , localCheck := match step with
          -- The graph's own storage kind selects the assignment checker. `checkAssignF32` is a
          -- SIBLING of `checkAssign` through one shared kind-parametric core (`Check.lean`), not a relaxed
          -- mode of it: it admits `.f32`/`.bool` instead of `.f64`/`.bool`, requires an f32 algebra,
          -- and stamps `.float32` on the evidence it returns. Every other clause — shape,
          -- partition, affine, policy, all-factor indices, and (since F32-B Task 2) admission of an
          -- inline unary read factor — is literally the same code, so the two cannot drift.
          | .assign a =>
              match checkAssignCore storageKind raw.tensorSigs a none with
              | .error e => throw (.assign (.nodeError ni e))
              | .ok c => pure (.assign c)
          -- The graph's own storage kind selects the scatter checker, exactly as `.assign` above.
          -- `checkScatter`/`checkScatterF32` run the compute half through `checkAssign`/`checkAssignF32`
          -- themselves, under `destSigShape? := some s.destShape` — which is the whole reason this arm
          -- cannot be `checkAssign raw.tensorSigs s.compute`: the registered destination signature
          -- carries the DESTINATION extent while `s.compute.outputShape` is the SOURCE iteration
          -- domain, and the resulting `.assign` evidence would make `runDensePlan` publish the
          -- source-shaped compute result under the destination slot instead of the scattered tensor.
          | .scatter s =>
              match checkScatterCore storageKind raw.tensorSigs s with
              | .error e => throw (.assign (.nodeError ni e))
              | .ok c => pure (.scatter c)
          | .scan s =>
              match checkScanCore storageKind raw.tensorSigs s with
              | .error e => throw (.scan ni e)
              | .ok c => pure (.scan c)
          -- The two nonlinearity arms select their checker by the graph's storage kind exactly as
          -- `.assign` does: `checkPointwiseF32`/`checkAxiswiseF32` are siblings of the binary64
          -- checkers through one shared kind-parametric core (`Nonlin.lean`), and stamp `.float32` on the
          -- evidence they return.
          | .pointwise p =>
              match checkPointwiseCore storageKind raw.tensorSigs p with
              | .error e => throw (.nonlin ni e)
              | .ok c => pure (.pointwise c)
          -- The `0` is the context rank: a top-level graph node has no enclosing scan context.
          | .axiswise a =>
              match checkAxiswiseCore storageKind raw.tensorSigs a 0 with
              | .error e => throw (.nonlin ni e)
              | .ok c => pure (.axiswise c)
      }
  let checkedNodes ← checkStepGraph n raw.inputSlots PlanStepError.assign nodes
  return CheckedEvalPlan.mk raw checkedNodes storageKind

/-- Execute a checked graph over positional Dense inputs of carrier `α` (`Float` is `runDensePlan`,
    `Float32` is `runDensePlan32`). Generalizes `runDensePlan` (previously in `Dense.lean`): a
    `.assign` node uses `runDenseAssignOf`; a `.scan` node uses `runDenseScanOf` and writes every
    one of its state destinations into the store; a `.pointwise`/`.axiswise` node (Thread 4) uses
    `runDensePointwiseOf`/`runDenseAxiswiseOf` respectively, reading its one source slot and writing
    its one destination slot; a `.scatter` node (S-A) uses `runDenseScatterOf` and writes its one
    destination slot — which is the nested
    compute plan's own `destinationSlot`, exactly as `PlanStep.destinationSlots` derives it, since
    A-nesting carries no second destination field. Only the SHAPE of what lands there differs from
    an assignment's (`ScatterPlan.destShape`, which `runDenseScatter` returns). -/
def runDensePlanOf {α : Type} [ops : Carrier α] (c : CheckedEvalPlan)
    (inputs : Array (DenseTensorOf α)) :
    Except PositionalInputError (Array (DenseTensorOf α)) := do
  -- The graph-level sibling of `runDenseAssignAtOf`'s guard, and for the same reason: this worker's
  -- store is `Array (DenseTensorOf α)`, so a checked plan of the other precision must be refused
  -- here, BEFORE arity, before any input's shape is looked at, and before any input is read. A
  -- binary64 plan executed over `Float32` (or the reverse) would answer one precision's question
  -- in the other.
  unless c.storageKind == ops.kind do
    throw (.storageKindMismatch ops.kind c.storageKind)
  let raw := c.raw
  unless inputs.size == raw.inputSlots.size do
    throw (.arityMismatch raw.inputSlots.size inputs.size)
  let n := raw.tensorSigs.size
  let placeholder : DenseTensorOf α := { shape := [], data := #[] }
  let mut store : Array (DenseTensorOf α) := Array.replicate n placeholder
  for h : i in [0 : raw.inputSlots.size] do
    let slot := raw.inputSlots[i]
    let t := inputs[i]!
    let sig := raw.tensorSigs.getD slot { shape := #[], dtype := .f64 }
    checkTensorFits slot sig.shape t.shape t.data.size
    store := store.set! slot t
  for node in c.checkedNodes do
    match node with
    | .assign c => store := store.set! c.plan.destinationSlot (← runDenseAssignOf c store)
    | .scatter c => store := store.set! c.plan.compute.destinationSlot (← runDenseScatterOf c store)
    | .scan c => store ← runDenseScanOf raw.tensorSigs c store
    | .pointwise c =>
        store := store.set! c.raw.destinationSlot (← runDensePointwiseOf c store)
    | .axiswise c =>
        store := store.set! c.raw.destinationSlot (← runDenseAxiswiseOf c store)
  return store

/-- The binary64 graph door, `Float`; the storage-kind guard is the one in `runDensePlanOf`. -/
def runDensePlan (c : CheckedEvalPlan) (inputs : Array DenseTensor) :
    Except PositionalInputError (Array DenseTensor) :=
  runDensePlanOf c inputs

/-- §5.5's sketch, verified as-is. Relocated from `Error.lean` (see that file's note): `invalidPlan`'s
    payload is `PlanStepError`, defined just above, which needs `ScanPlanError` (`Scan.lean`) — one
    layer downstream of where `Error.lean` sits in the import graph. Does NOT derive `Repr`:
    `ShapeError` (an existing sibling type) has no `Repr` instance, and `Repr` derivation requires
    every constructor's payload to support it, unlike `DecidableEq`/`Inhabited`. -/
inductive PlanCompileCause
  | inputSignature (cause : InputSignatureError)
  | capability     (cause : CapabilityError)
  | shape          (cause : ShapeError)
  | scan           (cause : ScanCompileError)
  | invalidPlan    (cause : PlanStepError)
  | bindings       (cause : BindingsError)
  | preparedBindings (cause : PreparedBindingsError)
  | nonlin         (cause : NonlinCompileError)
  /-- A hand-built `ScheduledProgram` violates an invariant the SOURCE pipeline establishes
      (duplicate tensor declaration, predicate-output nonlinearity/aggregation). Reported FIRST,
      before capability preflight, shape inference, or input-signature validation: an invalid
      source combination is not a valid-but-unsupported backend capability. Carries the pipeline's
      own `CompileError` unchanged so a direct schedule and its source-produced equivalent report
      the same diagnostic. -/
  | sourceInvariant (cause : CompileError)
  deriving DecidableEq, BEq, Inhabited

/-- The ONE standard diagnostic text for a `PlanCompileCause`: `<constructor>: <payload>`, with each
    nested cause printed through the rendering it supports (`Repr`, except `ShapeError`, whose curated
    `ToString` is used so its readable message survives). Library and tests share it, so no caller
    keeps its own copy of this match. `golden/GoldenCapture.lean` deliberately keeps its own copy: it
    DEFINES the text that `golden/baseline/` hashes, so the gate must not depend on the code it checks. -/
def PlanCompileCause.render : PlanCompileCause → String
  | .inputSignature c  => s!"inputSignature: {repr c}"
  | .capability c      => s!"capability: {repr c}"
  | .shape c           => s!"shape: {c}"
  | .scan c            => s!"scan: {repr c}"
  | .invalidPlan c     => s!"invalidPlan: {repr c}"
  | .bindings c        => s!"bindings: {repr c}"
  | .preparedBindings c => s!"preparedBindings: {repr c}"
  | .nonlin c          => s!"nonlin: {repr c}"
  | .sourceInvariant c => s!"sourceInvariant: {repr c}"

/-- Show the user's tensor, not a generated state-scatter scratch (C8b, made total in C9). Every constructor is listed, no
wildcard. Two are left as they are, on purpose: `invalidPlan` is the compiler-bug channel, whose locators are step and slot
indices, and `sourceInvariant` is a hand-built schedule's own `CompileError`, which a generated scratch never reaches (the
rewrite runs in the source pipeline). -/
def PlanCompileCause.renameScratch (own : String → String) : PlanCompileCause → PlanCompileCause
  | .inputSignature c => .inputSignature (c.renameScratch own)
  | .capability c     => .capability (c.renameScratch own)
  | .shape c          => .shape (c.renameScratch own)
  | .scan c           => .scan (c.renameScratch own)
  | .invalidPlan c    => .invalidPlan c
  | .bindings c       => .bindings (c.renameScratch own)
  | .preparedBindings c => .preparedBindings c -- identity: unreachable, `ofParts` validates the compiler's own sidecar
  | .nonlin c         => .nonlin (c.renameScratch own)
  | .sourceInvariant c => .sourceInvariant c

/-- Same finding applies here: `EvalWarning` also has no `Repr`, so this likewise derives
    `DecidableEq, BEq, Inhabited` but not `Repr`. `#guard`-based equality testing is unaffected —
    `DecidableEq`/`BEq` are exactly what `==` needs, and both derive cleanly. -/
structure PlanCompileFailure where
  cause    : PlanCompileCause
  warnings : List EvalWarning
  deriving DecidableEq, BEq, Inhabited

/-- `PlanCompileCause.renameScratch` over the cause and the warnings (their `source` label quotes the tensor read). -/
def PlanCompileFailure.renameScratch (own : String → String) (f : PlanCompileFailure) : PlanCompileFailure :=
  { cause := f.cause.renameScratch own, warnings := f.warnings.map (·.renameScratch own) }

end LeanNCD.Eval.Plan
