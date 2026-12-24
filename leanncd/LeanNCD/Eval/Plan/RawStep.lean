-- leanncd/LeanNCD/Eval/Plan/RawStep.lean
import LeanNCD.Eval.Plan.Kernel
import LeanNCD.Eval.Plan.RawNonlin

namespace LeanNCD.Eval.Plan

/-- Which values a scan actually returns. Wave F admits exactly one policy. -/
inductive MaterializationPolicy
  | completeHistory
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Coordinate enumeration order over a scan's recurrence domain. Wave F admits exactly one. -/
inductive ScanIterationOrder
  | axisZeroFastest
  deriving DecidableEq, BEq, Repr, Inhabited

/-- How complete state histories are initialized before base writes apply: every cell takes its
    state's `StateSlot.initValue` (`0_K` of the state's sort; the real `0` unless the state is
    tropical), then the base writes overlay. The constructor keeps its Wave F name. Wave F admits
    exactly one. -/
inductive ScanBoundaryPolicy
  | zeroThenBaseOverlay
  deriving DecidableEq, BEq, Repr, Inhabited

/-- What a step block's state captures observe. Wave F admits exactly one. -/
inductive ScanSnapshotPolicy
  | immutablePreStep
  deriving DecidableEq, BEq, Repr, Inhabited

/-- The value every cell of a scan state holds before any write: `0_K` of the STATE's sort (S3b
    design §3). Carrier-independent (the worker decodes it per carrier: binary64 `±∞`, binary32
    `0xff800000`/`0x7f800000`), so a raw plan states its sort, not a bit pattern. `zero` is the real
    and Boolean `0`; `negInf`/`posInf` are the max-plus and min-plus `0_K`. -/
inductive StateInit
  | zero
  | negInf
  | posInf
  deriving DecidableEq, BEq, Repr, Inhabited

/-- One persistent scan state: the outer graph slot that receives its complete history, which of
    its own tensor dimensions are advancing (in scan-context order, so `advancingDims[i]` is the
    state dimension driven by context position `i`), how it materializes, and what its unwritten
    cells hold (`initValue`, default `zero`). -/
structure StateSlot where
  destSlot        : TensorSlot
  advancingDims   : Array Nat
  materialization : MaterializationPolicy
  initValue       : StateInit := .zero
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Where a block input's value comes from: an already-available outer graph slot, or a snapshot
    of one persistent state (by index into `RawScanPlan.states`). -/
inductive CaptureSource
  | external (outerSlot : TensorSlot)
  | state    (stateIndex : Nat)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- One block-input binding. -/
structure BlockCapture where
  inputSlot : TensorSlot
  source    : CaptureSource
  deriving DecidableEq, BEq, Repr, Inhabited

/-- One state write: a block output slot's value, placed into complete state `stateIndex` through
    `map`. `map`'s domain is `context ++ outputSlice` (empty context for a base write); its
    codomain is the complete state's own rank, one row per state dimension. Reuses `AffineMap`
    unchanged rather than inventing a second placement-map type. -/
structure StateWriteMap where
  outputSlot : TensorSlot
  stateIndex : Nat
  map        : AffineMap
  deriving DecidableEq, BEq, Repr, Inhabited

/-- One step of a local plan block: an ordinary context-parameterized assignment, or one of the two
    nonlinearity operations (Thread 4's `RawPointwisePlan`/`RawAxiswisePlan`). Generalizes
    `RawPlanBlock`'s former assignment-only element type so a block can express the
    `assign → pointwise/axiswise` chain a nonlinear statement lowers to
    (`papers/nonlinearity_split_pair_direct_lowering.md` §3.5). `PlanStep.local` below carries one of
    these. A block step has no `.scan` case (scans do not nest), and its nonlinear cases carry no
    `contextShape` of their own. A scatter into a STATE
    lowers its dense computation to `.assign`, its affine placement living in the scan's
    `StateWriteMap`; a scatter into step-local SCRATCH is `.scatter`, the same `ScatterPlan` a
    top-level scatter carries, whose `compute` shares the block's context and whose destination is
    rebuilt from the identity every step. -/
inductive BlockStep
  | assign (a : AssignPlan)
  | pointwise (p : RawPointwisePlan)
  | axiswise (a : RawAxiswisePlan)
  | scatter (s : ScatterPlan)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Where within a step a read sits: a `.read` factor of an assignment term (term index, and the
    ORIGINAL all-factor index from `TermPlan.readFactorsIndexed`), or the step as a whole when it
    has no term/factor structure (the two nonlinear kinds read one `sourceSlot`). -/
inductive ReadAt
  | factor (term factor : Nat)
  | whole
  deriving DecidableEq, BEq, Repr

/-- One slot a step reads, and where in the step it is read. -/
structure ReadSite where
  site : ReadAt
  slot : TensorSlot
  deriving DecidableEq, BEq, Repr

/-- Every read of this step, in term order and then factor order, `.iverson` factors skipped. The
    one read enumeration of a block step: `localNode` (`Block.lean`) checks each site's availability
    and reports its `site` on failure. `.scatter` reads exactly what its compute half reads
    (the placement map is arithmetic on the source iteration coordinate and touches no slot); the
    two nonlinear kinds read their one `sourceSlot`, `.whole`. -/
def BlockStep.reads : BlockStep → Array ReadSite
  | .assign a => termReads a.terms
  | .scatter s => termReads s.compute.terms
  | .pointwise p => #[{ site := .whole, slot := p.sourceSlot }]
  | .axiswise a => #[{ site := .whole, slot := a.sourceSlot }]
where
  termReads (terms : Array TermPlan) : Array ReadSite :=
    terms.zipIdx.flatMap fun (t, ti) =>
      (t.readFactorsIndexed.map fun (fi, r) => { site := .factor ti fi, slot := r.sourceSlot }).toArray

/-- Every slot this step reads, in `reads` order. Its caller is `soleConsumerMask` (`Scan.lean`). -/
def BlockStep.sourceSlots (s : BlockStep) : Array TensorSlot := s.reads.map (·.slot)

/-- Every slot this step writes. All three kinds write exactly one, but the array shape is what
    `WiringNode.destinationSlots` takes, so `checkStepGraph` consumes every step kind uniformly. -/
def BlockStep.destinationSlots : BlockStep → Array TensorSlot
  | .assign a => #[a.destinationSlot]
  | .pointwise p => #[p.destinationSlot]
  | .axiswise a => #[a.destinationSlot]
  | .scatter s => #[s.compute.destinationSlot]

/-- This step's own declared context shape, if it has one. `.assign` and `.scatter` (through its
    `compute` half) carry a `contextShape`; the two nonlinearity operations are context-free, so
    `checkPlanBlock`'s block-context obligation is vacuous for them rather than silently comparing
    against a default. -/
def BlockStep.contextShape? : BlockStep → Option (Array Nat)
  | .assign a => some a.contextShape
  | .scatter s => some s.compute.contextShape
  | .pointwise _ | .axiswise _ => none

/-- Project the underlying `AssignPlan` of an `.assign` step, for a caller that cares only about
    assignments and has nothing to do for the other kinds. Used by the structural assertions over
    compiler-produced blocks in `test/Eval/Plan/ScanCompileTest.lean`, which would otherwise need a
    full `match` inside every field projection. Note `Scan.lean`'s assignment-only causality walk
    does NOT use it: that loop must bind the payload and fall through on the nonlinear kinds, which
    a direct `match` expresses without an intermediate `Option`. -/
def BlockStep.assign? : BlockStep → Option AssignPlan
  | .assign a => some a
  | .pointwise _ | .axiswise _ | .scatter _ => none

/-- A local, acyclic, context-parameterized dataflow graph — the base block or the step block of a
    scan (proposal §6.2). Relocated from `Block.lean` (F2): this type only ever needed the raw
    node types (`Kernel.lean`'s `AssignPlan`/`TensorSlot`/`TensorSignature`, and
    `RawNonlin.lean`'s `RawPointwisePlan`/`RawAxiswisePlan` via `BlockStep`) — the CHECKERS and
    WORKERS (`checkPlanBlock`/`runDenseBlock`, and through them `checkAssign`/`runDenseAssignAt`
    and their nonlinear counterparts) are what live downstream, not this definition. Moving it here
    (instead of leaving it in `Block.lean`) is what lets `RawEvalPlan` (`Graph.lean`) reference
    `RawScanPlan` without a circular import — see this plan's Architecture section for the full
    argument. -/
structure RawPlanBlock where
  contextShape : Array Nat
  tensorSigs   : Array TensorSignature
  inputs       : Array TensorSlot
  steps        : Array BlockStep
  outputs      : Array TensorSlot
  deriving DecidableEq, BEq, Repr, Inhabited

/-- One unchecked scan node: explicit states, base/step blocks, their captures and write maps, and
    the closed policies every checked scan admits in this version. -/
structure RawScanPlan where
  states         : Array StateSlot
  baseBlock      : RawPlanBlock
  baseCaptures   : Array BlockCapture
  baseWrites     : Array StateWriteMap
  stepBlock      : RawPlanBlock
  stepCaptures   : Array BlockCapture
  stepWrites     : Array StateWriteMap
  historyExtents : Array Nat
  iterationOrder : ScanIterationOrder
  boundaryPolicy : ScanBoundaryPolicy
  snapshotPolicy : ScanSnapshotPolicy
  deriving DecidableEq, BEq, Repr, Inhabited

/-- One outer graph node: a local step (any `BlockStep` kind: assignment, scatter, or one of the two
    nonlinearity operations) or a scan. A scan's blocks hold `BlockStep`s, so scans do not nest. -/
inductive PlanStep
  | «local» (s : BlockStep)
  | scan    (s : RawScanPlan)
  deriving DecidableEq, BEq, Repr, Inhabited

end LeanNCD.Eval.Plan
