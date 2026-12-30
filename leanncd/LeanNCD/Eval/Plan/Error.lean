import LeanNCD.Eval.Plan.Kernel
import LeanNCD.Eval.Error

/-!
# Plan-layer diagnostics

Owns closed diagnostic families for raw-plan checking, source specialization, signature/binding
construction and prepared execution. Checkers consume raw positional plans and signature tables;
the compiler consumes scheduled source; workers and adapters consume checked evidence and tensor
stores. Failures are typed values, not an `unsupported String` escape hatch. Raw-plan causes are
location-free (`PlanError`, `ScanPlanError`) and travel with their structural location (`Loc`,
`Located`; a scan's failures inside a block go through `Loc.block`); source refusals carry source
locators, so `Loc` has no statement segment. `PlanError` describes invalid raw operations; `CapabilityError`, `ScanCompileError`
and `NonlinCompileError` describe source refusals; signature and binding errors describe boundary
malformations; `PositionalInputError` and `PlanRunCause` describe runtime failures.

Scratch-name renamers preserve each error's payload and replace generated names with user names.
`PlanCompileCause` and `PlanCompileFailure` live in `EvalPlan.lean`, downstream of the step errors
they aggregate.
-/

namespace LeanNCD.Eval.Plan

/-- One step of the path to the place a cause applies, outermost first: the `n`-th step of the
    graph or block being checked, then the `t`-th term of its assignment, then the `f`-th factor of
    that term (the ORIGINAL all-factor index, `.iverson` factors counted). A scan node's failure
    inside one of its two blocks goes through `block`: the base block (`isBase`) or the step block,
    after which `node`/`term`/`factor` are relative to that block's own steps. There is no
    statement segment: no raw-plan check names a source statement. -/
inductive Loc
  | node   (n : Nat)
  | block  (isBase : Bool)
  | term   (t : Nat)
  | factor (f : Nat)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- A diagnostic `cause` together with where it applies. `path` is empty when the cause names its
    own subject (a slot, a signature table) and applies to the whole structure being checked. A
    checker's path is relative to its own scope; the caller owning the next scope outward prepends
    its `Loc` (`Located.under`): the graph's `node` in `checkStepGraph`'s `underNode` (the scan
    causality check builds the block-relative step node of a read it locates itself), `block` in
    `underBlock`, `term`/`factor` where each is known. -/
structure Located (C : Type) where
  path  : List Loc
  cause : C
  deriving DecidableEq, BEq, Repr, Inhabited

/-- A cause that applies to the whole structure being checked. -/
def Located.here {C : Type} (cause : C) : Located C := ⟨[], cause⟩

/-- Place a located cause one scope deeper: `l` becomes the outermost segment of its path. -/
def Located.under {C : Type} (l : Loc) (e : Located C) : Located C := { e with path := l :: e.path }

/-- Change the cause, keeping the path. -/
def Located.map {C D : Type} (f : C → D) (e : Located C) : Located D := { e with cause := f e.cause }

/-- Place a failure inside a scan's base (`isBase`) or step block under that block: the one
    construction of `Loc.block`. -/
def underBlock {K α : Type} (isBase : Bool) (r : Except (Located K) α) : Except (Located K) α :=
  r.mapError (·.under (.block isBase))

/-- A raw plan violates a local invariant. A cause, not a location: where in the checked structure
    it applies is the `path` of the `Located PlanError` that carries it. What stays in a
    constructor is data the `Loc` vocabulary cannot name — a slot, a destination dimension, an
    `inputs` position, the first of two writers. -/
inductive PlanError
  | slotOutOfRange           (slot : TensorSlot) (tableSize : Nat)
  | dtypeNotAdmitted         (slot : TensorSlot) (dtype : ScalarDType)
  | dtypeMismatch            (destination : ScalarDType) (source : ScalarDType)
  | affineRankMismatch       (expected : Nat) (actual : Nat)
  | affineWidthMismatch      (expected : Nat) (actual : Nat)
  | sourceShapeMismatch      (declared : Array Nat) (signature : Array Nat)
  | positionsNotPartition
  | outputProjectionMismatch (projected : Array Nat) (declared : Array Nat)
  | contextProjectionMismatch (projected : Array Nat) (declared : Array Nat)
  | constDtypeMismatch       (dtype : ScalarDType) (const : ScalarConst)
  | algebraNotAdmitted       (algebra : ContractionAlgebra)
  | policyNotAdmitted        (policy : OutOfBoundsPolicy)
  /-- A read carries the bool -> tropical cast (`ReadPlan.boolToTropical`) but is not a bare read of
      a `.bool` source under a tropical (`+`, `max`/`min`) algebra, or carries the real -> bool
      coerce (`ReadPlan.realToBool`) but is not a bare read of a non-`.bool` source under the bool
      algebra. -/
  | castNotAdmitted
  | destinationShapeMismatch (declared : Array Nat) (signature : Array Nat)
  | duplicateInputSlot       (slot : TensorSlot)
  | inputSlotsNotOrdered     (atIndex : Nat)
  | topLevelContextNotEmpty
  | inputSlotOverwritten     (slot : TensorSlot)
  /-- `firstNode` is the earlier writer of `slot`; the later writer is the path's `node`. -/
  | duplicateDestination     (slot : TensorSlot) (firstNode : Nat)
  | missingProduction        (slot : TensorSlot)
  /-- A step reads `slot` before the step that produces it. The path names the reading step and,
      for a term read, its term and factor. -/
  | forwardRead              (slot : TensorSlot)
  /-- A `ScatterPlan`'s placement map does not carry one `outCoeffs` row and one `outBias` entry per
      DESTINATION dimension. Carries all three counts rather than conflating them the way
      `affineRankMismatch` does on the read side: `outCoeffs` and `outBias` are separate fields here,
      so a single "actual" would hide which of the two disagrees. -/
  | scatterPlacementRankMismatch  (expected coeffRows biasEntries : Nat)
  /-- One `outCoeffs` row does not span the source iteration basis (`compute.outputShape`). The read
      side's `affineWidthMismatch` locates by term/factor; a placement row has neither, so it locates
      by DESTINATION dimension. -/
  | scatterPlacementWidthMismatch (dim : Nat) (expected actual : Nat)
  /-- The stored `destShape` disagrees, at this destination dimension, with the extent
      `LHSSlot.outExtent` derives from the placement row. `declared` is `destShape[dim]`, `derived`
      is `outExtent`'s answer — never a second formula's. -/
  | scatterDestExtentMismatch     (dim : Nat) (declared derived : Nat)
  /-- `LHSSlot.outExtent` returned `none` for this destination dimension (an unsized source axis).
      Unreachable for any plan whose placement widths `checkScatter` has already validated — the
      sizing lookup is `compute.outputShape` indexed by position, total once the row spans that
      basis — and carried for the same reason `predicateWidthMismatch` below is: fail loud rather
      than silently, if the derivation is ever reached another way. -/
  | scatterDestExtentUnknown      (dim : Nat)
  /-- At this destination dimension the placement slot's image over the (non-empty) source box
      leaves `[0, extent)`: some source coordinate would write outside the destination. An
      out-of-range scatter write is an ERROR in both backends; the reference
      raises `EvalError.scatterWriteOutOfRange` at run time, the checked plan rejects it here, so the
      dense worker never meets one. `minImage`/`maxImage` are the corner extremes
      `bias + Σ min 0 (c_k·(n_k-1))` / `bias + Σ max 0 (c_k·(n_k-1))`; `extent` is `destShape[dim]`
      (already equal to `outExtent`'s answer, because `scatterDestExtentMismatch` is checked first
      for EVERY dimension). Located by dimension like its neighbours; the checked layer is
      positional and carries no tensor name. -/
  | scatterWriteOutOfRange        (dim : Nat) (minImage maxImage : Int) (extent : Nat)
  /-- One signature table names two different REAL storage kinds. `slot` is the FIRST signature slot
      whose real storage kind disagrees with the kind an earlier slot established; `first` is the
      establishing slot's dtype and `actual` is this slot's — both concrete `ScalarDType`s, never
      `StorageKind`s, so the diagnostic names what the table actually says. `bool` signatures are
      skipped entirely (they are an algebra tag over whichever real carrier the table selects), so a
      `[f32, bool]` or `[f64, bool]` table is homogeneous, not mixed.

      Raised by `deriveStorageKind` (`Check.lean`) through `checkPlan` (`EvalPlan.lean`, carried as
      `StepCause.plan`) and `checkPlanBlock` (`Block.lean`, carried as `BlockCause.wiring`).
      A mixed table has no meaning to compile: no worker and no algebra in this backend expresses a
      per-tensor precision boundary, and nothing inserts a conversion. -/
  | mixedStorageKinds             (slot : TensorSlot) (first actual : ScalarDType)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- A checked plan met a positional tensor store that does not conform to the shapes the checker
    validated. Distinct from `PlanError`: the plan is fine, the runtime values are not. -/
inductive PositionalInputError
  | missingSlot     (slot : TensorSlot) (provided : Nat)
  | shapeMismatch   (slot : TensorSlot) (expected : Array Nat) (actual : List Nat)
  | storageMismatch (slot : TensorSlot) (shape : List Nat) (dataSize : Nat)
  | arityMismatch   (expected : Nat) (actual : Nat)
  | contextShapeMismatch (expected : Array Nat) (actual : List Int)
  /-- A worker was handed a complete signature table that is not the one its checked evidence was
      validated against. Raised by `runDenseScan` (`Scan.lean`), whose `CheckedScanPlan` stores the
      table `checkScanPlan` used: the checked scan's state shapes, capture signatures, and write
      geometry are all facts about THAT table, so indexing a different one would allocate and commit
      against extents nothing checked. Carries both tables so the caller can
      see which slot disagrees. -/
  | signatureContextMismatch (expected actual : Array TensorSignature)
  /-- A worker or a store-consuming boundary was handed a positional store whose LENGTH is not the
      one its checked signature context describes. Raised by `runDenseScan` (`Scan.lean`), where the
      store is both
      read (external captures) and WRITTEN (each state's destination slot), and the destination
      slots are facts about `CheckedScanPlan.sigs`, so a shorter store cannot hold every destination.
      `expected` is `c.sigs.size` (derived from the stored evidence, never from the
      caller's arguments); equality is exact, matching `runDensePlan`'s own `arityMismatch` boundary
      and the `signatureContextMismatch` tie beside it — a store built to a different length was
      built against a different table, which is the very thing that tie exists to reject. Distinct
      from `arityMismatch` (a positional INPUT array against `inputSlots`) and from `missingSlot`
      (one slot absent, discovered during a read).

      Also raised by `Adapter.unpack`, whose RESULT store is the same
      kind of value against the same kind of stored evidence: a positional store that must be the
      one `unpack`'s own `PreparedPlan` was checked against, sized by `plan.raw.tensorSigs.size`.
      Carried there under `PlanRunCause.resultStore`, not `.execution`, so the boundary that
      rejected it stays distinguishable — same constructor, same meaning, different reporter. -/
  | storeArityMismatch (expected actual : Nat)
  | unaryDomain     (op : UnaryDomainOp) (valueBits : UInt64) (slot : TensorSlot)
  /-- The BINARY32 sibling of `unaryDomain`: a checked binary32 read's inline unary factor rejected
      the value it gathered. `valueBits` is a `UInt32` `Float32.toBits` payload — a binary32 fact,
      never widened — and `slot` is the read's positional source slot, matching `unaryDomain`'s own
      locator. The only producer is the `Float32` carrier's unary callback (`Carrier.lean`),
      which delegates to `UnaryOp.applyChecked32` (`Eval/Error.lean`) exactly as
      `instCarrierFloat.applyUnary` delegates to `UnaryOp.applyChecked` for this constructor's binary64
      sibling. -/
  | unaryDomain32   (op : UnaryDomainOp) (valueBits : UInt32) (slot : TensorSlot)
  -- A positional Iverson predicate leaf's coefficient width disagrees with the term's iteration
  -- basis at RUNTIME. Unreachable for any plan `checkAssign` admits (its `.iverson` width check
  -- already forces every leaf width == `iterationShape.size`); carried so the Dense predicate
  -- evaluator fails loud rather than silently, if ever handed an unchecked plan.
  | predicateWidthMismatch (expected : Nat) (actual : Nat)
  /-- UNREACHABLE for a checked plan: the scatter worker placed a source coordinate outside
      the destination. `checkScatter` rejects every such placement statically
      (`PlanError.scatterWriteOutOfRange`), so this is an internal-error backstop with the
      same fail-loud role as `predicateWidthMismatch`. Carries the
      placed (possibly negative) destination coordinate and the source coordinate that produced it
      (`allCoords` enumerates `List Int`). -/
  | scatterPlacementOutOfRange (destCoord sourceCoord : List Int)
  /-- A carrier-specific worker was handed checked evidence for a DIFFERENT storage kind. `expected`
      is the worker's own carrier (`.float64` for `Float`, `.float32` for `Float32`),
      `actual` is the kind the checked evidence records.

      Raised at the deepest public Float entries — `runDenseAssignAt` (`Dense.lean`) and
      `runDensePlan` (`EvalPlan.lean`) — BEFORE context, store, arity, or any input is read, so
      binary32 evidence can never be executed as binary64. Their empty-context wrappers
      (`runDenseAssign`) inherit the guard rather than repeating it; guarding only the wrappers
      would be insufficient, since a direct caller can invoke `runDenseAssignAt`. The nonlinearity
      workers `runDensePointwise`/`runDenseAxiswise` (binary64) and their siblings
      `runDensePointwise32`/`runDenseAxiswise32` (binary32, `Nonlin.lean`) are producers too:
      each carrier-parametric core raises the same guard as its FIRST statement,
      before their shared source-slot validation runs. -/
  | storageKindMismatch (expected actual : LeanNCD.StorageKind)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Whether one runtime tensor, given as its `shape` and native buffer length `dataSize`, conforms to
    the `expected` shape the checker validated for `slot`: shape equality first
    (`shapeMismatch`), then the buffer length (`storageMismatch`). Carrier-free, so the binary64 and
    binary32 workers, the block runner and the store validators all share this one rule and one
    order. (`Adapter.pack` has its own error type that also names the binding, so it keeps its own
    pair of throws.) -/
def checkTensorFits (slot : TensorSlot) (expected : Array Nat) (shape : List Nat) (dataSize : Nat) :
    Except PositionalInputError Unit := do
  unless shape == expected.toList do throw (.shapeMismatch slot expected shape)
  unless dataSize == expected.toList.foldl (· * ·) 1 do
    throw (.storageMismatch slot shape dataSize)

/-- A source `ScheduledProgram` exceeds the checked backend's syntactic capability or has mixed
    real storage kinds. Carries the source-level context (statement/declaration name or a short
    description) that failed, in a closed error family. -/
inductive CapabilityError
  | scatterOrAffineLhs   (context : String)  -- affine assign slots or raw constant scatter slots
  | unsupportedLhsSlot   (context : String)  -- iterAt/iterNext outside a scan
  | unsupportedNonlin    (context : String)  -- non-identity scatter nonlinearities
  /-- A schedule the compiler will not compile FOR ITS DERIVED STORAGE KIND. Its schedule-wide
      producer is in `prepareEvalPlan` (`capabilityPreflight` is per-declaration and per-statement
      and cannot see a schedule-wide derivation). The one
      per-declaration producer is `checkDecl` (reached via `capabilityPreflight`): a complex element
      type, context `"{name}: {spelling} element type"` — unreachable inside `prepareEvalPlan`, whose
      Step 0 `buildDeclEnv` rejects it first as `sourceInvariant (.unsupportedElementType …)`.

      * Step 0b — a MIXED f32/f64 schedule, context `"{name}: mixed f32/f64 storage in one
        schedule"`, naming the first USED name that disagrees with the kind an earlier used name
        established. An undeclared external is a real f32 tensor, so an f64 graph reading one is
        mixed and lands here (every real external of an f64 graph must be declared `tensor f64`).
      Homogeneous f32 schedules are admitted; later compiler phases emit each statement kind's
      binary32 dtype and algebra. -/
  | unsupportedDtype     (context : String)
  | noAdvancingAxis     (context : String)  -- `.scan` declaring an empty advancing-axis list
  /-- A scan-state scatter's affine LHS slot whose coefficient row names MORE THAN ONE source axis
      (`Out[i+j]`), where the single-axis strided forms (`Out[2*i]`, `Out[i+2]`) are admitted.
      Top-level and scan-scratch scatters admit such a row (its extent is the exact reach
      `LHSSlot.outExtent`, from the same corner formula `affineImageBounds` as the range rule).
      State writes cannot use a non-injective placement; the reference sums these collisions. Its own
      constructor rather than a reuse of `scatterOrAffineLhs`, because "a scatter is not supported at
      all" and "this one placement form is not supported" are different facts.
      `desugarStateScatter` rewrites a surface multi-axis state write into scratch plus a commit,
      so the raw state form reaches this refusal through a hand-built schedule. -/
  | multiAxisScatterLhs  (context : String)
  /-- A scatter-shaped LHS (`slotsBecomeScatter` — an affine `Out[2*i]` or diagonal `Out[i, i]`
      write) reached capability preflight as a `Stmt.assign` node rather than a `Stmt.scatter`. The
      source pipeline's `lowerArith` (`DSL/Pipeline/Structural.lean`) UNCONDITIONALLY reclassifies
      every such `.assign` into `Stmt.scatter` before scheduling, so no `tl!{…}` program can produce
      this shape; only a hand-built `ScheduledProgram` handed straight to `prepareEvalPlan` can. It is
      rejected — independent of the destination's dtype — because an unlowered scatter-shaped assign
      has no agreed semantics: the reference reads it as a broadcast while the checked plain-assign
      path reads its repeated/affine axis differently, so the two backends silently diverge (e.g.
      `Out[i, i] := A[i]` with `A = [1, 2]` gives the reference `[[1,2],[1,2]]` and the checked
      backend `[[1,2],[2,0]]`, and NEITHER is the intended diagonal `[[1,0],[0,2]]` the
      properly-lowered `.scatter` produces). The canonical encoding of a diagonal/affine write is
      `Stmt.scatter`; this constructor names an assign node that should have been one. Distinct from
      a WELL-FORMED `.scatter`, which is admitted whatever its destination dtype (a `predicate`
      destination runs the Boolean `(∧, ∃)` algebra, as the reference does). -/
  | unloweredScatterAssign (context : String)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Why `blockReadNotAvailable` rejected a name: it never resolves to a state, a block-local
    scratch producer, or an outer/external tensor at all (`unknownName`); it resolves to a scratch
    name whose one producing statement comes strictly LATER in source order (`forwardReference`);
    or it resolves to the very statement that is itself about to produce it (`selfRead`, the
    `producer == stmtIndex` edge of the same check). Base blocks have no block-local scratch
    by construction, so every base-side `blockReadNotAvailable` is `unknownName`. -/
inductive ReadUnavailableCause
  | unknownName
  | forwardReference
  | selfRead
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Source-scan rejection: what a scan node's base/recurrence lists
    say that cannot be given a checked-scan meaning, discovered AFTER capability preflight and shape
    inference, once concrete axis sizes and lowered affine maps exist. Deliberately a second closed
    family beside `CapabilityError` rather than more constructors on it: a `CapabilityError` is
    decidable from the bare AST (`capabilityPreflight` runs before shape inference and cannot see a
    size), whereas every constructor below needs either an inferred extent, a derived state
    geometry, or a lowered read row. No `unsupportedScan : String` escape hatch, for the same reason
    `CapabilityError` has none.

    Every constructor carries source locators, never rendered strings: the enclosing scan's
    representative name (`scan` — a DIAGNOSTIC label only; state classification never reads it, see
    `analyzeScan`'s doc comment), the offending state or destination name, the offending statement's
    index within its own `base`/`recur` list, and the term/factor or write/dimension index where one
    applies. `isBase` distinguishes the two blocks wherever one constructor genuinely serves both. -/
inductive ScanCompileError
  -- State/base/result pairing.
  | noPersistentState        (scan : String)
  | orphanBaseState          (scan state : String)
  | orphanAdvancingResult    (scan name : String) (stmtIndex : Nat)
  | duplicateStateResult     (scan state : String) (firstStmtIndex secondStmtIndex : Nat)
  | stateResultNotAdvancing  (scan state : String) (stmtIndex : Nat)
  -- "partial" in the sense of "not exactly the declared context": `declared` is how many axes the
  -- result actually advances and `expected` the scan's context width, so this covers advancing too
  -- FEW axes (some context axis left un-advanced) and advancing an axis that is not scan context at
  -- all (too many) alike — both break the canonical all-axis `+1` step geometry the same way.
  | partialAdvancingResult   (scan state : String) (stmtIndex : Nat) (declared expected : Nat)
  | duplicateScratchProducer (scan name : String) (firstStmtIndex secondStmtIndex : Nat)
  -- block dependency order
  | blockReadNotAvailable    (scan : String) (isBase : Bool) (stmtIndex : Nat) (name : String)
                             (cause : ReadUnavailableCause)
  | stateReadInBaseBlock     (scan : String) (stmtIndex : Nat) (state : String)
  -- context axes and per-state geometry
  | duplicateContextAxis     (scan : String) (axisIndex : Nat) (uid : UID)
  | scanAxisZeroExtent       (scan : String) (axisIndex : Nat) (uid : UID)
  | iterNextInBaseBlock      (scan name : String) (stmtIndex : Nat) (uid : UID)
  | iterAtInStepBlock        (scan name : String) (stmtIndex : Nat) (uid : UID)
  | pinnedAxisNotContext     (scan name : String) (stmtIndex : Nat) (uid : UID)
  | contextAxisAsFreeOutput  (scan name : String) (stmtIndex : Nat) (uid : UID)
  | advancingAxisNotInLhs    (scan name : String) (isBase : Bool) (stmtIndex : Nat) (uid : UID)
  | duplicateAxisInLhs       (scan name : String) (isBase : Bool) (stmtIndex : Nat) (uid : UID)
  | scanWriteRowNotAdmitted  (scan name : String) (isBase : Bool) (stmtIndex dim : Nat)
                              (coeffs : Array Int) (bias : Int)
  | contextAxisAsAffineOutput (scan name : String) (isBase : Bool) (stmtIndex : Nat) (uid : UID)
  | inconsistentStateRank    (scan state : String) (isBase : Bool)
                             (stmtIndex expected actual : Nat)
  -- The two below compare one placement against the one that established the state's geometry, so
  -- their locator is the STATE plus the disagreeing axis/dimension and both values, not a single
  -- statement index: a state's placements are its own base statements plus its one result, and the
  -- pair of values names which two disagree. Adding `isBase`/`stmtIndex` here would only identify
  -- the second of the two, which is not more useful than the values themselves.
  | inconsistentAdvancingDim (scan state : String) (uid : UID) (expected actual : Nat)
  | inconsistentStateExtent  (scan state : String) (dim expected actual : Nat)
  -- Base write placement: in range, boundary-touching, pairwise disjoint.
  | baseWriteNotAtBoundary   (scan state : String) (writeIndex : Nat)
  | baseWritePinOutOfRange   (scan state : String) (writeIndex dim : Nat) (lit : Int) (extent : Nat)
  | baseWritesOverlap        (scan state : String) (firstWriteIndex secondWriteIndex : Nat)
  -- Causality, checked against the lowered step-block read rows.
  | stateReadNotCausal       (scan state : String) (stmtIndex termIndex factorIndex : Nat)
  -- a PLAIN (post-scan) statement's read of a scan state: the advancing dimension `dim` is pinned to
  -- a literal outside `[0, extent)`. Unlike the shifted/free reads, which are absent out of range, a
  -- pinned literal on an advancing dimension names a history slot that does not exist. Also raised
  -- for a LATER scan's base/step block reading an earlier scan's state:
  -- `stmtIndex` is then the scan's statement index and `termIndex`/`factorIndex` index
  -- within the offending block assignment (base assignments first, then step).
  | plainStatePinOutOfRange  (state : String) (stmtIndex termIndex factorIndex dim : Nat)
                             (lit : Int) (extent : Nat)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Source-compile rejection: which LHS-slot vs `Nonlin` agreement check a statement fails.
    Discovered at the same compile tier as
    `ScanCompileError` (after preflight admits `.freeNorm` structurally, agreement with the
    statement's own `Nonlin` is a compile-time, not a preflight, concern) — a closed family, no
    `unsupported : String` escape hatch, same discipline as its siblings above. -/
inductive NonlinCompileError
  | noMarkedReductionAxis       (stmtName : String)
  | multipleMarkedReductionAxes (stmtName : String) (firstPos secondPos : Nat)
  | unmarkedReductionAxis       (stmtName : String) (pos : Nat)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- A required signature is missing or incompatible with the scheduled declarations.
    Required names are re-derived by `validateScheduled` from authoritative statements, not trusted
    from cached `sched.extNames`. Each names an external read.
    `dtypeNotAdmitted` fires when a binary64 schedule receives an f32 signature; `dtypeMismatch`
    fires when the supplied dtype disagrees with the source declaration (`predicate` expects
    `bool`; real declarations specify their precision, defaulting to f32). Binary32 schedules use
    the expectation check alone, preserving both expected and actual dtypes in the refusal.
    `definedName` fires when the supplied signature has an entry
    naming a tensor the program DEFINES (any name written by the collected schedule: public
    outputs, private `T#k` clones, collectors, scan scratch) — the prepare-time counterpart of
    the run-time `inputIsDefined` refusals. It is checked FIRST, before the required-input
    checks, and reports the first offender in schedule write order. -/
inductive InputSignatureError
  | missingSignature (name : String)
  | definedName      (name : String)
  | dtypeNotAdmitted (name : String) (dtype : ScalarDType)
  | dtypeMismatch    (name : String) (expected actual : ScalarDType)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Failure of a DECLARATION-AWARE `InputSignature` CONSTRUCTOR (`Signature.lean`'s
    `ofDenseInputsForDecls` and its binary32 sibling `ofDenseInputs32ForDecls`). Distinct from
    `InputSignatureError` above, which is `prepareEvalPlan`'s verdict on an already-built signature:
    this one is about building one at all.

    Two genuinely different malformations, checked in this order:

    * `declaration` — the supplied `decls` list is itself malformed, wrapping `buildDeclEnv`'s own
      `CompileError` (in practice `unsupportedElementType` for a complex declaration, checked
      first, or `duplicateTensorDecl`) unchanged rather than restating it. It is
      FIRST because the declaration environment is the authority every later question is asked of:
      a list that declares one name twice has no single answer to "what precision is this name?",
      so reporting a carrier disagreement derived from a last-wins reading of it would name a
      consequence and hide the cause.
    * `storageKindMismatch` — a named input's CONCRETE CARRIER contradicts the precision its own
      declaration commits it to. `expected` is the CONSTRUCTOR's carrier (`.float64` for
      `ofDenseInputsForDecls`, `.float32` for `ofDenseInputs32ForDecls`), `actual` the declaration's
      (`storageConstraintOfName?`, `DSL/Ast.lean`). It names the input, because "some buffer is the
      wrong precision" is not actionable in a map of them. A `.predicate` declaration constrains
      nothing (a Boolean tensor's declaration names its ALGEBRA, not its precision) and so can never
      raise this from either constructor — which is what lets one Boolean name ride along with
      either real carrier. -/
inductive InputSignatureBuildError
  | declaration         (cause : LeanNCD.CompileError)
  | storageKindMismatch (name : String) (expected actual : LeanNCD.StorageKind)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Failure of `Prepared.lean`'s `checkBindings`: a candidate `requiredInputs` array does not align
    with a plan's `inputSlots` the way a `RequiredBindings` requires. `notAPermutation` covers a
    duplicate slot, an extra slot, or a missing slot alike — every one of those breaks
    `(bindings.map (·.slot)).toList.Perm inputSlots.toList`, so they all surface through this one
    constructor with the two slot lists that failed to match. `duplicateName` is a genuinely
    separate malformation: two different slots bound to the same source name, which slot-`Perm`
    alone cannot catch (two distinct slots can each legitimately appear once in the permutation
    while still sharing a name). Defined here, not in `Prepared.lean`, because `PlanCompileCause`
    (`EvalPlan.lean`) needs it and `Error.lean` sits
    upstream of `Prepared.lean` in the import graph (`Prepared → EvalPlan → Scan → Block →
    Dense → Check → Error`) — `TensorSlot`/`String` are both already available via `Kernel.lean`, so
    no `SlotBinding`-shaped payload is needed here to make that work. -/
inductive BindingsError
  | notAPermutation (expectedSlots observedSlots : Array TensorSlot)
  | duplicateName   (name : String)
  deriving DecidableEq, BEq, Repr, Inhabited

/-! ### Showing the user's tensor, not a generated state-scatter scratch

`desugarStateScatter` introduces real tensors (`<state>__scatter`) that every layer reports under their own name. The program
records them in `scratchOwners`, and `prepareEvalPlan` applies `scratchOwnerName` through these functions once, to whatever it
reports. Each lists EVERY constructor, no wildcard: a new diagnostic must decide whether it can name a scratch. `own` is the
identity on every name the program did not generate, so it is applied to every name field. -/

/-- `context` is free text quoting statement/declaration names (`"{name}: mixed f32/f64 storage in one schedule"`). -/
def CapabilityError.renameScratch (own : String → String) : CapabilityError → CapabilityError
  | .scatterOrAffineLhs c => .scatterOrAffineLhs (renameIdents own c)
  | .unsupportedLhsSlot c => .unsupportedLhsSlot (renameIdents own c)
  | .unsupportedNonlin c => .unsupportedNonlin (renameIdents own c)
  | .unsupportedDtype c => .unsupportedDtype (renameIdents own c)
  | .noAdvancingAxis c => .noAdvancingAxis (renameIdents own c)
  | .multiAxisScatterLhs c => .multiAxisScatterLhs (renameIdents own c)
  | .unloweredScatterAssign c => .unloweredScatterAssign (renameIdents own c)

def ScanCompileError.renameScratch (own : String → String) : ScanCompileError → ScanCompileError
  | .noPersistentState scan => .noPersistentState (own scan)
  | .orphanBaseState scan state => .orphanBaseState (own scan) (own state)
  | .orphanAdvancingResult scan name i => .orphanAdvancingResult (own scan) (own name) i
  | .duplicateStateResult scan state a b => .duplicateStateResult (own scan) (own state) a b
  | .stateResultNotAdvancing scan state i => .stateResultNotAdvancing (own scan) (own state) i
  | .partialAdvancingResult scan state i declared expected =>
      .partialAdvancingResult (own scan) (own state) i declared expected
  | .duplicateScratchProducer scan name a b => .duplicateScratchProducer (own scan) (own name) a b
  | .blockReadNotAvailable scan isBase i name cause => .blockReadNotAvailable (own scan) isBase i (own name) cause
  | .stateReadInBaseBlock scan i state => .stateReadInBaseBlock (own scan) i (own state)
  | .duplicateContextAxis scan i uid => .duplicateContextAxis (own scan) i uid
  | .scanAxisZeroExtent scan i uid => .scanAxisZeroExtent (own scan) i uid
  | .iterNextInBaseBlock scan name i uid => .iterNextInBaseBlock (own scan) (own name) i uid
  | .iterAtInStepBlock scan name i uid => .iterAtInStepBlock (own scan) (own name) i uid
  | .pinnedAxisNotContext scan name i uid => .pinnedAxisNotContext (own scan) (own name) i uid
  | .contextAxisAsFreeOutput scan name i uid => .contextAxisAsFreeOutput (own scan) (own name) i uid
  | .advancingAxisNotInLhs scan name isBase i uid => .advancingAxisNotInLhs (own scan) (own name) isBase i uid
  | .duplicateAxisInLhs scan name isBase i uid => .duplicateAxisInLhs (own scan) (own name) isBase i uid
  | .scanWriteRowNotAdmitted scan name isBase i dim coeffs bias =>
      .scanWriteRowNotAdmitted (own scan) (own name) isBase i dim coeffs bias
  | .contextAxisAsAffineOutput scan name isBase i uid => .contextAxisAsAffineOutput (own scan) (own name) isBase i uid
  | .inconsistentStateRank scan state isBase i expected actual =>
      .inconsistentStateRank (own scan) (own state) isBase i expected actual
  | .inconsistentAdvancingDim scan state uid expected actual =>
      .inconsistentAdvancingDim (own scan) (own state) uid expected actual
  | .inconsistentStateExtent scan state dim expected actual =>
      .inconsistentStateExtent (own scan) (own state) dim expected actual
  | .baseWriteNotAtBoundary scan state i => .baseWriteNotAtBoundary (own scan) (own state) i
  | .baseWritePinOutOfRange scan state i dim lit extent =>
      .baseWritePinOutOfRange (own scan) (own state) i dim lit extent
  | .baseWritesOverlap scan state a b => .baseWritesOverlap (own scan) (own state) a b
  | .stateReadNotCausal scan state i t f => .stateReadNotCausal (own scan) (own state) i t f
  | .plainStatePinOutOfRange state i t f dim lit extent => .plainStatePinOutOfRange (own state) i t f dim lit extent

def NonlinCompileError.renameScratch (own : String → String) : NonlinCompileError → NonlinCompileError
  | .noMarkedReductionAxis stmt => .noMarkedReductionAxis (own stmt)
  | .multipleMarkedReductionAxes stmt a b => .multipleMarkedReductionAxes (own stmt) a b
  | .unmarkedReductionAxis stmt pos => .unmarkedReductionAxis (own stmt) pos

/-- Every name here is one the CALLER supplied a signature for (or failed to), never a generated scratch: shown as given. -/
def InputSignatureError.renameScratch (_own : String → String) : InputSignatureError → InputSignatureError
  | .missingSignature name => .missingSignature name
  | .definedName name => .definedName name
  | .dtypeNotAdmitted name dtype => .dtypeNotAdmitted name dtype
  | .dtypeMismatch name expected actual => .dtypeMismatch name expected actual

def BindingsError.renameScratch (own : String → String) : BindingsError → BindingsError
  | .notAPermutation expected observed => .notAPermutation expected observed
  | .duplicateName name => .duplicateName (own name)

/-- A public prepared plan's name bindings do not describe its own raw positional plan.  This is
    structural slot validation only: raw plans retain no source or publication names. -/
inductive PreparedBindingsError
  | requiredInputs    (cause : BindingsError)
  | materializedSlot  (cause : PlanError)
  | publicationSlots  (expected actual : Array TensorSlot)
  /-- `PlanBindings.privateSlots` names a slot the raw plan never publishes. -/
  | privateSlotUnpublished (slot : TensorSlot)
  deriving DecidableEq, BEq, Repr, Inhabited

/- `PlanCompileCause`/`PlanCompileFailure` belong in `EvalPlan.lean`: `invalidPlan`'s
   payload is `Located StepCause`, which itself depends on `ScanPlanError`
   (`Scan.lean`) — one layer downstream of where this file sits in the import graph (`Error` is
   imported by `Check`, which is upstream of `Dense → Block → Scan → EvalPlan`). So both types
   are defined in the first module downstream of everything they need to reference. -/

/-- Everything `pack` can detect wrong with the concrete tensor `env` supplies once prepared bindings
    itself is already known-good (`PlanBindings.requiredInputs : RequiredBindings`, checked by
    `checkBindings` — a clean, name-unique bijection, onto `RequiredBindings`' OWN stored
    `inputSlots` field; `PreparedPlan.ofParts` then checks that field against the enclosing plan's
    `plan.raw.inputSlots`, so no `PreparedPlan` can disagree with it). Were that coupling ever broken,
    `pack` still fails loud — a `.missingEnvBinding` naming the unmatched
    slot, not a silent wrong-tensor pack. `checkBindings` rejects missing, duplicate and extra
    required slots at construction. Runtime concerns about the caller-supplied `env` are:
    `missingEnvBinding` (a required name absent from
    `env`), `shapeMismatch`/`storageMismatch` (a name resolved, but its tensor doesn't conform to
    the plan's declared signature). -/
inductive InputBindingError
  | invalidPreparedBindings (cause : PreparedBindingsError)
  | missingEnvBinding (name : String)
  | shapeMismatch     (name : String) (slot : TensorSlot) (expected : Array Nat) (actual : List Nat)
  | storageMismatch   (name : String) (slot : TensorSlot) (shape : List Nat) (dataSize : Nat)
  /-- The supplied environment holds a value for a name the plan DEFINES:
      inputs and defined tensors are disjoint, and a supplied value for a written name — a private
      per-writer `T#k` and block-local scan scratch included — cannot shadow the
      plan's own write. `name` is the first such name in the schedule's write order
      (`PlanBindings.definedNames`), the same name the reference evaluator reports as
      `EvalError.inputIsDefined`. Raised by `packBodyOf` and, for a direct call, `unpackBodyOf`
      (as `PlanRunCause.binding`). -/
  | inputIsDefined    (name : String)
  /-- The named INPUT adapter's own carrier does not match the prepared plan's checked storage kind.
      `expected` is the adapter's carrier (`.float64` for `pack`, `.float32` for `pack32`), `actual`
      the plan's. Raised by `packBodyOf` (`Adapter.lean`) ahead of every environment read, before any shape
      or storage work and before any `DenseTensorOf α` is resolved out of the environment, so —
      under ordinary `StorageCarrier` instance resolution — a plan cannot have another carrier's
      buffers packed into its positional store and relabeled as its own. -/
  | storageKindMismatch (expected actual : LeanNCD.StorageKind)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- The runtime counterpart of `PlanCompileCause`: a `PreparedPlan` failed at the named binding
    boundary on the way IN (`pack`), inside the positional worker (`runDensePlan`), or at the
    boundary on the way OUT (`unpack`) — either because the positional RESULT STORE itself is not
    the one the checked plan describes (`resultStore`) or because a materialized binding cannot be
    resolved against it (`materialization`). All payload types derive `Repr`
    (unlike `PlanCompileCause`'s `ShapeError` sibling), so `PlanRunCause` derives `Repr`
    too.

    `materialization` carries a `PlanError` rather than a fourth bespoke type: `unpack` resolves
    `PlanBindings.materializedNames` against the positional result store through the shared
    `PlanBindings.materializedWith` (`Prepared.lean`), whose failure is the same
    `PlanError.slotOutOfRange` every other slot-table lookup in this subsystem raises — and the same
    value `PreparedPlan.materializedSignatures` reports for the identical malformation, which is the
    point of sharing the path.

    `resultStore` is the OUT-boundary sibling of `execution`, and carries the same
    `PositionalInputError` family for the same reason `materialization` reuses `PlanError`: the
    malformation (`storeArityMismatch`) is a positional-store fact with an existing constructor that
    already means exactly this. It is deliberately NOT folded into `execution`: `unpack` is
    callable directly on a store no worker produced (`AdapterTest`'s own fixtures do exactly that),
    so attributing a caller-supplied store's arity to `runDensePlan` would name a boundary that may
    never have run. Through `runPreparedDense` it is unreachable — `runDensePlan` returns a store
    built at exactly `tensorSigs.size`: the store `unpack` accepts is
    pinned to the checked plan rather than to whatever the caller passes. -/
inductive PlanRunCause
  | binding         (cause : InputBindingError)
  | invalidBindings (cause : PreparedBindingsError)
  | execution       (cause : PositionalInputError)
  | resultStore     (cause : PositionalInputError)
  | materialization (cause : PlanError)
  /-- The result adapter's or the prepared runner's own carrier does not match the prepared plan's
      checked storage kind. `expected` is that entry's carrier (`.float64` for `unpack` and
      `runPreparedDense`, `.float32` for `unpack32` and `runPreparedDense32`), `actual` the plan's.
      Two reporters, deliberately distinguishable from each other and from `binding`'s
      `InputBindingError.storageKindMismatch`: `unpackBodyOf` raises it ahead of any environment read,
      before the result store's arity is examined or any name published, and `runPreparedDenseOf`
      raises its own copy FIRST — before `checkPreparedBindings`, `packBodyOf`, and the worker — so
      the composite entry fails at the adapter tier rather than inheriting a nested worker or pack
      diagnostic. -/
  | storageKindMismatch (expected actual : LeanNCD.StorageKind)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Failure type of `runPreparedDense`. `warnings` is always `plan.warnings` (the preparation
    warnings `PreparedPlan` already carried) — never re-derived — so a binding or execution failure
    never silently drops an earlier shape-inference warning. NOT `Repr`: `EvalWarning` has none, so
    `List EvalWarning` blocks a derived `Repr` here exactly as it did for `PlanCompileFailure`. -/
structure PlanRunFailure where
  cause    : PlanRunCause
  warnings : List EvalWarning
  deriving DecidableEq, BEq, Inhabited

end LeanNCD.Eval.Plan
