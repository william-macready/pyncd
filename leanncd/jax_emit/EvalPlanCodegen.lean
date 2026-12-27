import LeanNCD.Eval.Plan.Adapter
import LeanNCD.Eval.Plan.Executable
import LeanNCD.Eval.Plan.Nonlin
import PyLit
import PlanRec

/-!
# Wave C JAX code generation (`docs/superpowers/plans/2026-08-10-jax-full-affine-semantics.md`, Task 2)

The reusable Lean → Python code generator shared by every JAX-bridge driver. Split out of the
original one-file smoke (`EvalPlanSmoke.lean`) so the driver keeps only fixture selection and module
assembly; this module owns the actual lowering. Two explicit modes, never a silent fallback between
them (plan "Two explicit lowerings"):

* `einsumOnly` — the completed smoke path. Recognizes a projection-only contraction and emits a real
  `jnp.einsum` call, rejecting every non-projection read with a closed `JaxCodegenError`.
* `affineReference` — accepts the context-free `f64`/`f32` real sum-product and tropical
  (`TropicalDir.algebra`: max-plus `admittedAlgebraMax`/`admittedAlgebraF32Max`, min-plus
  `admittedAlgebraMin`/`admittedAlgebraF32Min`) assignments, with every present factor an affine
  read (an inline unary read is rendered as a `"unary"` key on the factor record; `einsumOnly` and
  the evidence path still reject it; under a tropical algebra a Boolean-source read is admitted and carries its
  checked cast flag). It precomputes exact per-factor affine lookup tables
  (safe index + validity mask) in Lean using the shared coordinate primitives
  (`Eval.Plan.Coordinates`), and emits static plan DATA that the committed generic runtime
  (`evalplan_affine_runtime.py`) interprets with ordered factor/reduction/term folds. The renderers
  pass the `.booleanReach` render profile (a superset of `.maxPlus`), so a Boolean destination under
  `admittedAlgebraBool`, a Boolean source (under the Boolean algebra, under max-plus or min-plus, and under the
  graph's real sum-product algebra for a `Closed`-shaped node) and, in Boolean-algebra nodes only,
  an Iverson factor (lowered to a static `include` table, `iversonIncludeTable`; real, tropical and Boolean
  nodes alike) are rendered.
  A `realToBool` cast (a
  real source in a Boolean statement) and outer contextual assignments still fail loud with located
  typed errors (`.scatter`/`.pointwise`/`.axiswise`/`.scan` steps have their own records and gates,
  see below). Under the default `.realOnly` profile (`einsumOnly`, the candidate conversions, the
  evidence path, scatter compute) every Boolean destination/source and Iverson factor is still
  refused, and the `.maxPlus` profile admits exactly the tropical statements. No `einsum`/`jnp.sum`/tree
  reduction is used on this path.

Kept out of the default build (registered only in the non-default `JaxEmit` `lean_lib`), no
`LeanNCD` public API touched, no JAX dependency added to this project's toolchain. This module
imports only production `LeanNCD` modules.
-/

namespace JaxBridge

open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan Std

/-! ## 1. Closed JAX-codegen diagnostics -/

/-- Every way the experimental JAX backend refuses an otherwise-checked plan or concrete fixture.
    Closed, with a node/term/factor/row or binding location wherever one is available. -/
inductive JaxCodegenError
  | emptyTerm             (nodeIndex termIndex : Nat)
  | emptyAssign           (nodeIndex : Nat)
  | nonzeroAffineBias     (nodeIndex termIndex factorIndex rowIndex : Nat) (biasVal : Int)
  | nonProjectionRow      (nodeIndex termIndex factorIndex rowIndex : Nat) (row : Array Int)
  -- A REDUCTION position that no factor reads (`Y[i] := V[i + j - j]`, `j` summed): `jnp.einsum`
  -- cannot express a repeated sum over a label on no operand. An uncovered OUTPUT position is not
  -- this error — the emitter broadcasts it (`einsumTermCoverage`, `Executable.lean`).
  | uncoveredPosition     (nodeIndex termIndex position : Nat)
  | rankTooLarge          (nodeIndex termIndex rank : Nat)
  -- Whole-branch review — the term's SOURCE extents disagree with the iteration extents of the
  -- labels it would be emitted with, so the einsum string, though perfectly well-formed, denotes a
  -- different function than the checked assignment: `jnp.einsum` takes each label's extent from the
  -- operand it appears on, while the checked plan takes it from `iterationShape` and zero-pads
  -- every source coordinate outside `sourceShape`. `Y[i] := V[i]` with `sourceShape = #[2]` and
  -- `iterationShape = #[3]` renders `a->a` and returns TWO elements where Dense returns three.
  -- Located at the offending factor's source dimension and the iteration position it projects onto,
  -- carrying both extents (`iterationExtent = none` when the position is outside the iteration
  -- basis). Decided by `LeanNCD.Eval.Plan.einsumTermLabelExtents` — the production validator's OWN
  -- recomputation, called rather than copied, so `validateEinsum` and this emitter cannot disagree
  -- about which candidates have compatible extents.
  | labelExtentMismatch   (nodeIndex termIndex factorIndex sourceDim position sourceExtent : Nat)
                          (iterationExtent : Option Nat)
  | invalidBindings       (cause : PreparedBindingsError)
  | bindingSlotOutOfRange (slot tableSize : Nat)
  | missingFixtureInput   (name : String)
  | fixtureShapeMismatch  (name : String) (slot : TensorSlot)
                          (expected : Array Nat) (actual : List Nat)
  | fixtureStorageMismatch (name : String) (slot : TensorSlot)
                           (shape : List Nat) (dataSize : Nat)
  | labelTableExhausted   (nodeIndex termIndex position : Nat)
  -- The one located rejection for any checked step this JAX backend cannot lower to a supported
  -- kernel: a `.scatter`, `.pointwise`, `.axiswise`, or `.scan` node (Thread 4 / Wave F) has no
  -- affine/einsum lowering here, so routing it yields this error carrying the FIRST such step's
  -- outer-graph index (not a per-term/factor locator — these kinds have no term/factor structure).
  -- Assignment steps never reach it; they route through the existing affine/einsum path unchanged.
  | unsupportedStep       (stepIndex : Nat)
  -- A scatter's static placement table would put a source coordinate OUTSIDE `[0, destShape)`.
  -- Unreachable for a `CheckedScatterPlan` (`checkScatter` rejects it as `scatterWriteOutOfRange`,
  -- and the dense worker fails loud the same way), so this is the codegen's own backstop: the
  -- table is never emitted with an out-of-range entry. Carries the node and both coordinates.
  | scatterPlacementOutOfRange (nodeIndex : Nat) (destCoord sourceCoord : List Int)
  -- The dense worker's own mask handling (`axiswiseIncludeEntries`) refuses an axiswise step's
  -- mask — in practice a leaf whose width is not the step's rank (`predicateWidthMismatch`).
  -- Unreachable for a `CheckedAxiswisePlan` (`checkAxiswise`'s `maskWidthMismatch`), so this is the
  -- codegen's own backstop: the include table is never built from a mask the worker would refuse.
  -- Carries the node and the worker's own refusal.
  | axiswiseIncludeRefused (nodeIndex : Nat) (cause : PositionalInputError)
  -- An axiswise step whose mask reads the enclosing block's context (`maskContextRank ≠ 0`, a scan
  -- step's live coordinate) rendered WITHOUT step contexts (top level or a base block, where the
  -- checker already forces rank 0; reachable only on a hand-built plan): a static table there would
  -- silently freeze the mask at one step. Inside a scan step block the table is stacked instead
  -- (`buildAxiswiseInclude`). Carries the node and the step's `maskContextRank`.
  | axiswiseContextMask   (nodeIndex : Nat) (maskContextRank : Nat)
  -- A `.iverson` predicate factor inside an assignment term that this backend does not lower: the
  -- term is rejected with its node/term/factor location. Under the `.booleanReach` profile an
  -- Iverson factor IS lowered (to a static `include` table, `iversonIncludeTable`) in every
  -- affine-reference node (real, tropical, Boolean), so this error remains for every Iverson factor
  -- under `einsumOnly` and in the candidate conversions (`requireNoIverson`).
  -- A real scatter's affine compute half also admits Iverson factors.
  | iversonFactor         (nodeIndex termIndex factorIndex : Nat)
  -- The affine-reference Iverson lowering (real, tropical, Boolean): the dense worker's own
  -- predicate evaluator (`evalPosBool`) failed at some iteration coordinate while the include table
  -- was being built. Unreachable for a checked plan (`checkAssign` rejects a width-mismatched
  -- predicate), so this is the codegen's own located backstop: a table is never emitted with a
  -- guessed entry (contrast `axiswiseIncluded`, which counts an evaluation error as included).
  | iversonPredicateFailed (nodeIndex termIndex factorIndex : Nat)
  -- Task 4.5 — the located support rejections this backend now makes BEFORE emitting any Python,
  -- building any candidate, or exposing any `ExecutionEvidence`. Each mirrors one
  -- `LeanNCD.Eval.Plan.JaxSupportError` constructor (see `codegenErrorOfSupport` below); the split
  -- into destination/source dtype keeps the destination's slot and the source's original
  -- term/factor locators, which a single shared constructor could not carry at once.
  | unsupportedDestDType   (nodeIndex : Option Nat) (slot : TensorSlot) (dtype : ScalarDType)
  | unsupportedAlgebra     (nodeIndex : Option Nat)
  -- Task 4.5 closure — the assignment is evaluated at a runtime context coordinate
  -- (`AssignPlan.contextShape` non-empty): neither lowering has a kernel parameter for it, so both
  -- would silently emit a context-free kernel (`einsumOnly` contracts the context axis away as an
  -- ordinary label, `affineReference` emits no `context_pos` key at all). Assignment-level, so it
  -- carries the node index and the rejected shape, no term/factor locator.
  | unsupportedContext     (nodeIndex : Option Nat) (contextShape : Array Nat)
  | unsupportedSourceDType (nodeIndex : Option Nat) (termIndex factorIndex : Nat) (dtype : ScalarDType)
  | unaryFactor            (nodeIndex : Option Nat) (termIndex factorIndex : Nat)
  -- The supplied standalone signature table is not even structurally compatible with the same raw
  -- assignment (`checkAssign` re-run under it fails): a caller-supplied table is that entry's
  -- semantic authority, so it is rejected outright rather than consulted for its dtype tags alone.
  | invalidSignatureContext (nodeIndex : Option Nat) (cause : Located PlanError)
  -- The scan support gate (`checkJaxScanSupport`): a scan state whose cells start at an `initValue`
  -- the active profile does not admit (`.zero` always; a `TropicalDir.initValue`, `.negInf` for max-plus
  -- and `.posInf` for min-plus, only under a tropical-admitting profile: `.maxPlus` and its superset
  -- `.booleanReach`, which `lowerScanNode` passes; the default `.realOnly` refuses both), and a scan over other
  -- than exactly one history axis. Both located at the scan's outer step index (the state's index
  -- too for the first).
  | unsupportedScanState   (nodeIndex stateIndex : Nat)
  | unsupportedScanAxes    (nodeIndex : Nat)
  -- The emitter's own backstops for a scan (`lowerScanNode`). A state write's placement would land
  -- OUTSIDE the complete state (unreachable for a `CheckedScanPlan`; the table is never emitted with
  -- such an entry), and a step-block assignment term whose context position is not exactly `#[0]`
  -- (the runtime reads stacked tables as step-major over a leading step axis).
  | scanWriteOutOfRange    (nodeIndex stateIndex : Nat) (coord : List Int)
  -- Two output coordinates of ONE step's write (or of one base write) land on the same flat offset:
  -- the runtime's `.at[idx].set` is unspecified for duplicates (Lean's `commitWrite` is last-wins).
  | scanWriteCollision     (nodeIndex stateIndex flatOffset : Nat)
  | scanContextPos        (nodeIndex termIndex : Nat) (contextPos : Array Nat)
  -- The storage gate (`requireModeStorage`) every einsum entry and every plan-level entry runs
  -- FIRST, before node iteration, prepared-binding validation, and any Python or constants text.
  -- Since F32-JAX it is MODE-aware: `affineReference` renders `.float32` (`orderedReference32`),
  -- `einsumOnly` stays binary64-only (`einsumStorageAdmitted`). Plan-level at plan entries — an
  -- all-input, zero-step `.float32` plan has no node to visit, so only a plan-level gate can refuse
  -- it under `einsumOnly` — and per-assignment at the standalone einsum entries. Carries the kind.
  | unsupportedStorageKind (actual : LeanNCD.StorageKind)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- The two lowerings, chosen by the caller — never a silent fallback. -/
inductive LoweringMode
  | einsumOnly
  | affineReference
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Which storage kinds each lowering renders (slice F32-JAX). `affineReference` renders both: its
    tables are dtype-free and the ordered runtime folds in the input's own precision, measured
    bit-exact against the binary32 left fold (`papers/f32_jax_spike_results.md`, 12/12).
    `einsumOnly` defers to production `einsumStorageAdmitted` (binary64 only — `jnp.einsum` is not
    bit-exact in binary32), the same predicate `validateEinsum` conjoins, so emitter and validator
    cannot disagree. No wildcard arm on the affine side: a later carrier must decide here. -/
def modeAdmitsStorage : LoweringMode → LeanNCD.StorageKind → Bool
  | .einsumOnly, k => einsumStorageAdmitted k
  | .affineReference, .float64 => true
  | .affineReference, .float32 => true

/-- The one shared storage gate every einsum entry and every plan-level entry opens with, now
    MODE-AWARE (slice F32-JAX; it was `requireFloat64Plan`). A plan-level entry passes its plan's
    `storageKind`, so an all-input, zero-step plan — which has no node for a per-node check to
    visit — still meets it; a standalone einsum entry passes its checked assignment's own kind. -/
def requireModeStorage (mode : LoweringMode) (kind : LeanNCD.StorageKind) :
    Except JaxCodegenError Unit :=
  if modeAdmitsStorage mode kind then .ok ()
  else .error (.unsupportedStorageKind kind)

/-- Map the production support gate's located error into this module's own closed diagnostic
    vocabulary. One-to-one; no case is collapsed and no locator is dropped. -/
def codegenErrorOfSupport : JaxSupportError → JaxCodegenError
  | .destinationDType n slot dt      => .unsupportedDestDType n slot dt
  | .unsupportedAlgebra n _          => .unsupportedAlgebra n
  | .contextualAssignment n ctx      => .unsupportedContext n ctx
  | .sourceDType n ti fi dt          => .unsupportedSourceDType n ti fi dt
  | .unaryFactor n ti fi             => .unaryFactor n ti fi
  | .invalidSignatureContext n cause => .invalidSignatureContext n cause
  | .scanNonRealState n si           => .unsupportedScanState n si
  | .scanMultiAxis n                 => .unsupportedScanAxes n

/-- The one shared support gate every semantic entry point in this module runs first: the supplied
    complete table is the assignment's authority (`checkAssign` is re-run under it), then the JAX
    support policy decides. Located at `some nodeIndex`, the caller-chosen outer step index (the
    real one at a plan-level caller); the verdict's locator is never `none` here. -/
def requireJaxSupport (sigs : Array TensorSignature) (nodeIndex : Nat)
    (checked : CheckedAssignPlan) (allowUnary : Bool := false)
    (profile : JaxRenderProfile := .realOnly) : Except JaxCodegenError Unit :=
  match checkJaxAssignSupport sigs (some nodeIndex) checked allowUnary profile with
  | .ok _ => .ok ()
  | .error e => .error (codegenErrorOfSupport e)

/-- The candidate conversions' own Iverson gate, carrying the ORIGINAL all-factor index (never a
    reindexed read-only one) — the same located `iversonFactor` the einsum lowering throws.
    Without it a candidate conversion would silently `filterMap` the predicate factor away and hand
    the shortened table array to a validator, which rejects it (`hasIverson`) but with no location
    at all. -/
def requireNoIverson (nodeIndex : Nat) (a : AssignPlan) : Except JaxCodegenError Unit := do
  for h : ti in [0 : a.terms.size] do
    let t := a.terms[ti]
    for h2 : fi in [0 : t.factors.size] do
      match t.factors[fi] with
      | .iverson _ => throw (.iversonFactor nodeIndex ti fi)
      | .read _ => pure ()

/-! ## 2. Deterministic Python string rendering (shared by both modes) -/

/-- Python tuple literal for a shape, e.g. `#[2, 1]` ↦ `"(2, 1)"`, `#[2]` ↦ `"(2,)"`,
    `#[] ↦ "()"`. -/
def pyShapeTuple (shape : Array Nat) : String :=
  (PyLit.tuple (shape.toList.map fun n => .int (Int.ofNat n))).print

/-- Python list literal of `Nat`s. -/
def pyNatListLit (xs : Array Nat) : String := (PyLit.nats xs).print

/-- Python list literal of `UInt64` bit patterns (`Float.toBits` payloads). -/
def pyUInt64ListLit (xs : Array UInt64) : String :=
  (PyLit.list (xs.toList.map fun x => .int (Int.ofNat x.toNat))).print

/-- A concrete tensor rendered as a Python dict `{"shape": (..), "bits": [..]}` — the
    dtype-preserving canonical form (`Float.toBits`, never a bare float literal). Shared
    expected-bit / input-bit rendering for the affine drivers. -/
def pyTensorEntry (t : DenseTensor) : String :=
  (PyLit.dict [("shape", .tuple (t.shape.map fun n => .int (Int.ofNat n))),
    ("bits", .list (t.data.toList.map fun x => .int (Int.ofNat (Float.toBits x).toNat)))]).print

/-! ## 3. `einsumOnly`: projection-row recognition and subscript construction -/

-- Subscript letters (`einsumLabels`) and the projection-row recognizer (`rowProjectionTarget`) are
-- production (`Tables.lean`): `Executable.lean`'s `validateEinsum` certifies exactly the ranks that
-- alphabet can label and recomputes every operand row with the same recognizer, so the validator
-- and this lowering cannot drift apart.

/-- One factor's derived `einsum` input subscript (one label per source dimension). Fails loud on any
    nonzero bias or non-projection row. Which iteration positions the labels cover is decided once,
    by `einsumTermCoverage`, not here.

    PRIVATE (Task 4.5): an assignment-semantic helper reachable only behind the contextual
    `lowerAssign` gate, so no caller can lower a factor's meaning without first establishing the
    signature context that decides whether the surrounding assignment is supported at all. -/
private def lowerFactor (nodeIndex termIndex factorIndex : Nat) (f : ReadPlan) :
    Except JaxCodegenError (Array Char) := do
  let mut labels : Array Char := #[]
  let mut rowIndex : Nat := 0
  for (row, biasVal) in f.map.coeffs.zip f.map.bias do
    unless biasVal == 0 do
      throw (.nonzeroAffineBias nodeIndex termIndex factorIndex rowIndex biasVal)
    match rowProjectionTarget row with
    | none => throw (.nonProjectionRow nodeIndex termIndex factorIndex rowIndex row)
    | some p =>
        match einsumLabels[p]? with
        | some c => labels := labels.push c
        | none => throw (.labelTableExhausted nodeIndex termIndex p)
    rowIndex := rowIndex + 1
  return labels

/-- How a term whose output positions are not all on an operand reaches its output shape: the
    contraction's result carries only the covered output labels, `reshape` puts a `1` at each uncovered
    output position (in `outputPos` order), and the result is broadcast to `target`, the term's whole
    output projection (`TermPlan.outputProjection`). The reshape is not optional: numpy broadcasting
    aligns TRAILING axes, so without it an uncovered position anywhere but the front silently lands on
    the wrong axis. -/
structure OutputBroadcast where
  reshape : Array Nat
  target  : Array Nat
  deriving Repr

/-- One term's derived `einsum` lowering. `outputSubscript` names only the output positions an operand
    covers; `broadcast` is `some` exactly when `einsumTermCoverage` is `.broadcast`, and absent for every
    complete term (whose rendering is the bare `jnp.einsum`). -/
structure TermLowering where
  factorSubscripts : Array String
  factorSlots      : Array TensorSlot
  outputSubscript  : String
  broadcast        : Option OutputBroadcast := none
  deriving Repr

/-- One term's derived `einsum` lowering. PRIVATE for the same reason as `lowerFactor`. -/
private def lowerTerm (nodeIndex termIndex : Nat) (t : TermPlan) :
    Except JaxCodegenError TermLowering := do
  unless t.factors.size > 0 do throw (.emptyTerm nodeIndex termIndex)
  unless t.iterationShape.size ≤ einsumLabelLimit do
    throw (.rankTooLarge nodeIndex termIndex t.iterationShape.size)
  let mut factorSubs : Array String := #[]
  let mut factorSlots : Array TensorSlot := #[]
  for h : fi in [0 : t.factors.size] do
    match t.factors[fi] with
    | .iverson _ => throw (.iversonFactor nodeIndex termIndex fi)
    | .read f =>
      let labels ← lowerFactor nodeIndex termIndex fi f
      factorSubs := factorSubs.push (String.ofList labels.toList)
      factorSlots := factorSlots.push f.sourceSlot
  let uncoveredOutput ← match einsumTermCoverage t with
    | .uncoveredReduction p => throw (.uncoveredPosition nodeIndex termIndex p)
    | .complete => pure #[]
    | .broadcast ps => pure ps
  let mut outLabels : Array Char := #[]
  for p in t.outputPos do
    unless uncoveredOutput.contains p do
      match einsumLabels[p]? with
      | some c => outLabels := outLabels.push c
      | none => throw (.labelTableExhausted nodeIndex termIndex p)
  let broadcast : Option OutputBroadcast :=
    if uncoveredOutput.isEmpty then none
    else some { reshape := t.outputPos.filterMap (fun p =>
                  if uncoveredOutput.contains p then some 1 else t.iterationShape[p]?)
              , target := t.outputProjection }
  return { factorSubscripts := factorSubs, factorSlots
         , outputSubscript := String.ofList outLabels.toList, broadcast }

/-! ## 4. `einsumOnly`: assignment-node emission, in checked graph order -/

structure NodeLowering where
  nodeIndex       : Nat
  destinationSlot : TensorSlot
  terms           : Array TermLowering
  deriving Repr

/-- One checked assignment's `einsum`-mode lowering, under an explicit complete signature table
    (Task 4.5). `sigs` is this standalone entry's semantic authority: `requireJaxSupport` re-runs
    `checkAssign` under it and applies the JAX support policy before a single subscript is derived,
    so a Boolean destination/source, a tropical algebra, a unary read (this einsum door never opts in
    to one), a contextful assignment, or a structurally incompatible table is rejected here with its located error rather than silently
    rendered. The input is a `CheckedAssignPlan`, not a raw `AssignPlan`: a caller cannot hand this
    function an unchecked assignment at all.

    **Label extents (whole-branch review).** After each term lowers, its source extents must agree
    with the iteration extents of the labels it was emitted with — `einsumTermLabelExtents`, the
    production validator's own recomputation (`Eval/Plan/Executable.lean`), imported rather than
    re-derived. This gate exists because renderability is NOT the standard for a public lowering
    entry: a zero-padded read shorter than its own iteration basis renders a perfectly well-formed
    `a->a`, which `jnp.einsum` then evaluates at the OPERAND's extent and returns a shorter result
    than the checked plan means. `validateEinsum` already refused to certify such a candidate, but
    this function is itself a public entry (and `generateForward`/the plan renderers reach Python
    through it), so returning the program at all would hand a caller a semantically unsupported
    einsum. It runs AFTER `lowerTerm` so every pre-existing located rejection — `.emptyTerm`,
    `.rankTooLarge`, `.uncoveredPosition` (an uncovered REDUCTION position), `.nonzeroAffineBias`,
    `.nonProjectionRow`, `.iversonFactor` — keeps strict priority over it, and so that
    `einsumTermLabelExtents`'
    `noOperand` verdict is unreachable here: it names exactly the factor shapes `lowerTerm` has
    already rejected with a locator of its own (plus a coefficient/source rank disagreement, which
    the support gate's `checkAssign` re-run rules out via `affineRankMismatch`). The affine-reference
    mode is deliberately NOT gated: its tables carry the zero-pad mask explicitly, so it renders the
    mismatch correctly. -/
def lowerAssign (sigs : Array TensorSignature) (nodeIndex : Nat) (checked : CheckedAssignPlan) :
    Except JaxCodegenError NodeLowering := do
  -- Standalone einsum door (slice F32-JAX): once the support policy admits binary32, this is the
  -- ONLY thing keeping a binary32 assignment out of `jnp.einsum` here.
  requireModeStorage .einsumOnly checked.storageKind
  requireJaxSupport sigs nodeIndex checked
  let a := checked.plan
  unless a.terms.size > 0 do throw (.emptyAssign nodeIndex)
  let mut terms : Array TermLowering := #[]
  for h : ti in [0 : a.terms.size] do
    let t := a.terms[ti]
    let tl ← lowerTerm nodeIndex ti t
    match einsumTermLabelExtents t with
    | .mismatch fi d p srcExtent iterExtent =>
        throw (.labelExtentMismatch nodeIndex ti fi d p srcExtent iterExtent)
    | .agree => pure ()
    | .noOperand _ => pure ()  -- unreachable: `lowerTerm` above rejects exactly these factors
    terms := terms.push tl
  return { nodeIndex, destinationSlot := a.destinationSlot, terms }

/-- Every checked node's `einsum`-mode lowering, in graph order. Plan-level: takes NO caller table
    and derives the checked plan's own `raw.tensorSigs` as the authority for every step (Task 4.5,
    spike decision GO B) — there is deliberately no way for a caller to supply a parallel,
    same-shape all-real table here. -/
def lowerPlan (c : CheckedEvalPlan) : Except JaxCodegenError (Array NodeLowering) := do
  -- Plan-level storage gate, before node iteration (einsum: binary64 only).
  requireModeStorage .einsumOnly c.storageKind
  let sigs := c.raw.tensorSigs
  let mut nodes : Array NodeLowering := #[]
  for h : ni in [0 : c.checkedNodes.size] do
    match c.checkedNodes[ni] with
    | .local (.assign a) => nodes := nodes.push (← lowerAssign sigs ni a)
    -- einsum has no scatter form (a scatter is source-driven; `jnp.einsum` is a gather), so a
    -- scatter stays the located `unsupportedStep` here; only `affineReference` renders it.
    | .local (.scatter _) | .scan _ | .local (.pointwise _) | .local (.axiswise _) =>
        throw (.unsupportedStep ni)
  return nodes

/-- PRIVATE (Task 4.5): emits `jnp.einsum` from publicly constructible IR, so it is reachable only
    behind `lowerAssign`'s contextual gate. -/
private def renderTermLine (indent : String) (tl : TermLowering) (varName : String) : String :=
  let subs := String.intercalate "," tl.factorSubscripts.toList
  let sig := pyStrLit (subs ++ "->" ++ tl.outputSubscript)
  let args := String.intercalate ", " (tl.factorSlots.toList.map (fun s => s!"slots[{s}]"))
  let contraction := s!"jnp.einsum({sig}, {args}, optimize=False)"
  match tl.broadcast with
  | none => s!"{indent}{varName} = {contraction}"
  | some b =>
      s!"{indent}{varName} = jnp.broadcast_to({contraction}.reshape({pyShapeTuple b.reshape}), \
{pyShapeTuple b.target})"

/-- PRIVATE (Task 4.5): emits the destination write from publicly constructible IR; same gate. -/
private def renderNodeLines (indent : String) (n : NodeLowering) : Array String :=
  let termVar (ti : Nat) := s!"n{n.nodeIndex}_term{ti}"
  let termLines := n.terms.mapIdx (fun ti tl => renderTermLine indent tl (termVar ti))
  let combine := String.intercalate " + " ((List.range n.terms.size).map termVar)
  termLines.push s!"{indent}slots[{n.destinationSlot}] = {combine}"

/-! ## 5. `einsumOnly`: slot init, shape checks, and output reconstruction -/

private def renderShapeCheckLine (indent : String) (raw : RawEvalPlan) (b : SlotBinding) :
    Except JaxCodegenError String := do
  match raw.tensorSigs[b.slot]? with
  | none => throw (.bindingSlotOutOfRange b.slot raw.tensorSigs.size)
  | some sig =>
      let nm := pyStrLit b.name
      let shape := pyShapeTuple sig.shape
      return s!"{indent}if tuple(inputs[{nm}].shape) != {shape}:\n" ++
        s!"{indent}    raise ValueError(" ++ pyStrLit "input " ++ " + " ++ nm ++ " + " ++
        pyStrLit s!" expected shape {shape}, got " ++ " + str(tuple(inputs[" ++ nm ++ "].shape)))"

private def renderSlotInitLines (indent : String) (raw : RawEvalPlan) (requiredInputs : Array SlotBinding) :
    Except JaxCodegenError (Array String) := do
  let mut lines : Array String := #[]
  for b in requiredInputs do
    let check ← renderShapeCheckLine indent raw b
    lines := lines.push check
    lines := lines.push s!"{indent}slots[{b.slot}] = inputs[{pyStrLit b.name}]"
  return lines

private def renderOutputLines (indent : String) (materializedNames : Array SlotBinding) : Array String :=
  materializedNames.map (fun b => s!"{indent}outputs[{pyStrLit b.name}] = slots[{b.slot}]")

/-- The full `forward(inputs)` function body, generated entirely from `PreparedPlan`. -/
private def generateForwardChecked (plan : PreparedPlan) (checked : CheckedPreparedBindings) :
    Except JaxCodegenError String := do
  let raw := plan.plan.raw
  let nodes ← lowerPlan plan.plan
  let slotInitLines ← renderSlotInitLines "    " raw checked.requiredInputs.bindings
  let nodeLines := nodes.flatMap (renderNodeLines "    ")
  let outputLines := renderOutputLines "    " checked.materializedBindings
  let lines : Array String :=
    #["def forward(inputs):", s!"    slots = [None] * {raw.tensorSigs.size}"]
    ++ slotInitLines ++ nodeLines
    ++ #["    outputs = {}"] ++ outputLines ++ #["    return outputs"]
  return String.intercalate "\n" lines.toList

/-- The full `forward(inputs)` function body, generated entirely from a validated `PreparedPlan`. -/
def generateForward (plan : PreparedPlan) : Except JaxCodegenError String := do
  -- Plan-level storage gate, before prepared-binding validation and before any Python is emitted.
  requireModeStorage .einsumOnly plan.plan.storageKind
  let checked ← match checkPreparedBindings plan with
    | .ok checked => pure checked
    | .error e => throw (.invalidBindings e)
  generateForwardChecked plan checked

/-- Renders the module-level input constants (validated shape + `Float.toBits` payload) the einsum
    smoke's Python consumer reconstructs concrete tensors from. -/
private def renderInputConstantsRaw (raw : RawEvalPlan) (requiredInputs : Array SlotBinding)
    (inputs : HashMap String DenseTensor) : Except JaxCodegenError String := do
  let mut shapeLines : Array String := #[]
  let mut bitsLines : Array String := #[]
  for b in requiredInputs do
    let sig ← match raw.tensorSigs[b.slot]? with
      | some s => pure s
      | none => throw (.bindingSlotOutOfRange b.slot raw.tensorSigs.size)
    let nm := pyStrLit b.name
    shapeLines := shapeLines.push s!"    {nm}: {pyShapeTuple sig.shape},"
    let bits ← match inputs[b.name]? with
      | some t =>
          unless t.shape == sig.shape.toList do
            throw (.fixtureShapeMismatch b.name b.slot sig.shape t.shape)
          unless t.data.size == DenseTensor.sizeOf sig.shape.toList do
            throw (.fixtureStorageMismatch b.name b.slot t.shape t.data.size)
          pure (t.data.map Float.toBits)
      | none => throw (.missingFixtureInput b.name)
    bitsLines := bitsLines.push s!"    {nm}: {pyUInt64ListLit bits},"
  let shapesBlock := "INPUT_SHAPES = {\n" ++ String.intercalate "\n" shapeLines.toList ++ "\n}"
  let bitsBlock := "INPUT_BITS = {\n" ++ String.intercalate "\n" bitsLines.toList ++ "\n}"
  return shapesBlock ++ "\n" ++ bitsBlock

/-- Render smoke inputs only after validating the complete prepared-plan binding sidecar. -/
def renderInputConstants (plan : PreparedPlan) (inputs : HashMap String DenseTensor) :
    Except JaxCodegenError String := do
  -- Plan-level storage gate, before prepared-binding validation and before any constants text.
  -- `INPUT_BITS` is `Float.toBits` — binary64 payloads — so this must never run for an f32 plan;
  -- it is the einsum smoke's constants renderer, so it takes the einsum gate.
  requireModeStorage .einsumOnly plan.plan.storageKind
  let checked ← match checkPreparedBindings plan with
    | .ok checked => pure checked
    | .error e => throw (.invalidBindings e)
  renderInputConstantsRaw plan.plan.raw checked.requiredInputs.bindings inputs

/-- Renders the einsum smoke's independent expected-output constants (Dense-executed result). -/
def renderExpectedOutputConstants (name : String) (t : DenseTensor) : String :=
  let shape := pyShapeTuple t.shape.toArray
  let bits := pyUInt64ListLit (t.data.map Float.toBits)
  s!"EXPECTED_OUTPUT_NAME = {pyStrLit name}\n" ++
  s!"EXPECTED_OUTPUT_SHAPE = {shape}\n" ++
  s!"EXPECTED_OUTPUT_BITS = {bits}"

/-! ## 6. `affineReference`: exact per-factor lookup tables from the shared coordinate primitives -/

/-- One Iverson factor's static include table (`iversonIncludeEntries`, `Tables.lean`, which owns the
    ordering and the evaluator contract). The runtime evaluates no predicate. The evaluator's only
    error (`predicateWidthMismatch`) is unreachable for a checked plan; it throws the located
    `iversonPredicateFailed` rather than emit a guessed entry. -/
def iversonIncludeTable (nodeIndex termIndex factorIndex : Nat) (iterationShape : Array Nat)
    (b : PosBoolExpr) : Except JaxCodegenError (Array Nat) :=
  match iversonIncludeEntries iterationShape b with
  | some out => .ok out
  | none => .error (.iversonPredicateFailed nodeIndex termIndex factorIndex)

/-- The name the Python runtime dispatches an inline unary read on. Total, no wildcard arm. -/
def unaryOpName : UnaryOp → String
  | .log => "log" | .exp => "exp" | .sin => "sin" | .cos => "cos" | .sqrt => "sqrt"
  | .recip => "recip"

/-- The node record's `"algebra"` tag of a tropical direction (`_algebra` dispatches on it). The
    JAX strings live here, not in the production descriptor `TropicalDir`. No wildcard arm. -/
private def tropicalAlgebraTag : TropicalDir → String
  | .max => "max_plus"
  | .min => "min_plus"

/-- The node record's `"semantics"` marker of a tropical direction. No wildcard arm. -/
private def tropicalSemantics : TropicalDir → String
  | .max => "ordered_max_plus_v1"
  | .min => "ordered_min_plus_v1"

/-- The scan record's `state_init` marker of one state. No wildcard arm, so a new `StateInit`
    constructor is a compile error here instead of a silent `"zero"` (`.posInf` is min-plus's). -/
private def stateInitMarker : StateInit → String
  | .zero => "zero"
  | .negInf => "neg_inf"
  | .posInf => "pos_inf"

/-- The semiring an assignment computes in: the one classification of its `algebra` that every record
    key below reads. A tropical direction takes precedence over the Boolean algebra. -/
private inductive Semiring where
  | real
  | tropical (d : TropicalDir)
  | boolean

private def semiringOf (a : AssignPlan) : Semiring :=
  match TropicalDir.ofAlgebra? a.algebra with
  | some d => .tropical d
  | none => if a.algebra == admittedAlgebraBool then .boolean else .real

/-- PRIVATE (Task 4.5): lowers one factor's gather semantics; reachable only behind
    `lowerAffineNode`'s contextual support gate. A unary read adds a trailing `"unary"` key (the
    runtime applies it AFTER the zero-pad mask, as Dense does); a plain read's record is unchanged.
    A tropical node adds the cast metadata; the cast VALUES come from the node's `algebra` key at
    runtime. -/
private def lowerAffineFactor (iterationShape : Array Nat) (f : ReadPlan) (semiring : Semiring) :
    FactorRec :=
  let (idxs, masks) := buildFactorTable iterationShape f
  .read f.sourceSlot idxs masks (f.unary.map unaryOpName)
    (match semiring with
    | .real => none
    | .tropical _ => some (.tropical f.boolToTropical)
    | .boolean => some .boolean)

/-- PRIVATE (Task 4.5): lowers one term's semantics; same gate. An Iverson factor lowers to its static
    include table in every admitted algebra (real sum-product, tropical, Boolean): the runtime folds
    `where(include, factor, reduce_id)`, i.e. guard-false contributions are evaluated and annihilated.
    (The einsum candidate path still refuses Iverson through `requireNoIverson`.) -/
private def lowerAffineTerm (nodeIndex termIndex : Nat) (t : TermPlan) (semiring : Semiring) :
    Except JaxCodegenError TermRec := do
  let mut facs : Array FactorRec := #[]
  for h : fi in [0 : t.factors.size] do
    match t.factors[fi] with
    | .iverson b =>
        let inc ← iversonIncludeTable nodeIndex termIndex fi t.iterationShape b
        facs := facs.push (.iverson inc)
    | .read f => facs := facs.push (lowerAffineFactor t.iterationShape f semiring)
  return { iterationShape := t.iterationShape, outputPos := t.outputPos,
           reductionPos := t.reductionPos, factors := facs }

/-- The compute half of one node record (`"dest"`, `"output_shape"`, `"terms"`, and the semiring
    markers): shared by an assignment node and a scatter node, whose compute half is an `AssignPlan`
    lowered by exactly the same tables. PRIVATE and gate-free: every caller has already applied its
    own support gate (`requireJaxSupport` / `requireJaxScatterSupport`). -/
private def lowerAffineFields (nodeIndex : Nat) (a : AssignPlan) :
    Except JaxCodegenError AssignRec := do
  let semiring := semiringOf a
  let mut terms : Array TermRec := #[]
  for h : ti in [0 : a.terms.size] do
    terms := terms.push (← lowerAffineTerm nodeIndex ti a.terms[ti] semiring)
  return { dest := a.destinationSlot, outputShape := a.outputShape, terms,
           semiring := match semiring with
             | .real => none
             | .tropical d => some (tropicalAlgebraTag d, tropicalSemantics d)
             | .boolean => some ("boolean", "ordered_boolean_v1") }

/-- The scatter counterpart of `requireJaxSupport` (`checkJaxScatterSupport` in `Executable.lean`):
    the scatter checker is re-run under `sigs`, then the one JAX support policy grades the compute
    half. Located at `nodeIndex`. Passes `.booleanReach` (the assignment renderer's profile): real,
    max-plus, min-plus and Boolean destinations, Boolean sources under tropical or real statements; a
    real source into a Boolean DESTINATION is refused as `sourceDType`. -/
def requireJaxScatterSupport (sigs : Array TensorSignature) (nodeIndex : Nat)
    (checked : CheckedScatterPlan) : Except JaxCodegenError Unit :=
  match checkJaxScatterSupport sigs (some nodeIndex) checked .booleanReach with
  | .ok _ => .ok ()
  | .error e => .error (codegenErrorOfSupport e)

/-- A scatter's static placement table (`scatterPlacementIndices`, `Tables.lean`, which owns the
    order and the bounds-before-flatten discipline). An out-of-range placement is unreachable for a
    checked plan (`checkScatter`'s `scatterRangeViolation`); here it throws
    `scatterPlacementOutOfRange` rather than emit an index the runtime would silently clamp or alias.
    Takes the raw `ScatterPlan` so the backstop is testable on a hand-built out-of-range plan. -/
def buildScatterPlacement (nodeIndex : Nat) (s : ScatterPlan) :
    Except JaxCodegenError (Array Nat) :=
  (scatterPlacementIndices s).mapError fun (dc, sc) =>
    .scatterPlacementOutOfRange nodeIndex dc sc

/-- The gate-free scatter record shared by an outer scatter (`lowerScatterNode`) and a scan block's
    scratch scatter (`lowerScanBlockNodes`, which sets `stepContext`, its `"context_pos"` field). The
    placement table is context-free: the placement map's domain is the SOURCE coordinate only. -/
private def lowerScatterRecord (nodeIndex : Nat) (s : ScatterPlan) (stepContext : Bool := false) :
    Except JaxCodegenError NodeRec := do
  let idxs ← buildScatterPlacement nodeIndex s
  return .scatter (← lowerAffineFields nodeIndex s.compute) s.destShape idxs stepContext

/-- One scatter node's static record: `"kind": "scatter"`, the compute half's fields (so the runtime
    evaluates the SOURCE-shaped tensor with the unchanged assignment machinery), `"dest_shape"`, and
    `"dest_flat_index"` — one entry per source coordinate in worker order. No fill or collision
    policy is emitted: like the worker, the runtime starts from the compute half's `reduceId` (its
    algebra's `0_K`: 0, `-inf`, `+inf` or `false`) and folds each write with that `reduceOp`, in
    table order. PRIVATE: reached only through `lowerPlanNodes`, after the support gate. -/
private def lowerScatterNode (sigs : Array TensorSignature) (nodeIndex : Nat)
    (checked : CheckedScatterPlan) : Except JaxCodegenError NodeRec := do
  requireJaxScatterSupport sigs nodeIndex checked
  lowerScatterRecord nodeIndex checked.plan

/-- The name the Python runtime dispatches a pointwise function on. -/
def pointwiseFnName : PointwiseFn → String
  | .relu => "relu" | .sigmoid => "sigmoid" | .tanh => "tanh" | .gelu => "gelu"
  | .leakyrelu => "leakyrelu"

/-- The name the Python runtime dispatches an axiswise function on. -/
def axiswiseFnName : AxiswiseFn → String
  | .softmax => "softmax" | .normalize => "normalize" | .l2normalize => "l2normalize"

/-- An axiswise step's static include table (`axiswiseIncludeEntries`, `Nonlin.lean`, which owns the
    order, the worker-identical predicate and the step-major stacking of a step-aware mask). The
    runtime never sees the mask. A step-aware mask with no step contexts is refused FIRST, as the
    located `axiswiseContextMask`; a refusal by the worker's own mask handling (a width-mismatched
    mask, unreachable for a checked step) throws the located `axiswiseIncludeRefused` instead of an
    unmasked or partial table. Takes the raw step so the backstop is testable on a hand-built plan. -/
def buildAxiswiseInclude (nodeIndex : Nat) (a : RawAxiswisePlan)
    (stepCtxs : Option (List (List Int)) := none) :
    Except JaxCodegenError (Option (Array Nat)) :=
  (axiswiseIncludeEntries a stepCtxs).mapError fun
    | .contextMask rank => .axiswiseContextMask nodeIndex rank
    | .refused e => .axiswiseIncludeRefused nodeIndex e

/-- One pointwise node's static record: `"source"`/`"dest"` slots, the (shape-preserving) `"shape"`,
    and the function name. No support gate: the evidence's own checker (`checkPlan` under the very
    `tensorSigs` this renderer reads) is the only authority — see `lowerPlanNodes`. -/
private def lowerPointwiseNode (p : CheckedPointwisePlan) : NodeRec :=
  .pointwise p.raw.sourceSlot p.raw.destinationSlot p.raw.shape (pointwiseFnName p.raw.fn)

/-- One axiswise node's static record: as pointwise plus `"axis_pos"`, and, for a MASKED step only, the
    `"include"` table (`buildAxiswiseInclude`); an unmasked step omits the key (all included). A
    step-aware mask (`maskContextRank > 0`, only inside a scan step block, `stepCtxs = some _`) adds
    `"mask_context_rank": n` right after `"include"`, and its table is stacked step-major
    (`steps × prod(shape)` entries); the runtime slices row `r` per step and refuses the marker outside
    a step block. A rank-0 record has no marker and is byte-identical to the pre-slice text. -/
private def lowerAxiswiseNode (nodeIndex : Nat) (a : CheckedAxiswisePlan)
    (stepCtxs : Option (List (List Int)) := none) :
    Except JaxCodegenError NodeRec := do
  let inc ← buildAxiswiseInclude nodeIndex a.raw stepCtxs
  return .axiswise a.raw.sourceSlot a.raw.destinationSlot a.raw.shape a.raw.axisPos
    (axiswiseFnName a.raw.fn) inc a.raw.maskContextRank

/-- One assignment node's static data: destination slot, output shape, and every term's precomputed
    tables in checked term-array order. Lowers an Iverson factor to its include table in any algebra
    (via `lowerAffineTerm`); only the einsum candidate path refuses it.

    PRIVATE (Task 4.5), and the single contextual gate of the whole `affineReference` mode: every
    public affine emitter — both plan renderers and the standalone `renderAffineAssign` — reaches a
    node only through here, so `requireJaxSupport` is applied exactly once per node, under the
    table that entry point established (derived for a plan, explicit for a standalone call). It is
    also the only caller that opts in to an inline unary read (`allowUnary := true`). -/
private def lowerAffineNode (sigs : Array TensorSignature) (nodeIndex : Nat)
    (checked : CheckedAssignPlan) : Except JaxCodegenError NodeRec := do
  requireJaxSupport sigs nodeIndex checked (allowUnary := true) (profile := .booleanReach)
  return .assign (← lowerAffineFields nodeIndex checked.plan) false

/-- A scan write's static placement table (`scanWriteIndices`, `Tables.lean`, which owns the order,
    the `commitWrite` composition and the per-slice injectivity rule). An out-of-range placement is
    unreachable for a `CheckedScanPlan` (`checkWrites`' extent and range checks); here it throws
    `scanWriteOutOfRange` (and a repeated offset inside one slice `scanWriteCollision`) rather than
    emit an index the runtime would silently clamp or alias. Takes the raw `StateWriteMap` so the
    backstop is testable on a hand-built out-of-range write. -/
def buildScanWriteIndex (nodeIndex stateIndex : Nat) (stateShape outShape : List Nat)
    (w : StateWriteMap) (ctxs : List (List Int)) : Except JaxCodegenError (Array Nat) :=
  (scanWriteIndices stateShape outShape w ctxs).mapError fun
    | .outOfRange coord => .scanWriteOutOfRange nodeIndex stateIndex coord
    | .collision flat => .scanWriteCollision nodeIndex stateIndex flat

/-- The node records of one scan block, in block-step order. Assignments lower through the SAME
    `lowerAffineFields` path as an outer assignment (gate-free: `checkJaxScanSupport` already ran);
    a STEP block assignment additionally carries `"context_pos": [0]` and must in fact have every
    term bound to the one step axis at iteration position `0`, else the located `scanContextPos`
    (the runtime reads a stacked table as step-major, which holds only for that layout).
    Pointwise/axiswise steps render as at the outer level, except that a STEP block (`stepCtxs = some
    ctxs`, the scan's step contexts in step order; `none` for the base block) hands `ctxs` to an
    axiswise step, so a step-aware mask lowers its stacked include table (`lowerAxiswiseNode`).
    A scratch scatter lowers as the outer scatter record (`lowerScatterRecord`: compute half plus
    its static `dest_flat_index` placement table); in a STEP block its compute half also carries
    `"context_pos": [0]` (the same `ctxField` check as a step assignment). The scatter case is
    admitted only after `checkJaxScanSupport`. -/
private def lowerScanBlockNodes (nodeIndex : Nat) (stepCtxs : Option (List (List Int)))
    (ev : CheckedPlanBlock) : Except JaxCodegenError (Array NodeRec) := do
  -- a STEP block's assignment or scatter compute half: every term at context position `0`.
  let ctxField (a : AssignPlan) : Except JaxCodegenError Bool := do
    if stepCtxs.isNone then return false
    for h : ti in [0 : a.terms.size] do
      unless a.terms[ti].contextPos == #[0] do
        throw (.scanContextPos nodeIndex ti a.terms[ti].contextPos)
    return true
  let mut nodes : Array NodeRec := #[]
  for e in ev.checkedNodes do
    match e with
    | .assign a =>
        nodes := nodes.push (.assign (← lowerAffineFields nodeIndex a.plan) (← ctxField a.plan))
    | .pointwise p => nodes := nodes.push (lowerPointwiseNode p)
    | .axiswise a => nodes := nodes.push (← lowerAxiswiseNode nodeIndex a stepCtxs)
    -- a scratch scatter: the outer scatter record, gated by `checkJaxScanSupport`.
    | .scatter s => nodes := nodes.push (← lowerScatterRecord nodeIndex s.plan (← ctxField s.plan.compute))
  return nodes

private def lowerScanBlock (nodeIndex : Nat) (stepCtxs : Option (List (List Int)))
    (block : RawPlanBlock) (ev : CheckedPlanBlock) :
    Except JaxCodegenError (Block NodeRec) := do
  return { numSlots := block.tensorSigs.size, inputSlots := block.inputs,
           nodes := ← lowerScanBlockNodes nodeIndex stepCtxs ev }

private def lowerScanCapture (c : BlockCapture) : CaptureRec :=
  { inputSlot := c.inputSlot
    source := match c.source with
      | .external o => .external o
      | .state i => .state i }

private def lowerScanWrites (nodeIndex : Nat) (stateShapes : Array (Array Nat))
    (block : RawPlanBlock) (ws : Array StateWriteMap) (ctxs : List (List Int)) :
    Except JaxCodegenError (Array WriteRec) := do
  let mut out : Array WriteRec := #[]
  for w in ws do
    let some outSig := block.tensorSigs[w.outputSlot]?
      | throw (.invalidSignatureContext (some nodeIndex) (.here (.slotOutOfRange w.outputSlot block.tensorSigs.size)))
    let some stShape := stateShapes[w.stateIndex]?
      | throw (.invalidSignatureContext (some nodeIndex) (.here (.slotOutOfRange w.stateIndex stateShapes.size)))
    let idxs ← buildScanWriteIndex nodeIndex w.stateIndex stShape.toList outSig.shape.toList w ctxs
    out := out.push { outputSlot := w.outputSlot, state := w.stateIndex, index := idxs }
  return out

/-- One scan node's static record (the `affineReference` scan lowering). Gated by
    `checkJaxScanSupport` first. Record format, a contract with the Python runtime (one record per
    scan, in the outer `"nodes"` array):

    ```
    {"kind": "scan",
     "dests": [outer destination slot of each state, in states order],
     "state_shapes": [[extent, ...] of each state, from the outer signature table],
     "step_count": T,                       -- product of `stepExtents` = historyExtents[0] - 1
     "base": BLOCK, "base_captures": [CAPTURE, ...], "base_writes": [WRITE, ...],
     "step": BLOCK, "step_captures": [CAPTURE, ...], "step_writes": [WRITE, ...]}
    BLOCK   = {"num_slots": block-local slot count, "input_slots": [block input slots, sorted],
               "nodes": [NODE, ...]}           -- block-local slot numbers throughout
    NODE    = an outer-format node record (assign: "dest"/"output_shape"/"terms"; pointwise;
              axiswise), plus, for a STEP-block assign only, "context_pos": [0], and, for a
              STEP-block axiswise node with a step-aware mask only, "mask_context_rank": n after its
              "include", whose table is then stacked step-major (T × prod(shape) entries)
    CAPTURE = {"input_slot": s, "external": outer slot} | {"input_slot": s, "state": state index}
    WRITE   = {"output_slot": block slot, "state": state index,
               "index": [flat offsets into the complete state, row-major]}
    ```

    Tropical keys (emitted only for tropical content, one `TropicalDir` per node, so the states of
    one scan may mix directions; a real-only scan keeps the record above byte-for-byte):

    ```
    scan record  += "state_init": ["zero" | "neg_inf" | "pos_inf", ...]   -- one marker per state, states order
                    "semantics": "ordered_scan_v1"
    assign NODE  += "algebra": "max_plus" | "min_plus",
                    "semantics": "ordered_max_plus_v1" | "ordered_min_plus_v1"
    FACTOR       += "tag": "read", "bool_to_tropical": True | False, "real_to_bool": False
    ```

    The scan record carries the `state_init` pair exactly when some state's `initValue` is not
    `.zero` (each state's marker is `stateInitMarker`: `"zero"`, `"neg_inf"` or `"pos_inf"`); a node
    record carries `algebra`/`semantics` (`tropicalAlgebraTag`/
    `tropicalSemantics`) exactly when `TropicalDir.ofAlgebra?` knows its assignment's algebra (under
    either storage kind; `TropicalDir.algebra`), and then every one of its factors carries
    `tag`/`bool_to_tropical`/`real_to_bool` (`real_to_bool` is always `False`: not supported).

    Boolean keys (the `.booleanReach` profile; emitted exactly when the assignment's algebra is
    `admittedAlgebraBool`, a Boolean-destination statement over the real carrier; a scan with Boolean
    states needs no `state_init`, zero is the default):

    ```
    assign NODE  += "algebra": "boolean", "semantics": "ordered_boolean_v1"
    read FACTOR  += "tag": "read", "real_to_bool": False         -- no "bool_to_tropical" key
    IVERSON FACTOR = {"tag": "iverson", "include": [0 | 1, ...]}
    ```

    An Iverson factor's `include` table has one entry per coordinate of its term's full
    `iteration_shape` (the iteration basis in positional order — for compiled plans context, then
    output, then reduction positions — `allCoords` order, `1` where the
    predicate holds; `iversonIncludeTable`), so in a step-block term it is stacked step-major exactly
    like that term's `safe_index`/`mask` tables. An Iverson factor in a real or tropical node lowers the same way (the Iverson lift); a real sum-product node reading a Boolean source (`Closed`) is a
    plain real record. The
    runtime (`_run_scan_node`, `_algebra`, `_check_factors` in `evalplan_affine_runtime.py`) validates
    all of it and fails loud: `state_init` requires the `ordered_scan_v1` marker, one entry per state,
    each `"zero"`, `"neg_inf"` or `"pos_inf"` (emitted iff some state's init is not `.zero`); a scan record WITHOUT `state_init` must carry no `semantics` key and
    starts every state at `0`, including when its block nodes are `max_plus` (the gate admits `.zero`
    states under every profile, so such a scan is legal and must run, not be refused).

    Semantics the runtime mirrors (`runDenseScanOf`): states start at `0`, except a `"neg_inf"` state (max-plus's start, `TropicalDir.initValue`)
    at `-inf` and a `"pos_inf"` state (min-plus's) at `+inf` (the identities of the ordered max/min, as `0` is of the real sum); the base block runs once
    (no context) and each base write places its output tensor at `index` (one entry per output
    coordinate, `allCoords` order); then for `r = 0 .. T-1` the step block runs on the PRE-step
    states with step coordinate `r`, and every step write places into the NEXT states at
    `index[r * outSize + j]` (step-major, then output coordinate `j`). A step-block assign term's
    `iteration_shape` has the step axis at position `0` (extent `T`), so every `safe_index`/`mask`
    table of a step-block factor is STACKED, step-major: entry `r * local + j` is the lookup at
    step `r`, local iteration coordinate `j`, `local = prod(iteration_shape[1:])`. Dtype is not
    emitted (the caller supplies it, as for every other node). -/
def lowerScanNode (nodeIndex : Nat) (checked : CheckedScanPlan) : Except JaxCodegenError ScanRec := do
  match checkJaxScanSupport nodeIndex checked (profile := .booleanReach) with
  | .ok _ => pure ()
  | .error e => throw (codegenErrorOfSupport e)
  let raw := checked.raw
  let mut stateShapes : Array (Array Nat) := #[]
  for st in raw.states do
    let some sig := checked.sigs[st.destSlot]?
      | throw (.invalidSignatureContext (some nodeIndex) (.here (.slotOutOfRange st.destSlot checked.sigs.size)))
    stateShapes := stateShapes.push sig.shape
  let stepCtxs := (List.range (mixedRadixDomainSize checked.stepExtents)).map fun r =>
    (mixedRadixUnrank checked.stepExtents r).toList.map Int.ofNat
  let base ← lowerScanBlock nodeIndex none raw.baseBlock checked.checkedBase
  let step ← lowerScanBlock nodeIndex (some stepCtxs) raw.stepBlock checked.checkedStep
  let baseWrites ← lowerScanWrites nodeIndex stateShapes raw.baseBlock raw.baseWrites [[]]
  let stepWrites ← lowerScanWrites nodeIndex stateShapes raw.stepBlock raw.stepWrites stepCtxs
  let nonZeroInit := raw.states.any (fun st => st.initValue != .zero)
  return { dests := raw.states.map (·.destSlot), stateShapes
           stateInit := if nonZeroInit then some (raw.states.map fun st => stateInitMarker st.initValue)
             else none
           stepCount := mixedRadixDomainSize checked.stepExtents
           base, baseCaptures := raw.baseCaptures.map lowerScanCapture, baseWrites
           step, stepCaptures := raw.stepCaptures.map lowerScanCapture, stepWrites }

/-- `lowerScanNode`, printed: the text of one scan node's record. -/
def renderScanNode (nodeIndex : Nat) (checked : CheckedScanPlan) : Except JaxCodegenError String := do
  return (← lowerScanNode nodeIndex checked).encode.print

/-- Every checked node in graph order (`checkedNodes` order is exactly raw-graph order, by
    `checkPlan`'s construction). Supported assignments pass `lowerAffineNode`'s semantic gate; a
    `.scatter` node passes `requireJaxScatterSupport` (its compute half graded by the same policy)
    and renders as a source-driven record (`lowerScatterNode`: compute fields + `dest_shape` + the
    static `dest_flat_index` placement table, ordered mode); a `.pointwise`/`.axiswise` node renders
    as a gate-free record (`lowerPointwiseNode`/`lowerAxiswiseNode`: slots, shape, function name,
    and for a masked axiswise step the static `include` table — the checker that produced the
    evidence already ran under this very `tensorSigs`, so a re-run would add nothing); a `.scan` node
    renders as ONE record (`lowerScanNode`, behind `checkJaxScanSupport`): a scan the gate refuses
    fails with that located error. `einsumOnly`, both candidate conversions and the evidence path
    keep rejecting a scan with `unsupportedStep`. -/
private def lowerPlanNodes (c : CheckedEvalPlan) : Except JaxCodegenError (Block PlanNode) := do
  let sigs := c.raw.tensorSigs
  let mut entries : Array PlanNode := #[]
  for h : ni in [0 : c.checkedNodes.size] do
    match c.checkedNodes[ni] with
    | .local (.assign a) => entries := entries.push (.node (← lowerAffineNode sigs ni a))
    | .local (.scatter s) => entries := entries.push (.node (← lowerScatterNode sigs ni s))
    | .local (.pointwise p) => entries := entries.push (.node (lowerPointwiseNode p))
    | .local (.axiswise a) => entries := entries.push (.node (← lowerAxiswiseNode ni a))
    | .scan sc => entries := entries.push (.scan (← lowerScanNode ni sc))
  return { numSlots := sigs.size, inputSlots := c.raw.inputSlots, nodes := entries }

/-- The checked shape of each plan input, in `inputSlots` order, read from the plan's own signature
    table (`raw.tensorSigs`), the owner of every slot's shape. -/
private def lowerInputShapes (c : CheckedEvalPlan) : Except JaxCodegenError (Array (Array Nat)) :=
  c.raw.inputSlots.mapM fun slot =>
    match c.raw.tensorSigs[slot]? with
    | some sig => pure sig.shape
    | none => throw (.bindingSlotOutOfRange slot c.raw.tensorSigs.size)

/-- Positional `CheckedEvalPlan` static plan data: slot count, ordered input slots, the checked input
    signatures, and every checked node's affine tables. The complete-graph boundary. -/
def lowerAffinePlanPositional (c : CheckedEvalPlan) : Except JaxCodegenError PlanRec := do
  -- Plan-level storage gate, before node iteration. One of the two entries here with no
  -- pre-existing check of its own to race against.
  requireModeStorage .affineReference c.storageKind
  return { block := ← lowerPlanNodes c, storage := c.storageKind,
           inputShapes := ← lowerInputShapes c, bindings := none }

/-- Named `PreparedPlan` static plan data: the positional plan plus its source-name bindings
    (`requiredInputs` in `inputSlots` order, `materializedNames` in schedule order). The
    source/corpus boundary. -/
def lowerAffinePlanNamed (plan : PreparedPlan) : Except JaxCodegenError PlanRec := do
  -- Plan-level storage gate, before prepared-binding validation and before node iteration.
  requireModeStorage .affineReference plan.plan.storageKind
  let checked ← match checkPreparedBindings plan with
    | .ok checked => pure checked
    | .error e => throw (.invalidBindings e)
  let binding (b : SlotBinding) : String × Nat := (b.name, b.slot)
  return { block := ← lowerPlanNodes plan.plan, storage := plan.plan.storageKind,
           inputShapes := ← lowerInputShapes plan.plan
           bindings := some (checked.requiredInputs.bindings.map binding,
             checked.materializedBindings.map binding) }

/-- `lowerAffinePlanPositional`, printed. -/
def renderAffinePlanPositional (c : CheckedEvalPlan) : Except JaxCodegenError String := do
  return (← lowerAffinePlanPositional c).encode.print

/-- `lowerAffinePlanNamed`, printed. -/
def renderAffinePlanNamed (plan : PreparedPlan) : Except JaxCodegenError String := do
  return (← lowerAffinePlanNamed plan).encode.print

/-- Positional single `CheckedAssignPlan` static data (one node, no synthetic graph or source
    names). Its runtime call accepts a positional store and returns one result tensor, directly
    paralleling `runDenseAssign`. The checked-kernel boundary. Uses node index `0` (a single node)
    for any located Iverson or support rejection.

    Standalone, so it takes the complete signature table explicitly (Task 4.5): that table is this
    call's semantic authority, re-established through `checkAssign` and then the support policy by
    `lowerAffineNode`'s gate. -/
def renderAffineAssign (sigs : Array TensorSignature) (c : CheckedAssignPlan) :
    Except JaxCodegenError String := do
  return (← lowerAffineNode sigs 0 c).encode.print

/-- Check, Dense-run, and render one checked-assignment fixture as a `FIXTURES`-list entry. Its
    existing `sigs` argument is now that fixture's explicit semantic authority (Task 4.5): the same
    table checks the assignment and gates its rendering, so a Boolean-source or otherwise
    unsupported fixture fails loud here instead of producing Python. "Unsupported" is the
    `affineReference` policy (`lowerAffineNode` runs `requireJaxSupport` under the `.booleanReach`
    profile): a real source in a Boolean
    statement or a contextual assignment is refused, but a max-plus or min-plus assignment and its
    Boolean-source reads (explicit cast flag), and a Boolean-algebra assignment (Iverson factors
    lowered to include tables, here and in real and tropical nodes) are rendered.
    `{"name", "kind": "assign", "assign", "store", "expected"}`. The one assign-fixture builder
    every `jax_emit` driver needs — shared here, on `EvalPlanCodegen`, so a new driver can call it
    directly instead of re-deriving the same check→run→render sequence. -/
def buildAssignFixture (name : String) (sigs : Array TensorSignature) (a : AssignPlan)
    (store : Array DenseTensor) : IO String := do
  let checked ← match checkAssign sigs a with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"{name} check failed: {repr e}")
  let expected ← match runDenseAssign checked store with
    | .ok d => pure d
    | .error e => throw (IO.userError s!"{name} Dense run failed: {repr e}")
  let storeEntries := String.intercalate ", " (store.toList.map pyTensorEntry)
  let rendered ← match renderAffineAssign sigs checked with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"{name} render failed: {repr e}")
  pure ("{\"name\": " ++ pyStrLit name ++ ", \"kind\": \"assign\", \"assign\": " ++
    rendered ++ ", \"store\": [" ++ storeEntries ++ "], \"expected\": " ++
    pyTensorEntry expected ++ "}")

/-! ## 7. Explicit mode selection -/

/-- Generate the named-plan representation for a source/corpus `PreparedPlan` under an explicit
    mode. `einsumOnly` returns the `forward(inputs)` body (or a closed `JaxCodegenError` rejection);
    `affineReference` returns static plan DATA for the `f64`/`f32` real sum-product, tropical and
    (`.booleanReach`) Boolean-reachability fragment described at the top of this file (plain/unary
    reads, Boolean-source reads, Boolean-destination assignments with Iverson include tables,
    scatters (real, max-plus, min-plus and Boolean-destination compute halves),
    pointwise/axiswise steps and single-axis scans, no outer contextual
    assignment); every unsupported category fails loud with its located `JaxCodegenError`. -/
def generateNamed (mode : LoweringMode) (plan : PreparedPlan) :
    Except JaxCodegenError String := do
  -- Plan-level storage gate, explicitly here as well as on both dispatch targets. Stated rather
  -- than inherited so this named door appears in its own right in the door-guard sweep: a later
  -- mode added to `LoweringMode` cannot reach a renderer without passing it.
  requireModeStorage mode plan.plan.storageKind
  match mode with
  | .einsumOnly       => generateForward plan
  | .affineReference  => renderAffinePlanNamed plan

/-! ## 8. Candidate routing (Thread 5, Tasks 4–5)

Routes each checked assignment through the two existing lowering modes to produce the
`Candidate` types from `LeanNCD.Eval.Plan.Executable`, instead of the raw dict-shaped output
above. Task 4 added the stub signatures; Task 5 fills in the real extraction logic (pulling
tables/operands out of the existing `affineReference`/`einsumOnly` builders above) — see each
function's own doc comment for the two Task 5 signature/scope rulings this reflects.
-/

/-- Convert `affineReference` lowering to `OrderedAffineTableKernelCandidate`: reuse
    `buildFactorTable` (§6, the exact primitive `lowerAffineFactor` already calls) to compute each
    factor's safe-index/validity-mask table, one table array per term (outer), one table per factor
    within that term (inner) — matching `tables`'s documented "one per term, then per factor" shape.

    Standalone conversion, so the complete signature table is explicit and is this call's semantic
    authority (Task 4.5): `requireJaxSupport` re-runs `checkAssign` under `sigs` and applies the
    support policy BEFORE a candidate exists, so an unsupported assignment can never be handed to
    `validateAndConstructKernel` (which would reject it too) or inspected for evidence. The produced
    record itself still stores no signatures — raw candidates are unchanged by this task.
-/
def loweringToAffineTableCandidate (sigs : Array TensorSignature) (nodeIndex : Nat)
    (assign : CheckedAssignPlan) : Except JaxCodegenError OrderedAffineTableKernelCandidate := do
  requireJaxSupport sigs nodeIndex assign
  requireNoIverson nodeIndex assign.plan
  let tables := assign.plan.terms.map (fun term =>
    term.factors.filterMap (fun f => match f with
      | .read r =>
          let (safeIndex, validMask) := buildFactorTable term.iterationShape r
          some ({ source := r.sourceSlot, safeIndex, validMask } : AffineTableReadCandidate)
      | .iverson _ => none))
  return { semanticAssignment := assign, tables }

/-- Convert `einsumOnly` lowering to `EinsumExperimentKernelCandidate`, reusing
    `rowProjectionTarget` (§3) to recognize each factor's pure-projection rows the same way
    `lowerFactor` does.

    Ruling (Thread 5 Task 5, conflict 2 — see the plan/brief pre-flight analysis):
    `EinsumExperimentKernelCandidate` has one flat `operands`/`outputAxes` pair with no per-term
    dimension, so it can only faithfully represent a SINGLE-TERM `AssignPlan` — the existing
    `einsumOnly` mode already sums multiple per-term `jnp.einsum` calls for a multi-term assign
    (`NodeLowering`/`renderNodeLines` above), which this flat candidate shape cannot express. This
    function therefore lowers only `assign.plan.terms[0]?`; `Executable.validateEinsum` separately
    and independently rejects any candidate whose semantic source has other than exactly one term,
    so a multi-term assign accidentally routed through this function still cannot pass validation.
    `lowerCheckPlanToCandidate` below does NOT call this function — it routes every supported
    assignment through `loweringToAffineTableCandidate` only. This lowering is real and available,
    just not yet wired into the plan-level path.

    Total (not `Except`-wrapped, unlike `lowerFactor`), so it cannot reject a non-projection row or
    nonzero bias the way `lowerFactor` does: `rowProjectionTarget` already returns `none` for such a
    row (any nonzero bias is not itself detected here, matching `rowProjectionTarget`'s own
    contract — only the coefficient row is inspected), and `Array.filterMap` silently drops it from
    that factor's axis list rather than failing. The empty-term case (an assign with no terms, which
    `checkAssign` never actually admits — `einsumOnly`'s own `emptyAssign`/`emptyTerm` reject it —
    but this function is total over the type, so it still needs a defined answer) returns empty
    `operands`/`outputAxes`.
-/
def loweringToEinsumCandidate (sigs : Array TensorSignature) (nodeIndex : Nat)
    (assign : CheckedAssignPlan) : Except JaxCodegenError EinsumExperimentKernelCandidate := do
  requireModeStorage .einsumOnly assign.storageKind
  requireJaxSupport sigs nodeIndex assign
  requireNoIverson nodeIndex assign.plan
  match assign.plan.terms[0]? with
  | none =>
      return { semanticAssignment := assign, destination := assign.plan.destinationSlot
             , operands := #[], outputAxes := #[] }
  | some term =>
      let operands := term.factors.filterMap (fun f => match f with
        | .read r => some (#[r.sourceSlot] ++ r.map.coeffs.filterMap rowProjectionTarget)
        | .iverson _ => none)
      return { semanticAssignment := assign, destination := assign.plan.destinationSlot
             , operands, outputAxes := term.outputPos }

/-- Lower a checked plan to an executable candidate.

    Ruling (Thread 5 Task 5, conflict 1 — see the plan/brief pre-flight analysis): parameter is
    `PreparedPlan`, not the stub's original bare `CheckedEvalPlan` — `JaxExecutableCandidate.source`
    (Task 3) is a `PreparedPlan`, which carries `bindings`/`warnings` that cannot be derived from a
    bare `CheckedEvalPlan`. There were zero existing callers of this function at the time of the
    signature fix (verified by grep), so the change is safe and contained.

    Routes each `.assign` step through `loweringToAffineTableCandidate` only (reference evidence) —
    matching the "Routes each assignment through affineReference (reference evidence)" doc comment
    already on this function from Task 4; `loweringToEinsumCandidate` is deliberately not called
    here (see its own doc comment for why). Iterates `plan.plan.checkedNodes` (each a
    `CheckedPlanStepEvidence`) in checked-node order, which is exactly raw-graph order by
    `CheckedEvalPlan`'s own construction invariant. A `.scatter`/`.pointwise`/`.axiswise`/`.scan`
    step has no
    supported JAX kernel lowering here, so it is rejected with the one located `unsupportedStep`
    error carrying that step's outer-graph index (the FIRST such step, since the loop throws on
    reaching it) — which is why the error type is now `JaxCodegenError`, not the bare `String` the
    stub returned. A well-formed assignment whose affine-table candidate somehow fails validation
    after passing the support gate surfaces the same located error for that step index rather than
    being silently dropped.
-/
def lowerCheckPlanToCandidate (plan : PreparedPlan) :
    Except JaxCodegenError JaxExecutableCandidate := do
  -- Plan-level storage gate, before prepared-binding validation and before node iteration. This is
  -- the zero-step case's load-bearing door on this side: with no steps, the loop below is vacuous
  -- and `aggregateEvidenceList kind #[]` is that kind's reference claim. This routes through
  -- `affineReference` only, so it takes that mode's gate.
  requireModeStorage .affineReference plan.plan.storageKind
  match checkPreparedBindings plan with
  | .error e => throw (.invalidBindings e)
  | .ok _ => pure ()
  let sigs := plan.plan.raw.tensorSigs
  let mut steps : Array SomeJaxKernel := #[]
  for h : ni in [0 : plan.plan.checkedNodes.size] do
    match plan.plan.checkedNodes[ni] with
    | .local (.assign a) =>
        let candidate ← loweringToAffineTableCandidate sigs ni a
        match validateAndConstructKernel sigs (.affineTable candidate) with
        | .ok k => steps := steps.push k
        | .error (.unsupported e) => throw (codegenErrorOfSupport e)
        | .error .invalidCandidate => throw (.unsupportedStep ni)
    -- A scatter stays refused HERE (the evidence path): there is no `JaxKernelCandidate` shape a
    -- placement map fits into, so handing this loop `s.compute` — the one thing here that IS a
    -- checked assignment — would build a kernel for the source-shaped compute result and stamp it
    -- with this step's index. The RENDERING path (`lowerPlanNodes`) does admit a scatter;
    -- it carries no `ExecutionEvidence`.
    | .local (.scatter _) | .scan _ | .local (.pointwise _) | .local (.axiswise _) =>
        throw (.unsupportedStep ni)
  return { source := plan, steps
         , evidence := aggregateEvidenceList plan.plan.storageKind (steps.map (·.evidence))
         , aggregated := rfl }

end JaxBridge
