import LeanNCD.Eval.Plan.Adapter
import LeanNCD.Eval.Plan.Executable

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

Kept out of the default build (registered only in the non-default `JaxExperiment` `lean_lib`), no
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
  -- The dense worker's own mask handling (`axiswiseIncludedPredicate`) refuses an axiswise step's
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
  | unsupportedDestDType   (nodeIndex : Nat) (slot : TensorSlot) (dtype : ScalarDType)
  | unsupportedAlgebra     (nodeIndex : Nat)
  -- Task 4.5 closure — the assignment is evaluated at a runtime context coordinate
  -- (`AssignPlan.contextShape` non-empty): neither lowering has a kernel parameter for it, so both
  -- would silently emit a context-free kernel (`einsumOnly` contracts the context axis away as an
  -- ordinary label, `affineReference` emits no `context_pos` key at all). Assignment-level, so it
  -- carries the node index and the rejected shape, no term/factor locator.
  | unsupportedContext     (nodeIndex : Nat) (contextShape : Array Nat)
  | unsupportedSourceDType (nodeIndex termIndex factorIndex : Nat) (dtype : ScalarDType)
  | unaryFactor            (nodeIndex termIndex factorIndex : Nat)
  -- The supplied standalone signature table is not even structurally compatible with the same raw
  -- assignment (`checkAssign` re-run under it fails): a caller-supplied table is that entry's
  -- semantic authority, so it is rejected outright rather than consulted for its dtype tags alone.
  | invalidSignatureContext (nodeIndex : Nat) (cause : PlanError)
  -- The scan support gate (`checkJaxScanSupport`): a scan state whose cells start at an `initValue`
  -- the active profile does not admit (`.zero` always; a `TropicalDir.initValue`, `.negInf` for max-plus
  -- and `.posInf` for min-plus, only under a tropical-admitting profile: `.maxPlus` and its superset
  -- `.booleanReach`, which `renderScanNode` passes; the default `.realOnly` refuses both), and a scan over other
  -- than exactly one history axis. Both located at the scan's outer step index (the state's index
  -- too for the first).
  | unsupportedScanState   (nodeIndex stateIndex : Nat)
  | unsupportedScanAxes    (nodeIndex : Nat)
  -- The emitter's own backstops for a scan (`renderScanNode`). A state write's placement would land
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
    support policy decides. Located at `nodeIndex` — the real outer step index at a plan-level
    caller, `0` at a standalone one. -/
def requireJaxSupport (sigs : Array TensorSignature) (nodeIndex : Nat)
    (checked : CheckedAssignPlan) (allowUnary : Bool := false)
    (profile : JaxRenderProfile := .realOnly) : Except JaxCodegenError Unit :=
  match checkJaxAssignSupport sigs nodeIndex checked allowUnary profile with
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

/-- Python double-quoted string-literal quoting for source identifiers. -/
def pyStrLit (s : String) : String :=
  let escapeChar : Char → String
    | '\\' => "\\\\"
    | '"'  => "\\\""
    | '\n' => "\\n"
    | '\t' => "\\t"
    | '\r' => "\\r"
    | c    => String.singleton c
  "\"" ++ String.join (s.toList.map escapeChar) ++ "\""

/-- Python tuple literal for a shape, e.g. `#[2, 1]` ↦ `"(2, 1)"`, `#[2]` ↦ `"(2,)"`,
    `#[] ↦ "()"`. The trailing comma on the singleton case is required Python tuple syntax. -/
def pyShapeTuple (shape : Array Nat) : String :=
  match shape.size with
  | 0 => "()"
  | 1 => s!"({shape[0]!},)"
  | _ => "(" ++ String.intercalate ", " (shape.toList.map toString) ++ ")"

/-- Python list literal of `UInt64` bit patterns (`Float.toBits` payloads). -/
def pyUInt64ListLit (xs : Array UInt64) : String :=
  "[" ++ String.intercalate ", " (xs.toList.map toString) ++ "]"

/-- Python list literal of `Nat`s. -/
def pyNatListLit (xs : Array Nat) : String :=
  "[" ++ String.intercalate ", " (xs.toList.map toString) ++ "]"

/-- Python list literal of `Int`s (`toString` renders a leading `-`, valid Python). -/
def pyIntListLit (xs : Array Int) : String :=
  "[" ++ String.intercalate ", " (xs.toList.map toString) ++ "]"

/-- Python list literal of booleans (`True`/`False`). -/
def pyBoolListLit (xs : Array Bool) : String :=
  "[" ++ String.intercalate ", " (xs.toList.map (fun b => if b then "True" else "False")) ++ "]"

/-- A concrete tensor rendered as a Python dict `{"shape": (..), "bits": [..]}` — the
    dtype-preserving canonical form (`Float.toBits`, never a bare float literal). Shared
    expected-bit / input-bit rendering for the affine drivers. -/
def pyTensorEntry (t : DenseTensor) : String :=
  "{\"shape\": " ++ pyShapeTuple t.shape.toArray ++
  ", \"bits\": " ++ pyUInt64ListLit (t.data.map Float.toBits) ++ "}"

/-! ## 3. `einsumOnly`: projection-row recognition and subscript construction -/

/-- Subscript letters are assigned to iteration-basis positions `0, 1, …` in order, one term at a
    time (each term restarts from `a`). -/
def labelTable : Array Char := "abcdefghijklmnopqrstuvwxyz".toList.toArray

-- Drift guard: `Executable.lean`'s `validateEinsum` certifies exactly the ranks this table can
-- label, using its own mirrored `einsumLabelLimit` (it cannot import this experimental module —
-- `experiments/jax_bridge` depends on `LeanNCD`, never the reverse). If this table ever grows or
-- shrinks, the two must be changed together or the validator would start certifying a rank
-- `lowerTerm` rejects (or rejecting one it renders).
#guard labelTable.size == einsumLabelLimit

/-- Whether one `AffineMap` row is a pure single-`1` projection, and onto which position. `none`
    covers every non-projection shape at once. -/
def rowProjectionTarget (row : Array Int) : Option Nat :=
  let nonzero := (List.range row.size).zip row.toList |>.filter (fun (_, c) => c != 0)
  match nonzero with
  | [(p, 1)] => some p
  | _ => none

/-- One factor's derived `einsum` input subscript (one label per source dimension) and the set of
    iteration-basis positions it covers. Fails loud on any nonzero bias or non-projection row.

    PRIVATE (Task 4.5): an assignment-semantic helper reachable only behind the contextual
    `lowerAssign` gate, so no caller can lower a factor's meaning without first establishing the
    signature context that decides whether the surrounding assignment is supported at all. -/
private def lowerFactor (nodeIndex termIndex factorIndex : Nat) (f : ReadPlan) :
    Except JaxCodegenError (Array Char × Array Nat) := do
  let mut labels : Array Char := #[]
  let mut covered : Array Nat := #[]
  let mut rowIndex : Nat := 0
  for (row, biasVal) in f.map.coeffs.zip f.map.bias do
    unless biasVal == 0 do
      throw (.nonzeroAffineBias nodeIndex termIndex factorIndex rowIndex biasVal)
    match rowProjectionTarget row with
    | none => throw (.nonProjectionRow nodeIndex termIndex factorIndex rowIndex row)
    | some p =>
        match labelTable[p]? with
        | some c =>
            labels := labels.push c
            covered := covered.push p
        | none => throw (.labelTableExhausted nodeIndex termIndex p)
    rowIndex := rowIndex + 1
  return (labels, covered)

/-- One term's derived `einsum` lowering. -/
structure TermLowering where
  factorSubscripts : Array String
  factorSlots      : Array TensorSlot
  outputSubscript  : String
  deriving Repr

/-- One term's derived `einsum` lowering. PRIVATE for the same reason as `lowerFactor`. -/
private def lowerTerm (nodeIndex termIndex : Nat) (t : TermPlan) :
    Except JaxCodegenError TermLowering := do
  unless t.factors.size > 0 do throw (.emptyTerm nodeIndex termIndex)
  unless t.iterationShape.size ≤ labelTable.size do
    throw (.rankTooLarge nodeIndex termIndex t.iterationShape.size)
  let mut factorSubs : Array String := #[]
  let mut factorSlots : Array TensorSlot := #[]
  let mut coveredAll : Array Bool := Array.replicate t.iterationShape.size false
  for h : fi in [0 : t.factors.size] do
    match t.factors[fi] with
    | .iverson _ => throw (.iversonFactor nodeIndex termIndex fi)
    | .read f =>
      let (labels, covered) ← lowerFactor nodeIndex termIndex fi f
      factorSubs := factorSubs.push (String.ofList labels.toList)
      factorSlots := factorSlots.push f.sourceSlot
      for p in covered do
        coveredAll := coveredAll.set! p true
  for h : p in [0 : coveredAll.size] do
    unless coveredAll[p] do throw (.uncoveredPosition nodeIndex termIndex p)
  let mut outLabels : Array Char := #[]
  for p in t.outputPos do
    match labelTable[p]? with
    | some c => outLabels := outLabels.push c
    | none => throw (.labelTableExhausted nodeIndex termIndex p)
  return { factorSubscripts := factorSubs, factorSlots
         , outputSubscript := String.ofList outLabels.toList }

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
    `.rankTooLarge`, `.uncoveredPosition`, `.nonzeroAffineBias`, `.nonProjectionRow`,
    `.iversonFactor` — keeps strict priority over it, and so that `einsumTermLabelExtents`'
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
    | .assign a => nodes := nodes.push (← lowerAssign sigs ni a)
    -- einsum has no scatter form (a scatter is source-driven; `jnp.einsum` is a gather), so a
    -- scatter stays the located `unsupportedStep` here; only `affineReference` renders it.
    | .scatter _ | .scan _ | .pointwise _ | .axiswise _ => throw (.unsupportedStep ni)
  return nodes

/-- PRIVATE (Task 4.5): emits `jnp.einsum` from publicly constructible IR, so it is reachable only
    behind `lowerAssign`'s contextual gate. -/
private def renderTermLine (indent : String) (tl : TermLowering) (varName : String) : String :=
  let subs := String.intercalate "," tl.factorSubscripts.toList
  let sig := pyStrLit (subs ++ "->" ++ tl.outputSubscript)
  let args := String.intercalate ", " (tl.factorSlots.toList.map (fun s => s!"slots[{s}]"))
  s!"{indent}{varName} = jnp.einsum({sig}, {args}, optimize=False)"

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

/-- Manual renderer for `PlanCompileCause` (the type has no `Repr`/`ToString` of its own). -/
def renderCompileCause : PlanCompileCause → String
  | .inputSignature c => s!"inputSignature: {repr c}"
  | .capability c     => s!"capability: {repr c}"
  | .shape c          => s!"shape: {c}"
  | .scan c           => s!"scan: {repr c}"
  | .invalidPlan c    => s!"invalidPlan: {repr c}"
  | .bindings c       => s!"bindings: {repr c}"
  | .nonlin c         => s!"nonlin: {repr c}"
  | .sourceInvariant c => s!"sourceInvariant: {repr c}"

/-! ## 6. `affineReference`: exact per-factor lookup tables from the shared coordinate primitives -/

/-- For one factor and its term's iteration basis, enumerate the basis in Dense row-major order
    (`allCoords`) and precompute, per iteration coordinate:

    * a safe in-range flat source index (`flatIndex`) when EVERY source dimension is in range
      (`inBoundsPerDim`), or the placeholder `0` otherwise; and
    * a parallel validity mask, `true` exactly when the entry is in range.

    Composes only the shared coordinate primitives, byte-for-byte the pullback
    `Dense.gatherFactorWith` computes — the per-dimension bounds test happens BEFORE flattening, so
    a distinct invalid coordinate can never alias a valid flat address (proposal §8.3). The runtime
    gathers only through safe indices and re-zeros via the mask, so it never depends on JAX's own
    out-of-bounds gather (which may clamp rather than zero-pad). -/
def buildFactorTable (iterationShape : Array Nat) (f : ReadPlan) : Array Nat × Array Bool :=
  (allCoords iterationShape.toList).foldl
    (fun (acc : Array Nat × Array Bool) iter =>
      let (idxs, masks) := acc
      let src := applyAffine f.map iter
      let shape := f.sourceShape.toList
      if inBoundsPerDim shape src then
        (idxs.push (flatIndex shape (src.map Int.toNat)), masks.push true)
      else
        (idxs.push 0, masks.push false))
    (#[], #[])

/-- One Iverson factor's static include table: for every coordinate of its term's FULL iteration basis
    (`allCoords` over `iterationShape`, in the term's own positional order — for a compiled plan the
    compiler builds that basis as context, then output, then reduction positions, but
    `positionsPartition` lets a hand-built raw plan use any permutation; exactly the order and length
    of every sibling `buildFactorTable` table, so a step block's table is stacked step-major like
    theirs), `1` where the predicate holds and `0` where it does not, decided by the
    dense worker's own evaluator (`evalPosBool`, the very call `Dense`'s Iverson arm makes). The
    runtime evaluates no predicate. The evaluator's only error (`predicateWidthMismatch`) is
    unreachable for a checked plan; it throws the located `iversonPredicateFailed` rather than emit
    a guessed entry. -/
def iversonIncludeTable (nodeIndex termIndex factorIndex : Nat) (iterationShape : Array Nat)
    (b : PosBoolExpr) : Except JaxCodegenError (Array Nat) := do
  let mut out : Array Nat := #[]
  for iter in allCoords iterationShape.toList do
    match evalPosBool iter b with
    | .ok true => out := out.push 1
    | .ok false => out := out.push 0
    | .error _ => throw (.iversonPredicateFailed nodeIndex termIndex factorIndex)
  return out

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

/-- PRIVATE (Task 4.5): emits one factor's gather semantics; reachable only behind
    `renderAffineNode`'s contextual support gate. A unary read adds a trailing `"unary"` key (the
    runtime applies it AFTER the zero-pad mask, as Dense does); a plain read's record is unchanged.
    `tropical` (a `TropicalDir` node) adds the cast metadata; the cast VALUES come from the node's
    `algebra` key at runtime. -/
private def renderAffineFactor (iterationShape : Array Nat) (f : ReadPlan)
    (tropical : Bool := false) (boolean : Bool := false) : String :=
  let (idxs, masks) := buildFactorTable iterationShape f
  let unaryStr := match f.unary with
    | none => ""
    | some op => ", \"unary\": " ++ pyStrLit (unaryOpName op)
  "{\"source_slot\": " ++ toString f.sourceSlot ++
  ", \"safe_index\": " ++ pyNatListLit idxs ++
  ", \"mask\": " ++ pyBoolListLit masks ++ unaryStr ++
  (if tropical then ", \"tag\": \"read\", \"bool_to_tropical\": " ++
    (if f.boolToTropical then "True" else "False") ++
    ", \"real_to_bool\": False"
  else if boolean then ", \"tag\": \"read\", \"real_to_bool\": False" else "") ++ "}"

/-- PRIVATE (Task 4.5): emits one term's semantics; same gate. An Iverson factor lowers to its static
    include table in every admitted algebra (real sum-product, tropical, Boolean): the runtime folds
    `where(include, factor, reduce_id)`, i.e. guard-false contributions are evaluated and annihilated.
    (The einsum candidate path still refuses Iverson through `requireNoIverson`.) -/
private def renderAffineTerm (nodeIndex termIndex : Nat) (t : TermPlan) (tropical : Bool := false)
    (boolean : Bool := false) : Except JaxCodegenError String := do
  let mut facStrs : Array String := #[]
  for h : fi in [0 : t.factors.size] do
    match t.factors[fi] with
    | .iverson b =>
        let inc ← iversonIncludeTable nodeIndex termIndex fi t.iterationShape b
        facStrs := facStrs.push ("{\"tag\": \"iverson\", \"include\": " ++ pyNatListLit inc ++ "}")
    | .read f => facStrs := facStrs.push (renderAffineFactor t.iterationShape f tropical boolean)
  let facs := String.intercalate ", " facStrs.toList
  return "{\"iteration_shape\": " ++ pyNatListLit t.iterationShape ++
    ", \"output_pos\": " ++ pyNatListLit t.outputPos ++
    ", \"reduction_pos\": " ++ pyNatListLit t.reductionPos ++
    ", \"factors\": [" ++ facs ++ "]}"

/-- The compute-half fields of one node record (`"dest"`, `"output_shape"`, `"terms"`), without the
    braces: shared by an assignment node and a scatter node, whose compute half is an `AssignPlan`
    rendered by exactly the same tables. PRIVATE and gate-free: every caller has already applied its
    own support gate (`requireJaxSupport` / `requireJaxScatterSupport`). -/
private def renderAffineFields (nodeIndex : Nat) (a : AssignPlan) : Except JaxCodegenError String := do
  let tropical := TropicalDir.ofAlgebra? a.algebra
  let boolean := a.algebra == admittedAlgebraBool
  let mut termStrs : Array String := #[]
  for h : ti in [0 : a.terms.size] do
    termStrs := termStrs.push (← renderAffineTerm nodeIndex ti a.terms[ti] tropical.isSome boolean)
  let terms := String.intercalate ", " termStrs.toList
  return "\"dest\": " ++ toString a.destinationSlot ++
    ", \"output_shape\": " ++ pyNatListLit a.outputShape ++
    ", \"terms\": [" ++ terms ++ "]" ++
    (match tropical with
    | some d => ", \"algebra\": " ++ pyStrLit (tropicalAlgebraTag d) ++
        ", \"semantics\": " ++ pyStrLit (tropicalSemantics d)
    | none =>
      if boolean then ", \"algebra\": \"boolean\", \"semantics\": \"ordered_boolean_v1\"" else "")

/-- The scatter counterpart of `requireJaxSupport` (`checkJaxScatterSupport` in `Executable.lean`):
    the scatter checker is re-run under `sigs`, then the one JAX support policy grades the compute
    half. Located at `nodeIndex`. Passes `.booleanReach` (the assignment renderer's profile): real,
    max-plus, min-plus and Boolean destinations, Boolean sources under tropical or real statements; a
    real source into a Boolean DESTINATION is refused as `sourceDType`. -/
def requireJaxScatterSupport (sigs : Array TensorSignature) (nodeIndex : Nat)
    (checked : CheckedScatterPlan) : Except JaxCodegenError Unit :=
  match checkJaxScatterSupport sigs nodeIndex checked .booleanReach with
  | .ok _ => .ok ()
  | .error e => .error (codegenErrorOfSupport e)

/-- A scatter's static placement table: for every SOURCE coordinate, in the dense worker's own order
    (`allCoords s.compute.outputShape`, row-major), the flat offset of its destination cell. Composed
    from the very primitives `runDenseScatterWith` composes — `applyAffine` over the placement map,
    `inBoundsPerDim` BEFORE `flatIndex` (a flat-offset test can alias distinct invalid coordinates,
    proposal §8.3). An out-of-range placement is unreachable for a checked plan (`checkScatter`'s
    `scatterRangeViolation`); here it throws `scatterPlacementOutOfRange` rather than emit an index
    the runtime would silently clamp or alias. Takes the raw `ScatterPlan` so the backstop is
    testable on a hand-built out-of-range plan. -/
def buildScatterPlacement (nodeIndex : Nat) (s : ScatterPlan) :
    Except JaxCodegenError (Array Nat) := do
  let destShape := s.destShape.toList
  let placement : AffineMap := { coeffs := s.outCoeffs, bias := s.outBias }
  let mut idxs : Array Nat := #[]
  for sc in allCoords s.compute.outputShape.toList do
    let dc := applyAffine placement sc
    unless inBoundsPerDim destShape dc do
      throw (.scatterPlacementOutOfRange nodeIndex dc sc)
    idxs := idxs.push (flatIndex destShape (dc.map Int.toNat))
  return idxs

/-- The gate-free scatter record shared by an outer scatter (`renderScatterNode`) and a scan block's
    scratch scatter (`renderScanBlockNodes`, which appends `extra`, its `"context_pos"` field). The
    placement table is context-free: the placement map's domain is the SOURCE coordinate only. -/
private def renderScatterRecord (nodeIndex : Nat) (s : ScatterPlan) (extra : String := "") :
    Except JaxCodegenError String := do
  let idxs ← buildScatterPlacement nodeIndex s
  return "{\"kind\": \"scatter\", " ++ (← renderAffineFields nodeIndex s.compute) ++
    ", \"dest_shape\": " ++ pyNatListLit s.destShape ++
    ", \"dest_flat_index\": " ++ pyNatListLit idxs ++ extra ++ "}"

/-- One scatter node's static record: `"kind": "scatter"`, the compute half's fields (so the runtime
    evaluates the SOURCE-shaped tensor with the unchanged assignment machinery), `"dest_shape"`, and
    `"dest_flat_index"` — one entry per source coordinate in worker order. No fill or collision
    policy is emitted: like the worker, the runtime starts from the compute half's `reduceId` (its
    algebra's `0_K`: 0, `-inf`, `+inf` or `false`) and folds each write with that `reduceOp`, in
    table order. PRIVATE: reached only through `renderAffineNodesArray`, after the support gate. -/
private def renderScatterNode (sigs : Array TensorSignature) (nodeIndex : Nat)
    (checked : CheckedScatterPlan) : Except JaxCodegenError String := do
  requireJaxScatterSupport sigs nodeIndex checked
  renderScatterRecord nodeIndex checked.plan

/-- The name the Python runtime dispatches a pointwise function on. -/
def pointwiseFnName : PointwiseFn → String
  | .relu => "relu" | .sigmoid => "sigmoid" | .tanh => "tanh" | .gelu => "gelu"
  | .leakyrelu => "leakyrelu"

/-- The name the Python runtime dispatches an axiswise function on. -/
def axiswiseFnName : AxiswiseFn → String
  | .softmax => "softmax" | .normalize => "normalize" | .l2normalize => "l2normalize"

open private axiswiseIncluded from LeanNCD.Eval.Plan.Nonlin in
/-- An axiswise step's static include table: `none` for an unmasked step (every coordinate
    included), otherwise one `1`/`0` per coordinate of `shape` in row-major order
    (`DenseTensor.allCoords`, the order the dense worker's `perRowCoreWith` walks), decided by the
    SAME predicate the worker applies (`axiswiseIncludedPredicate`, a delegation to the worker's own
    `axiswiseIncluded`: width check, then `evalPosBool`, an evaluation error counting as included).
    The runtime never sees the mask. A refusal by the worker's handling (a width-mismatched mask,
    unreachable for a checked step) throws the located `axiswiseIncludeRefused` instead of an
    unmasked or partial table. Takes the raw step so the backstop is testable on a hand-built plan.
    A step with a nonzero `maskContextRank` (a step-aware mask, which reads the live scan step) needs
    the step contexts `stepCtxs` of its scan's step block (`some`, one context per step, in
    `mixedRadixUnrank stepExtents` order, the order `runDenseScanWith` hands `ctx` to the worker);
    without them (`none`: top level or a base block, where the checker already forces rank `0`) it is
    refused FIRST, as the located `axiswiseContextMask`. With them the table is STACKED step-major,
    `steps × prod(shape)` entries: entry `r * prod(shape) + j` is the worker's own `axiswiseIncluded`
    under context `stepCtxs[r]` at coordinate `j` (a delegation via `open private`, not a copy; its
    context-length check fails loud as `axiswiseIncludeRefused`). A rank-0 table is unchanged. -/
def buildAxiswiseInclude (nodeIndex : Nat) (a : RawAxiswisePlan)
    (stepCtxs : Option (List (List Int)) := none) :
    Except JaxCodegenError (Option (Array Nat)) := do
  if a.maskContextRank != 0 && stepCtxs.isNone then
    throw (.axiswiseContextMask nodeIndex a.maskContextRank)
  match a.mask with
  | none => return none
  | some _ =>
    let coords := (DenseTensor.allCoords a.shape.toList).toArray
    if a.maskContextRank == 0 then
      match axiswiseIncludedPredicate a with
      | .error e => throw (.axiswiseIncludeRefused nodeIndex e)
      | .ok inc => return some (coords.map fun c => if inc c then 1 else 0)
    let mut out : Array Nat := #[]
    for ctx in stepCtxs.getD [] do
      match axiswiseIncluded a ctx with
      | .error e => throw (.axiswiseIncludeRefused nodeIndex e)
      | .ok inc => out := out ++ coords.map fun c => if inc c then 1 else 0
    return some out

/-- One pointwise node's static record: `"source"`/`"dest"` slots, the (shape-preserving) `"shape"`,
    and the function name. No support gate: the evidence's own checker (`checkPlan` under the very
    `tensorSigs` this renderer reads) is the only authority — see `renderAffineNodesArray`. -/
private def renderPointwiseNode (p : CheckedPointwisePlan) : String :=
  "{\"kind\": \"pointwise\", \"source\": " ++ toString p.raw.sourceSlot ++
    ", \"dest\": " ++ toString p.raw.destinationSlot ++
    ", \"shape\": " ++ pyNatListLit p.raw.shape ++
    ", \"fn\": " ++ pyStrLit (pointwiseFnName p.raw.fn) ++ "}"

/-- One axiswise node's static record: as pointwise plus `"axis_pos"`, and, for a MASKED step only, the
    `"include"` table (`buildAxiswiseInclude`); an unmasked step omits the key (all included). A
    step-aware mask (`maskContextRank > 0`, only inside a scan step block, `stepCtxs = some _`) adds
    `"mask_context_rank": n` right after `"include"`, and its table is stacked step-major
    (`steps × prod(shape)` entries); the runtime slices row `r` per step and refuses the marker outside
    a step block. A rank-0 record has no marker and is byte-identical to the pre-slice text. -/
private def renderAxiswiseNode (nodeIndex : Nat) (a : CheckedAxiswisePlan)
    (stepCtxs : Option (List (List Int)) := none) :
    Except JaxCodegenError String := do
  let inc ← buildAxiswiseInclude nodeIndex a.raw stepCtxs
  let incStr := match inc with
    | none => ""
    | some t => ", \"include\": " ++ pyNatListLit t ++
        (if a.raw.maskContextRank == 0 then ""
         else ", \"mask_context_rank\": " ++ toString a.raw.maskContextRank)
  return "{\"kind\": \"axiswise\", \"source\": " ++ toString a.raw.sourceSlot ++
    ", \"dest\": " ++ toString a.raw.destinationSlot ++
    ", \"shape\": " ++ pyNatListLit a.raw.shape ++
    ", \"axis_pos\": " ++ toString a.raw.axisPos ++
    ", \"fn\": " ++ pyStrLit (axiswiseFnName a.raw.fn) ++ incStr ++ "}"

/-- One assignment node's static data: destination slot, output shape, and every term's precomputed
    tables in checked term-array order. Lowers an Iverson factor to its include table in any algebra
    (via `renderAffineTerm`); only the einsum candidate path refuses it.

    PRIVATE (Task 4.5), and the single contextual gate of the whole `affineReference` mode: every
    public affine emitter — both plan renderers and the standalone `renderAffineAssign` — reaches a
    node only through here, so `requireJaxSupport` is applied exactly once per node, under the
    table that entry point established (derived for a plan, explicit for a standalone call). It is
    also the only caller that opts in to an inline unary read (`allowUnary := true`). -/
private def renderAffineNode (sigs : Array TensorSignature) (nodeIndex : Nat)
    (checked : CheckedAssignPlan) : Except JaxCodegenError String := do
  requireJaxSupport sigs nodeIndex checked (allowUnary := true) (profile := .booleanReach)
  return "{" ++ (← renderAffineFields nodeIndex checked.plan) ++ "}"

/-- A scan write's static placement table: for every context coordinate in `ctxs` (in the order given:
    `[[]]` for a base write, every step context in rank order for a step write), then every
    coordinate `oc` of the write's block output tensor (`outShape`, `allCoords` order), the flat offset
    in the complete state (`stateShape`) of `applyAffine w.map (ctx ++ oc)` — the very composition
    `commitWrite` (`Plan/Scan.lean`) performs, `inBoundsPerDim` BEFORE `flatIndex` (a flat-offset test
    can alias distinct invalid coordinates, proposal §8.3). An out-of-range placement is unreachable
    for a `CheckedScanPlan` (`checkWrites`' extent and range checks); here it throws
    `scanWriteOutOfRange` rather than emit an index the runtime would silently clamp or alias. Takes
    the raw `StateWriteMap` so the backstop is testable on a hand-built out-of-range write. -/
def buildScanWriteIndex (nodeIndex stateIndex : Nat) (stateShape outShape : List Nat)
    (w : StateWriteMap) (ctxs : List (List Int)) : Except JaxCodegenError (Array Nat) := do
  let mut idxs : Array Nat := #[]
  for ctx in ctxs do
    let mut slice : Array Nat := #[]
    for oc in allCoords outShape do
      let coord := applyAffine w.map (ctx ++ oc)
      unless inBoundsPerDim stateShape coord do
        throw (.scanWriteOutOfRange nodeIndex stateIndex coord)
      slice := slice.push (flatIndex stateShape (coord.map Int.toNat))
    -- one step's (or the base write's) slice must be injective: the runtime scatter is unspecified
    -- for duplicate indices; duplicates ACROSS steps are different carries and are fine.
    let sorted := slice.qsort (· < ·)
    for i in [1 : sorted.size] do
      if sorted[i]! == sorted[i - 1]! then
        throw (.scanWriteCollision nodeIndex stateIndex sorted[i]!)
    idxs := idxs ++ slice
  return idxs

/-- The node records of one scan block, in block-step order. Assignments render through the SAME
    `renderAffineFields` path as an outer assignment (gate-free: `checkJaxScanSupport` already ran);
    a STEP block assignment additionally carries `"context_pos": [0]` and must in fact have every
    term bound to the one step axis at iteration position `0`, else the located `scanContextPos`
    (the runtime reads a stacked table as step-major, which holds only for that layout).
    Pointwise/axiswise steps render as at the outer level, except that a STEP block (`stepCtxs = some
    ctxs`, the scan's step contexts in step order; `none` for the base block) hands `ctxs` to an
    axiswise step, so a step-aware mask renders its stacked include table (`renderAxiswiseNode`).
    A scratch scatter renders as the outer scatter record (`renderScatterRecord`: compute half plus
    its static `dest_flat_index` placement table); in a STEP block its compute half also carries
    `"context_pos": [0]` (the same `ctxField` check as a step assignment). The scatter case is
    admitted only after `checkJaxScanSupport`. -/
def renderScanBlockNodes (nodeIndex : Nat) (stepCtxs : Option (List (List Int)))
    (ev : CheckedPlanBlock) : Except JaxCodegenError (Array String) := do
  -- a STEP block's assignment or scatter compute half: every term at context position `0`.
  let ctxField (a : AssignPlan) : Except JaxCodegenError String := do
    if stepCtxs.isNone then return ""
    for h : ti in [0 : a.terms.size] do
      unless a.terms[ti].contextPos == #[0] do
        throw (.scanContextPos nodeIndex ti a.terms[ti].contextPos)
    return ", \"context_pos\": [0]"
  let mut nodes : Array String := #[]
  for e in ev.checkedNodes do
    match e with
    | .assign a =>
        nodes := nodes.push ("{" ++ (← renderAffineFields nodeIndex a.plan) ++ (← ctxField a.plan) ++ "}")
    | .pointwise p => nodes := nodes.push (renderPointwiseNode p)
    | .axiswise a => nodes := nodes.push (← renderAxiswiseNode nodeIndex a stepCtxs)
    -- a scratch scatter: the outer scatter record, gated by `checkJaxScanSupport`.
    | .scatter s => nodes := nodes.push (← renderScatterRecord nodeIndex s.plan (← ctxField s.plan.compute))
  return nodes

private def renderScanBlock (nodeIndex : Nat) (stepCtxs : Option (List (List Int)))
    (block : RawPlanBlock) (ev : CheckedPlanBlock) : Except JaxCodegenError String := do
  let nodes ← renderScanBlockNodes nodeIndex stepCtxs ev
  return "{\"num_slots\": " ++ toString block.tensorSigs.size ++
    ", \"input_slots\": " ++ pyNatListLit block.inputs ++
    ", \"nodes\": [" ++ String.intercalate ", " nodes.toList ++ "]}"

private def renderScanCapture (c : BlockCapture) : String :=
  match c.source with
  | .external o => "{\"input_slot\": " ++ toString c.inputSlot ++ ", \"external\": " ++ toString o ++ "}"
  | .state i => "{\"input_slot\": " ++ toString c.inputSlot ++ ", \"state\": " ++ toString i ++ "}"

private def renderScanWrites (nodeIndex : Nat) (stateShapes : Array (Array Nat))
    (block : RawPlanBlock) (ws : Array StateWriteMap) (ctxs : List (List Int)) :
    Except JaxCodegenError String := do
  let mut out : Array String := #[]
  for w in ws do
    let some outSig := block.tensorSigs[w.outputSlot]?
      | throw (.invalidSignatureContext nodeIndex (.slotOutOfRange w.outputSlot block.tensorSigs.size))
    let some stShape := stateShapes[w.stateIndex]?
      | throw (.invalidSignatureContext nodeIndex (.slotOutOfRange w.stateIndex stateShapes.size))
    let idxs ← buildScanWriteIndex nodeIndex w.stateIndex stShape.toList outSig.shape.toList w ctxs
    out := out.push ("{\"output_slot\": " ++ toString w.outputSlot ++ ", \"state\": " ++
      toString w.stateIndex ++ ", \"index\": " ++ pyNatListLit idxs ++ "}")
  return "[" ++ String.intercalate ", " out.toList ++ "]"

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

    Semantics the runtime mirrors (`runDenseScanWith`): states start at `0`, except a `"neg_inf"` state (max-plus's start, `TropicalDir.initValue`)
    at `-inf` and a `"pos_inf"` state (min-plus's) at `+inf` (the identities of the ordered max/min, as `0` is of the real sum); the base block runs once
    (no context) and each base write places its output tensor at `index` (one entry per output
    coordinate, `allCoords` order); then for `r = 0 .. T-1` the step block runs on the PRE-step
    states with step coordinate `r`, and every step write places into the NEXT states at
    `index[r * outSize + j]` (step-major, then output coordinate `j`). A step-block assign term's
    `iteration_shape` has the step axis at position `0` (extent `T`), so every `safe_index`/`mask`
    table of a step-block factor is STACKED, step-major: entry `r * local + j` is the lookup at
    step `r`, local iteration coordinate `j`, `local = prod(iteration_shape[1:])`. Dtype is not
    emitted (the caller supplies it, as for every other node). -/
def renderScanNode (nodeIndex : Nat) (checked : CheckedScanPlan) : Except JaxCodegenError String := do
  match checkJaxScanSupport nodeIndex checked (profile := .booleanReach) with
  | .ok _ => pure ()
  | .error e => throw (codegenErrorOfSupport e)
  let raw := checked.raw
  let mut stateShapes : Array (Array Nat) := #[]
  for st in raw.states do
    let some sig := checked.sigs[st.destSlot]?
      | throw (.invalidSignatureContext nodeIndex (.slotOutOfRange st.destSlot checked.sigs.size))
    stateShapes := stateShapes.push sig.shape
  let stepCtxs := (List.range (mixedRadixDomainSize checked.stepExtents)).map fun r =>
    (mixedRadixUnrank checked.stepExtents r).toList.map Int.ofNat
  let base ← renderScanBlock nodeIndex none raw.baseBlock checked.checkedBase
  let step ← renderScanBlock nodeIndex (some stepCtxs) raw.stepBlock checked.checkedStep
  let baseWrites ← renderScanWrites nodeIndex stateShapes raw.baseBlock raw.baseWrites [[]]
  let stepWrites ← renderScanWrites nodeIndex stateShapes raw.stepBlock raw.stepWrites stepCtxs
  let caps (cs : Array BlockCapture) := "[" ++ String.intercalate ", " (cs.toList.map renderScanCapture) ++ "]"
  let nonZeroInit := raw.states.any (fun st => st.initValue != .zero)
  return "{\"kind\": \"scan\", \"dests\": " ++ pyNatListLit (raw.states.map (·.destSlot)) ++
    ", \"state_shapes\": [" ++ String.intercalate ", " (stateShapes.toList.map pyNatListLit) ++ "]" ++
    (if nonZeroInit then ", \"state_init\": [" ++ String.intercalate ", " (raw.states.toList.map fun st =>
      pyStrLit (stateInitMarker st.initValue)) ++
      "], \"semantics\": \"ordered_scan_v1\"" else "") ++
    ", \"step_count\": " ++ toString (mixedRadixDomainSize checked.stepExtents) ++
    ", \"base\": " ++ base ++ ", \"base_captures\": " ++ caps raw.baseCaptures ++
    ", \"base_writes\": " ++ baseWrites ++
    ", \"step\": " ++ step ++ ", \"step_captures\": " ++ caps raw.stepCaptures ++
    ", \"step_writes\": " ++ stepWrites ++ "}"

/-- Every checked node in graph order (`checkedNodes` order is exactly raw-graph order, by
    `checkPlan`'s construction). Supported assignments pass `renderAffineNode`'s semantic gate; a
    `.scatter` node passes `requireJaxScatterSupport` (its compute half graded by the same policy)
    and renders as a source-driven record (`renderScatterNode`: compute fields + `dest_shape` + the
    static `dest_flat_index` placement table, ordered mode); a `.pointwise`/`.axiswise` node renders
    as a gate-free record (`renderPointwiseNode`/`renderAxiswiseNode`: slots, shape, function name,
    and for a masked axiswise step the static `include` table — the checker that produced the
    evidence already ran under this very `tensorSigs`, so a re-run would add nothing); a `.scan` node
    renders as ONE record (`renderScanNode`, behind `checkJaxScanSupport`): a scan the gate refuses
    fails with that located error. `einsumOnly`, both candidate conversions and the evidence path
    keep rejecting a scan with `unsupportedStep`. -/
private def renderAffineNodesArray (c : CheckedEvalPlan) : Except JaxCodegenError String := do
  let sigs := c.raw.tensorSigs
  let mut entries : Array String := #[]
  for h : ni in [0 : c.checkedNodes.size] do
    match c.checkedNodes[ni] with
    | .assign a => entries := entries.push (← renderAffineNode sigs ni a)
    | .scatter s => entries := entries.push (← renderScatterNode sigs ni s)
    | .pointwise p => entries := entries.push (renderPointwiseNode p)
    | .axiswise a => entries := entries.push (← renderAxiswiseNode ni a)
    | .scan sc => entries := entries.push (← renderScanNode ni sc)
  return "[" ++ String.intercalate ", " entries.toList ++ "]"

private def renderBindingList (bs : Array SlotBinding) : String :=
  "[" ++ String.intercalate ", "
    (bs.toList.map (fun b => "(" ++ pyStrLit b.name ++ ", " ++ toString b.slot ++ ")")) ++ "]"

/-- Positional `CheckedEvalPlan` static plan data: slot count, ordered input slots, and every
    checked node's affine tables. The complete-graph boundary. -/
def renderAffinePlanPositional (c : CheckedEvalPlan) : Except JaxCodegenError String := do
  -- Plan-level storage gate, before node iteration. One of the two entries here with no
  -- pre-existing check of its own to race against.
  requireModeStorage .affineReference c.storageKind
  let nodes ← renderAffineNodesArray c
  return "{\"num_slots\": " ++ toString c.raw.tensorSigs.size ++
    ", \"input_slots\": " ++ pyNatListLit c.raw.inputSlots ++
    ", \"nodes\": " ++ nodes ++ "}"

/-- Named `PreparedPlan` static plan data: the positional plan plus its source-name bindings
    (`requiredInputs` in `inputSlots` order, `materializedNames` in schedule order). The
    source/corpus boundary. -/
def renderAffinePlanNamed (plan : PreparedPlan) : Except JaxCodegenError String := do
  -- Plan-level storage gate, before prepared-binding validation and before node iteration.
  requireModeStorage .affineReference plan.plan.storageKind
  let checked ← match checkPreparedBindings plan with
    | .ok checked => pure checked
    | .error e => throw (.invalidBindings e)
  let c := plan.plan
  let nodes ← renderAffineNodesArray c
  return "{\"num_slots\": " ++ toString c.raw.tensorSigs.size ++
    ", \"input_slots\": " ++ pyNatListLit c.raw.inputSlots ++
    ", \"required_inputs\": " ++ renderBindingList checked.requiredInputs.bindings ++
    ", \"materialized\": " ++ renderBindingList checked.materializedBindings ++
    ", \"nodes\": " ++ nodes ++ "}"

/-- Positional single `CheckedAssignPlan` static data (one node, no synthetic graph or source
    names). Its runtime call accepts a positional store and returns one result tensor, directly
    paralleling `runDenseAssign`. The checked-kernel boundary. Uses node index `0` (a single node)
    for any located Iverson or support rejection.

    Standalone, so it takes the complete signature table explicitly (Task 4.5): that table is this
    call's semantic authority, re-established through `checkAssign` and then the support policy by
    `renderAffineNode`'s gate. -/
def renderAffineAssign (sigs : Array TensorSignature) (c : CheckedAssignPlan) :
    Except JaxCodegenError String :=
  renderAffineNode sigs 0 c

/-- Check, Dense-run, and render one checked-assignment fixture as a `FIXTURES`-list entry. Its
    existing `sigs` argument is now that fixture's explicit semantic authority (Task 4.5): the same
    table checks the assignment and gates its rendering, so a Boolean-source or otherwise
    unsupported fixture fails loud here instead of producing Python. "Unsupported" is the
    `affineReference` policy (`renderAffineNode` runs `requireJaxSupport` under the `.booleanReach`
    profile): a real source in a Boolean
    statement or a contextual assignment is refused, but a max-plus or min-plus assignment and its
    Boolean-source reads (explicit cast flag), and a Boolean-algebra assignment (Iverson factors
    lowered to include tables, here and in real and tropical nodes) are rendered.
    `{"name", "kind": "assign", "assign", "store", "expected"}`. The one assign-fixture builder
    every `jax_bridge` driver needs — shared here, on `EvalPlanCodegen`, so a new driver can call it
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
    `buildFactorTable` (§6, the exact primitive `renderAffineFactor` already calls) to compute each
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
    | .assign a =>
        let candidate ← loweringToAffineTableCandidate sigs ni a
        match validateAndConstructKernel sigs (.affineTable candidate) with
        | .ok k => steps := steps.push k
        | .error (.unsupported e) => throw (codegenErrorOfSupport e)
        | .error .invalidCandidate => throw (.unsupportedStep ni)
    -- A scatter stays refused HERE (the evidence path): there is no `JaxKernelCandidate` shape a
    -- placement map fits into, so handing this loop `s.compute` — the one thing here that IS a
    -- checked assignment — would build a kernel for the source-shaped compute result and stamp it
    -- with this step's index. The RENDERING path (`renderAffineNodesArray`) does admit a scatter;
    -- it carries no `ExecutionEvidence`.
    | .scatter _ | .scan _ | .pointwise _ | .axiswise _ => throw (.unsupportedStep ni)
  return { source := plan, steps
         , evidence := aggregateEvidenceList plan.plan.storageKind (steps.map (·.evidence))
         , aggregated := rfl }

/-! ## 9. Candidate routing tests (Thread 5, Task 5)

Exercises the real (non-`sorry`) lowering + validation functions above against a minimal
identity-copy fixture (`Y[i] := X[i]`), built the same way `test/Eval/Plan/KernelDenseTest.lean`
builds its own. This file lives in the non-default `JaxExperiment` library, so these `#guard`s only
run under `lake build JaxExperiment`, not the default `lake build` — mirroring
`Eval.Plan.ExecutableTest`'s own hand-built fixtures (which cannot reach these functions, since that
default-build test module deliberately does not import this experimental library).
-/

def idSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 } ]

def idRead : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[3], oobPolicy := .zeroPad }

def idAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[3]
  , terms := #[{ iterationShape := #[3], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read idRead] }]
  , algebra := admittedAlgebra }

def idRaw : RawEvalPlan :=
  { tensorSigs := idSigs, inputSlots := #[0]
  , steps := #[PlanStep.assign idAssign] }

/-- `loweringToAffineTableCandidate` on the identity fixture produces a candidate
    `validateAndConstructKernel` accepts. -/
def testAffineLoweringValid : Bool :=
  match checkAssign idSigs idAssign with
  | .error _ => false
  | .ok checked =>
      match loweringToAffineTableCandidate idSigs 0 checked with
      | .error _ => false
      | .ok candidate =>
        match validateAndConstructKernel idSigs (.affineTable candidate) with
        | .ok _ => true
        | .error _ => false

#guard testAffineLoweringValid

/-- `loweringToEinsumCandidate` on the same (single-term, pure-projection) fixture also produces a
    candidate `validateAndConstructKernel` accepts, even though this path is not wired into
    `lowerCheckPlanToCandidate`. -/
def testEinsumLoweringValid : Bool :=
  match checkAssign idSigs idAssign with
  | .error _ => false
  | .ok checked =>
      match loweringToEinsumCandidate idSigs 0 checked with
      | .error _ => false
      | .ok candidate =>
        match validateAndConstructKernel idSigs (.einsum candidate) with
        | .ok _ => true
        | .error _ => false

#guard testEinsumLoweringValid

/-- `lowerCheckPlanToCandidate` on a minimal real `PreparedPlan` produces a candidate
    `validateAndConstructExecutable` accepts. -/
def testLowerCheckPlanToCandidateValid : Bool :=
  match checkPlan idRaw with
  | .error _ => false
  | .ok checkedPlan =>
    match checkBindings #[0] #[{ name := "x", slot := 0 }] with
    | .error _ => false
    | .ok requiredInputs =>
      let prepared : PreparedPlan :=
        { plan := checkedPlan
        , bindings := { requiredInputs, materializedNames := #[{ name := "y", slot := 1 }] }
        , warnings := [] }
      match lowerCheckPlanToCandidate prepared with
      | .error _ => false
      | .ok candidate =>
        match validateAndConstructExecutable candidate with
        | .ok _ => true
        | .error _ => false

#guard testLowerCheckPlanToCandidateValid

/-! ### Prepared-binding and concrete-input boundary coverage -/

def idPreparedWith (materializedNames : Array SlotBinding) : Option PreparedPlan :=
  match checkPlan idRaw, checkBindings #[0] #[{ name := "x", slot := 0 }] with
  | .ok plan, .ok requiredInputs =>
      some { plan, bindings := { requiredInputs, materializedNames }, warnings := [] }
  | _, _ => none

def namedEntriesRejectMissingPublication : Bool :=
  match idPreparedWith #[] with
  | some p =>
      match generateForward p, renderAffinePlanNamed p, lowerCheckPlanToCandidate p with
      | .error e1, .error e2, .error e3 =>
          e1 == .invalidBindings (.publicationSlots #[1] #[]) &&
          e2 == .invalidBindings (.publicationSlots #[1] #[]) &&
          e3 == .invalidBindings (.publicationSlots #[1] #[])
      | _, _, _ => false
  | none => false

#guard namedEntriesRejectMissingPublication

def validIdFixtureInputs : HashMap String DenseTensor :=
  HashMap.ofList [("x", { shape := [3], data := #[1.0, 2.0, 3.0] })]

def sameSizeWrongShapeInputs : HashMap String DenseTensor :=
  HashMap.ofList [("x", { shape := [1, 3], data := #[1.0, 2.0, 3.0] })]

def undersizedIdFixtureInputs : HashMap String DenseTensor :=
  HashMap.ofList [("x", { shape := [3], data := #[1.0, 2.0] })]

def oversizedIdFixtureInputs : HashMap String DenseTensor :=
  HashMap.ofList [("x", { shape := [3], data := #[1.0, 2.0, 3.0, 4.0] })]

-- Prepared bindings are validated before concrete fixture tensors, even when both are invalid.
#guard (match idPreparedWith #[] with
  | some p =>
      match renderInputConstants p sameSizeWrongShapeInputs with
      | .error e => e == .invalidBindings (.publicationSlots #[1] #[])
      | .ok _ => false
  | none => false)

-- Shape validation is exact, not merely an element-count check.
#guard (match idPreparedWith #[{ name := "y", slot := 1 }] with
  | some p =>
      match renderInputConstants p sameSizeWrongShapeInputs with
      | .error e => e == .fixtureShapeMismatch "x" 0 #[3] [1, 3]
      | .ok _ => false
  | none => false)

-- Both sides of the flat-storage-size invariant are distinguished from shape mismatch.
#guard (match idPreparedWith #[{ name := "y", slot := 1 }] with
  | some p =>
      (match renderInputConstants p undersizedIdFixtureInputs with
       | .error e => e == .fixtureStorageMismatch "x" 0 [3] 2
       | .ok _ => false) &&
      (match renderInputConstants p oversizedIdFixtureInputs with
       | .error e => e == .fixtureStorageMismatch "x" 0 [3] 4
       | .ok _ => false)
  | none => false)

-- A shape- and storage-conforming sibling still renders both constant tables.
#guard (match idPreparedWith #[{ name := "y", slot := 1 }] with
  | some p =>
      match renderInputConstants p validIdFixtureInputs with
      | .ok rendered =>
          rendered.contains "INPUT_SHAPES" && rendered.contains "INPUT_BITS"
      | .error _ => false
  | none => false)

/-! ### Located unsupported-step rejections (Slice 5, Task 5.0)

Three fixtures, each a checked `[assign@0, <unsupported>@1]` graph: a valid identity assignment at
step index 0 and a `.pointwise`/`.axiswise`/`.scan` step at index 1. `lowerCheckPlanToCandidate`
must route the assignment through the affine path, then reject the unsupported step with the one
located `unsupportedStep` error carrying index `1` (NOT `0` — the valid assignment ahead of it is
what makes the required location non-tautological). A `.pointwise`/`.axiswise`/`.scan` step cannot
be a repackaged assignment: each carries its own `RawPointwisePlan`/`RawAxiswisePlan`/`RawScanPlan`
payload, built minimal-but-`checkPlan`-valid here (the scan geometry mirrors
`test/Eval/Plan/ScanTest.lean`'s `linearScan`, which that suite proves `checkScanPlan` admits). -/

def rejectSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 } ]

-- `[assign Y[i]:=X[i] @0, pointwise relu(X)->slot2 @1]`.
def pointwiseStep : RawPointwisePlan :=
  { sourceSlot := 1, destinationSlot := 2, shape := #[3], fn := .relu }

def pointwiseRejectRaw : RawEvalPlan :=
  { tensorSigs := rejectSigs, inputSlots := #[0]
  , steps := #[PlanStep.assign idAssign, PlanStep.pointwise pointwiseStep] }

-- `[assign Y[i]:=X[i] @0, axiswise softmax(X, axis 0)->slot2 @1]`.
def axiswiseStep : RawAxiswisePlan :=
  { sourceSlot := 1, destinationSlot := 2, shape := #[3], axisPos := 0, fn := .softmax }

def axiswiseRejectRaw : RawEvalPlan :=
  { tensorSigs := rejectSigs, inputSlots := #[0]
  , steps := #[PlanStep.assign idAssign, PlanStep.axiswise axiswiseStep] }

/-! A minimal linear self-recurrence scan, geometry copied verbatim from `ScanTest.linearScan`:
outer slots `0 = S0` (scalar), `1 = X` (`[3]`), `2 = S` (`[3]`). Base `S[iterAt l 0] := S0`; step
`S[iterNext l] := S[l] + X[l]`. -/

def scanState : StateSlot :=
  { destSlot := 2, advancingDims := #[0], materialization := .completeHistory }

def scanBaseBlock : RawPlanBlock :=
  { contextShape := #[], tensorSigs := #[{ shape := #[], dtype := .f64 }]
  , inputs := #[0], steps := #[], outputs := #[0] }

def scanBaseCapture : BlockCapture := { inputSlot := 0, source := .external 0 }

def scanBaseWrite : StateWriteMap :=
  { outputSlot := 0, stateIndex := 0, map := { coeffs := #[#[]], bias := #[0] } }

def scanStepReadX : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }, sourceShape := #[3], oobPolicy := .zeroPad }

def scanStepReadS : ReadPlan :=
  { sourceSlot := 1, map := { coeffs := #[#[1]], bias := #[0] }, sourceShape := #[3], oobPolicy := .zeroPad }

def scanTermX : TermPlan :=
  { iterationShape := #[2], contextPos := #[0], outputPos := #[], reductionPos := #[], factors := #[.read scanStepReadX] }

def scanTermS : TermPlan :=
  { iterationShape := #[2], contextPos := #[0], outputPos := #[], reductionPos := #[], factors := #[.read scanStepReadS] }

def scanStepAssign : AssignPlan :=
  { contextShape := #[2], destinationSlot := 2, outputShape := #[], terms := #[scanTermX, scanTermS]
  , algebra := admittedAlgebra }

def scanStepBlock : RawPlanBlock :=
  { contextShape := #[2]
  , tensorSigs := #[{ shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 }, { shape := #[], dtype := .f64 }]
  , inputs := #[0, 1], steps := #[.assign scanStepAssign], outputs := #[2] }

def scanStepCaptureX : BlockCapture := { inputSlot := 0, source := .external 1 }
def scanStepCaptureS : BlockCapture := { inputSlot := 1, source := .state 0 }

def scanStepWrite : StateWriteMap :=
  { outputSlot := 2, stateIndex := 0, map := { coeffs := #[#[1]], bias := #[1] } }

def scanPlanStep : RawScanPlan :=
  { states := #[scanState]
  , baseBlock := scanBaseBlock, baseCaptures := #[scanBaseCapture], baseWrites := #[scanBaseWrite]
  , stepBlock := scanStepBlock, stepCaptures := #[scanStepCaptureX, scanStepCaptureS], stepWrites := #[scanStepWrite]
  , historyExtents := #[3]
  , iterationOrder := .axisZeroFastest, boundaryPolicy := .zeroThenBaseOverlay
  , snapshotPolicy := .immutablePreStep }

-- Outer slots `0 = S0`, `1 = X`, `2 = S` (scan dest), plus `3 = Y` (the step-0 assign's dest).
def scanRejectSigs : Array TensorSignature :=
  #[ { shape := #[], dtype := .f64 }, { shape := #[3], dtype := .f64 }
   , { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 } ]

-- `Y[i] := X[i]` reading input slot 1 into a fresh slot 3, so the scan (step 1) is not step 0.
def scanAssignRead : ReadPlan :=
  { sourceSlot := 1, map := { coeffs := #[#[1]], bias := #[0] }, sourceShape := #[3], oobPolicy := .zeroPad }

def scanAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 3, outputShape := #[3]
  , terms := #[{ iterationShape := #[3], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read scanAssignRead] }]
  , algebra := admittedAlgebra }

def scanRejectRaw : RawEvalPlan :=
  { tensorSigs := scanRejectSigs, inputSlots := #[0, 1]
  , steps := #[PlanStep.assign scanAssign, PlanStep.scan scanPlanStep] }

/-- Shared assertion: `checkPlan`-accept, `PreparedPlan`-wrap with the given input bindings, then
    `lowerCheckPlanToCandidate` must reject with `unsupportedStep 1`. -/
def rejectsLocatedAt1 (raw : RawEvalPlan) (inputBindings : Array SlotBinding)
    (materializedSlots : Array TensorSlot) : Bool :=
  match checkPlan raw with
  | .error _ => false
  | .ok checkedPlan =>
    match checkBindings raw.inputSlots inputBindings with
    | .error _ => false
    | .ok requiredInputs =>
      let prepared : PreparedPlan :=
        { plan := checkedPlan
        , bindings := { requiredInputs
                      , materializedNames := materializedSlots.map (fun slot => { name := "out", slot }) }
        , warnings := [] }
      match lowerCheckPlanToCandidate prepared with
      | .error (.unsupportedStep idx) => idx == 1
      | _ => false

/-- A `.pointwise` step at index 1 is rejected with the located error carrying index `1`. -/
def testPointwiseStepRejectedLocated : Bool :=
  rejectsLocatedAt1 pointwiseRejectRaw #[{ name := "x", slot := 0 }] #[2]

#guard testPointwiseStepRejectedLocated

/-- A `.axiswise` step at index 1 is rejected with the located error carrying index `1`. -/
def testAxiswiseStepRejectedLocated : Bool :=
  rejectsLocatedAt1 axiswiseRejectRaw #[{ name := "x", slot := 0 }] #[2]

#guard testAxiswiseStepRejectedLocated

/-! Slice 5.3: a MASKED `.axiswise` step (`RawAxiswisePlan.mask` present) is routed to the SAME
generic located `unsupportedStep` error before any Python emission — the complete-step JAX support
check never special-cases the mask into an emittable path. `maskInclude` is a width-1 always-true
positional mask over the `#[3]`-shaped step, so `checkPlan` admits the step; JAX still rejects it.
A mask with `maskContextRank > 0` (a step mask reading the live scan coordinate) renders only inside a
scan step block, with a stacked include table (`buildAxiswiseInclude`); elsewhere it is refused with
`axiswiseContextMask`. -/

def maskInclude : PosBoolExpr :=
  .rel .eq (.affine ⟨#[0], 0⟩) (.affine ⟨#[0], 0⟩)

-- `[assign Y[i]:=X[i] @0, axiswise softmax(where 0=0)(X, axis 0)->slot2 @1]`.
def maskedAxiswiseStep : RawAxiswisePlan :=
  { sourceSlot := 1, destinationSlot := 2, shape := #[3], axisPos := 0, fn := .softmax
  , mask := some maskInclude }

def maskedAxiswiseRejectRaw : RawEvalPlan :=
  { tensorSigs := rejectSigs, inputSlots := #[0]
  , steps := #[PlanStep.assign idAssign, PlanStep.axiswise maskedAxiswiseStep] }

/-- A MASKED `.axiswise` step at index 1 is rejected with the same located error carrying index `1` —
    masking does not create a new emittable JAX path. -/
def testMaskedAxiswiseStepRejectedLocated : Bool :=
  rejectsLocatedAt1 maskedAxiswiseRejectRaw #[{ name := "x", slot := 0 }] #[2]

#guard testMaskedAxiswiseStepRejectedLocated

/-- A `.scan` step at index 1 is rejected with the located error carrying index `1`. -/
def testScanStepRejectedLocated : Bool :=
  rejectsLocatedAt1 scanRejectRaw #[{ name := "s0", slot := 0 }, { name := "x", slot := 1 }] #[3, 2]

#guard testScanStepRejectedLocated

/-! ### Slice 5.4 — Iverson factor JAX rejection gate (`idRaw` family)

The predicate/mask parity thread admits a source Iverson factor into the checked plan (Task 5.2), but
this JAX backend lowers an Iverson predicate to a static include table in every affine-reference node (real,
tropical, Boolean: the Iverson lift; see the "Boolean-reach emitter pins" section below). Under `einsumOnly`
and in the candidate conversions a term carrying an Iverson predicate has no JAX lowering and is rejected with the located `JaxCodegenError.iversonFactor`
established in Task 5.1; this section pins the refusal that remains and the flipped affine-reference acceptance (the real-signature
`idSigs` fixture). The fixture inserts an Iverson at factor index 1 of the identity assignment's
single term (`Y[i] := X[i] · [predicate]`, the `idRaw` family), so `checkPlan` admits it (the
predicate leaf has width 1 == the term's `iterationShape.size`) but both JAX lowering entry points —
the einsum body (`generateNamed .einsumOnly` → `lowerTerm`) rejects it with `.iversonFactor 0 0 1`; the affine-reference static data
(`generateNamed .affineReference` → `renderAffineTerm`) accepts it. Rejected locations:
(node 0, term 0, all-factor index 1, NOT the filtered-read index 0). -/

def idIversonPred : PosBoolExpr :=
  .rel .eq (.affine ⟨#[0], 0⟩) (.affine ⟨#[0], 0⟩)

-- `Y[i] := X[i] · [0 = 0]`: the identity read at factor index 0, an Iverson at all-factor index 1.
def idIversonAssign : AssignPlan :=
  { idAssign with terms := #[{ idAssign.terms[0]! with
      factors := #[.read idRead, .iverson idIversonPred] }] }

def idIversonRaw : RawEvalPlan :=
  { tensorSigs := idSigs, inputSlots := #[0]
  , steps := #[PlanStep.assign idIversonAssign] }

/-- `checkPlan` admits the Iverson-bearing plan (predicate leaf width 1 == `iterationShape.size`). -/
def testIversonPlanChecks : Bool :=
  match checkPlan idIversonRaw with | .ok _ => true | .error _ => false

#guard testIversonPlanChecks

/-- Wrap `idIversonRaw` into a real `PreparedPlan` (via `checkPlan` + `checkBindings`), then generate
    under `mode`; success is a rejection with the located `iversonFactor 0 0 1`. -/
def iversonRejectedUnder (mode : LoweringMode) : Bool :=
  match checkPlan idIversonRaw with
  | .error _ => false
  | .ok checkedPlan =>
    match checkBindings idIversonRaw.inputSlots #[{ name := "x", slot := 0 }] with
    | .error _ => false
    | .ok requiredInputs =>
      let prepared : PreparedPlan :=
        { plan := checkedPlan
        , bindings := { requiredInputs, materializedNames := #[{ name := "y", slot := 1 }] }
        , warnings := [] }
      match generateNamed mode prepared with
      | .error (.iversonFactor n t f) => n == 0 && t == 0 && f == 1
      | _ => false

/-- The einsum lowering body rejects the Iverson factor with its located `iversonFactor 0 0 1`. -/
def testIversonEinsumRejectedLocated : Bool := iversonRejectedUnder .einsumOnly

#guard testIversonEinsumRejectedLocated

/-- The affine-reference static-plan lowering ACCEPTS the same real-algebra factor (the JAX Iverson lift): the
    module carries the factor's static include table, once. -/
def testIversonAffineAccepted : Bool :=
  match checkPlan idIversonRaw with
  | .error _ => false
  | .ok checkedPlan =>
    match checkBindings idIversonRaw.inputSlots #[{ name := "x", slot := 0 }] with
    | .error _ => false
    | .ok requiredInputs =>
      let prepared : PreparedPlan :=
        { plan := checkedPlan
        , bindings := { requiredInputs, materializedNames := #[{ name := "y", slot := 1 }] }
        , warnings := [] }
      match generateNamed .affineReference prepared with
      | .ok s => (s.splitOn "{\"tag\": \"iverson\", \"include\": [1, 1, 1]}").length == 2
      | .error _ => false

#guard testIversonAffineAccepted

/-! ### Task 4.5 — the JAX support gate across every public renderer, lowerer, and conversion

Every fixture here is ADMITTED by the checked backend and rejected only by this experimental
backend. `ExecutableTest` covers the same policy at the validator/executable boundary; what is
exercised here and NOT there is the emission surface: both rendering modes, both plan renderers,
`buildAssignFixture`, both candidate conversions, and the located OUTER STEP INDEX that only a
plan-level walk can produce. -/

/-- Rejected with exactly `expected` (the value is irrelevant; only rejection and its locator are). -/
private def rejectedWith {α : Type} (expected : JaxCodegenError) : Except JaxCodegenError α → Bool
  | .error e => e == expected
  | .ok _ => false

/-- Rendered (the value is irrelevant; only acceptance is). -/
private def accepted {α : Type} : Except JaxCodegenError α → Bool
  | .ok _ => true
  | .error _ => false

private def preparedOf (raw : RawEvalPlan) (inputs materialized : Array SlotBinding) :
    Option PreparedPlan :=
  match checkPlan raw with
  | .error _ => none
  | .ok checkedPlan =>
    match checkBindings raw.inputSlots inputs with
    | .error _ => none
    | .ok requiredInputs =>
        some { plan := checkedPlan
             , bindings := { requiredInputs, materializedNames := materialized }
             , warnings := [] }

/-! #### Fixture 2 — only the SOURCE signature is Boolean (`bool` slot 0 feeding the real slot 1).
The checked plan accepts it; the einsum and candidate entry points must reject it with the same
located `.unsupportedSourceDType 0 0 0 .bool` (or, at the plan level, that error at the real step
index). The affine-reference renderers now ACCEPT it (the `Closed`-shaped node: a real sum-product
destination reading a Boolean source, admitted by `.booleanReach` only); the default-profile
`checkJaxAssignSupport` keeps refusing it (`ExecutableTest`). -/

def boolSourceSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .bool }, { shape := #[3], dtype := .f64 } ]

def boolSourceRaw : RawEvalPlan :=
  { tensorSigs := boolSourceSigs, inputSlots := #[0], steps := #[PlanStep.assign idAssign] }

def boolSourceStore : Array DenseTensor :=
  #[ { shape := [3], data := #[1.0, 0.0, 1.0] }, { shape := [3], data := #[0.0, 0.0, 0.0] } ]

def boolSourcePrepared? : Option PreparedPlan :=
  preparedOf boolSourceRaw #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }]

#guard boolSourcePrepared?.isSome

-- The checked backend admits the Boolean source (Task 4.2: the DESTINATION selects the algebra).
#guard (match checkPlan boolSourceRaw with | .ok _ => true | .error _ => false)

private def boolSourceError : JaxCodegenError := .unsupportedSourceDType 0 0 0 .bool

-- Standalone entries, each taking the complete table explicitly.
#guard (match checkAssign boolSourceSigs idAssign with
  | .error _ => false
  | .ok checked =>
      rejectedWith boolSourceError (lowerAssign boolSourceSigs 0 checked) &&
      accepted (renderAffineAssign boolSourceSigs checked) &&
      rejectedWith boolSourceError (loweringToAffineTableCandidate boolSourceSigs 0 checked) &&
      rejectedWith boolSourceError (loweringToEinsumCandidate boolSourceSigs 0 checked))

-- Plan-level entries, each DERIVING the table from the checked/prepared plan — none of them can be
-- handed a parallel all-real table by a caller.
#guard (match checkPlan boolSourceRaw, boolSourcePrepared? with
  | .ok checkedPlan, some prepared =>
      rejectedWith boolSourceError (lowerPlan checkedPlan) &&
      accepted (renderAffinePlanPositional checkedPlan) &&
      accepted (renderAffinePlanNamed prepared) &&
      rejectedWith boolSourceError (generateForward prepared) &&
      rejectedWith boolSourceError (generateNamed .einsumOnly prepared) &&
      accepted (generateNamed .affineReference prepared) &&
      rejectedWith boolSourceError (lowerCheckPlanToCandidate prepared)
  | _, _ => false)

-- `buildAssignFixture` is `IO`, so its guard is an `#eval` that throws on the wrong outcome: the
-- fixture builder now builds the Closed-shaped fixture (a Boolean source under a real sum-product
-- destination renders under `.booleanReach`).
#eval show IO Unit from do
  let outcome ← try
      let _ ← buildAssignFixture "boolSource" boolSourceSigs idAssign boolSourceStore
      pure "accepted"
    catch e => pure (toString e)
  unless outcome == "accepted" do
    throw (IO.userError s!"buildAssignFixture did not build the Closed-shaped Boolean source: {outcome}")

/-! #### Fixture 4 (rendering half) — an inline unary read is a located rejection in `einsumOnly` and on
the evidence path; `affineReference` rendering alone admits it. -/

def unaryRead : ReadPlan := { idRead with unary := some .exp }

def unaryAssign : AssignPlan :=
  { idAssign with terms := #[{ idAssign.terms[0]! with factors := #[.read unaryRead] }] }

def unaryRaw : RawEvalPlan :=
  { tensorSigs := idSigs, inputSlots := #[0], steps := #[PlanStep.assign unaryAssign] }

def unaryPrepared? : Option PreparedPlan :=
  preparedOf unaryRaw #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }]

#guard (match checkPlan unaryRaw with | .ok _ => true | .error _ => false)

#guard (match unaryPrepared? with
  | some prepared =>
      rejectedWith (.unaryFactor 0 0 0) (generateNamed .einsumOnly prepared) &&
      (match generateNamed .affineReference prepared with
        | .ok text => (text.splitOn "\"unary\": \"exp\"").length == 2
        | .error _ => false)
  | none => false)

-- Accept-neighbour: the same plan WITHOUT `unary` still renders, and its record carries no
-- `"unary"` key at all (non-unary factor records are unchanged).
def plainPrepared? : Option PreparedPlan :=
  preparedOf { unaryRaw with steps := #[PlanStep.assign idAssign] }
    #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }]

#guard (match plainPrepared? with
  | some prepared =>
      (match generateNamed .affineReference prepared with
        | .ok text => (text.splitOn "\"unary\"").length == 1
        | .error _ => false)
  | none => false)

-- The standalone render entry admits it too (it goes through the same `renderAffineNode` gate).
#guard (match checkAssign idSigs unaryAssign with
  | .error _ => false
  | .ok checked => (match renderAffineAssign idSigs checked with | .ok _ => true | .error _ => false))

#guard (match checkAssign idSigs unaryAssign with
  | .error _ => false
  | .ok checked =>
      rejectedWith (.unaryFactor 0 0 0) (loweringToAffineTableCandidate idSigs 0 checked) &&
      rejectedWith (.unaryFactor 0 0 0) (loweringToEinsumCandidate idSigs 0 checked))

/-! #### Fixture 5 — the Iverson factor keeps its ORIGINAL all-factor index `1` through the new
contextual candidate conversions, exactly as both rendering modes already report it
(`iversonFactor 0 0 1`, asserted above). The read at factor index 0 is what makes the index
non-tautological: a reindexed read-only walk would report `0`. -/

#guard (match checkAssign idSigs idIversonAssign with
  | .error _ => false
  | .ok checked =>
      rejectedWith (.iversonFactor 0 0 1) (loweringToAffineTableCandidate idSigs 0 checked) &&
      rejectedWith (.iversonFactor 0 0 1) (loweringToEinsumCandidate idSigs 0 checked))

/-! #### Fixture 6 — a two-step plan whose step 1 (not step 0) has the Boolean destination. The
rejection must name step `1`: the outer graph index, not "the first assignment" (`0`) and not the
first Boolean thing seen. -/

def mixedBoolDestSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 }
   , { shape := #[3], dtype := .bool } ]

def mixedRead12 : ReadPlan :=
  { sourceSlot := 1, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[3], oobPolicy := .zeroPad }

/-- Step 1: `Z[i] := Y[i]` into the Boolean slot 2, under the Boolean algebra (both must change
    together or `checkAssign` would reject the step before the JAX gate ran). -/
def mixedBoolDestAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 2, outputShape := #[3]
  , terms := #[{ iterationShape := #[3], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read mixedRead12] }]
  , algebra := admittedAlgebraBool }

def mixedBoolDestRaw : RawEvalPlan :=
  { tensorSigs := mixedBoolDestSigs, inputSlots := #[0]
  , steps := #[PlanStep.assign idAssign, PlanStep.assign mixedBoolDestAssign] }

def mixedBoolDestPrepared? : Option PreparedPlan :=
  preparedOf mixedBoolDestRaw #[{ name := "x", slot := 0 }]
    #[{ name := "y", slot := 1 }, { name := "z", slot := 2 }]

#guard (match checkPlan mixedBoolDestRaw with | .ok _ => true | .error _ => false)

#guard (match checkPlan mixedBoolDestRaw, mixedBoolDestPrepared? with
  | .ok checkedPlan, some prepared =>
      rejectedWith (.unsupportedDestDType 1 2 .bool) (lowerPlan checkedPlan) &&
      rejectedWith (.unsupportedSourceDType 1 0 0 .f64) (renderAffinePlanNamed prepared) &&
      rejectedWith (.unsupportedDestDType 1 2 .bool) (lowerCheckPlanToCandidate prepared)
  | _, _ => false)

/-! #### Fixture 11 — plan authority and standalone context attacks

(a) The plan-level conversion has NO caller table: it derives `PreparedPlan.plan.raw.tensorSigs`, so
the Boolean-source plan above cannot be validated by supplying a same-shape all-real substitute. The
guard is the rejection itself — a caller-selectable table (or a plan API that mapped its derived
table to all-`f64`) would make it accept. -/

def allRealSubstituteSigs : Array TensorSignature :=
  boolSourceSigs.map (fun sig => { sig with dtype := ScalarDType.f64 })

-- The substitute really is same-shape and all-real, so the attack is about AUTHORITY, not shape.
#guard allRealSubstituteSigs == idSigs

def testVariantBPlanAuthoritySubstitutionRejected : Bool :=
  match boolSourcePrepared? with
  | none => false
  | some prepared =>
      rejectedWith boolSourceError (lowerCheckPlanToCandidate prepared) &&
      rejectedWith boolSourceError (generateNamed .einsumOnly prepared)

#guard testVariantBPlanAuthoritySubstitutionRejected

/-! (b) A standalone all-real table whose SHAPES do not match the assignment is rejected by the
re-run `checkAssign`, not silently consulted for its dtype tags. Every standalone entry does this. -/

def mismatchedShapeSigs : Array TensorSignature :=
  #[ { shape := #[4], dtype := .f64 }, { shape := #[3], dtype := .f64 } ]

private def contextError : JaxCodegenError :=
  .invalidSignatureContext 0 (.sourceShapeMismatch 0 0 #[3] #[4])

#guard (match checkAssign idSigs idAssign with
  | .error _ => false
  | .ok checked =>
      rejectedWith contextError (lowerAssign mismatchedShapeSigs 0 checked) &&
      rejectedWith contextError (renderAffineAssign mismatchedShapeSigs checked) &&
      rejectedWith contextError (loweringToAffineTableCandidate mismatchedShapeSigs 0 checked) &&
      rejectedWith contextError (loweringToEinsumCandidate mismatchedShapeSigs 0 checked))

/-! (c) A two-step plan whose Boolean READ is only at step 1. Step 0 is fully supported, so a
per-step decision that cached or reused step 0's context/result would accept the plan; the located
rejection must name step 1. -/

def step1BoolSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 }
   , { shape := #[3], dtype := .bool }, { shape := #[3], dtype := .f64 } ]

def boolRead2 : ReadPlan :=
  { sourceSlot := 2, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[3], oobPolicy := .zeroPad }

def step1BoolAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 3, outputShape := #[3]
  , terms := #[{ iterationShape := #[3], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read boolRead2] }]
  , algebra := admittedAlgebra }

def step1BoolRaw : RawEvalPlan :=
  { tensorSigs := step1BoolSigs, inputSlots := #[0, 2]
  , steps := #[PlanStep.assign idAssign, PlanStep.assign step1BoolAssign] }

def step1BoolPrepared? : Option PreparedPlan :=
  preparedOf step1BoolRaw #[{ name := "x", slot := 0 }, { name := "v", slot := 2 }]
    #[{ name := "y", slot := 1 }, { name := "w", slot := 3 }]

#guard (match checkPlan step1BoolRaw with | .ok _ => true | .error _ => false)

-- The exact locator: step 1, term 0, factor 0, `bool` — step and slot cannot be confused (the
-- Boolean slot is 2, the step is 1, and the term/factor are both 0).
#guard (match checkPlan step1BoolRaw, step1BoolPrepared? with
  | .ok checkedPlan, some prepared =>
      rejectedWith (.unsupportedSourceDType 1 0 0 .bool) (lowerPlan checkedPlan) &&
      accepted (renderAffinePlanPositional checkedPlan) &&
      rejectedWith (.unsupportedSourceDType 1 0 0 .bool) (generateForward prepared) &&
      rejectedWith (.unsupportedSourceDType 1 0 0 .bool) (lowerCheckPlanToCandidate prepared)
  | _, _ => false)

/-! ### Task 4.5 re-review — the einsum emitter's TERM-level preconditions, both halves agreeing

The validator half of these three fixtures lives in `test/Eval/Plan/ExecutableTest.lean` (fixture
12). What is exercised HERE is the emitter half plus the agreement itself: each assignment is
checked, `lowerAssign` rejects it with its located error, and `validateEinsum` — which used to
certify all three — now rejects the corresponding candidate too. Before the fix, every
`einsumRenderAgrees` call below returned `false` on its `validateEinsum` conjunct while the located
emitter rejection already held, which is exactly the validator/emitter disagreement the re-review
reproduced (`validator=accepted; emitter=rejected emptyTerm 0 0`). -/

/-- `lowerAssign` rejects with exactly `expected` AND `validateEinsum` rejects the candidate the
    conversion builds for the same assignment: agreement, not merely two rejections. -/
private def einsumRenderAgrees (sigs : Array TensorSignature) (a : AssignPlan)
    (expected : JaxCodegenError) : Bool :=
  match checkAssign sigs a with
  | .error _ => false
  | .ok checked =>
      rejectedWith expected (lowerAssign sigs 0 checked) &&
      (match loweringToEinsumCandidate sigs 0 checked with
       | .error _ => false  -- the conversion itself is total here; the VALIDATOR must be the gate
       | .ok candidate => !(validateEinsum sigs candidate))

/-- …and the mirror image: `lowerAssign` renders it and `validateEinsum` accepts the same
    conversion's candidate. The acceptance siblings are what keep the guards above from being
    satisfiable by a validator that simply rejects everything. -/
private def einsumRenderAgreesAccepted (sigs : Array TensorSignature) (a : AssignPlan) : Bool :=
  match checkAssign sigs a with
  | .error _ => false
  | .ok checked =>
      (match lowerAssign sigs 0 checked with | .ok _ => true | .error _ => false) &&
      (match loweringToEinsumCandidate sigs 0 checked with
       | .error _ => false
       | .ok candidate => validateEinsum sigs candidate)

-- (a) Factor-free term: `.emptyTerm 0 0` — the case the re-review reproduced.
def scalarSigs : Array TensorSignature :=
  #[ { shape := #[], dtype := .f64 }, { shape := #[], dtype := .f64 } ]

def scalarRead : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[], bias := #[] }
  , sourceShape := #[], oobPolicy := .zeroPad }

def factorFreeAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[]
  , terms := #[{ iterationShape := #[], contextPos := #[], outputPos := #[], reductionPos := #[]
               , factors := #[] }]
  , algebra := admittedAlgebra }

def scalarFactorAssign : AssignPlan :=
  { factorFreeAssign with
    terms := #[{ factorFreeAssign.terms[0]! with factors := #[.read scalarRead] }] }

#guard einsumRenderAgrees scalarSigs factorFreeAssign (.emptyTerm 0 0)
#guard einsumRenderAgreesAccepted scalarSigs scalarFactorAssign

-- The affine mode still renders the factor-free term (empty factor list), so the tightening is
-- einsum-scoped: the plan-level path and the corpus route through `affineReference`.
#guard (match checkAssign scalarSigs factorFreeAssign with
  | .error _ => false
  | .ok checked => (match renderAffineAssign scalarSigs checked with
      | .ok _ => true | .error _ => false))

-- (b) Uncovered iteration position: `Y[i] := Σ_j V[i]` leaves position 1 on no operand.
def covSigs : Array TensorSignature :=
  #[ { shape := #[2, 2], dtype := .f64 }, { shape := #[2], dtype := .f64 }
   , { shape := #[2], dtype := .f64 } ]

def vecRead : ReadPlan :=
  { sourceSlot := 1, map := { coeffs := #[#[1, 0]], bias := #[0] }
  , sourceShape := #[2], oobPolicy := .zeroPad }

def matRead : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1, 0], #[0, 1]], bias := #[0, 0] }
  , sourceShape := #[2, 2], oobPolicy := .zeroPad }

def uncoveredAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 2, outputShape := #[2]
  , terms := #[{ iterationShape := #[2, 2], contextPos := #[], outputPos := #[0]
               , reductionPos := #[1], factors := #[.read vecRead] }]
  , algebra := admittedAlgebra }

def coveredAssign : AssignPlan :=
  { uncoveredAssign with
    terms := #[{ uncoveredAssign.terms[0]! with factors := #[.read matRead] }] }

#guard einsumRenderAgrees covSigs uncoveredAssign (.uncoveredPosition 0 0 1)
#guard einsumRenderAgreesAccepted covSigs coveredAssign

-- (c) Label-table overflow: rank 27 > `labelTable.size`, every position covered, every row an exact
-- single-`1` projection — only the rank separates it from the accepted rank-26 sibling.
def wideShape (rank : Nat) : Array Nat := Array.replicate rank 1

def wideRow (rank p : Nat) : Array Int :=
  (List.range rank).toArray.map (fun q => if q == p then 1 else 0)

def wideRead (rank : Nat) : ReadPlan :=
  { sourceSlot := 0
  , map := { coeffs := (List.range rank).toArray.map (wideRow rank)
           , bias := Array.replicate rank (0 : Int) }
  , sourceShape := wideShape rank, oobPolicy := .zeroPad }

def wideSigs (rank : Nat) : Array TensorSignature :=
  #[ { shape := wideShape rank, dtype := .f64 }, { shape := #[1], dtype := .f64 } ]

def wideAssign (rank : Nat) : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[1]
  , terms := #[{ iterationShape := wideShape rank, contextPos := #[], outputPos := #[0]
               , reductionPos := ((List.range rank).drop 1).toArray
               , factors := #[.read (wideRead rank)] }]
  , algebra := admittedAlgebra }

#guard einsumRenderAgrees (wideSigs 27) (wideAssign 27) (.rankTooLarge 0 0 27)
#guard einsumRenderAgreesAccepted (wideSigs 26) (wideAssign 26)

/-! ### Whole-branch review — label extents: the public einsum lowering must not emit a program it
does not mean

A zero-padded read whose source extent (2) is smaller than its own iteration extent (3) is a
checked, Dense-executable assignment (`ExecutableTest`'s fixture 13 pins the three-element
zero-padded Dense result). The einsum string it lowers to, `a->a`, is perfectly well-formed — but
`jnp.einsum` takes label `a`'s extent from the OPERAND, so the rendered kernel returns two elements
where Dense returns three. It is a DIFFERENT function.

Round 2 closed this at the evidence boundary only: `validateEinsum` refused to certify it while
`lowerAssign` still rendered it, a deliberate one-sided disagreement pinned here by a fixture named
`einsumRendersButNotCertified`. The whole-branch review ruled that insufficient — `lowerAssign` is
itself a public entry, and `generateForward`/the plan renderers reach emitted Python through it, so
returning the program at all hands a caller a semantically unsupported einsum. Both sides now reject,
through the SAME recomputation (`LeanNCD.Eval.Plan.einsumTermLabelExtents`, called by the emitter,
not copied), and the fixtures below pin the agreement plus the exact located emitter error.

The affine-reference mode still renders the mismatch, and must: its tables carry the zero-pad mask
explicitly, so it computes what the checked plan means. -/

/-- `lowerAssign` rejects with exactly `expected` AND `validateEinsum` rejects the candidate the
    conversion builds for the same assignment — `einsumRenderAgrees`, fixture 12's own agreement
    helper, reused unchanged for the extent rule. -/
def padSigs (srcExtent : Nat) : Array TensorSignature :=
  #[ { shape := #[srcExtent], dtype := .f64 }, { shape := #[3], dtype := .f64 } ]

def padRead (srcExtent : Nat) : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[srcExtent], oobPolicy := .zeroPad }

def padAssign (srcExtent : Nat) : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[3]
  , terms := #[{ iterationShape := #[3], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read (padRead srcExtent)] }]
  , algebra := admittedAlgebra }

-- The exact located rejection: term 0, factor 0, source dimension 0, iteration position 0, source
-- extent 2 against iteration extent 3 — and `validateEinsum` rejects the same conversion's candidate.
#guard einsumRenderAgrees (padSigs 2) (padAssign 2)
  (.labelExtentMismatch 0 0 0 0 0 2 (some 3))

-- …and the plan-level einsum entries inherit it, since every one routes each `.assign` step through
-- `lowerAssign`. `bit`-for-bit the same located cause, at step 0.
def padRaw : RawEvalPlan :=
  { tensorSigs := padSigs 2, inputSlots := #[0], steps := #[PlanStep.assign (padAssign 2)] }

def padPrepared? : Option PreparedPlan :=
  preparedOf padRaw #[{ name := "v", slot := 0 }] #[{ name := "y", slot := 1 }]

#guard (match checkPlan padRaw, padPrepared? with
  | .ok checkedPlan, some prepared =>
      rejectedWith (.labelExtentMismatch 0 0 0 0 0 2 (some 3)) (lowerPlan checkedPlan) &&
      rejectedWith (.labelExtentMismatch 0 0 0 0 0 2 (some 3)) (generateForward prepared) &&
      rejectedWith (.labelExtentMismatch 0 0 0 0 0 2 (some 3)) (generateNamed .einsumOnly prepared)
  | _, _ => false)

-- The exact-match sibling differs in exactly one number (the source extent) and renders `a->a` —
-- the SAME string the mismatch would have produced — so the rendering cannot be what separates
-- them; both halves accept it, and its plan renders end to end in einsum mode.
#guard einsumRenderAgreesAccepted (padSigs 3) (padAssign 3)

#guard (match checkAssign (padSigs 3) (padAssign 3) with
  | .error _ => false
  | .ok checked =>
      (match lowerAssign (padSigs 3) 0 checked with
       | .error _ => false
       | .ok nl => nl.terms.map (fun tl =>
           String.intercalate "," tl.factorSubscripts.toList ++ "->" ++ tl.outputSubscript)
             == #["a->a"]))

def padOkRaw : RawEvalPlan :=
  { tensorSigs := padSigs 3, inputSlots := #[0], steps := #[PlanStep.assign (padAssign 3)] }

def padOkPrepared? : Option PreparedPlan :=
  preparedOf padOkRaw #[{ name := "v", slot := 0 }] #[{ name := "y", slot := 1 }]

#guard (match padOkPrepared? with
  | some prepared => (match generateForward prepared with | .ok _ => true | .error _ => false)
  | none => false)

-- The affine mode still renders the mismatch (its tables carry the zero-pad mask explicitly), so
-- the tightening is einsum-scoped, exactly as for fixture 12's three preconditions.
#guard (match checkAssign (padSigs 2) (padAssign 2) with
  | .error _ => false
  | .ok checked => (match renderAffineAssign (padSigs 2) checked with
      | .ok _ => true | .error _ => false))

#guard (match padPrepared? with
  | some prepared => (match generateNamed .affineReference prepared with
      | .ok _ => true | .error _ => false)
  | none => false)

/-! ### Task 4.5 closure — a CONTEXTFUL assignment has no rendering in EITHER mode

The emission half of `test/Eval/Plan/ExecutableTest.lean`'s fixture 14. An `AssignPlan` with a
non-empty `contextShape` denotes a family of results indexed by a runtime context coordinate
(`Dense.runDenseAssignAt` binds it at every term's `contextPos`), and neither mode here has a kernel
parameter for that coordinate — nor did either notice: `einsumOnly` used to render the fixture below
as `a->` (the context position treated as an ordinary label and CONTRACTED away) and
`affineReference` used to emit its terms with no `context_pos` key at all, while Dense returns
`10` at context `0` and `20` at context `1`. Both are now the one located
`unsupportedContext` rejection from the shared gate, before any Python.

Unlike the Boolean/tropical/unary fixtures above, there is no plan-level half to assert: `checkPlan`
refuses a contextful top-level step outright (`topLevelContextNotEmpty`, pinned below), so no
`CheckedEvalPlan`/`PreparedPlan` naming one can be built for `lowerPlan`/`renderAffinePlanNamed`/
`generateNamed`/`lowerCheckPlanToCandidate` to be handed. Those entries are covered structurally
instead: each routes every `.assign` step through the same `requireJaxSupport` the standalone
entries below call, so they cannot drift apart. (A contextful assignment is legal only inside a scan
block, and every `.scan` step is already the located `unsupportedStep` rejection asserted above.) -/

def ctxSigs : Array TensorSignature :=
  #[ { shape := #[2], dtype := .f64 }, { shape := #[], dtype := .f64 } ]

def ctxRead : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[2], oobPolicy := .zeroPad }

/-- `Y[] := X[l]` at context coordinate `l`. -/
def ctxAssign : AssignPlan :=
  { contextShape := #[2], destinationSlot := 1, outputShape := #[]
  , terms := #[{ iterationShape := #[2], contextPos := #[0], outputPos := #[], reductionPos := #[]
               , factors := #[.read ctxRead] }]
  , algebra := admittedAlgebra }

/-- The context-free sibling: same read, same affine map, same source extent, same algebra — the one
    iteration position is classified `outputPos` instead of `contextPos`, which is what makes the
    destination `#[2]`-shaped instead of scalar. -/
def ctxFreeSigs : Array TensorSignature :=
  #[ { shape := #[2], dtype := .f64 }, { shape := #[2], dtype := .f64 } ]

def ctxFreeAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[2]
  , terms := #[{ iterationShape := #[2], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read ctxRead] }]
  , algebra := admittedAlgebra }

def ctxStore : Array DenseTensor :=
  #[ { shape := [2], data := #[10.0, 20.0] }, { shape := [], data := #[0.0] } ]

-- The checked backend admits both; only this backend rejects the contextful one.
#guard (match checkAssign ctxSigs ctxAssign with | .ok _ => true | .error _ => false)
#guard (match checkAssign ctxFreeSigs ctxFreeAssign with | .ok _ => true | .error _ => false)

private def ctxError : JaxCodegenError := .unsupportedContext 0 #[2]

-- Every standalone entry — both rendering modes and both candidate conversions — rejects with the
-- same located cause under the table the caller supplied as its semantic authority.
#guard (match checkAssign ctxSigs ctxAssign with
  | .error _ => false
  | .ok checked =>
      rejectedWith ctxError (lowerAssign ctxSigs 0 checked) &&
      rejectedWith ctxError (renderAffineAssign ctxSigs checked) &&
      rejectedWith ctxError (loweringToAffineTableCandidate ctxSigs 0 checked) &&
      rejectedWith ctxError (loweringToEinsumCandidate ctxSigs 0 checked))

-- The context-free sibling still renders in BOTH modes and is still certified through both
-- conversions, so the gate rejects the context, not the read.
#guard (match checkAssign ctxFreeSigs ctxFreeAssign with
  | .error _ => false
  | .ok checked =>
      (match lowerAssign ctxFreeSigs 0 checked with
       | .error _ => false
       | .ok nl => nl.terms.map (fun tl =>
           String.intercalate "," tl.factorSubscripts.toList ++ "->" ++ tl.outputSubscript)
             == #["a->a"]) &&
      (match renderAffineAssign ctxFreeSigs checked with | .ok _ => true | .error _ => false))

#guard einsumRenderAgreesAccepted ctxFreeSigs ctxFreeAssign

#guard (match checkAssign ctxFreeSigs ctxFreeAssign with
  | .error _ => false
  | .ok checked =>
      match loweringToAffineTableCandidate ctxFreeSigs 0 checked with
      | .error _ => false
      | .ok candidate =>
        match validateAndConstructKernel ctxFreeSigs (.affineTable candidate) with
        | .ok k => k.evidence == ExecutionEvidence.orderedReference64
        | .error _ => false)

-- Plan level: the contextful assignment cannot even be posed as a top-level step, while the
-- context-free sibling's plan renders and lowers end to end through the plan-level entries.
def ctxRaw : RawEvalPlan :=
  { tensorSigs := ctxSigs, inputSlots := #[0], steps := #[PlanStep.assign ctxAssign] }

#guard (match checkPlan ctxRaw with
  | .error e => e == PlanStepError.assign (.topLevelContextNotEmpty 0)
  | .ok _ => false)

def ctxFreeRaw : RawEvalPlan :=
  { tensorSigs := ctxFreeSigs, inputSlots := #[0], steps := #[PlanStep.assign ctxFreeAssign] }

def ctxFreePrepared? : Option PreparedPlan :=
  preparedOf ctxFreeRaw #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }]

#guard (match ctxFreePrepared? with
  | some prepared =>
      (match generateNamed .einsumOnly prepared with | .ok _ => true | .error _ => false) &&
      (match generateNamed .affineReference prepared with | .ok _ => true | .error _ => false) &&
      (match lowerCheckPlanToCandidate prepared with | .ok _ => true | .error _ => false)
  | none => false)

-- `buildAssignFixture` cannot emit a contextful fixture either, and fails BEFORE the render gate:
-- it Dense-runs at the empty context coordinate, which a contextful assignment rejects
-- (`validateContext`). The render gate itself is pinned directly by `renderAffineAssign` above; the
-- point here is that no driver can smuggle one in through the shared fixture builder.
#eval show IO Unit from do
  let outcome ← try
      let _ ← buildAssignFixture "ctxAssign" ctxSigs ctxAssign ctxStore
      pure "accepted"
    catch e => pure (toString e)
  unless (outcome.splitOn "Dense run failed").length == 2 do
    throw (IO.userError s!"buildAssignFixture did not reject the contextful assignment: {outcome}")

/-! ## f32 slice Task 2, fixtures 22-25: the JAX storage gates (re-pointed by F32-JAX)

Before slice F32-JAX this backend was reference64-only and refused every `.float32` checked plan
at every candidate/generator/renderer entry, before iterating nodes, validating prepared bindings,
or producing any text. Since F32-JAX the gate is mode-aware (`requireModeStorage`): `einsumOnly`
still refuses binary32 at every door; `affineReference` renders it under `orderedReference32`.

Fixture 22 uses a NONEMPTY f32 plan (`GraphCheckTest`'s fixture-6 graph, rebuilt locally — this
library cannot import the default-build test modules) and pins both halves, at the plan-level and
the standalone doors. Fixture 23 uses the ZERO-STEP, all-input plan, where per-node checks are
vacuous and the empty fold is the plan's own claim (`orderedReference32`). Fixture 24 rebuilds
fixture 23 with an out-of-range materialized binding, now reaching `invalidBindings`. Fixture 25
feeds fixture 23's valid plan to every remaining renderer/generator. -/

/-- Fixture 22's donor: the one-node f32 graph `Y[i] := X[i]`, `i : 2` — `GraphCheckTest`'s
    `f32OneNodePlan`, rebuilt here field for field. -/
def f32OneNodeSigs : Array TensorSignature :=
  #[ { shape := #[2], dtype := .f32 }, { shape := #[2], dtype := .f32 } ]

def f32OneNodeAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[2]
  , terms := #[{ iterationShape := #[2], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }
                                    , sourceShape := #[2], oobPolicy := .zeroPad }] }]
  , algebra := admittedAlgebraF32 }

def f32OneNodeRaw : RawEvalPlan :=
  { tensorSigs := f32OneNodeSigs, inputSlots := #[0]
  , steps := #[PlanStep.assign f32OneNodeAssign] }

def f32NonemptyPrepared? : Option PreparedPlan :=
  preparedOf f32OneNodeRaw #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }]

/-- Fixture 23's donor: `ExecutableTest.idRaw`'s shape with its only step removed and both slots
    turned into inputs, retagged f32 throughout. Zero steps, so nothing per-node can reject it. -/
def f32ZeroStepRaw : RawEvalPlan :=
  { tensorSigs := #[ { shape := #[3], dtype := .f32 }, { shape := #[3], dtype := .f32 } ]
  , inputSlots := #[0, 1], steps := #[] }

def f32ZeroStepPrepared? : Option PreparedPlan :=
  preparedOf f32ZeroStepRaw #[{ name := "x", slot := 0 }, { name := "y", slot := 1 }] #[]

/-- Fixture 24's donor: fixture 23 with an out-of-range materialized binding, which
    `checkPreparedBindings` rejects as `materializedSlot (.slotOutOfRange 99 2)`. -/
def f32BadBindingPrepared? : Option PreparedPlan :=
  preparedOf f32ZeroStepRaw #[{ name := "x", slot := 0 }, { name := "y", slot := 1 }]
    #[{ name := "z", slot := 99 }]

-- The zero-step f32 plan really does check, and really does record `.float32` — otherwise every
-- rejection below would be vacuous.
#guard (match f32ZeroStepPrepared? with
  | some p => p.plan.storageKind == LeanNCD.StorageKind.float32
  | none => false)

-- ... and its binding sidecar really is valid, so fixture 23's rejections are not disguised
-- `invalidBindings`.
#guard (match f32ZeroStepPrepared? with
  | some p => (checkPreparedBindings p).toOption.isSome
  | none => false)

def codegenErr (r : Except JaxCodegenError String) : Option JaxCodegenError :=
  match r with | .error e => some e | .ok _ => none

/-! ### Fixture 22 (re-pointed by F32-JAX): the gate is MODE-AWARE

The nonempty f32 plan `Y[i] := X[i]`. Every `einsumOnly` door still refuses it with the storage
error — plan-level (`generateForward`, `generateNamed .einsumOnly`, `lowerPlan`,
`renderInputConstants`) AND standalone (`lowerAssign`, `loweringToEinsumCandidate`). The standalone
pair is the door that needs its OWN reason now: the support policy admits binary32, so without
`requireModeStorage .einsumOnly` there, nothing would stop a binary32 assignment reaching
`jnp.einsum`. Every `affineReference` door renders it, and the candidate carries
`orderedReference32`. -/

def f32NonemptyInputs : HashMap String DenseTensor :=
  HashMap.ofList [("x", { shape := [2], data := #[1.0, 2.0] })]

/-- The f32 plan's single checked assignment, and the plan's own table (the plan-level authority). -/
def f32NonemptyAssign? : Option (Array TensorSignature × CheckedAssignPlan) :=
  match f32NonemptyPrepared? with
  | some p =>
      match p.plan.checkedNodes[0]? with
      | some (CheckedPlanStepEvidence.assign a) => some (p.plan.raw.tensorSigs, a)
      | _ => none
  | none => none

#guard (match f32NonemptyPrepared? with
  | some p =>
      codegenErr (generateForward p) == some (.unsupportedStorageKind .float32) &&
      codegenErr (generateNamed .einsumOnly p) == some (.unsupportedStorageKind .float32) &&
      codegenErr (renderInputConstants p f32NonemptyInputs)
        == some (.unsupportedStorageKind .float32) &&
      (match lowerPlan p.plan with
       | .error e => e == .unsupportedStorageKind .float32
       | .ok _ => false)
  | none => false)

-- The standalone einsum doors, refused for the storage kind ALONE: the same assignment passes the
-- support policy (`requireJaxSupport` is `.ok`) and renders through the standalone affine door.
#guard (match f32NonemptyAssign? with
  | some (sigs, a) =>
      (match requireJaxSupport sigs 0 a with | .ok _ => true | .error _ => false) &&
      (match lowerAssign sigs 0 a with
       | .error e => e == .unsupportedStorageKind .float32
       | .ok _ => false) &&
      (match loweringToEinsumCandidate sigs 0 a with
       | .error e => e == .unsupportedStorageKind .float32
       | .ok _ => false) &&
      (match renderAffineAssign sigs a with | .ok _ => true | .error _ => false) &&
      (match loweringToAffineTableCandidate sigs 0 a with | .ok _ => true | .error _ => false)
  | none => false)

-- Every affine door renders the f32 plan; the plan-level candidate is `orderedReference32`, and the
-- production executable validator accepts it with the same claim.
#guard (match f32NonemptyPrepared? with
  | some p =>
      (match renderAffinePlanNamed p with | .ok _ => true | .error _ => false) &&
      (match renderAffinePlanPositional p.plan with | .ok _ => true | .error _ => false) &&
      (match generateNamed .affineReference p with | .ok _ => true | .error _ => false) &&
      (match lowerCheckPlanToCandidate p with
       | .ok c =>
           c.evidence == .orderedReference32 &&
           (match validateAndConstructExecutable c with
            | .ok e => e.evidence == .orderedReference32
            | .error _ => false)
       | .error _ => false)
  | none => false)

-- The f32 affine render is byte-identical to the f64 sibling's: the tables are dtype-free, so the
-- binary32 claim rests entirely on the runtime folding in the inputs' own precision.
def f64OneNodeRaw : RawEvalPlan :=
  { f32OneNodeRaw with tensorSigs := f32OneNodeSigs.map (fun s => { s with dtype := .f64 })
                     , steps := #[PlanStep.assign { f32OneNodeAssign with algebra := admittedAlgebra }] }

#guard (match f32NonemptyPrepared?,
              preparedOf f64OneNodeRaw #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }] with
  | some p32, some p64 =>
      p64.plan.storageKind == .float64 &&
      (renderAffinePlanNamed p32).toOption == (renderAffinePlanNamed p64).toOption &&
      (renderAffinePlanNamed p64).toOption.isSome
  | _, _ => false)

/-! ### Fixture 23 (re-pointed by F32-JAX): the zero-step, all-input plan gets ITS OWN claim

`lowerCheckPlanToCandidate` on this plan has no node to visit; the empty fold is the plan's own
reference claim, `orderedReference32` — never `orderedReference64`. -/

#guard (match f32ZeroStepPrepared? with
  | some p =>
      (match lowerCheckPlanToCandidate p with
       | .ok c => c.evidence == .orderedReference32
       | .error _ => false)
  | none => false)

/-! ### Fixture 24 (re-pointed by F32-JAX): binding validation is not skipped for binary32

Same zero-step plan with a materialized binding naming slot 99 over a two-slot table: the affine
door now reaches `checkPreparedBindings` and reports the SAME located cause as the binary64
control below. -/

#guard (match f32BadBindingPrepared? with
  | some p =>
      (match lowerCheckPlanToCandidate p with
       | .error e => e == .invalidBindings (.materializedSlot (.slotOutOfRange 99 2))
       | .ok _ => false)
  | none => false)

-- Control: the SAME out-of-range binding over a BINARY64 zero-step plan reports `invalidBindings`.
def f64ZeroStepRaw : RawEvalPlan :=
  { tensorSigs := #[ { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 } ]
  , inputSlots := #[0, 1], steps := #[] }

#guard (match preparedOf f64ZeroStepRaw
      #[{ name := "x", slot := 0 }, { name := "y", slot := 1 }] #[{ name := "z", slot := 99 }] with
  | some p =>
      (match lowerCheckPlanToCandidate p with
       | .error e => e == .invalidBindings (.materializedSlot (.slotOutOfRange 99 2))
       | .ok _ => false)
  | none => false)

/-! ### Fixture 25 (re-pointed by F32-JAX): the zero-step plan through every renderer

Every `einsumOnly` door still refuses the zero-step f32 plan — the case where no per-node check
exists, so only the plan-level `requireModeStorage .einsumOnly` can — and every `affineReference`
door renders it. -/

def f32ZeroStepInputs : HashMap String DenseTensor :=
  HashMap.ofList [("x", { shape := [3], data := #[1.0, 2.0, 3.0] })
                 , ("y", { shape := [3], data := #[4.0, 5.0, 6.0] })]

#guard (match f32ZeroStepPrepared? with
  | some p =>
      codegenErr (generateForward p) == some (.unsupportedStorageKind .float32) &&
      codegenErr (generateNamed .einsumOnly p) == some (.unsupportedStorageKind .float32) &&
      codegenErr (renderInputConstants p f32ZeroStepInputs)
        == some (.unsupportedStorageKind .float32) &&
      (match renderAffinePlanNamed p with | .ok _ => true | .error _ => false) &&
      (match renderAffinePlanPositional p.plan with | .ok _ => true | .error _ => false) &&
      (match generateNamed .affineReference p with | .ok _ => true | .error _ => false)
  | none => false)

-- Control: the binary64 zero-step sibling with a well-formed sidecar renders and lowers in both
-- modes, so none of the einsum refusals above is refusing the zero-step SHAPE.
#guard (match preparedOf f64ZeroStepRaw
      #[{ name := "x", slot := 0 }, { name := "y", slot := 1 }] #[] with
  | some p =>
      (match renderAffinePlanPositional p.plan with | .ok _ => true | .error _ => false) &&
      (match generateForward p with | .ok _ => true | .error _ => false) &&
      (match lowerCheckPlanToCandidate p with
       | .ok c => c.evidence == .orderedReference64
       | .error _ => false)
  | none => false)

/-! ### F32-JAX: the remaining binary32 cells, each a retag of its binary64 donor

`retag32Sigs` turns every `f64` slot `f32` (a `bool` slot stays `bool`); `retag32Assign` swaps the
binary64 sum-product for `admittedAlgebraF32`. Nothing else changes, so each fixture below differs
from its donor in the storage kind ALONE. Every `einsumOnly` door refuses each of them with the
storage error first (`requireModeStorage` precedes the support gate); the `affineReference`
outcome is the donor's own. -/

def retag32Sigs (sigs : Array TensorSignature) : Array TensorSignature :=
  sigs.map (fun s => if s.dtype == .f64 then { s with dtype := .f32 } else s)

def retag32Assign (a : AssignPlan) : AssignPlan := { a with algebra := admittedAlgebraF32 }

def retag32Raw (raw : RawEvalPlan) : RawEvalPlan :=
  { raw with tensorSigs := retag32Sigs raw.tensorSigs
           , steps := raw.steps.map (fun s => match s with
               | .assign a => .assign (retag32Assign a)
               | s => s) }

private def f32StorageError : JaxCodegenError := .unsupportedStorageKind .float32

/-- Bool SOURCE (clone `boolSourceRaw`): a binary32 graph, so the plan records `.float32`; the affine
    door reports the donor's located `unsupportedSourceDType 0 0 0 .bool`. -/
def f32BoolSourcePrepared? : Option PreparedPlan :=
  preparedOf (retag32Raw boolSourceRaw) #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }]

#guard (match f32BoolSourcePrepared? with
  | some p =>
      p.plan.storageKind == .float32 &&
      accepted (generateNamed .affineReference p) &&
      accepted (renderAffinePlanPositional p.plan) &&
      rejectedWith (.unsupportedSourceDType 0 0 0 .bool) (lowerCheckPlanToCandidate p) &&
      rejectedWith f32StorageError (generateNamed .einsumOnly p)
  | none => false)

/-- Iverson factor (clone `idIversonRaw`): the affine door ACCEPTS it (the JAX Iverson lift); the candidate
    conversion keeps the refusal at the ORIGINAL all-factor index `1`. -/
def f32IversonPrepared? : Option PreparedPlan :=
  preparedOf (retag32Raw idIversonRaw) #[{ name := "x", slot := 0 }] #[{ name := "y", slot := 1 }]

#guard (match f32IversonPrepared? with
  | some p =>
      p.plan.storageKind == .float32 &&
      accepted (generateNamed .affineReference p) &&
      rejectedWith (.iversonFactor 0 0 1) (lowerCheckPlanToCandidate p) &&
      rejectedWith f32StorageError (generateNamed .einsumOnly p)
  | none => false)

/-- Contextful assignment (clone `ctxAssign`), through the standalone doors that are the only way a
    contextful assignment reaches this backend (`checkPlan` refuses a contextful top-level step). -/
def f32CtxSigs : Array TensorSignature := retag32Sigs ctxSigs
def f32CtxAssign : AssignPlan := retag32Assign ctxAssign

#guard (match checkAssignF32 f32CtxSigs f32CtxAssign with
  | .error _ => false
  | .ok checked =>
      checked.storageKind == .float32 &&
      rejectedWith ctxError (renderAffineAssign f32CtxSigs checked) &&
      rejectedWith ctxError (loweringToAffineTableCandidate f32CtxSigs 0 checked) &&
      rejectedWith f32StorageError (lowerAssign f32CtxSigs 0 checked) &&
      rejectedWith f32StorageError (loweringToEinsumCandidate f32CtxSigs 0 checked))

/-- Zero-pad label-extent mismatch (clone `padAssign 2`): `einsumOnly` refuses it for the storage
    kind (before it could reach `labelExtentMismatch`), `affineReference` renders it and its kernel
    validates as `orderedReference32`. Executed bit-exactly in Python by `EvalPlanAffineSmoke32`'s
    standalone-assign route (`f32Pad`). -/
def f32PadSigs : Array TensorSignature := retag32Sigs (padSigs 2)
def f32PadAssign : AssignPlan := retag32Assign (padAssign 2)

#guard (match checkAssignF32 f32PadSigs f32PadAssign with
  | .error _ => false
  | .ok checked =>
      rejectedWith f32StorageError (lowerAssign f32PadSigs 0 checked) &&
      (match renderAffineAssign f32PadSigs checked with | .ok _ => true | .error _ => false) &&
      (match loweringToAffineTableCandidate f32PadSigs 0 checked with
       | .error _ => false
       | .ok c => match validateAndConstructKernel f32PadSigs (.affineTable c) with
           | .ok k => k.evidence == .orderedReference32
           | .error _ => false))

-- Donor: B5's declared interleaving geometry, kept local to the experiment.
def b5ScatterScheduled : ScheduledProgram :=
  let i : AxisSpec := { name := "i", uid := 0, kind := .nat }
  let k : AxisSpec := { name := "k", uid := 1, kind := .nat }
  { decls := [.axis i (some 2), .axis k (some 4),
      .typedTensor .f64 "A" [i], .typedTensor .f64 "B" [i], .typedTensor .f64 "S" [k]]
  , stmts := [
      .plain (.scatter "S" [.affine (.scale 2 i)]
        { body := { terms := [{ factors := [.read "A" [.axis i]] }] }, nonlin := .identity }),
      .plain (.scatter "S" [.affine (.affine 1 [(2, i)])]
        { body := { terms := [{ factors := [.read "B" [.axis i]] }] }, nonlin := .identity })]
  , env := {}, extNames := insert "A" (insert "B" ∅)
  , explicitSizes := (({} : HashMap UID Nat).insert 0 2).insert 1 4 }
def b5ScatterInputs : HashMap String DenseTensor :=
  ({} : HashMap String DenseTensor).insert "A" ⟨[2], #[-5, -2]⟩
    |>.insert "B" ⟨[2], #[-7, -3]⟩
def b5ScatterPrepared : Option PreparedPlan :=
  (prepareEvalPlan b5ScatterScheduled (InputSignature.ofDenseInputs b5ScatterInputs)).toOption

#eval b5ScatterPrepared.map fun p => p.plan.raw.steps.map fun
  | .scatter _ => "scatter"
  | .assign _ => "assign"
  | _ => "other"
-- (einsum refusal pin; since the JAX scatter slice only `einsumOnly` refuses, see section 10.)
#eval b5ScatterPrepared.map fun p => match lowerPlan p.plan with
  | .error e => reprStr e
  | .ok _ => "accepted"

def b5ScatterRejectedBeforeEmission : Bool :=
  match b5ScatterPrepared with
  | none => false
  | some p =>
      let kinds := p.plan.raw.steps.map fun
        | .scatter _ => "scatter"
        | .assign _ => "assign"
        | _ => "other"
      kinds == #["scatter", "scatter", "assign"] &&
      match lowerPlan p.plan, generateForward p with
      | .error (.unsupportedStep 0), .error (.unsupportedStep 0) => true
      | _, _ => false
run_cmd do
  unless b5ScatterRejectedBeforeEmission do
    throwError "B5 prepared scatter: lowerPlan and generateForward must reject actual scatter node 0 before emission"


/-! ## 10. Scatter rendering (JAX scatter slice, ordered mode)

`b5ScatterScheduled` above is the donor: a B5 group, i.e. prepared nodes `[scatter, scatter, assign]`
(two writers into private slots, then the collector assignment). `affineReference` now RENDERS the
scatters (`renderScatterNode`); `einsumOnly` still refuses node 0 (asserted above). -/

/-- The prepared plan's checked scatter payloads, with their node indices, in graph order. -/
def b5Scatters : Array (Nat × CheckedScatterPlan) :=
  match b5ScatterPrepared with
  | none => #[]
  | some p => (p.plan.checkedNodes.mapIdx fun ni n => (ni, n)).filterMap fun (ni, n) =>
      match n with
      | .scatter s => some (ni, s)
      | _ => none

/-- First checked scatter of the donor, with its node index and the plan's signature table. -/
def b5FirstScatter : Option (Nat × CheckedScatterPlan × Array TensorSignature) :=
  match b5ScatterPrepared, b5Scatters[0]? with
  | some p, some (ni, s) => some (ni, s, p.plan.raw.tensorSigs)
  | _, _ => none

-- Placement tables, observed from a real run (`#eval` over this donor: scatter 0 `S[2*i]` -> flat
-- cells 0,2; scatter 1 `S[2*i+1]` -> 1,3, both over destination extent 4), in source-coordinate order.
#guard b5Scatters.map (fun (ni, s) => (ni, s.plan.destShape, (buildScatterPlacement ni s.plan).toOption))
  == #[(0, #[4], some #[0, 2]), (1, #[4], some #[1, 3])]

-- `affineReference` renders the whole B5 plan: two scatter records then the collector assignment,
-- the private slots 2 and 3 NOT among the materialized names (only `S`, slot 4).
#guard (match b5ScatterPrepared with
  | none => false
  | some p => match renderAffinePlanNamed p with
    | .error _ => false
    | .ok t => (t.splitOn "\"kind\": \"scatter\"").length == 3 &&
        (t.splitOn "\"dest_flat_index\": [0, 2]").length == 2 &&
        (t.splitOn "\"dest_flat_index\": [1, 3]").length == 2 &&
        (t.splitOn "\"materialized\": [(\"S\", 4)]").length == 2)

-- The other two doors stay shut for a scatter: `einsumOnly` (no scatter form) and the evidence
-- candidate (no `JaxKernelCandidate` carries a placement map).
#guard (match b5ScatterPrepared with
  | none => false
  | some p =>
    (match generateNamed .einsumOnly p with | .error (.unsupportedStep 0) => true | _ => false) &&
    (match lowerCheckPlanToCandidate p with | .error (.unsupportedStep 0) => true | _ => false))

-- Fail-loud backstop on a hand-built out-of-range placement (unreachable for a checked plan):
-- clone `b5FirstScatter`'s raw plan, change `outBias` only (`#[0]` -> `#[10]`, then `#[-1]`).
#guard (match b5FirstScatter with
  | none => false
  | some (ni, s, _) =>
    (match buildScatterPlacement ni { s.plan with outBias := #[10] } with
     | .error (.scatterPlacementOutOfRange 0 [10] [0]) => true | _ => false) &&
    (match buildScatterPlacement ni { s.plan with outBias := #[-1] } with
     | .error (.scatterPlacementOutOfRange 0 [-1] [0]) => true | _ => false))

-- The scatter support gate grades the compute half: clone the donor's checked scatter, change the
-- compute algebra only (max-plus) and re-check. Tropical scatter is ADMITTED (the render path passes
-- `.booleanReach`); this was a `.unsupportedAlgebra 0` refusal while scatter support was `.realOnly`.
#guard (match b5FirstScatter with
  | none => false
  | some (ni, s, sigs) =>
    match checkScatter sigs { s.plan with compute := { s.plan.compute with algebra := admittedAlgebraMax } } with
    | .error _ => false
    | .ok cs => match requireJaxScatterSupport sigs ni cs with
        | .ok () => true
        | _ => false)

-- END-TO-END compute-half gate (found by mutation JS-T1-05: removing the gate from the renderer
-- survived the direct `requireJaxScatterSupport` guard above): clone the donor's raw plan, change the
-- FIRST scatter's compute algebra only (max-plus), re-check, and render the plan. The tropical scatter
-- now RENDERS (it was `.unsupportedAlgebra 0` while scatter support was `.realOnly`): its record carries
-- the algebra/semantics fields (observed from a real render), and the other scatter and the collector,
-- which stay real, carry none.
#guard (match b5ScatterPrepared with
  | none => false
  | some p =>
    match p.plan.raw.steps[0]? with
    | some (PlanStep.scatter s) =>
        let tropical : PlanStep :=
          PlanStep.scatter { s with compute := { s.compute with algebra := admittedAlgebraMax } }
        let raw : RawEvalPlan := { p.plan.raw with steps := p.plan.raw.steps.set! 0 tropical }
        match checkPlan raw with
        | .ok c => (match renderAffinePlanPositional c with
                    | .ok t =>
                        (t.splitOn "\"algebra\"").length == 2 &&
                        (t.splitOn "\"algebra\": \"max_plus\", \"semantics\": \"ordered_max_plus_v1\", \"dest_shape\": [4], \"dest_flat_index\": [0, 2]").length == 2
                    | .error _ => false)
        | .error _ => false
    | _ => false)

-- The min-plus twin of the scatter support guard above (the max-plus compute clone): tropical
-- scatter is ADMITTED in BOTH directions (the render path passes `.booleanReach`), like the assignment
-- renderers; one shared gate, so the twin differs from the max-plus guard above only in the algebra.
#guard (match b5FirstScatter with
  | none => false
  | some (ni, s, sigs) =>
    match checkScatter sigs { s.plan with compute := { s.plan.compute with algebra := admittedAlgebraMin } } with
    | .error _ => false
    | .ok cs => match requireJaxScatterSupport sigs ni cs with
        | .ok () => true
        | _ => false)

/-! ## 11. Pointwise and axiswise rendering (JAX pointwise slice, tolerance-compared)

`affineReference` now RENDERS `.pointwise`/`.axiswise` steps (`renderPointwiseNode`/
`renderAxiswiseNode`); `einsumOnly` and the evidence door (`lowerCheckPlanToCandidate`) still refuse
them (the three Slice 5 guards above are unchanged). -/

def ntSigs64 (shape : Array Nat) : Array TensorSignature :=
  #[ { shape := shape, dtype := .f64 }, { shape := shape, dtype := .f64 } ]

/-- Input slot 0, one pointwise relu step 0 -> 1 over `[3]`. -/
def ntPointwiseRaw : RawEvalPlan :=
  { tensorSigs := ntSigs64 #[3], inputSlots := #[0]
  , steps := #[PlanStep.pointwise { sourceSlot := 0, destinationSlot := 1, shape := #[3], fn := .relu }] }

/-- Causal mask over the local output coordinate `[q, s]`: `s <= q`. -/
def causalMask : PosBoolExpr :=
  .rel .le (.affine ⟨#[0, 1], 0⟩) (.affine ⟨#[1, 0], 0⟩)

def causalStep : RawAxiswisePlan :=
  { sourceSlot := 0, destinationSlot := 1, shape := #[3, 3], axisPos := 1, fn := .softmax
  , mask := some causalMask }

def ntCausalRaw : RawEvalPlan :=
  { tensorSigs := ntSigs64 #[3, 3], inputSlots := #[0], steps := #[PlanStep.axiswise causalStep] }

def ntPlainRaw : RawEvalPlan :=
  { tensorSigs := ntSigs64 #[2, 3], inputSlots := #[0]
  , steps := #[PlanStep.axiswise { sourceSlot := 0, destinationSlot := 1, shape := #[2, 3]
                                  , axisPos := 0, fn := .l2normalize }] }

def ntRender (raw : RawEvalPlan) : Option String :=
  match checkPlan raw with
  | .ok c => (renderAffinePlanPositional c).toOption
  | .error _ => none

def ntPrepared (raw : RawEvalPlan) (shapeSlots : Array TensorSlot) : Option PreparedPlan :=
  match checkPlan raw with
  | .error _ => none
  | .ok c => match checkBindings raw.inputSlots #[{ name := "x", slot := 0 }] with
    | .error _ => none
    | .ok requiredInputs =>
        some { plan := c
             , bindings := { requiredInputs
                           , materializedNames := shapeSlots.map (fun slot => { name := "out", slot }) }
             , warnings := [] }

-- Record text, observed from a real run (`#eval ntRender …`): a pointwise node …
#guard ntRender ntPointwiseRaw ==
  some "{\"num_slots\": 2, \"input_slots\": [0], \"nodes\": [{\"kind\": \"pointwise\", \"source\": 0, \"dest\": 1, \"shape\": [3], \"fn\": \"relu\"}]}"

-- … a MASKED axiswise node: the include table is the causal `s <= q` mask, row-major over `[3, 3]`
-- (row q = 0 keeps only s = 0, q = 1 keeps s <= 1, q = 2 keeps all) …
#guard ntRender ntCausalRaw ==
  some "{\"num_slots\": 2, \"input_slots\": [0], \"nodes\": [{\"kind\": \"axiswise\", \"source\": 0, \"dest\": 1, \"shape\": [3, 3], \"axis_pos\": 1, \"fn\": \"softmax\", \"include\": [1, 0, 0, 1, 1, 0, 1, 1, 1]}]}"

-- … and an UNMASKED axiswise node carries no `include` key at all (every coordinate included).
#guard ntRender ntPlainRaw ==
  some "{\"num_slots\": 2, \"input_slots\": [0], \"nodes\": [{\"kind\": \"axiswise\", \"source\": 0, \"dest\": 1, \"shape\": [2, 3], \"axis_pos\": 0, \"fn\": \"l2normalize\"}]}"

-- The record is dtype-free: the same plan retagged binary32 renders the identical text.
#guard (ntRender { ntPointwiseRaw with tensorSigs := #[{ shape := #[3], dtype := .f32 }, { shape := #[3], dtype := .f32 }] }
  == ntRender ntPointwiseRaw) && (ntRender ntPointwiseRaw).isSome

-- Include table: clone `causalStep`, change the relation ONLY (`s <= q` -> `s < q`): the diagonal drops.
#guard (buildAxiswiseInclude 0
    { causalStep with mask := some (.rel .lt (.affine ⟨#[0, 1], 0⟩) (.affine ⟨#[1, 0], 0⟩)) }).toOption
  == some (some #[0, 0, 0, 1, 0, 0, 1, 1, 0])

-- The other two doors stay shut: `einsumOnly` (no pointwise/axiswise form) and the evidence candidate
-- (no `JaxKernelCandidate` carries one), both with the located `unsupportedStep 0`.
#guard [ntPointwiseRaw, ntCausalRaw, ntPlainRaw].all fun raw =>
  match ntPrepared raw #[1] with
  | none => false
  | some p =>
    (match generateNamed .einsumOnly p with | .error (.unsupportedStep 0) => true | _ => false) &&
    (match lowerCheckPlanToCandidate p with | .error (.unsupportedStep 0) => true | _ => false) &&
    (renderAffinePlanNamed p).toOption.isSome

-- Fail-loud backstop on a hand-built width-mismatched mask (`maskInclude` is width 1, the step is
-- rank 2): clone `causalStep`, change `mask` only. The checker refuses it (`maskWidthMismatch 2 1`) so
-- no `CheckedAxiswisePlan` can reach the renderer; the table builder refuses it with a located error
-- rather than emit an unmasked or partial table.
#guard (match checkAxiswise (ntSigs64 #[3, 3]) { causalStep with mask := some maskInclude } with
    | .error (.maskWidthMismatch 2 1) => true | _ => false) &&
  (match buildAxiswiseInclude 7 { causalStep with mask := some maskInclude } with
    | .error (.axiswiseIncludeRefused 7 (.predicateWidthMismatch 2 1)) => true | _ => false)

-- Step-aware (rank-1) table: clone `causalStep`, mask `s <= ctx0` over the basis `[q, s, ctx0]`.
-- With step contexts `[[0], [2]]` the table is STACKED step-major: step 0 keeps `s = 0` in every row
-- `q`, step 2 keeps every `s`. Without contexts it is the located `axiswiseContextMask` (rank 1);
-- with a context of the wrong length the worker's own check refuses (`predicateWidthMismatch 3 4`).
def stepAwareMask : PosBoolExpr := .rel .le (.affine ⟨#[0, 1, 0], 0⟩) (.affine ⟨#[0, 0, 1], 0⟩)
def stepAwareStep : RawAxiswisePlan :=
  { causalStep with maskContextRank := 1, mask := some stepAwareMask }
#guard (buildAxiswiseInclude 5 stepAwareStep (some [[0], [2]])).toOption ==
  some (some (#[1, 0, 0, 1, 0, 0, 1, 0, 0] ++ Array.replicate 9 1))
#guard match buildAxiswiseInclude 5 stepAwareStep with
  | .error (.axiswiseContextMask 5 1) => true | _ => false
#guard match buildAxiswiseInclude 5 stepAwareStep (some [[0, 0]]) with
  | .error (.axiswiseIncludeRefused 5 (.predicateWidthMismatch 3 4)) => true | _ => false

/-! ### Cells the slice did not create: a scan step, and non-real storage

A `.scan` has no affine-table form, so `affineReference` and `einsumOnly` both refuse it with the
located `unsupportedStep` (the evidence door is pinned by `testScanStepRejectedLocated` above). And a
pointwise/axiswise step has no render-side gate (D4: `checkPlan` already ran the nonlinearity checkers
under the plan's own table), so the claim that non-real storage never reaches the renderer rests on
the CHECKER alone: `nonlinDtypeFor` admits one real dtype per carrier, a Boolean slot is refused as
`dtypeNotAdmitted`, and mixed binary64/binary32 slots are refused at the graph level. -/

/-- `PreparedPlan` over `raw` with explicit input names and published slots (the shape
    `rejectsLocatedAt1` builds), for the multi-input scan donor. -/
def ntPreparedNamed (raw : RawEvalPlan) (inputs : Array SlotBinding) (published : Array TensorSlot) :
    Option PreparedPlan :=
  match checkPlan raw with
  | .error _ => none
  | .ok c => match checkBindings raw.inputSlots inputs with
    | .error _ => none
    | .ok requiredInputs =>
        some { plan := c
             , bindings := { requiredInputs
                           , materializedNames := published.map (fun slot => { name := "out", slot }) }
             , warnings := [] }

def ntScanInputs : Array SlotBinding := #[{ name := "s0", slot := 0 }, { name := "x", slot := 1 }]

-- A scan at step 1 is still refused by `einsumOnly` and the evidence door with the located
-- `unsupportedStep 1`; `affineReference` now renders it as a `"kind": "scan"` record
-- (donor `scanRejectRaw`, the one plan whose scan the checker admits).
#guard match ntPreparedNamed scanRejectRaw ntScanInputs #[3, 2] with
  | some p =>
    (match renderAffinePlanNamed p with
      | .ok s => (s.splitOn "\"kind\": \"scan\"").length == 2
      | .error _ => false) &&
    (match generateNamed .einsumOnly p with | .error (.unsupportedStep 1) => true | _ => false) &&
    (match lowerCheckPlanToCandidate p with | .error (.unsupportedStep 1) => true | _ => false)
  | none => false

-- Scan refusal fixture (d): clone `scanRejectRaw`'s scan, change ONLY the state `initValue` to `.negInf`
-- and the step algebra to max-plus (the checker ties the two). Only rendering opts in.
def scanTropicalRaw : RawEvalPlan :=
  { scanRejectRaw with
    steps := #[PlanStep.assign scanAssign
              , PlanStep.scan
                  { scanPlanStep with
                    states := #[{ scanState with initValue := .negInf }]
                    stepBlock := { scanStepBlock with
                      steps := #[.assign { scanStepAssign with algebra := admittedAlgebraMax }] } }] }
run_cmd unless (match ntPreparedNamed scanTropicalRaw ntScanInputs #[3, 2] with
  | some p => (match renderAffinePlanNamed p with
      | .ok s => (s.splitOn "\"state_init\": [\"neg_inf\"]").length == 2
      | _ => false)
  | none => false) do throwError "MAX-T1-SCAN: rendering must accept checked max-plus"

run_cmd unless (match checkAssign idSigs { idAssign with algebra := admittedAlgebraMax } with
  | .ok c => (match checkJaxAssignSupport idSigs 7 c with
      | .error (.unsupportedAlgebra 7 _) => true | _ => false)
  | _ => false) do throwError "MAX-T1-DEFAULT: shared support must remain real-only"

-- The min-plus twin of `scanTropicalRaw`: the state starts at `.posInf` (the ordered-min identity)
-- and the step algebra is min-plus. The rendered scan record must carry `"pos_inf"`, and its step
-- node the `min_plus` keys and the tropical cast metadata on every read factor: without them the
-- runtime would run the node as REAL (multiply/add) and start the state at `0`, silently.
def scanMinRaw : RawEvalPlan :=
  { scanRejectRaw with
    steps := #[PlanStep.assign scanAssign
              , PlanStep.scan
                  { scanPlanStep with
                    states := #[{ scanState with initValue := .posInf }]
                    stepBlock := { scanStepBlock with
                      steps := #[.assign { scanStepAssign with algebra := admittedAlgebraMin }] } }] }

/-- The three record fragments a rendered min-plus scan must carry (state marker, node keys, and the
    cast metadata of the step node's two read factors), each counted exactly. -/
def minScanRendered (s : String) (marker : String) : Bool :=
  (s.splitOn marker).length == 2 &&
  (s.splitOn "\"algebra\": \"min_plus\", \"semantics\": \"ordered_min_plus_v1\"").length == 2 &&
  (s.splitOn "\"tag\": \"read\", \"bool_to_tropical\": False, \"real_to_bool\": False").length == 3

run_cmd unless (match ntPreparedNamed scanMinRaw ntScanInputs #[3, 2] with
  | some p => (match renderAffinePlanNamed p with
      | .ok s => minScanRendered s "\"state_init\": [\"pos_inf\"]"
      | _ => false)
  | none => false) do throwError "MAX-T1-SCAN-MIN: rendering must accept checked min-plus"

-- Node keys of a checked max-plus ASSIGNMENT (`TropicalDir.ofAlgebra?` routes them; the scan pins
-- above see only `state_init`): the record carries `"algebra": "max_plus", "semantics":
-- "ordered_max_plus_v1"` exactly once and the `bool_to_tropical` cast key on EACH of its two reads.
def maxPlusTwoReadAssign : AssignPlan :=
  { idAssign with
    terms := #[{ idAssign.terms[0]! with factors := #[.read idRead, .read idRead] }]
    algebra := admittedAlgebraMax }
run_cmd unless (match checkAssign idSigs maxPlusTwoReadAssign with
  | .ok c => (match renderAffineAssign idSigs c with
      | .ok s =>
        (s.splitOn "\"algebra\": \"max_plus\", \"semantics\": \"ordered_max_plus_v1\"").length == 2 &&
        (s.splitOn "\"bool_to_tropical\"").length == 3
      | .error _ => false)
  | .error _ => false) do throwError "MAX-T1-NODE-KEYS: a checked max-plus assignment must carry the max_plus tags once and bool_to_tropical on each read"

run_cmd unless (match checkAssign idSigs { idAssign with algebra := admittedAlgebraMin } with
  | .ok c => (match checkJaxAssignSupport idSigs 7 c with
      | .error (.unsupportedAlgebra 7 _) => true | _ => false)
  | _ => false) do throwError "MIN-T1-DEFAULT: shared support must refuse min-plus"

-- Binary32 twin: every scan slot `f32`, step algebra `admittedAlgebraF32Min`, the step-0 assign
-- `admittedAlgebraF32`. The record is the binary64 one (dtype is never emitted).
def scanMinRaw32 : RawEvalPlan :=
  { retag32Raw scanRejectRaw with
    steps := #[PlanStep.assign (retag32Assign scanAssign)
              , PlanStep.scan
                  { scanPlanStep with
                    states := #[{ scanState with initValue := .posInf }]
                    baseBlock := { scanBaseBlock with tensorSigs := retag32Sigs scanBaseBlock.tensorSigs }
                    stepBlock := { scanStepBlock with
                      tensorSigs := retag32Sigs scanStepBlock.tensorSigs
                      steps := #[.assign { scanStepAssign with algebra := admittedAlgebraF32Min }] } }] }
def scanMinRaw32Renders : Bool :=
  match ntPreparedNamed scanMinRaw32 ntScanInputs #[3, 2] with
  | some p => p.plan.storageKind == .float32 && (match renderAffinePlanNamed p with
      | .ok s => minScanRendered s "\"state_init\": [\"pos_inf\"]"
      | _ => false)
  | none => false
run_cmd unless scanMinRaw32Renders do
  throwError "MIN-T1-SCAN-F32: rendering must accept checked binary32 min-plus"

-- Mixed directions in ONE scan: state 0 = `S` max-plus (`.negInf`, the `scanTropicalRaw` step) and
-- state 1 = `R` (outer slot 4) min-plus (`.posInf`), stepped `R[l+1] := min(X[l], R[l])`. The
-- `state_init` markers are per state, in state order; a trigger on `.negInf` alone, or a marker that
-- maps every non-`zero` init to one string, renders `"zero"` or `"neg_inf"` for `R`.
def scanMixedRaw : RawEvalPlan :=
  { scanRejectRaw with
    tensorSigs := scanRejectSigs.push { shape := #[3], dtype := .f64 }
    steps := #[PlanStep.assign scanAssign
              , PlanStep.scan
                  { scanPlanStep with
                    states := #[{ scanState with initValue := .negInf }
                              , { scanState with destSlot := 4, initValue := .posInf }]
                    -- one base output per state (an output feeds at most one state write)
                    baseBlock := { scanBaseBlock with
                      tensorSigs := #[{ shape := #[], dtype := .f64 }, { shape := #[], dtype := .f64 }]
                      inputs := #[0, 1], outputs := #[0, 1] }
                    baseCaptures := #[scanBaseCapture, { inputSlot := 1, source := .external 0 }]
                    baseWrites := #[scanBaseWrite, { scanBaseWrite with outputSlot := 1, stateIndex := 1 }]
                    stepBlock := { scanStepBlock with
                      tensorSigs := scanStepBlock.tensorSigs ++
                        #[{ shape := #[3], dtype := .f64 }, { shape := #[], dtype := .f64 }]
                      inputs := #[0, 1, 3]
                      steps := #[.assign { scanStepAssign with algebra := admittedAlgebraMax }
                               , .assign { scanStepAssign with
                                   destinationSlot := 4, algebra := admittedAlgebraMin
                                   terms := #[scanTermX, { scanTermS with
                                     factors := #[.read { scanStepReadS with sourceSlot := 3 }] }] }]
                      outputs := #[2, 4] }
                    stepCaptures := #[scanStepCaptureX, scanStepCaptureS, { inputSlot := 3, source := .state 1 }]
                    stepWrites := #[scanStepWrite, { scanStepWrite with outputSlot := 4, stateIndex := 1 }] }] }
run_cmd unless (match ntPreparedNamed scanMixedRaw ntScanInputs #[3, 2, 4] with
  | some p => (match renderAffinePlanNamed p with
      | .ok s => (s.splitOn "\"state_init\": [\"neg_inf\", \"pos_inf\"]").length == 2 &&
          (s.splitOn "\"algebra\": \"max_plus\", \"semantics\": \"ordered_max_plus_v1\"").length == 2 &&
          (s.splitOn "\"algebra\": \"min_plus\", \"semantics\": \"ordered_min_plus_v1\"").length == 2
      | _ => false)
  | none => false) do throwError "MIN-T1-SCAN-MIXED: a max-plus and a min-plus state render per state"

-- The min-plus twin of `MAX-T1-NODE-KEYS` (clone of `maxPlusTwoReadAssign`, only the algebra changed):
-- the record carries `"algebra": "min_plus", "semantics": "ordered_min_plus_v1"` exactly once and the
-- `bool_to_tropical` cast key on EACH of its two reads.
def minPlusTwoReadAssign : AssignPlan :=
  { idAssign with
    terms := #[{ idAssign.terms[0]! with factors := #[.read idRead, .read idRead] }]
    algebra := admittedAlgebraMin }
run_cmd unless (match checkAssign idSigs minPlusTwoReadAssign with
  | .ok c => (match renderAffineAssign idSigs c with
      | .ok s =>
        (s.splitOn "\"algebra\": \"min_plus\", \"semantics\": \"ordered_min_plus_v1\"").length == 2 &&
        (s.splitOn "\"bool_to_tropical\"").length == 3
      | .error _ => false)
  | .error _ => false) do throwError "MIN-T2-NODE-KEYS: a checked min-plus assignment must carry the min_plus tags once and bool_to_tropical on each read"

-- Write-index backstop on a hand-built out-of-range write (state `[3]`, bias 3): located error, no
-- table. Accept neighbour: the same write with bias 2 places at 2.
#guard (match buildScanWriteIndex 4 0 [3] [] { scanStepWrite with map := { coeffs := #[#[]], bias := #[3] } } [[]] with
    | .error (.scanWriteOutOfRange 4 0 [3]) => true | _ => false) &&
  (buildScanWriteIndex 4 0 [3] [] { scanStepWrite with map := { coeffs := #[#[]], bias := #[2] } } [[]]).toOption
    == some #[2]

-- Collision backstop on a hand-built write (state `[3]`, output shape `[2]`): the map `oc ↦ 0·oc + 1`
-- sends both output coordinates to cell 1 (located error with the offset); the injective map
-- `oc ↦ oc + 1` renders `#[1, 2]`. The same colliding map over TWO step contexts is still an error
-- (per-step slice), while a map that collides only ACROSS steps (`ctx ↦ ctx`, output rank 0) renders.
#guard (match buildScanWriteIndex 4 0 [3] [2] { scanStepWrite with map := { coeffs := #[#[0]], bias := #[1] } } [[]] with
    | .error (.scanWriteCollision 4 0 1) => true | _ => false) &&
  (match buildScanWriteIndex 4 0 [3] [2] { scanStepWrite with map := { coeffs := #[#[0, 0]], bias := #[1] } } [[0], [1]] with
    | .error (.scanWriteCollision 4 0 1) => true | _ => false) &&
  (buildScanWriteIndex 4 0 [3] [2] { scanStepWrite with map := { coeffs := #[#[1]], bias := #[1] } } [[]]).toOption
    == some #[1, 2] &&
  (buildScanWriteIndex 4 0 [3] [] { scanStepWrite with map := { coeffs := #[#[0]], bias := #[1] } } [[0], [1]]).toOption
    == some #[1, 1]

-- Accept neighbour: clone `scanRejectRaw`, replace ONLY step 1 (the scan) with a pointwise step into
-- the same slot 2. The plan stays checked and `affineReference` now renders it, so the refusal above
-- is attributable to the scan and not to the surrounding plan.
#guard match ntPreparedNamed
    { scanRejectRaw with
      steps := #[PlanStep.assign scanAssign
                , PlanStep.pointwise { sourceSlot := 3, destinationSlot := 2, shape := #[3], fn := .relu }] }
    ntScanInputs #[2] with
  | some p => (renderAffinePlanNamed p).toOption.isSome
  | none => false

-- Non-real storage: clone `ntPointwiseRaw` / `ntPlainRaw`, change ONLY the signature table. A Boolean
-- slot is refused by the nonlinearity checker itself (destination slot reported first), so no
-- `CheckedEvalPlan` exists for the renderer to see; mixed f64/f32 slots are refused at graph level.
-- The unchanged plans render (guards above), so each refusal is attributable to the dtype alone.
#guard (match checkPlan { ntPointwiseRaw with tensorSigs := #[{ shape := #[3], dtype := .bool }, { shape := #[3], dtype := .bool }] } with
    | .error (.nonlin 0 (.dtypeNotAdmitted 1 .bool)) => true | _ => false) &&
  (match checkPlan { ntPlainRaw with tensorSigs := #[{ shape := #[2, 3], dtype := .bool }, { shape := #[2, 3], dtype := .bool }] } with
    | .error (.nonlin 0 (.dtypeNotAdmitted 1 .bool)) => true | _ => false) &&
  (match checkPlan { ntPointwiseRaw with tensorSigs := #[{ shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f32 }] } with
    | .error (.assign (.mixedStorageKinds 1 .f64 .f32)) => true | _ => false) &&
  (match checkPlan { ntPlainRaw with tensorSigs := #[{ shape := #[2, 3], dtype := .f64 }, { shape := #[2, 3], dtype := .f32 }] } with
    | .error (.assign (.mixedStorageKinds 1 .f64 .f32)) => true | _ => false)

/-! ### Boolean-reach emitter pins — Iverson include tables (`.booleanReach`)

Donor: `idIversonAssign` (`Y[i] := X[i] · [0 = 0]`, the Slice 5.4 fixture). An Iverson factor lowers to a
static include table in a Boolean-algebra node and, since the Iverson lift, in real and max-plus nodes too. The table itself is decided by `iversonIncludeTable` (the dense
worker's `evalPosBool` over `allCoords iterationShape`); the `scan` side is pinned in
`ScanAffineEmitTest.lean` (`reachProg`, the step-dependent `[j ≤ l]` toy). -/

private def bbSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .bool }, { shape := #[3], dtype := .bool } ]

private def withAlgebra (a : AssignPlan) (alg : ContractionAlgebra) : AssignPlan := { a with algebra := alg }

-- Accept: Boolean algebra over Boolean signatures renders the donor with its read tagged and its Iverson
-- lowered (`[0 = 0]` holds at all three coordinates). Since the Iverson lift the identical factor in a real
-- sum-product node (`idSigs`) and in a max-plus node (the same assignment under `admittedAlgebraMax`)
-- is rendered too, with the same include table (and the max-plus node carries its algebra tags).
#guard (match checkAssign bbSigs (withAlgebra idIversonAssign admittedAlgebraBool) with
    | .error _ => false
    | .ok c => match renderAffineAssign bbSigs c with
      | .error _ => false
      | .ok s =>
        let has := fun (sub : String) => (s.splitOn sub).length == 2
        has "\"algebra\": \"boolean\", \"semantics\": \"ordered_boolean_v1\"" &&
        has "{\"tag\": \"iverson\", \"include\": [1, 1, 1]}" &&
        has "\"tag\": \"read\", \"real_to_bool\": False") &&
  (match checkAssign idSigs idIversonAssign with
    | .error _ => false
    | .ok c => match renderAffineAssign idSigs c with
      | .error _ => false
      | .ok s =>
        let has := fun (sub : String) => (s.splitOn sub).length == 2
        has "{\"tag\": \"iverson\", \"include\": [1, 1, 1]}" &&
        !(has "\"algebra\"")) &&
  (match checkAssign idSigs (withAlgebra idIversonAssign admittedAlgebraMax) with
    | .error _ => false
    | .ok c => match renderAffineAssign idSigs c with
      | .error _ => false
      | .ok s =>
        let has := fun (sub : String) => (s.splitOn sub).length == 2
        has "\"algebra\": \"max_plus\", \"semantics\": \"ordered_max_plus_v1\"" &&
        has "{\"tag\": \"iverson\", \"include\": [1, 1, 1]}")

/-- `D[i, j] := [pred]` on a 3 x 4 grid: a Boolean destination, one Iverson factor and no read. The
    include table is therefore the predicate's truth table over `(i, j)` in row-major (`allCoords`)
    order. -/
private def gridAssign (pred : PosBoolExpr) (alg : ContractionAlgebra) : AssignPlan :=
  { contextShape := #[], destinationSlot := 0, outputShape := #[3, 4]
  , terms := #[{ iterationShape := #[3, 4], contextPos := #[], outputPos := #[0, 1], reductionPos := #[]
               , factors := #[.iverson pred] }]
  , algebra := alg }

private def gridSigs (dt : ScalarDType) : Array TensorSignature := #[ { shape := #[3, 4], dtype := dt } ]

private def gridI : PosPredArith := .affine ⟨#[1, 0], 0⟩        -- i
private def gridJm1 : PosPredArith := .affine ⟨#[0, 1], -1⟩     -- j - 1
private def gridJ : PosPredArith := .affine ⟨#[0, 1], 0⟩        -- j
private def gridC (n : Int) : PosPredArith := .affine ⟨#[0, 0], n⟩

/-- One pin: the Boolean node emits `table` EXACTLY (through the renderer, and through
    `iversonIncludeTable` directly), and the same predicate in a real node emits the same table. -/
private def gridPin (pred : PosBoolExpr) (table : List Nat) : Bool :=
  (match checkAssign (gridSigs .bool) (gridAssign pred admittedAlgebraBool) with
    | .error _ => false
    | .ok c => match renderAffineAssign (gridSigs .bool) c with
      | .error _ => false
      | .ok s => (s.splitOn ("{\"tag\": \"iverson\", \"include\": " ++ pyNatListLit table.toArray ++ "}")).length == 2) &&
  (iversonIncludeTable 0 0 0 #[3, 4] pred).toOption == some table.toArray &&
  (match checkAssign (gridSigs .f64) (gridAssign pred admittedAlgebra) with
    | .error _ => false
    | .ok c => match renderAffineAssign (gridSigs .f64) c with
      | .error _ => false
      | .ok s => (s.splitOn ("{\"tag\": \"iverson\", \"include\": " ++ pyNatListLit table.toArray ++ "}")).length == 2)

-- One table per `PosBoolExpr` family. Every expected table below was computed by an INDEPENDENT python
-- enumeration of the predicate over the grid (`i` in 0..2 outer, `j` in 0..3 inner) and agrees with the
-- emitted one. The six relations compare `i` with `j - 1` (a bias and a negative value are exercised).
#guard gridPin (.rel .lt gridI gridJm1) [0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0]
#guard gridPin (.rel .le gridI gridJm1) [0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1]
#guard gridPin (.rel .eq gridI gridJm1) [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]
#guard gridPin (.rel .ne gridI gridJm1) [1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0]
#guard gridPin (.rel .ge gridI gridJm1) [1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1]
#guard gridPin (.rel .gt gridI gridJm1) [1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0]
-- `mul`: i * j = 2 (so a `+` for `*` would give i + j = 2, a different table).
#guard gridPin (.rel .eq (.mul gridI gridJ) (gridC 2)) [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0]
-- `iabs`: |i - j| = 1.
#guard gridPin (.rel .eq (.iabs (.affine ⟨#[1, -1], 0⟩)) (gridC 1)) [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1]
-- `and` / `or` / `not`: (i <= j) and (j <= 2); (i = 0) or (j = 3); not (i < j).
#guard gridPin (.and (.rel .le gridI gridJ) (.rel .le gridJ (gridC 2))) [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0]
#guard gridPin (.or (.rel .eq gridI (gridC 0)) (.rel .eq gridJ (gridC 3))) [1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1]
#guard gridPin (.not (.rel .lt gridI gridJ)) [1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0]
-- `ieq`: i + j = 3.
#guard gridPin (.ieq (.affine ⟨#[1, 1], 0⟩) (gridC 3)) [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]

-- Backstop: `iversonIncludeTable` on a predicate whose affine width disagrees with the iteration shape
-- (here rank 2) is the located `iversonPredicateFailed`, wherever the bad leaf sits, for a leaf that is
-- too wide and one that is too narrow; no table is built. Accept neighbour: the same call on a width-2
-- predicate (`i = j` on 2 x 2) returns `[1, 0, 0, 1]`. A checked plan never reaches this (`checkAssign`
-- rejects the width mismatch), so the backstop is exercised directly on the helper.
private def widthOk : PosBoolExpr := .rel .eq (.affine ⟨#[1, 0], 0⟩) (.affine ⟨#[0, 1], 0⟩)
private def widthWide : PosBoolExpr := .rel .eq (.affine ⟨#[1, 0, 0], 0⟩) (.affine ⟨#[0, 1], 0⟩)
private def widthNarrow : PosBoolExpr := .rel .eq (.affine ⟨#[1, 0], 0⟩) (.affine ⟨#[0], 0⟩)

#guard (iversonIncludeTable 4 5 6 #[2, 2] widthOk).toOption == some #[1, 0, 0, 1] &&
  rejectedWith (.iversonPredicateFailed 4 5 6) (iversonIncludeTable 4 5 6 #[2, 2] widthWide) &&
  rejectedWith (.iversonPredicateFailed 4 5 6) (iversonIncludeTable 4 5 6 #[2, 2] widthNarrow) &&
  rejectedWith (.iversonPredicateFailed 4 5 6) (iversonIncludeTable 4 5 6 #[2, 2] (.and widthOk widthWide)) &&
  rejectedWith (.iversonPredicateFailed 4 5 6) (iversonIncludeTable 4 5 6 #[2, 2] (.not widthWide))

-- The render path's scatter gate runs under `.booleanReach`, not `.maxPlus` (found by mutation L2 of
-- `papers/tropical_scatter_mutations.json`: every other guard reads a REAL-source or tropical scatter,
-- which `.maxPlus` admits too): a real-destination scatter reading a Boolean source renders only under
-- `.booleanReach` (`.maxPlus` refuses it as `sourceDType`, see `ExecutableTest`'s scatter-gate block).
#guard (match checkScatter boolSourceSigs
    { compute := idAssign, destShape := #[3], outCoeffs := #[#[1]], outBias := #[0] } with
  | .error _ => false
  | .ok cs => (match requireJaxScatterSupport boolSourceSigs 0 cs with | .ok () => true | _ => false))

-- The renderer APPLIES the scatter gate (found by mutation JS-T1-05 of `papers/semantics/jax_scatter_mutations_post.json`:
-- once the gate admits tropical scatter, every earlier end-to-end guard renders with or without it): a scatter
-- whose compute half reads through a unary function, which the gate refuses under every profile, fails to render
-- with the located `unaryFactor`.
def unaryScatterRaw : RawEvalPlan :=
  { tensorSigs := idSigs, inputSlots := #[0]
    steps := #[PlanStep.scatter
      { compute := { idAssign with terms := #[{ idAssign.terms[0]! with factors := #[.read unaryRead] }] }
        destShape := #[3], outCoeffs := #[#[1]], outBias := #[0] }] }

#guard (match checkPlan unaryScatterRaw with
  | .error _ => false
  | .ok c => rejectedWith (.unaryFactor 0 0 0) (renderAffinePlanPositional c))

end JaxBridge
