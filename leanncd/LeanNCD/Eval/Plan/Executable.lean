import LeanNCD.Eval.Plan.Check
import LeanNCD.Eval.Plan.Prepared
import LeanNCD.Eval.Plan.Tables

/-!
# JAX evidence-indexed executable kernels

This module owns validation of public kernel and executable candidates into private,
evidence-indexed executables over checked positional plans:
`CheckedEvalPlan` → `PreparedPlan` → `JaxExecutableCandidate` → (`validateAndConstructExecutable`)
→ `JaxExecutable`. Real validators (`validateAffineTable`, dispatched through
`kernelWellFormedBool`, plus the plan-level `JaxExecutableWellFormed`) back both private
constructors (`JaxKernel`/`JaxExecutable`) — a candidate whose tables don't match its own semantic
source is rejected, not merely shape-checked. The only kernel kind is the ordered affine table;
the `einsumOnly` renderer is not a kernel candidate, it emits straight from the checked plan.

Lowering lives in `EvalPlanCodegen.lean`'s `einsumOnly`/`affineReference` modes and its
`loweringToAffineTableCandidate`/`lowerCheckPlanToCandidate`.
This module imports `LeanNCD.Eval.Plan.Tables` for `validateAffineTable`'s recomputation check: the
SAME `buildFactorTable` the emitter builds a candidate's table with, so the validator's semantic
source and the builder are one function — no JAX/source-name/codegen concept is introduced here.

The support gate and signature-context ownership enforce these boundaries:

* `JaxSupportError`/`checkJaxAssignSupport` reject, with a located typed error, every assignment the
  checked backend admits but this experimental backend cannot render at all — by default (the
  `.realOnly` profile) a Boolean destination, a Boolean source, tropical max/min algebra, an inline
  unary read (only the `affineReference` renderer opts in, via `allowUnary`), and a
  CONTEXTFUL assignment. The `.maxPlus` render profile (`JaxRenderProfile`) admits
  the tropical statements, one per `TropicalDir` (max-plus and min-plus), `.booleanReach` admits those
  plus the Boolean-reachability statements, and only the `affineReference` renderers pass them.
  Rejection happens BEFORE any candidate, evidence label,
  or Python emission.
* A standalone entry (`validateAffineTable`/`kernelWellFormedBool`/
  `validateAndConstructKernel`, and the experimental renderers/conversions) takes ONE explicit
  complete `Array TensorSignature` and treats it as its semantic authority: the assignment checker
  matching the evidence's own storage kind (`checkAssign` / `checkAssignF32`) is re-run under it, so
  a structurally incompatible table fails as `invalidSignatureContext` instead of being silently
  consulted for dtype only, and a refusal the binary32 policy does earn is reported as its located
  policy error rather than as a signature-context defect. Plan-level entry points accept no such parameter; they derive
  `PreparedPlan.plan.raw.tensorSigs`.
* The raw candidate records store NO signatures. `JaxKernel` stores the validated table
  (`signatureContext`) together with `valid : JaxKernelWellFormed signatureContext candidate`, and
  `JaxExecutableWellFormed` requires every stored table to equal the prepared plan's own and every
  candidate assignment to equal the corresponding checked step.
* `candidateEvidenceLabel` and the context-free geometry helpers are private; the label is derived
  only inside `validateAndConstructKernel`, after validation.

The `einsumOnly` emitter (`EvalPlanCodegen.lean`) takes its decisions about a checked term from
this module's public verdicts, recomputed from the CHECKED factors: `einsumTermCoverage` (which
iteration positions the factors cover, and so whether the term is one `jnp.einsum`, is broadcast
across uncovered output axes, or has an uncovered reduction position it refuses),
`einsumTermLabelExtents` (every source extent must equal the iteration extent of the label it is
emitted with: a zero-padded read shorter than its iteration basis renders perfectly well (`a->a`)
and returns a result of a different SHAPE than the checked plan means, since `jnp.einsum` takes each
label's extent from the operand while the checked plan takes it from `iterationShape` and zero-pads
the rest) and `einsumStorageAdmitted` (binary64 only). `einsumLabelLimit` (`Tables.lean`) is the
size of the one subscript alphabet the emitter uses. The emitted program is checked by the emitter's
own pins and the real-JAX-versus-Dense runs (`jax_emit/README.md`), not by an evidence-carrying
validator.

Spec: `papers/jax_evalplan_architecture.md` §4.3, §7.1 rows 5–6, Appendix D.

-/

namespace LeanNCD.Eval.Plan

/-- Numerical claim an executable kernel is allowed to make.
    - `orderedReference64`: affine-table path over a `.float64` plan, bit-exact against the checked
      binary64 left fold (`runPreparedDense`)
    - `orderedReference32`: affine-table path over a `.float32` plan, bit-exact against the checked
      binary32 left fold (`runPreparedDense32`). A separate label, never a
      reinterpretation of `orderedReference64`: the two claims name different reference workers
    - `optimizationExperiment`: a kernel that makes no reference claim, and the aggregate of a step
      list that is not entirely the plan's own ordered-reference label (`aggregateEvidenceList`).
      No validated kernel carries it today (the affine table is the only kernel kind); its next
      producer is a kernel kind with a weaker claim (a `lax.scan` kernel, a tolerance-labelled
      einsum), which adds its `JaxKernelCandidate` constructor and its validator

    Both reference claims are MEASURED on XLA CPU, not proved, and for normal-range values only:
    XLA flushes subnormals to zero, and under `jax.jit` drops a `+0` reduction seed (a `-0` then
    survives where the left fold gives `+0`). See `jax_emit/README.md`.
-/
inductive ExecutionEvidence where
  | orderedReference64 : ExecutionEvidence
  | orderedReference32 : ExecutionEvidence
  | optimizationExperiment : ExecutionEvidence
  deriving DecidableEq, BEq, Repr

/-- The ordered-reference claim a plan of storage kind `kind` is entitled to: the ONE place the
    storage kind selects a reference label, shared by the per-kernel label
    (`candidateEvidenceLabel`) and the plan-level fold (`aggregateEvidenceList`) so the two cannot
    disagree. No wildcard arm: a later carrier fails to compile here until it names its own claim. -/
def orderedReferenceFor : LeanNCD.StorageKind → ExecutionEvidence
  | .float64 => .orderedReference64
  | .float32 => .orderedReference32

/-- Safe index and validity mask for one factor coordinate.
    Part of the affine-table reference lowering (precomputed in Lean from checked plan).
-/
structure AffineTableReadCandidate where
  source : TensorSlot      -- which input slot
  safeIndex : Array Nat    -- one per iteration coordinate (size = iteration domain)
  validMask : Array Bool   -- one per iteration coordinate

/-- Ordered affine-table kernel candidate (public, not executable).
    Retains semantic source; no proof that tables are correct yet.
-/
structure OrderedAffineTableKernelCandidate where
  semanticAssignment : CheckedAssignPlan  -- the source this refines
  tables : Array (Array AffineTableReadCandidate)  -- one per term, then per factor

/-- Union of kernel candidates. Evidence is derived, not indexed. The only kind is the ordered
    affine table; `einsumOnly` output is not a kernel candidate (it is rendered straight from the
    checked plan), and a later kernel kind (a `lax.scan` kernel, a tolerance-labelled einsum) adds
    its constructor here together with its validator.
-/
inductive JaxKernelCandidate where
  | affineTable (kernel : OrderedAffineTableKernelCandidate) : JaxKernelCandidate

/-- The checked assignment a candidate refines. -/
private def candidateAssignment : JaxKernelCandidate → CheckedAssignPlan
  | .affineTable k => k.semanticAssignment

/-- Derive the evidence label from a candidate (pure inspection, no validation).

    PRIVATE: a public pre-validation label is the direct bypass of
    the whole gate — a Boolean-source, tropical, or unary-read affine candidate could be handed this
    function and read an ordered-reference claim off it before any validator ran. The label is
    reachable only through `validateAndConstructKernel`'s validated `SomeJaxKernel.evidence`;
    `ExecutableTest` asserts its behavior through that nearest public validator instead of calling
    it directly. -/
private def candidateEvidenceLabel : JaxKernelCandidate → ExecutionEvidence
  | .affineTable k => orderedReferenceFor k.semanticAssignment.storageKind

/-! ## JAX support policy

The experimental JAX backend implements exactly ONE assignment semantics per storage kind: a real
destination under real sum-product (`jaxRealCarrier kind`), gathering plain (non-unary) reads of
that same real dtype, at NO runtime context coordinate.
Boolean algebra, tropical max/min, a Boolean source, an inline unary read, and a contextful
assignment are all admitted by the CHECKED plan and executed by Dense, but have no JAX rendering at
all (an inline unary read has one, in `affineReference` only, behind the explicit
`allowUnary` opt-in) — so they must be rejected with a located, typed error BEFORE any Python is emitted, any
candidate is built, or any `ExecutionEvidence` is exposed. That is the fail-loud half of the
sibling-audit table in `papers/boolean_predicate_output_evalplan.md` §2.5: every "forbidden" cell is
a located rejection here, not a silently-stamped `orderedReference64`.

The supplied `Array TensorSignature` is the caller-facing SEMANTIC AUTHORITY for a standalone entry
point: `checkJaxAssignSupport` first re-establishes the evidence's own
assignment checker (`checkAssign` for `.float64`, `checkAssignF32` for `.float32`) for the same raw
assignment UNDER THAT TABLE — a structurally incompatible table is rejected as
`invalidSignatureContext`, not silently used for dtype only — and only then applies the support
policy. Plan-level entry points never accept a caller table; they derive
`PreparedPlan.plan.raw.tensorSigs`.

Binary32 is admitted here (`jaxRealCarrier` keys the policy's real carrier off
the evidence's storage kind); a refusal it does earn (a Boolean destination, say) comes FROM THE
SUPPORT POLICY as a located error, not from the re-run. Running the binary64 checker over binary32
evidence would report the graph's own, correct carrier as a caller table defect — a true rejection for a false reason. -/

/-- Every located way the experimental JAX backend refuses an otherwise-checked assignment.

    Locators are the ones actually available at each rejection: the outer step index (`some` for a
    plan step, `none` for a standalone candidate), the ORIGINAL all-factor term/factor indices for a
    per-factor rejection (never reindexed), and the destination slot. A source rejection carries its
    dtype rather than its slot — the slot is recoverable from the term/factor locator, and the
    4-tuple `nodeIndex termIndex factorIndex dtype` is what the fixtures pin exactly. -/
inductive JaxSupportError
  | destinationDType       (nodeIndex : Option Nat) (slot : TensorSlot) (dtype : ScalarDType)
  | unsupportedAlgebra     (nodeIndex : Option Nat) (algebra : ContractionAlgebra)
  -- The assignment is evaluated at a runtime context coordinate
  -- (`AssignPlan.contextShape` non-empty, every term binding it at its own `contextPos`), which
  -- this backend's kernels have no parameter for at all. Assignment-level, like
  -- `unsupportedAlgebra`: the outer step index is the only locator available, and the rejected
  -- `contextShape` is carried for the same reason that constructor carries its algebra.
  | contextualAssignment   (nodeIndex : Option Nat) (contextShape : Array Nat)
  | sourceDType            (nodeIndex : Option Nat) (termIndex factorIndex : Nat) (dtype : ScalarDType)
  | unaryFactor            (nodeIndex : Option Nat) (termIndex factorIndex : Nat)
  | invalidSignatureContext (nodeIndex : Option Nat) (cause : Located PlanError) -- path relative to the assignment
  -- A scan state whose cells start at an `initValue` the active profile does not admit: `.zero` is
  -- always admitted, and a tropical init only under the `.maxPlus` profile and its superset
  -- `.booleanReach` and only when some `TropicalDir` starts its states there (`TropicalDir.initValue`:
  -- max-plus at `.negInf`, the ordered-max identity; min-plus at `.posInf`, the ordered-min identity),
  -- so under `.realOnly` any non-`zero` state is refused. A
  -- Boolean state with a non-`zero` init never reaches the gate (`checkScanPlan` refuses it first, as
  -- `stateInitNotAdmitted`). Located at the scan's outer step index
  -- and the state's index in `RawScanPlan.states`.
  | scanNonRealState       (nodeIndex stateIndex : Nat)
  -- A scan over more (or fewer) than one history axis: the scan runtime steps ONE axis. Located at
  -- the scan's outer step index.
  | scanMultiAxis          (nodeIndex : Nat)
  deriving DecidableEq, BEq, Repr

/-- The one real dtype and the one real sum-product algebra this backend renders for a plan of
    storage kind `kind`. Keyed off the evidence's own storage kind rather than
    accepting `f64 ∨ f32` symmetrically: an `f64` slot in a binary32 graph (or the reverse) is
    already refused by the mode-selected `checkAssign`/`checkAssignF32` re-run, and keying the
    policy to the kind keeps that refusal from depending on the re-run's order. `bool` is neither
    carrier's real dtype, so this real-carrier policy never names it: a Boolean destination or source
    is refused under BOTH kinds unless the render profile admits it (`.booleanReach` does, below);
    the tropical algebras are neither carrier's sum-product, so this policy never names them either.
    No wildcard arm. -/
private def jaxRealCarrier : LeanNCD.StorageKind → ScalarDType × ContractionAlgebra
  | .float64 => (.f64, admittedAlgebra)
  | .float32 => (.f32, admittedAlgebraF32)

/-- The direction of a tropical (ordered) JAX statement: the ONE place that ties a direction to its
    admitted algebra per storage kind (`TropicalDir.algebra`) and to the `StateInit` its scan states
    start at (`TropicalDir.initValue`, the algebra's `0_K`). The gate below and the emitter look a
    direction up through these functions instead of naming an algebra, and every match on
    `TropicalDir` is wildcard-free (the `all` list is guarded by `TropicalDir.mem_all`), so a new
    direction is a compile-guided Lean table row, not a predicate in each consumer; the Python tables
    and emitter strings are guarded only by the runner and fixtures. `max` (states at `.negInf`), `min` (`.posInf`). -/
inductive TropicalDir
  | max
  | min
  deriving DecidableEq, BEq, Repr

/-- The admitted algebra of direction `d` for a plan of storage kind `kind`. No wildcard arm. -/
private def TropicalDir.algebra : TropicalDir → LeanNCD.StorageKind → ContractionAlgebra
  | .max, .float64 => admittedAlgebraMax
  | .max, .float32 => admittedAlgebraF32Max
  | .min, .float64 => admittedAlgebraMin
  | .min, .float32 => admittedAlgebraF32Min

/-- The `StateInit` a scan state of direction `d` starts at (its algebra's `0_K`). No wildcard arm. -/
private def TropicalDir.initValue : TropicalDir → StateInit
  | .max => .negInf
  | .min => .posInf

/-- Every direction, in declaration order. A list literal is NOT exhaustiveness-checked: a new
    constructor must be added here by hand (the lookups below scan this list). -/
def TropicalDir.all : List TropicalDir := [.max, .min]

-- Completeness guard: the gate and the emitter both scan `all`, so a direction forgotten there is
-- now a build error here (the list literal itself is not exhaustiveness-checked).
theorem TropicalDir.mem_all (d : TropicalDir) : d ∈ TropicalDir.all := by cases d <;> simp [TropicalDir.all]

/-- The direction whose algebra `alg` is, under EITHER storage kind (storage-agnostic: the emitter
    picks record keys from the algebra alone, after the gate has already tied it to the plan's
    kind). `none` for every non-tropical algebra. -/
def TropicalDir.ofAlgebra? (alg : ContractionAlgebra) : Option TropicalDir :=
  TropicalDir.all.find? fun d => alg == d.algebra .float64 || alg == d.algebra .float32

/-- The direction whose algebra for storage kind `kind` is `alg` (the gate's lookup: an algebra of
    the other precision is not admitted). -/
private def TropicalDir.ofAlgebraFor? (kind : LeanNCD.StorageKind) (alg : ContractionAlgebra) :
    Option TropicalDir :=
  TropicalDir.all.find? fun d => alg == d.algebra kind

/-- Additive render-only policy. Evidence, candidates, einsum and scatter use `realOnly`.
    `maxPlus` admits the tropical statements, one per `TropicalDir` (the constructor keeps its
    historical name; max-plus and min-plus), each with its Boolean-source reads and its
    `TropicalDir.initValue` scan states.
    `booleanReach` is a SUPERSET of `maxPlus` (everything `maxPlus` admits, verbatim) that also admits
    the Boolean-reachability statements: a Boolean destination under `admittedAlgebraBool` over
    Boolean sources, and a Boolean source under the graph's real sum-product algebra (a real
    destination reading a Boolean relation, e.g. `Closed := Reach[...]`). It never admits a real
    source in a Boolean statement (so `realToBool` casts stay refused) or any other algebra. -/
inductive JaxRenderProfile
  | realOnly
  | maxPlus
  | booleanReach
  deriving BEq

/-- Whether the profile admits the tropical statements (every `TropicalDir`: its algebra, its
    Boolean-source reads and its `initValue` scan states): `maxPlus` and its superset
    `booleanReach`. No wildcard arm. -/
private def JaxRenderProfile.admitsTropical : JaxRenderProfile → Bool
  | .realOnly => false
  | .maxPlus => true
  | .booleanReach => true

/-- Whether the profile admits the Boolean-reachability statements: `booleanReach` only. -/
private def JaxRenderProfile.admitsBoolean : JaxRenderProfile → Bool
  | .realOnly => false
  | .maxPlus => false
  | .booleanReach => true

/-- Whether the profile admits a scan state starting at `init`: `.zero` under every profile; a
    tropical init iff the profile admits the tropical statements AND some `TropicalDir` starts its
    states there. The gate does not tie the init to the algebra (`checkScanPlan` does, as
    `stateInitAlgebraMismatch`). No wildcard arm. -/
private def JaxRenderProfile.admitsStateInit (profile : JaxRenderProfile) (init : StateInit) : Bool :=
  match init with
  | .zero => true
  | .negInf | .posInf => profile.admitsTropical && TropicalDir.all.any (·.initValue == init)

/-- The support policy itself, over a raw assignment already known to check against `sigs`.
    PRIVATE: the context-free half is never a gate on its own — `checkJaxAssignSupport` below is the
    only way in, precisely so a caller cannot skip the `checkAssign` re-run and hand this function a
    table the assignment does not actually satisfy.

    Declared order, which fixtures pin: destination dtype, then algebra, then the context shape, then
    factors in original term/factor order (source dtype before unary within each factor). This
    mirrors `checkAssign`'s own coarse order (destination, algebra, per-term context projection,
    then factors), so the two agree on WHERE the context sits among the properties they both
    inspect. Consequences the fixtures pin in both directions: a Boolean-destination assignment
    whose source is ALSO Boolean reports the destination, a contextful assignment with a Boolean
    DESTINATION or a tropical algebra reports that (they precede), and a contextful assignment with
    a Boolean SOURCE or a unary read reports the CONTEXT (it precedes them).

    The context check reads `a.contextShape` alone; no parallel `terms.any (·.contextPos ≠ #[])`
    conjunct is coded on top of it, because that state is unreachable rather than merely unlikely.
    `checkAssignCore` — re-run under `sigs` by the gate below before any of this, through whichever
    of `checkAssign`/`checkAssignF32` matches the evidence's storage kind; this clause is one of the
    ones the two carriers share verbatim — forces
    `t.contextProjection == a.contextShape` (`contextProjectionMismatch`) and
    `t.positionsPartition`, and the latter puts every `contextPos` entry in range, so
    `contextShape = #[]` implies every term's `contextPos = #[]` for anything that can reach here. A
    term/assignment disagreement is therefore rejected by the `checkAssign` re-run as
    `invalidSignatureContext` carrying the checker's own `PlanError` — NOT conflated into this
    rejection — which the fixtures pin. Same judgement (and same reason: mutation cannot reach a
    conjunct nothing can construct the state for) that `EinsumLabelExtents` records for its own
    absent size tie.

    `allowUnary` (default `false`) is the one opt-in for an inline unary read: only the
    `affineReference` renderer passes `true` — for an assignment, for a scatter's compute half
    (`checkJaxScatterSupport`) and for a scan block's assignments and scratch scatters — because its
    runtime applies the function after the zero-pad through one assignment machinery. Every other
    caller — `einsumOnly`, the candidate conversions, the production validators — keeps the default
    and so keeps the located `unaryFactor` refusal. The declared order is unchanged: source dtype is
    still checked before the unary.

    `allowContext` (default `false`) is the one opt-in for a contextful assignment: only
    `checkJaxScanSupport` below passes `true`, for the assignments of a scan's two blocks (the step
    block's assignments are contextful by construction; the scan runtime binds the step axis). Every
    other caller keeps the located `contextualAssignment` refusal. -/
private def jaxAssignSupported (sigs : Array TensorSignature) (nodeIndex : Option Nat)
    (kind : LeanNCD.StorageKind) (a : AssignPlan) (allowUnary : Bool := false)
    (allowContext : Bool := false) (profile : JaxRenderProfile := .realOnly) :
    Except JaxSupportError Unit := do
  let (realDType, realAlgebra) := jaxRealCarrier kind
  let tropical := profile.admitsTropical && (TropicalDir.ofAlgebraFor? kind a.algebra).isSome
  let boolean := profile.admitsBoolean && a.algebra == admittedAlgebraBool
  -- A Boolean SOURCE is admitted under a tropical algebra, under the Boolean algebra, and (Boolean-capable
  -- profiles only) under the graph's real sum-product algebra; a REAL source never in a Boolean
  -- statement (so a `realToBool` read, which needs a non-Boolean source, is refused here).
  let boolSourceOk := tropical || boolean || (profile.admitsBoolean && a.algebra == realAlgebra)
  match sigs[a.destinationSlot]? with
  | none => throw (.invalidSignatureContext nodeIndex (.here (.slotOutOfRange a.destinationSlot sigs.size)))
  | some destSig =>
      unless destSig.dtype == realDType || (boolean && destSig.dtype == .bool) do
        throw (.destinationDType nodeIndex a.destinationSlot destSig.dtype)
  unless a.algebra == realAlgebra || tropical || boolean do
    throw (.unsupportedAlgebra nodeIndex a.algebra)
  unless allowContext || a.contextShape.isEmpty do
    throw (.contextualAssignment nodeIndex a.contextShape)
  for h : ti in [0 : a.terms.size] do
    let t := a.terms[ti]
    for h2 : fi in [0 : t.factors.size] do
      match t.factors[fi] with
      | .iverson _ => pure ()  -- the existing located Iverson rejection owns this case
      | .read f =>
        match sigs[f.sourceSlot]? with
        | none => throw (.invalidSignatureContext nodeIndex (.here (.slotOutOfRange f.sourceSlot sigs.size)))
        | some srcSig =>
            unless (srcSig.dtype == realDType && !boolean) || (boolSourceOk && srcSig.dtype == .bool) do
              throw (.sourceDType nodeIndex ti fi srcSig.dtype)
        unless allowUnary || f.unary.isNone do
          throw (.unaryFactor nodeIndex ti fi)

/-- The one body behind `checkJaxAssignSupport` (`allowContext := false`) and `checkJaxScanSupport`
    (`allowContext := true`): re-run the mode-appropriate assignment checker under `sigs`, then the
    private support policy. PRIVATE so the context opt-in is reachable only from the scan gate. -/
private def checkJaxAssignSupportCtx (sigs : Array TensorSignature) (nodeIndex : Option Nat)
    (checked : CheckedAssignPlan) (allowUnary allowContext : Bool)
    (profile : JaxRenderProfile := .realOnly) : Except JaxSupportError Unit := do
  let recheck := checkAssignCore checked.storageKind sigs checked.plan
  match recheck with
  | .error e => throw (.invalidSignatureContext nodeIndex e)
  | .ok _ => pure ()
  jaxAssignSupported sigs nodeIndex checked.storageKind checked.plan allowUnary allowContext profile

/-- The typed, context-bearing cross-module support gate: the supplied complete signature table is
    the assignment's semantic authority, so the assignment checker is RE-RUN under it before the JAX
    support policy is applied. A table that is structurally incompatible with the same raw assignment
    (a different shape at a read slot, say) fails as `invalidSignatureContext` carrying the checker's
    own `PlanError`, rather than being used for its dtype tags alone.

    The re-run uses the MODE-APPROPRIATE checker — `checkAssign` for `.float64` evidence,
    `checkAssignF32` for `.float32` — selected from the evidence's own `storageKind` rather than
    fixed to the binary64 one, and the same `storageKind` then selects the policy's real carrier
    (`jaxRealCarrier`): a binary32 assignment is checked by the binary32 checker and admitted by the
    binary32 policy, and a refusal it does earn (a Boolean destination in a binary32
    graph, say) is reported as the LOCATED policy error — never collapsed into
    `invalidSignatureContext` carrying the binary64 checker's `dtypeNotAdmitted`, which would
    misreport a perfectly well-formed binary32 assignment as a caller signature-table defect.
    `CheckedAssignPlan.storageKind` is set by whichever public checker produced the evidence and
    cannot be forged (`private mk ::`), so this dispatch reads the evidence's own carrier, not a
    caller convention. There is deliberately no third arm: a later carrier extends
    `LeanNCD.StorageKind` and this match fails to compile until its checker is named here.

    `allowUnary` defaults to `false`; see `jaxAssignSupported`.

    This is the one helper both the production validators here and the experimental renderers /
    candidate conversions in `jax_emit/EvalPlanCodegen.lean` call; the latter maps its
    result into that module's own `JaxCodegenError` vocabulary. -/
def checkJaxAssignSupport (sigs : Array TensorSignature) (nodeIndex : Option Nat)
    (checked : CheckedAssignPlan) (allowUnary : Bool := false)
    (profile : JaxRenderProfile := .realOnly) : Except JaxSupportError Unit :=
  checkJaxAssignSupportCtx sigs nodeIndex checked allowUnary false profile

/-- The scatter counterpart of `checkJaxAssignSupport`: a scatter's COMPUTE half is graded by the very
    same private policy (`jaxAssignSupported` — one rule, no second copy), after the scatter checker
    is re-run under `sigs` through the carrier matching the evidence's own `storageKind`
    (`checkScatter`/`checkScatterF32`). The re-run is the scatter checker, not `checkAssign`: a
    scatter's compute half registers the DESTINATION extent while its `outputShape` is the SOURCE
    domain, so `checkAssign` would refuse every scatter. This verdict covers only the compute half's
    semantics (dtype, algebra, context, plain reads); the placement map's own rendering is the
    caller's. Evidence for the rendering path only: no `JaxKernelCandidate` carries a scatter, so
    `JaxExecutableWellFormed` still refuses every scatter step.

    `allowUnary` and `allowContext` (both default `false`) are forwarded to the shared policy, which
    owns their meaning (see `jaxAssignSupported`): the render path and the scan gate pass `allowUnary`.

    `profile` (default `.realOnly`) is forwarded to the shared policy, which also decides the
    DESTINATION: the graph's real carrier under every profile, or a Boolean destination under a
    Boolean-capable profile with the Boolean algebra (the Lean compile path admits such a scatter, and
    `.booleanReach` renders it; a real source into it stays refused as `sourceDType`). -/
def checkJaxScatterSupport (sigs : Array TensorSignature) (nodeIndex : Option Nat)
    (checked : CheckedScatterPlan) (profile : JaxRenderProfile := .realOnly)
    (allowContext : Bool := false) (allowUnary : Bool := false) :
    Except JaxSupportError Unit := do
  let recheck := checkScatterCore checked.storageKind sigs checked.plan
  match recheck with
  | .error e => throw (.invalidSignatureContext nodeIndex e)
  | .ok _ => pure ()
  jaxAssignSupported sigs nodeIndex checked.storageKind checked.plan.compute allowUnary allowContext profile

/-- The scan runtime steps exactly one history axis. Its own predicate so it is testable on a raw
    plan too (`ScanJaxGateTest` also pins it on the compiled two-axis `coupledSched`). -/
def jaxScanSingleAxis (raw : RawScanPlan) : Bool := raw.historyExtents.size == 1

/-- The scan counterpart of `checkJaxAssignSupport`: one verdict for a checked scan node, decided in
    this declared order (only state-before-assign is pinned): the history-axis count (`scanMultiAxis`, unless there is
    exactly one), each state's `initValue` in state order (`scanNonRealState`, unless
    `JaxRenderProfile.admitsStateInit` admits it: `.zero` always), then
    every `.assign` step of the BASE block followed by every one of the STEP block, each through the
    same re-run + private policy as an outer assignment but under the BLOCK's own `tensorSigs` (the
    table `checkPlanBlock` checked it against), with `allowUnary := true` (the `affineReference`
    runtime applies a unary read) and `allowContext := true` (the step block's assignments are
    contextful by construction); a block's scratch scatter goes through `checkJaxScatterSupport` with
    the same two opt-ins. `.pointwise`/`.axiswise` block steps need no gate here, exactly as
    at the outer level (their checkers already ran under the block's table). The closed scan
    policies (`iterationOrder`/`boundaryPolicy`/`snapshotPolicy`) are single-valued, so no check.
    Every error is located at the scan's OUTER step index `nodeIndex`; an assignment refusal's
    term/factor indices are relative to its own block, which this verdict does not name. -/
def checkJaxScanSupport (nodeIndex : Nat) (checked : CheckedScanPlan)
    (profile : JaxRenderProfile := .realOnly) :
    Except JaxSupportError Unit := do
  let raw := checked.raw
  unless jaxScanSingleAxis raw do
    throw (.scanMultiAxis nodeIndex)
  for h : si in [0 : raw.states.size] do
    unless profile.admitsStateInit raw.states[si].initValue do
      throw (.scanNonRealState nodeIndex si)
  for (block, evidence) in [(raw.baseBlock, checked.checkedBase), (raw.stepBlock, checked.checkedStep)] do
    for e in evidence.checkedNodes do
      match e with
      | .assign a => checkJaxAssignSupportCtx block.tensorSigs (some nodeIndex) a true true profile
      | .pointwise _ | .axiswise _ => pure ()
      -- a scratch scatter: the top-level scatter gate under the block's table, contextful.
      | .scatter s =>
          checkJaxScatterSupport block.tensorSigs (some nodeIndex) s profile (allowContext := true)
            (allowUnary := true)

/-- `Bool` view of the support gate, for the `Bool`-valued validators below. -/
private def jaxSupportOk (sigs : Array TensorSignature) (checked : CheckedAssignPlan) : Bool :=
  match checkJaxAssignSupport sigs none checked with
  | .ok _ => true
  | .error _ => false

/-- Whether one factor's precomputed table is the CORRECT table for its own term's iteration basis
    and its own source: the table's `source` matches the factor's own `sourceSlot`, and its stored
    `safeIndex`/`validMask` are exactly (`Array`'s derived `BEq`, i.e. equal length and pointwise
    equal) the pair `buildFactorTable` (`Tables.lean`, the very function the emitter builds a
    candidate's table with) derives from `factor` itself. That recomputation, from the checked
    factor's own geometry, is the semantic source a candidate's stored table is checked AGAINST,
    not merely a shape/bounds sanity check on the stored table itself. A table
    with every `safeIndex` entry replaced by `0` (but otherwise the right length and in-bounds) used
    to still pass here before this check existed — length/bounds alone cannot tell a genuinely wrong
    gather from a right one; equality against the recomputed table can. -/
private def affineFactorTableValid (iterationShape : Array Nat) (factor : ReadPlan)
    (table : AffineTableReadCandidate) : Bool :=
  let (expectedIndex, expectedMask) := buildFactorTable iterationShape factor
  table.source == factor.sourceSlot &&
  table.safeIndex == expectedIndex &&
  table.validMask == expectedMask

/-- Whether one term's array of per-factor tables corresponds to that term's own factor list
    (one table per factor, `tables.size = term.factors.size`) and each table is individually valid
    (`affineFactorTableValid`) against that term's own iteration basis (`term.iterationShape`).
    An `.iverson` predicate factor is NOT a read: a term containing one has no valid affine-table
    lowering, so `hasIverson` rejects it explicitly up front — NOT relying on the size check alone,
    since `loweringToAffineTableCandidate`'s `filterMap` happens to shrink `tables` below
    `term.factors.size` whenever a factor is dropped, but that shrinkage is a coincidence of how the
    candidate is built today, not a guarantee this validator should lean on. -/
private def affineTermTablesValid (term : TermPlan) (tables : Array AffineTableReadCandidate) : Bool :=
  !term.hasIverson &&
  tables.size == term.factors.size &&
  (term.factors.zip tables).all
    (fun (factor, table) => match factor with
      | .read r => affineFactorTableValid term.iterationShape r table
      | .iverson _ => false)

/-- Validate an affine-table kernel candidate against its own semantic source AND against the
    caller-supplied complete signature table, which is this standalone entry's semantic authority:
    `checkJaxAssignSupport` re-runs the kind-appropriate checker under `sigs` and applies the
    JAX support policy FIRST, so a Boolean-destination, Boolean-source, tropical, unary-read, or
    contextful assignment can never reach the structural table check and be stamped
    with a reference label (`orderedReference64`/`orderedReference32`).
    Structurally: one table array per term (`tables.size = semanticAssignment.plan.terms.size`, per
    `OrderedAffineTableKernelCandidate`'s doc comment "one per term, then per factor"), and every
    per-term table array individually valid (`affineTermTablesValid`). -/
def validateAffineTable (sigs : Array TensorSignature)
    (kernel : OrderedAffineTableKernelCandidate) : Bool :=
  let terms := kernel.semanticAssignment.plan.terms
  jaxSupportOk sigs kernel.semanticAssignment &&
  kernel.tables.size == terms.size &&
  (terms.zip kernel.tables).all (fun (term, tableRow) => affineTermTablesValid term tableRow)

/-- The iteration positions one checked read factor's coefficient rows project onto, in
    coefficient-row order — i.e. the labels `lowerFactor` (`EvalPlanCodegen.lean`) would emit for it.
    `none` — no valid einsum operand at all — when any coefficient row is not a pure single-`1`
    projection (`rowProjectionTarget`, `Tables.lean`, the recognizer `lowerFactor` itself calls) or
    any bias entry is nonzero, exactly the two shapes that
    function rejects as `.nonProjectionRow`/`.nonzeroAffineBias`.

    The one recomputation behind the term verdicts the einsum emitter asks of the checked factors:
    which iteration positions a factor COVERS (`einsumTermCoverage`) and which label extents it is
    emitted with (`einsumTermLabelExtents`). -/
private def einsumFactorPositions (f : ReadPlan) : Option (Array Nat) :=
  if f.map.bias.all (· == 0) then
    f.map.coeffs.foldl
      (fun (acc : Option (Array Nat)) row => match acc, rowProjectionTarget row with
        | some ps, some p => some (ps.push p)
        | _, _ => none)
      (some #[])
  else
    none

/-- Whether the `einsumOnly` lowering may render an assignment checked under storage kind `kind`.
    Binary64 only: `jnp.einsum`'s XLA reduction/contraction lowering is not
    bit-exact against the checked binary32 left fold (`papers/f32_jax_spike_results.md`: up to 122
    ULP on a 64×64 contraction, identically eager and under `jax.jit`), and no tolerance-based label
    exists. Called by `EvalPlanCodegen.lean`'s einsum emitter gate.
    No wildcard arm: a later carrier must decide here. -/
def einsumStorageAdmitted : LeanNCD.StorageKind → Bool
  | .float64 => true
  | .float32 => false

/-- Which of one checked term's iteration positions its read factors cover, and what the einsum
    lowering does about the ones they do not. `jnp.einsum` cannot name a label that appears on no
    operand, so an uncovered position has to be handled outside the contraction:

    * `complete` — every position is on some operand; the term is one `jnp.einsum`.
    * `broadcast uncoveredOutput` — only OUTPUT positions are uncovered (listed in `outputPos` order,
      so never empty). The term does not depend on those output axes: the lowering einsums over the
      covered labels and broadcasts the result across the uncovered ones, which is what Dense and the
      affine tables compute for `S[q, k] := Q[q, d] · K[k, d] + b[k]`'s `b[k]` term.
    * `uncoveredReduction position` — a position that is not an output position is on no operand (the
      first such, in position order; it wins over an earlier uncovered output position). The checked
      plan means a repeat-and-reduce over it, which only the affine tables render: an einsum would
      need a `* n` or a ones operand whose fold order differs from Dense's repeated sum, so it is
      refused. A rank-0 output has no output position to broadcast, so every uncovered position
      there is a reduction. -/
inductive EinsumTermCoverage
  | complete
  | broadcast (uncoveredOutput : Array Nat)
  | uncoveredReduction (position : Nat)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- The coverage verdict for one checked term; see `EinsumTermCoverage`. PUBLIC because the emitter
    (`EvalPlanCodegen.lean`'s `lowerTerm`) lives in `jax_emit`, which depends on `LeanNCD`, never the
    reverse, so the one verdict has to live here. It is computed from the CHECKED factors. A factor that is not a valid einsum operand
    (an Iverson predicate, a bias, a non-projection row) covers nothing here; each of those has its
    own located emitter rejection. -/
def einsumTermCoverage (term : TermPlan) : EinsumTermCoverage :=
  let covered := term.factors.foldl
    (fun (acc : Array Nat) factor => match factor with
      | .read f => match einsumFactorPositions f with
        | some ps => acc ++ ps
        | none => acc
      | .iverson _ => acc)
    #[]
  let uncovered := (List.range term.iterationShape.size).filter (fun p => !covered.contains p)
  match uncovered.find? (fun p => !term.outputPos.contains p) with
  | some p => .uncoveredReduction p
  | none =>
      if uncovered.isEmpty then .complete
      else .broadcast (term.outputPos.filter (fun p => uncovered.contains p))

/-- Per-term verdict on einsum LABEL EXTENTS: whether every read factor's SOURCE extents agree with
    the iteration extents of the labels it would be emitted with — source dimension `d`, whose
    coefficient row projects onto iteration position `p` (`einsumFactorPositions`), must satisfy
    `sourceShape[d] = iterationShape[p]`.

    This is a SEMANTIC precondition of the einsum lowering that no structural check can see:
    `jnp.einsum` derives every label's extent from the OPERAND array the label appears on, whereas
    the checked plan derives it from `iterationShape` and zero-pads (`oobPolicy = .zeroPad`, which
    `checkAssign` forces) every source coordinate that falls outside `sourceShape`. When the two
    disagree the rendered contraction does not merely lose precision, it computes a DIFFERENT-SHAPED
    result: `Y[i] := V[i]` with `sourceShape = #[2]` and `iterationShape = #[3]` is a valid checked
    assignment that Dense executes to three values (the third the zero-pad), and renders as `a->a`,
    which returns two. Requiring exact equality is what makes the zero-pad region empty, and only
    then does the rendered einsum mean the same function as the checked plan.

    PUBLIC and LOCATED because `EvalPlanCodegen.lean`'s `lowerAssign` must REJECT the mismatch it
    would otherwise render happily, with a located error naming the offending
    factor/dimension/position. `jax_emit` depends on `LeanNCD`, never the reverse, so the recomputation
    lives here and the emitter calls it.

    `noOperand` is the fail-closed verdict for a factor that has no einsum operand at ALL — an
    `.iverson` predicate, a nonzero affine bias, a non-projection coefficient row, or fewer
    coefficient rows than source dimensions. There are no labels to compare extents for, and each of
    those shapes already has its own rejection in the emitter (`lowerTerm`'s `.iversonFactor` and
    `lowerFactor`'s located `.nonzeroAffineBias`/`.nonProjectionRow`), so this verdict never needs
    to invent one.

    No explicit `positions.size = sourceShape.size` tie is coded: the iteration is over the source
    dimensions, so a SHORT projection array already answers `noOperand` (`positions[d]? = none`), and
    a long one is unreachable — `checkAssign`, which the emitter's support gate re-runs under the
    plan's signature table before calling this, forces `map.coeffs.size = sourceShape.size`
    (`affineRankMismatch`). Coding the tie anyway would be dead logic no fixture can reach —
    confirmed by mutation rather than assumed: bypassing such a tie broke no guard, because nothing
    can construct the state it excludes. -/
inductive EinsumLabelExtents
  | agree
  | noOperand (factorIndex : Nat)
  | mismatch  (factorIndex sourceDim position sourceExtent : Nat) (iterationExtent : Option Nat)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- The first label-extent disagreement in one checked term, in factor then source-dimension order;
    `.agree` when there is none. See `EinsumLabelExtents` for the full contract. `iterationExtent` is
    `none` exactly when the projected position lies outside the term's own iteration basis — a
    disagreement in its own right, reported here rather than silently skipped. -/
def einsumTermLabelExtents (term : TermPlan) : EinsumLabelExtents := Id.run do
  for h : fi in [0 : term.factors.size] do
    match term.factors[fi] with
    | .iverson _ => return .noOperand fi
    | .read f =>
      match einsumFactorPositions f with
      | none => return .noOperand fi
      | some positions =>
          for h2 : d in [0 : f.sourceShape.size] do
            match f.sourceShape[d]?, positions[d]? with
            | some extent, some p =>
                unless term.iterationShape[p]? == some extent do
                  return .mismatch fi d p extent (term.iterationShape[p]?)
            | _, _ => return .noOperand fi
  return .agree

/-- Combined kernel-candidate validity check: dispatches to `validateAffineTable` per candidate
    kind. Bool-valued so it can be used inside `JaxExecutableWellFormed`'s `Array.all` below, which
    needs a `Bool`-returning predicate. -/
def kernelWellFormedBool (sigs : Array TensorSignature) : JaxKernelCandidate → Bool
  | .affineTable kernel => validateAffineTable sigs kernel

/-- Real well-formedness predicate for a kernel candidate UNDER one complete signature table:
    `kernelWellFormedBool sigs candidate = true`. The table is part of the proposition, not an
    ambient assumption — that is what makes a validated kernel's evidence checkable later
    (`JaxExecutableWellFormed` compares each kernel's stored table against the prepared plan's own).
    Decidability must compute this equality: an instance that ignores the predicate's truth would
    defeat `validateAndConstructKernel`'s `decide` check.
-/
def JaxKernelWellFormed (sigs : Array TensorSignature) (candidate : JaxKernelCandidate) : Prop :=
  kernelWellFormedBool sigs candidate = true

/-- `Decidable (b = true)` for `b : Bool` should in principle resolve automatically from
    `DecidableEq Bool`, but instance search does not unfold a plain (non-`@[reducible]`) `def` like
    `JaxKernelWellFormed` to expose that shape. `inferInstanceAs` forces the unfold via definitional equality at
    elaboration time (rather than instance-head matching), then delegates to the ordinary
    `Bool` `DecidableEq` instance. -/
instance (sigs : Array TensorSignature) (candidate : JaxKernelCandidate) :
    Decidable (JaxKernelWellFormed sigs candidate) :=
  inferInstanceAs (Decidable (kernelWellFormedBool sigs candidate = true))

/-- Type-indexed kernel, only creatable by validator (`validateAndConstructKernel`).
    Evidence is fixed at construction and never changes: `aligned` ties the candidate's
    derived evidence label to the index `evidence`, so the private constructor cannot be
    used to mismatch the two even from within this file.

    `signatureContext` is the ONE complete table the validator actually used:
    the public raw candidate records deliberately store no signatures, so this validated witness is
    the single place a table becomes authority-bearing, and `valid` is indexed by it. Storing it
    here is what lets `JaxExecutableWellFormed` tie every step's validation context back to the
    prepared plan instead of trusting a kernel validated under some other table.
-/
structure JaxKernel (evidence : ExecutionEvidence) where private mk ::
  candidate : JaxKernelCandidate
  signatureContext : Array TensorSignature
  aligned : candidateEvidenceLabel candidate = evidence
  valid : JaxKernelWellFormed signatureContext candidate  -- contextual validation

/-- Existential witness hiding the evidence index.
-/
structure SomeJaxKernel where
  evidence : ExecutionEvidence
  kernel : JaxKernel evidence

/-- Why `validateAndConstructKernel` refused to expose evidence for a candidate: either the JAX
    support policy rejected the assignment under the supplied context (retaining the exact located
    `JaxSupportError`), or the candidate's own tables/operands do not match its semantic source. -/
inductive JaxKernelValidationError
  | unsupported (cause : JaxSupportError)
  | invalidCandidate
  deriving DecidableEq, BEq, Repr

/-- Validate a candidate UNDER one complete signature table and construct a private executable
    kernel. Returns `SomeJaxKernel` to hide evidence at the cost of unpacking later.

    The support gate runs FIRST and returns its exact located cause; only then is structural
    well-formedness decided, and only then — inside the `then`-branch, after `h` exists — is the
    evidence label derived at all. An unsupported candidate therefore never reaches
    `candidateEvidenceLabel`, which is itself private for the same reason.
-/
def validateAndConstructKernel (sigs : Array TensorSignature) (candidate : JaxKernelCandidate) :
    Except JaxKernelValidationError SomeJaxKernel := do
  match checkJaxAssignSupport sigs none (candidateAssignment candidate) with
  | .error e => throw (.unsupported e)
  | .ok _ => pure ()
  -- `if h : ... then ... else throw`, not `unless decide ... do throw` + a separate `trivial`
  -- proof: now that `JaxKernelWellFormed` does real (possibly-false) validation, `JaxKernel.valid`
  -- needs an actual proof term, not `trivial` (which only ever proves `True`). The `dite` form
  -- (`if h : P then ...`) is what hands that proof (`h`) to the `then`-branch.
  if h : JaxKernelWellFormed sigs candidate then
    -- Derive the evidence label only after validation passed, and construct the private kernel
    -- with the very table the validation used.
    let evidence := candidateEvidenceLabel candidate
    let kernel : JaxKernel evidence := {
      candidate := candidate
      signatureContext := sigs
      aligned := rfl  -- evidence derivation is deterministic
      valid := h
    }
    return { evidence := evidence, kernel := kernel }
  else
    -- `throw`, not `return .error` — `return` in this `Except` do-block already performs the
    -- `.ok` wrap (`pure`), so `return .error x` would elaborate `.error` against the wrong
    -- expected type (`SomeJaxKernel`, not `Except JaxKernelValidationError SomeJaxKernel`) and
    -- fail to resolve.
    throw .invalidCandidate

/-- Aggregate evidence across an array of kernel evidences, for a plan of storage kind `kind`.
    Returns `orderedReferenceFor kind` only if ALL are; otherwise `optimizationExperiment`.
    The "all" fold is vacuously `true` for the empty array, so an empty step list aggregates to the
    PLAN'S OWN reference claim — `orderedReference32` for a zero-step `.float32` plan, never
    `orderedReference64`. A step carrying the OTHER kind's reference label
    aggregates to `optimizationExperiment`, not to either reference claim.
-/
def aggregateEvidenceList (kind : LeanNCD.StorageKind) (evidences : Array ExecutionEvidence) :
    ExecutionEvidence :=
  if evidences.all (· == orderedReferenceFor kind) then orderedReferenceFor kind
  else .optimizationExperiment

/-- Candidate JAX execution plan (public inspection, not executable).
    Retains the semantic source (`PreparedPlan`) and every step's kernel candidate for validation.
    `aggregated` ties the stored `evidence` to the derived aggregation over `steps`, so a
    `JaxExecutableCandidate` cannot be built claiming evidence its own steps don't support.
-/
structure JaxExecutableCandidate where
  source : PreparedPlan
  steps : Array SomeJaxKernel
  evidence : ExecutionEvidence
  aggregated : evidence = aggregateEvidenceList source.plan.storageKind (steps.map (·.evidence))

/-- `checkPreparedBindings` as the decidable `Bool` `JaxExecutableWellFormed` conjoins. Defined in
    terms of that function, never re-deriving the rule, so the proposition and the error a caller
    receives cannot disagree about which candidates are valid. -/
def preparedBindingsTied (source : PreparedPlan) : Bool :=
  match checkPreparedBindings source with
  | .ok _    => true
  | .error _ => false

/-- Whether one validated kernel really is THIS prepared plan's step `stepIndex`.
    Three obligations, all of which a plan-level caller must satisfy and none of
    which a kernel validated in isolation can supply on its own:

    * its stored validation context is exactly the prepared plan's own complete signature table — a
      kernel validated under some other (say, same-shape all-real) table is not evidence about this
      plan, even if its assignment matches;
    * its candidate's semantic assignment is exactly the checked assignment at that step index —
      re-using step 0's validated kernel at step 1 is rejected, which is what keeps a per-step
      support decision from being cached across steps; and
    * it is still well-formed under that stored table (the same contextual predicate the private
      constructor already required, restated here so the plan-level proposition is self-contained).

    A `.scatter`/`.scan`/`.pointwise`/`.axiswise` step has no JAX kernel at all, so any candidate
    claiming one at that index fails the second obligation. -/
private def stepTiedToPreparedStep (prepared : PreparedPlan) (stepIndex : Nat)
    (sk : SomeJaxKernel) : Bool :=
  sk.kernel.signatureContext == prepared.plan.raw.tensorSigs &&
  (match prepared.plan.checkedNodes[stepIndex]? with
   | some (.local (.assign checked)) => checked.plan == (candidateAssignment sk.kernel.candidate).plan
   | none | some (.local (.scatter _)) | some (.scan _) | some (.local (.pointwise _))
   | some (.local (.axiswise _)) => false) &&
  kernelWellFormedBool sk.kernel.signatureContext sk.kernel.candidate

/-- Validate an executable plan against its own semantic source:
    - step count matches the raw semantic plan's own step count (`candidate.source : PreparedPlan`)
    - every step's validated kernel is tied to the corresponding prepared step
      (`stepTiedToPreparedStep`: stored context = prepared table, candidate assignment = that
      step's checked assignment, and contextual well-formedness under the stored table). A
      context-free check alone could accept a
      kernel validated under an unrelated all-real table, or the same kernel repeated at every step
    - the candidate's own semantic source ties its source-name bindings to its own raw plan
      (`preparedBindingsTied` — required bindings a name-unique permutation of `raw.inputSlots`,
      materialized bindings in range through the shared resolution path and in `prepareEvalPlan`'s
      own publication order). Without this tie the whole `PlanBindings` sidecar would be
      unconstrained: a materialized slot 99 over a two-slot plan, or a `requiredInputs` checked
      against some other plan's `inputSlots`, could receive evidence
    - the evidence-aggregation invariant, restated as the same proposition
      `JaxExecutableCandidate.aggregated` is itself a proof OF (`candidate.aggregated` names a
      proof TERM, not the proposition, so the conjunct must state the equality, not name the term)
-/
def JaxExecutableWellFormed (candidate : JaxExecutableCandidate) : Prop :=
  candidate.steps.size = candidate.source.plan.raw.steps.size ∧
  (candidate.steps.mapIdx (fun i sk => stepTiedToPreparedStep candidate.source i sk)).all id = true ∧
  preparedBindingsTied candidate.source = true ∧
  candidate.evidence =
    aggregateEvidenceList candidate.source.plan.storageKind (candidate.steps.map (·.evidence))

/-- Same rationale as `JaxKernelWellFormed`'s instance above: instance search does not unfold a
    plain `def` to expose the underlying (fully decidable) conjunction, so `inferInstanceAs` forces
    the unfold via definitional equality, then delegates to the ordinary `Nat`/`Bool`/
    `ExecutionEvidence` `DecidableEq` instances combined through `And`'s standard instance. -/
instance (candidate : JaxExecutableCandidate) : Decidable (JaxExecutableWellFormed candidate) :=
  inferInstanceAs (Decidable (candidate.steps.size = candidate.source.plan.raw.steps.size ∧
    (candidate.steps.mapIdx (fun i sk => stepTiedToPreparedStep candidate.source i sk)).all id
      = true ∧
    preparedBindingsTied candidate.source = true ∧
    candidate.evidence =
      aggregateEvidenceList candidate.source.plan.storageKind (candidate.steps.map (·.evidence))))

/-- Type-indexed executable plan, only creatable by validator (`validateAndConstructExecutable`).
    Evidence is fixed at construction: `evidenceAligned` ties the candidate's own `evidence`
    field to the index `evidence`, mirroring `JaxKernel`'s `aligned` above.
-/
structure JaxExecutable (evidence : ExecutionEvidence) where private mk ::
  candidate : JaxExecutableCandidate
  checkedBindings : CheckedPreparedBindings
  evidenceAligned : evidence = candidate.evidence
  valid : JaxExecutableWellFormed candidate

/-- Existential witness hiding the executable's evidence index.
-/
structure SomeJaxExecutable where
  evidence : ExecutionEvidence
  executable : JaxExecutable evidence

/-- Why `validateAndConstructExecutable` refused to expose evidence for a plan-level candidate.
    Mirrors `JaxKernelValidationError`'s shape one tier up, and replaces the three bare `String`
    messages this function used to throw — a caller could not tell an aggregation violation from a
    detached binding from a step mismatch without reading the message text.

    `invalidBindings` carries the located `PreparedBindingsError` (whole-branch review round 4), so
    the reason the source's own bindings do not describe its own raw plan survives to the caller
    instead of collapsing into `invalidCandidate`. -/
inductive JaxExecutableValidationError
  | aggregationMismatch
  | invalidBindings (cause : PreparedBindingsError)
  | invalidCandidate
  deriving DecidableEq, BEq, Repr

/-- Validate a candidate and construct a private executable plan.
    Three checks, mirroring `validateAndConstructKernel`'s shape:
    - the aggregation invariant (`candidate.aggregated` already proves this holds for any
      well-typed candidate, so `decide` on the same equality can never actually fail here — the
      check is kept anyway so a bad aggregation surfaces as a reported error rather than a proof
      obligation silently discharged elsewhere);
    - the binding tie (`checkPreparedBindings`), run BEFORE the whole predicate so its located
      cause reaches the caller — the predicate itself only conjoins the `Bool` view of the same
      function, which cannot say WHICH obligation failed;
    - the real `JaxExecutableWellFormed` predicate, via the same `if h : ... then ... else throw`
      (`dite`) shape `validateAndConstructKernel` uses — `JaxExecutable.valid` needs an actual
      proof term for the predicate, not `trivial` (which only proves `True`).
-/
def validateAndConstructExecutable (candidate : JaxExecutableCandidate) :
    Except JaxExecutableValidationError SomeJaxExecutable := do
  -- No plan-level storage gate: the aggregation below is keyed off
  -- `candidate.source.plan.storageKind`, so a zero-step `.float32` candidate's empty fold is
  -- `orderedReference32` — the truthful claim — and a candidate claiming the other kind's label
  -- cannot satisfy `aggregated` at all.
  unless decide (candidate.evidence =
      aggregateEvidenceList candidate.source.plan.storageKind (candidate.steps.map (·.evidence))) do
    throw .aggregationMismatch
  let checkedBindings ← match checkPreparedBindings candidate.source with
    | .error e => throw (.invalidBindings e)
    | .ok checked => pure checked
  if h : JaxExecutableWellFormed candidate then
    let evidence := candidate.evidence
    let exec : JaxExecutable evidence := {
      candidate := candidate
      checkedBindings
      evidenceAligned := rfl
      valid := h
    }
    return { evidence := evidence, executable := exec }
  else
    throw .invalidCandidate

end LeanNCD.Eval.Plan
