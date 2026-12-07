import LeanNCD.Eval.Plan.Check
import LeanNCD.Eval.Plan.Prepared
import LeanNCD.Eval.Plan.Coordinates

/-!
# JAX evidence-indexed executable kernels — Stage A candidate/validator/executable types (Thread 5)

The JAX executable phase's private-constructor discipline, mirroring the pattern already
established for the checked phase in `Check.lean` (`CheckedAssignPlan`) and `EvalPlan.lean`
(`CheckedEvalPlan`, relocated there in Wave F F3 Task 4). This file owns the full pipeline from
public, pre-validation `Candidate` types through the private,
evidence-indexed `Executable` constructors that are the only way to build one:
`CheckedEvalPlan` → `PreparedPlan` → `JaxExecutableCandidate` → (`validateAndConstructExecutable`)
→ `JaxExecutable`. Real validators (`validateAffineTable`/`validateEinsum`, dispatched through
`kernelWellFormedBool`, plus the plan-level `JaxExecutableWellFormed`) back both private
constructors (`JaxKernel`/`JaxExecutable`) — a candidate whose tables don't match its own semantic
source, or whose einsum lowering silently dropped an axis or a nonzero affine bias, is rejected,
not merely shape-checked.

No lowering logic lives here — `EvalPlanCodegen.lean`'s `einsumOnly`/`affineReference` modes
already exist, and so is the routing in that file's `loweringToAffineTableCandidate`
/`loweringToEinsumCandidate`/`lowerCheckPlanToCandidate`. This file only imports
`LeanNCD.Eval.Plan.Coordinates` for `validateAffineTable`'s own recomputation check (below), the
same shared row-major primitives `EvalPlanCodegen.lean`'s `buildFactorTable` composes — no
JAX/lookup-table/source-name/codegen concept is introduced here.

Task 4.5 (Boolean/predicate outputs) added the SUPPORT half of the gate and the signature-context
ownership the completed spike selected (`papers/jax_signature_evidence_ownership_spike_results.md`,
decision GO B):

* `JaxSupportError`/`checkJaxAssignSupport` reject, with a located typed error, every assignment the
  checked backend admits but this experimental backend cannot render at all — by default (the
  `.realOnly` profile) a Boolean destination, a Boolean source, tropical max/min algebra, an inline
  unary read (only the `affineReference` assignment renderer opts in, via `allowUnary`), and (Task
  4.5 closure) a CONTEXTFUL assignment. The `.maxPlus` render profile (`JaxRenderProfile`) admits
  the tropical statements, one per `TropicalDir` (max-plus and min-plus), `.booleanReach` admits those
  plus the Boolean-reachability statements, and only the `affineReference` renderers pass them.
  Rejection happens BEFORE any candidate, evidence label,
  or Python emission.
* A standalone entry (`validateAffineTable`/`validateEinsum`/`kernelWellFormedBool`/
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

Independently of that ownership question, `validateEinsum` recomputes every operand axis exactly
from the checked factor maps and requires exact `outputAxes = term.outputPos` equality, so a
same-rank, in-range permutation or duplicate is not a valid candidate. It also mirrors the emitter's
three TERM-level structural preconditions (`einsumTermRenderable`: non-empty factors, rank within
`einsumLabelLimit`, complete iteration-position coverage), so acceptance here implies the einsum
lowering actually renders — previously a factor-free, over-rank, or partially-covered candidate was
certified by the validator and then rejected by `lowerTerm`. `einsumLabelLimit` is the one
codegen-derived constant this file states (the emitter's subscript-alphabet size, mirrored not
imported for the dependency-direction reason below, and pinned by a `#guard` on the emitter's side).
Renderability alone is not the standard — agreement is: `einsumTermLabelExtents` additionally
requires every source extent to equal the iteration extent of the label it is emitted with, because
a zero-padded read shorter than its iteration basis renders perfectly well (`a->a`) and returns a
result of a different SHAPE than the checked plan means (`jnp.einsum` takes each label's extent from
the operand, the checked plan takes it from `iterationShape` and zero-pads the rest). That check is
PUBLIC and LOCATED, and the emitter's public `lowerAssign` calls it too rather than re-deriving it,
so the extent rule now rejects on both sides of the same recomputation — the validator refuses the
evidence and the lowering refuses to emit the program.

Spec: `papers/jax_evalplan_architecture.md` §4.3, §7.1 rows 5–6, Appendix D.

NOTE (Thread 5 Task 5, Step 6 grep gate — `grep -E '...' papers/jax_evalplan_architecture.md`,
run from the repo root over every identifier this file and `EvalPlanCodegen.lean`'s Task 5 section
introduce or touch): the doc names `ExecutionEvidence`, `JaxKernel`, `SomeJaxKernel`,
`JaxExecutableCandidate`, `JaxExecutable`, and `JaxExecutableWellFormed` verbatim (Appendix D). It
does NOT name `JaxKernelCandidate`, `AffineTableReadCandidate`, `OrderedAffineTableKernelCandidate`,
`EinsumExperimentKernelCandidate`, `SomeJaxExecutable`, `JaxKernelWellFormed`,
`candidateEvidenceLabel`, `validateAndConstructKernel`, `validateAndConstructExecutable`, or any of
`kernelWellFormedBool`/`validateAffineTable`/`validateEinsum`/`affineFactorTableValid`/
`affineTermTablesValid`/`recomputeAffineFactorTable` (this file) or `lowerCheckPlanToCandidate`/
`loweringToAffineTableCandidate`/`loweringToEinsumCandidate` (`EvalPlanCodegen.lean`) — this is
expected, not a gap: Appendix D is
explicitly this thread's Spec-line "non-copy-ready sketch needing translation to real types" (its
own dependent-type sketch uses parameters not present in this file's flat non-dependent
`JaxKernelCandidate`/table-array split), and the Plan Verification Checklist's own "No copy-paste from Appendix D: Translated
concepts, not code" line already anticipates exactly this kind of naming divergence for
Lean-real-type plumbing and internal validation helpers that Appendix D's sketch never spells out
at that granularity. One genuine drift worth flagging rather than silently translating: this file's
`aggregateEvidenceList` is the doc's `aggregateEvidence` (Appendix D, e.g. line ~1940) under a
different name — same fold-over-an-array-of-evidences concept (`List`-style suffix reflecting that
it takes an `Array`, not a single evidence), not a second, undocumented concept.
-/

namespace LeanNCD.Eval.Plan

/-- Numerical claim an executable kernel is allowed to make.
    - `orderedReference64`: affine-table path over a `.float64` plan, bit-exact against the checked
      binary64 left fold (`runPreparedDense`)
    - `orderedReference32`: affine-table path over a `.float32` plan, bit-exact against the checked
      binary32 left fold (`runPreparedDense32`) — slice F32-JAX. A separate label, never a
      reinterpretation of `orderedReference64`: the two claims name different reference workers
    - `optimizationExperiment`: einsum or other optimization, no reference claim

    Both reference claims are MEASURED on XLA CPU, not proved, and for normal-range values only:
    XLA flushes subnormals to zero, and under `jax.jit` drops a `+0` reduction seed (a `-0` then
    survives where the left fold gives `+0`). See `experiments/jax_bridge/README.md`.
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

/-- Einsum experiment kernel candidate (public, not executable).
    Retains semantic source; no proof of projection-only restriction or label limits yet.
-/
structure EinsumExperimentKernelCandidate where
  semanticAssignment : CheckedAssignPlan  -- the source this refines
  destination : TensorSlot
  operands : Array (Array Nat)  -- one per term factor: source slot, axes (encoded as positions)
  outputAxes : Array Nat

/-- Union of kernel candidates. Evidence is derived, not indexed.
-/
inductive JaxKernelCandidate where
  | affineTable (kernel : OrderedAffineTableKernelCandidate) : JaxKernelCandidate
  | einsum (kernel : EinsumExperimentKernelCandidate) : JaxKernelCandidate

/-- The checked assignment a candidate of either kind refines. -/
private def candidateAssignment : JaxKernelCandidate → CheckedAssignPlan
  | .affineTable k => k.semanticAssignment
  | .einsum k => k.semanticAssignment

/-- Derive the evidence label from a candidate (pure inspection, no validation).

    PRIVATE (Task 4.5, spike selection GO B): a public pre-validation label is the direct bypass of
    the whole gate — a Boolean-source, tropical, or unary-read affine candidate could be handed this
    function and read `orderedReference64` off it before any validator ran. The label is now
    reachable only through `validateAndConstructKernel`'s validated `SomeJaxKernel.evidence`;
    `ExecutableTest` asserts its behavior through that nearest public validator instead of calling
    it directly. -/
private def candidateEvidenceLabel : JaxKernelCandidate → ExecutionEvidence
  | .affineTable k => orderedReferenceFor k.semanticAssignment.storageKind
  | .einsum _ => ExecutionEvidence.optimizationExperiment

/-! ## JAX support policy (Task 4.5)

The experimental JAX backend implements exactly ONE assignment semantics per storage kind: a real
destination under real sum-product (`jaxRealCarrier kind`), gathering plain (non-unary) reads of
that same real dtype, at NO runtime context coordinate.
Boolean algebra, tropical max/min, a Boolean source, an inline unary read, and a contextful
assignment are all admitted by the CHECKED plan and executed by Dense, but have no JAX rendering at
all (an inline unary read has one, in `affineReference` assignments only, behind the explicit
`allowUnary` opt-in) — so they must be rejected with a located, typed error BEFORE any Python is emitted, any
candidate is built, or any `ExecutionEvidence` is exposed. That is the fail-loud half of the
sibling-audit table in `papers/boolean_predicate_output_evalplan.md` §2.5: every "forbidden" cell is
a located rejection here, not a silently-stamped `orderedReference64`.

The supplied `Array TensorSignature` is the caller-facing SEMANTIC AUTHORITY for a standalone entry
point (spike decision GO B): `checkJaxAssignSupport` first re-establishes the evidence's own
assignment checker (`checkAssign` for `.float64`, `checkAssignF32` for `.float32`) for the same raw
assignment UNDER THAT TABLE — a structurally incompatible table is rejected as
`invalidSignatureContext`, not silently used for dtype only — and only then applies the support
policy. Plan-level entry points never accept a caller table; they derive
`PreparedPlan.plan.raw.tensorSigs`.

Binary32 is admitted here since slice F32-JAX (`jaxRealCarrier` keys the policy's real carrier off
the evidence's storage kind); a refusal it does earn (a Boolean destination, say) comes FROM THE
SUPPORT POLICY as a located error, not from the re-run. Running the binary64 checker over binary32
evidence would report the graph's own, correct carrier as a caller table defect — a true rejection for a false reason. -/

/-- Every located way the experimental JAX backend refuses an otherwise-checked assignment.

    Locators are the ones actually available at each rejection: the outer step index everywhere, the
    ORIGINAL all-factor term/factor indices for a per-factor rejection (never a reindexed
    read-only index), and the slot for the destination rejection. A source rejection carries its
    dtype rather than its slot — the slot is recoverable from the term/factor locator, and the
    4-tuple `nodeIndex termIndex factorIndex dtype` is what the fixtures pin exactly. -/
inductive JaxSupportError
  | destinationDType       (nodeIndex : Nat) (slot : TensorSlot) (dtype : ScalarDType)
  | unsupportedAlgebra     (nodeIndex : Nat) (algebra : ContractionAlgebra)
  -- Task 4.5 closure: the assignment is evaluated at a runtime context coordinate
  -- (`AssignPlan.contextShape` non-empty, every term binding it at its own `contextPos`), which
  -- this backend's kernels have no parameter for at all. Assignment-level, like
  -- `unsupportedAlgebra`: the outer step index is the only locator available, and the rejected
  -- `contextShape` is carried for the same reason that constructor carries its algebra.
  | contextualAssignment   (nodeIndex : Nat) (contextShape : Array Nat)
  | sourceDType            (nodeIndex termIndex factorIndex : Nat) (dtype : ScalarDType)
  | unaryFactor            (nodeIndex termIndex factorIndex : Nat)
  | invalidSignatureContext (nodeIndex : Nat) (cause : PlanError)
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
    storage kind `kind` (slice F32-JAX). Keyed off the evidence's own storage kind rather than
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
    conjunct nothing can construct the state for) that `einsumFactorLabelExtentsAgree` records for
    its own absent size tie.

    `allowUnary` (default `false`) is the one opt-in for an inline unary read: only the
    `affineReference` assignment renderer passes `true` (its runtime applies the function after the
    zero-pad). Every other caller — `einsumOnly`, both candidate conversions, the production
    validators, scatter — keeps the default and so keeps the located `unaryFactor` refusal. The
    declared order is unchanged: source dtype is still checked before the unary.

    `allowContext` (default `false`) is the one opt-in for a contextful assignment: only
    `checkJaxScanSupport` below passes `true`, for the assignments of a scan's two blocks (the step
    block's assignments are contextful by construction; the scan runtime binds the step axis). Every
    other caller keeps the located `contextualAssignment` refusal. -/
private def jaxAssignSupported (sigs : Array TensorSignature) (nodeIndex : Nat)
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
  | none => throw (.invalidSignatureContext nodeIndex (.slotOutOfRange a.destinationSlot sigs.size))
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
        | none => throw (.invalidSignatureContext nodeIndex (.slotOutOfRange f.sourceSlot sigs.size))
        | some srcSig =>
            unless (srcSig.dtype == realDType && !boolean) || (boolSourceOk && srcSig.dtype == .bool) do
              throw (.sourceDType nodeIndex ti fi srcSig.dtype)
        unless allowUnary || f.unary.isNone do
          throw (.unaryFactor nodeIndex ti fi)

/-- The one body behind `checkJaxAssignSupport` (`allowContext := false`) and `checkJaxScanSupport`
    (`allowContext := true`): re-run the mode-appropriate assignment checker under `sigs`, then the
    private support policy. PRIVATE so the context opt-in is reachable only from the scan gate. -/
private def checkJaxAssignSupportCtx (sigs : Array TensorSignature) (nodeIndex : Nat)
    (checked : CheckedAssignPlan) (allowUnary allowContext : Bool)
    (profile : JaxRenderProfile := .realOnly) : Except JaxSupportError Unit := do
  let recheck :=
    match checked.storageKind with
    | .float64 => checkAssign sigs checked.plan
    | .float32 => checkAssignF32 sigs checked.plan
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
    binary32 policy (slice F32-JAX), and a refusal it does earn (a Boolean destination in a binary32
    graph, say) is reported as the LOCATED policy error — never collapsed into
    `invalidSignatureContext` carrying the binary64 checker's `dtypeNotAdmitted`, which would
    misreport a perfectly well-formed binary32 assignment as a caller signature-table defect.
    `CheckedAssignPlan.storageKind` is set by whichever public checker produced the evidence and
    cannot be forged (`private mk ::`), so this dispatch reads the evidence's own carrier, not a
    caller convention. There is deliberately no third arm: a later carrier extends
    `LeanNCD.StorageKind` and this match fails to compile until its checker is named here.

    `allowUnary` defaults to `false`; see `jaxAssignSupported`.

    This is the one helper both the production validators here and the experimental renderers /
    candidate conversions in `experiments/jax_bridge/EvalPlanCodegen.lean` call; the latter maps its
    result into that module's own `JaxCodegenError` vocabulary. -/
def checkJaxAssignSupport (sigs : Array TensorSignature) (nodeIndex : Nat)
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

    `profile` (default `.realOnly`) is forwarded to the shared policy. The destination must be the
    graph's real carrier under EVERY profile: the Lean compile path admits a Boolean-destination scatter,
    so a compiled one reaches here and the closing check is its only refusal on the JAX side
    (`.booleanReach` alone would admit it). -/
def checkJaxScatterSupport (sigs : Array TensorSignature) (nodeIndex : Nat)
    (checked : CheckedScatterPlan) (profile : JaxRenderProfile := .realOnly) :
    Except JaxSupportError Unit := do
  let recheck :=
    match checked.storageKind with
    | .float64 => checkScatter sigs checked.plan
    | .float32 => checkScatterF32 sigs checked.plan
  match recheck with
  | .error e => throw (.invalidSignatureContext nodeIndex e)
  | .ok _ => pure ()
  jaxAssignSupported sigs nodeIndex checked.storageKind checked.plan.compute false false profile
  -- A Boolean DESTINATION scatter stays refused under every profile: the Lean compile path admits it, so a
  -- compiled predicate scatter reaches here, and `.booleanReach` alone would admit it. JAX has no Boolean
  -- scatter runtime yet. Under `.realOnly`/`.maxPlus` the call above has already thrown the same error.
  match sigs[checked.plan.compute.destinationSlot]? with
  | some destSig =>
      unless destSig.dtype == (jaxRealCarrier checked.storageKind).1 do
        throw (.destinationDType nodeIndex checked.plan.compute.destinationSlot destSig.dtype)
  | none => pure ()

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
    contextful by construction). `.pointwise`/`.axiswise` block steps need no gate here, exactly as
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
      | .assign a => checkJaxAssignSupportCtx block.tensorSigs nodeIndex a true true profile
      | .pointwise _ | .axiswise _ => pure ()

/-- `Bool` view of the support gate, for the `Bool`-valued validators below. -/
private def jaxSupportOk (sigs : Array TensorSignature) (checked : CheckedAssignPlan) : Bool :=
  match checkJaxAssignSupport sigs 0 checked with
  | .ok _ => true
  | .error _ => false

/-- Recompute the correct `(safeIndex, validMask)` pair for one factor against a given iteration
    basis, straight from the shared coordinate primitives (`Coordinates.lean`): enumerate the basis
    in row-major order (`allCoords`), apply the factor's own affine map (`applyAffine`), and either
    flatten to a safe index (`flatIndex`) when every source dimension is in range
    (`inBoundsPerDim`), or record `0`/`false`. Byte-for-byte the same fold as
    `EvalPlanCodegen.lean`'s `buildFactorTable` (the exact primitive `loweringToAffineTableCandidate`
    calls to build a candidate's table in the first place) — duplicated here, not imported, because
    `experiments/jax_bridge` depends on `LeanNCD`, not the reverse, so this production module cannot
    import that experimental one. This is the semantic source `validateAffineTable` below checks a
    candidate's stored table AGAINST, not merely a shape/bounds sanity check on the stored table
    itself. -/
private def recomputeAffineFactorTable (iterationShape : Array Nat) (factor : ReadPlan) :
    Array Nat × Array Bool :=
  (allCoords iterationShape.toList).foldl
    (fun (acc : Array Nat × Array Bool) iter =>
      let (idxs, masks) := acc
      let src := applyAffine factor.map iter
      let shape := factor.sourceShape.toList
      if inBoundsPerDim shape src then
        (idxs.push (flatIndex shape (src.map Int.toNat)), masks.push true)
      else
        (idxs.push 0, masks.push false))
    (#[], #[])

/-- Whether one factor's precomputed table is the CORRECT table for its own term's iteration basis
    and its own source: the table's `source` matches the factor's own `sourceSlot`, and its stored
    `safeIndex`/`validMask` are exactly (`Array`'s derived `BEq`, i.e. equal length and pointwise
    equal) the pair `recomputeAffineFactorTable` derives independently from `factor` itself. A table
    with every `safeIndex` entry replaced by `0` (but otherwise the right length and in-bounds) used
    to still pass here before this check existed — length/bounds alone cannot tell a genuinely wrong
    gather from a right one; equality against the recomputed table can. -/
private def affineFactorTableValid (iterationShape : Array Nat) (factor : ReadPlan)
    (table : AffineTableReadCandidate) : Bool :=
  let (expectedIndex, expectedMask) := recomputeAffineFactorTable iterationShape factor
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
    caller-supplied complete signature table, which is this standalone entry's semantic authority
    (spike decision GO B): `checkJaxAssignSupport` re-runs `checkAssign` under `sigs` and applies the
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

/-- Whether one `AffineMap` row is a pure single-`1` projection, and onto which iteration position.
    `none` covers every non-projection shape at once (a zero row, a non-unit coefficient, or more
    than one nonzero entry).

    Deliberately a PRIVATE, production-local copy of `EvalPlanCodegen.lean`'s `rowProjectionTarget`
    rather than an import of it: `experiments/jax_bridge` depends on `LeanNCD`, never the reverse, so
    importing the experimental recognizer here would invert the dependency direction. Same
    duplicate-for-dependency-direction rationale as `recomputeAffineFactorTable` above (which mirrors
    that module's `buildFactorTable`), and the same consequence: this copy is the SEMANTIC SOURCE
    `validateEinsum` recomputes a candidate's operand row from, not a re-use of the builder's own
    output. -/
private def rowProjectionPosition (row : Array Int) : Option Nat :=
  let nonzero := (List.range row.size).zip row.toList |>.filter (fun (_, c) => c != 0)
  match nonzero with
  | [(p, 1)] => some p
  | _ => none

/-- The iteration positions one checked read factor's coefficient rows project onto, in
    coefficient-row order — i.e. the labels `lowerFactor` (`EvalPlanCodegen.lean`) would emit for it.
    `none` — no valid einsum operand at all — when any coefficient row is not a pure single-`1`
    projection (`rowProjectionPosition`) or any bias entry is nonzero, exactly the two shapes that
    function rejects as `.nonProjectionRow`/`.nonzeroAffineBias`.

    Split out of `expectedEinsumOperandRow` below because the same recomputation answers two
    different questions the emitter asks: which row this factor must lower to, and which iteration
    positions it COVERS (`einsumTermRenderable`). -/
private def einsumFactorPositions (f : ReadPlan) : Option (Array Nat) :=
  if f.map.bias.all (· == 0) then
    f.map.coeffs.foldl
      (fun (acc : Option (Array Nat)) row => match acc, rowProjectionPosition row with
        | some ps, some p => some (ps.push p)
        | _, _ => none)
      (some #[])
  else
    none

/-- The EXACT einsum operand row one checked read factor must lower to: its own source slot,
    followed by the single projection target of EVERY coefficient row, in coefficient-row order
    (`einsumFactorPositions`). `none` exactly when that recomputation has no answer.

    This is a recomputation from the CHECKED factor, not an inspection of the candidate's stored row:
    `validateEinsum` compares the stored row against this one for exact equality, so a same-rank,
    in-range permutation (`#[slot, 1, 0]` for an identity read) or a duplicate (`#[slot, 0, 0]`) is
    rejected — neither is the row this factor means. -/
private def expectedEinsumOperandRow (f : ReadPlan) : Option (Array Nat) :=
  (einsumFactorPositions f).map (fun ps => #[f.sourceSlot] ++ ps)

/-- Whether the `einsumOnly` lowering may render an assignment checked under storage kind `kind`.
    Binary64 only (slice F32-JAX): `jnp.einsum`'s XLA reduction/contraction lowering is not
    bit-exact against the checked binary32 left fold (`papers/f32_jax_spike_results.md`: up to 122
    ULP on a 64×64 contraction, identically eager and under `jax.jit`), and no tolerance-based label
    exists. Shared by `validateEinsum` here and `EvalPlanCodegen.lean`'s einsum emitter gate, so the
    validator's "acceptance implies `lowerAssign` renders" invariant also covers the storage kind.
    No wildcard arm: a later carrier must decide here. -/
def einsumStorageAdmitted : LeanNCD.StorageKind → Bool
  | .float64 => true
  | .float32 => false

/-- How many distinct subscript labels one einsum term may use: the size of the emitter's own
    subscript alphabet (`EvalPlanCodegen.lean`'s `labelTable`, `'a'`–`'z'`).

    Mirrored here rather than imported, for the same dependency-direction reason as
    `rowProjectionPosition`/`recomputeAffineFactorTable` (`experiments/jax_bridge` depends on
    `LeanNCD`, never the reverse) — but PUBLIC, unlike those two, precisely so the emitter can pin
    its own table against it (`#guard labelTable.size == einsumLabelLimit`) rather than letting the
    two drift apart silently. -/
def einsumLabelLimit : Nat := 26

/-- Every structural precondition `EvalPlanCodegen.lean`'s `lowerTerm` imposes on ONE checked term,
    over and above the per-factor row shape `expectedEinsumOperandRow` already recomputes. Each
    conjunct mirrors one located emitter rejection:

    * `factors` is non-empty — `.emptyTerm`. `checkAssign` genuinely admits a factor-free term
      (nothing in `Check.lean` requires a factor), Dense executes it as the algebra's factor
      identity, and the affine-table path renders it as `"factors": []`; einsum has no operand list
      to emit at all. This is the precondition whose absence let a factor-free candidate be
      certified `optimizationExperiment` for a lowering that rejects it.
    * `iterationShape.size ≤ einsumLabelLimit` — `.rankTooLarge`. This also covers the emitter's
      per-label `.labelTableExhausted`: `checkAssign` — re-run under `sigs` by the support gate
      before any of this runs — forces every coefficient row's width to equal `iterationShape.size`
      (`affineWidthMismatch`) and `positionsPartition` forces every `outputPos` entry below it, so
      no label position can exceed the limit once the rank does not.
    * every iteration position is covered by some factor's projection — `.uncoveredPosition`. An
      uncovered position is a free label appearing on no operand, which `jnp.einsum` cannot express
      at all, whereas the checked plan means a genuine repeat/reduction over that axis (which the
      affine-table path does honor). Recomputed from the CHECKED factors, like every other einsum
      check here, never read off the candidate's stored operand rows. -/
private def einsumTermRenderable (term : TermPlan) : Bool :=
  let covered := term.factors.foldl
    (fun (acc : Array Nat) factor => match factor with
      | .read f => match einsumFactorPositions f with
        | some ps => acc ++ ps
        | none => acc
      | .iverson _ => acc)
    #[]
  !term.factors.isEmpty &&
  term.iterationShape.size ≤ einsumLabelLimit &&
  (List.range term.iterationShape.size).all (fun p => covered.contains p)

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

    PUBLIC and LOCATED, unlike the `Bool` conjuncts around it, because it has two consumers that must
    not drift: `validateEinsum` below (which only needs the yes/no) and `EvalPlanCodegen.lean`'s
    `lowerAssign` (which must REJECT the mismatch it would otherwise render happily, with a located
    error naming the offending factor/dimension/position). The emitter calls this recomputation
    rather than growing a third private copy of it — `experiments/jax_bridge` depends on `LeanNCD`,
    never the reverse, so that direction is the only one available and it is also the right one: one
    recomputation, one answer, no possibility of the validator and the emitter disagreeing about
    which candidates have compatible extents.

    `noOperand` is the fail-closed verdict for a factor that has no einsum operand at ALL — an
    `.iverson` predicate, a nonzero affine bias, a non-projection coefficient row, or fewer
    coefficient rows than source dimensions. There are no labels to compare extents for, and each of
    those shapes already has its own rejection on both sides (`validateEinsum`'s `hasIverson` and
    exact `expectedEinsumOperandRow` equality; `lowerTerm`'s `.iversonFactor` and `lowerFactor`'s
    located `.nonzeroAffineBias`/`.nonProjectionRow`), so this verdict never needs to invent one.

    No explicit `positions.size = sourceShape.size` tie is coded: the iteration is over the source
    dimensions, so a SHORT projection array already answers `noOperand` (`positions[d]? = none`), and
    a long one is unreachable — `checkAssign`, which both consumers re-run under their signature
    table before calling this, forces `map.coeffs.size = sourceShape.size` (`affineRankMismatch`).
    Coding the tie anyway would be dead logic no fixture can reach — confirmed by mutation rather
    than assumed: bypassing such a tie broke no guard, because nothing can construct the state it
    excludes. Same judgement `einsumTermRenderable` records for the emitter's
    `.labelTableExhausted`. -/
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

/-- `Bool` view of `einsumTermLabelExtents` for `validateEinsum`'s conjunct chain: anything other
    than `.agree` — including every `noOperand` shape — is a rejection, exactly as the per-factor
    predicate this replaced was. -/
private def einsumTermLabelExtentsAgree (term : TermPlan) : Bool :=
  einsumTermLabelExtents term == .agree

/-- Validate an einsum kernel candidate against its own semantic source AND against the
    caller-supplied complete signature table, this standalone entry's semantic authority: as in
    `validateAffineTable`, `checkJaxAssignSupport` re-runs `checkAssign` under `sigs` and applies the
    JAX support policy before any structural check.
    `EinsumExperimentKernelCandidate` has one flat `operands`/`outputAxes` pair with no per-term
    dimension, so it can only faithfully represent a SINGLE-TERM `AssignPlan` (see
    `EvalPlanCodegen.lean`'s `loweringToEinsumCandidate` doc comment for the full ruling this
    reflects). Checks:
    - the semantic source has exactly one term (which also subsumes the emitter's `.emptyAssign`)
    - `destination` matches the semantic assignment's own `destinationSlot`
    - the term itself is renderable at all (`einsumTermRenderable`): non-empty factors, rank within
      the emitter's subscript alphabet, and complete iteration-position coverage — the three
      structural preconditions `lowerTerm` imposes (`.emptyTerm`/`.rankTooLarge`/
      `.uncoveredPosition`) that no per-factor row check can see
    - every factor's source extents agree with the iteration extents of the labels it is emitted
      with (`einsumTermLabelExtents`) — a zero-padded read whose source is shorter than the
      iteration basis renders a well-formed einsum string that returns a different-shaped result
      than the checked plan means
    - `operands.size` matches that term's factor count, one operand row per factor
    - each operand row is EXACTLY the row that factor's own affine map means
      (`expectedEinsumOperandRow`): the factor's `sourceSlot` followed by the single projection
      target of every coefficient row, in coefficient-row order. This subsumes the previous
      leading-slot, in-range, zero-bias, and row-count checks — a nonzero bias or a non-projection
      row has NO expected row at all, and a wrong axis order or a repeated axis is a different array
    - `outputAxes` is EXACTLY the checked term's own `outputPos`, not merely a same-rank in-range
      array
    The previous bounds-and-length form of these two checks was strictly weaker than exact
    recomputation: `#[slot, 1, 0]` (a transposed 2-D read), `outputAxes := #[1, 0]` (a transposed
    result), and `outputAxes := #[0, 0]` (a duplicated axis) are all same-rank and in-range, so all
    three passed and were stamped with evidence even though `einsumOnly` would emit a different
    contraction. Recomputing from the checked factor maps is what distinguishes them.

    Acceptance here implies `lowerAssign` renders, and every conjunct above is now mirrored by an
    emitter rejection: the support gate covers `requireJaxSupport`, `hasIverson` covers
    `.iversonFactor`, `einsumTermRenderable` covers `.emptyTerm`/`.rankTooLarge`/
    `.uncoveredPosition`, exact row recomputation covers the bias/projection pair, and the extent
    conjunct covers `.labelExtentMismatch` — which the emitter decides by calling this module's own
    `einsumTermLabelExtents`, not a copy of it. The extent case used to be the one deliberate
    DISAGREEMENT (the emitter rendered what this rejected, since the string it produces is
    well-formed einsum); the whole-branch review ruled that a public lowering entry must not return
    a semantically unsupported program at all, so the gate now sits on both sides of the same
    recomputation. -/
def validateEinsum (sigs : Array TensorSignature)
    (kernel : EinsumExperimentKernelCandidate) : Bool :=
  let terms := kernel.semanticAssignment.plan.terms
  jaxSupportOk sigs kernel.semanticAssignment &&
  einsumStorageAdmitted kernel.semanticAssignment.storageKind &&
  kernel.destination == kernel.semanticAssignment.plan.destinationSlot &&
  terms.size == 1 &&
  match terms[0]? with
  | none => false
  | some term =>
      -- `hasIverson` is the real guard, not the `operands.size` coincidence below (see
      -- `affineTermTablesValid`'s doc comment for why the two must not be conflated).
      !term.hasIverson &&
      einsumTermRenderable term &&
      einsumTermLabelExtentsAgree term &&
      kernel.operands.size == term.factors.size &&
      (term.factors.zip kernel.operands).all (fun (factor, opRow) => match factor with
        | .iverson _ => false  -- a predicate factor has no einsum operand; not an einsum candidate
        | .read f => expectedEinsumOperandRow f == some opRow) &&
      kernel.outputAxes == term.outputPos
/-- Combined kernel-candidate validity check, real implementation (Task 5): dispatches to
    `validateAffineTable`/`validateEinsum` per candidate kind. Bool-valued (not `Prop`-valued via
    the `Bool → Prop` coercion the task brief's sketch used) so it can also be used directly inside
    `JaxExecutableWellFormed`'s `Array.all` below, which needs a `Bool`-returning predicate. -/
def kernelWellFormedBool (sigs : Array TensorSignature) : JaxKernelCandidate → Bool
  | .affineTable kernel => validateAffineTable sigs kernel
  | .einsum kernel => validateEinsum sigs kernel

/-- Real well-formedness predicate for a kernel candidate UNDER one complete signature table:
    `kernelWellFormedBool sigs candidate = true`. The table is part of the proposition, not an
    ambient assumption — that is what makes a validated kernel's evidence checkable later
    (`JaxExecutableWellFormed` compares each kernel's stored table against the prepared plan's own).
    `Decidable` follows automatically from `DecidableEq Bool` — no manual instance needed (the
    earlier stub instance that always answered `.isTrue trivial` regardless of the predicate's
    actual truth has been removed; leaving it would have silently defeated
    `validateAndConstructKernel`'s `decide` check now that this predicate can genuinely be false).
-/
def JaxKernelWellFormed (sigs : Array TensorSignature) (candidate : JaxKernelCandidate) : Prop :=
  kernelWellFormedBool sigs candidate = true

/-- `Decidable (b = true)` for `b : Bool` should in principle resolve automatically from
    `DecidableEq Bool`, but instance search does not unfold a plain (non-`@[reducible]`) `def` like
    `JaxKernelWellFormed` to expose that shape — confirmed by trying without this instance first
    (`synthInstanceFailed`). `inferInstanceAs` forces the unfold via definitional equality at
    elaboration time (rather than instance-head matching), then delegates to the ordinary
    `Bool` `DecidableEq` instance. -/
instance (sigs : Array TensorSignature) (candidate : JaxKernelCandidate) :
    Decidable (JaxKernelWellFormed sigs candidate) :=
  inferInstanceAs (Decidable (kernelWellFormedBool sigs candidate = true))

/-- Type-indexed kernel, only creatable by validator (`validateAndConstructKernel`).
    Evidence is fixed at construction and never changes: `aligned` ties the candidate's
    derived evidence label to the index `evidence`, so the private constructor cannot be
    used to mismatch the two even from within this file.

    `signatureContext` is the ONE complete table the validator actually used (spike decision GO B):
    the public raw candidate records deliberately store no signatures, so this validated witness is
    the single place a table becomes authority-bearing, and `valid` is indexed by it. Storing it
    here is what lets `JaxExecutableWellFormed` tie every step's validation context back to the
    prepared plan instead of trusting a kernel validated under some other table.
-/
structure JaxKernel (evidence : ExecutionEvidence) where private mk ::
  candidate : JaxKernelCandidate
  signatureContext : Array TensorSignature
  aligned : candidateEvidenceLabel candidate = evidence
  valid : JaxKernelWellFormed signatureContext candidate  -- real contextual validation (Task 4.5)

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
  match checkJaxAssignSupport sigs 0 (candidateAssignment candidate) with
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
    `orderedReference64` (slice F32-JAX: this keying is what replaced the former plan-level storage
    gate in `validateAndConstructExecutable`). A step carrying the OTHER kind's reference label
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

/-- Whether one validated kernel really is THIS prepared plan's step `stepIndex` (Task 4.5, spike
    decision GO B). Three obligations, all of which a plan-level caller must satisfy and none of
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
   | some (.assign checked) => checked.plan == (candidateAssignment sk.kernel.candidate).plan
   | _ => false) &&
  kernelWellFormedBool sk.kernel.signatureContext sk.kernel.candidate

/-- Validate an executable plan against its own semantic source, real implementation (Task 5,
    extended by Task 4.5):
    - step count matches the raw semantic plan's own step count (`candidate.source : PreparedPlan`,
      per the Task 5 ruling that corrected `JaxExecutableCandidate.source`'s type — see
      `EvalPlanCodegen.lean`'s `lowerCheckPlanToCandidate` doc comment for the full ruling)
    - every step's validated kernel is tied to the corresponding prepared step
      (`stepTiedToPreparedStep`: stored context = prepared table, candidate assignment = that
      step's checked assignment, and contextual well-formedness under the stored table). This
      replaces the previous context-free `kernelWellFormedBool` conjunct, which could accept a
      kernel validated under an unrelated all-real table, or the same kernel repeated at every step
    - the candidate's own semantic source ties its source-name bindings to its own raw plan
      (`preparedBindingsTied` — required bindings a name-unique permutation of `raw.inputSlots`,
      materialized bindings in range through the shared resolution path and in `prepareEvalPlan`'s
      own publication order). Without this conjunct the whole `PlanBindings` sidecar was
      unconstrained: a materialized slot 99 over a two-slot plan, or a `requiredInputs` checked
      against some other plan's `inputSlots`, still received evidence
    - the evidence-aggregation invariant, restated as the same proposition
      `JaxExecutableCandidate.aggregated` is itself a proof OF (`candidate.aggregated` names a
      proof TERM, not the proposition — the brief's sketch conjoined the term directly, which does
      not type-check as a `Prop`; restating the equality itself is the fix)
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
      obligation silently discharged elsewhere, matching the brief's two-error-path shape);
    - the binding tie (`checkPreparedBindings`), run BEFORE the whole predicate so its located
      cause reaches the caller — the predicate itself only conjoins the `Bool` view of the same
      function, which cannot say WHICH obligation failed;
    - the real `JaxExecutableWellFormed` predicate, via the same `if h : ... then ... else throw`
      (`dite`) shape `validateAndConstructKernel` uses — `JaxExecutable.valid` needs an actual
      proof term now that the predicate does real work, not `trivial` (which only proves `True`).
-/
def validateAndConstructExecutable (candidate : JaxExecutableCandidate) :
    Except JaxExecutableValidationError SomeJaxExecutable := do
  -- No plan-level storage gate (slice F32-JAX removed it): the aggregation below is keyed off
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
