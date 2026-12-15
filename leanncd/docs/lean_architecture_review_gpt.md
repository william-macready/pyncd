# Lean Tensor Logic: architectural simplification review

Prepared by GPT.

Reviewed against commit `8fe723fb`, 14 December 2026.

## Executive assessment

The concern is justified, but the diagnosis is **not that the implementation needs more category-theory machinery everywhere**. Its best existing abstractions are already quite good. The main problem is that important intermediate concepts are represented by coordinated arrays, repeated case analysis, or conventions spanning several modules, rather than by explicit boundaries.

Scans illustrate this particularly well:

- The checked scan execution algorithm is already compact: [the shared worker](../LeanNCD/Eval/Plan/Scan.lean#L940) is about 47 physical lines and serves both precisions.
- Most complexity is in [source scan compilation](../LeanNCD/Eval/Plan/Compile.lean#L922), geometry admission, guarded causality, and the relationship between those checks.
- Approximately half of [the checked scan module](../LeanNCD/Eval/Plan/Scan.lean) is comments or blank space. Much of that commentary explains historical defects and cross-module safety arguments. It is valuable evidence, but it also indicates invariants that deserve better interfaces.

My principal recommendation is:

> Keep the explicit, inspectable languages. Introduce a few useful checked intermediate views, separate construction from interpretation, and make scope, publication, placement, and state-transition boundaries explicit. Use categorical laws to specify those boundaries, not to justify a wholesale encoding change.

The most valuable changes, in order, are:

1. Split scan analysis from scan emission, replacing parallel arrays with records for states, placements, and emitted logical statements.
2. Share statement-to-local-operations lowering across top-level, base, and recurrence contexts, without sharing their different publication rules.
3. Make source-visible outputs explicit rather than inferring them from instruction adjacency.
4. Separate JAX target-data construction from Python text rendering and from generator tests.
5. Consolidate semantic transport and boundary interfaces around the categorical work already present in the indexed experiments.
6. Distinguish the routed wiring skeleton from expression-bearing semantics, and clarify the deferred mathematical contracts before building further abstractions on them.

Several recommendations develop an **existing design**, not a competing one. The backend architecture document already chooses an [inspectable deep embedding with separate interpreters](../../papers/jax_evalplan_architecture.md#L184), [low-risk checked refinements](../../papers/jax_evalplan_architecture.md#L1145), and a [separately evaluated scan-refinement prototype](../../papers/jax_evalplan_architecture.md#L1203). The opportunity is to reconcile that direction with the implementation as it now exists.

## Scope, evidence, and limits

This is an architectural review, not an implementation plan, a numerical-correctness certification, or a request to change behavior.

Included:

- Production Lean source, especially the DSL, checked backend, numerical interpreters, categorical tower, bridge, and formal semantics.
- Lean-written JAX lowering and emission.
- Representative regression tests and the interfaces of the indexed categorical experiments.

Excluded:

- Python/JAX runtime implementation, Python model-building code, and Python backend refactoring.
- A line-by-line audit of every proof, generated corpus case, experimental fixture, or historical plan.
- Running the full Lean build or numerical suites. No implementation was changed by this review.

The inventory contains 143 production Lean modules / 37,432 physical lines, 220 default-test modules / 66,878 lines, 139 indexed-experiment modules / 28,056 lines, and 14 JAX-experiment Lean modules / 11,634 lines. These are footprint measurements, not complexity scores. For example, the 3,099-line [JAX generator](../experiments/jax_bridge/EvalPlanCodegen.lean) starts its embedded test sections at [line 1230](../experiments/jax_bridge/EvalPlanCodegen.lean#L1230).

Findings below distinguish **observed implementation facts**, **recommended local improvements**, and **longer-term categorical interpretations**. Proposed type names and equations are design sketches, not compiled Lean APIs.

Two review threads examined the front-end/categorical tower and formal-semantics/experimental interfaces; the central review examined numerical compilation, scans, execution, and Lean JAX emission. Source-derived counterexamples below were not compiled or executed. They are explicitly identified as concerns to characterize, not newly reproduced failures.

### Reading guide

Sections 2-3 cover the front end and routing; 4-5 cover specialization and checked IR; 6 is the scan deep dive; 7-8 cover Lean execution and Lean-written JAX emission; 9-11 cover formal semantics, categorical foundations, and interchange. Sections 12-14 collect verification, priorities, and literature.

## 1. Architecture: identify the languages before reorganizing the files

### What is wrong

The project has more than one legitimate meaning for “IR”, “plan”, “source”, and “semantics”. A simple parser -> IR -> renderer picture conceals important forks.

The backend overview correctly identifies [the pre-route fork](../../papers/eval_ir.md#L36): execution consumes scheduled statements, not the routed categorical presentation. Routing collapses information needed to execute scans. Separately, the proof-oriented plan language is not the checked numerical execution plan.

An architectural cleanup that merged these representations would create more obligations than it removed.

### Category-theoretic restructuring

Organize around languages and interpretations:

```text
surface syntax
    |
    v
named source AST
    |
    v
normalized / collected / scheduled source
    |                         |
    |                         +--> categorical routing presentation
    |                                 |
    |                                 +--> mathematical realization / ACSet boundary
    |
    +-- signatures + specialization --> raw numerical execution plan
    |                                      |
    |                                      v
    |                                checked numerical plan
    |                                  |             |
    |                                  v             v
    |                             Lean Dense      JAX target lowering
    |                                                |
    |                                                v
    |                                         serialized target data
    |
    +-- admitted source profile --> finite formal semantic program
                                      |
                                      +--> exact execution / models / proof plan
                                      +--> indexed categorical interpretations
```

Arrows in this diagram are not all established functors. Some translations are partial, some apply only to admitted profiles, and some categorical bridges still have deferred proofs. The useful discipline is to say **which structure each translation preserves**, under which hypotheses.

Use three distinct architectural notions:

- **A language:** inspectable syntax and its invariants.
- **An interpreter:** a meaning or analysis of that language.
- **A refinement/correspondence:** evidence relating two interpretations or representations.

### Suggested improvements and functional patterns

Keep the current physical layout initially. Give each public entry point a short contract naming its input language, output language, semantic authority, and refusal class. Module moves should follow clarified dependencies, not precede them.

The categorical analogy is an indexed family of languages over scopes/signatures, with structure-preserving translations between admitted fragments. It is **not** a single universal category containing every source program, floating-point optimization, witness span, and execution trace.

Elliott's *Compiling to categories* is useful for organizing multiple interpretations; it does not imply replacing this first-order IR with host-language functions. The existing deep-embedding decision remains appropriate.

## 2. Front-end parsing, binding, and AST traversal

### What is wrong

**2.1 Binding establishes identity more clearly than canonical metadata.** [The elaborator](../LeanNCD/DSL/Elab.lean#L53) constructs axis occurrences with placeholder information; [UID assignment](../LeanNCD/DSL/Traverse.lean#L8) changes identity, while [declaration resolution](../LeanNCD/DSL/Pipeline/Structural.lean#L770) builds the declaration environment. Later [axis-kind checks](../LeanNCD/DSL/Pipeline/Structural.lean#L961) inspect occurrence metadata. There is no equally obvious single boundary saying “every bound occurrence now carries its declaration's canonical axis metadata”.

This deserves characterization before further axis-sensitive features. In particular, parsed declarations and manually constructed ASTs should not accidentally exercise different kind rules. Existing [kind-rejection fixtures](../test/DSL/Pipeline/StructuralTest.lean#L895) construct offending occurrences directly; they do not by themselves establish declaration-to-occurrence propagation.

**2.2 Pass orchestration is duplicated.** [Full compilation](../LeanNCD/DSL/Compile.lean#L26) and [compilation to a schedule](../LeanNCD/DSL/Compile.lean#L46) manually spell out parallel sequences. [Their factoring proof](../LeanNCD/Bridge/Agreement.lean#L41) unfolds both. A new validation pass has two orchestration sites and a proof to update.

**2.3 Neutral source projections live above some consumers.** Scan read/write/output projections recur in [route fragments](../LeanNCD/DSL/Pipeline/RouteFragments.lean#L107), [scheduled validation](../LeanNCD/DSL/Pipeline/ScheduledValidation.lean#L7), and [lowering](../LeanNCD/DSL/Pipeline/Lowering.lean#L112). Equality lemmas constrain drift, but a dependency-leaf location would remove the reason for these copies.

### Category-theoretic restructuring

Treat binding as the transition from **names used to bind variables** to a **resolved context indexed by identity**. Name lookup is appropriate at that boundary; subsequent transport and matching should use UID or positional structure.

A resolved-axis table can be the authoritative context, with display names remaining annotations. Reindexing then acts on resolved occurrences rather than independent copies of metadata. This is the concrete benefit of an indexed-syntax perspective; it does not require rewriting the parser with de Bruijn indices.

Separate a reusable source-processing prefix from the interpretations that follow it:

```text
compileToScheduled = common validated source prefix
compile            = compileToScheduled followed by route
```

### Suggested improvements and functional pearls

- Define full compilation through the common scheduled prefix, preserving FreshM effects and first-error order.
- Put neutral scan projections below their consumers, while retaining the distinction between all writes and published outputs.
- Establish and test canonical metadata resolution. Before changing behavior, decide and document what conflicting declarations mean; do not silently select one.
- Reuse [the existing applicative axis traversals](../LeanNCD/DSL/TraverseAxes.lean#L49). They already express `Id` rewriting and `ConstL` collection over the same recursion.
- Preserve [the mask-excluding traversal](../LeanNCD/DSL/TraverseAxes.lean#L87): axes relevant to mask evaluation are not automatically axes relevant to shape inference.

The iterator/applicative literature is directly applicable here. This is a place to reuse an abstraction already present, not introduce a second AST visitor hierarchy.

**Verification:** parsed declaration/use pairs, conflicting metadata, consistent renaming, mask-only axes, and equality of full compilation with prefix-then-route on success and failure.

## 3. Logical scheduling, collection, and categorical routing

### What is wrong

**3.1 The routed presentation forgets computational content.** [Read extraction](../LeanNCD/DSL/Ast.lean#L544) flattens term boundaries; [factor projection](../LeanNCD/DSL/Ast.lean#L551) discards unary identity and excludes Iverson factors. [Routing into a generator](../LeanNCD/DSL/Pipeline/Lowering.lean#L449) retains structural inputs, outputs, tags, and reindexings, not the original expression body.

Consequently, a sum of two reads and their product can have the same routed payload; a bare read and a unary-transformed read can also lose their distinction. Masks and full scan bodies are not available to recover later. [Mathematical wire realization](../LeanNCD/Bridge/Realize.lean#L41) additionally chooses real-valued wires.

This is acceptable for a wiring skeleton. It is not a backend-independent semantic representation of all source expressions.

**3.2 A scan classification name promises more than its predicate checks.** [The affinity classifier](../LeanNCD/DSL/Pipeline/Structural.lean#L1389) inspects iteration-axis count and outer nonlinearity. It does not establish that the recurrence is affine in state. A state square or an inline `exp` read can have identity outer nonlinearity. Yet [the operation tag](../LeanNCD/DSL/Target.lean#L63) suggests an affine/parallel-prefix interpretation.

This is a naming/certification boundary, not evidence that the checked numerical scan evaluator executes those expressions incorrectly.

**3.3 Produced axes and placed output axes are not the same concept.** [Source rank checking](../LeanNCD/DSL/Pipeline/Structural.lean#L846) regards a scatter destination as its placement rank, whereas [routed publication](../LeanNCD/DSL/Pipeline/Lowering.lean#L182) derives axes using retained LHS axes, dropping affine slots.

A source-derived concern is a scatter such as `O[2*i] := X[i]` followed by `Y[j] := O[j]`: the consumer needs a rank-one tensor even though the writer has no ordinary retained output axis. This was not executed in this review. It should be characterized before claiming every successfully compiled presentation satisfies the stronger shape invariant. [The routing shape theorem](../LeanNCD/DSL/Pipeline/RouteSpec.lean#L645) still needs a read-arity premise, and [bridge agreement](../LeanNCD/Bridge/Agreement.lean#L447) separately requires `WellShaped`.

**3.4 Graph interfaces remain implicit.** [Realization selects the last step's outputs](../LeanNCD/Bridge/Realize.lean#L221), rather than an explicitly supplied observation interface. Inputs are likewise [reconstructed from consuming ports](../LeanNCD/DSL/Target.lean#L140). This is inconvenient for multiple independent outputs, unused inputs, and a zero-step identity on a nonempty interface.

### Category-theoretic restructuring

Distinguish a **computationally decorated diagram** from its **forgetful routing projection**. Expressions and scan bodies are the decorations; wires, generators, and index maps are the structural skeleton. Agreement after forgetting cannot prove agreement of the forgotten numerical computation.

Use explicit open interfaces for composition. A presentation should specify what it consumes and exposes; selecting “the final step's outputs” is one boundary policy, not the definition of all possible boundaries.

For scan optimization, separate:

- a general recurrence;
- a syntactically convenient single-axis recurrence;
- a certified affine state transformer;
- a compact associative summary suitable for prefix implementation.

Arbitrary endomorphisms compose associatively, but their representation can grow without bound. That fact alone does not deliver an efficient affine prefix algorithm or an IEEE-preserving one.

### Suggested improvements and functional patterns

- Document/identify the current routed artifact as a routing skeleton. New semantic consumers should start from the expression-bearing logical schedule.
- Preserve logical versus physical scheduling. [Routing's checked physical fragments](../LeanNCD/DSL/Pipeline/RouteFragments.lean#L429) serve a different purpose from numerical statement lowering.
- Characterize the scatter/consumer shape concern with a focused end-to-end fixture before choosing between explicit placed-axis metadata and an honest routing refusal.
- Rename the current scan classifier to its actual property, or add a conservative state-affinity analysis before any affine-specific optimization relies on it. Do not reject valid general scans just to preserve a misleading tag.
- Add an explicit interface wrapper, initially preserving the legacy last-output selection as an adapter.
- Reuse [the one affine normalization vocabulary](../LeanNCD/DSL/Ast.lean#L59) and [the one LHS extent formula](../LeanNCD/DSL/Ast.lean#L508). Do not reconstruct placement extents independently in the routing path.

**Verification:** discriminating sum/product, unary/bare, mask, and scan-body pairs; scatter followed by a reader; multiple independent outputs; a nonzero output port; and a zero-step identity. Some tests should explicitly confirm that the forgetful projection loses distinctions, rather than incorrectly demand that the skeleton preserve arithmetic.

## 4. Source specialization, shape inference, and building the backend IR

### What is wrong

**4.1 Preparation mixes several different responsibilities.** [The preparation entry](../LeanNCD/Eval/Plan/Compile.lean#L1513) re-establishes source invariants, chooses storage, checks capabilities/signatures, infers sizes, allocates slots, emits operations, checks the resulting graph, and constructs bindings. The sequence is sensible; the large function makes its intermediate guarantees difficult to reuse.

**4.2 Resolved information is repeatedly unpacked into conventions.** [Assignment residualization](../LeanNCD/Eval/Plan/Compile.lean#L774) receives context UIDs, context shape, output UIDs, pins, a source resolver, source/destination Boolean information, destination slot/shape, aggregation, and terms. Several arguments must agree by construction. The resolver is total only because earlier checks establish that its slot-zero defaults are unreachable.

**4.3 Logical-statement lowering is repeated.** The same preactivation-assignment plus optional pointwise/axiswise operation is emitted in [scan bases](../LeanNCD/Eval/Plan/Compile.lean#L1175), [recurrence bodies](../LeanNCD/Eval/Plan/Compile.lean#L1329), and [ordinary statements](../LeanNCD/Eval/Plan/Compile.lean#L1790). Mask context and publication differ; slot allocation, result signatures, and operation-chain construction substantially overlap.

**4.4 Shape failure types are wider than the operation's real failures.** [Shape inference](../LeanNCD/Eval/SizeInfer.lean#L110) returns an evaluator failure, although preparation expects shape failures and has an [“unreachable: non-.shape” conversion](../LeanNCD/Eval/Plan/Compile.lean#L1653). This is a concrete boundary where a narrower internal result could remove defensive reconstruction.

### Category-theoretic restructuring

Think of specialization as changing from **named/UID-indexed coordinates** to a **concrete positional context**, not as rendering.

A small `ResolvedAssignment` view could carry the already-resolved basis, destination signature/algebra, pins, and checked source references. Its job would be to establish the agreement among the existing arguments, not to introduce a second arithmetic semantics.

Likewise, an emitted logical statement should return a small structural result:

```text
emitted operations
new local signatures
result slot
source origin
optional lowered mask information
```

Top-level compilation publishes the result. A base attaches it to a boundary write. A recurrence either binds scratch or designates a next-state result. Those are different interpretations of the same emission result.

This is the useful “free syntax plus algebras” idea at a modest scale: **share the construction of the operation chain; interpret its result differently**.

### Suggested improvements and functional patterns

1. Extract the repeated statement emitter first, keeping operation order, allocation order, and errors unchanged.
2. Package correlated basis/destination data into one or two ordinary records. Do not start with a universe-polymorphic compiler framework.
3. Make source resolution fallible, or give it an already-resolved reference type, at the construction boundary. Avoid replacing a known-unreachable default with a silently different default.
4. Give shape inference a narrow internal failure record, preserving warnings, with adapters to evaluator and compiler errors.
5. Retain the existing [pure size solver / shape-discovery split](../LeanNCD/Eval/SizeInfer.lean#L12). Do not replace it merely to introduce a categorical name.

Applicative traversals are useful for independent structural discovery; sequential allocation and publication still need ordered stateful construction. Do not accumulate errors where the existing first-error order is part of the public contract.

**Verification:** unchanged raw-plan structure for representative top/base/step cases; unchanged warning/error payloads; marker, cast, mask-context, and preactivation-result tests. Include a consumer that reads the nonlinear result, not merely a test that counts emitted nodes.

## 5. Checked numerical IR and graph boundaries

### What is wrong

**5.1 Some raw vocabulary imports interpretation machinery.** [Raw steps](../LeanNCD/Eval/Plan/RawStep.lean#L1) import the nonlinearity module, which contains [raw records, checkers, and Dense workers together](../LeanNCD/Eval/Plan/Nonlin.lean#L1). Consequently [the raw graph](../LeanNCD/Eval/Plan/Graph.lean#L1) has an incidental path into evaluator code. Several error/checker locations are explained in terms of avoiding cycles rather than semantic ownership.

**5.2 Public outputs are partly inferred from instruction adjacency.** [Publication discovery](../LeanNCD/Eval/Plan/Prepared.lean#L171) suppresses an assignment's output when the next operation is a pointwise/axiswise consumer of that assignment. This works for today's lowering pattern, but makes a source-level observation boundary depend on a particular scheduling pattern. Inserting a harmless instruction or later sharing a preactivation would require revisiting it.

**5.3 “Checked” has several strengths.** [Checked assignments](../LeanNCD/Eval/Plan/Check.lean#L28) are private-constructor capabilities, not structures carrying a proposition proving every invariant. [Required bindings](../LeanNCD/Eval/Plan/Prepared.lean#L49) include an actual permutation proof, but against their own stored input slots. [Checked scan evidence](../LeanNCD/Eval/Plan/Scan.lean#L449) additionally retains the authoritative outer signature table. These distinctions matter when designing reusable APIs.

**5.4 Scope is represented by convention.** [All tensor slots are `Nat`](../LeanNCD/Eval/Plan/Types.lean#L46), including outer slots, block-local slots, and values subsequently used as state indices. The checkers catch many mistakes, but the compiler and transports must repeatedly remember which namespace a number belongs to.

### Category-theoretic restructuring

Regard a graph as an **open computation with an explicit input and observation interface**. Internal instructions are an implementation of that arrow, not the definition of its externally visible boundary.

Use distinct concepts for:

- local operation syntax;
- open graph wiring;
- validated graph capability;
- source-name/publication sidecar;
- backend-specific lowered executable.

Do not conflate source names with positional identity. An explicit output interface should be positional and validated; names and privacy remain the source-facing sidecar's responsibility.

### Suggested improvements and functional patterns

**Low risk:** extract raw nonlinearity vocabulary and its small error vocabulary below the checker/worker modules. Keep compatibility imports while migrating callers.

**High value, moderate migration:** record an ordered logical-publication interface during compilation. Preserve today's raw hand-built plan boundary through an adapter or a versioned transition; simply changing adjacency behavior would change existing semantics. Validate bounds, order, and permitted visibility against the plan, without pretending a raw positional plan authenticates source-name provenance.

**Small typing improvement:** introduce distinct outer-slot, local-slot, and state-index wrappers where they cross scopes. Full signature-indexed slots are a separate prototype, not a prerequisite.

**Preserve existing successes:**

- [The shared wiring checker](../LeanNCD/Eval/Plan/Block.lean#L117) already factors availability, destination uniqueness, and error ordering.
- [The named runner](../LeanNCD/Eval/Plan/Adapter.lean#L235) already checks prepared bindings once and reuses the checked view for packing and unpacking. That should not be proposed as missing work.
- [Read-factor traversal](../LeanNCD/Eval/Plan/Kernel.lean#L134) already preserves original factor indices while skipping predicate factors. A generic flattened traversal must not erase those diagnostic locations.
- Separate [block and outer step sums](../LeanNCD/Eval/Plan/RawStep.lean#L85) are justified: blocks intentionally cannot contain scans. Share their local-operation helpers, not necessarily their entire inductive.

The functional pattern is a smart-constructor boundary plus explicit open interfaces. Stronger intrinsic typing is worthwhile only where it removes more casts/checks than it creates.

## 6. Scans: the highest-leverage deep dive

### What is wrong

#### 6.1 Source analysis and emission are entangled

[Scan compilation](../LeanNCD/Eval/Plan/Compile.lean#L922) has seven recognizable phases, but communicates much of their meaning through local maps and parallel arrays:

- state names, advancing dimensions, shapes, and dtypes;
- base/recurrence statement parts and producer tables;
- emitted assignment plans and mask metadata;
- result slots, scratch slots, captures, and write maps.

For example, [state geometry](../LeanNCD/Eval/Plan/Compile.lean#L1041) grows several arrays in lockstep. Later [assignment and mask arrays](../LeanNCD/Eval/Plan/Compile.lean#L1253) must remain aligned even when a logical statement emits multiple operations or is a scratch scatter.

The many `getD` defaults are not evidence of current reachable bugs. They are evidence that substantial knowledge exists in control flow rather than in the values passed between phases.

#### 6.2 Raw geometry is repeatedly rediscovered

[Write-row classification](../LeanNCD/Eval/Plan/Scan.lean#L44), [write validation](../LeanNCD/Eval/Plan/Scan.lean#L576), and [source-located validation](../LeanNCD/Eval/Plan/Compile.lean#L1394) repeatedly connect affine rows, output positions, advancing dimensions, extents, and pin ranges.

Sharing the predicates was the right repair. However, Boolean predicates often discard the dimension or witness needed by the diagnostic layer, which then walks the structure again to recover it.

The module's unusually detailed comments document why “recognized row”, “allowed dimension role”, “extent agreement”, and “in-range write” are distinct obligations. A single predicate saying “this looks affine” is not a substitute.

#### 6.3 Causality depends on a non-local invariant bundle

The soundness argument for inspecting only assignment/scatter compute reads depends on block provenance, no input overwrite, captures targeting inputs, and destination uniqueness. It is documented at [block checking](../LeanNCD/Eval/Plan/Block.lean#L167) and again at [scan checking](../LeanNCD/Eval/Plan/Scan.lean#L672).

Guarded causality adds genuinely subtle distinctions:

- [ordinary extent-aware access](../LeanNCD/Eval/Plan/Scan.lean#L223);
- [guard certificates](../LeanNCD/Eval/Plan/Scan.lean#L270);
- [mask-to-term basis transport](../LeanNCD/Eval/Plan/Scan.lean#L321);
- [compatible initializer and bare-read requirements](../LeanNCD/Eval/Plan/Scan.lean#L362);
- [sole-consumer/external-observation restrictions](../LeanNCD/Eval/Plan/Scan.lean#L374).

This complexity cannot safely be removed by calling every guard a Boolean mask.

#### 6.4 Execution re-resolves checked structure

[The worker](../LeanNCD/Eval/Plan/Scan.lean#L940) searches captures by block input slot on every step. This is correct: capture-array order need not equal block-input order. But checked construction could retain the ordered binding plan once, rather than leave the worker to recover it.

[Write commit](../LeanNCD/Eval/Plan/Scan.lean#L889) trusts relationships between runtime output shape, declared signatures, and checked placement geometry. The extensive safety argument suggests a useful prepared-placement interface, not a need for a larger runtime.

### Category-theoretic restructuring

#### A. Separate “an open step” from “iteration of that step”

A scan step is approximately:

```text
external captures x immutable history snapshot x context coordinate
    -> Except error (scratch results, designated state-update values)
```

The scan controller initializes full histories, runs the base, traverses context coordinates, invokes the step, and commits designated updates only after successful block execution.

This is an ordered, effectful state transition. A `foldlM`-style controller is a better immediate abstraction than a general fixed-point framework. The state is **complete history**, not just the most recent slice.

For n-dimensional scans, the fold is over the declared [axis-zero-fastest mixed-radix order](../LeanNCD/Eval/Plan/Scan.lean#L810). Do not unify it with [row-major local coordinates](../LeanNCD/Eval/Plan/Coordinates.lean#L15), where the last axis varies fastest.

#### B. Treat causality as a checked access analysis

Introduce useful intermediate results, not a marker called `CausalityCertificate` that merely repeats “the checker ran”.

For example:

```text
StateGeometry
  state identity, signature, advancing dimensions, initializer

AdmittedPlacement
  source output, target state, classified rows, useful extent/range facts

BlockAccessSummary
  located captured-state reads, producer provenance, eligible consumer masks

PreparedScanView
  checked base/step, input-ordered captures, admitted writes, traversal descriptor
```

Initially these can be ordinary records behind private constructors. Proof fields can be added to particular facts when they pay for themselves.

The essential categorical idea is an **indexed state/feedback interface**: access and placement are interpreted relative to a particular history shape and boundary. Guarded-feedback literature helps explain why unrestricted feedback is inappropriate. The current scans should not simply be declared a traced symmetric monoidal category: the required laws and operational observations have not thereby been proved.

#### C. Keep source diagnostics and raw validation as two entrances

The compiler needs source locations. The public raw-plan checker must distrust arbitrary input. Those are different obligations.

Share an analysis result or structured analysis error where useful, then adapt it to source or positional diagnostics. Do **not** let compiler success bypass the raw checker, or make arbitrary raw plans require source ASTs.

### Suggested improvements and functional pearls

**First extraction: records between existing phases.** Preserve the phase sequence while replacing state parallel arrays with one array of state records. Return emitted logical-statement records carrying assignment/mask/origin together. This gives immediate readability without changing accepted geometry.

**Second extraction: diagnostic analysis instead of Boolean-then-rescan.** A write analyzer can return classified, admitted placement information or a located failure. Existing Boolean APIs can remain wrappers where tests or profile consumers need them. Keep conservative collision detection conservative.

**Third extraction: a prepared execution view.** Resolve captures into input order during checked preparation. Keep placement descriptors compact; do not materialize domain-sized write tables merely to simplify the Lean worker.

**Fourth, only when extending access forms:** compute a located block access/provenance summary once. The existing conservative rule requiring nonlinear sources to be preceding assignments is stricter than necessary, but it is currently a useful safety boundary. Relaxing it requires a real transitive dependency analysis and tests; that is a feature, not a cosmetic refactor.

**Do not change these semantics during cleanup:**

- immutable pre-step snapshots and simultaneous sibling-state results;
- complete-history output and algebra-specific initialization;
- base faces, their disjointness, and source pin substitution;
- distinct state placement versus scratch-scatter collision folding;
- multiple advancing axes and the declared traversal order;
- positive checked history extents, history length one, and empty spatial dimensions;
- mask exclusion versus Iverson multiplication;
- strict failure: an excluded result is not general permission to skip an undefined intermediate;
- initializer compatibility, unary-read restrictions, and original diagnostic indices.

Elliott's *Generic functional parallel programming: Scan and FFT* offers useful structural decomposition, but does **not** license parallelizing these arbitrary history-dependent scans or reassociating floating-point folds. Such an optimization needs a separately recognized associative summary and a separate numerical contract.

**Verification:** retain the [capture-order discriminators](../test/Eval/Plan/ScanTest.lean#L1675), [nonlinear-step diagnostic-index fixture](../test/Eval/Plan/ScanTest.lean#L720), [strided geometry neighbors](../test/Eval/Plan/ScanTest.lean#L2728), [masked escape tests](../test/Eval/Plan/ScanTest.lean#L3110), [initializer-compatibility cases](../test/Eval/Plan/ScanTest.lean#L3221), and [native-f32 scan evidence](../test/Eval/Plan/ScanDense32Test.lean#L45). These test intent much better than checking that the new records can be constructed.

## 7. Lean numerical interpretation and scalar reuse

### What is wrong

The main danger here is **over-refactoring an area already improved**.

[The scalar kernel dictionary](../LeanNCD/Eval/Plan/Dense.lean#L42) already shares the assignment/scatter traversal across `Float` and `Float32`. [Nonlinear scalar formulas](../LeanNCD/Eval/Nonlin.lean#L13), row processing, [block execution](../LeanNCD/Eval/Plan/Block.lean), [scan execution](../LeanNCD/Eval/Plan/Scan.lean#L940), and [named adapters](../LeanNCD/Eval/Plan/Adapter.lean#L235) also have shared cores.

There remains a small duplicated outer graph worker: [binary32 dispatch](../LeanNCD/Eval/Plan/Dense32.lean#L42) parallels the [binary64 entry](../LeanNCD/Eval/Plan/EvalPlan.lean#L320). This is lower priority than scan construction. A broad backend typeclass introduced to remove a few dozen lines could make the code harder to follow.

There is a more important representational issue: [dense tensors](../LeanNCD/Eval/Tensor.lean#L17) carry an unchecked shape/buffer invariant, and graph/block stores use empty placeholders for unavailable slots. Runtime doors validate actual buffers, while internal safety relies on checker/worker agreements.

### Category-theoretic restructuring

For exact arithmetic, a contraction can be understood as:

```text
pull back each input along an index map
    -> combine factors
    -> push forward along output projection by reducing each fiber
```

Schematically, for a term with iteration domain `I`, output map `p`, and read maps `r_k`:

```text
term(X) = p_! (ordered_product_k (r_k^* X_k))
```

[The local IR](../LeanNCD/Eval/Plan/Kernel.lean#L119) already exposes these components. Scatter reuses the compute part and changes the pushforward/placement map. This is a good organizing principle for small helper APIs and proofs.

But the word **ordered** is essential. IEEE arithmetic is not a lawful semiring, and even copying a stored tensor through an identity-seeded arithmetic operation can change signed-zero behavior. Finite-fiber sum laws, Fubini-style rewrites, and functorial pushforwards require hypotheses or a weaker equivalence. Padding, read casts, NaNs, and primitive domains impose further conditions.

Use separate interfaces for:

- operational scalar instructions over a chosen carrier;
- exact mathematical scalar structure and its laws;
- permitted numerical refinement/approximation claims.

### Suggested improvements and functional patterns

- Preserve the private ops-record pattern. It is already the appropriate dictionary-passing interpreter technique.
- Keep [all three scalar folds](../LeanNCD/Eval/Plan/Dense.lean#L240) ordered. A shared fold is code reuse; a monoid reassociation theorem is a different claim.
- Keep predicate tensors as [real-carrier min/max](../LeanNCD/Eval/Plan/Check.lean#L58), not native logical booleans. Bare predicate reads do not coerce stored values to zero/one.
- Consider a checked dense-buffer view or a shape-preservation theorem at the few worker boundaries used by scan commit. Do not convert every tensor expression into dependent vectors at once.
- If another carrier/backend makes outer dispatch duplication painful, extract a private step interpreter and the shared store traversal then. Keep public precision guards and their error order.
- Keep the legacy binary64 evaluator structurally independent enough to remain useful as an oracle. Share stable coordinate/geometry vocabulary selectively; do not make both numerical answers call the same evaluator.

The [binary32 unrolling oracle](../test/Eval/Plan/ScanDense32Test.lean#L175) is independent of scan control but deliberately reuses checked scan-free kernels. It is not a fully independent scalar-arithmetic oracle. Preserve and document that distinction after any reuse.

**Verification:** [native rounding and factor/reduction/term order](../test/Eval/Plan/KernelDense32Test.lean#L91), signed zero, NaN propagation, explicit cast/padding cases, buffer-shape failures, and zero-step graphs.

## 8. Lean-written JAX lowering and rendering

### What is wrong

**8.1 Several stages inhabit one module.** [The generator](../experiments/jax_bridge/EvalPlanCodegen.lean#L159) contains lowering modes, support-error adaptation, affine/einsum recognition, table construction, Python literal rendering, fixture assembly, candidate routing, and extensive tests.

**8.2 Lowering is mixed with formatting.** [Affine fields](../experiments/jax_bridge/EvalPlanCodegen.lean#L645), [scatter records](../experiments/jax_bridge/EvalPlanCodegen.lean#L695), and [scan emission](../experiments/jax_bridge/EvalPlanCodegen.lean#L961) construct schema-bearing strings directly. Optional keys and string fragments encode semantic cases that would be easier to inspect as data.

**8.3 Support succeeds before all target-layout obligations are known.** [Scan support checking](../LeanNCD/Eval/Plan/Executable.lean#L486) checks the admitted scan fragment, while [block rendering](../experiments/jax_bridge/EvalPlanCodegen.lean#L843) still checks the target's `contextPos == #[0]` layout. This is not a wrong acceptance: emission refuses explicitly. It does mean “support” and “target-ready” are different stages that the API does not make particularly visible.

**8.4 A private production helper is a practical cross-module API.** [Mask-table construction](../experiments/jax_bridge/EvalPlanCodegen.lean#L722) reaches the private axiswise inclusion helper with `open private`. Reusing the implementation is good; its ownership/visibility does not reflect its actual role.

**8.5 Rendering support and executable evidence have different coverage.** [Direct generation](../experiments/jax_bridge/EvalPlanCodegen.lean#L1095) admits operations that [candidate routing](../experiments/jax_bridge/EvalPlanCodegen.lean#L1200) refuses. A rendering success is not a `JaxExecutable` correctness theorem.

### Category-theoretic restructuring

Treat JAX lowering as an interpretation into a **target program-data language**, followed by serialization:

```text
checked numerical plan
    -> Except lowering error TargetPlan
    -> Python/static-data text
```

`TargetPlan` should express the data already emitted: located factors, tables, nonlinear nodes, captures, writes, initializers, and target layout. It must not be a second definition of tensor contraction semantics.

The category-inspired win is compositional interpretation: the same local assignment lowering is embedded in an outer graph or scan block, with a specific context adapter. The pretty-printer does not rediscover support, select algebras, or analyze causality.

Preserve the distinction between **valid semantics**, **backend capability**, **target layout**, and **evidence for a numerical claim**.

### Suggested improvements and functional patterns

1. Move generator tests/fixtures to explicit experimental test modules and register them in the [non-default library target](../lakefile.toml#L134). This is the lowest-risk reduction in apparent generator size.
2. Introduce the smallest typed target records needed to replace string fragments, starting with factors and scan writes. Keep the existing emitted format initially.
3. Make the lowering stage discharge layout obligations; serialize already-lowered data. Prefer a single exhaustive printer per target sum to scattered conditional keys.
4. Promote a narrow, checked mask-inclusion API rather than depending indefinitely on `open private`.
5. Keep [tropical direction metadata](../LeanNCD/Eval/Plan/Executable.lean#L251) as the example to follow: one closed descriptor, exhaustive matches, and a completeness guard for enumerated constructors. Avoid a giant open “capabilities” Boolean record.
6. Preserve separate rendering/evidence entry points, with names and documentation that make the distinction unmistakable.

**Do not blindly deduplicate the validator with its builder.** [Affine-table recomputation](../LeanNCD/Eval/Plan/Executable.lean#L520) deliberately checks [generated tables](../experiments/jax_bridge/EvalPlanCodegen.lean#L548) against their semantic source. Some duplication exists for dependency direction and independent validation. A shared mathematical specification plus separate implementation checks can be appropriate; making both paths trust the same wrong table is not an improvement.

Also retain the table lowering as a reference, not the universal future execution representation. Its tables scale with the full term iteration domain, including reductions. The [existing architecture record](../../papers/jax_evalplan_architecture.md#L60) already documents that concern. Symbolic affine lowering or compact kernels are separate backend work, not prerequisites for this cleanup.

**Verification:** structural target-record assertions; unchanged output-format tests; admitted/refused profile neighbors; scan context layout; empty base outputs; state initialization; original term/factor locations. The [Lean-driver check](../experiments/jax_bridge/check-lean-drivers.sh#L44) is needed in addition to library builds because runnable fixture generators are not all library targets. No Python implementation changes are proposed here.

## 9. Formal semantics, proof plans, and indexed categorical experiments

### What is wrong

The main problem is not a lack of categorical infrastructure. It is that useful reusable results sit at different heights in a large experimental dependency graph.

**9.1 Transport is already implemented, but not yet foundational.** [Declaration/domain transport](../experiments/indexed_execution/IndexedComponentTransport.lean#L13), [expression transport](../experiments/indexed_execution/IndexedComponentTransportExpr.lean#L6), and [evaluation compatibility](../experiments/indexed_execution/IndexedComponentTransportEval.lean#L46) exist. They are specialized to rational, single-sort infrastructure, while useful inverse/extensionality laws also live in [higher operational modules](../experiments/indexed_execution/IndexedOperationalObservationLaws.lean#L7).

**9.2 Whole-boundary adapters are reconstructed below an available abstraction.** [Whole interfaces and input equivalences](../experiments/indexed_execution/IndexedWitnessInterface.lean#L11) already exist, as do [boundary equivalences](../experiments/indexed_execution/IndexedWitnessComposition.lean#L19). Yet [model-boundary input construction](../experiments/indexed_execution/IndexedComponentModelInputs.lean#L48) has similar binding adapters of its own.

**9.3 Model-uniqueness reasoning is repeated.** [Component denotation](../experiments/indexed_execution/IndexedComponentModelDenotation.lean#L18) privately proves composite uniqueness; [partial witness semantics](../experiments/indexed_execution/IndexedWitnessPartial.lean#L226) proves substantially the same fact publicly. A [uniqueness/left-injectivity equivalence](../experiments/indexed_execution/IndexedWitnessPartial.lean#L169) is available, while [the ranked bridge](../experiments/indexed_execution/IndexedRankedWitnessBridge.lean#L80) proves left injectivity directly again.

**9.4 Generic simulation is owned by a scan-specific proof.** [Scan correctness](../LeanNCD/Semantics/Plan/ScanHistory/Correctness.lean#L15) contains a private arbitrary-program segment argument overlapping [general run simulation](../LeanNCD/Semantics/Plan/Run.lean#L158) and [annotation-fold simulation](../LeanNCD/Semantics/Plan/Fusion.lean#L32).

**9.5 Reusable category APIs inherit fixtures.** [Operational history](../experiments/indexed_execution/IndexedOperationalHistory.lean#L3) imports port fixtures and combines generic history algebra, graph/reference adapters, and [a fixture namespace](../experiments/indexed_execution/IndexedOperationalHistory.lean#L566). This complicates eventual promotion without invalidating the existing proofs.

### Category-theoretic restructuring

The repository already has several distinct categorical targets:

| Existing construction | Meaning and limit |
|---|---|
| [Complete-witness category](../experiments/indexed_execution/IndexedWitnessSpan.lean#L146) | Complete-model spans modulo span isomorphism, composed by pullback; private stores remain witnesses |
| [Source semantics functor](../experiments/indexed_execution/IndexedSourceFunctor.lean#L89) | A genuine interpretation from the generated source category |
| [Restricted partial-map interpretation](../experiments/indexed_execution/IndexedWitnessPartial.lean#L148) | Requires injectivity of the left span leg; arbitrary witness spans are not partial functions |
| [Ranked operational category](../experiments/indexed_execution/IndexedRankedOperationalCategory.lean#L961) | Retains fixed transports, exterior compatibility, provenance, and complete operational observations |
| [Operational-to-witness comparison](../experiments/indexed_execution/IndexedRankedWitnessComparison.lean#L48) | Forgets operational information; not an equivalence or a Float-correctness theorem |

These are nondefault experimental APIs. “Introduce a category of compositional components” would be an inaccurate recommendation: substantial versions already exist.

The useful small-scale categorical interpretations are:

- Store restriction/context precomposition give contravariant actions; the existing evaluation-transport result is a naturality statement.
- Whole environments are dependent products; boundary wiring induces reindexing between them.
- Uniqueness of complete models makes a witness span's left leg monic, supporting partial-map semantics. It does not prove existence.
- [Collection laws](../LeanNCD/Semantics/Collection.lean#L32) already express finite additive pushforward, composition, and grouping.
- Plan-segment simulation is compositional refinement of execution paths, not automatic equality of reference and physical-memory traces.

### Suggested improvements and functional patterns

1. Extract/generalize the existing transport kernel and its laws downward. Keep rational wrappers. Multisort transport is a separate extension requiring sort-preserving dependent value transport, not a textual replacement of the carrier.
2. Derive boundary-binding adapters from a common whole-interface/input-equivalence layer. Preserve both canonical enumerations and native ordered ports.
3. Move a shared model-uniqueness theorem below denotation and span interpretations; derive ranked left injectivity from existing results.
4. Put segment simulation in the general proof-plan layer, with scan correctness supplying its model and schedule-specific bounds.
5. Reuse the [collection composition/grouping API](../LeanNCD/Semantics/Collection.lean#L42) in [scan fiber proofs](../LeanNCD/Semantics/Plan/ScanHistory/Model.lean#L116), instead of repeating filter/sum scaffolding. Apply its commutative-additive laws only to lawful exact carriers.
6. Separate reusable history algebra, runner/reference adapters, and fixtures before changing default imports.
7. As a later proof refactor, extract a total rank-decreasing equation-family interface from [well-founded affine-history construction](../experiments/indexed_execution/IndexedAffineScanHistory.lean#L386). Share equation-solving reasoning, not all scan representations. Totality and strict primitive failure must remain explicit.

**Important preservation conditions:**

- [Source context maps](../LeanNCD/Semantics/Source/Context.lean#L169) can repeat bindings; they are not all invertible axis-domain transports.
- [Empty tensor presence](../LeanNCD/Semantics/Models.lean#L12) is information even when there are no coordinates. Flattened address sets cannot replace whole interfaces.
- Canonical role-interface enumeration is not a substitute for native port order in operational observations.
- Rank excludes blocking, not undefined primitives.
- A unique model is not necessarily an existing model, and unranked multiple-model witnesses must remain expressible.
- Fused transactional failures may expose pre-command memory; a generic simulation helper must not strengthen failure-snapshot agreement.
- Exact rational affine profiles carrying f64 storage metadata do not establish correctness of the Float scan worker.

**Verification:** preserve the [cyclic/multiple-model counterexamples](../experiments/indexed_execution/IndexedWitnessPartialTest.lean#L100), strict nonselected-array tests, empty-port and hidden-store fixtures, and transport tests. Import-only refactors must rerun the [standard-axiom audit](../test/Semantics/AxiomAudit.lean#L24) and relevant [experiment namespace audits](../experiments/indexed_execution/IndexedRankedWitnessNamespaceAudit.lean#L5); moving code can accidentally remove it from an audit's imported environment.

## 10. Categorical foundations and the mathematical realization bridge

### What is wrong

This layer contains **specification risks as well as deferred proofs**. They should be resolved against small models before being used as the foundation of a large refactor.

**10.1 The intended grading/action law needs an object-level model check.** [Shape grading](../LeanNCD/Core/Graded.lean#L11) concatenates shapes, while [the action interface](../LeanNCD/Core/Graded.lean#L36) relates lifting to that grading. Under the intended “append `P` to every array” reading, a two-array bundle gives:

```text
A ++ P ++ B ++ P
```

whereas a single appended grade gives:

```text
A ++ B ++ P
```

For nonempty `P`, this is not merely a permutation. A braiding/isomorphism explanation alone does not account for the duplicated shape. This is an unresolved model-design concern, not a demonstrated inconsistency of Lean. [The intended instance](../LeanNCD/Instances/StBr.lean#L13) remains admitted.

**10.2 Raw factorization equality is stronger than uniqueness up to coherence.** [The `Weave` record](../LeanNCD/Core/Weave.lean#L11) stores factor objects, degree, base morphism, boundaries, and a factorization equation. [Its uniqueness theorem](../LeanNCD/Core/Weave.lean#L25) asserts `Subsingleton` of that raw record. There is no corresponding restriction/universal property in the record establishing that arbitrary factorization witnesses must be literally equal.

**10.3 Some mathematical names describe weaker current constructions.** [The current `CSharp` relation](../LeanNCD/Grothendieck/Split.lean#L14) identifies all parallel morphisms, not just size annotations. [Temporal operations](../LeanNCD/Mixins/Temporal.lean#L31) do not by their signatures establish the recursion/trace laws one might infer from their names. [The generic scan theorem](../LeanNCD/Props/Generic.lean#L50) should not be read as a full catamorphism characterization. These are reasons for precise contracts, not reasons to build another abstraction tower.

**10.4 Mathematical presentation validity is weaker than its consumers need.** [Wiring well-formedness](../LeanNCD/Bridge/Realize.lean#L139) is distinct from matrix/shape validity. [Realization defaults missing matrix entries](../LeanNCD/Bridge/Realize.lean#L25), and [the SBr boundary](../LeanNCD/Bridge/SBr.lean#L17) maps a failed well-formedness test to an empty identity. Such permissive functions must not be mistaken for checked semantic admission.

### Category-theoretic restructuring

Use universal properties and comparison morphisms only after identifying the intended objects:

- If weave decomposition is unique **up to isomorphism**, define the admissible factorizations and comparison relation, or choose a normal form. Do not ask a point-separation theorem to prove equality of arbitrary records.
- Validate the action/grading law on empty, singleton, and two-array bundles. Per-port grading or explicitly repeated grading may fit the intended model; choosing between them is a mathematical design decision.
- Distinguish a lawful categorical structure, a presentation, an admitted placeholder theorem, and a faithful semantic interpretation.
- A proved generic adapter inherits the assumptions of its supplied instance. It cannot remove the instance's admitted coherence obligations.

### Suggested improvements and functional patterns

- Start with concrete model/counterexample tests for deferred theorem statements, not more generic classes.
- Audit the meaning of the shape-action and weave contracts before attempting to complete their remaining proofs.
- Factor common source/target action structure only after a concrete model validates the shared laws.
- Add checked realization/decoding entries returning a typed refusal and a presentation view combining wiring and shape invariants. [Matrix validation](../LeanNCD/DSL/Target.lean#L29) already exists.
- Keep permissive compatibility functions distinct from checked entries; changing their behavior is a separately scoped API decision.
- Reuse [existing wiring construction](../LeanNCD/Base/BrWiring.lean#L81) rather than rebuilding positional casts.
- Preserve [the deliberately non-natural copy/discard structure](../LeanNCD/Base/Br.lean#L123). A symmetric monoidal presentation is not automatically Cartesian.

Proof-status documentation needs reconciliation with live declarations: [the inventory](../SORRY_INVENTORY.md#L122) describes `St` more strongly than [the admitted hexagons](../LeanNCD/Base/St.lean#L269), and its numerical-algebra narrative should be checked against [the recorded removal of concrete targets](../LeanNCD/Algebra/Target.lean#L71). This is supporting maintenance evidence, not a request for an unrelated documentation sweep.

**Verification:** concrete object/action examples, competing factorizations, explicit hypotheses on realization, and axiom inspection. Declaration-availability tests or “no type error” are insufficient evidence of the intended categorical meaning.

## 11. ACSet and CSV interchange

### What is wrong

**11.1 Internal round trips and external interoperability are different contracts.** [The presentation codec](../LeanNCD/Bridge/AcsetCodec.lean#L153) uses synthetic conventions, including operation indices in equation-name fields and [auxiliary name entries](../LeanNCD/Bridge/AcsetCodec.lean#L239). Its inverse theorem does not by itself prove compatibility with an external CSV producer.

**11.2 The CSV-representable subset is narrower than the schema types.** [CSV splitting/joining](../LeanNCD/Acset/Csv.lean#L20) does not quote arbitrary strings. [Optional-string encoding](../LeanNCD/Acset/Csv.lean#L84) conflates an empty present string and absence. [Header reading](../LeanNCD/Acset/Io.lean#L93) discards rather than validates headers. Compound-size refusal is explicit, but other representability restrictions need similarly explicit treatment.

**11.3 Permissive decoding can manufacture a different valid meaning.** [Wire labels](../LeanNCD/Bridge/AcsetCodec.lean#L60) are interpreted by length, and [missing/invalid operation payloads](../LeanNCD/Bridge/AcsetCodec.lean#L116) can default to contraction. These behaviors make an unrestricted round-trip or semantic-preservation claim inappropriate.

### Category-theoretic restructuring

Keep schema instances, computational presentations, and mathematical morphisms separate. Their conversions are real representation changes, not duplicate type definitions to merge.

The relevant laws are a hierarchy:

1. Text parsing/printing on a stated serializable subset.
2. Schema/foreign-key validity.
3. Presentation encoding/decoding on a stated image.
4. Semantic realization agreement under explicit shape/wiring premises.

A retraction on the encoder's image is weaker than an equivalence of arbitrary schema instances and programs. Functorial-data-migration ideas help describe schema maps, but do not supply missing CSV escaping or semantic premises.

### Suggested improvements and functional patterns

- Name/version the internal presentation dialect separately from interoperability encoding.
- Validate a serializable subset, or implement escaping if arbitrary strings are required. The review does not choose an external format change.
- Add checked decoders that report malformed or missing data rather than silently selecting a different generator.
- Reuse the existing [codec inversion lemmas](../LeanNCD/Bridge/AcsetCodec.lean#L476) and [conditional round-trip result](../LeanNCD/Bridge/AcsetCodec.lean#L1601).
- Test the complete presentation -> tables -> CSV -> tables -> presentation path, not only each neighboring pair.

**Verification:** missing equations/reindexings, invalid positions/foreign keys, empty optional strings, punctuation/newlines/quotes, incorrect headers, and existing concrete [I/O round trips](../test/Acset/IoTest.lean#L73). External Python interoperability remains outside this review's validation.

## 12. Cross-cutting tests, diagnostics, and documentation

### What is wrong

**The tests are strong but their organization reflects development chronology.** Very large scan tests mix contract cases, bug reproductions, copied/frozen mutants, and feature additions. The JAX generator mixes reusable code with tests. This raises reading cost, but does not justify deleting adversarial fixtures.

**Diagnostics sometimes carry semantic location only indirectly.** The checked graph's [error sum](../LeanNCD/Eval/Plan/EvalPlan.lean#L131) mixes a general `PlanError` arm named `assign` with step-specific scan/nonlinearity arms. [JAX scan support](../LeanNCD/Eval/Plan/Executable.lean#L475) explicitly documents that inner assignment errors do not name their base/step block. These are opportunities for internal located views, not grounds for gratuitously changing public errors.

**Current contracts and historical narrative have diverged.** For example, [the backend overview](../../papers/eval_ir.md#L117) still describes binary32 scans as refused, while [the actual binary32 graph worker](../LeanNCD/Eval/Plan/Dense32.lean#L64) dispatches them. Historical explanations inside executable modules have the same maintenance risk.

### Category-theoretic restructuring

Organize verification around interpretation boundaries and commuting diagrams:

```text
source execution -------- observed result
      |                         ^
      v                         |
checked-plan execution ---------+
      |
      v
target lowering -------- target interpretation
```

Each square needs an explicit observation relation: exact bits, approximate values, full stores, domain of definedness, ordered failures/events, or source-visible outputs. These are not interchangeable notions of agreement.

Use a structural internal origin path, for example outer node / scan block / logical statement / emitted operation / term / factor. Adapt it to existing public error constructors initially. This avoids forcing every shared traversal to invent placeholder locations.

### Suggested improvements and functional patterns

- Split tests by semantic contract: placement, captures/snapshot, causality/guards, numeric carriers, diagnostics, and compiler correspondence.
- Share fixture builders only where they remove accidental setup. Keep independent expected results and deliberately malformed raw constructors.
- Preserve mutation tests that freeze a faulty sibling implementation. Their duplication is intentional evidence, unlike duplicated production lowering.
- Keep one short current contract per subsystem and move lengthy incident narratives into linked records. Retain essential safety preconditions next to unsafe indexing.
- Mark design sketches, adopted interfaces, measured experiments, and deferred proof claims distinctly.
- Treat the current source, not stale prose, as authority during refactoring; repair directly related documentation in each future change.

No new testing framework is necessary. For future implementation changes, use the existing build wrapper and the smallest affected targets, then the required whole-branch checks. For this documentation-only review, no Lean tests were run.

## 13. Suggested priorities and acceptance criteria

This is a sequence of review recommendations, not an executable multi-slice implementation plan. Each selected change should be scoped separately.

| Priority | Change | Size/risk | Evidence of success |
|---|---|---|---|
| P1 design gate | Clarify routing information loss, scan-affinity claims, and deferred action/weave contracts | Small characterization first; later fixes separately scoped | No numerical/categorical preservation claim depends on erased data or an unvalidated intended model |
| P1 | State/emitted-statement records between scan compiler phases | Moderate, behavior-preserving | Fewer parallel arrays/default assumptions; identical plans, error order, histories, and masks |
| P1 | Shared local statement emitter | Moderate | One implementation of assign/nonlinear chain construction; top/base/step publication remains explicit |
| P1 | Typed JAX target records and separate serialization | Moderate | No semantic/layout decisions in printers; unchanged format and refusal coverage |
| P1 | Explicit logical publication interface | Moderate, public-boundary migration | Output observations no longer depend on instruction adjacency |
| P2 | Useful placement/access analysis results | Moderate | Source diagnostics and raw checker reuse one analysis without weakening raw validation |
| P2 | Input-ordered checked captures and compact prepared writes | Small to moderate | Worker no longer searches captures per step; unchanged snapshot and indexing behavior |
| P2 | Extract raw nonlinearity vocabulary | Small | Raw graph imports no Dense interpretation merely to name a node |
| P2 | Share front-end pipeline prefix and neutral scan projections | Small | New validation/projection logic has one owner; errors and FreshM behavior unchanged |
| P2 | Consolidate existing semantic transport, boundary, and uniqueness results | Moderate | Fewer parallel proofs/adapters; native ports, hidden stores, and undefinedness retained |
| P2 | Checked presentation/codec boundaries | Moderate, compatibility-sensitive | Malformed data cannot silently acquire a different meaning through checked entry points |
| P2 | Scoped slot wrappers and located internal origins | Moderate | Fewer cross-scope mistakes/defaults without pervasive equality transports |
| P2 | Separate generator tests and refresh current contracts | Small | Reusable generator is readable independently; all moved tests remain in explicit targets |
| P3 | Stronger signature/rank-indexed IR | Prototype first | Measured net reduction in checker/backend burden, not merely stronger types |
| P3 | Generalized dependency/guard analysis | Feature work | Admits a needed new form while preserving existing strictness and refusal neighbors |

### Refactoring success should be measurable

Use a representative future addition, not line count alone:

- A new nonlinearity should add its mathematical/scalar behavior and backend metadata, not three new statement-lowering implementations.
- A new scan placement should extend its classifier/admission/analysis and tests, not require discovering hidden runtime shape assumptions.
- A new backend should interpret checked semantics without depending on the source parser or reimplementing scan classification.
- A new scalar carrier should supply native scalar operations while preserving common traversal and independently enforced precision doors.

Before accepting a stronger abstraction, compare producer complexity, diagnostic clarity, equality transports, build/elaboration time, and the number of invariants downstream code no longer has to reconstruct. This follows the repository's [existing prototype gates](../../papers/jax_evalplan_architecture.md#L1174).

### Changes I would not recommend

- One universal IR for mathematical syntax, source schedules, numerical execution, and proof plans.
- A wholesale finally-tagless rewrite; the current explicit data is essential for inspection, serialization, mutation testing, and proofs.
- Treating IEEE operations as lawful semirings or applying unrestricted tensor-network/string-diagram rewrites to ordered Float execution.
- Replacing full-history scans with a conventional one-slice recurrent state.
- Merging independent numerical interpreters or candidate validators merely to minimize duplicate lines.
- A general traced-category API before the guardedness, observations, and required laws have been identified.
- Promoting every indexed experiment into the production import graph at once.
- A broad physical file/package reorganization before extracting stable interfaces.

## 14. Literature: concrete uses, not decorative terminology

The links below were checked against author/publisher/arXiv descriptions. Their application to this code is a recommendation, not a claim that the papers establish this implementation's laws.

1. **Conor McBride and Ross Paterson, “Applicative Programming with Effects” (2008).** [Author page](https://www.staff.city.ac.uk/~ross/papers/Applicative.html). Use for structural traversal and combining analyses. Preserve sequential effects and first-error order where observable.
2. **Jeremy Gibbons and Bruno C. d. S. Oliveira, “The essence of the Iterator pattern” (2009).** [Publisher/DOI](https://doi.org/10.1017/S0956796809007291). Use for one structural traversal interpreted as collection, transformation, or validation; not a mandate for a generic recursion-scheme framework.
3. **Conal Elliott, “Compiling to categories” (2017).** [Author page](https://conal.net/papers/compiling-to-categories/). Use for separating language structure from interpretations and stating preservation laws. Retain the inspectable deep embedding.
4. **Carette, Kiselyov, and Shan; typed tagless-final interpreters.** [Tutorial and original-paper links](https://okmij.org/ftp/tagless-final/). Borrow small interpreter dictionaries and multiple interpretations; do not replace the whole AST or conceal raw plans in closures.
5. **Conal Elliott, “Generic functional parallel programming: Scan and FFT” (2017).** [Author page](https://conal.net/papers/generic-parallel-functional/). Use structural state/scan decomposition. Parallelization requires additional algebraic and numerical evidence.
6. **Stefan Milius and Tadeusz Litak, “Guard Your Daggers and Traces” (2013).** [Paper record](https://arxiv.org/abs/1309.0895). Use to distinguish guarded feedback from unrestricted trace and to identify laws that would need proof.
7. **Brendan Fong, “Decorated Cospans” (2015).** [Paper record](https://arxiv.org/abs/1502.00872). Useful background for open-system syntax, interfaces, and wiring. Do not confuse pushout composition of cospans with the pullback composition of complete-model witness spans.
8. **David Spivak, “Functorial Data Migration” (2012/2013 version).** [Paper record](https://arxiv.org/abs/1009.1166). Useful for schema/instance boundaries and principled representation changes, rather than treating ACSet serialization as arbitrary string conversion.

## Bottom line

The highest-return category-theoretic idea is **explicit compositional boundaries with honest interpretations and preservation claims**. At the code level that mostly means a few better records, useful checked analyses, local interpreter functions, and explicit observation interfaces.

The scan code does not need to become more abstract in the large. It needs to stop making each phase reconstruct what the preceding phase already knew.
