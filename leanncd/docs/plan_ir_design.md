# Plan IR design

**Status:** Design draft, restructured 2026-12-23. The retyping proposal ([L0–L4](#proposed-design))
refines D4 of the [architecture assessment](lean_architecture_assessment.md) and was revised against
the [post-refactor reassessment](lean_architecture_reassessment.md) on 2026-12-20. Option
[R1](#routing-and-br-options), [L0](#l0-separate-raw-vocabulary-from-interpretation) and
[L1](#l1-share-local-step-validation) and [L2](#l2-separate-error-causes-from-locations) are
implemented; [L3 is decided not needed](#l3-decision-2026-12-25) for now; L3b and L4 remain
proposals, deferred until a formal result is wanted. The
[constraints from future uses](#constraints-from-future-uses) and the
[research sequence](#research-sequence) are design direction, not commitments to an implementation
or schedule.

## Contents

- [Summary](#summary)
- [Goals](#goals): [near term](#near-term-goals) · [longer term](#longer-term-goals) · [contracts versus current restrictions](#contracts-versus-current-restrictions)
- [Current architecture](#current-architecture): [source boundary](#source-boundary-and-specialization) · [checked interface](#raw-graph-checked-evidence-and-external-interface) · [backend execution](#lowering-execution-and-observation)
- [Problems to solve](#problems-to-solve)
- [Proposed design](#proposed-design): [L0](#l0-separate-raw-vocabulary-from-interpretation) · [L1](#l1-share-local-step-validation) · [L2](#l2-separate-error-causes-from-locations) · [L3](#l3-consider-a-shared-diagram-type) · [L3b](#l3b-derive-an-ordered-checked-interface) · [L4](#l4-semantics-and-categorical-foundation)
- [Constraints from future uses](#constraints-from-future-uses): [X1](#x1)–[X6](#x6) · [extension points left open](#extension-points-left-open) · [what the examples do not change](#what-the-examples-do-not-change)
- [Decisions, scope, and staging](#decisions-scope-and-staging)
- Appendices
  - [A. Evidence from probes](#appendix-a-evidence-from-probes): [P1](#p1-compare-the-plan-shapes) · [P2](#p2-compare-wiring-guarantees) · [P3](#p3-test-the-shape-projection) · [reassessment notes](#reassessment-notes)
  - [B. Routing and `Br` options](#routing-and-br-options)
  - [C. Worked examples](#worked-examples): [index domains](#index-domain-examples) · [tensor networks](#tensor-network-examples)
  - [D. A possible research sequence](#research-sequence)

## Summary

The Plan IR is the checked, positional, specialized representation of a tensor computation that
sits between the scheduled source and the backends. The goal is one IR that serves execution,
rendering, and mathematical reasoning without each consumer reconstructing the computation from
source.

**Decided (2026-12-21).** Start with a behavior-preserving structural redesign: separate the raw
vocabulary from its implementations ([L0](#l0-separate-raw-vocabulary-from-interpretation)), share
local-step validation between the outer graph and scan blocks
([L1](#l1-share-local-step-validation)), and separate error causes from their locations
([L2](#l2-separate-error-causes-from-locations)). A shared diagram type
([L3](#l3-consider-a-shared-diagram-type)) was conditional on how much policy L1 really shares; it
shares nearly all of it already, so [L3 is not needed](#l3-decision-2026-12-25). The
ordered interface ([L3b](#l3b-derive-an-ordered-checked-interface)) and the wiring theorem
([L4](#l4-semantics-and-categorical-foundation)) wait until a formal result is wanted.

**What the longer-term goals add.** Twelve [worked examples](#worked-examples) test the IR against
richer index domains (ragged, graph, routed, pruned, and sparse-joined data) and tensor-network
algorithms (typed legs, factorizations, symmetry sectors). They do not justify building those
features now. They do identify six [constraints](#constraints-from-future-uses) that L0–L4 should
respect so that the features stay reachable. The main ones: a node may write several tensors;
signature facts need one owner; an interface has more than tensor ports; and semantic statements
should be stated over a domain, a relation, and a declared fold order rather than a rectangular box
and a function. [Appendix D](#research-sequence) sketches an order for the research. Naperian index
domains come before tensor-network extensions.

**How to read this document.** The [architecture](#current-architecture) and
[problems](#problems-to-solve) sections describe the baseline. The [proposed design](#proposed-design)
is the work to execute. The [constraints](#constraints-from-future-uses) section explains which
parts of that design are shaped by future uses, and why. The appendices hold the evidence: probes,
`Br` options, worked examples, and the research sequence.

## Goals

### Near-term goals

0. **Improve type safety and flexibility.** Separate raw syntax from execution, make the checked
   interface explicit, and share validation where the invariants really agree. The
   [proposed design](#proposed-design) starts with changes that preserve existing behavior.
1. **Render from the same IR for Lean and JAX.** Use the same checked computation and interface as
   the source for target-specific rendering, rather than deriving the computation twice. Lean Dense
   interprets the plan today, and the JAX emitter renders a supported fragment
   ([backend boundary](#lowering-execution-and-observation)). Interpretation is not itself a Lean
   renderer.
2. **Define denotational and operational semantics.** Specify what a plan denotes and, separately,
   how it executes: the order in which it evaluates operations and reductions, how it advances
   scans, and what happens on failure. State when an implementation agrees with a model and what
   that agreement observes. [L4](#l4-semantics-and-categorical-foundation) gives the starting
   distinctions; it does not yet define both semantics in full.

### Longer-term goals

3. **Derive categorical descriptions and proofs from the executable IR.** Start with ordered
   interfaces and typed wiring, and retain operation payload wherever a claim depends on values.
   This is independent of whether the existing [`Br` representation](#routing-and-br-options) is
   retained.
4. **Support Naperian tensors and richer index domains.** Investigate what Naperian
   (representable) index domains can express: ragged fibers, fixed graph neighbourhoods,
   runtime-derived domains such as routed or pruned tokens, and joins of sparse domains. The current
   concrete shape vector is the baseline, not a decision about the final representation.
5. **Support tensor-network algorithms, including complex-valued tensors.** Investigate whether
   signatures should distinguish covariant from contravariant legs, which pairings admit
   contraction, how adjoints and factorizations enter the IR, and how symmetry sectors and fusion
   bases are represented. A wider scalar vocabulary is only part of this goal.
   [TensorKit.jl](https://quantumkithub.github.io/TensorKit.jl/latest/) is a design reference, not
   a proposed dependency.

**Priority.** Goal 4 comes before goal 5. Symmetry sectors are supported index domains with extra
structure, so the first tensor-network step reuses what the Naperian work builds
([Appendix D](#research-sequence)).

### Contracts versus current restrictions

The retyping proposal improves the existing evaluator without changing its behavior. The
longer-term goals add one design criterion: preserve the meaning of the computation and its checked
interface, and distinguish those contracts from the restrictions of today's specialization and
backends.

| Current restriction | Where it lives | Examples that relax it |
|---|---|---|
| Rectangular extents (`Array Nat`) for every tensor and iteration domain | `TensorSignature.shape`, `TermPlan.iterationShape`, `ReadPlan.sourceShape` | [ragged attention](#ragged-attention), [graph](#graph-message-passing), [sectors](#block-sparse) |
| Extents known at preparation | `InputSignature` carries shapes, not values | [pruning](#token-pruning), [mixture-of-experts](#mixture-of-experts), [sparse voxel](#sparse-voxel) |
| One real carrier per graph; `bool` as a tag over it | `ScalarDType`, `StorageKind` | [typed composition](#typed-composition) (complex) |
| One destination per local step | `AssignPlan.destinationSlot`, `ScatterPlan.compute` | [factorization](#factorization), [pruning](#token-pruning), [mixture-of-experts](#mixture-of-experts) |
| A signature is shape plus dtype | `TensorSignature` | [typed composition](#typed-composition), [sectors](#coupled-sectors), [recoupling](#recoupling) |
| Every iteration point is evaluated, under strict definedness | Dense worker, [L4 non-laws](#l4-semantics-and-categorical-foundation) | [sparse voxel](#sparse-voxel) (lazy absent reads), [ragged attention](#ragged-attention) (empty rows) |

These are restrictions of the current implementation, not commitments for every future plan. The
[constraints](#constraints-from-future-uses) say which of them the L-steps must avoid hard-coding.

## Current architecture

The Plan IR is the checked, positional representation of a **specialized tensor computation**. It
sits between the scheduled source and backend execution. Its job is to say what to compute without
carrying runtime tensor values or committing to backend code, devices, or buffer layout. This
section carries forward the architecture of [Backend Eval IR](../../papers/eval_ir.md), not its
historical feature matrix.

### Source boundary and specialization

```text
TLProgram --compileToScheduled--> ScheduledProgram
  |-- route ------------------------------------> ThreadedComposed
  |-- evalScheduled + named tensor values -------> source-level reference results
  `-- prepareEvalPlan + InputSignature ---------> PreparedPlan
                                                     |-- Lean Dense: interpret
                                                     `-- JAX: lower and render
```

The fork is at `ScheduledProgram`. It retains topologically ordered statements with base and
recurrence bodies intact. `route` produces a separate categorical wiring artifact. It is neither an
input to `prepareEvalPlan` nor an executable description of the scan bodies. The source-level
reference evaluator, `evalScheduled`, also starts from the schedule, not from the Plan IR. It is
distinct from the Lean Dense plan interpreter.

[`prepareEvalPlan`](../LeanNCD/Eval/Plan/Compile.lean) has the boundary
`ScheduledProgram → InputSignature → Except PlanCompileFailure PreparedPlan`. An
[`InputSignature`](../LeanNCD/Eval/Plan/Types.lean) maps required external names to concrete
`TensorSignature`s (ordered extents and scalar dtype), not to elements. Preparation:

- revalidates the schedule rather than trusting cached fields;
- identifies inputs in first-seen read order;
- checks their signatures against the source declarations;
- infers the remaining required extents from the declarations and input shapes (missing signatures
  and unresolved extents are errors);
- lowers source axis identities and index expressions to positional data;
- validates the resulting graph and its bindings.

Success means the computation is statically admitted. It does not promise that a particular backend
supports it or that evaluation on arbitrary values succeeds.

### Raw graph, checked evidence, and external interface

| Layer | Role |
|---|---|
| [`RawEvalPlan`](../LeanNCD/Eval/Plan/Graph.lean) | Freely constructible tensor-signature table, ordered input slots, and ordered steps. A `TensorSlot` indexes both the signature table and the corresponding runtime store. The graph has no source tensor names or axis UIDs, and no explicit output list. |
| [`CheckedEvalPlan`](../LeanNCD/Eval/Plan/EvalPlan.lean) | Produced by `checkPlan`. Pairs the raw graph with per-step checked evidence and the selected storage kind. Checking establishes graph wiring and local operation constraints; scan checking also establishes the block and state constraints needed for causal execution. |
| [`PreparedPlan`](../LeanNCD/Eval/Plan/Prepared.lean) | Wraps the checked graph, the source-facing `PlanBindings` sidecar, and preparation warnings. `ofParts` validates the sidecar against this graph before constructing the package. |

Steps are assignments, scatters, pointwise operations, axiswise operations, or scans
([kernel vocabulary](../LeanNCD/Eval/Plan/Kernel.lean), [step vocabulary](../LeanNCD/Eval/Plan/RawStep.lean)):

- An **assignment** specifies its destination, contraction algebra, and ordered terms and factors.
  A term distinguishes context, output, and reduction positions. A factor is a positional predicate
  or a read from a source slot. The read's affine map
  (`source coordinate = matrix × iteration coordinate + bias`) is part of the computation, as are
  padding and any admitted unary operation or read cast.
- A **scatter** adds an affine placement into a separately shaped destination. Collisions are
  combined by the reduction algebra.
- **Pointwise** and **axiswise** steps name their input and destination. An axiswise step also
  specifies a reduction position and an optional mask.
- A **scan** carries base and recurrence blocks and can produce several state histories. The blocks
  have local slots, an explicit context shape, and explicit outputs.

Today a graph selects one real machine carrier (`f32` or `f64`); mixed real precisions are rejected.
`bool` is a signature and algebra tag over that carrier, not a separate storage carrier. The ordered
factor, reduction-coordinate, and term folds are semantically relevant to
[machine execution](#l4-semantics-and-categorical-foundation).

`PlanBindings` maps distinct input names to exactly the graph's input slots; the bindings may be
listed in a different order from the positional inputs. Its output bindings name the ordered public
publication slots, including results that later steps also consume. A result is not public merely
because it has a slot: the current adjacency rule suppresses an assignment feeding the immediately
following pointwise or axiswise step, and the sidecar excludes private collector slots. Block-local
scratch never enters the outer store. The sidecar also records defined names that cannot be
supplied as inputs. These checks validate slot correspondence, not the provenance of names.

### Lowering, execution, and observation

| Stage | Contract |
|---|---|
| Backend lowering | Consume static plan information, check backend-specific support, and produce a reusable executable form if needed. A checked plan need not be renderable by every backend; unsupported operations are reported, not silently changed. |
| Runtime binding | Validate caller-supplied tensor values against the input interface (including shape and storage where applicable), and place them in positional input order. |
| Positional execution | Evaluate the checked operations in graph order over the slot store, without source-name lookup. Runtime failures, such as a unary domain error, are distinct from invalid plans or unsupported lowering. |
| Output materialization | Project the public results through the ordered output bindings. This is separate from computing the full store. |
| Reporting | Preserve typed failures at their boundary and keep preparation warnings distinct from failures. |

The Lean [Dense adapters](../LeanNCD/Eval/Plan/Adapter.lean) and their
[binary32 counterpart](../LeanNCD/Eval/Plan/Adapter32.lean) use the checked graph directly:
`pack → runDensePlan → unpack`, or the binary32 equivalents. The positional runner returns the
complete outer store; the named result extends the caller's environment with the public results.

The [JAX emitter](../jax_emit/EvalPlanCodegen.lean) consumes the same prepared boundary and renders
Python/JAX for the supported fragment of its selected lowering mode. The candidate-validation API is
separate from the direct emitters; a validated candidate is not a prerequisite for rendering.

The common contract is the checked computation and its interface, not an identical executable
representation or identical backend feature coverage.

## Problems to solve

The redesign keeps the [current execution boundary](#current-architecture). It addresses the
duplication and implicit contracts inside that boundary before adding richer tensor types or formal
claims. Evidence labels used here and below: **[V]** verified against the tree on the date given;
**[R]** taken from [review 03](architecture_review/03-backend-ir.md), not re-measured; **[?]** a
question for the [probes](#appendix-a-evidence-from-probes).

1. **Two parallel sums.** `BlockStep` is `assign | pointwise | axiswise | scatter`; `PlanStep` is
   the same four plus `scan` (`Eval/Plan/RawStep.lean`). Each has its own
   `sourceSlots`/`destinationSlots`. Neither `sourceSlots` is dead: `PlanStep.sourceSlots` serves
   the scan/pointwise/axiswise forward-read check in `checkPlan`, and `BlockStep.sourceSlots` serves
   `soleConsumerMask` (`Plan/Scan.lean`) [V, 2026-12-23; review 03 called the block accessor dead].
   The two checkers (`checkPlan`, `checkPlanBlock`) each re-dispatch the same per-kind facts. [V]
2. **The generic wiring check exists, but as closures, and it is not single assignment.**
   `checkStepGraph` (`Eval/Plan/Block.lean`) takes `WiringNode` records (`contextCheck`,
   `destinationSlots`, `sourceCheck`, `localCheck`). It enforces that inputs are in range, unique,
   and ordered; that every destination is in range and not already written *by an earlier node*;
   and that every non-input slot is produced. Each checker rebuilds the closures from the step kind.
   [V]
   - It tests each destination against the availability snapshot taken before the node, and marks
     destinations only after the node passes. So a node listing one slot twice is accepted: a node
     with `destinationSlots = #[0, 0]` over one slot returned `ACCEPTED` on 2026-12-20, while two
     nodes writing slot 0 are refused as `duplicateDestination`. [V, executed; re-read 2026-12-23]
   - `sourceCheck` is a caller-supplied function, so read availability is only as good as the
     closure the caller built.
   - Current production steps are safe: a local step has one destination, and `checkScanCore`
     rejects duplicate state destinations. This is not a defect in plans today. It becomes one as
     soon as a local step has several outputs ([X1](#x1)), and a
     [theorem about the generic helper](#l4-semantics-and-categorical-foundation) needs it as an
     explicit premise.
3. **Error shape.** `PlanStepError.assign` wraps every `PlanError` (about 40 sites), `nodeError`
   recurses, nonlinear steps fake `invalidForwardRead ni 0 0 slot`, and error types live in six
   modules. [R] Resolved by [L2](#l2-separate-error-causes-from-locations) except the module spread.
4. **`ThreadedComposed` is a shape, not a semantics.** `BrBaseP` is
   `op tag + degree + input/output weaves + reindexings`; it has no algebra, dtype, constant, or
   factor payload. `AssignPlan` carries `algebra`, per-term `factors` (reads and Iverson
   predicates), and shapes. So the categorical record cannot replace the plan; it can only be a
   projection of it. [V]
5. **No theorem relates the layers.** `Semantics.Plan` (dependent, allocation-indexed commands),
   `Eval` plans (positional, `TensorSlot := Nat`), and `ThreadedComposed` (routed DAG, quarantined
   by B6) are three unrelated presentations of "generators wired in order". [V from AGENTS and
   review 07]

## Proposed design

Start by separating the vocabulary from its implementations, then share local validation, then
clean up diagnostics. That gives a basis for deciding whether to share the graph type itself. An
ordered interface then connects the executable graph to semantic models and categorical claims.
Each retyping step lands independently and preserves existing plan behavior
([staging and gates](#staging-and-gates)). Paragraphs marked **(revised 2026-12-23)** apply the
[constraints from future uses](#constraints-from-future-uses).

### L0. Separate raw vocabulary from interpretation

Before L0, `RawStep` imported `Plan/Nonlin` only to name the two raw nonlinear node records. `Plan/Nonlin` also
holds checked evidence, checkers, and workers, and it imports `Plan/Carrier`. Measured 2026-12-20
over the `import LeanNCD.*` closure: `Eval/Plan/Graph` reaches **13 `Eval` modules** (`Error Gather
Nonlin Plan.Carrier Plan.Coordinates Plan.Error Plan.Graph Plan.Kernel Plan.Nonlin Plan.RawStep
Plan.Types Slots Tensor`), `RawStep` reaches 12, and `Plan/Kernel` reaches 2. [V; the
`RawStep → Nonlin → Carrier` edges re-read 2026-12-23] So an IR analysis, a serializer, or a formal
interpretation that only wants to name a node pulls in the numerical workers.

Move `RawPointwisePlan`, `RawAxiswisePlan`, and the elementary instances they need into the raw
layer next to `Kernel`. Leave checked construction and workers downstream.

**Done 2026-12-23.** `Plan/RawNonlin.lean` imports only `Plan/Kernel` and owns the two records and
the `BEq` instances for `PointwiseFn` and `AxiswiseFn`; `Plan/Nonlin` and `RawStep` import it, and
`RawStep` no longer imports `Plan/Nonlin`. Re-measured over the same `import LeanNCD.*` closure:
`Eval/Plan/Graph` reaches **5 `Eval` modules** (`Plan.Graph Plan.Kernel Plan.RawNonlin Plan.RawStep
Plan.Types`), down from 13, and excludes `Plan.Carrier`, `Plan.Nonlin` and `Eval.Nonlin`. The
modules that name `Nonlin`-owned checkers or evidence in code (`Plan/Block`, `Plan/EvalPlan`,
`jax_emit/EvalPlanCodegen`) now import `Plan/Nonlin` themselves instead of reaching it through
`RawStep`. No behavior changed: golden was EMPTY.

**Gate:** the import closure of `Graph` excludes `Plan.Carrier` and the dense and nonlinear
implementation modules. This is a measurable dependency improvement, and it comes before
[L1](#l1-share-local-step-validation), which changes the types in that closure. It is rule C1 of
[design_rules.md](design_rules.md) (the `RawStep` row of H2).

L0 also keeps the choice of scalar carrier out of the raw vocabulary, which is what a later complex
carrier needs ([what the examples do not change](#what-the-examples-do-not-change)).

<a id="l1-one-generator-signature-one-coproduct"></a>

### L1. Share local-step validation

**Decided and implemented 2026-12-23/24** (the shape below is the shipped one; [what the
implementation changed](#l1-as-implemented) follows the commit order). Use a local-or-scan coproduct to share the checker, not
merely to nest constructors. The [comparison of plan shapes](#p1-compare-the-plan-shapes) identifies
which differences must stay with their own checker.

The shared checker's environment is a plain record, and no field of it names a step kind. The
2026-12-20 sketch carried a `nonlinSource : Bool` field, a rule of two particular kinds stored in the
generic policy, so every new kind would add another field ([X2](#x2)). A first revision replaced it
with a `Placement` sum. Measured against the two checkers, `Placement` would have carried only a
context rank: the context rule and the block-only provenance rule stay with the checker that owns
them (below), so no new type is warranted (B1 of [design_rules.md](design_rules.md)).

```lean
inductive PlanStep | local (s : BlockStep) | scan (s : RawScanPlan)   -- non-nesting stays a type fact: a scan's blocks hold `BlockStep`s

inductive ReadAt | factor (term factor : Nat) | whole                  -- the locators a forward read reports
structure ReadSite where (site : ReadAt) (slot : TensorSlot)
def BlockStep.reads : BlockStep → Array ReadSite   -- the ONE detailed enumeration; the nonlinear kinds yield `.whole`
def PlanStep.reads  : PlanStep → Array ReadSite    -- `.local`: `BlockStep.reads`; `.scan`: its external captures, `.whole`

structure LocalCheckEnv (K : Type) where
  kind        : StorageKind
  sigs        : Array TensorSignature
  contextRank : Nat                         -- `0` outside, the block's context size inside (axiswise needs it)
  liftWiring  : PlanError → K               -- `StepCause.plan` outside, `BlockCause.wiring` inside
  liftNonlin  : NonlinPlanError → K         -- `StepCause.nonlin` outside, `BlockCause.nonlin` inside

-- ONE read-availability traversal over `reads`, ONE local dispatch (`checkAssign/Scatter/Pointwise/AxiswiseCore`);
-- the caller supplies the context check; failures carry node-relative paths ([L2](#l2-separate-error-causes-from-locations)).
def localNode (env : LocalCheckEnv K) (step : BlockStep) (contextCheck : Except (Located K) Unit) :
    WiringNode K CheckedLocalEvidence
```

`CheckedLocalEvidence` replaces `CheckedBlockStepEvidence`, and `CheckedPlanStepEvidence` becomes
`local | scan`.

**What stays with each checker.** These differ between the outer graph and a block, and the two
checkers keep them:

- the context check: the outer graph requires an empty context (`topLevelContextNotEmpty`), a block
  requires equality with its own (`blockContextMismatch`); both use the shared `contextShape?`
  accessor;
- the block's nonlinear-source provenance rule, as a wrapper around the shared source check, in an
  exhaustive match on `BlockStep`, so a new kind must decide whether it needs one;
- storage-kind derivation (the outer graph's scan-scratch rule, a block's all-`bool` exemption);
- the `.scan` arm.

**What it deletes:** the read-availability traversals (two bodies in `checkPlan`, four arms in
`checkPlanBlockCore`); the four-arm local-check dispatch written twice; `CheckedBlockStepEvidence`;
the step-type parameter and the three constructor arguments of `emitChain` (`Compile.lean`), which
exist only so it can emit either step type (it emits `BlockStep` and the outer graph wraps it);
`TermPlan.readSourceSlots`, which `sourceSlots` no longer needs; and `PlanStep.sourceSlots`, if no
caller remains after `checkPlan` reads `reads` (confirm with `rg`). `BlockStep.sourceSlots` stays as
`reads.map (·.slot)` for `soleConsumerMask`. Replacing four flat constructors by four nested ones
with no shared check would gain nothing. The gain is in the checker and in `emitChain`: other
consumers (`Prepared`'s adjacency rule, the runners, the JAX emitter) still name each kind, now
through `.local`, and those matches stay exhaustive.

Constraints on the shared check:

- **Keep the detailed read enumeration.** A flat `reads : Array TensorSlot` cannot replace read
  validation: `forwardRead` needs the original term and factor indices, and the nonlinear
  steps are `.whole` reads with no term or factor. Do not flatten and then reconstruct locators for
  diagnostics. No port-summary structure is built now: its only consumers would be the two
  accessors above, and a summary type needs a second consumer before it earns a place (B1, C2).
  L3b defines one when it has one.
- **Keep the stronger nonlinear provenance rule inside blocks.** In a block, a nonlinear step's
  source must be a preceding `.assign` destination. This is one of four guards that together keep
  scan causality complete (`checkPlanBlockCore`'s docstring), and the outer graph has no such rule.
  It must not be weakened or lost when the dispatch is shared, and it keeps its mutant.
- **Keep first-failure order** (B7, register in the [assessment](lean_architecture_assessment.md#10-register-of-things-that-look-redundant-and-must-not-be-changed)).
  Per node: context, destination availability, source availability, block provenance, local check.
  `checkStepGraph` and `WiringNode` stay as they are.
- **Mutants bypass one kind.** A mutant on the shared traversal makes every fixture look killed
  (E1). Each mutant disables one kind's arm of `BlockStep.reads` (and one for the scan arm of
  `PlanStep.reads`).
- **Destination distinctness, as the last commit of L1 and independently droppable.**
  `checkStepGraph` refuses a node that lists a destination twice. The check runs after the node's
  own `localCheck`, so `.scan ni duplicateStateDestSlot` still wins for a scan, and it reuses
  `duplicateDestination dest ni` at `[node ni]`, so no constructor is added. Production steps already satisfy
  it, so behavior is unchanged. It closes the `#[0, 0]` gap ([problem 2](#problems-to-solve))
  before any multi-output step exists ([X1](#x1)) and turns an L4 premise into a checked fact.
  Pin it with a hand-built node listing `#[0, 0]`, its legal neighbour `#[0, 1]`, and a mutant that
  removes the guard. L1's goal does not need it, so it stays a separate commit (Rule 14).

**Not in L1.** Converging the direct shape comparisons onto one signature accessor ([X3](#x3)); the
shared runner dispatch that the unified evidence makes possible (`runDenseBlockOf` and
`runDensePlanOf`; the register fixes guard-first order at the doors); and
[L3](#l3-consider-a-shared-diagram-type).

**Commit order, each commit under the full gates:** (1) the coproduct, mechanical, with the
evidence sums unchanged; (2) unified evidence and the shared local checker, with `emitChain`
simplified; (3) the read enumeration and the deleted accessors; (4) destination distinctness.

No compatibility constructors (`PlanStep.assign` as a `def` would be a shim): construction sites in
tests become `.local (.assign a)`. The wildcard arms that could hide a step kind are in tests and
drivers; the only production `| _ =>` arms under `Eval/Plan` are two unrelated matches (`Scan.lean`,
on a `Nat`; `Tables.lean`, on a coefficient list). [V]

#### L1 as implemented

Eight commits on one branch, each green under the full gates (`full-build.sh`, golden, law mutants
11/11, live manifests). The shape is the decided one; the implementation differs from the plan above
in these measured ways:

- **Golden was not EMPTY after commit 1.** The golden baseline stores the derived `Repr` text of
  plans, and `PlanStep`'s `Repr` changes shape (`PlanStep.local (BlockStep.assign ..)`, re-wrapped),
  so 3837 of 3907 entries changed, all in the `lean/` entries; the JAX driver hashes did not move,
  which is the evidence that behavior is unchanged. It is a marked recapture in its own commit
  (`golden/baseline/` only). A hand-written `Repr PlanStep` that reproduced the old text was
  rejected as a display shim. Every later commit is EMPTY against the new baseline.
- **Churn, measured.** 69 qualified constructor uses in 10 files, but 31 files changed in commit 1:
  the compiler found `RoutePlanDifferentialTest`, `EvalPlan32Test`, `NonlinDense32Test`, and only the
  drivers step found `EvalPlanScatterSmoke` and `EvalPlanLogicSmoke`. A file list built from
  `rg PlanStep` misses them; `spikes/AxisABoundaryProbe` is in no library and no gate compiles it.
  The evidence sums were named in 18 files; commit 2a changed 16.
- **Commit 2 split in two**: 2a unified the evidence sums (`CheckedLocalEvidence`,
  `CheckedPlanStepEvidence := local | scan`), 2b added the shared checker.
- **`ReadSite` and `BlockStep.reads` arrived with 2b**, not 3, because one shared traversal cannot
  exist without the enumeration. Commit 3 added `PlanStep.reads` (the scan's external captures, at
  `0 0` until L2 made them `.whole`) and deleted `PlanStep.sourceSlots` and `TermPlan.readSourceSlots`; `PlanStep.reads` has one
  production caller, the `.scan` arm of `checkPlan`.
- **One addition the sketch did not name:** `checkReadSites`, the single availability loop
  (`localNode` calls it over `BlockStep.reads`, `checkPlan`'s `.scan` arm over `PlanStep.reads`).
  The mutants never target it; a mutant there kills every fixture and proves nothing.
- **Pins the existing tests lacked.** Disabling the scatter arm of `BlockStep.reads` survived every
  fixture, and the axiswise arm died only through `soleConsumerMask`. Commit 3 added a refusal and
  its legal neighbour for scatter and axiswise (top level and block) and for scan captures (top
  level), and `papers/plan_ir_l1_mutations.json` (live manifest) holds one mutant per arm (R1-R5).
- **The guard** (`checkStepGraph` refuses a node listing a destination twice, after the node's own
  `localCheck`, reporting `duplicateDestination dest ni` at `[node ni]`) is unreachable from any real step, so
  its fixture calls `checkStepGraph` on a hand-built node (`#[0, 0]` refused, `#[0, 1]` accepted); a
  second fixture runs a scan with duplicate state destinations through `checkPlan` and expects the
  scan's own `duplicateStateDestSlot`, which fixes the guard's position. R6 removes the guard and R7
  moves it before `localCheck`; each fails only its fixture.
- **Mutant labels:** the mutants Q9-Q11 in `papers/f32c_mutations_post.json` now mutate the shared
  `localNode`, so each also breaks the outer graph.
- **Whole-branch review** (two lenses, no behavior change found: first-failure order, the block
  provenance rule, evidence pairings and `emitChain` output were each diffed against the base). Fixed:
  `PlanStep.destinationSlots` forwards its local arms to `BlockStep.destinationSlots`; a mutant per
  nonlinear kind for the block provenance rule; a scan base-capture pin. Accepted in writing: the
  `.local` arm of `PlanStep.reads` is a one-line forwarder with one test caller, kept so that L3's
  checker reads one enumeration for both step types. Parked: the runner and JAX lowering dispatches
  still name each local kind separately (see "Not in L1"), and two historical `papers/` notes still
  mention `PlanStep.sourceSlots`. The runner dispatch was parked here and is now shared
  (`runLocalStepOf`, below); the JAX lowering dispatches stay separate, by design (their per-kind
  refusal arms are the exhaustive guard).

### L2. Separate error causes from locations

```lean
inductive Loc | node (n : Nat) | term (t : Nat) | factor (f : Nat) | block (isBase : Bool) | stmt (i : Nat)
structure Located (C : Type) where (path : List Loc) (cause : C)
```

`PlanError` splits into location-free causes. `invalidForwardRead ni ti fi slot` becomes
`Located [node ni, term ti, factor fi] (forwardRead slot)`; a nonlinear step is
`Located [node ni] ...` with no `0 0` placeholder. `nodeError` and the `assign` misnomer disappear.
Done after [L1](#l1-share-local-step-validation). The decided sketch above names `block` and `stmt`
locations and put the D4 phase-5 item (`checkScanWrites` behind one parser with a typed reason) in
this step; [as implemented](#l2-as-implemented) it defines `block` (with producers in the scan check)
but not `stmt`, leaves `checkScanWrites` out, and records the measured cost.

`Loc` is a closed inductive. Later locations, such as an output port of a multi-output step or a
fiber of a dependent domain, are new constructors, and every exhaustive match then fails to compile
until it handles them.

#### L2 as implemented

Eight commits on one branch after the runner share, each green under the default build and the
hygiene gate; golden was EMPTY over 3907 hashes where it was run (the type commit and the node-once
refactor): no error type appears in a plan's `Repr`, so unlike L1 no recapture was needed. The shape is
the decided one, with these measured differences:

- **`Loc = node | block (isBase) | term | factor`.** `block` has producers in the scan check (see
  [`ScanPlanError` as implemented](#scanplanerror-as-implemented)). `stmt` is not defined: its
  would-be producer is the source-refusal family `ScanCompileError`, which is not converted, so a
  `stmt` constructor would have no producer (design rule B5).
- **Names.** `PlanError` is the location-free cause sum; `PlanStepError` became `StepCause`
  (`plan | scan | nonlin`) and `BlockError` became `BlockCause`; `checkPlan` returns
  `Located StepCause`, `checkPlanBlock*` `Located BlockCause`, and `checkAssign*`/`checkScatter*`
  `Located PlanError` with a path relative to the checker (`[term t, factor f]`, `[term t]`, `[]`).
  `ReadSite` carries `ReadAt = factor t f | whole`; the `0 0` placeholder is gone.
- **The node segment is built once.** The first implementation wrote `[.node ni]` at 15 throw sites.
  `WiringNode`'s callbacks now return node-relative paths and `checkStepGraph` (`underNode`) is the
  only construction of `Loc.node`, so a new node-level cause cannot forget it. The commit changed no
  assertion but one hand-built `WiringNode` fixture.
- **Stayed cause data:** the scatter `dim`, `inputSlotsNotOrdered`'s input position and
  `duplicateDestination`'s first writer (the later writer is the path's node). A `duplicateDestination`
  pin therefore has two different node indices.
- **Churn, measured.** The compiler found 8 failing test files, then 5 more once those compiled
  (`ScatterDense32Test`, `EvalPlanTest`, `ExecutableTest`, `ScanDense32Test`,
  `jax_emit/EvalPlanCodegenTest`): 13 test files plus 9 library files. The eight lean
  drivers needed no edit. The type commit touched 22 files (418 insertions, 370 deletions, library
  included); the audit counted 96 to 130 assertion lines depending on how shared constructor names are
  counted (the doc's 101 is the B7 first-failure-order count, not the L2 cost). Every migrated
  assertion compares the whole `Located`.
- **Pins and mutants.** 26 new pins, each beside its legal neighbour, with node, term and factor
  indices pairwise different and the node nonzero so a dropped, swapped or off-by-one segment fails.
  `papers/plan_ir_l2_mutations.json` (live) has one mutant per path-attaching arm (L2-1 to L2-20, none
  on `underNode`, `localNode` or `checkReadSites` themselves). Measuring it found a gap: the pointwise
  nonlinear-source mutant survived because every pin used source slot 0 (`pointwiseInputSourceBlock`
  closes it). The L1 manifests R2-R7 and the f32 `localNode` mutants Q9-Q11 were re-anchored and re-run.
- **Standalone kernel candidates have no node.** `validateAndConstructKernel` validates a candidate
  outside any graph, so the six per-assignment `JaxSupportError` constructors (and their
  `JaxCodegenError` mirrors) carry `nodeIndex : Option Nat`: `some n` from a plan-level gate, `none`
  from the kernel door; the scan-gate constructors stay `Nat`. `JaxSupportError`/`JaxCodegenError`
  `.invalidSignatureContext` carry that `nodeIndex` and a relative `Located PlanError`;
  `PreparedBindingsError.materializedSlot` and `PlanRunCause.materialization` stay plain `PlanError`
  (their only producer has path `[]`).
- **Not done.** The D4 phase-5 item (`checkScanWrites` behind one parser with a typed reason)
  throws `ScanCompileError`, not a located plan error, and no source defines its reason type; it is its
  own slice. Parked with it: converting `ScanCompileError` (the would-be producer of `Loc.stmt`) and
  deleting the `ScanPlanError` constructors that nothing can reach (`captureDtypeNotAdmitted`, the four
  closed-policy constructors, the second `writeGeometryNotAdmitted` throw).

#### `ScanPlanError` as implemented

A follow-up on its own branch converted `ScanPlanError` (44 constructors, 18 of them carrying an
`isBase` field) to the same split.

- **Shape.** `ScanPlanError` is a location-free cause. `checkScanCore`, `checkScanPlan` and
  `checkScanPlanF32` return `Located ScanPlanError`. The two block constructors merged into
  `block (cause : BlockCause)`; whether it is the base or the step block is the path segment
  `Loc.block isBase`, and the `isBase` field is gone from every constructor. What remains in a
  constructor (state, capture and write indices, `causalityFailure`'s state) is data `Loc` cannot name.
  The private helpers `checkCaptures`, `checkWrites` and `checkStateInitTie` still take `isBase` as a
  parameter, return a plain `ScanPlanError`, and are lifted with `Located.here`.
- **One producer of `Loc.block`.** `underBlock isBase` (`Error.lean`) is applied at the six sites of
  `checkScanCore` that run per side (block check, captures and writes, base then step), at the two
  context throws (`baseBlockContextNotEmpty`, `stepBlockContextMismatch`) and at the causality check.
  Each site wraps one helper call, never block, captures and writes together, so the first-failure
  order (scalars, per-state loop, policies, contexts, blocks, captures, writes, init tie, tail loop,
  causality) is the pre-conversion order.
- **Composed paths.** Direct `checkScanPlan` has no node prefix; through `checkPlan` the cause is
  `StepCause.scan` and the path gains the scan's `node ni` from the single `underNode`. Scalar, state,
  policy and tail causes: `[]` / `[node ni]`. Context, capture and write families:
  `[block b]` / `[node ni, block b]`. A block-checker failure: `[block b] ++ inner` /
  `[node ni, block b] ++ inner`, cause `.block bc`, `inner` the `BlockCause` path
  (`[node nj, term t, factor f]` or shorter). This replaces the nested
  `Located [node ni] (.scan (.baseBlockError (Located [node nj, ..] bc)))`. An out-of-range external
  capture reached through `checkPlan` stays a `StepCause.plan` at `[node ni]` because the graph's
  `sourceCheck` runs first.
- **Causality is the second place a `Loc.node` is built.** `causalityFailure si` is located at
  `[block false, node ai, term ti, factor fi]` (`[node ni, ..]` through `checkPlan`), where `ai` is the
  position in the step block's step list. The causality walk finds that read itself and does not run
  through `checkStepGraph`: routing it there would put causality before the capture and write checks.
  So `underNode` is the only construction of the outer graph node and of the block-step nodes of
  `checkStepGraph`, and the scan causality check builds the block-relative step node for a read it
  locates; the state read stays cause data.
- **Churn, measured.** Five test files migrated (`ScanTest`, `ScanCompileTest`, `ScanDense32Test`,
  `EvalPlanTest`, `ExecutableTest`; about 100 rewritten lines, most in `ScanTest`), every assertion
  comparing the whole `Located`; golden was EMPTY. `papers/scanplan_located_mutations.json` (live) has 14 mutants,
  SL-1 to SL-14: base/step flag flips at each of the six per-side sites and the two context sites,
  causality unplaced, swapped (node/term, term/factor), under the wrong side or with the term index
  hard-coded, and the `checkPlan` lift dropping the leading segment. Q7, L2-15 and L2-16 were re-anchored on the new text (the last two
  now drop `underBlock` at one block-check site, a different arm from SL-1 and SL-2).

### L3. Consider a shared diagram type

This optional change would parameterize the shared graph by its generators. It is not an
established equivalence between outer plans and scan blocks.

```lean
structure Diagram (G : Type) where                 -- the field-level common core of both plan shapes
  tensorSigs : Array TensorSignature
  inputs     : Array TensorSlot
  steps      : Array G
structure RawPlanBlock extends Diagram BlockStep where   -- a block adds what the outer plan lacks
  contextShape : Array Nat
  outputs      : Array TensorSlot
-- RawEvalPlan := Diagram PlanStep (its `inputSlots` is the core's `inputs`); published names live in PlanBindings, not the IR
def checkDiagram (env : LocalCheckEnv E) : Diagram G → Except _ _   -- checkStepGraph plus the shared local checker of L1
```

The records share three fields, but the two graphs do not share their checks. A block has a context
and explicit outputs, a different context rule, the stronger nonlinear provenance rule, and a
different error lifting; `PreparedPlan` defines materialization by adjacency and hidden slots. So
`Diagram` is only worth having if its checker takes the
[shared local checker's environment](#l1-share-local-step-validation) and still leaves the context
rule and the block-only guards with the caller. Otherwise the "common core" hides differences the
checkers depend on.

Gain, if taken: a new step kind is one constructor plus its detailed read enumeration, and a nested
scan is a change to the body's generator parameter (`Diagram PlanStep`, a nested inductive, or a
depth-indexed family), not a new checker.

**(revised 2026-12-23)** An up-front `tensorSigs` table is the static-extent case. When a slot's
extent depends on an earlier step's output ([X4](#x4)), a signature can no longer be fixed before
the steps. Checkers should read signatures through one `sigOf`-style accessor and the context
through one accessor, so the table can later be replaced without touching every checker.

#### L3 decision (2026-12-25)

**L3 is not needed now.** L1 and L2 landed, so the question this section left open was measured on
the code (read-only census, main at `44c891d39`):

- **Rules shared.** `checkPlan` and `checkPlanBlockCore` both call `checkStepGraph` (its only two
  callers) and already share `localNode`, `checkReadSites`, `LocalCheckEnv` and `contextShape?`. No
  checker rule is duplicated between them. They differ by design in six places: the storage-kind
  post-rule, the context rule, the outputs range/uniqueness check (block only), the nonlinear
  provenance rule (block only), the scan arm (outer only) and the environment values. A
  `checkDiagram` would absorb about one to three lines per checker.
- **Step kinds.** A new step kind is already one constructor, because `BlockStep` is shared by both
  graphs. The JAX emitter already has the `Diagram` shape downstream (`PlanRec.Block`).
- **Demand.** No consumer needs a nested scan or a generator-parametric checker.
  `papers/semantics/jax_grid_scan_scope.md` rates a true nested scan "4 to 8 dispatches on Lean
  alone", with "no use case here", "not recommended". A nested body as `Diagram PlanStep` would
  not remove that cost: captures, writes and causality across levels are the work.
- **Cost.** About 83 `inputSlots :=` literals in built code plus the field projections. Golden
  hashes `repr pp.plan.raw`, so reshaping `RawEvalPlan` or `RawPlanBlock` fields likely forces a
  marked recapture of nearly every plan entry, as L1 commit 1 did. This was not compiled.
- **Accessors only.** Reading signatures through one accessor over the static table decouples
  nothing. The real [X4](#x4) change, a signature bound by an earlier step, threads checker state
  through the checker cores and so changes their signatures anyway; its shape belongs to the first
  index-domain slice, not to now.

**Revisit L3 when** a third graph shape appears (a nested scan body, or a fiber block from the
index-domain work), or when [L3b](#l3b-derive-an-ordered-checked-interface) adds explicit outputs to
the raw outer plan, so that "outer plan = block with empty context" becomes a real unification.
**L3 and L3b are independent**: L3b reads `CheckedPreparedBindings`, `privateSlots` and the adjacency
publication rule, none of which is in the proposed core. If both are ever done, L3b goes first,
because it is the only one that could change what the core contains.

### L3b. Derive an ordered checked interface

For compositional reasoning, first define the *interface* of a checked plan: its inputs, its
outputs, their signatures, and the mapping into slots, in order. Derive it from checked construction
(the checked evidence already records signatures); do not add a second source.

Preserve the [existing distinction](#raw-graph-checked-evidence-and-external-interface): the
positional runner returns the full store, and `PreparedPlan` publishes the ordered public results
using the adjacency and private-slot rules, including public intermediates. Do not fuse assign and
nonlinearity to obtain an interface (D10 stays deferred).

This addresses the [interface gap](#p2-compare-wiring-guarantees): the raw outer graph has no
designated output, so it supplies no codomain on its own. It also informs
[option R3](#routing-and-br-options).

**(revised 2026-12-23)** The first version needs only ordered tensor ports. Its description should
leave room for two further kinds of content ([X5](#x5)), without defining their types yet:

- **static parameters**, fixed at preparation but not tensors, such as sequence lengths or a fixed
  adjacency;
- **port groups**, several ports produced by one operation that satisfy a joint contract, such as
  a routing result or a domain together with its index map.

### L4. Semantics and categorical foundation

The production plan can support a categorical description. A useful one keeps payload and states
its semantic model and its observation relation. **Three distinct claims**, proved in this order,
none depending on `Br`:

1. **Typed wiring.** Generators with explicit ordered ports; composition by valid slot reindexing;
   tensoring over disjoint interfaces. State an independent `WiringValid` proposition (every slot
   written exactly once, every read from an earlier write, inputs and outputs in range). Prove that
   success of the wiring checker implies it, with explicit per-node premises: destinations are
   pairwise distinct *within* a node, and `sourceCheck` soundly reflects the node's reads. The
   revised [L1](#l1-share-local-step-validation) makes the first premise a checked fact. Do not
   define validity as "the checker returned ok". Keep local numerical admission and the scan
   causality argument separate.
2. **Local semantics.** Affine reads as pullbacks; contractions and scatters as ordered folds and
   pushforwards; unary and nonlinear operations as generators with their real domain behaviour.
   `Semantics/Collection` has exact-carrier pullback and pushforward laws that can be reused under
   their hypotheses. Its `AddCommMonoid` sums are not the Float workers' ordered folds, so reuse the
   lemmas, not their conclusions under another model.
3. **Iteration semantics.** A bounded causal history construction with an explicit base overlay and
   immutable pre-step snapshots. Prove properties of this construction, not of arbitrary feedback
   equations.

**(revised 2026-12-23) State the semantics over three parameters** ([X6](#x6)). None needs new code
now; each is a choice about how the definitions are written, and each is expensive to retrofit:

- **A domain.** A contraction denotes a fold over a *domain* of iteration coordinates, with today's
  rectangular box as one instance. Ragged fibers, sector-restricted tuples, and absent coordinates
  are other instances. Today's strict evaluation ("a false Iverson factor does not license skipping
  an undefined read", below) is a property of the box instance, not of every domain.
- **A relation.** A step denotes a relation between inputs and acceptable outputs, with
  deterministic steps as singletons. A truncated SVD has non-unique factors, so agreement for it
  can only be stated by its contract.
- **A declared fold order.** Where machine fold order is observable, the order is data of the
  domain, such as slot order in a fiber. It is not an accident of position order.

**A DAG with sharing is not a free symmetric monoidal category on the operation nodes.** A slot can
be read by several later nodes, and a produced slot can be left out of the output interface; a free
SMC supplies neither fan-out nor discard. (The first draft said "free SMC, no sharing ambiguity",
which was wrong: single assignment makes producers unambiguous, not consumers linear.) Represent
copy and discard explicitly or choose a copy/discard calculus, and state the copying and aliasing
policy rather than inferring it from SSA. `Br` already has per-wire `copyW` and discard with
comonoid laws and deliberately no naturality (so it is non-cartesian). That is the right shape for
the structure, but not an adequate semantics for the production plan, because its generators are
[shape-only](#p3-test-the-shape-projection).

**Laws that do not hold for the operational model; do not import them:**

- Float arithmetic is ordered: reassociation, distributivity, permuting colliding scatter folds, or
  flattening nested reductions is not bit-preserving (Dense has three distinct folds).
- Boolean-tagged tensors are real-carrier min/max, not a Boolean-logic quotient (non-binary values,
  NaNs, and signed zeros matter).
- Definedness is strict: a complete successful array is required before selection, and a false
  Iverson factor does not license skipping an undefined unary read.
- Errors are observations: reordering two independent failing computations can change the first
  reported error, so a symmetric interpretation needs a coarser equivalence or restrictions.
- Scans are bounded, policy-specific histories: assume neither the axioms of a general traced
  category, nor a floating-point fixpoint solver, nor a parallel scan.

Use an exact total model for algebraic identities, an ordered machine model for execution, and an
explicit partial/error model for domain-sensitive rewrites. Say when an equivalence ignores
diagnostics or assumes both sides succeed: discarding an unused partial computation is not
automatically semantics-preserving.

**Proof ladder (highest return first):** (1) the independent wiring invariant and its success
theorem for the production checker; (2) coordinate and table lemmas (lengths, bounds, ordering,
table lookup equals checked affine gather); (3) an ordered assignment semantics with a refinement
result for the worker, preserving the three nested fold orders. Connecting all three towers is not
on the ladder.

**Relation to `Br`.** `shape : BlockStep → BrBaseP` forgets payload and agrees structurally with
`route` on the tested einsum fragment ([P3](#p3-test-the-shape-projection)), with five limits:

- scans are not a projection;
- `route` refuses the B5 groups the plan runs;
- `route` gives a scatter a rank-0 output;
- the plan is concrete where `Br` is symbolic;
- payload is invisible in `Br`.

In `Br`, a scan is an atomic `BrOp` with no body, while the plan's scan carries two blocks. So the
plan-to-`Br` map for a scan is a gluing of base and step axes, and `Semantics.Plan` would need a
uniform iteration construct in `Program` for scans [R, review 07]. Do not promise more than the
einsum fragment. `Semantics.Plan` is a different object (memory-indexed commands); it relates to the
plan through D2's translation validation on that fragment, not through this layer. Do not build a
second feature-rich categorical IR beside the executable plan: it would drift from it.

## Constraints from future uses

The [worked examples](#worked-examples) were written to find design considerations that should be
factored in now, so that the [longer-term goals](#longer-term-goals) stay reachable. They do not
justify building richer index domains or tensor-network features now. They do show where L0–L4
would otherwise hard-code a current restriction. Each constraint below names the examples that
justify it, the L-steps it applies to, and what it does and does not ask for now.

<a id="x1"></a>

### X1. A node may write several tensors

- **Evidence.** A [truncated SVD split](#factorization) returns two tensors, `routeTop2` in
  [mixture-of-experts](#mixture-of-experts) returns five, and [`prune`](#token-pruning) and
  [`alignUnion`](#sparse-voxel) return a domain together with its index tables.
- **Today.** `WiringNode.destinationSlots` is already an array, and scans already write several
  state histories. But `AssignPlan` and `ScatterPlan` have one destination, and the generic helper
  accepts a node that lists a destination twice ([problem 2](#problems-to-solve)).
- **Applies to.** [L1](#l1-share-local-step-validation), [L4](#l4-semantics-and-categorical-foundation) claim 1.
- **Asks now.** `checkStepGraph` refuses a node that lists a destination twice, checked after the
  node's own `localCheck` so existing first-failure order is unchanged. `destinationSlots` is already
  an array. This preserves behavior; it is the last commit of L1 and can be dropped independently.
- **Does not ask.** Any multi-output step kind.

<a id="x2"></a>

### X2. The shared checker names no step kind

- **Evidence.** Every new operation in the examples (`adj`, `splitSVD`, `routeTop2`, `prune`,
  `alignUnion`, `readOrZero`) would be a new step kind, and some will need block-only rules, as the
  nonlinear kinds do today.
- **Today.** The 2026-12-20 `LocalPolicy` sketch carries `nonlinSource : Bool`, a rule of two kinds
  in the generic policy.
- **Applies to.** [L1](#l1-share-local-step-validation), [L3](#l3-consider-a-shared-diagram-type).
- **Asks now.** The shared checker's environment (`LocalCheckEnv`) has no field that names a kind.
  A rule that applies to some kinds in one setting only stays with that setting's checker, in an
  exhaustive match on the closed step family (today: the block's nonlinear-source provenance
  rule), so a new kind fails to compile until it decides. A rule that applies in both settings
  goes into the kind's arm of the shared dispatch. This also satisfies rule A3 of
  [design_rules.md](design_rules.md): no classification is re-matched outside its owner.
- **Does not ask.** An extensible or open set of step kinds, or a `Placement` type. The coproduct
  stays closed, so an incomplete dispatch fails to compile. A new kind costs one constructor, its
  read enumeration and its local-check arm in the shared checker; consumers that name each kind
  (`Prepared`, the runners, the JAX emitter) are compile errors to be handled, not skipped.

<a id="x3"></a>

### X3. Signature facts have one owner

- **Evidence.** Every example grows what a port's signature carries: leg roles and spaces
  ([typed composition](#typed-composition)), sector dimensions ([block-sparse](#block-sparse),
  [coupled sectors](#coupled-sectors)), coupling bases ([recoupling](#recoupling)), and dependent or
  runtime extents ([index-domain examples](#index-domain-examples)).
- **Today.** Signatures live once in `tensorSigs`, but `ReadPlan.sourceShape` copies the source
  signature's shape, and the checker compares shapes directly in at least four places:
  `Check.lean:250` and `:302`, and `Nonlin.lean:114` and `:116`. Scan state checks also index
  `stateSig.shape` directly (`Scan.lean:816-823`). [V, 2026-12-23]
- **Applies to.** [L1](#l1-share-local-step-validation), [L3b](#l3b-derive-an-ordered-checked-interface).
- **Asks now.** L1's `ReadSite` carries a slot, never a shape, and L3b's ports look signatures up
  the same way. New code compares signatures through one function. Converging the five existing
  direct comparisons onto it is parked (decided 2026-12-23): L1 does not need it, and it is about
  one to two dispatches.
- **Does not ask.** Removing `ReadPlan.sourceShape`, which the Dense worker uses, or designing the
  richer signature.

<a id="x4"></a>

### X4. Extents may stop being static

- **Evidence.** [Ragged attention](#ragged-attention) and [graph message passing](#graph-message-passing)
  have dependent domains that are fixed at preparation: the plan stays concrete and needs only new
  step vocabulary. [Token pruning](#token-pruning), [mixture-of-experts](#mixture-of-experts), and
  [sparse voxel](#sparse-voxel) have domains derived at runtime: a slot's signature depends on an
  earlier step's output.
- **Today.** All signatures are fixed in `tensorSigs` before the steps. Every extent is an
  `Array Nat`.
- **Applies to.** [L3](#l3-consider-a-shared-diagram-type). L1 only keeps the signature table in
  one field of `LocalCheckEnv`.
- **Asks now.** Treat the up-front table as the static-extent case: read signatures through one
  accessor and the context shape through one accessor, so a per-fiber domain or a signature bound
  by an earlier step can replace them later.
- **Does not ask.** Extent variables, dependent signatures, or any decision between prepared-time
  and runtime domain representations. That is [stage N3](#n3) of the research.

<a id="x5"></a>

### X5. An interface has more than tensor ports

- **Evidence.** The examples use three classes of input: tensors with runtime values; prepared-time
  shape metadata (`lengths` in [ragged attention](#ragged-attention), `adj` in
  [graph message passing](#graph-message-passing)); and runtime-derived index tables
  ([mixture-of-experts](#mixture-of-experts), [pruning](#token-pruning), [voxel](#sparse-voxel)).
  Routing outputs must also be consistent *with each other*, which no per-port signature expresses.
- **Today.** `InputSignature` carries shapes, not values, and `PlanBindings` names tensor slots
  only.
- **Applies to.** [L3b](#l3b-derive-an-ordered-checked-interface).
- **Asks now.** L3b's description names static parameters and port groups as places the interface
  will grow. Its first version defines ordered tensor ports only.
- **Does not ask.** Types for static parameters or port groups, or changes to `InputSignature`.

<a id="x6"></a>

### X6. Semantics are stated over a domain, a relation, and a fold order

- **Evidence.** Absent coordinates are not masked ones: [`readOrZero`](#sparse-voxel) must not
  evaluate the absent read, and an [empty sequence](#ragged-attention) has no softmax row.
  [Sector-restricted sums](#coupled-sectors) traverse admissible tuples only. [SVD factors](#factorization)
  are non-unique, so agreement is by contract. [Graph aggregation](#graph-message-passing) uses
  declared slot order where fold order is observable.
- **Today.** Every iteration point of the rectangular box is evaluated, under strict definedness.
  Fold order follows position order.
- **Applies to.** [L4](#l4-semantics-and-categorical-foundation).
- **Asks now.** Write the L4 statements with a domain parameter (box as the instance), denotations
  as relations (deterministic steps as singletons), and fold order as data of the domain.
- **Does not ask.** Any change to the Dense worker or to today's strict semantics on the box.

### Extension points left open

Each extension below is deliberately not designed now. The constraint column says what keeps it
reachable; the stage column points to the [research sequence](#research-sequence).

| Extension | Triggering examples | Kept open by | Research stage |
|---|---|---|---|
| Prepared-time fiber domains | [ragged attention](#ragged-attention), [graph](#graph-message-passing) | X3, X4, X6 | [N1](#n1) |
| Absent reads, empty fibers, declared fold order | [voxel](#sparse-voxel), [ragged attention](#ragged-attention), [graph](#graph-message-passing) | X6 | [N2](#n2) |
| Runtime-derived extents and index tables | [pruning](#token-pruning), [mixture-of-experts](#mixture-of-experts), [voxel](#sparse-voxel) | X1, X4, X5 | [N3](#n3) |
| Abelian sector data and fusion rules | [block-sparse](#block-sparse), [coupled sectors](#coupled-sectors) | X3, X4, X6 | [T1](#t1) |
| Leg roles, adjoint, complex carrier | [typed composition](#typed-composition), [shared indices](#shared-indices) | X3, L0 | [T2](#t2) |
| Factorizations with relational contracts | [factorization](#factorization) | X1, X6 | [T3](#t3) |
| Non-abelian sectors, basis conversions | [recoupling](#recoupling), [Naperian domains for symmetry](#naperian-symmetry) | X3, X6 | [T4](#t4) |

### What the examples do not change

- **L0** already provides what a complex or otherwise new carrier needs: the raw layer will not
  import `Carrier`. `ScalarDType` stays a closed enumeration with no wildcard arms (rules B3 and
  B5), so adding a carrier fails to compile wherever it is unhandled.
- **L2:** `Loc` is closed and can grow by constructors.
- **Typed pairing, recoupling, and sector fusion** reinforce X3 and X6. Beyond those, they are
  surface-language and signature questions, not L-step questions.
- **`Br`.** None of the examples needs `Br`; values and domains stay with the plan and the
  `Semantics` tower ([P3 finding 2](#p3-test-the-shape-projection)).

## Decisions, scope, and staging

### Recorded decisions

On 2026-12-21 the owner agreed to start with the structural redesign, beginning with
[L0](#l0-separate-raw-vocabulary-from-interpretation) (design-rules H2 #9), then
[L1](#l1-share-local-step-validation) and [L2](#l2-separate-error-causes-from-locations), with
[L3](#l3-consider-a-shared-diagram-type) conditional on the policy actually shared. R1 is already
implemented. The decision deferred the [ordered interface](#l3b-derive-an-ordered-checked-interface)
and the [wiring theorem](#l4-semantics-and-categorical-foundation) until a formal result is wanted.
Keep the `BlockStep` name and accept the mechanical test churn rather than adding compatibility
constructors.

On 2026-12-23 the owner asked for the design to be restructured around the
[constraints from future uses](#constraints-from-future-uses), with Naperian index domains ranked
above tensor-network extensions. The paragraphs marked *revised 2026-12-23* in L3, L3b and L4 are
proposals that follow from those constraints. They are not separately decided; confirm them when
each step is planned.

On 2026-12-25, with L0-L2 landed, the owner decided that no formal proof is wanted now. L3 is
recorded as [not needed](#l3-decision-2026-12-25), with revisit triggers. L3b and L4 stay deferred
until a formal result or a consumer exists. Items found by the census and parked (Rule 14): the
two runner prologues (`runDenseBlockOf`, `runDensePlanOf`) remain a line-for-line copy kept on
purpose; about 11 invented signature defaults outside `Compile.lean` (design rule B4); a tests-only
`PreparedPlan.materializedSignatures` with no input-side analogue. The stale `RawEvalPlan` module
doc line was fixed.

Later on 2026-12-23 the owner approved the shape of [L1](#l1-share-local-step-validation) after it
was checked against [design_rules.md](design_rules.md) and the code:

- The coproduct `PlanStep := local | scan` is kept. Its gain is the shared checker and the
  simpler `emitChain`, not fewer consumer matches.
- The shared checker's environment is a plain record (`LocalCheckEnv`: kind, signatures, context
  rank, two error lifts). A `Placement` type and a `LocalPolicy` with a `nonlinSource` flag are
  rejected. The context check and the block's nonlinear-source rule stay with their checker.
- One detailed read enumeration (`ReadSite`) replaces the duplicated read traversals. No port-summary
  structure is built until L3b has a consumer.
- Destination distinctness in `checkStepGraph` is included as the last, independently droppable
  commit, checked after `localCheck`.
- Converging the direct shape comparisons (X3) is parked. The two runner dispatches share one
  `runLocalStepOf` (`Block.lean`); each runner keeps its own prologue, so guard-first order at the
  doors is unchanged.

### Outside the current proposal

- Dependent slots (`Fin sigs.size`), storage-kind indexing of `CheckedEvalPlan`, `BoolExprF`, and a
  `Semantics.Plan` rewrite: review 03 measured each as not paying now (items (e), (f), (h)).
- The front-end items filed under D4 (`Decl` as a record, merging `Stmt.assign`/`Stmt.scatter`, a
  typed binding stage) are separate and not examined here.
- Parked beside L1 (Rule 14): converging the five direct shape comparisons onto one signature
  accessor ([X3](#x3)). The runner dispatch the unified evidence makes possible is shared by
  `runDenseBlockOf` and `runDensePlanOf` through `runLocalStepOf` (dispatch only; the register's
  guard-first order keeps each runner's own prologue).
- Representations for [richer index domains and tensor networks](#extension-points-left-open). The
  design records only the constraints that keep them reachable.

### Staging and gates

These gates apply to the current proposal, not to future changes that deliberately extend the
meaning or capabilities of the IR.

| Step | Size | Gate |
|---|---|---|
| [L0: Raw vocabulary](#l0-separate-raw-vocabulary-from-interpretation) | S-M | **DONE 2026-12-23.** `full-build.sh` ALL GREEN, golden EMPTY, live manifests re-anchored; the import closure of `Eval/Plan/Graph` excludes `Plan.Carrier` and the dense/nonlinear implementation modules (a one-off measurement, not a new script) |
| [L1: Coproduct, shared local checker, read enumeration](#l1-share-local-step-validation) | M | **DONE 2026-12-24** ([as implemented](#l1-as-implemented); golden EMPTY after one marked recapture in commit 1). Acceptance as written: `full-build.sh` ALL GREEN, golden EMPTY, live manifests re-anchored (many target `Eval/Plan/*`), law mutants 11/11, hygiene baseline updated for removed comments; each commit passes the gates; one mutant per kind's read-enumeration arm, not on the shared traversal; the block nonlinear-provenance rule keeps its mutant; the first-failure-order fixtures are unchanged; the import closure of `Eval/Plan/Graph` stays at 5 `Eval` modules; last commit: a hand-built node listing `#[0, 0]` is refused, `#[0, 1]` is accepted, and a mutant removing the guard fails the fixture |
| [L2: `Located` errors](#l2-separate-error-causes-from-locations) | M | **DONE 2026-12-24** ([as implemented](#l2-as-implemented); golden EMPTY, no recapture). Acceptance as written: same gates; a fixture per `Loc` shape (26 pins with legal neighbours) and `papers/plan_ir_l2_mutations.json` (live) so a wrong path fails |
| [L3: `Diagram` (optional)](#l3-consider-a-shared-diagram-type) | S-M | **NOT NEEDED 2026-12-25** ([decision](#l3-decision-2026-12-25); revisit triggers listed there). If revisited: same gates as L1; only if its checker takes `LocalCheckEnv`; unblocked by [P1](#p1-compare-the-plan-shapes) |
| [L3b: Interface view](#l3b-derive-an-ordered-checked-interface) | S-M | same gates; a fixture per input/output ordering claim, with unchanged public results and full positional store |
| [L4: Semantics and categorical foundation](#l4-semantics-and-categorical-foundation) | see [routing options](#routing-and-br-options) for `Br` work | deferred until a formal result is wanted (owner, 2026-12-25). The wiring-validity statement and its soundness theorem for `checkStepGraph` need neither L3 nor L3b, only explicit per-node premises (both are checked facts since L1); an outputs or composition clause needs L3b. It does not depend on `Br` |

## Appendix A. Evidence from probes

These probes were run on 2026-12-20. They test where factoring the graph or deriving a categorical
view is justified. For the behavior-preserving [L1](#l1-share-local-step-validation) and
[L2](#l2-separate-error-causes-from-locations) changes, the oracle is the golden corpus
(`golden.sh check` must stay EMPTY over 3907) and the plan and JAX tests.

### P1. Compare the plan shapes

`RawEvalPlan` is `{tensorSigs, inputSlots, steps}`. `RawPlanBlock` is
`{contextShape, tensorSigs, inputs, steps, outputs}`. The three shared fields have the same types,
and both are checked by the same `checkStepGraph`. A block adds a `contextShape` and explicit
`outputs`; the outer plan has no outputs field (published names live in `PlanBindings`, outside the
IR).

**Caveat (post-reassessment):** the records coincide on those fields only. The checkers differ in
the context rule (outer: empty; block: equal to the block's `contextShape`), in the nonlinear source
rule (block only: a preceding `.assign` destination), and in error lifting (`StepCause.plan`
against `BlockCause.wiring`), as `checkPlanBlockCore` and `checkPlan` show.
[L3](#l3-consider-a-shared-diagram-type) is viable only with the shared local checker of
[L1](#l1-share-local-step-validation) and the caller-owned context and provenance rules.

### P2. Compare wiring guarantees

`WellFormed` (`Bridge/Realize.lean`) has four conjuncts.

| Conjunct | From a checked plan |
|---|---|
| `wellFormedDom`: every external slot is referenced, and ports reading one external agree on rank | Rank agreement: yes (each read's `sourceShape` is checked equal to its slot's signature). **Referencedness: no.** A plan may carry an input no step reads, and `Br` then fails `wellFormedDom`. |
| Each read wire's type equals the consuming step's input weave | Yes in kind (producer signature = consumer `sourceShape`), but as concrete extents, not `Br`'s symbolic `ArrayType`. |
| Every step has at least one output | Yes by construction: every step writes at least one slot. |
| Every read wire is in `poolAt i` (an external, or an earlier step's output) | **Yes for the availability half:** `checkStepGraph` checks each read against the snapshot of earlier writes, through the caller-supplied `sourceCheck`. It is *not* a single-assignment guarantee for a generic node; see [problem 2](#problems-to-solve). |

One structural gap: `Br` designates the last step's output as the codomain (`codObj`); the plan has
no designated output, only the bindings a caller publishes.

### P3. Test the shape projection

In a throwaway spike, `shape` was written for `assign`/`scatter`/`pointwise`/`axiswise` and compared
with `route` on the same `ScheduledProgram`. Compared per step: class, degree length, for every read
the rank, reindexing matrix and bias, the output ranks, and the wiring (which earlier step produces
each read, or external). Both sides use the same program and the plan's concrete input extents. (A
first run compared everything except output ranks and reported the scatter as equal. Adding output
ranks exposed the difference below, which is the known fidelity gap P-7 of the assessment.)

| Fixture | Plan steps | Route steps | Shapes | Wiring |
|---|---|---|---|---|
| matmul `C[i,k] := A[i,j]·B[j,k]` | 1 | 1 | equal | equal |
| chain (matmul then a contraction with `v`) | 2 | 2 | equal | equal |
| `relu(W·x)` (assign then pointwise) | 2 | 2 | equal | equal |
| `softmax` (assign then axiswise) | 2 | 2 | equal | equal |
| scatter `S[a+b] := A[a]·B[b]` | 1 | 1 | **differ: output rank** (`route` 0, plan 1); reads equal | equal |
| affine read `Y[i] := X[i+j]·W[j]` | 1 | 1 | equal | equal |
| two plain writers to one tensor (collector) | 3 | 3 | equal | equal |
| masked softmax `where s ≤ q` | 2 | 2 | equal | equal |
| bounded B5 group `S[2i] := A[i]; S[2i+1] := B[i]` | 3 | **route refuses** | n/a | n/a |
| tropical plus plain group on one tensor | 3 | **route refuses** | n/a | n/a |
| scan `G[j,0] := X[j]; G[k,l+1] := G[j,l]·W[j,k]` | 1 | 1 | **differ** | **differ** |

Findings:

1. **On the einsum fragment the two are the same structure, except for the scatter's output.**
   Seven of eight non-scan, non-B5 fixtures agree on every compared field, including the nonlinear
   producer/consumer split, the multi-writer collector, affine reads, and masked softmax. The
   eighth, the scatter, agrees on reads and wiring, but `route` publishes a rank-0 output (its
   output weave is fixed only on retained LHS axes, and an affine LHS retains none) where the plan's
   destination has rank 1. That is a fidelity gap in `route`, not in the plan, and it is the one
   place a `shape` theorem would have to say "plan, not route". At probe time the agreement
   elsewhere was by construction and enforced nowhere; `DSL.Pipeline.RoutePlanDifferentialTest` now
   pins it with the named exclusions. `Eval/` uses none of route's derivations
   (`inputReadFactors`, `stepDegAxesMulti`, `elaborateReindexings`; zero matches under
   `LeanNCD/Eval`), so the reindexing matrices are computed twice, independently, from the same
   schedule.
2. **Payload is invisible in `Br`.** The masked softmax's predicate is not a field of `BrBaseP`, so
   it cannot appear in the comparison (consistent with assessment P-7: `A + B` and `A · B` route
   equal). An algebra survives only as the op tag (`maxreduce`/`minreduce`/`contract`). So `Br` can
   express wiring and shape laws, never value-level facts; values stay with the `Semantics` tower.
3. **Route's fragment is narrower than the plan's.** Both multi-writer groups the plan runs are
   refused by `route` (`routeUnsupportedMultiWriter`, because the routed diagram has no
   shape-obligation check for them).
4. **A scan is a gluing, not a projection.** The plan scan has a base block (context `#[]`, one
   3-wide axis) and a step block (context `#[2]`, iteration `#[2,3,3]`) with positional axes and no
   UIDs. `route`'s scan step has one combined degree of three axes glued by UID across base and
   recurrence. Its read matrices differ from the step block's (`W`: `[[0,0,1],[1,0,0]]` in `route`,
   `[[0,0,1],[0,1,0]]` in the plan), because the two order the combined index space differently.
   The correspondence is recoverable (the state write maps tie base axes to state dimensions) but
   is real work.
5. **`Br` is size-polymorphic; the plan is specialized.** `route` sets every size to
   `SizeExpr.var <axis name>` and invents names for external reads (`A_0`); the plan holds concrete
   `Array Nat` shapes and no names. So `shape(plan)` is an instance of `route`'s output under a
   substitution of extents, and the faithful statement is "equal up to instantiation".
6. **The comparison discriminates.** The scan row fails for the expected reason, so the `==` is not
   vacuous. The spike used the existing `tlprog!` surface and `prepareEvalPlan`; its source (a
   scratch file of about 150 lines) is not kept.

<a id="reassessment-notes"></a>

### A.4 Reassessment notes and corrections

The post-refactor reassessment's
[backend IR section](lean_architecture_reassessment.md#5-the-backend-ir-what-to-keep-and-what-to-change),
[categorical reasoning section](lean_architecture_reassessment.md#6-categorical-reasoning-that-would-actually-strengthen-the-foundation),
and notes N3 and N4 were read against the first draft of this document. Each load-bearing claim was
re-measured before being adopted or rejected.

**Adopted.**

- N4 as **L0**: the raw vocabulary must sit upstream of the dense/nonlinear implementation modules
  (the import closure measured in [L0](#l0-separate-raw-vocabulary-from-interpretation)).
- One detailed read enumeration (`ReadSite`), not a flat `reads` list. The gain of L1 is a shared
  local-step check (`LocalCheckEnv`), not nesting. The block-only stronger nonlinear provenance
  rule stays with the block checker.
- `Diagram` is a design change, worthwhile only if its checker takes the shared local checker's
  environment.
- **L3b**, an ordered checked interface view. It fills the "no designated output" gap of P2 and one
  R3 decision.
- Section 6 of the reassessment as L4 content: the three claims, the non-laws, the proof ladder,
  explicit per-node premises for the wiring theorem (N3), and "no second feature-rich categorical
  IR".

**Corrected in the first draft.**

- "`checkStepGraph` is exactly single assignment" was wrong for a generic node. Executed witness: a
  `WiringNode` with `destinationSlots = #[0,0]` and one node was accepted; two nodes writing slot 0
  gave `duplicateDestination 0 0 1`. Production steps are safe, but the kernel does not state the
  premise.
- "A DAG is a free symmetric monoidal category" was wrong once sharing exists: sharing needs
  explicit copy/discard, and `Br` has a per-wire `copyW`/discard comonoid with deliberately no
  naturality (`Base/Br.lean`).
- P1's "records coincide" held on three fields only; the checkers differ in the context rule, the
  nonlinear source rule, and error lifting.
- The P2 table's availability row: yes, through a caller-supplied `sourceCheck`, not as a guarantee
  of the kernel.

**Corrected 2026-12-23.**

- "`BlockStep.sourceSlots` has no call site" (taken from review 03 and the accessor's docstring) was
  wrong: `soleConsumerMask` calls it. The docstring was corrected the same day, and L1 now derives
  `BlockStep.sourceSlots` from the detailed read enumeration rather than deleting it.

**Not considered.** Reassessment sections 1–4 and notes N1, N2, N5, and N6 were not read. If they
bear on the plan IR, this document does not reflect them.

<a id="routing-and-br-options"></a>

## Appendix B. Routing and `Br` options

The [shape projection probe](#p3-test-the-shape-projection) shows that `route` and the plan derive
wiring and per-step affine data independently, and that they agree on the tested einsum fragment.
`Br` adds symbolic sizes and names but loses all payload. Today `route` is code (442 lines in
`Lowering`, 870 in `RouteSpec`, 455 in `RouteFragments`) whose output feeds only the quarantined
`Realize`/`Agreement`/codec stack (`CategoricalSpec`, 22 modules). Nothing executable consumes it:
`compile = compileToScheduled >>= route`, and the evaluator uses the scheduled program because
`ThreadedComposed` "collapses scan bodies and can't be evaluated".

| Option | What it does | Size | Gains | Costs and risks |
|---|---|---|---|---|
| **R0** | Leave `route`/`Br` quarantined | 0 | Nothing to maintain beyond today | The two derivations can drift unseen; no formal link ever |
| **R1** Pin | Promote the probe to a permanent differential test: `shape(plan)` equals `route` on the existing differential corpus, over the einsum fragment; scans, B5 groups, and the scatter output rank are named exclusions | S | Drift between the two derivations becomes a test failure; `Br` becomes a *checked* view; nothing in the quarantine moves | A `shape` function (about 60 lines) lives in tests; gives no theorem |
| **R2** Share | One per-statement derivation of class, degree order, and read matrices, used by both `toBrBaseP` and the plan compiler; delete one of the two implementations | M | Agreement by construction; removes duplicated logic; the shared function is what a later theorem talks about | `RouteSpec`'s theorems are stated over `elaborateReindexings` and must be restated; touches the most guarded code (plan compile, golden gate) |
| **R3** Derive | `ThreadedComposed` becomes the image of the checked plan under `shape` (see [L4](#l4-semantics-and-categorical-foundation)); `route` is retired or kept only as a spec; `realize`/Prop 8 are restated over plans | L | One source of truth; wiring theorems about the real IR | Needs five decisions (below); re-proves the `WellFormed` conjunct proofs; `Br` loses size polymorphism unless `shape` takes the plan's extents as a substitution; un-quarantining `Realize` raises default build time (B6 measured the quarantine at 110.7 s cold default build) |
| R4 | Derive the plan from `Br` | not viable | None | `Br` has no payload ([P3 finding 2](#p3-test-the-shape-projection)) |

**Decisions R3 needs, which the cheaper options defer:**

1. *Size polymorphism.* `route` is one morphism for every input size; the plan is per
   `InputSignature`. If formal statements about the polymorphic form are wanted, `shape` must be
   parametrized by a substitution, and the theorem is "equal up to instantiation".
2. *Scans.* Keep `Br`'s scan an atomic generator and define the plan-to-`Br` map as a gluing of base
   and step axes (recoverable from the state write maps, [P3 finding 4](#p3-test-the-shape-projection)),
   or give `Br` a body. The first is bounded work; the second is the research item of review 07.
3. *B5 groups.* Extend `route` to admit them (the plan already does), or state that `Br` covers the
   `route` fragment only.
4. *The scatter output rank.* `route`'s rank-0 output for an affine-LHS write is a defect for any
   theorem. Fix it in `route` (small, but it changes `Br` for scatter programs and so the
   route-fragment corpus), or exclude scatter.
5. *Codomain and unreferenced inputs.* `Br` needs a designated output and referenced inputs
   ([P2](#p2-compare-wiring-guarantees)); the raw graph guarantees neither. A projection must choose
   (last step, or the caller's published bindings) and drop unread inputs.

**R1 implemented.** `test/DSL/Pipeline/RoutePlanDifferentialTest.lean`, in the nondefault
`CategoricalSpecTests`, reuses all 11 fixtures: seven full structural equalities, the exact scatter
output-rank divergence, two route-refused/plan-accepted groups, and scan non-projection. Both a plan
read-bias mutation and a route coefficient mutation fail its guards; restored controls pass. It
compares no extents and makes no theorem claim.

**Recommendation after R1.** Choose between R2 and R3 from what R1's corpus run shows. If the corpus
exposes drift or only a handful of exclusions, R2 is the cheap route to a theorem. R3 is justified
only by a concrete need for formal statements about wiring or composition of models, since values
are never in `Br`. Not examined: how `Br` relates to the Python `BroadcastedCategory` morphisms,
which is where "models as morphisms in a category" lives today and may be the real argument for or
against R3.

<a id="worked-examples"></a>

## Appendix C. Worked examples

Each example gives a Tensor Logic program, mostly in proposed notation, and draws out what it
requires of the IR. The **Constraints** line names the [constraints](#constraints-from-future-uses)
the example supports. The index-domain examples come first, matching the
[priority of goal 4 over goal 5](#longer-term-goals). Within each part, examples with domains fixed
at preparation come before those with domains derived at runtime.

The index-domain examples use the `shape`/`pos` notation of the
[generalized tensor proposal](../../papers/generalized_tensors.md#72-container-schema-declarations-shape-pos),
extended with a binder `b : Batch` so that a later axis `Tok(b)` can refer to the current batch
entry. A tensor whose legal coordinates form a fixed type, rectangular or not, is **Naperian**: it
can be represented as a function from that coordinate type to scalars.

<a id="index-domain-examples"></a>

### Part 1. Index domains

<a id="ragged-attention"></a>

#### C.1 Ragged batched attention

**Example: attend within each sequence.** Take a batch of sequences whose lengths are `[2, 4, 0]`,
known at plan preparation as shape metadata `lengths`. Use the same sequence positions for queries
and keys. `nScore` and `nValue` are fixed feature extents:

```text
container Batch = List[3]
container ScoreFeature = List[nScore]
container ValueFeature = List[nValue]

container Tok where
  shape := Batch
  pos(b) := { t | 0 <= t < lengths[b] }

tensor Q(b : Batch, Tok(b), ScoreFeature)
tensor K(b : Batch, Tok(b), ScoreFeature)
tensor V(b : Batch, Tok(b), ValueFeature)
tensor P(b : Batch, Tok(b), Tok(b))
tensor Y(b : Batch, Tok(b), ValueFeature)
```

In `P`, the two `Tok(b)` axes are independent choices from the same sequence: `q` and `k` both
depend on `b`, but need not equal each other. The assignments use existing Tensor Logic notation; it
is the declarations that supply the dependent domains:

```text
P[b, q, k.] := softmax(Q[b, q, d] · K[b, k, d])
Y[b, q, v]  := P[b, q, k] · V[b, k, v]
```

For each batch entry `b`, the first assignment contracts the feature index `d` and normalizes each
existing query row over the keys of that sequence (`k.` marks the softmax axis). The second sums
over those same keys. Both `q` and `k` range over `0 ≤ t < lengths[b]`; `d` and `v` have fixed
feature extents. The attention blocks are $2 \times 2$, $4 \times 4$, and $0 \times 0$. The empty
sequence has **no query rows**, so no softmax is evaluated for it.

For fixed lengths $L$, `P` is Naperian over one fixed coordinate type:

$$
I_L = \{(b,q,k) \mid 0 \le b < 3,\; 0 \le q < L(b),\; 0 \le k < L(b)\}.
$$

This type has $4 + 16 + 0 = 20$ positions, with no padding. Flattening it to a 20-element index
preserves lookup but hides the key positions belonging to each query. The checked plan needs the
dependent structure to interpret `k.` as normalization over the keys for the current `(b, q)`. If
lengths vary at runtime, each choice of lengths determines its own coordinate type; there is no one
fixed coordinate type for the whole family.

**Implications.**

1. **Keep the dependency in the checked domain.** The range of `q` and `k` is determined by the
   retained index `b`, not by one global token extent. Preparation can check that `Q`, `K`, and `V`
   agree on the sequence domains this self-attention requires.
2. **Distinguish absent coordinates from masked ones.** An out-of-domain token is not an existing
   token with a masked score. A causal mask would further restrict which existing keys a query can
   attend to; it would not define the sequence's extent.
3. **Keep padding in the lowering, not the meaning.** A Lean reference can traverse the actual rows
   and keys. A JAX lowering could use padded buffers, provided padding does not affect valid reads or
   normalization and only the logical output rows are published. The backend must not expose a
   spurious empty-softmax failure for a nonexistent row.
4. **Compare the logical outputs across backends.** Check both nonempty sequences against
   independent attention on their own domains, and require zero output rows for the empty sequence.
   This tests that a rectangular lowering respects the ragged semantics, not just that it returns a
   buffer of the expected padded shape. Runtime-dependent lengths and causal masking are separate
   extensions.

**Constraints:** [X4](#x4) (prepared-time dependent domain), [X5](#x5) (`lengths` is a static
parameter), [X6](#x6) (domain, empty fibers).

<a id="graph-message-passing"></a>

#### C.2 Graph message passing

**Example: gather and sum incoming messages.** Fix a graph at plan preparation. For each vertex
`v`, `adj[v]` lists the source vertices of its incoming edges in slot order. The generalized tensor
proposal's [neighbourhood gather](../../papers/generalized_tensors.md#91-gather-over-neighborhood)
uses `Neighborhood[Node]` for those local slots and `nbr(v, p)` for the source vertex of slot `p`.
Below, `Nbr` spells out that domain; `deg(v)` is the length of `adj[v]`, and the separate map
`nbr(v, p) = adj[v][p]` must return a valid vertex for every legal slot. One weighted
sum-aggregation layer:

```text
container Node = List[numNodes]
container Feature = List[numFeatures]

container Nbr where
  shape := Node
  pos(v) := { p | 0 <= p < deg(v) }

tensor X(Node, Feature)
tensor W(v : Node, Nbr(v))
tensor M(v : Node, Nbr(v), Feature)
tensor Y(Node, Feature)

M[v, p, f] := W[v, p] · X[nbr(v, p), f]
Y[v, f]    := M[v, p, f]
```

The declarations and the `nbr` gather are proposed notation. `M` is Naperian for this fixed graph:
its coordinates are triples `(v, p, f)` with `p` in `pos(v)`. The reduction in `Y` sums over that
fiber. A vertex with no incoming edges still has an output row but no message positions; its row is
zero under sum aggregation.

**Implications.**

1. **Keep the position domain separate from the gather map.** Neighbourhood sizes determine which
   `(v, p)` positions exist, not which source vertex each position reads. Graphs with incoming lists
   `[[], [0], [0, 1]]` and `[[], [2], [0, 1]]` have the same message domain. With unit weights and
   one feature `[2, 3, 5]`, they must produce `[0, 2, 5]` and `[0, 5, 5]` respectively.
2. **Check gathers against their declared domains.** `nbr` must be defined on every legal slot and
   land in `Node`. It need not be affine or injective: distinct message slots can read the same
   source. An invalid endpoint is rejected, not turned into a padded read.
3. **Specify the fiber reduction.** The operation reduces `p` for each `(v, f)`, uses zero for an
   empty fiber, and uses the declared slot order where machine fold order is observable. Unlike the
   empty sequence in ragged attention, a vertex with no incoming edges still has a result, because
   `Y` is indexed by vertices, not by edge slots.
4. **Leave graph storage and intermediates to lowering.** A backend can use an adjacency table or
   compressed sparse rows, and can fuse the gather, weighting, and reduction without materializing
   `M`, provided it preserves the checked computation. Learned or runtime-varying topology is
   outside this fixed-graph example.

**Constraints:** [X4](#x4), [X5](#x5) (`adj` is a static parameter), [X6](#x6) (empty fiber,
declared fold order).

<a id="token-pruning"></a>

#### C.3 Input-dependent token pruning

**Example: keep selected patches before self-attention.** A vision transformer can score its patch
tokens, keep only the patches whose scores exceed a threshold, and run attention on the survivors.
Token `0` is the class token and is always kept. The input token count and the output class count
are fixed at preparation, but the number of retained tokens and their original positions depend on
the input. This example uses a single attention head, with the packed features as queries, keys, and
values. The `extent` and `index table` declarations, `prune`, and the runtime specialization of
`Kept` are proposed extensions:

```text
container Token = List[numTokens]
container Feature = List[numFeatures]
container Class = List[numClasses]

extent Count : Nat
container Kept where
  shape := Nat
  pos(n) := { p | 0 <= p < n }

index table OrigAt(Kept[Count]) : Token

tensor X(Token, Feature)
tensor ScoreWeight(Feature)
tensor Position(Token, Feature)
tensor Head(Class, Feature)
tensor Score(Token)
tensor Packed(Kept[Count], Feature)
tensor P(Kept[Count], Kept[Count])
tensor H(Kept[Count], Feature)
tensor Logits(Class)

Score[t] := ScoreWeight[d] · X[t, d]
(Count, OrigAt) := prune(Score; threshold = tau, alwaysKeep = 0)
Packed[p, d] := X[OrigAt[p], d] + Position[OrigAt[p], d]
P[p, s.] := softmax(Packed[p, d] · Packed[s, d])
H[p, d] := P[p, s] · Packed[s, d]
Logits[c] := Head[c, d] · H[0, d]
```

`prune` keeps token `0` and the patches with `Score[t] > tau`, in ascending original token order.
Thus `OrigAt[0] = 0` and `1 ≤ Count ≤ numTokens`. For example, survivors `[0, 3, 7]` occupy packed
positions `[0, 1, 2]`, but their position embeddings still come from original positions `0`, `3`,
and `7`. A different input of the same shape can retain only `[0, 7]`: attention then runs over two
tokens rather than three, while `Logits` keeps the same domain.

**Implications.**

1. **Represent a runtime domain and its index map together.** The pruning result must establish
   that `OrigAt` is total on `Kept[Count]`, in bounds, and strictly increasing, with the class token
   first. The plan must not be able to combine a count from one pruning result with the index map
   from another.
2. **Preserve original positions after compaction.** The packed index determines the attention
   domain, not the token's original position. Inputs retaining `[0, 3, 7]` and `[0, 2, 7]` have the
   same packed extent but must gather different position embeddings. Checking extents alone cannot
   detect a lowering that uses packed indices for those lookups.
3. **Carry a bound without fixing the logical extent.** The number of live positions changes, but
   `numTokens` still bounds it. A backend can use bounded buffers or specialization buckets, provided
   dropped tokens do not enter the logical softmax or change the class result.
4. **Test both the variable domain and the fixed result interface.** Run the same prepared plan on
   inputs that retain different sets at the same count and on inputs that change the count. Compare
   the class logits with attention on the explicitly gathered subsequences, using their original
   positions. Include the class-token-only case: it has one valid attention row, not an empty
   softmax.

**Constraints:** [X1](#x1) (`prune` writes two results), [X4](#x4) (runtime extent), [X5](#x5)
(count and map form one port group).

<a id="mixture-of-experts"></a>

#### C.4 Sparse mixture-of-experts

**Example: route each token to two experts.** Fix the number of tokens, at least two experts, and
the feature extents at plan preparation. Each token selects two distinct experts from its router
scores. The token and choice axes are fixed, but the number of tokens assigned to each expert is
known only after routing. There is no capacity limit or dropped token, and each expert is a linear
map. The `index table` declarations, `routeTop2`, and the dependence on its runtime output `Load`
are proposed extensions:

```text
container Token = List[numTokens]
container Expert = List[numExperts]
container Choice = List[2]
container InFeature = List[numIn]
container OutFeature = List[numOut]

index table Load(Expert) : Nat
index table ExpertOf(Token, Choice) : Expert

container Slots where
  shape := Expert
  pos(e) := { p | 0 <= p < Load[e] }

index table SlotOf(t : Token, k : Choice) : Slots(ExpertOf[t, k])
index table TokenAt(e : Expert, Slots(e)) : Token

tensor X(Token, InFeature)
tensor Router(Expert, InFeature)
tensor Weight(Expert, OutFeature, InFeature)
tensor Scores(Token, Expert)
tensor Selected(Token, Choice)
tensor Gate(Token, Choice)
tensor Packed(e : Expert, Slots(e), InFeature)
tensor ExpertResult(e : Expert, Slots(e), OutFeature)
tensor Y(Token, OutFeature)

Scores[t, e] := Router[e, d] · X[t, d]
(Selected, ExpertOf, Load, SlotOf, TokenAt) := routeTop2(Scores)
Gate[t, k.] := softmax(Selected[t, k])
Packed[e, p, d] := X[TokenAt[e, p], d]
ExpertResult[e, p, f] := Weight[e, f, d] · Packed[e, p, d]
Y[t, f] := Gate[t, k] · ExpertResult[ExpertOf[t, k], SlotOf[t, k], f]
```

For finite scores, `routeTop2` returns the selected scores and expert IDs in descending score order,
breaking ties by lower expert ID. Within each expert it assigns packed slots in lexicographic
`(t, k)` order. `Load[e]` counts those slots, and `TokenAt` maps each packed slot back to its source
token. The gather that forms `Packed` uses that reverse lookup; the final assignment uses the
forward lookup and sums over the two choices.

For example, with three experts, two tokens choosing `(0, 1)` and `(0, 2)` give loads `[2, 1, 1]`.
If the second token instead chooses `(0, 1)`, the loads become `[2, 2, 0]`. Both runs have the same
input and output domains, but in the second run expert 2 has no packed positions.

**Implications.**

1. **Distinguish prepared domains from runtime-derived domains.** Each concrete routing result gives
   `Packed` and `ExpertResult` fixed, Naperian coordinate types. Across runs those types form a
   family indexed by `Load`. Unlike [fixed-topology message passing](#graph-message-passing), a
   single checked plan must describe how to construct that domain during execution.
2. **Check the routing outputs together.** Each `(t, k)` must map to a distinct valid `(e, p)`,
   every packed slot must be assigned, and the reverse lookup must satisfy `TokenAt[e, p] = t` at
   that slot. Checking the arrays' shapes separately does not establish that dispatch and
   recombination use the same routing.
3. **Keep routing policy in the semantics.** Tie-breaking, and normalizing the selected scores
   rather than all scores, are part of the operation. A limit on expert capacity would also need a
   defined overflow policy; it cannot be introduced as a storage optimization.
4. **Preserve fixed external ports without freezing the internal layout.** A backend can pack the
   slots or use padded buffers, provided it honours the logical domain and gathers. One test runs
   the same checked plan on the two routing patterns above and compares each result with
   independent per-token execution of its selected experts, including the case where one expert
   receives no tokens.

**Constraints:** [X1](#x1) (five results), [X4](#x4) (a family of domains indexed by `Load`),
[X5](#x5) (routing outputs form one port group).

<a id="sparse-voxel"></a>

#### C.5 Sparse voxel skip connection

**Example: add encoder and decoder features on the union of active voxels.** In a sparse 3D
segmentation U-Net, suppose the encoder skip tensor and the upsampled decoder tensor are on the same
voxel grid and use the same feature channels, but their active voxels differ. The encoder might store
rows for voxel IDs `[1, 4, 9]` and the decoder for `[1, 6, 9]`. Both buffers have three rows, but
adding them row by row would wrongly combine voxel `4` with voxel `6`.

Here the model chooses the **union** of active voxels and explicitly treats a missing branch
contribution as zero. The runtime extents, `index table`, `alignUnion`, and `readOrZero` are
proposed notation:

```text
container Voxel = List[numVoxels]
container Feature = List[numFeatures]
container Packed where
  shape := Nat
  pos(n) := { p | 0 <= p < n }

extent nSkip, nDecoded, nUnion : Nat
index table SkipId(Packed[nSkip]) : Voxel
index table DecodedId(Packed[nDecoded]) : Voxel
index table UnionId(Packed[nUnion]) : Voxel
index table SkipSlot(Packed[nUnion]) : Option[Packed[nSkip]]
index table DecodedSlot(Packed[nUnion]) : Option[Packed[nDecoded]]

tensor Skip(Packed[nSkip], Feature)
tensor Decoded(Packed[nDecoded], Feature)
tensor Y(Packed[nUnion], Feature)

(nUnion, UnionId, SkipSlot, DecodedSlot) := alignUnion(SkipId, DecodedId)
Y[u, f] := readOrZero(Skip, SkipSlot[u], f) + readOrZero(Decoded, DecodedSlot[u], f)
```

The input ID tables are sorted and duplicate-free. `alignUnion` returns their sorted union, plus an
optional packed slot in each branch for each output voxel. `readOrZero` reads a present slot and
returns zero for an absent slot **without reading the branch at all**. With one feature, skip values
`[10, 40, 90]` and decoder values `[1, 6, 9]` produce `[11, 40, 6, 99]` at union IDs `[1, 4, 6, 9]`.
The ID table stays associated with `Y`, so later operations know which voxel each row represents.

**Implications.**

1. **Check domain alignment, not just extents.** Pointwise addition without alignment is valid only
   when both sides agree on the voxel ID at every corresponding position. Unlike
   [token pruning](#token-pruning), this is a join between independently formed domains, so a shared
   original grid does not establish that their packed rows correspond.
2. **Check the joined domain and both lookups together.** Each output ID appears exactly once, each
   appears in at least one branch, and every present lookup lands on the same ID in its branch. The
   output signature keeps the runtime domain together with its voxel map; the row count alone loses
   the correspondence.
3. **Treat join and fill policies as semantics.** Requiring equal domains, intersecting them, and
   taking their union produce different results or admit different inputs. Zero fill is the chosen
   rule for this additive merge, not a default for absent data. A backend must not implement it by
   evaluating an invalid gather and multiplying by zero.
4. **Leave the representation to the backend and test all membership cases.** A lowering can merge
   sorted ID lists or use a dense grid with validity metadata, provided it returns the same logical
   IDs and values. The test includes voxels present in both branches, in only the skip branch, and
   in only the decoder branch; the example above covers all three.

**Constraints:** [X1](#x1), [X4](#x4), [X5](#x5) (domain plus its voxel map), [X6](#x6) (absent
reads are not evaluated).

<a id="tensor-network-examples"></a>

### Part 2. Tensor networks

These examples cover typed composition, shared-coordinate computation, deliberate approximation,
sector-dependent index domains, and changes of fusion basis.

<a id="typed-composition"></a>

#### C.6 Typed matrix composition

**Example: compose with an adjoint.** Let $A : V \to W$ and $B : U \to W$ be linear maps between
complex inner-product spaces with orthonormal bases. Propose an explicit tensor operation `adj(A)`
for $A^\dagger : W \to V$. Using it directly in a Tensor Logic assignment, the contraction
$A^\dagger B : U \to V$ reads:

```text
Y[v, u] := adj(A)[v, w] · B[w, u]
```

| Index | Indexes basis vectors of | Role |
|---|---|---|
| `w` | $W$ | Output of $B$ and input of $A^\dagger$; summed over. |
| `v` | $V$ | Output of $A^\dagger$ and of $Y$; retained. |
| `u` | $U$ | Input of $B$ and of $Y$; retained. |

In these coordinates, `adj(A)[v, w]` is the complex conjugate of `A[w, v]`. The adjoint notation is
illustrative, not supported DSL syntax; the current evaluator does not support complex values.

If $B$ instead lands in a distinct space $W'$ of the same dimension, the coordinate expression still
has matching extents, but it no longer describes the stated composition. Typed composition should
reject it unless an explicit map $W' \to W$ is supplied. This gives a positive example and an
otherwise identical negative example for the checker.

**Implications.**

1. **Distinguish graph ports from tensor legs.** A graph port is one input or output position on a
   plan's or operation's interface. It carries a whole tensor, has a tensor signature, and refers to
   the slot holding that tensor. If `A` is supplied to the plan, one graph input port carries the
   entire matrix `A`. That matrix has two tensor legs, the codomain leg `w` in $W$ and the domain
   leg `v` in $V$; neither leg is a separate graph port. The
   [ordered checked interface](#l3b-derive-an-ordered-checked-interface) describes ports; the
   signature at each port can describe its tensor's ordered legs.
2. **Check typed pairings before lowering.** For matrix composition, check the space and the
   input/output roles of the connected legs, not just their lengths. A repeated index tells the
   compiler where to connect; it does not establish that the connection is legal.
3. **Represent the adjoint as an explicit IR operation.** For a typed map $A : V \to W$ with the
   applicable inner products, `adj` produces a map $W \to V$. In orthonormal coordinates it
   conjugates and transposes the matrix. A backend can fuse it into the contraction, but neither a
   permutation nor a repeated index implies conjugation.
4. **Preserve the pairing, not the source spelling.** The checked plan needs enough information to
   interpret the operation unambiguously. It can still use positional indexing, and a backend need
   not carry the source index names or the checking metadata at runtime.

**Constraints:** [X3](#x3) (legs belong to the signature), and the carrier separation of
[L0](#l0-separate-raw-vocabulary-from-interpretation).

<a id="shared-indices"></a>

#### C.7 Shared indices and coupling tensors

**Example: share a coordinate or specify a coupling.** The typed-composition rule must not replace
the existing rule for shared coordinates. With the same three factors, keeping `a` on the left
selects a common coordinate, while leaving it off sums over that coordinate:

```text
T[a, i, j, k] := A[a, i] · B[a, j] · C[a, k]
S[i, j, k]    := A[a, i] · B[a, j] · C[a, k]
```

The summed form appears in [CP tensor decomposition](https://doi.org/10.1137/07070111X), where `a`
picks a rank-one component. It also arises when eliminating a discrete variable shared by three
factors in a partition function. In a tensor network with pairwise edges, a
[COPY tensor](https://arxiv.org/abs/1012.0531) can enforce equality of the three coordinates; an
implementation need not materialize that tensor. If the three legs instead denote outputs in an
abstract vector space, their space and extents alone do not supply this three-way form: the COPY
tensor here is tied to the chosen coordinate basis.

A symmetry coupling is different. A [Wigner $3j$ symbol](https://dlmf.nist.gov/34.2), for example,
supplies coefficients for combining three angular-momentum legs. Write the coupling explicitly:

```text
Z[i, j, k] := G[a, b, c] · A[a, i] · B[b, j] · C[c, k]
```

Here `a`, `b`, and `c` can have different extents. `G` determines which triples contribute and with
what coefficients; it does not impose equality of indices.

**Implications.**

1. **Represent a shared coordinate once.** The three reads of `a` in `S` use the same iteration
   coordinate, and the term sums over it once. The existing positional term representation can
   express this without adding a three-way wire.
2. **Distinguish sharing from reduction.** `T` retains `a`; `S` reduces it. The checked term records
   output and reduction positions explicitly, rather than inferring them from how many times a label
   appears. (`TermPlan` already does: `outputPos` and `reductionPos` are fields.)
3. **Keep coordinate copying distinct from typed pairing.** A tensor-network interpretation can use
   a COPY tensor for the chosen coordinate basis, but this is not a canonical pairing on an arbitrary
   vector space. A backend need not allocate the COPY tensor to execute the term.
4. **Represent general coupling as tensor payload.** In `Z`, each of `a`, `b`, and `c` connects a
   leg of one factor to a leg of `G`. The coupling rule is the value of `G`, not a special rule for
   repeated labels or equal extents.

**Constraints:** [X3](#x3). This example mainly confirms that the current term representation is
adequate for shared coordinates.

<a id="factorization"></a>

#### C.8 Factorization and approximate contraction

**Example: contract two sites, then truncate the bond.** Contract two neighbouring tensors over their
shared bond `b`. The result `Theta` has external legs `(l, s, t, r)` and no `b` leg:

```text
Theta[l, s, t, r] := A[l, s, b] · B[b, t, r]
```

Group `(l, s)` as matrix rows and `(t, r)` as columns, then take a truncated SVD keeping the largest
`k` singular values, with `k` no larger than either grouped dimension. The split returns two tensors
connected by a new bond `q` of extent `k`; here the retained singular values go into `R`. The split
notation is illustrative, not existing DSL syntax:

```text
(L, R) := splitSVD(Theta; left = (l, s), right = (t, r), rank = k)
```

The factors approximate `Theta` through this contraction:

```text
ThetaApprox[l, s, t, r] := L[l, s, q] · R[q, t, r]
```

This last line defines what the factors represent; it is not a requirement to allocate
`ThetaApprox`. An algorithm can pass `L` and `R` to later network operations without reconstructing
the tensor.

**Implications.**

1. **Distinguish factored representation from materialization.** A logical tensor may be
   represented by a network with internal bonds and ordered external legs. Producing the factors
   and requesting a dense reconstruction should be distinguishable. Naming the intermediate `Theta`
   does not by itself settle whether a backend materializes it.
2. **Make the split and its outputs explicit.** The operation specifies the ordered leg groups, the
   retained bond extent, and the ordered result ports and their signatures. This tests the
   [checked interface](#l3b-derive-an-ordered-checked-interface) at the operation level: one
   operation returns two whole tensors. A fixed extent keeps both signatures static; a
   tolerance-selected rank depends on the input values and is a separate design problem.
3. **Make truncation explicit rather than hiding it in a contraction schedule.** Changing the
   schedule of an exact contraction can change cost and machine rounding. Truncating changes the
   mathematical result, and moving the truncation to a different intermediate can change the
   algorithm. Rescheduling must respect that boundary.
4. **Compare reconstructions and error guarantees, not factor entries.** Phases and choices of basis
   in degenerate singular subspaces can make valid factors differ. Even the reconstruction need not
   be unique if the cutoff splits a degenerate subspace. For an exact truncated SVD, the squared
   local Frobenius reconstruction error is the sum of the squares of the discarded singular values.
   A machine implementation needs a stated numerical tolerance, and a local reconstruction error is
   not automatically an error bound for the whole network.

**Constraints:** [X1](#x1) (two results), [X6](#x6) (agreement by contract, a relation).

<a id="block-sparse"></a>

#### C.9 Charge-preserving block-sparse contraction

**Example: compose within each charge sector.** Suppose the input, intermediate, and output spaces
decompose into charge sectors indexed by `q`. The maps preserve charge: in sector $q$,
$B_q : U_q \to W_q$ and $A_q : W_q \to V_q$, and blocks between different sectors are zero. A
proposed Tensor Logic spelling declares the graded spaces and maps but leaves the contraction in the
existing assignment notation:

```text
graded space U : U1 { 0 => 1, 1 => 2 }
graded space W : U1 { 0 => 2, 1 => 3 }
graded space V : U1 { 0 => 2, 1 => 1 }

tensor map B : U -> W
tensor map A : W -> V
tensor map Y : U -> V

Y[v, u] := A[v, w] · B[w, u]
```

In these declarations, `0 => 2` gives charge 0 dimension 2, and a `tensor map` between graded spaces
preserves total charge. Indexed reads list codomain legs before domain legs. Each map has one leg on
each side, so preserving total charge means using the same `q` on both sides (the
[next example](#coupled-sectors) shows how `U1` combines charges across two legs). Writing out the
block structure:

```text
Y[q, v, u] := A[q, v, w] · B[q, w, u]
```

| Index | Domain | Role |
|---|---|---|
| `q` | Allowed charge sectors | Retained; selects the block. |
| `v` | Basis of $V_q$ | Retained; output coordinate within the block. |
| `u` | Basis of $U_q$ | Retained; input coordinate within the block. |
| `w` | Basis of $W_q$ | Summed over within the selected block. |

Since $\dim W_0 = 2$ and $\dim W_1 = 3$, the first block contracts over two coordinates and the
second over three. No single rectangular extent for `w` describes both. The current DSL does not
express these sector-dependent domains.

**Implications.**

1. **Separate sector rules from index extents.** Charge preservation says which blocks can exist;
   the dimension of each sector says which coordinates exist inside a block. Neither follows from a
   rectangular shape or from a flat total dimension.
2. **Make dependent iteration explicit.** For each retained `q`, iterate the output over the bases of
   $V_q$ and $U_q$, and reduce over the basis of $W_q$. A coordinate outside a sector's extent is not
   part of that reduction; it is not an implicit padded read.
3. **Check compatibility sector by sector.** The output leg of $B$ and the input leg of $A$ must
   match as sector-indexed spaces, not just have the same total dimension. Sector dimensions
   `(2, 3)` and `(3, 2)` have the same total but do not match.
4. **Keep logical block structure separate from storage.** An off-diagonal block is zero by
   symmetry; allocating zeros for it or padding a small block is a representation choice. A backend
   can contract only the allowed blocks or use a dense representation, subject to the same
   [semantic contract](#l4-semantics-and-categorical-foundation).

**Constraints:** [X3](#x3) (sector dimensions in the signature), [X4](#x4) (a domain dependent on
`q`), [X6](#x6).

<a id="coupled-sectors"></a>

#### C.10 Contraction with coupled sectors

**Example: sum over ways to make the same total charge.** Now let $B : D \to X \otimes Y$ and
$A : X \otimes Y \to Z$. The maps still preserve total charge, but several pairs of sectors on $X$
and $Y$ can combine to the same total charge. In
[TensorKit's notation](https://quantumkithub.github.io/TensorKit.jl/latest/man/contractions/), the
spaces of the `TensorMap` objects carry that structure; the semicolon separates the result's
codomain and domain legs:

```julia
@tensor C[(z,); (d,)] := A[z, x, y] * B[x, y, d]
```

An analogous Tensor Logic program would define the `U1` charge rule once and name that symmetry in
the graded declarations (proposed syntax):

```text
symmetry U1
  charges : Int
  combine(r, s) := r + s

graded space X : U1 { 0 => 2, 1 => 3 }
graded space Y : U1 { 0 => 1, 1 => 2 }
graded space D : U1 { 1 => 2 }
graded space Z : U1 { 1 => 1 }

tensor map B : D -> X ⊗ Y
tensor map A : X ⊗ Y -> Z
tensor map C : D -> Z

C[z, d] := A[z, x, y] · B[x, y, d]
```

Here `x` and `y` connect whole graded legs. The symmetry declaration gives the product sector the
charge `combine(r, s)`, and charge preservation in `A` and `B` requires it to match the external
charge `q`. So the checked reduction has an explicit sector restriction, `r + s = q`:

```text
C[q, z, d] := A[q, z, r, x, s, y] · B[r, x, s, y, q, d]
  admissible sectors: r + s = q
```

The second line describes the derived iteration domain; it is not proposed assignment syntax. For
each admissible pair, `x` ranges over the basis of $X_r$ and `y` over the basis of $Y_s$. The only
external charge here is 1: the pair `(0, 1)` contributes $2 \times 2 = 4$ coordinates, and `(1, 0)`
contributes $3 \times 1 = 3$. The bare block-level assignment in today's Tensor Logic would instead
sum over the rectangular product of `r, x, s, y`.

**Implications.**

1. **Keep the fusion rule with the symmetry.** `U1` supplies charge addition; the tensor map
   declares charge preservation. The user should not have to repeat `r + s = q` at each contraction.
2. **Distinguish wiring from the iteration domain.** The assignment identifies which legs connect.
   The checked plan needs to record or derive the admissible sector tuples and the coordinate ranges
   within each tuple, not just which indices to reduce.
3. **Distinguish domain restriction from a mask.** A mask on padded rectangular arrays can multiply
   forbidden terms by zero, but it does not change the domain or guarantee that those terms are not
   evaluated. A lowering can enumerate only the admissible blocks when that preserves the specified
   semantics.
4. **Do not assume all fusion is charge addition.** With other symmetries, a pair of sectors can
   fuse to several total sectors, or reach one total sector through several independent channels. A
   rule like `multiplicity(r, s; q)` could count the channels for a triple: zero forbids it, one
   allows one channel, higher counts allow several. The count alone does not choose a fusion basis
   or specify coefficients for changing it.
   [TensorKit's fusion trees](https://quantumkithub.github.io/TensorKit.jl/latest/man/fusiontrees/)
   account for that structure; this example does not require the IR to choose a representation for
   it yet.

**Constraints:** [X4](#x4), [X6](#x6) (a domain of admissible tuples, not a mask).

<a id="recoupling"></a>

#### C.11 Non-abelian recoupling

**Example: change the coupling basis of three spins.** Take three spin-$\tfrac12$ legs and fix their
total spin at $\tfrac12$. Coupling the first two legs first gives a basis labelled by their
intermediate spin `f`, which can be 0 or 1. Coupling the last two first gives another basis labelled
by their intermediate spin `e`, also 0 or 1. The external legs and total spin are unchanged, but
`f = 0` and `e = 0` describe different couplings. These are two bases of the same two-dimensional
space of fusion channels, not a reordering of two coordinate labels.

With the external legs and total spin fixed, let `X` be the coefficient vector in the first basis
and `F` the $2 \times 2$ recoupling matrix that converts it to the second. The coordinate computation
uses ordinary Tensor Logic notation:

```text
Y[e] := F[e, f] · X[f]
```

In the full tensor, the unchanged legs are spectators to this basis change. The assignment can apply
a supplied matrix; today's DSL does not identify fusion bases or derive `F`. TensorKit describes such
basis changes using
[fusion trees](https://quantumkithub.github.io/TensorKit.jl/latest/man/fusiontrees/).

**Implications.**

1. **Distinguish a logical space from its coordinate basis.** The two channel axes describe the same
   coupled space in different coordinates. Equal dimensions, sector labels, and channel counts do not
   justify matching those coordinates directly.
2. **Make basis conversions explicit in the checked computation.** If the source and consumer use
   different coupling bases, the plan must record the conversion or reject the connection. Whether
   the user writes the conversion or the checker inserts it under a declared rule is a separate
   surface-language decision.
3. **Carry coefficients, not just admissibility.** Knowing that both channels are allowed does not
   determine `F`. Recoupling mixes coordinates; it is not a mask, reshape, or permutation. The plan
   needs the coefficient tensor, or enough symmetry and basis information to derive it.
4. **Separate mathematical equivalence from numerical execution.** Recoupling preserves the abstract
   tensor while changing its coordinate values. The
   [semantic contract](#l4-semantics-and-categorical-foundation) compares the two after conversion to
   a common basis, rather than requiring matching coefficient arrays or bit-identical results across
   execution paths.

**Constraints:** [X3](#x3) (the basis belongs to the signature), [X6](#x6) (equivalence after
conversion).

<a id="naperian-symmetry"></a>

#### C.12 Naperian index domains for symmetry

This section connects the two parts. The generalized tensor proposal's `shape` and `pos` describe
which coordinates exist. For fixed sector dimensions and a chosen basis, a tensor's stored
coefficients are Naperian over a fixed type of legal coordinates. As in
[ragged attention](#ragged-attention), those coordinates need not form a rectangular product. Unlike
ragged attention, symmetry also determines how sectors combine and how their coordinates transform.

In the [charge-preserving example](#block-sparse), `W.pos(q)` can return the basis positions of
$W_q$: the same `q` selects the block on both sides of the contraction, and `w` ranges only over
`W.pos(q)`. In the [coupled-sector example](#coupled-sectors), each total charge `q` instead has a
fiber containing every admissible pair of sectors and their coordinates. Schematically:

```text
container ProductSector[X, Y] where
  shape := TotalCharge
  pos(q) := { (r, x, s, y) |
    r in sectors(X), s in sectors(Y),
    x in X.pos(r), y in Y.pos(s),
    U1.combine(r, s) = q }
```

`TotalCharge` is the domain of total charges under consideration. `U1` supplies
`combine(r, s) := r + s`; `pos(q)` uses that rule rather than defining it. At charge 1, the fiber
contains four coordinates from `(0, 1)` and three from `(1, 0)`. The checked reduction can traverse
that seven-position fiber without constructing a rectangular domain or masking forbidden
combinations.

For [non-abelian recoupling](#recoupling), `pos(q)` can also enumerate intermediate sectors and
multiplicity channels **in a chosen fusion basis**. It cannot determine the conversion to another
basis: both spin bases in the example have two positions, but connecting them requires the
coefficients of `F`. Keep the logical leg and basis information in the checked interface; use
Naperian domains to describe the available coordinates, and explicit conversions to describe how
those coordinates change. Neither a flat position count nor the choice of dense or block-sparse
storage supplies that information.

This is why sector support reuses the index-domain work: a sector-restricted domain is a supported
Naperian domain plus fusion data ([stage T1](#t1)).

#### What the examples leave open

Retain both coordinate summation and typed composition. Where a
[mathematical interpretation](#l4-semantics-and-categorical-foundation) needs a multi-leg form, make
that form explicit rather than infer it from equal extents or names. The examples do not decide
whether signatures should ultimately use domain/codomain roles, explicit duals, or a richer
description of tensor legs. The fixed-rank split leaves tolerance-driven ranks and symmetry-aware
truncation open. The graded examples leave the surface syntax and the representation of general
fusion channels and basis conversions open. Runtime-dependent ragged lengths, causal masks over
ragged domains, learned graph topology, and expert capacity limits are separate extensions of the
index-domain examples.

<a id="research-sequence"></a>

## Appendix D. A possible research sequence

This appendix sketches one order in which the longer-term goals could be researched. It is a
possibility to reason about, not a plan or a schedule. Each stage names its entry examples, what it
needs from L0–L4, the question it answers, and the evidence that would close it. Each stage starts
by measuring its premise with a probe before anything is built.

**Priority.** Naperian index domains ([goal 4](#longer-term-goals)) come before tensor-network
extensions ([goal 5](#longer-term-goals)). The order is also technically convenient: abelian sectors
are supported Naperian domains plus fusion data, so the first tensor-network stage reuses the first
index-domain stage. [`tensor_networks.md` Appendix A.7](../../papers/tensor_networks.md#a7-integrated-development-path)
reaches the same order from the symmetry side.

**Which "Naperian".** This sequence concerns Naperian **index domains in the Plan IR**: fixed types
of legal coordinates, possibly non-rectangular, used by the checker, the workers, and the semantics.
It is separate from Track B of the
[Naperian typing integration plan](../../papers/NaperianTypingIntegrationPlan.md), which builds the
graded action `act` and its coherence proofs over `Br`. Track B is relevant here only if
[option R3](#routing-and-br-options) is chosen.

```text
L0 → L1 → L2                      (decided)
          └→ L3b, L4 statements   (S0: foundations)
                └→ N1 → N2 → N3   (index domains)
                     └→ T1 → T2 → T3 → T4   (tensor networks; T1 needs only N1 and N2)
```

### S0. Foundations

- **Work.** The decided L0–L2, then [L3b](#l3b-derive-an-ordered-checked-interface) and the
  parameterized [L4](#l4-semantics-and-categorical-foundation) statements. Then run near-term goal
  1's test: one checked contraction with a public output, rendered by both Lean and JAX and
  exercised by both semantic definitions.
- **Answers.** Whether the ordered interface and the domain-parameterized semantics fit today's
  rectangular plans without changing behavior.
- **Closes when.** The box instance of the L4 domain parameter reproduces today's strict semantics,
  and both backends agree on the test contraction under a stated observation relation.

<a id="n1"></a>

### N1. Prepared-time supported domains

- **Entry examples.** [Ragged attention](#ragged-attention) with fixed lengths;
  [graph message passing](#graph-message-passing) with a fixed graph.
- **Needs.** S0; [X3](#x3) and [X4](#x4) respected in L1 and L3.
- **Answers.** How a step's iteration domain is represented in the plan when it is fixed at
  preparation but not rectangular. Candidates to compare: per-fiber extents as static plan data; a
  flattened coordinate table with offsets; or a supported subtype of a bounding box (`legal(p)`, as
  in `tensor_networks.md` A.2). Also: where static parameters such as `lengths` and `adj` enter the
  interface ([X5](#x5)).
- **Closes when.** Both examples run on Lean Dense with logical outputs that match independent
  per-sequence or per-vertex execution. A padded JAX lowering passes the absent-versus-masked tests
  of C.1 and the two-graph test of C.2. A dense-agreement statement in the style of
  `expand(runSupported(p)) = runDense(erase(p))` is written down, even if not yet proved.

<a id="n2"></a>

### N2. Domain restriction semantics

- **Entry examples.** The empty sequence in [ragged attention](#ragged-attention), the empty fiber in
  [graph message passing](#graph-message-passing), and `readOrZero` in [sparse voxel](#sparse-voxel)
  (with a prepared domain at first).
- **Needs.** N1's domain representation; the [X6](#x6) parameterization of L4.
- **Answers.** What the operational semantics says about coordinates outside the domain (never
  evaluated), empty fibers (no row, or the reduction identity, depending on what indexes the
  result), and declared fold order. How these differ from today's strict box semantics, and which
  rewrites remain valid.
- **Closes when.** The L4 local semantics is stated over a domain, with a refinement result for the
  Dense worker on the box instance unchanged and a second instance for a supported domain. Tests show
  that a backend does not report a spurious failure for a nonexistent row.

<a id="n3"></a>

### N3. Runtime-derived domains

- **Entry examples, in order.** [Token pruning](#token-pruning) (one runtime count and one map), then
  [mixture-of-experts](#mixture-of-experts) (a family of domains indexed by `Load`), then
  [sparse voxel](#sparse-voxel) with runtime ID tables (a join of two runtime domains).
- **Needs.** N1 and N2; [X1](#x1) (multi-output steps) and [X5](#x5) (port groups).
- **Answers.** Whether signatures need extent variables bound by step outputs, or whether
  bounded buffers with a checked live extent are enough. How a domain and its index maps are kept
  together, so that a count from one result cannot be paired with a map from another. Which joint
  contracts are checked at runtime and which are guaranteed by construction.
- **Closes when.** One prepared plan runs inputs with different live counts and different retained
  sets, matching explicit per-subsequence execution, on both Lean Dense and a bounded-buffer JAX
  lowering. This is the largest IR change in the sequence: it is the point at which
  `TensorSignature` might stop being static.

<a id="t1"></a>

### T1. Abelian sectors as supported domains

- **Entry examples.** [Charge-preserving block-sparse contraction](#block-sparse), then
  [coupled sectors](#coupled-sectors), starting with `Z₂` and then `U1`.
- **Needs.** N1 and N2 (sectors are supported domains with fusion data). It does not need N3, so it
  can start once N2 closes, in parallel with N3.
- **Answers.** Where sector dimensions and fusion rules live (signature, symmetry declaration, or
  both) and how the checker derives admissible sector tuples ([X3](#x3), [X4](#x4)).
- **Closes when.** Block execution agrees with dense execution on both examples, including the
  sector-by-sector mismatch `(2, 3)` against `(3, 2)` being refused. `tensor_networks.md` A.4 and
  A.6 give the `Z₂` slice and the agreement statements to aim for.

<a id="t2"></a>

### T2. Typed legs and complex scalars

- **Entry examples.** [Typed matrix composition](#typed-composition) (positive and negative), and
  [shared indices](#shared-indices) to confirm that coordinate sharing is unaffected.
- **Needs.** L0's carrier separation; [X3](#x3).
- **Answers.** Whether signatures record leg roles (domain and codomain), explicit duals, or spaces;
  how `adj` is represented; and how a complex carrier is added beside the real ones.
- **Closes when.** The checker rejects the $W'$ composition and accepts the $W$ one, and a complex
  contraction with an adjoint runs on Lean Dense against an exact reference.

<a id="t3"></a>

### T3. Factorizations

- **Entry example.** [Two-site contraction and truncated SVD](#factorization).
- **Needs.** N3's multi-output machinery ([X1](#x1)) and the relational semantics of [X6](#x6); a
  complex carrier from T2 only if complex factorizations are wanted.
- **Answers.** How an operation with non-unique results is specified, checked, and compared across
  backends.
- **Closes when.** Agreement is tested by the reconstruction-error contract rather than by factor
  entries, including a degenerate-spectrum case where valid factors differ.

<a id="t4"></a>

### T4. Non-abelian sectors and recoupling

- **Entry examples.** [Non-abelian recoupling](#recoupling) and
  [Naperian domains for symmetry](#naperian-symmetry).
- **Needs.** T1 and T2.
- **Answers.** How fusion multiplicities and bases are represented, and whether basis conversions
  are user-written or checker-inserted.
- **Closes when.** A conversion between the two three-spin bases is an explicit checked step, and a
  connection between mismatched bases is refused unless a conversion is present. This is the most
  open-ended stage; `tensor_networks.md` A.8 lists boundaries, such as braiding, that it should not
  cross without a separate decision.

### Decision points along the way

- **After N1:** the domain representation, which fixes how [X4](#x4) is discharged.
- **After N3:** whether `TensorSignature` becomes symbolic in its extents, or runtime domains are
  handled by bounded buffers with checked live extents.
- **Before T2:** the leg representation in signatures, which every later tensor-network stage
  depends on.
- **At any point:** whether a formal link to `Br` is wanted ([option R3](#routing-and-br-options)),
  which is the only route by which Track B of the Naperian typing plan joins this sequence.
