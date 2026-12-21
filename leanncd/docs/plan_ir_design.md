# Plan IR retyping: design (draft for decision)

Status: proposal, 2026-12-20, revised the same day against the post-refactor reassessment (section 8). Only the R1 differential test (section 6) is implemented; L0-L4 remain proposals. It refines D4 of the
[assessment](lean_architecture_assessment.md) (`PlanStep := local | scan`, `Located` errors) and adds one
question the assessment did not ask: can the same IR carry the categorical reading of a program?

Marks: **[V]** verified against the tree on 2026-12-20; **[R]** taken from
[review 03](architecture_review/03-backend-ir.md), not re-measured; **[?]** unknown, needs a probe (section 4).

## 1. What is wrong today

1. **Two parallel sums.** `BlockStep` is `assign | pointwise | axiswise | scatter`; `PlanStep` is the same four plus `scan`
   (`Eval/Plan/RawStep.lean`). Each has its own `sourceSlots`/`destinationSlots`, and `BlockStep.sourceSlots` has no call site
   (its docstring says so). The two checkers (`checkPlan`, `checkPlanBlock`) each re-dispatch the same per-kind facts. [V]
2. **The generic wiring check already exists, but as closures.** `checkStepGraph` (`Eval/Plan/Block.lean`) takes
   `WiringNode` records (`contextCheck`, `destinationSlots`, `sourceCheck`, `localCheck`). It enforces: inputs in range, unique and ordered;
   every destination in range and not already written *by an earlier node*; every non-input slot is produced. Each checker rebuilds the closures from the step kind. [V]
   **It is not, by itself, single assignment.** It tests each destination against the availability snapshot taken before the node, and marks destinations only after the node passes, so one node listing a slot twice
   is accepted: a node with `destinationSlots = #[0, 0]` over one slot was run through `checkStepGraph` on 2026-12-20 and returned `ACCEPTED` (two nodes writing slot 0 are refused as `duplicateDestination`). [V, executed]
   `sourceCheck` is also a caller-supplied function, so read availability is only as good as the closure the caller built. Current production steps are safe (a local step has one destination;
   `checkScanCore` rejects duplicate state destinations), so this is not a defect in plans, but a theorem about the generic helper needs these as explicit premises (L4).
3. **Error shape.** `PlanStepError.assign` wraps every `PlanError` (about 40 sites), `nodeError` recurses, nonlinear steps fake
   `invalidForwardRead ni 0 0 slot`, and error types live in six modules. [R]
4. **`ThreadedComposed` is a shape, not a semantics.** `BrBaseP` is `op tag + degree + input/output weaves + reindexings`; there is
   no algebra, dtype, constant or factor payload. `AssignPlan` carries `algebra`, per-term `factors` (reads and Iverson predicates)
   and shapes. So the categorical record cannot replace the plan; it can only be a projection of it. [V]
5. **No theorem relates the layers.** `Semantics.Plan` (dependent, allocation-indexed commands), `Eval` plans (positional, `TensorSlot := Nat`)
   and `ThreadedComposed` (routed DAG, quarantined by B6) are three unrelated presentations of "generators wired in order". [V from AGENTS and review 07]

## 2. Design

Layers L0-L4. Each lands alone and each leaves the build green with plans byte-identical (golden EMPTY), because they are type-level.
(Revised after reading section 5 of the [post-refactor reassessment](lean_architecture_reassessment.md); the corrections to the first draft are listed in section 8.)

### L0. Make the raw vocabulary upstream of interpretation (prerequisite, S-M)

`RawStep` imports `Plan/Nonlin` only to name the two raw nonlinear node records, and `Plan/Nonlin` also holds checked evidence, checkers and workers and imports `Plan/Carrier`.
Measured 2026-12-20 over the `import LeanNCD.*` closure: `Eval/Plan/Graph` reaches **13 `Eval` modules** (`Error Gather Nonlin Plan.Carrier Plan.Coordinates Plan.Error Plan.Graph Plan.Kernel Plan.Nonlin Plan.RawStep Plan.Types Slots Tensor`),
`RawStep` 12; `Plan/Kernel` reaches 2. [V] So an IR analysis, a serializer or a formal interpretation that only wants to name a node pulls in the numerical workers.
Move `RawPointwisePlan`, `RawAxiswisePlan` and the elementary instances they need into the raw layer (next to `Kernel`); leave checked construction and workers downstream.
Gate: the import closure of `Graph` excludes `Plan.Carrier` and the dense and nonlinear implementation modules. This is a measurable dependency improvement and it comes before L1, because L1 changes the very
types this closure is about. It is also rules C1 of [design_rules.md](design_rules.md) (the `RawStep` row of H1).

### L1. One local-step check, one coproduct (the gain is the shared check, not the nesting)

```lean
inductive PlanStep | local (s : BlockStep) | scan (s : RawScanPlan)   -- non-nesting stays a type fact: a scan's blocks hold `BlockStep`s

structure LocalPolicy (E : Type) where   -- what differs between the outer graph and a block (verified, section 4 P1)
  liftWiring    : PlanError → E         -- `PlanStepError.assign` outside, `BlockError.wiring` inside
  contextRule   : Option (Array Nat)    -- outer: must be empty; block: must equal the block's `contextShape`
  nonlinSource  : Bool                  -- block only: a nonlinear step's source must be a PRECEDING `.assign` destination
def checkLocalStep (p : LocalPolicy) (kind) (sigs) (step : BlockStep) : ...    -- ONE read-availability traversal, ONE local dispatch
```

What it deletes: the read-availability traversal written twice (`readCheck` in `checkPlan`; the inline loops in `checkPlanBlockCore` for `.assign` and `.scatter`), the four-arm local-check dispatch written twice,
the four per-kind accessors on each sum (about 30 lines), the dead `BlockStep.sourceSlots`, and one evidence sum. Replacing four flat constructors by four nested ones, with no shared check, would gain nothing.

Two constraints the first draft got wrong:
- **Keep the detailed read enumeration.** A flat `reads : Array TensorSlot` cannot replace read validation: `invalidForwardRead` needs the original term and factor indices, and the nonlinear steps rely on the documented `0 0` convention.
  Use one detailed read enumeration (steps yield `(term, factor, slot)` triples) from which a port summary `{reads, writes, context}` is *derived* for interface analysis. Do not flatten and then reconstruct locators for diagnostics.
- **Keep the stronger nonlinear provenance rule inside blocks.** A block requires a nonlinear step's source to be a preceding `.assign` destination; this is one of four guards that together keep scan causality complete
  (`checkPlanBlockCore`'s docstring), and the outer graph has no such rule. It is the `nonlinSource` field above; it must not be weakened or lost when the dispatch is shared.

No compatibility constructors (`PlanStep.assign` as a `def` would be a shim): construction sites in tests become `.local (.assign a)`.
Churn: about 160 lines in 29 files match `PlanStep|BlockStep|.assign (` (an upper bound; `.assign (` also hits `Stmt.assign`), 15 uses in `EvalPlanCodegen`. [V count, R codegen]

### L2. `Located` errors

```lean
inductive Loc | node (n : Nat) | term (t : Nat) | factor (f : Nat) | block (isBase : Bool) | stmt (i : Nat)
structure Located (C : Type) where (path : List Loc) (cause : C)
```

`PlanError` splits into location-free causes. `invalidForwardRead ni ti fi slot` becomes `Located [node ni, term ti, factor fi] (forwardRead slot)`;
a nonlinear step is `Located [node ni] ...` with no `0 0` placeholder. `nodeError` and the `assign` misnomer disappear. Do it after L1, as its own commit.
Cost: about 101 test assertions change shape [R]. The D4 phase-5 item (`checkScanWrites` behind one parser with a typed reason) belongs here.

### L3. Diagram parametric in its generators (optional; a design change, not an established equivalence)

```lean
structure Diagram (G : Type) where                 -- the field-level common core of both plan shapes [V, P1]
  tensorSigs : Array TensorSignature
  inputs     : Array TensorSlot
  steps      : Array G
structure RawPlanBlock extends Diagram BlockStep where   -- a block adds what the outer plan lacks
  contextShape : Array Nat
  outputs      : Array TensorSlot
-- RawEvalPlan := Diagram PlanStep (its `inputSlots` is the core's `inputs`); published names live in PlanBindings, not the IR
def checkDiagram (p : LocalPolicy E) : Diagram G → Except _ _   -- checkStepGraph plus the policy of L1
```

The records share three fields, but the two graphs do not share a *policy*: a block has a context and explicit outputs, a different context rule, the stronger nonlinear provenance rule, and a different error lifting, and
`PreparedPlan` defines materialization by adjacency and hidden slots. So `Diagram` is only worth having if it carries that policy (the `LocalPolicy` of L1); without it the "common core" hides differences the checkers depend on.
Gain, if taken: a new step kind is one constructor plus its detailed read enumeration; a nested scan is a change to the body's generator parameter (`Diagram PlanStep`, a nested inductive or a depth-indexed family), not
a new checker. Not designed further now; decide after L1 shows how much of the policy is really shared.

### L3b. An ordered checked interface view (before any categorical claim)

For compositional reasoning, first define the *interface* of a checked plan: its inputs, its outputs, their signatures, and the mapping into slots, in order. Derive it from checked construction (the checked evidence
already records signatures); do not add a second source. Preserve the current contract (every slot is materialized, intermediates are published, `PreparedPlan` decides materialization by adjacency) unless a change is
explicitly chosen, and do not fuse assign and nonlinearity to obtain an interface (D10 stays deferred).
This is the missing piece P2 found: the outer plan has no designated output, so nothing says what a plan's codomain is. It also settles one of the five decisions option R3 of section 6 needs.

### L4. The categorical reading (decision-gated, section 3)

The production plan can support a categorical description, and a useful one keeps payload and states its semantic model and its observation relation. **Three distinct claims**, proved in this order, none depending on `Br`:

1. **Typed wiring.** Generators with explicit ordered ports; composition by valid slot reindexing; tensoring over disjoint interfaces. State an independent `WiringValid` proposition (every slot written exactly once, every read
   from an earlier write, inputs and outputs in range) and prove that success of the wiring checker implies it, with explicit per-node premises: destinations are pairwise distinct *within* a node (the executed witness
   above shows the helper does not check this) and `sourceCheck` soundly reflects the node's reads. Alternatively make those facts data owned by the checker. Do not define validity as "the checker returned ok".
   Keep local numerical admission and the scan causality argument separate.
2. **Local semantics.** Affine reads as pullbacks; contractions and scatters as ordered folds and pushforwards; unary and nonlinear operations as generators with their real domain behaviour. `Semantics/Collection`
   has exact-carrier pullback and pushforward laws that can be reused under their hypotheses; its `AddCommMonoid` sums are not the Float workers' ordered folds, so reuse the lemmas, not their conclusions under another model.
3. **Iteration semantics.** A bounded causal history construction with an explicit base overlay and immutable pre-step snapshots. Prove properties of this construction, not arbitrary feedback equations.

**A DAG with sharing is not a free symmetric monoidal category on the operation nodes.** A slot can be read by several later nodes and a produced slot can be left out of the output interface; a free SMC supplies neither
fan-out nor discard. (The first draft said "free SMC, no sharing ambiguity": wrong. Single assignment makes producers unambiguous, not consumers linear.) Represent copy and discard explicitly or choose a copy/discard
calculus, and state the copying and aliasing policy rather than inferring it from SSA. `Br` already has per-wire `copyW` and discard with comonoid laws and deliberately no naturality (so it is non-cartesian), which is
the right shape for the structure but not an adequate semantics for the production plan: its generators are shape-only (section 4).

**Laws that do not hold for the operational model; do not import them:**
- Float arithmetic is ordered: reassociation, distributivity, permuting colliding scatter folds, or flattening nested reductions is not bit-preserving (Dense has three distinct folds).
- Boolean-tagged tensors are real-carrier min/max, not a Boolean-logic quotient (non-binary values, NaNs and signed zeros matter).
- Definedness is strict: a complete successful array is required before selection, and a false Iverson factor does not license skipping an undefined unary read.
- Errors are observations: reordering two independent failing computations can change the first reported error, so a symmetric interpretation needs a coarser equivalence or restrictions.
- Scans are bounded, policy-specific histories: assume neither the axioms of a general traced category, nor a floating fixpoint solver, nor a parallel scan.

Use an exact total model for algebraic identities, an ordered machine model for execution, and an explicit partial/error model for domain-sensitive rewrites, and say when an equivalence ignores diagnostics or assumes
both sides succeed (discarding an unused partial computation is not automatically semantics-preserving).

**Proof ladder (highest return first):** (1) the independent wiring invariant and its success theorem for the production checker; (2) coordinate and table lemmas (lengths, bounds, ordering, table lookup equals checked
affine gather); (3) an ordered assignment semantics with a refinement result for the worker, preserving the three nested fold orders. Connecting all three towers is not on the ladder.

What L4 means for `Br` is in section 6. Two facts from P3 bear on it. `shape : BlockStep → BrBaseP` forgets payload and is faithful on the einsum fragment, with five limits: scans are not a projection, `route` refuses the B5
groups the plan runs, `route` gives a scatter a rank-0 output, the plan is concrete where `Br` is symbolic, and payload is invisible in `Br`. And in `Br` a scan is an atomic `BrOp` with no body while the plan's scan
carries two blocks, so the plan-to-`Br` map for a scan is a gluing of base and step axes (section 4), and `Semantics.Plan` would need a uniform iteration construct in `Program` for scans [R, review 07]. Do not promise
more than the einsum fragment. `Semantics.Plan` is a different object (memory-indexed commands); it relates to the plan through D2's translation validation on that fragment, not through this layer.
Do not build a second feature-rich categorical IR beside the executable plan: it would drift from it.

## 3. Decisions for the owner

**Decided 2026-12-21 (owner):** 1. categorical link = L0-L3 now, R1 already done, L3b and the L4 wiring theorem when a formal result is wanted; 2. no shims, accept the mechanical test churn; 3. keep `BlockStep`. Order of work: L0 first (it is also design-rules H2 #9).

1. **Is the categorical link a goal, and how far?** L0-L3 stand without it. The probe results and the options for reopening `route` and `Br` (declared historical by D1,
   quarantined in B6) are in sections 4 and 6. Recommendation: do L0, then L1-L2; take option R1 of section 6 next; do L3b and the wiring theorem of L4 when a formal result is wanted.
2. **No shims, mechanical test churn.** Accept rewriting about 160 + 101 test lines rather than adding compatibility constructors. Recommendation: yes.
3. **Naming.** Keep `BlockStep` (least churn) rather than renaming to `LocalStep`.

## 4. Probe results (run 2026-12-20)

L1 and L2 need no probe: they are type-level, golden is the oracle (`golden.sh check` must stay EMPTY over 3907), and the plan/JAX tests are the behavioural net.

### P1. Do the two plan shapes coincide? Yes, on a core.

`RawEvalPlan` is `{tensorSigs, inputSlots, steps}`. `RawPlanBlock` is `{contextShape, tensorSigs, inputs, steps, outputs}`. The three shared fields are the same types, and both are checked by the same
`checkStepGraph`. A block adds a `contextShape` and explicit `outputs`; the outer plan has no outputs field (published names live in `PlanBindings`, outside the IR).
**Caveat (post-reassessment):** the records coincide on those fields only. The checkers differ in context rule (outer: empty; block: equal to the block's `contextShape`), in the nonlinear source rule (block only: a preceding
`.assign` destination), and in error lifting (`PlanStepError.assign` against `BlockError.wiring`), as `checkPlanBlockCore` and `checkPlan` show. L3 holds only together with the policy of L1.

### P2. What does `checkStepGraph` give toward `ThreadedComposed.WellFormed`?

`WellFormed` (`Bridge/Realize.lean`) has four conjuncts.

| Conjunct | From a checked plan |
|---|---|
| `wellFormedDom`: every external slot is referenced, and ports reading one external agree on rank | rank agreement: yes (each read's `sourceShape` is checked equal to its slot's signature). **Referencedness: no**: a plan may carry an input no step reads, and `Br` then fails `wellFormedDom` |
| each read wire's type equals the consuming step's input weave | yes in kind (producer signature = consumer `sourceShape`), but as concrete extents, not `Br`'s symbolic `ArrayType` |
| every step has at least one output | yes by construction (every step writes at least one slot) |
| every read wire is in `poolAt i` (an external, or an earlier step's output) | **yes for the availability half**: `checkStepGraph` checks each read against the snapshot of earlier writes, through the caller-supplied `sourceCheck`. It is *not* a single-assignment guarantee for a generic node (an executed witness shows a node with `destinationSlots = #[0,0]` is accepted); current production steps are safe, see section 1 |

One structural gap: `Br` designates the last step's output as the codomain (`codObj`); the plan has no designated output, only the bindings a caller publishes.

### P3. Is `shape` faithful? Spike on a worktree (throwaway, not merged)

`shape` was written for `assign`/`scatter`/`pointwise`/`axiswise` and compared with `route` on the same `ScheduledProgram`. Compared per step: class, degree length, for every read the rank,
reindexing matrix and bias, the output ranks, and the wiring (which earlier step produces each read, or external). Both sides use the same program and the plan's concrete input extents.
(A first run compared everything except output ranks and reported the scatter as equal; adding output ranks exposed the difference below, which is the known fidelity gap P-7 of the assessment.)

| Fixture | plan steps | route steps | shapes | wiring |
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

1. **On the einsum fragment the two are the same structure, except the scatter's output.** Seven of eight non-scan, non-B5 fixtures agree on every compared field, including the nonlinear producer/consumer
   split, the multi-writer collector, affine reads and masked softmax. The eighth, the scatter, agrees on reads and wiring but `route` publishes a rank-0 output (its output weave is fixed only on retained
   LHS axes, and an affine LHS retains none) where the plan's destination has rank 1. That is a fidelity gap in `route`, not in the plan, and it is the one place a `shape` theorem would have to say "plan, not route".
   At probe time the agreement elsewhere was by construction and enforced nowhere; `DSL.Pipeline.RoutePlanDifferentialTest` now pins it with the named exclusions. `Eval/` uses none of route's derivations (`inputReadFactors`, `stepDegAxesMulti`, `elaborateReindexings`; zero matches under `LeanNCD/Eval`), so
   the reindexing matrices are computed twice, independently, from the same schedule.
2. **Payload is invisible in `Br`.** The masked softmax's predicate is not a field of `BrBaseP`, so it cannot appear in the comparison (consistent with assessment P-7: `A + B` and `A · B` route equal). An
   algebra survives only as the op tag (`maxreduce`/`minreduce`/`contract`). So `Br` can express wiring and shape laws, never value-level facts; values stay with the `Semantics` tower.
3. **Route's fragment is narrower than the plan's.** Both multi-writer groups the plan runs are refused by `route` (`routeUnsupportedMultiWriter`, because the routed diagram has no shape-obligation check for them).
4. **A scan is a gluing, not a projection.** The plan scan has a base block (context `#[]`, one 3-wide axis) and a step block (context `#[2]`, iteration `#[2,3,3]`) with positional axes and no uids.
   `route`'s scan step has one combined degree of three axes glued by uid across base and recurrence; its read matrices differ from the step block's (`W`: `[[0,0,1],[1,0,0]]` in `route`,
   `[[0,0,1],[0,1,0]]` in the plan) because the two order the combined index space differently. The correspondence is recoverable (the state write maps tie base axes to state dimensions) but is real work.
5. **`Br` is size-polymorphic; the plan is specialised.** `route` sets every size to `SizeExpr.var <axis name>` and invents names for external reads (`A_0`); the plan holds concrete `Array Nat` shapes and no names.
   So `shape(plan)` is an instance of `route`'s output under a substitution of extents, and the faithful statement is "equal up to instantiation".
6. **The comparison discriminates.** The scan row fails for the expected reason, so the `==` is not vacuous. The spike used the existing `tlprog!` surface and `prepareEvalPlan`; its source is not kept
   (a scratch file, about 150 lines).

## 5. Staging and gates

| Step | Size | Gate |
|---|---|---|
| L0 raw vocabulary upstream | S-M | `full-build.sh` ALL GREEN, golden EMPTY, live manifests re-anchored; the import closure of `Eval/Plan/Graph` excludes `Plan.Carrier` and the dense/nonlinear implementation modules (a one-off measurement, not a new script) |
| L1 coproduct + `LocalPolicy` + derived ports | M | `full-build.sh` ALL GREEN, golden EMPTY, live manifests re-anchored (many target `Eval/Plan/*`), law mutants 11/11; the nonlinear-provenance rule keeps its mutant |
| L2 `Located` | M | same; plus a fixture per `Loc` shape so a wrong path fails |
| P1, P2, P3 | done 2026-12-20 | section 4 |
| L3 `Diagram` (optional) | S-M | same gates as L1; only if it carries `LocalPolicy`; unblocked by P1 |
| L3b interface view | S-M | same gates; a fixture per input/output ordering claim, and the all-materialized contract unchanged |
| L4 | see section 6 | depends on the option chosen there; the wiring theorem needs L3b and explicit per-node premises |

## 6. Reopening `route` and `Br`: options from the probe results

What the evidence says: `route` and the plan are two independent derivations of the same wiring and per-step affine data, and they agree on the einsum fragment (section 4, finding 1). `Br` adds
symbolic sizes and names but loses all payload. Today `route` is code (442 lines in `Lowering`, 870 in `RouteSpec`, 455 in `RouteFragments`) whose output feeds only the quarantined `Realize`/`Agreement`/codec
stack (`CategoricalSpec`, 22 modules); nothing executable consumes it (`compile = compileToScheduled >>= route`, and the evaluator uses the scheduled program because `ThreadedComposed` "collapses scan bodies and can't
be evaluated").

| Option | What it does | Size | Gains | Costs and risks |
|---|---|---|---|---|
| **R0** | Leave `route`/`Br` quarantined | 0 | nothing to maintain beyond today | the two derivations can drift unseen; no formal link ever |
| **R1** Pin | Promote the probe to a permanent differential test: `shape(plan)` equals `route` on the existing differential corpus, over the einsum fragment; scans, B5 groups and the scatter output rank are listed as named exclusions | S | drift between the two derivations becomes a test failure; `Br` becomes a *checked* view; nothing in the quarantine moves | a `shape` function (about 60 lines) lives in tests; does not give a theorem |
| **R2** Share | One per-statement derivation of class, degree order and read matrices used by both `toBrBaseP` and the plan compiler; delete one of the two implementations | M | agreement by construction; removes duplicated logic; the shared function is what a later theorem talks about | `RouteSpec`'s theorems are stated over `elaborateReindexings` and must be restated; touches the most guarded code (plan compile, golden gate) |
| **R3** Derive | `ThreadedComposed` becomes the image of the checked plan under `shape` (section 2, L4); `route` is retired or kept only as a spec; `realize`/Prop 8 are restated over plans | L | one source of truth; wiring theorems about the real IR | needs four decisions (below); re-proves the `WellFormed` conjunct proofs; `Br` loses size-polymorphism unless `shape` takes the plan's extents as a substitution; un-quarantining `Realize` raises default build time (B6 measured the quarantine at 110.7 s cold default build) |
| R4 | Derive the plan from `Br` | not viable | none | `Br` has no payload (finding 2) |

**Decisions R3 needs, and which cheaper options defer:**

1. *Size polymorphism.* `route` is one morphism for every input size; the plan is per `InputSignature`. Is the polymorphic form something you want formal statements about? If yes, `shape` must be parametrised by a
   substitution and the theorem is "equal up to instantiation".
2. *Scans.* Keep `Br`'s scan an atomic generator and define the plan-to-`Br` map as a gluing of base and step axes (recoverable from the state write maps, finding 4), or give `Br` a body. The first is bounded work;
   the second is the research item of review 07.
3. *B5 groups.* Extend `route` to admit them (the plan already does) or state that `Br` covers the `route` fragment only.
4. *The scatter output rank.* `route`'s rank-0 output for an affine-LHS write is a defect for any theorem; fix it in `route` (small, but it changes `Br` for scatter programs and so the route-fragment corpus) or exclude scatter.
5. *Codomain and unreferenced inputs.* `Br` needs a designated output and referenced inputs (P2); the plan has neither. A projection must choose (last step, or the caller's published bindings) and drop unread inputs.

**R1 implemented.** `test/DSL/Pipeline/RoutePlanDifferentialTest.lean` in nondefault `CategoricalSpecTests` reuses all 11 fixtures: seven full structural equalities, the exact scatter output-rank divergence, two route-refused/plan-accepted groups, and scan non-projection. Both a plan read-bias mutation and a route coefficient mutation fail its guards; restored controls pass. It compares no extents and makes no theorem claim.

**Recommendation after R1.** Choose between R2 and R3
from what R1's corpus run shows: if the corpus exposes drift or only a handful of exclusions, R2 is the cheap route to a theorem; R3 is justified only by a concrete need for formal statements about wiring or
composition of models, since values are never in `Br`. Not examined: how `Br` relates to the Python `BroadcastedCategory` morphisms, which is where "models as morphisms in a category" lives today and may be
the real argument for or against R3.

## 7. Not in scope

Dependent slots (`Fin sigs.size`), storage-kind indexing of `CheckedEvalPlan`, `BoolExprF` and a `Semantics.Plan` rewrite: review 03 measured each as not paying now (items (e), (f), (h)).
The front-end items filed under D4 (`Decl` as a record, merging `Stmt.assign`/`Stmt.scatter`, a typed binding stage) are separate and not examined here.

## 8. Review against the reassessment

Section 5 of `lean_architecture_reassessment.md` (backend IR: what to keep and change), its section 6 (categorical reasoning) and notes N3 and N4 were read against the first draft of this document.
Each load-bearing claim was re-measured before being adopted or rejected.

**Adopted.**

- N4 as **L0**: the raw vocabulary must sit upstream of the dense/nonlinear implementation modules. Measured: the import closure of `Eval/Plan/Graph` reaches 13 `Eval` modules (`Error`, `Gather`, `Nonlin`,
  `Plan.Carrier`, `Plan.Coordinates`, `Plan.Error`, `Plan.Graph`, `Plan.Kernel`, `Plan.Nonlin`, `Plan.RawStep`, `Plan.Types`, `Slots`, `Tensor`); `RawStep` reaches 12; `Plan/Kernel` reaches 2.
- Ports derived from the detailed read enumeration, not a flat `reads` list; the gain of L1 is a shared local-step check (`LocalPolicy`), not nesting; the block-only stronger nonlinear provenance rule stays.
- `Diagram` is a design change, worthwhile only if it carries `LocalPolicy`.
- **L3b**, an ordered checked interface view; it fills the "no designated output" gap of P2 and one R3 decision.
- Section 6 of the reassessment as L4 content: the three claims, the non-laws, the proof ladder, explicit per-node premises for the wiring theorem (N3), and "no second feature-rich categorical IR".

**Corrected in the first draft.**

- "`checkStepGraph` is exactly single assignment" was wrong for a generic node. Executed witness: a `WiringNode` with `destinationSlots = #[0,0]` and one node was accepted; two nodes writing slot 0 gave
  `duplicateDestination 0 0 1`. Production steps are safe (local steps have one destination; `checkScanCore` rejects duplicate state destinations), but the kernel does not state the premise.
- "A DAG is a free symmetric monoidal category" was wrong once sharing exists: sharing needs explicit copy/discard, and `Br` has a per-wire `copyW`/discard comonoid with deliberately no naturality (`Base/Br.lean`).
- P1's "records coincide" held on three fields only; the checkers differ in context rule, nonlinear source rule and error lifting (read in `checkPlanBlockCore` and `checkPlan`).
- The P2 table's availability row: yes, through a caller-supplied `sourceCheck`, not a guarantee of the kernel.

**Not considered.** Reassessment sections 1-4 and notes N1, N2, N5, N6 were not read; if they bear on the plan IR, this document does not reflect them.
