# Plan IR retyping: design (draft for decision)

Status: proposal, 2026-12-20. Nothing here is implemented. It refines D4 of the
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
   every destination in range and written once; reads see only earlier writes; every non-input slot is produced. That is
   single assignment in topological order. Each checker rebuilds those closures from the step kind. [V]
3. **Error shape.** `PlanStepError.assign` wraps every `PlanError` (about 40 sites), `nodeError` recurses, nonlinear steps fake
   `invalidForwardRead ni 0 0 slot`, and error types live in six modules. [R]
4. **`ThreadedComposed` is a shape, not a semantics.** `BrBaseP` is `op tag + degree + input/output weaves + reindexings`; there is
   no algebra, dtype, constant or factor payload. `AssignPlan` carries `algebra`, per-term `factors` (reads and Iverson predicates)
   and shapes. So the categorical record cannot replace the plan; it can only be a projection of it. [V]
5. **No theorem relates the layers.** `Semantics.Plan` (dependent, allocation-indexed commands), `Eval` plans (positional, `TensorSlot := Nat`)
   and `ThreadedComposed` (routed DAG, quarantined by B6) are three unrelated presentations of "generators wired in order". [V from AGENTS and review 07]

## 2. Design

Four layers. Each lands alone and each leaves the build green with plans byte-identical (golden EMPTY), because they are type-level.

### L1. One generator signature, one coproduct

```lean
structure Ports where
  reads   : Array TensorSlot
  writes  : Array TensorSlot
  context : Option (Array Nat)      -- none for the context-free nonlinear steps

def BlockStep.ports : BlockStep → Ports           -- the only accessor
inductive PlanStep | local (s : BlockStep) | scan (s : RawScanPlan)
def PlanStep.ports : PlanStep → Ports             -- match; scan reads captures' external slots, writes state dests
```

Deletes the four per-kind accessors on each type (about 30 lines), the dead `BlockStep.sourceSlots`, and one evidence sum. `WiringNode`'s
`destinationSlots` becomes `ports.writes`. Scans do not nest *as a type fact*: `RawScanPlan.baseBlock/stepBlock` hold `BlockStep`s.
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

### L3. Diagram parametric in its generators (P1: the shapes coincide on a common core)

```lean
structure Diagram (G : Type) [Sig G] where        -- the common core of both plan shapes [V, P1]
  tensorSigs : Array TensorSignature
  inputs     : Array TensorSlot
  steps      : Array G
structure RawPlanBlock extends Diagram BlockStep where   -- a block adds what the outer plan lacks
  contextShape : Array Nat
  outputs      : Array TensorSlot
-- RawEvalPlan := Diagram PlanStep (its `inputSlots` is the core's `inputs`); published names live in PlanBindings, not the IR
def checkDiagram [Sig G] : Diagram G → Except _ _   -- checkStepGraph, specialised by `Sig.ports`
```

This names what is already shared. Future flexibility: a new step kind is one constructor plus its `ports`; a nested scan is a change to the
body's generator parameter (`Diagram PlanStep`, a nested inductive, or a depth-indexed family), not a new checker. Not designed further now.

### L4. The categorical reading (decision-gated, section 3)

A `Diagram G` is a presentation of a morphism in the free symmetric monoidal category on `G` (objects: tensor signatures; generators: steps;
slots are wires; single assignment makes the wiring a DAG with no sharing ambiguity). Three consequences, in order of confidence:

1. **Wiring soundness (tractable).** Prove `checkDiagram_ok → Valid` where `Valid` is a Prop: every slot written once, every read from an earlier write.
   One theorem about one function (`checkStepGraph`); no per-step reasoning.
2. **Shape functor.** `shape : BlockStep → BrBaseP` (forget payload) extends to `Diagram BlockStep → ThreadedComposed`. P3 measured this: it is faithful on the
   einsum fragment (section 4), with five limits: scans are not a projection, route refuses the B5 groups the plan runs, `route` gives a scatter a rank-0 output, the plan is concrete where `Br` is
   symbolic, and payload is invisible in `Br`. Section 6 turns those into the options for reopening `route` and `Br`.
3. **Scan stays a higher-order generator.** In `Br`, `scan`/`scanAffine` are atomic `BrOp`s with no body; in the plan a scan carries two sub-diagrams.
   Categorically it is a parametrised fold or trace. P3 shows the plan-to-`Br` map for a scan is a gluing of base and step axes, not a projection (section 4).
   The review's note stands that `Semantics.Plan` would need a uniform iteration construct in `Program` for scans [R, review 07]. Do not promise more than the einsum fragment.

`Semantics.Plan` is a different object (memory-indexed commands). It relates to `Diagram` through D2's translation validation on the einsum fragment, not
through this layer; L1-L3 make that decoder's input one type instead of two.

## 3. Decisions for the owner

1. **Is the categorical link a goal, and how far?** L1-L3 stand without it. The probe results and the options for reopening `route` and `Br` (declared historical by D1,
   quarantined in B6) are in sections 4 and 6. Recommendation: do L1-L2 now; take option R1 of section 6 next.
2. **No shims, mechanical test churn.** Accept rewriting about 160 + 101 test lines rather than adding compatibility constructors. Recommendation: yes.
3. **Naming.** Keep `BlockStep` (least churn) rather than renaming to `LocalStep`.

## 4. Probe results (run 2026-12-20)

L1 and L2 need no probe: they are type-level, golden is the oracle (`golden.sh check` must stay EMPTY over 3907), and the plan/JAX tests are the behavioural net.

### P1. Do the two plan shapes coincide? Yes, on a core.

`RawEvalPlan` is `{tensorSigs, inputSlots, steps}`. `RawPlanBlock` is `{contextShape, tensorSigs, inputs, steps, outputs}`. The three shared fields are the same types, and both are checked by the same
`checkStepGraph`. A block adds a `contextShape` and explicit `outputs`; the outer plan has no outputs field (published names live in `PlanBindings`, outside the IR). L3 therefore holds as `Diagram G`
plus an `extends` for the block (written into L3 above).

### P2. What does `checkStepGraph` give toward `ThreadedComposed.WellFormed`?

`WellFormed` (`Bridge/Realize.lean`) has four conjuncts.

| Conjunct | From a checked plan |
|---|---|
| `wellFormedDom`: every external slot is referenced, and ports reading one external agree on rank | rank agreement: yes (each read's `sourceShape` is checked equal to its slot's signature). **Referencedness: no**: a plan may carry an input no step reads, and `Br` then fails `wellFormedDom` |
| each read wire's type equals the consuming step's input weave | yes in kind (producer signature = consumer `sourceShape`), but as concrete extents, not `Br`'s symbolic `ArrayType` |
| every step has at least one output | yes by construction (every step writes at least one slot) |
| every read wire is in `poolAt i` (an external, or an earlier step's output) | **yes: this is exactly `checkStepGraph`'s availability and single-assignment check** |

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
   The agreement elsewhere is by construction today and enforced nowhere: `Eval/` uses none of route's derivations (`inputReadFactors`, `stepDegAxesMulti`, `elaborateReindexings`; zero matches under `LeanNCD/Eval`), so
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
| L1 coproduct + `ports` | M | `full-build.sh` ALL GREEN, golden EMPTY, live manifests re-anchored (many target `Eval/Plan/*`), law mutants 11/11 |
| L2 `Located` | M | same; plus a fixture per `Loc` shape so a wrong path fails |
| P1, P2, P3 | done 2026-12-20 | section 4 |
| L3 `Diagram` | S-M | same gates as L1; unblocked by P1 |
| L4 | see section 6 | depends on the option chosen there |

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

**Recommendation.** R1 now: it is one dispatch, it decides nothing, and it turns the strongest thing the probe found (seven of eight fixtures agreeing, by luck of construction) into a guard. Then choose between R2 and R3
from what R1's corpus run shows: if the corpus exposes drift or only a handful of exclusions, R2 is the cheap route to a theorem; R3 is justified only by a concrete need for formal statements about wiring or
composition of models, since values are never in `Br`. Not examined: how `Br` relates to the Python `BroadcastedCategory` morphisms, which is where "models as morphisms in a category" lives today and may be
the real argument for or against R3.

## 7. Not in scope

Dependent slots (`Fin sigs.size`), storage-kind indexing of `CheckedEvalPlan`, `BoolExprF` and a `Semantics.Plan` rewrite: review 03 measured each as not paying now (items (e), (f), (h)).
The front-end items filed under D4 (`Decl` as a record, merging `Stmt.assign`/`Stmt.scatter`, a typed binding stage) are separate and not examined here.
