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

### L3. Diagram parametric in its generators (only if probe P1 says the two shapes coincide)

```lean
structure Diagram (G : Type) [Sig G] where
  tensorSigs : Array TensorSignature
  inputs     : Array TensorSlot
  steps      : Array G
  outputs    : Array TensorSlot
-- RawPlanBlock = Diagram BlockStep plus its `contextShape` field (a block is context-parameterised) [V]
-- the outer plan := Diagram PlanStep               -- [?] Graph.lean fields not yet compared
def checkDiagram [Sig G] : Diagram G → Except _ _   -- checkStepGraph, specialised by `Sig.ports`
```

This names what is already shared. Future flexibility: a new step kind is one constructor plus its `ports`; a nested scan is a change to the
body's generator parameter (`Diagram PlanStep`, a nested inductive, or a depth-indexed family), not a new checker. Not designed further now.

### L4. The categorical reading (decision-gated, section 3)

A `Diagram G` is a presentation of a morphism in the free symmetric monoidal category on `G` (objects: tensor signatures; generators: steps;
slots are wires; single assignment makes the wiring a DAG with no sharing ambiguity). Three consequences, in order of confidence:

1. **Wiring soundness (tractable).** Prove `checkDiagram_ok → Valid` where `Valid` is a Prop: every slot written once, every read from an earlier write.
   One theorem about one function (`checkStepGraph`); no per-step reasoning.
2. **Shape functor.** `shape : BlockStep → BrBaseP` (forget payload) extends to `Diagram BlockStep → ThreadedComposed`. Then `realize` factors through the plan, and the
   Prop 8 agreement becomes "the plan's shape equals the DSL route's shape" instead of relating two independent constructions. Whether `shape` is total
   and faithful is exactly probe P3.
3. **Scan stays a higher-order generator.** In `Br`, `scan`/`scanAffine` are atomic `BrOp`s with no body; in the plan a scan carries two sub-diagrams.
   Categorically it is a parametrised fold or trace. This design does not give it a `Br` semantics; the review's note stands that `Semantics.Plan`
   would need a uniform iteration construct in `Program` for scans [R, review 07]. Do not promise more than the einsum fragment.

`Semantics.Plan` is a different object (memory-indexed commands). It relates to `Diagram` through D2's translation validation on the einsum fragment, not
through this layer; L1-L3 make that decoder's input one type instead of two.

## 3. Decisions for the owner

1. **Is the categorical link a goal?** L1-L3 stand without it. L4 reopens D1 in part (route and `Br` were declared historical and quarantined in B6) by making the
   plan the source of `ThreadedComposed`. Recommendation: do L1-L2 now, run P1-P3, then decide on L3-L4 from the evidence.
2. **No shims, mechanical test churn.** Accept rewriting about 160 + 101 test lines rather than adding compatibility constructors. Recommendation: yes.
3. **Naming.** Keep `BlockStep` (least churn) rather than renaming to `LocalStep`.

## 4. Probes before committing to L3-L4

| # | Question | Kind, cost | Decides |
|---|---|---|---|
| P1 | Do `RawPlanBlock` and the outer plan (`Graph.lean`'s `RawEvalPlan`) have the same fields (sigs, inputs, steps, outputs) so one `Diagram G` covers both? | read-only, S | include L3 |
| P2 | Which conjuncts of `ThreadedComposed.WellFormed` (`Bridge/Realize`) does `checkStepGraph` already guarantee, and which need extra plan facts? | read-only, S | whether `shape` is total on checked plans |
| P3 | Can `shape` be written for `assign`/`pointwise`/`axiswise`/`scatter` and agree (`#guard ==`) with the DSL route's `ThreadedComposed` on 3-4 existing fixtures (attention, a scatter, a nonlinearity)? Where does it lose or need information (degree weaves, reindexing matrices from `TermPlan` positions)? | spike in a worktree, M | whether L4 is feasible at all |

L1 and L2 need no probe: they are type-level, golden is the oracle (`golden.sh check` must stay EMPTY over 3907), and the plan/JAX tests are the behavioural net.

## 5. Staging and gates

| Step | Size | Gate |
|---|---|---|
| L1 coproduct + `ports` | M | `full-build.sh` ALL GREEN, golden EMPTY, live manifests re-anchored (many target `Eval/Plan/*`), law mutants 11/11 |
| L2 `Located` | M | same; plus a fixture per `Loc` shape so a wrong path fails |
| P1, P2 | S each | findings appended here |
| P3 | M spike | findings appended here; stop if `shape` needs payload the plan lacks |
| L3, L4(1)-(2) | S-M each | only after P1-P3 |

## 6. Not in scope

Dependent slots (`Fin sigs.size`), storage-kind indexing of `CheckedEvalPlan`, `BoolExprF` and a `Semantics.Plan` rewrite: review 03 measured each as not paying now (items (e), (f), (h)).
The front-end items filed under D4 (`Decl` as a record, merging `Stmt.assign`/`Stmt.scatter`, a typed binding stage) are separate and not examined here.
