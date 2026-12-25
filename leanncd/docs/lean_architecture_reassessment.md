# Lean tensor logic: post-refactor architecture reassessment

Assessed on 20 December 2026 against `92563314d3eeeb700c3e0a007a69b8518c9b50f7`.
Baseline: `097db840`, the commit assessed in
[the original architecture assessment](lean_architecture_assessment.md).
Completion evidence: [the refactor program](refactor_program.md).
Also considered: [the newly drafted plan-IR design](plan_ir_design.md), which is a proposal, not implemented code.

## 1. Executive judgment

**The cleanup has substantially improved the foundation. It has not merely rearranged the same complexity.**
Several decisions now have identifiable owners, scans have meaningful analysis/emission boundaries,
checked construction is stronger, target printing is separated from lowering, and verification has
acquired mechanisms rather than relying entirely on conventions.

The original diagnosis was "not badly designed, badly owned." That is no longer the best headline.
The remaining architectural problem is **uneven strength across boundaries**:

- Within Lean, a caller gets checked plans, explicit precision guards, and carefully preserved execution order.
- Across the Python export boundary, some of those contracts disappear.
- Around the checker, private construction establishes a useful implementation discipline, but not a theorem
  connecting admission to independently stated invariants or execution.
- The categorical and semantic specifications remain separate from the production plan. Their quarantine is
  an improvement in honesty and dependency management, not progress toward verified compilation.

**Recommendation:** do not start another broad cleanup program. Concentrate on a small number of contracts:
the exported executable interface, automated construction-boundary tests, a genuinely sound wiring specification,
and a cleaner raw-IR dependency layer. Build categorical reasoning on those contracts, not on the historical route.

### Answers to the central questions

| Question | Judgment |
|---|---|
| Has safety improved? | Yes: stronger construction boundaries, shared admission decisions, precision guards, causal-write evidence, and better regression mechanisms. End-to-end safety is weaker than Lean-local safety. |
| Has elegance improved? | Yes: the major procedures now express phases rather than interleaving every concern. The improvement is decomposition and ownership, not dramatic code shrinkage. |
| Has cleanliness improved? | Yes: dead code, harnesses, print-only audits, and misleading default-build dependencies were removed or relocated. Considerable historical prose remains. |
| Is extension easier? | Yes for a new sort, carrier implementation, statement-emission case, or target-record field. Less so for a new execution effect, scan policy, or cross-backend guarantee. |
| Should the backend IR be cleaned up? | Selectively. Its local tensor vocabulary is good. Its raw dependency layer, duplicated step dispatch, and interfaces deserve attention. |
| Should it support categorical descriptions? | Yes, as a checked, payload-preserving interpretation of the existing IR. No wholesale categorical re-encoding or revival of the lossy route as execution semantics. |

## 2. Method and confidence

This was a direct source review, not a delegation-based repeat of the nine original reviews. I compared the
baseline and current Git trees, read the completion record, and inspected the current front-end phases,
scheduled validation, sizing, raw/checked plan structures, compiler orchestration, dense workers, scan checking,
JAX support/evidence, typed target records, Python runtime boundaries, and representative tests.

The assessment worktree initially lagged the primary checkout. It was fast-forwarded before conclusions were
drawn, so E9, E11, E12 and the plan-IR proposal are included.

Evidence labels used below:

- **Verified:** inspected in current source or measured deterministically.
- **Executed probe:** ran a bounded computation described explicitly.
- **Recorded:** a result in the refactor program, not re-executed here.
- **Recommendation:** a design judgment, not a demonstrated production failure.

Fresh validation:

| Check | Result |
|---|---|
| Existing build-coverage checker | 552 tracked Lean files; 415 named by libraries, 117 imported only, 8 drivers, 12 allow-listed; 0 unexplained |
| Existing hygiene ratchet | 202 baselined hits in 48 rule/file pairs; no new hits |
| Existing sorry ledger | 14 files, 34 tokens; all accounted for |
| Existing live-manifest checker | 26/26 green; 62 history manifests not examined |
| Python boundary probe | Extra positional input accepted and ignored; missing positional input accepted on a zero-step plan, returning a store containing `None` |

The Python probe executed the unchanged, AST-extracted `run_plan_positional`, `run_named`,
`_require_dtype`, and `_require_scatter_mode` functions with simple tensor stand-ins and the float32
mode. No validation helper was stubbed. It exercised zero-node boundary logic only, not JAX arithmetic.
JAX is not installed in this environment.

**Not re-run:** Lake builds, golden capture, law mutants, numerical JAX runners, or negative Lean elaboration
probes. This is a documentation-only task and this worktree has no built `.lake`; no cold Mathlib build or
dependency installation was initiated. Earlier green stage gates are recorded evidence, not fresh test results.
I did not re-audit every proof body, the frozen indexed-execution experiment, or the historical codec.

## 3. What has substantially improved

### 3.1 Ownership is now visible and useful

The strongest gains are the ones that eliminate competing answers:

- [SortAlgebra](../LeanNCD/DSL/SortAlgebra.lean#L1) owns the contraction operations, identities, destination
  class, and selection policy. The plan's [algebra tables](../LeanNCD/Eval/Plan/Types.lean#L110) derive from it.
  This is more valuable than replacing several tables with another table: consumers now share a semantic decision.
- [The named source prefixes](../LeanNCD/DSL/Compile.lean#L23) own the phase sequence. E12 places state-scatter
  rewriting inside established scan bodies, instead of carrying a marker through earlier languages to recover
  intended scope later. [StateScatter](../LeanNCD/DSL/Pipeline/StateScatter.lean#L63) explains the resulting contract.
- [LHSSlot.view](../LeanNCD/DSL/Ast.lean#L436) and the shared coefficient normalizer make affine placement a
  classification rather than several recognitions. The distinction between UID-sorted coefficients and
  source-order iteration was deliberately retained; it was not averaged away.
- [sizeSchedule](../LeanNCD/Eval/CollectorShape.lean#L64) is the shared sizing boundary for reference and plan
  execution. [validateScheduled](../LeanNCD/DSL/Pipeline/ScheduledValidation.lean#L221) rebuilds authoritative
  data from declarations and statements instead of trusting hand-built cached metadata.
- [emitChain](../LeanNCD/Eval/Plan/Compile.lean#L1035) supplies the shared assignment/nonlinearity tail.
  The top-level, base, and step sites retain their different scope responsibilities.

These are real reductions in future change fan-out. In particular, a new scalar sort should not require
reconstructing its identities independently in the reference evaluator, plan compiler, checker, and scan initializer.
It will still require target/runtime work and meaningful tests; one owner is not automatic backend support.

### 3.2 Scans are substantially more intelligible

[finalizeScans](../LeanNCD/DSL/Pipeline/Structural.lean#L924) now invokes analysis, ordered checks, and assembly.
[compileScan](../LeanNCD/Eval/Plan/Compile.lean#L1460) orchestrates source analysis, base emission, step emission,
write checking, and assembly. Persistent-state facts live together rather than in parallel arrays.

The decomposition respects a difficult existing contract: first-error precedence. Some read-availability checks
remain in emitters because moving them earlier changes which defect a two-defect program reports.
That is a justified boundary, not an incomplete application of "all checks belong in analysis."

[CheckedWrite](../LeanNCD/Eval/Plan/Scan.lean#L481) makes accepted write geometry available to execution.
The runner commits through classified coordinates, rather than reinterpreting raw affine placement.
This is a good example of a checked view that removes work and constrains interpretation.

The causality argument is still demanding, but now exposes its actual dependencies:
[block provenance](../LeanNCD/Eval/Plan/Block.lean#L155), capture/input separation, non-overwrite, and assignment
inspection together rule out nonlinear laundering of a captured-state read.
That explicit argument is better than a locally plausible guard with an unstated global premise.

### 3.3 Construction and precision boundaries are stronger

[PreparedPlan.ofParts](../LeanNCD/Eval/Plan/Prepared.lean#L231) is now the only public prepared-plan builder.
It checks the sidecar against the plan's own input and publication slots. A mismatched sidecar is refused at
construction, rather than being a representable object that every execution door must reject correctly.

[Carrier](../LeanNCD/Eval/Plan/Carrier.lean#L36) and the shared `runDense...Of` cores consolidate traversal while
preserving native Float32 arithmetic. [runDensePlanOf](../LeanNCD/Eval/Plan/EvalPlan.lean#L289) guards precision
before arity or store work. This is a useful, bounded abstraction, not a generic backend framework.

The independent reference evaluator remains independent where its value computation matters. Sharing the
classification and sizing rules has not replaced its gather, scatter, contraction, and scan loops with the plan worker.
That independence remains worth protecting.

### 3.4 JAX emission has a much better shape

The pipeline is now visibly:

```text
checked plan -> fallible lowering -> PlanRec -> total encoding -> PyLit printing
```

[PlanRec](../jax_emit/PlanRec.lean#L1) owns record keys and compatibility quirks;
[the renderer entries](../jax_emit/EvalPlanCodegen.lean#L891) merely print lowered records.
[Tables](../LeanNCD/Eval/Plan/Tables.lean#L1) owns target-neutral coordinate tables.
Tests and fixtures no longer live inside the main generator body.

This separates semantic refusal from string construction, reduces accidental format drift, and makes target
data inspectable before printing. It also keeps integer geometry independent of JAX's out-of-bounds conventions.

### 3.5 Verification and quarantine are tangible improvements

[full-build.sh](../scripts/full-build.sh#L1) now covers named libraries, drivers, coverage, live anchors,
hygiene, sorry accounting, and the sort fence.
[golden.sh](../golden/golden.sh#L1) supplies a separate preservation gate over 3,897 Lean entries plus 10 driver hashes.
[The law tests](../test/Laws/LawsTest.lean#L1) reject vacuity as well as counterexamples.

The categorical stack is no longer implied by `import LeanNCD` to be an executable foundation.
Its libraries remain built by the full gate. The semantic harness moved to tests, and a local import-closure
walk confirmed that `LeanNCD.Semantics` reaches no `LeanNCD.Eval` module.
The default root does not reach `Base.Br`.

E9 removed obsolete diagnostic branches. E11 deliberately retained the historical codec's total decode because
there is no consumer warranting proof churn. Those decisions are sensible scope control, not unfinished cleanup.

### 3.6 Honest size accounting

These are physical lines, including comments, counted from tracked files in the two Git trees.
They are not complexity scores.

| Area | Baseline | Current | Interpretation |
|---|---:|---:|---|
| All `LeanNCD` Lean files | 37,448 | 34,342 | Down 3,106 lines, about 8.3%; largely subtraction and relocation |
| DSL | 6,094 | 5,584 | Down 510 |
| Reference Eval, excluding Plan | 2,823 | 2,868 | Up 45 |
| Eval/Plan | 7,980 | 8,121 | Up 141: stronger structure did not shrink the backend overall |
| Semantics | 15,769 | 12,999 | Down 2,770; harness relocation is not deletion of system functionality |
| Lean test tree | 67,088 | 70,590 | Up 3,502, including relocated harnesses and new guards |
| JAX Lean files, including drivers/tests, with old/new paths reconciled | 11,634 | 11,837 | Up 203; the large rename is not new implementation volume |

The original `compileScan` declaration/body occupied 590 lines; the current orchestrator occupies 8.
`finalizeScans`' current declaration/body occupies 4. **These are orchestration measurements, not claims that
scan compilation or finalization now takes only a few lines of implementation.**
The containing compiler decreased only from 1,909 to 1,816 lines; Structural from 1,447 to 929; Scan grew
from 1,005 to 1,063. The program's earlier 9/6 figures used different counting boundaries.

The recorded carrier timing probe found no material elaboration penalty. Recorded cold-build measurements
also improved, but were not controlled enough to claim a precise percentage speedup here.

## 4. Important remaining improvements beyond the parked-item list

These are the main new priorities or new formulations of a remaining structural risk.
They are not authorization to implement them during this assessment.

### N1. Carry the checked executable interface across export

**Verified; positional arity also demonstrated by an executed probe. Priority: high.**

[The Lean graph runner](../LeanNCD/Eval/Plan/EvalPlan.lean#L301) checks input arity and shapes.
[The named adapter](../LeanNCD/Eval/Plan/Adapter.lean#L92) also checks storage kind, defined-name conflicts,
required bindings, and concrete shapes/storage.

[run_plan_positional](../jax_emit/evalplan_affine_runtime.py#L743) instead binds inputs with `zip`.
For a valid all-input, zero-node plan with one input slot:

```text
two supplied inputs -> success, second input ignored
zero supplied inputs -> success, returned store contains None
```

This does not depend on JAX arithmetic or on malformed emitted plan data. A later node may fail when it reads
an absent input, but a zero-step plan exposes the success-shaped boundary failure directly.

There is a broader architectural mismatch:
[PlanRec's outer interface](../jax_emit/PlanRec.lean#L89) does not retain tensor signatures or storage kind.
Python checks that tensors agree with the *caller's* dtype, not with the Lean plan's specialization.
Input shape validation cannot be equivalent to Lean's because that interface metadata was discarded.
The emitter even documents [caller-supplied dtype](../jax_emit/EvalPlanCodegen.lean#L816).

Do not call that documented dtype convention an undiscovered precision bug. It is a deliberately weaker
contract, and one that is unsuitable if exported plans are to be dependable reusable executables.
Likewise, accepting unrelated extra *named* inputs may be intentional; positional truncation is a separate issue.

**Status (2026-12-25): the arity half is done.** `run_plan_positional` now refuses a wrong input count
before binding, and `evalplan_affine_smoke.py` pins missing and extra inputs on a graph plan and on a
zero-node plan. The signature and carrier contract is parked, with its trigger, in
[`refactor_program.md`](refactor_program.md#7-parked-register-not-part-of-the-stages-until-the-owner-says-so).

**Smallest next step:** pin positional arity failure, including zero-step plans, and validate before binding.
Then decide whether exported plans are checked specializations or caller-parametric programs.
For checked specializations, retain an explicit input signature and carrier contract in the export and enforce it
at positional and named entries. This changes emitted bytes deliberately; it is not an empty-golden refactor.

### N2. Automate the construction fences that safety depends on

**Verified. Priority: high; small scope.**

[CheckedPrivacyTest](../test/Eval/Plan/CheckedPrivacyTest.lean#L16),
[BlockTest](../test/Eval/Plan/BlockTest.lean#L332),
[ScanTest](../test/Eval/Plan/ScanTest.lean#L2051), and
[ExecutableTest](../test/Eval/Plan/ExecutableTest.lean#L24) still describe negative construction tests as manual
checks and leave the forbidden constructions commented out.
Making a constructor public does not make these positive tests fail.

The repository now has a working counterexample to the old claim that there is no usable refusal harness:
[check-sort-fence.py](../scripts/check-sort-fence.py#L1) executes negative snippets against the real type,
requires the intended refusal, and includes positive controls.

**Status (2026-12-25): done.** `check-sort-fence.py` has a second probe group. Each of the 14
`private mk ::` structures (the checked plans, `PreparedPlan`, the JAX kernel/executable,
`CheckedScheduledProgram`, `PhysicalRouteProgram`) must refuse a structure update with a "private"
error beside an identity neighbour, and a new `private mk ::` structure that is not probed fails the
script. Making each of the 14 constructors public flipped its probe to FAIL. The comments in
the four test files now point at the fence; the commented-out lines stay commented out.

Extend that existing mechanism to the checked construction boundaries, including PreparedPlan. Do not create
a second framework. Require a deliberate removal of each privacy restriction to fail the corresponding probe.
For the raw-only evidence records this guards against an actual unchecked-construction door; for records also
carrying propositions it guards the stated API discipline.

This is a more worthwhile safety improvement than removing redundant prepared-binding checks first.
The latter is already parked; the former tests the assumption that makes the latter redundant.

### N3. Specify the wiring kernel before treating it as a categorical certificate

**Verified source-level witness, not a production-plan failure. Priority: high for formalization.**

[checkStepGraph](../LeanNCD/Eval/Plan/Block.lean#L112) is genuinely shared.
However, its destination loop tests every destination against the pre-node availability array, and only
marks destinations after the entire node has passed. A generic node with:

```text
n = 1; inputs = [];
destinationSlots = #[0, 0];
contextCheck = ok; sourceCheck = always ok; localCheck = ok
```

passes that implementation. The repeated destination is not detected within the same node.
This is a direct source-level witness; it was not executed through Lean here.

Current production steps are protected: local steps have one destination and
[checkScanCore](../LeanNCD/Eval/Plan/Scan.lean#L782) rejects duplicate state destinations.
Therefore this is **not evidence that a current CheckedEvalPlan can double-publish a slot**.
It is evidence that a theorem about the generic helper needs stronger premises than the draft assumes.

There is another premise: `sourceCheck` is a caller-supplied function, so a generic helper theorem cannot
infer read availability from `ok` without a contract tying that function to the node's actual reads.

State an independent `WiringValid` proposition and prove success implies it, with explicit
per-node destination uniqueness and source-check soundness hypotheses. Alternatively, make those facts
data owned by the wiring checker. Do not define validity merely as "the existing checker returned true."
Keep local numerical admission and the scan-specific causal argument separate.

### N4. Make the raw vocabulary genuinely upstream of interpretation

**Verified; the original review noticed the issue, but the completed stages did not remove it.
Priority: medium, and especially relevant before IR retyping.**

[RawStep](../LeanNCD/Eval/Plan/RawStep.lean#L2) imports Plan.Nonlin to obtain the two raw nonlinear node records.
[Nonlin](../LeanNCD/Eval/Plan/Nonlin.lean#L1) also contains checked evidence, checkers, and workers, and imports Carrier.
A local import-closure walk found that importing the supposedly raw `Graph` reaches 13 Eval modules,
including Plan.Carrier.

This is not a dependency cycle or demonstrated runtime defect. It is an inversion of architectural ownership:
an IR analysis, serializer, or formal interpretation acquires numerical worker dependencies just to name a node.

Move only the raw nonlinear vocabulary and its required elementary instances into the raw layer.
Leave checked construction and workers downstream. Require the raw graph's import closure to exclude Carrier
and dense/nonlinear implementation modules. This is a measurable dependency improvement, not file splitting
to reduce a line count.

### N5. Make the verification claim match the execution boundary

**Verified. Priority: medium.**

[The full gate](../scripts/full-build.sh#L57) runs Lean generators, not the Python numerical runners.
It checks live mutation anchors and locations, not current mutant kills.
Golden preservation is a separate command, not part of that script.
These distinctions are acknowledged in records, but "ALL GREEN" can still be interpreted too broadly.

**Status (2026-12-25): done.** `full-build.sh` ends every run with a scope block (native build and static
checks only; golden, JAX execution and mutant kills are named as not covered, and whether the lean drivers ran),
and `golden/README.md` states that `plan32` is structure while values run through the binary64 path.

The parked register already notes the missing JAX environment. The additional architectural recommendation is
to make the distinction durable: report native-build, emitted-byte, and target-execution results separately.
When the target runtime is touched, require a small numerical target gate covering both precisions and the
affected operation family; no need to rerun every large corpus after documentation changes.

Similarly, extend preservation observations to successful binary32 *execution* where needed:
[GoldenCapture](../golden/GoldenCapture.lean#L50) captures binary32 plan structure but runs native values through
the binary64 path. Existing Float32 tests remain valuable; a plan32 hash is not a substitute for them.
Do not inflate the 3,907 hashes into 3,907 cross-precision numerical checks.

### N6. Account for emission cost before constructing full tables

**Verified complexity; recommendation, not a measured performance regression. Priority: conditional/medium.**

[buildFactorTable](../LeanNCD/Eval/Plan/Tables.lean#L50) enumerates the complete iteration box per factor.
[lowerScanNode](../jax_emit/EvalPlanCodegen.lean#L817) enumerates all step contexts and constructs stacked tables.
Thus target-data size scales with the product of context, output, and reduction extents, not merely with
source program size. A compact contraction can generate very large static arrays.

The two-million-entry printer regression was fixed in D6. That established printer stack safety, not a bounded
cost contract for lowering, allocation, or target compilation.

Before a scalability feature or larger workloads depend on this path, add a deterministic entry-count estimate
and measure practical limits. If a bound is necessary, refuse explicitly before materialization; do not silently
choose einsum, fast scatter, or another numerical semantics. A future compact affine target can coexist with
the ordered reference representation, but would need its own refinement evidence.

## 5. The backend IR: what to keep and what to change

### Keep the semantic core

[AssignPlan and TermPlan](../LeanNCD/Eval/Plan/Kernel.lean#L119) already expose the right structure:

```text
context/output/reduction positions
  -> affine pullbacks and ordered read/predicate factors
  -> ordered factor product
  -> ordered reduction
  -> ordered term combination
```

Scatter adds a distinct destination shape and ordered pushforward. Scan adds explicit histories,
captures, base/step blocks, writes, and policies.
These are semantic distinctions, not historical clutter.
In particular, the stored positional partition preserves multiplicity even when an affine coefficient cancels to zero.

Do not replace this with opaque generated kernels, dependent slots everywhere, a universal backend class,
or a second feature-rich "categorical IR" that drifts away from executable plans.

### Clean the seams, not every constructor

The [local/scan coproduct proposal](plan_ir_design.md#l1-one-generator-signature-one-coproduct) is reasonable
if it actually lets outer and block checkers reuse local dispatch and evidence.
Replacing four flat constructors with four nested constructors alone is not the gain.
Preserve non-nesting as a type fact and preserve the stronger nonlinear provenance rule inside blocks.

A port summary is useful for interface analysis, but plain `reads : Array TensorSlot` cannot replace detailed
read validation: the [current checker](../LeanNCD/Eval/Plan/EvalPlan.lean#L218) needs original term/factor locators.
Use one detailed read enumeration from which a port summary can be derived, or keep the detailed path explicitly.
Do not flatten away the information that then has to be reconstructed for diagnostics.

The real distinction between [RawEvalPlan](../LeanNCD/Eval/Plan/Graph.lean#L18) and
[RawPlanBlock](../LeanNCD/Eval/Plan/RawStep.lean#L141) is not just their generator parameter:
the block has context and explicit outputs; the outer graph has neither explicit outputs nor the same
nonlinear-source policy. PreparedPlan additionally defines materialization using adjacency and hidden slots.
A common `Diagram G` is therefore a design change, not an already-established equivalence of records.

For compositional reasoning, first define an **ordered checked interface view**:
inputs, outputs, their signatures, and the mapping into slots. Derive it from current checked construction
where possible. Preserve the current all-materialized/intermediate publication contract unless explicitly changing it.
Do not fuse assignment/nonlinearity merely to obtain that interface; D10 was deferred.

## 6. Categorical reasoning that would actually strengthen the foundation

**Yes: the production plan can support a categorical description. The useful description preserves payload
and states its semantic model and observation relation.**

### 6.1 Start with three distinct claims

1. **Typed wiring:** generators with explicit ordered ports, composition by valid slot reindexing, and tensoring
   over disjoint interfaces. Prove the wiring checker establishes the required facts.
2. **Local semantics:** affine reads as pullbacks; contractions/scatters as ordered folds/pushforwards; unary and
   nonlinear operations as generators with their actual domain behavior.
3. **Iteration semantics:** a bounded causal history construction with explicit base overlay and immutable
   pre-step snapshots. Prove properties of this construction, not arbitrary feedback equations.

The existing [Collection](../LeanNCD/Semantics/Collection.lean#L8) has useful exact-carrier pullback/pushforward laws.
It can supply prior art, but its `AddCommMonoid` sums are not the Float worker's ordered folds.
Reuse mathematical lemmas under their hypotheses, not their conclusions under a different model.

### 6.2 A DAG with sharing is not merely a free SMC on the operation nodes

The draft's categorical claim needs correction. A slot can be read by several later nodes, and a produced slot
can be omitted from an eventual output interface. A free symmetric monoidal category on ordinary operation
generators does not supply that fan-out/discard implicitly.

Represent those structural operations explicitly, or choose an appropriate copy/discard diagram calculus.
The historical [Br syntax](../LeanNCD/Base/Br.lean#L43) already contains per-wire copy and deletion, so the
concept is not foreign to the repository. That does not mean its old shape-only generators are an adequate
semantics for the production plan.

Nor does single assignment eliminate sharing: it makes producers unambiguous, not consumers linear.
Specify the copying/aliasing policy rather than inferring it from SSA.

### 6.3 Name the laws that do *not* hold for the operational model

- **Float arithmetic is ordered.** Reassociation, distributivity, permutation of colliding scatter folds,
  or flattening nested reductions is not generally bit-preserving.
  [Dense's three folds](../LeanNCD/Eval/Plan/Dense.lean#L147) make these distinctions explicit.
- **Boolean-tagged tensors are real-carrier min/max**, not a Boolean logic quotient. Non-binary values,
  NaNs and signed zeros matter. Boolean-algebra identities cannot simply be imported.
- **Definedness is strict.** [The semantic contract](../../papers/semantics/tensor_logic_semantics_part_iii.md#L200)
  requires a complete successful array before selection. [Dense](../LeanNCD/Eval/Plan/Dense.lean#L167) evaluates
  factor values before folding; a false Iverson factor does not license skipping an undefined unary read.
- **Errors are observations.** Reordering two independent failing computations can change the first reported
  error. A symmetric tensor interpretation cannot preserve that ordered diagnostic observation without
  additional restrictions or a coarser equivalence.
- **Scans are bounded, policy-specific histories.** Do not assume the axioms of a general traced category,
  a floating fixpoint solver, or a parallel scan.

Use an exact total model when proving algebraic identities, an ordered machine model when proving execution,
and an explicit partial/error model for domain-sensitive rewrites. State when an equivalence ignores diagnostics
or assumes both sides succeed. In particular, discarding an unused partial computation is not automatically
semantics-preserving.

### 6.4 Prefer a short proof ladder over connecting all three towers

The highest-return next formal results would be:

1. An independent wiring invariant, with a success theorem for the production wiring checker.
2. Coordinate/table lemmas: lengths, bounds, ordering, and equality of table lookup to checked affine gather.
3. An ordered assignment semantics and a worker refinement result, preserving the three nested fold orders.
4. A scan-history invariant: each permitted read sees an already-established cell or the correct initializer,
   writes stay in range, and base/step commits implement the stated history policy.

This ladder can begin without translating the entire production plan into `Semantics.Plan` or restoring the
historical route. A proof of general source compilation or JAX numerical correctness is a later, larger claim.
Private constructors alone do not prove any of these theorems; neither does a proposition defined as a
Boolean validator's result being true.

For JAX, distinguish structural table correctness from numerical agreement. The actual
[affine renderer](../jax_emit/EvalPlanCodegen.lean#L856) handles scans and nonlinear nodes without routing them
through the assignment-only JaxExecutable candidate language.
[ExecutionEvidence](../LeanNCD/Eval/Plan/Executable.lean#L110) is therefore not a universal certificate for
everything that can be emitted. Its `valid` proofs establish specified candidate checks, not equivalence to XLA.
[The runtime](../jax_emit/evalplan_affine_runtime.py#L137) also explicitly leaves unary-domain violations
unchecked and promises only tolerance agreement for transcendental/nonlinear operations.

## 7. Corrections to the current plan-IR proposal

The proposal points toward useful work, but should not be executed unchanged.

| Proposal claim | Required correction |
|---|---|
| L1-L2 are type-level, so golden must remain empty | Golden records `repr RawEvalPlan` and rendered error shapes. `.local (.assign ...)` and Located errors change those observations. Separate representation fingerprints from value/target-byte observations, and authorize a narrowly explained snapshot change after preservation checks. |
| A ports accessor replaces per-kind facts | Preserve detailed read locators and block-specific provenance; require a measured reduction in checker/evidence duplication, not only a shorter sum declaration. |
| Both graphs already fit the same Diagram fields | The outer raw plan has no outputs/context field. Explicit output interfaces need an agreed derivation and contract. |
| checkStepGraph directly guarantees unique writes and valid reads | Supply within-node uniqueness and source-check soundness premises, or have the kernel own those checks; see N3. |
| SSA gives a free SMC on generators | Account explicitly for fan-out and discard; SSA does not imply linear use. |
| A shape projection factors the old realization | It may produce a new shape certificate, but agreement with the old route is neither automatic nor a correctness theorem. The old route refuses/erases constructs the backend handles. |
| Shape could be faithful | A payload-forgetting projection cannot be faithful for full computational meaning: differing algebras, unary operations, or predicates can have the same shape. Seek typedness or restricted structural agreement instead. |

The proposal's estimated churn is not a reliable effort bound until direct constructor uses, `Repr` pins,
private-name access in tests, and live mutation targets are inventoried. That inventory should happen when
the specific change is authorized, not as another comprehensive plan now.

## 8. Existing parked work: disposition, not a renewed backlog

I would not reopen the following merely because they remain recorded:

- Historical codec hardening, CSharp/unused math deletion, or completion of categorical sorries: no current
  execution consumer justifies the churn.
- Test sub-libraries, a scan-test matrix reshuffle, whole-tree module conversion, or more build-thread tuning:
  the measured premises did not support their cost.
- Moving the frozen semantic oracle's carrier types, merging its sibling harnesses, or rewriting the indexed
  experiment: no immediate foundation benefit.
- Fusing assignment/nonlinearity and redesigning all diagnostics at once: these are independent of the
  highest-priority safety seams.

Some parked items remain good local follow-ups when an adjacent feature needs them: the shared write parser,
redundant prepared-sidecar checks, and explicit publication interfaces. They should not crowd out N1-N3.

Documentation still has stale bodies under corrected banners:
[the root module header](../LeanNCD.lean#L1), [the program status paragraph](refactor_program.md#L3),
and the append-only [missing-functionality inventory](../../papers/backend_missing_functionality.md#L135)
can mislead a newcomer. This is known hygiene debt. Do not treat those old lists as the current capability
specification or turn their repair into another large code refactor.

## 9. Recommended next commitments

This is prioritization, not an implementation plan.

| Order | Commitment | Completion evidence |
|---|---|---|
| 1 | Close positional export-boundary truncation; decide the exported signature/precision contract | Missing/extra input tests fail before execution, including empty graphs; wrong shape/precision tests follow the chosen contract |
| 2 | Automate checked-constructor negative probes using the existing fence mechanism | Each relevant privacy-removal mutant is detected; positive controls remain green |
| 3 | Clean the raw nonlinear dependency seam | Raw graph import closure excludes Carrier/workers; native values and target bytes unchanged |
| 4 | Specify and prove the production wiring contract; then choose the smallest useful step/ports retyping | Non-tautological invariant theorem, within-node duplicate witness covered, detailed locators and block provenance preserved |
| 5 | Add payload-preserving categorical interpretation and local refinement lemmas incrementally | Explicit interfaces and model assumptions; one useful preservation theorem tied to actual production code |
| On demand | Bound static emission cost and run a numerical target gate | Measured entry-count/cost limits, explicit refusals, and actual JAX execution evidence for affected paths |

**Bottom line:** the refactor succeeded at making this a more maintainable system. The next foundation investment
should make its strongest claims true at every boundary and expose its invariants to independent formal reasoning.
The existing backend IR is a good place to do that. A payload-preserving semantic interpretation of it is promising;
another shape-only categorical presentation, or a large re-encoding undertaken before these contracts are settled,
would repeat the separation that the cleanup has just made explicit.
