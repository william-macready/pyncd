# Lean tensor logic: independent architecture assessment

Reviewed against commit `097db840` (14 December 2026). Written as the basis for future framing and refactoring slices.

The [post-refactor reassessment](lean_architecture_reassessment.md) reviews what the program accomplished
against the 20 December 2026 tree, with new priorities and a backend-IR/categorical-reasoning recommendation.

> **The work program that follows this assessment is [`refactor_program.md`](refactor_program.md)**: the ordered stages (A safety net, B subtract, C one owner per decision, D structure, E decision-gated), their gates, the owner decisions taken so far, and baseline-versus-target metrics. Read this document for the evidence and the reasoning; follow that one for what to do next and in what order.

This is an **independent** second review. It was produced without reading the earlier GPT review
([`lean_architecture_review_gpt.md`](lean_architecture_review_gpt.md)) until the nine section reviews were
finished; [§6](#6-comparison-with-the-gpt-review) compares the two. Nothing in the review itself was built or executed (builds were forbidden for the
reviewers); the probes of [§9](#9-probes-run-in-stage-a0-each-settled-an-unverified-claim) were run afterwards, in Stage A0, and corrections are marked below. Every finding carries a verification tag in its appendix report: **[verified]** means the reviewer
read the code and checked, **[suspected]** means inference. I re-checked the headline counts myself ([§0](#0-how-this-was-produced-and-how-far-to-trust-it)).

## 0. How this was produced, and how far to trust it

Nine reviewers (seven on Opus, two on Sonnet) each took one section of the Lean code under a shared brief
([`architecture_review/00-method.md`](architecture_review/00-method.md)). Each read the code rather than the docs, measured
duplication with grep/wc, and wrote a report with: map, what is wrong, category-theoretic restructuring,
prioritised improvements, a "leave alone" list, docs drift and open questions. The reports are preserved verbatim (apart from short, dated "A0 outcome" notes under the findings that the Stage A0 probes tested) as
evidence appendices (file:line references are valid at `097db840` only):

| # | Section | Appendix |
|---|---|---|
| 01 | Front end: syntax, elaboration, binding, structural validation, collection | [`01-frontend.md`](architecture_review/01-frontend.md) |
| 02 | Scheduling, routing (the categorical presentation), source rewrites | [`02-routing-rewrites.md`](architecture_review/02-routing-rewrites.md) |
| 03 | Sizing, shape inference, EvalPlan IR and its checker (scans excluded) | [`03-backend-ir.md`](architecture_review/03-backend-ir.md) |
| 04 | Scans | [`04-scans.md`](architecture_review/04-scans.md) |
| 05 | Lean numerical interpreters | [`05-interpreters.md`](architecture_review/05-interpreters.md) |
| 06 | Categorical foundations and the realization bridge | [`06-categorical-base.md`](architecture_review/06-categorical-base.md) |
| 07 | Formal semantics tower | [`07-formal-semantics.md`](architecture_review/07-formal-semantics.md) |
| 08 | Lean-written JAX lowering and rendering | [`08-jax-emission.md`](architecture_review/08-jax-emission.md) |
| 09 | Tests, experiments, spikes, build organisation | [`09-tests-build.md`](architecture_review/09-tests-build.md) |

A tenth reviewer (documentation inventory of `papers/` and the per-directory AGENTS files) did not finish; see [§11](#11-documentation-plan).

**Spot checks I ran myself on the current tree** (all confirmed):
`compileScan` is one function spanning `Compile.lean:922-1512` (~590 lines); `AxisSpec.kind` has exactly two
production readers (`Structural.lean:968,970`); `recurMorphism`/`scanPre` have 125 mentions in `LeanNCD/` and
`experiments/`; nothing under `LeanNCD/` outside `Semantics/` imports `LeanNCD.Semantics`; no file in `Eval/` or `DSL/`
imports `Base.Br`, `Base.St` or `Bridge.*`. **Not run during the review:** any build, any test, any divergence between the
reference evaluator and the plan worker. Stage A0 later ran the probes ([§9](#9-probes-run-in-stage-a0-each-settled-an-unverified-claim)): `AxisKind` is confirmed dead, and no divergence between the reference and the plan exists on any admitted scan.

## 1. Verdict

**The code is not badly designed; it is badly *owned*.** The explicit, inspectable intermediate languages
(`ScheduledProgram`, `RawEvalPlan`, private-constructor evidence, a Lean-written target-data emitter) are the right
architecture and should stay. What went wrong during the many slices is that each new feature added a *copy* of an
existing decision instead of calling its owner, and left its history in the comments. Four patterns account for most
of the clutter:

1. **One decision, many owners.** The semiring of a statement is chosen in 4 places with 2 priority orders and
   recognised from field shapes in 3 more ([\[03 F1\]](architecture_review/03-backend-ir.md), [\[05 §2.3\]](architecture_review/05-interpreters.md#23-the-semiring-is-encoded-six-ways-and-the-semiring-x-carrier-product-is-enumerated-by-hand-verified), [\[08 F3\]](architecture_review/08-jax-emission.md)); a scan's refusals are written in up to four
   modules with 8 error constructors mirrored by name ([\[04 F2\]](architecture_review/04-scans.md)); the sort→initial-value table is written 4 times
   ([\[04 F6\]](architecture_review/04-scans.md)); statement emission is copied 3 times ([\[03 F3\]](architecture_review/03-backend-ir.md), [\[04 F3\]](architecture_review/04-scans.md)); the compile phase list is written 6 times ([\[02 F5\]](architecture_review/02-routing-rewrites.md));
   adding a nonlinearity touches 8 Lean files while the checklist lists 2 ([\[05 §2.4\]](architecture_review/05-interpreters.md#24-adding-a-nonlinearity-touches-8-production-files-only-one-of-which-is-the-documented-one-verified-by-grep-of-geluleakyrelul2normalize)).
2. **Two large parallel worlds that the compiler never touches.** About 20k of the 37k library lines (55%) have no
   theorem and no import path from the compile pipeline: the categorical presentation (`Base/Br`, `St`, `Core`,
   `Algebra`, `Bridge`, ~4.6k lines, one lossy `route` projection feeding it) and the formal semantics tower
   (`Semantics`, 15.8k lines; 103 commits to `Eval`/`DSL` since 2026-11-03 and none to `Semantics`). Plus the nondefault
   `experiments/indexed_execution` (28k lines, frozen since 2026-11-14) that nothing imports ([\[06 F1\]](architecture_review/06-categorical-base.md), [\[07 F1\]](architecture_review/07-formal-semantics.md), [\[09 §1\]](architecture_review/09-tests-build.md#1-map)).
3. **Process residue in the tree.** Comment lines are 46-71% of the main backend files and mostly narrate slices; the
   production library contains ~2,250 lines of differential-test harness, a superseded spike, regression-only code, 9+
   producer-less error constructors justified by a serializer that does not exist, ~460 lines of proofs nobody consumes,
   and 622 print-only `#print axioms` lines ([\[01 F4\]](architecture_review/01-frontend.md), [\[03 F6\]](architecture_review/03-backend-ir.md), [\[07 F3/F4/F7\]](architecture_review/07-formal-semantics.md), [\[02 F9\]](architecture_review/02-routing-rewrites.md)).
4. **Verification gates that are conventions, not mechanisms.** No CI; the default `lake build` does not cover JAX
   emission or `Executable.lean` except through one test; 34 of 87 mutation manifests no longer validate; the sorry ledger is
   a 484-line prose file checked by nothing ([\[09 F2/F3/F5/F8\]](architecture_review/09-tests-build.md)).

**Scans are as tangled as suspected, but the tangle is orchestration, not the IR.** `compileScan` is one 590-line
procedure with 26 mutable variables, 4 parallel state arrays and 79 `getD` defaults; the same refusals are stated in the
DSL rewrite, the reference evaluator, the compiler and the checker; the write geometry is converted to an affine map and
re-recognised three times ([\[04 F1-F4\]](architecture_review/04-scans.md)). The `RawScanPlan` IR itself is already the right shape (a guarded trace) and should not
be rebuilt.

### Verdict on the GPT principle

The principle, quoted from the [GPT review](lean_architecture_review_gpt.md):

> *Keep the explicit, inspectable languages. Introduce a few useful checked intermediate views, separate construction from
> interpretation, and make scope, publication, placement, and state-transition boundaries explicit. Use categorical laws to
> specify those boundaries, not to justify a wholesale encoding change.*

**I agree with about 80% of it, and I would restate it as follows.**

- **Agree:** keep the explicit languages; no wholesale tagless-final, indexed or dependent IR rewrite (five reviewers
  independently reached "does not pay" on indexed IR, kind-indexed evidence, a generic catamorphism record and dependent slots);
  separate construction from interpretation (this is the JAX `lower | encode | print` split and the scan `analyze | emit`
  split); categorical laws as specifications, not encodings.
- **Amend 1, subtract first.** The principle is about *adding* views. In this tree the cheapest and safest improvements
  are *deletions and relocations* ([§7 Wave 1](#wave-1-subtract-and-relocate-behaviour-preserving-s-m)), and several of them remove the very couplings that make the structural
  refactors expensive (e.g. the unconsumed proof block that forces `Structural` to import `Eval.Contract`; the harness that
  makes `Semantics` import the backend).
- **Amend 2, name the real defect pattern.** "Checked intermediate views" is a means. The defect is *a classification decision
  with several owners*. The remedy is: one total function into a sum type (parse once), consumed everywhere else
  (`SlotPlacement`, `SortAlgebra` owning its zero/algebra/combine, `StateInfo`, `AdmittedStmt`). Records are only useful where
  they carry such a classification. **Enforcement (spike, 2026-12-16):** a classification stays owned only if its constructor is private and its
  eliminator is a single record of per-case data; otherwise any file can `match` on it again. Even then, comparisons against
  the constants slip through the type checker, so a lint (program A5) is part of the remedy, not an extra.
- **Amend 3, "explicit boundaries" only where reconstructed twice.** Scope, publication, placement and state boundaries
  deserve types where today two modules reconstruct them by convention (publication by instruction adjacency, capture order, the
  `""` base-axis placeholder). Elsewhere the boundary is already adequate and a wrapper would be ceremony.
- **Amend 4, decide the role of the two parallel worlds before polishing either.** The principle is silent on them. They are
  more than half of the library. Whether they are specification-plus-oracle, a path to a verified compiler, or history
  decides whether the right action is to *quarantine*, *connect* or *delete* ([§8](#8-decisions-needed-from-the-owner), D1-D2, D7).
- **Amend 5, laws as executable tests are the best use of category theory here.** Where the categorical perspective changes
  correctness (not just vocabulary) it is as metamorphic tests on the existing evaluator, not as types ([§5](#5-the-categorical-perspective-what-earns-its-keep)).

**Amended principle:** *Keep the explicit languages. Give each classification exactly one owner and consume it as a sum type.
Subtract what no execution path or proof consumes before adding structure. Make a boundary explicit only where it is currently
reconstructed in two places. Use categorical structure to name existing structure (Kleisli, traversable, free-target/fold,
simulation) and as laws-as-tests, never as an encoding change. Decide the role of the parallel towers first.*

## 2. The system as it is

| Track | Where | Lines | Role |
|---|---|---:|---|
| Executable pipeline | `DSL/` 6.1k, `Eval/` 10.8k, `Exec/` 0.2k, `Base/SizeExpr` | ~17k | surface → named AST → UID binding → collect/schedule → positional EvalPlan → checked plan → Dense interpreters |
| Formal semantics | `Semantics/Source` 7.2k, `Semantics/Plan` 6.1k (incl. `ScanHistory` 2.1k), core 2.1k, spike 0.4k | ~15.8k | typed semantic language, reference machine, plan-language simulation proofs, 4-leg differential harness |
| Categorical presentation | `Base/{Br,St,...}`, `Core`, `Algebra`, `Grothendieck`, `Mixins`, `Props`, `Instances`, `Seam`, `Acset`, `Bridge` | ~4.6k | free CD category on string-labelled boxes; `route` → `Br` realisation; ACSet/CSV codec (1.6k) |
| Lean-written JAX emission | `experiments/jax_bridge` (Lean) + `Eval/Plan/Executable.lean` | ~11.6k + 1.1k | checked plan → affine tables → Python text |
| Nondefault research | `experiments/indexed_execution` | 28.1k | categories/functors over witness spans, operational categories |
| Tests | `test/` (220 modules) | 67k | elaboration-time checks: 3,801 `#guard`, 766 `run_cmd`, 540 `#eval`, 402 `theorem` |

The real stage structure of the executable pipeline ([\[03 §2 answers\]](architecture_review/03-backend-ir.md#2-what-is-wrong-or-costly), [\[01 §1\]](architecture_review/01-frontend.md#1-map)): `assignUIDs → resolveDecls → reclassifyIterSlots →
checkReadRanks → checkDtypes → checkScatterNonlin → desugarStateScatter → lowerArith → finalizeScans → propagateStepMasks →
schedule` gives a `ScheduledProgram`; from there `validateScheduled` → `CheckedScheduledProgram` → `prepareEvalPlan` (validate, size,
lower, recheck, bind) → `PreparedPlan` → Dense / Dense32 / JAX gate. `route` is a *side branch* off the scheduled program whose
output is consumed only by `Bridge`, tests and the `tl!` macro.

## 3. Cross-cutting themes

### T1. One decision, many owners

| Decision | Owners today | Cost | Fix (one owner) |
|---|---|---|---|
| Semiring of a statement (real/bool/max-plus/min-plus) and its carrier-specific algebra, combine, zero | `Stmt.algebra`, `algebraForAgg/F32/Dest`, `combineFor`, `residualizeAssignment` (result overwritten at 7 sites), `algebraStateInit`, `TropicalDir`, `jaxRealCarrier`, 7 hand-written admitted constants | adding a semiring touches ~10 sites in 5 files; predicate-vs-agg priority differs between oracle and plan | `SortAlgebra` owns `toAlgebra : StorageKind → ContractionAlgebra`, `combine`, `zeroK`; others derive. Law `#guard`s tie old and new tables ([\[03 F1/F2\]](architecture_review/03-backend-ir.md), [\[05 §2.3\]](architecture_review/05-interpreters.md#23-the-semiring-is-encoded-six-ways-and-the-semiring-x-carrier-product-is-enumerated-by-hand-verified), [\[04 F6\]](architecture_review/04-scans.md), [\[08 F3\]](architecture_review/08-jax-emission.md)) |
| A scan's refusals (boundary rule, overlap, extent, source-free slot, repeated axis, causality, mask-term pairing) | DSL rewrite, reference evaluator, `compileScan`, checker | 8 error constructors mirrored by name; ≥6 of the last 40 scan commits only re-aligned reference and plan | one analysis (`analyzeScan`) and one `SlotPlacement` classifier; share the function, keep the independent re-check ([\[04 F2/F4/F12\]](architecture_review/04-scans.md)) |
| Statement → steps (assign + optional nonlinearity, scatter) | `Compile.lean` three times (top level, scan base, scan step) | each new feature added a branch to one copy | one `emitStmt` in a state monad ([\[03 F3\]](architecture_review/03-backend-ir.md), [\[04 F3\]](architecture_review/04-scans.md)) |
| Compile phase list | `compile`, `compileToScheduled`, 4 tests (3 omit `desugarStateScatter`) | tests silently diverge from production | `compile := compileToScheduled >=> route`; named prefixes ([\[02 F5\]](architecture_review/02-routing-rewrites.md), [\[01 F13\]](architecture_review/01-frontend.md)) |
| Scan accessors (`writes/outputs/reads`) | `ScheduledValidation`, `RouteFragments`, `MaskPropagation`, + 4 drift theorems | a false "import cycle" justification | declare once in `Types.lean` ([\[01 F5\]](architecture_review/01-frontend.md), [\[02 F3\]](architecture_review/02-routing-rewrites.md)) |
| Nonlinearity enumeration | 8 Lean files + 2 JAX files | AGENTS checklist lists 2 | `.all` lists + law tests; fix checklist ([\[05 §2.4\]](architecture_review/05-interpreters.md#24-adding-a-nonlinearity-touches-8-production-files-only-one-of-which-is-the-documented-one-verified-by-grep-of-geluleakyrelul2normalize)) |
| Sizing prelude | `Eval.lean` and `Compile.lean` (verbatim 8 lines + B3 check) | two entries drift | `sizeSchedule` ([\[03 F13\]](architecture_review/03-backend-ir.md), [\[05 §2.5\]](architecture_review/05-interpreters.md#25-smaller-findings)) |
| Affine factor tables | `EvalPlanCodegen` and verbatim copies in `Executable.lean` | exists only because production cannot import the experiment | promote target-neutral geometry to production ([\[08 F4\]](architecture_review/08-jax-emission.md)) |
| Error rendering of `PlanCompileCause` | 9 renderer copies of one text (grep: 13 hits; the review counted 11, 2 of which are not renderers) | not "four missing `deriving Repr`" (P-13): the copies also render `.shape` through the curated `ToString ShapeError`, so derived `Repr` would change every copy's text | one exported `PlanCompileCause.render` in the library; point 8 copies at it ([\[03 F7\]](architecture_review/03-backend-ir.md), corrected by P-13) |
| State names / roles | 5 definitions; roles computed in `finalizeScans` then discarded and recomputed in `Compile` | a hand-built `ScheduledProgram` can disagree | store the role in a `ScanNode` ([\[01 F9\]](architecture_review/01-frontend.md), [\[04 F9\]](architecture_review/04-scans.md)) |

### T2. Parallel worlds

- **The routed presentation is a shape skeleton, not "the compiled program".** `route` erases masks, Iverson factors,
  unary names, term grouping, sorts, scatter placement, scan bodies and sizes ([\[02 F1\]](architecture_review/02-routing-rewrites.md)). Nothing on an execution path reads its
  output; only `Bridge` proofs and tests do. `Y=exp(X)` and `Y=X` realise to the same `BrMorph` ([\[06 F1\]](architecture_review/06-categorical-base.md), inferred). Yet
  `compile`/`tl!` use it as the acceptance oracle, and it accepts and refuses different programs from `validateScheduled`
  ([\[02 F1\]](architecture_review/02-routing-rewrites.md)). About 2,000 DSL/Bridge lines serve it.
- **The "§8 agreement" theorem is the CSV codec round trip.** Its proof is one `rw` and would hold for any function in place of
  `realize` ([\[06 F2\]](architecture_review/06-categorical-base.md)). The one substantive result is `compile_wellFormed` (routed DAGs are well-typed), which should be kept.
- **The categorical tower is mostly uninstantiated.** Six classes have no instance; the one `DGradedColoredPROP` instance has
  its functor (`act`) set to `sorry`; `Grothendieck/CSharp` is a quotient by `True`; ~830 lines have no consumer outside their
  own tests; no commits since July ([\[06 F3\]](architecture_review/06-categorical-base.md)).
- **The semantic tower proves things about a plan language the compiler does not emit.** `Semantics.Plan` has no producer; the
  Plan and Source proof branches never meet; Source admits only bare-slot, sum-aggregation einsum; `ScanHistory` (2.1k lines)
  certifies one fixed toy recurrence ([\[07 F1/F2\]](architecture_review/07-formal-semantics.md)). The honest statement is in `Semantics/Plan/AGENTS.md:48`: "no theorem connects them".
- **Consequence for readers:** "Theorem 31.3 proved" and "agreement proved" are easy to misread as claims about the compiler.
  They are not. The production-facing guarantees are the shared resolver seam, the executed four-leg differential (evidence,
  not proof) and `compile_wellFormed`.

### T3. Process residue

Comment share of the main backend files: `Compile` 46%, `Check` 60%, `EvalPlan` 57%, `Prepared` 63%, `Plan/Error` 71%. `Compile.lean`
has 82 slice-history markers; module docs titled "Wave C C2", "Task 4", dated bug-hunt narratives sit beside the code
([\[03 F16\]](architecture_review/03-backend-ir.md), [\[02 F10\]](architecture_review/02-routing-rewrites.md)). The tests mirror this: 84 of 220 test files carry a process code in their header, and 98 of 224 were
created in a single month ([\[09 F1\]](architecture_review/09-tests-build.md)). Concrete dead weight: ~460 unconsumed proof lines in `Structural.lean` ([\[01 F4\]](architecture_review/01-frontend.md)); regression-only
`splitStmt/splitScan/splitNonlins` + `LinearProgram` in `Lowering.lean`/`Types.lean` ([\[02 F9\]](architecture_review/02-routing-rewrites.md)); the 4 no-op preflight checks ([\[03 F5\]](architecture_review/03-backend-ir.md));
4 uncalled nonlinearity wrappers ([\[05 §2.5\]](architecture_review/05-interpreters.md#25-smaller-findings)); the superseded Spike ([\[07 F4\]](architecture_review/07-formal-semantics.md)); the binder-renaming machinery with no library consumer
([\[07 F8\]](architecture_review/07-formal-semantics.md)); `checkPredicateOutputs` with 0 callers but cited as live ([\[01 F10\]](architecture_review/01-frontend.md)).

### T4. Boundaries by convention

- **Warnings** are threaded through 75 sites in `Compile.lean` though constant after sizing ([\[03 F4\]](architecture_review/03-backend-ir.md), [\[04 F10\]](architecture_review/04-scans.md)).
- **Evidence without context:** `CheckedAssignPlan` et al. do not record the signature table they were checked against, so the JAX
  gate re-runs the checker; `PreparedPlan` has a public constructor; `RequiredBindings.aligned` proves a permutation against its
  own copy ([\[03 F9/F10\]](architecture_review/03-backend-ir.md)).
- **Publication by adjacency:** `rawPublicationSlots` treats an `.assign` followed by a consuming nonlinearity step as internal.
  Sound for compiler output only because the compiler emits the pair adjacently ([\[03 F10/F11\]](architecture_review/03-backend-ir.md)).
- **Scope by `Nat`:** outer slot, block-local slot and state index are all `Nat`; capture order relies on `inputSlot == i` in the
  compiler and a lookup in the worker ([\[04 §1.1\]](architecture_review/04-scans.md#11-scan-concept-inventory-how-each-concept-is-represented)).
- **Axis metadata:** identity is unified (name → UID) but `AxisKind` is stored on every occurrence and never copied from the
  declaration, so `iterAxisNotNat` and `normAxisNotReal` cannot fire from surface syntax ([\[01 F1\]](architecture_review/01-frontend.md); **confirmed by probe P-2**: `ℕ`, `ℝ` and no declaration compile to byte-identical plans).
- **Placeholders:** `uid := 0` means "unassigned"; every scan-base axis is named `""` and re-adopted by position in
  `finalizeScans` ([\[01 F2\]](architecture_review/01-frontend.md); **probe P-4**: two orphan bases do share one UID and one scan node, but both backends refuse the program, so the cost is a diagnostic naming only the first tensor, not a wrong result).

### T5. Import-tower inversions

`RawStep.lean` (pure IR data) imports the dense workers via `Plan/Nonlin.lean`; `Compile.lean` imports the reference evaluator
(`Eval.Contract/Scatter/Scan`) and all of `Pipeline.Lowering` for one helper; `Ast.lean` hosts 465 lines of policy and imports `Target`
because of `recurMorphism`; `Semantics` imports `Eval.Entry` through the harness; `Base/SizeExpr` does `import Mathlib` for deriving
handlers that core ships; `Exec/Uid.lean` is 80% `CompileError`; `Structural` imports `Eval.Contract` only for unconsumed lemmas
([\[03 F12\]](architecture_review/03-backend-ir.md), [\[02 F2\]](architecture_review/02-routing-rewrites.md), [\[01 F14/F4\]](architecture_review/01-frontend.md), [\[07 F3\]](architecture_review/07-formal-semantics.md), [\[06 F7\]](architecture_review/06-categorical-base.md), [\[05 §2.5\]](architecture_review/05-interpreters.md#25-smaller-findings)). `Plan/AGENTS.md:4` claims the backend is "independent of the legacy
evaluator"; at module level it is not.

### T6. Mechanical gates are missing

No CI. `Tests.globs` equals the disk (220 = 220) by diligence only; JAX emission, `Executable.lean` and `indexed_execution` are built by
none of the default targets (the first only through one test); 53 of 87 mutation manifests pass `--check` and 34 fail (19 stale
anchors, 15 Python-schema); `SORRY_INVENTORY.md` tracks ~13 sorries and is verified by nothing; no audit covers `Base/Eval/DSL`
([\[09 F2/F3/F5/F8\]](architecture_review/09-tests-build.md)). Any refactor in this review should be paired with a gate, and the gate should land first ([§7 Wave 0](#wave-0-the-safety-net-do-first-s-each)).

## 4. Section summaries

Each summary lists the two or three findings that matter most and the single best move. Full evidence, sketches and acceptance
criteria are in the appendices.

**Front end [\[01\]](architecture_review/01-frontend.md).** Binding sets identity but not metadata (T4). ~460 lines of collector-equality proofs are unconsumed and are the
only reason `Structural` imports `Eval.Contract`. `finalizeScans` is a 190-line function (analysis, six re-deriving closures, nine
precedence-pinned throws, assembly) that discards the roles it computes; its last 8 commits were all fixes. `Decl` flattens
(role × element type) into five constructors (`.typedLinear` has 27 match arms) and `Stmt.assign`/`.scatter` carry identical payloads
(56 duplicated arms). *Best move:* delete the unconsumed block and import; then `compile := compileToScheduled >=> route`; then restructure
`finalizeScans` into analysis → ordered checks → assembly with roles stored in a `ScanNode`.

**Routing and rewrites [\[02\]](architecture_review/02-routing-rewrites.md).** `route` is a lossy skeleton used as an acceptance oracle (T2). Two lowerings of the scheduled program share one
helper. `desugarStateScatter` runs *before* scan membership exists as structure, so a `scanSeeds` marker is threaded through two IR types
and a look-ahead guard compensates; 16 commits in four days piled guards on it. `PhysicalRouteProgram` carries 10 proof fields nobody
reads, built from runtime re-checks. *Best move:* share the phase list and accessors, move `idxToRow` into `Ast`; then decide D1 on the role of
`route` and add the L2 erasure law that pins exactly what it drops.

**Backend IR [\[03\]](architecture_review/03-backend-ir.md).** Two real IRs (`ScheduledProgram`, positional `RawEvalPlan`) with three evidence wrappers; the checker reuses the
compiler's rule functions but none of its results. Algebra is picked in 4 places (T1). Emission is triplicated; `prepareEvalPlan` is a 395-line
block with 75 warning-threading sites; preflight returns `Unit` and emission re-destructures with fallible helpers; 9+ producer-less
constructors; evidence lacks its context. *Best move:* one exported `PlanCompileCause.render` (replaces 8 copies; `deriving Repr` was falsified by P-13), let `residualizeAssignment` pick the algebra
(14 parameters → ≤8), warnings at the boundary, one `sizeSchedule`; later `SortAlgebra` as the IR tag and one `emitStmt`. (The 2026-12-16 fence spike moved the sort owner to the front of Stage C: C1 is now one `Ops` record per sort, see [`fence_spike_findings.md`](fence_spike_findings.md).)

**Scans [\[04\]](architecture_review/04-scans.md).** See [§1](#1-verdict). The scan is a guarded fixpoint (a histomorphism over the history box); the IR is already a guarded trace. The smaller
design: `SlotPlacement` classified once, a `StateInfo` record (replacing 4 parallel arrays), a pure `analyzeScan` (= `compileScan` phases 0-2),
a checker that *parses* write geometry into a typed `CheckedWrite` instead of validating an `AffineMap` three times, one causality loop, one
extent rule, sort-owned zero. The causality kernel (`guardCertifies*`, `maxSlotOffset`) is the best code in the section and should be protected.
*Best move:* error plumbing + `StateInfo` + one causality loop + one extent rule, each byte-identical; then `analyzeScan`.

**Interpreters [\[05\]](architecture_review/05-interpreters.md).** There are two interpreters, not four: the Float-only reference oracle and one plan worker at two carriers
(`Executable.lean` is a JAX policy gate). The scalar-carrier abstraction was invented five different ways across the f32 slices (a Rule 7 conflict:
`ScalarKernelOps`, `StorageCarrier`, `NonlinScalarOps`, `runDenseBlockWith`'s parameters, `runDenseScanWith`'s triple); `runDensePlan` and
`runDensePlan32` are the same 33 lines; 19 twin functions and 11 hand-repeated `match storageKind` dispatches. The differential gates cannot
catch nonlinearity/unary/NaN-min-max errors because both sides call the same code. *Best move:* publish the kind-parametric checker cores (removes
11 dispatches, no typeclass); then a `Carrier α` class only after a timed prototype.

**Categorical base [\[06\]](architecture_review/06-categorical-base.md).** See T2. Keep `Br`'s free-CD construction and `compile_wellFormed`; quarantine the uninstantiated tower in a nondefault
library (default build: 14 sorries → 3); make the codec decoder partial; stop describing `realize` as the program's meaning; turn the useful laws
(batch-lift, scan split, discard, tensor) into tests on the evaluator. The CSV decoder has 15 silent defaults and `realizeSBr` falls back to an empty
identity; a Python-read instance would decode with every op turned into `.contract`.

**Formal semantics [\[07\]](architecture_review/07-formal-semantics.md).** See T2. Move the 2,250-line harness (0 theorems) out of the library, retire the Spike, add a status box saying what is and
is not proved, merge the copy-pasted `admitAffineWrite`, prove Theorem 31.3 once from a generic simulation record (the only place a small categorical
interface deletes repeated proof code). The missing arrow is `EvalPlan → Semantics.Plan` (translation validation): large research work, worth it only
if verified compilation is a goal (D2).

**JAX emission [\[08\]](architecture_review/08-jax-emission.md).** Lowering, layout and printing are fused on the main path: 19 of 27 `render*` functions can fail, ~50 record keys are written as
escaped literals through ~188 `++`, eight conditional keys keep old fixtures byte-identical, and tests can only observe bytes via substring pins. The
"3,099-line generator" is ~613 lines of code, ~535 of history and ~1,870 of tests; 48 mutants and 47 manifest `expect` lines are tied to its text and
line numbers. *Best move:* snapshot-hash the 8 driver outputs; move tests and fixtures out; promote the geometry to production; then split into fallible
`lower` → typed `PlanRec` → total `encode`/`print` over a `PyLit` free target.

**Tests and build [\[09\]](architecture_review/09-tests-build.md).** See T6. First move is a 40-line coverage script plus a single full-gate command. Then shared `test/Common/` scaffolding (12 helpers
account for 54 copies), one audit with a sorry allow-list, a live/history split for manifests, and a scan-test contract matrix written *before* any scan test moves.

## 5. The categorical perspective: what earns its keep

The owner asked for this lens at large and small scale. After nine independent looks, the honest summary is that category theory earns its keep in
**seven** places and is decoration elsewhere. The first column is the structure, the second what it concretely deletes or turns into a law.

| Structure | Where | Pays because |
|---|---|---|
| **Laws as executable metamorphic tests** | evaluator, scans, rewrites | The best return. Batch-lift (vmap) law, scan-split law, discard, disjoint-tensor, snapshot-vs-in-place and axis-order permutation for scans, α-invariance of `compile`, idempotence of both source rewrites, erasure factorisation `route = route ∘ U₀`. Each fails under a seeded mutant, which the repo's mutation practice can verify ([\[06 §3\]](architecture_review/06-categorical-base.md#3-category-theoretic-reading-and-restructuring), [\[04 §3.2\]](architecture_review/04-scans.md#3-what-the-scan-is-mathematically-and-what-that-buys), [\[02 §3\]](architecture_review/02-routing-rewrites.md#3-category-theoretic-and-functional-restructuring)). `PropertyOracle` already tests permutation, split and scan-unroll without naming them |
| **Kleisli composition / `guardK`** | front-end pipeline | `compile := compileToScheduled >=> route` by `rfl`; validators lifted once; 6 re-throw sites and the phase-list duplication disappear ([\[01 §3.3\]](architecture_review/01-frontend.md#3-category-theoretic-and-functional-restructuring), [\[02 P1-a\]](architecture_review/02-routing-rewrites.md)) |
| **Sort as syntax, carrier as model (functorial semantics, small)** | `SortAlgebra → StorageKind → ContractionAlgebra / Combine / zeroK` | One owner replaces ~10 sites. **Revised 2026-12-16 (spike, [`fence_spike_findings.md`](fence_spike_findings.md)):** not a 4×2 table but one opaque `SortAlgebra.Ops` record per sort holding a *neutral* `Contraction`; the plan and reference layers each derive their algebra from it once and never read the sort. The type fences the constructor, not the decision: comparisons against sort constants need a lint (A5), and a new sort reaches the checker's admitted lists automatically, so the pin tests are the soundness gate. Makes "mirrors the reference" comments into commuting-square law checks ([\[03 §3a\]](architecture_review/03-backend-ir.md#3-category-theoretic-and-functional-restructuring), [\[05 §3.2B\]](architecture_review/05-interpreters.md#32-proposals-each-tied-to-what-it-deletes-or-what-it-turns-into-a-law)) |
| **Positional structure by classification, parsed once** | `SlotPlacement`, `CheckedWrite`, `StateInfo`, `AdmittedStmt` | Moves "MUST vs MAY NOT" geometry docstrings (~70 lines) into a type; deletes the re-recognition ([\[04 P2-a\]](architecture_review/04-scans.md), [\[03 §3d\]](architecture_review/03-backend-ir.md#3-category-theoretic-and-functional-restructuring)) |
| **Functor in the statement list** | `ScanStmt α` | Named record for the 5 positional fields (74 positional matches repo-wide), `mapStmts/traverseStmts`, removes 24 inline `base ++ recur` ([\[02 §3\]](architecture_review/02-routing-rewrites.md#3-category-theoretic-and-functional-restructuring)) |
| **Free target + fold (initial algebra) for printing; Kleisli lowering then total encoding** | JAX emission | Moves every `Except` out of printing (19 → 0 in `encode/print`); each record key written once ([\[08 §3\]](architecture_review/08-jax-emission.md#3-category-theoretic--functional-restructuring)) |
| **Simulation as a lax morphism of transition systems** | `Semantics.Plan` | Theorem 31.3 stated once instead of three near-identical copies (~140 lines); future plan variants prove only their simulation ([\[07 §3b\]](architecture_review/07-formal-semantics.md#3-category-theoretic--functional-restructuring)) |

**Where it was examined and does not pay** (consensus across reviewers): a universal IR or one category of all languages; wholesale tagless-final;
signature/rank-indexed or dependent slots; `StorageKind`-indexed evidence (revisit if a third carrier is planned); generic catamorphism/algebra record
for plan consumers; a traced/Elgot library for scans (the IR already is the trace; a library would delete nothing); optics over `LHSSlot` or `Stmt`; a leaf-parametric
predicate functor; dependent `ThreadedComposed` as a free-PROP term; a Grothendieck/fibration treatment of sizes (the real content is soundness of
`solveSizeConstraints`); instantiating `DGradedColoredPROP`/`TargetActegory` for real; finishing `brCancelPoint` or the St hexagons (no executable claim depends on them);
a monoid for sort votes; a "Test monad" or category of tests; a generic `Backend` class. The scan's causality certificate is linear arithmetic
(a one-multiplier Farkas certificate over a box), and presenting it as anything else would be decoration.

**Scan semantics, stated once.** A state is a complete history `H : P × B → K` over the box `P = ∏[0,Nᵢ)`; the scan denotes the unique `H` with
`H = 0_K ◁ base-faces ◁ {(q+1) ↦ F(q, H|≤q, X)}`. A causal `F` is a contractive map in the presentation topos on `P`, so the fixpoint is unique and *any
linear extension of `P` computes it*. That gives two cheap, discriminating tests of the causality checker's soundness (snapshot run equals in-place run;
axis-0-fastest equals last-axis-fastest on every admitted program), independent of any hand-written oracle (probe P-1 ran both variants over 47 admitted scan fixtures and found no order or snapshot dependence; the law tests are feasible as written) ([\[04 §3\]](architecture_review/04-scans.md#3-what-the-scan-is-mathematically-and-what-that-buys)). It does **not** license
parallelising scans or reassociating floating-point folds.

## 6. Comparison with the GPT review

I read the [GPT review](lean_architecture_review_gpt.md) only after the nine reports were complete. Overlap is high where the code is unambiguous; the differences are in emphasis and in the
two "parallel world" blocks.

**Agreement (independent convergence strengthens these):**
scan analysis vs emission split and replacing parallel arrays with records; sharing statement emission across top/base/step while keeping publication rules
different; one `compile` prefix; scan accessors below their consumers; typed JAX target records separated from printing, tests moved out of the generator;
raw nonlinearity vocabulary out of the worker module (my backend reviewer found the same inversion); explicit publication interface instead of instruction
adjacency; routing is a skeleton, not semantics; `open private axiswiseIncluded` as a boundary smell; keep checker re-check of compiler output, first-error order, the guard kernel, the independent
reference oracle and the ordered-fold discipline (IEEE is not a lawful semiring); do not unify `Dense` and reference code; the Python-side CSV defaults and
permissive `realizeSBr`; stale `SORRY_INVENTORY`/`eval_ir` prose; tests organised by chronology.

**Where I extend or differ:**

| Topic | GPT | This review | Why |
|---|---|---|---|
| Headline | "keep languages, add views" | same, plus *subtract first* and *one owner per decision* | the largest measured defects are duplicated decisions and dead weight, not missing views ([§1](#1-verdict)) |
| Parallel worlds | noted as specification risk, preserve with precise contracts | **55% of library lines are off the execution path**; decide role (quarantine/connect/delete) before polishing | the principle is silent on it; D1, D2, D7 are the biggest levers on future cost |
| Categorical tower | audit the grading/action law (`A++P++B++P` duplication) and `Weave` uniqueness before proving | agree they are specification risks, but they are **moot while the tower has no consumers and one `sorry` instance**; quarantine first, and attach GPT's 10.1/10.2 as the checklist if it is revived | cost/benefit |
| `indexed_execution` | consolidate transport/uniqueness/simulation kernels downward ([§9.1-9.6](lean_architecture_review_gpt.md)) | frozen since 2026-11-14, no importers, coupled to production but built by no default target; **decide D7 before consolidating** | avoids polishing a possibly-frozen subtree |
| Carrier abstraction | lower priority; broad typeclass could hurt readability | **Rule 7 conflict is real (5 mechanisms)**; first publish the kind-parametric cores (no typeclass); `Carrier α` only after a timed prototype | consistent with GPT's sequencing, adds the evidence that the choice was never made |
| `PlanStep`/`BlockStep` | keep separate; share local helpers | agree: P3 only, after the shared emitter and located errors | blocks deliberately cannot contain scans |
| Reference evaluator state update | lists immutable pre-step snapshots as semantics to preserve | reference updates **in place** within a step (`Eval/Scan.lean:488-491`) while the plan reads a snapshot; they agree only on causal programs and only the plan checks causality ([\[04 F8\]](architecture_review/04-scans.md), **probe P-1**: mechanism confirmed, but on all 47 admitted fixtures the two agree bit for bit and every non-causal hand-built program is refused by the plan, so there is no observable divergence) | GPT did not examine the reference side of this |
| Duplicated refusals | not emphasised | the same rule in up to 4 modules; 8 error constructors mirrored by name | strongest single quantitative scan finding |
| Tests/build | verification suggestions | adds measured gaps: no build-coverage mechanism, 34/87 manifests failing, 622 print-only axiom lines, scaffolding copies | GPT excluded most of this |
| Docs | repair opportunistically | concrete drift lists per section and a restructure of root `AGENTS.md` ([§11](#11-documentation-plan)) | the owner asked for it |

**[GPT review](lean_architecture_review_gpt.md) findings I did not independently verify and carried forward as open items** (probes P-7 and P-12 have since run, see [§9](#9-probes-run-in-stage-a0-each-settled-an-unverified-claim); P-12: `isAffine` only selects the routing tag `BrOp.scanAffine`, so the optimiser worry does not apply to the executable path; P-7: confirmed that `route` drops the sum/product and unary/bare distinctions and that a scatter step's routed output is rank 0, which supports quarantining it): the `isAffine` scan classifier checks iteration-axis count and outer
nonlinearity but does not establish that the recurrence is affine in state (its operation tag may mislead a future optimiser); a scatter whose destination
has only affine slots (`O[2*i] := X[i]; Y[j] := O[j]`) may route with a different rank than its consumer needs; `Realize` selects "the last step's outputs"
as the boundary rather than an explicit interface; the `Core/Graded` action law and `Weave` uniqueness statements. My routing and categorical reviewers corroborate the
scatter routing and last-step-boundary concerns from the code side but did not execute them.

## 7. Recommended roadmap

> The ordered, gated work program derived from this roadmap (stages A-E, owner-decision timing, metrics) is [`refactor_program.md`](refactor_program.md).

Sizes: S ≈ one dispatch or less, M ≈ one slice, L ≈ several slices. **Every behaviour-preserving step is gated by the byte-identity capture
of Wave 0**; mutation manifests anchor on exact source text (24 entries on the scan code, 48 on the JAX generator), so each stage needs a re-anchor pass or the
manifests must be declared history first (D8). Items marked ⟂ require an owner decision ([§8](#8-decisions-needed-from-the-owner)).

### Wave 0, the safety net (do first, S each)
1. `scripts/check-build-coverage.py` (every `.lean` is in a lib, transitively imported, or allow-listed with a reason) and a single `scripts/full-build.sh`
   covering `LeanNCD Tests JaxExperiment IndexedExecutionExperiment`, `check-lean-drivers.sh` and the coverage check ([\[09 P1\]](architecture_review/09-tests-build.md)).
2. **Golden capture** for byte-identity: `repr` of every `RawScanPlan`, `RawEvalPlan`, error value from `ScanCompileTest`, `ScanTest`, `DifferentialTest` and the JAX
   manifest fixtures, plus a `sha256` of each of the 8 JAX driver outputs (make `check-lean-drivers.sh` keep outputs) ([\[04 §4\]](architecture_review/04-scans.md#4-concrete-improvements), [\[08 §4\]](architecture_review/08-jax-emission.md#4-concrete-improvements)).
3. Manifest triage into `live/` and `history/` with `--check` gating only `live/` ⟂ D8 ([\[09 P2\]](architecture_review/09-tests-build.md)).
4. The law tests that guard what is about to move (cheap, tests only): snapshot-vs-in-place, axis-order permutation, batch-lift, scan-split, idempotence of
   both source rewrites, α-invariance of `compile` ([\[04 P2-d\]](architecture_review/04-scans.md), [\[06 P1-c\]](architecture_review/06-categorical-base.md), [\[02 P2-f\]](architecture_review/02-routing-rewrites.md)).

### Wave 1, subtract and relocate (behaviour-preserving, S-M)
- Delete the unconsumed collector-proof block (`Structural.lean:83-341,374-568`) and the `Eval.Contract` import ([\[01 P1-1\]](architecture_review/01-frontend.md)) ⟂ the file's "DO NOT retire" note.
- Delete dead code: `checkPredicateOutputs` (fix 5 citations), `linearWeightAmbiguous`, `readPosAxis`, the 4 no-op preflight checks, 4 uncalled nonlinearity wrappers
  ([\[01 P1-4\]](architecture_review/01-frontend.md), [\[03 P1-5\]](architecture_review/03-backend-ir.md), [\[05 P2-3\]](architecture_review/05-interpreters.md)); move regression-only `splitStmt/splitScan/splitNonlins` and `LinearProgram` to tests ([\[02 P2-d\]](architecture_review/02-routing-rewrites.md)).
- One exported `PlanCompileCause.render`; delete 8 hand-written copies of it ([\[03 P1-1\]](architecture_review/03-backend-ir.md), re-scoped by P-13: derived `Repr` changes every copy's text).
- `compile := compileToScheduled >=> route` with named prefixes reused by tests; one `Except → FreshM` lift ([\[02 P1-a\]](architecture_review/02-routing-rewrites.md), [\[01 P1-3\]](architecture_review/01-frontend.md)).
- Declare scan/Decl accessors once; delete `routeWrites/Outputs/Reads` and 4 drift theorems; move `idxToRow` into `Ast` and drop `Eval/Plan/Compile`'s import of `Lowering` ([\[01 P1-2\]](architecture_review/01-frontend.md), [\[02 P1-b/c\]](architecture_review/02-routing-rewrites.md)).
- Move the 2,250-line differential harness out of the `LeanNCD` library; retire the Spike; add the status box to `Semantics/AGENTS.md`; snapshot builder for Semantics tests
  ([\[07 P1\]](architecture_review/07-formal-semantics.md)).
- Quarantine the uninstantiated categorical tower in a nondefault library ⟂ D1 ([\[06 P1-a\]](architecture_review/06-categorical-base.md)); drop `import Mathlib` from `Base/SizeExpr` after a targeted build probe ([\[06 P2-c\]](architecture_review/06-categorical-base.md)).
- JAX: move the 1,870 test lines and the 7 driver fixtures out of `EvalPlanCodegen.lean`; make `renderScanBlockNodes` private again ([\[08 P1-a\]](architecture_review/08-jax-emission.md)).
- Delete the 622 print-only axiom lines; extend `#audit_axioms` with an allow-listed sorry ledger so `SORRY_INVENTORY.md` becomes checked ([\[09 P2\]](architecture_review/09-tests-build.md), [\[07 P2-7\]](architecture_review/07-formal-semantics.md)).

### Wave 2, one owner per decision (S-M, byte-identical)
- `SortAlgebra.toAlgebra/combine/zeroK` + law `#guard`s; `residualizeAssignment` selects its algebra (14 → ≤8 parameters); `combineFor` and `Stmt.algebra` share one priority ([\[03 P1-2\]](architecture_review/03-backend-ir.md), [\[05 P1-3\]](architecture_review/05-interpreters.md), [\[04 P1-e\]](architecture_review/04-scans.md)).
- Warnings wrapped once at the boundary (33/75 sites → <10) ([\[03 P1-3\]](architecture_review/03-backend-ir.md), [\[04 P1-a\]](architecture_review/04-scans.md)).
- `StateInfo` record replacing 4 parallel arrays; one causality loop (`stepCausalityViolation`) and one mask derivation; one extent rule (`scanStateShape`, `firstExtentMismatch`) ([\[04 P1-b/c/d\]](architecture_review/04-scans.md)).
- `sizeSchedule` shared by reference and plan; one tensor-vs-signature validation helper ([\[03 P1-4\]](architecture_review/03-backend-ir.md), [\[05 P2-1/2\]](architecture_review/05-interpreters.md)).
- Publish kind-parametric checker cores and replace the 11 `match storageKind` dispatches ([\[05 P1-1\]](architecture_review/05-interpreters.md)).
- Promote target-neutral geometry (`buildFactorTable`, `rowProjectionTarget`, scatter/scan write indices) to production and delete `Executable.lean`'s mirrors ([\[08 P1-b\]](architecture_review/08-jax-emission.md)).
- ⚑ Behaviour changes found by A0, each its own pinned change, never mixed into a refactor: normalise index expressions before the front end's look-ahead check so `U[o, 2*t - t + 1]` and `U[o, t+1]` are treated alike (probe P-3); name the user's tensor, not the generated scratch (`Z__scatter`), in diagnostics, which changes strings pinned at `StateScatterTest.lean:536-537` and `ScatterSurfaceTest.lean:303-306` (probe P-6, [\[02 F8\]](architecture_review/02-routing-rewrites.md)).
- Delete the `AxisKind` checks `iterAxisNotNat`/`normAxisNotReal` and the metadata they read once the front end is next touched (D3, probe P-2).
- One source-level `SlotPlacement`/`LHSSlot.view` classifier with a pin test that the two coefficient normalisers list axes in the same order (probe P-5: they agree on every value, only the order differs); delete `BaseDim` and the three source-free implementations ([\[04 P2-c\]](architecture_review/04-scans.md), [\[02 P2-c\]](architecture_review/02-routing-rewrites.md)).

### Wave 3, structure (M-L, each preceded by its Wave 0 law tests)
- `ScanNode` record, then `finalizeScans` as analysis → ordered checks → assembly with stored roles ([\[01 P2-6\]](architecture_review/01-frontend.md)).
- `analyzeScan` (pure), then `compileScan` = analysis + `emitBase`/`emitStep`/`assemble`; target `compileScan` ≤ 250 lines ([\[04 P2-b\]](architecture_review/04-scans.md)).
- One shared `emitStmt` in a lowering state monad used by top level, scan base and scan step; fold `stepMaskOf/stepAssignPlans` into one per-step record ([\[03 P2-8\]](architecture_review/03-backend-ir.md), [\[04 P1-f\]](architecture_review/04-scans.md)).
- Checker parses write geometry into typed `CheckedWrite`s stored in `CheckedScanPlan` (`RawScanPlan` unchanged) ([\[04 P2-a\]](architecture_review/04-scans.md)).
- Preflight returns `AdmittedStmt`; evidence records its context; close the `PreparedPlan` constructor and record `publishedSlots` at compile time ([\[03 P2-9/10/11\]](architecture_review/03-backend-ir.md)).
- JAX: `PyLit` + `PlanRec`; fallible `lower`, total `encode/print`, built bottom-up with the byte-identity check at every step ([\[08 P1-c\]](architecture_review/08-jax-emission.md)).
- `Carrier α` class and one `runXOf` core per door, **after** a timed prototype ([\[05 P1-2\]](architecture_review/05-interpreters.md)).
- Collect: build the writer index once; `WriterGroup` record ([\[01 P2-7\]](architecture_review/01-frontend.md)).
- Admission: merge `admitAffineWrite`; prove Theorem 31.3 once ([\[07 P2\]](architecture_review/07-formal-semantics.md)).
- Test layout: `test/Common/`, sub-libraries `TestsCore/TestsPlan/TestsSemantics/TestsEmit`, then the scan-test contract matrix last ([\[09 P2/P3\]](architecture_review/09-tests-build.md)).

### Wave 4, decision-gated ⟂
- Role of `route` and routed `Br` (shape certificate vs faithful semantics) ⟂ D1; `ThreadedComposed` per-port records; decode as `Except` ([\[02 P3-a\]](architecture_review/02-routing-rewrites.md), [\[06 P2-a, P3-a/c\]](architecture_review/06-categorical-base.md)).
- Move `desugarStateScatter` after `finalizeScans` (deletes `scanSeeds` and the look-ahead guard; probably accepts the cross-scan scratch case) ⟂ D12; only after `ScanNode` exists ([\[02 P2-a\]](architecture_review/02-routing-rewrites.md)).
- Shared structural-refusal family between reference and plan ⟂ D5 ([\[04 P3-a\]](architecture_review/04-scans.md)).
- Fuse assign + nonlinearity into one node ⟂ D10 ([\[03 Q1\]](architecture_review/03-backend-ir.md)).
- `PlanStep := local | scan` and `Located` errors; `Decl` as a record; merging `Stmt.assign/scatter`; typed binding stage; remove `recurMorphism` ⟂ D4 ([\[01 P2-8, P3\]](architecture_review/01-frontend.md), [\[03 P3\]](architecture_review/03-backend-ir.md), [\[06 P3-b\]](architecture_review/06-categorical-base.md)).
- `EvalPlan → Semantics.Plan` translation validation ⟂ D2 ([\[07 P3-12\]](architecture_review/07-formal-semantics.md)).

**Why this order.** Wave 0 makes each later step checkable. Wave 1 removes couplings (the proof-block import, the harness import, the Lowering import) that otherwise
force the structural slices to carry dead weight. Wave 2 removes *decision* duplication, which is the biggest quantitative defect, using small byte-identical
steps. Wave 3 is where the owner's "scans are ugly" concern is actually resolved, and it is much smaller once Waves 1-2 have shrunk `compileScan`. Wave 4 waits on
decisions.

## 8. Decisions needed from the owner

> Status of these decisions (D1-D8, D13 taken; D3 and D5 set from the A0 probes; D9-D12 open until Stage E) is tracked in [`refactor_program.md`](refactor_program.md#3-owner-decisions) section 3.

| # | Decision | Default I would take | Unblocks |
|---|---|---|---|
| D1 | Is `route` → `Br` → `Bridge` → ACSet/CSV a product goal, or a historical milestone? | historical/certificate: quarantine `Base/Br`-side tower; keep `compile_wellFormed`; stop describing `realize` as meaning | Wave 1 quarantine; Wave 4 `route` role |
| D2 | Is the semantics tower (a) spec + differential oracle, frozen at the einsum fragment, or (b) the start of a verified/translation-validated compiler? | (a) unless verified compilation is an explicit goal | `ScanHistory`/Plan investment; translation validation |
| D3 | Are axis kinds (ℕ vs ℝ) meant to be semantic? | write the surface fixture first; resolve from declarations if yes, delete the two checks if no | front-end metadata stage. **Taken (default) after probe P-2: delete** |
| D4 | Will `recurMorphism`/`scanPre` ever be supported? | no; remove (125 mentions) | `Ast` no longer imports `Target` |
| D5 | Must the reference evaluator's *structural refusals* stay independently implemented, or only its value semantics? Should it adopt snapshot semantics or gain the causality check? | keep values independent; share structural refusal functions only after a probe shows divergence | scan shared error family. **Taken (default) after probe P-1: keep independent, no divergence found** |
| D6 | Is JAX emission production? | yes: promote `EvalPlanCodegen` + 3 `Scan*Test` to a default or gated target; rename `JaxExperiment` | gating, rename |
| D7 | Is `experiments/indexed_execution` alive, frozen or archived? | frozen; own AGENTS.md; built only in the full gate | whether to consolidate its transport kernels |
| D8 | Mutation manifests: live (re-anchor each stage) or history? | triage: live for scan/state-scatter/CTC/JAX; rest history | per-stage cost of every refactor |
| D9 | What do the producer-less error constructors protect? (no serializer exists) | delete or document the external consumer | error taxonomy cleanup |
| D10 | Is the assign-then-nonlinearity *pair* load-bearing beyond history? | probe whether JAX or the causality argument needs the intermediate slot observable | publication interface, `rawPublicationSlots` |
| D11 | Is there any consumer, current or planned, of Lean-written acset CSV for Python? | none today: do not extend. **Taken 2026-12-20 (E11):** decode stays total (making it partial restates the round-trip theorem for a codec nothing reads); reopen if a consumer appears | codec |
| D12 | Is accepting the cross-scan scratch case (`Z[2p+k,t+1] := S[p,2]·U[p,t]`) a desired widening? | decide per use case | move of `desugarStateScatter` |
| D13 | Wanted: CI / pre-merge hook running the full gate? | yes, at least a local hook | Wave 0 |

## 9. Probes (run in Stage A0; each settled an unverified claim)

> The first table is the original probe list, as written before anything was run. Stage A0 of [`refactor_program.md`](refactor_program.md) ran them; the outcomes are in the "A0 results" table at the end of this section, and the body of this document was corrected where they changed a claim.

| # | Probe | Settles |
|---|---|---|
| P-1 | Run the existing scan corpus under (a) snapshot and (b) in-place state update, and under both axis orders | [\[04 F8\]](architecture_review/04-scans.md) reference vs plan divergence; causality-checker soundness |
| P-2 | Surface fixture `axis m : ℕ` then `S[i, m.] := softmax(X[i, m])` | [\[01 F1\]](architecture_review/01-frontend.md) whether `AxisKind` is dead (D3) |
| P-3 | Fixture with a look-ahead read written as unmerged affine terms (`Z[j, 2*t - t + 1]`) | [\[01 F15\]](architecture_review/01-frontend.md) front-end causality hole (the checked plan may still catch it) |
| P-4 | Two orphan scan bases with the same `""` placeholder axis | [\[01 F2\]](architecture_review/01-frontend.md) coupling through the shared UID |
| P-5 | Grid test: `idxDensify` vs `SizeSolve.normalizeCoeffs` on the slot grammar | [\[02 F7\]](architecture_review/02-routing-rewrites.md) whether the two net-coefficient normalisers agree |
| P-6 | Diagnostics on a state-scatter scratch | [\[02 F8\]](architecture_review/02-routing-rewrites.md) whether errors name `Z__scatter` instead of `Z` |
| P-7 | [GPT's](lean_architecture_review_gpt.md) scatter-then-reader fixture and a sum-vs-product / unary-vs-bare pair through `route` | scatter routing rank; pins what the skeleton drops |
| P-8 | Targeted build of `Base/SizeExpr` without `import Mathlib` | [\[06 P2-c\]](architecture_review/06-categorical-base.md) |
| P-9 | Time `Dense.lean` with a prototype `Carrier α` instance | [\[05 P1-2\]](architecture_review/05-interpreters.md) elaboration cost |
| P-10 | `lake build IndexedExecutionExperiment` at current main | whether the frozen experiment still builds |
| P-11 | Check `evalplan_affine_runtime.py` for order sensitivity of record keys | [\[08 F2\]](architecture_review/08-jax-emission.md) whether byte-compatibility needs exact key order or only parse-compatibility |
| P-12 | Whether the `.scan`/`isAffine` classifier is relied on for an affine-specific optimisation anywhere | [GPT §3.2](lean_architecture_review_gpt.md) |

### A0 results (2026-12-14, main `2c890f1f`; reports `architecture_review/11-*.md`, `12-*.md`, fixtures `architecture_review/probes/`)

| # | Outcome | Evidence and consequence |
|---|---|---|
| P-1 | **No divergence on admitted programs**; mechanism confirmed | 47 scan fixtures (4 multi-axis): plan = reference bit for bit, snapshot = in-place, iteration order irrelevant. Hand-built non-causal programs (`S[j,l+1] := S[j,2*l]` and variants) are accepted by the reference, order/snapshot-dependent in some cases, and refused by the plan every time (`stateReadNotCausal`). The causality checker never admitted an order-dependent program. The checker is conservative: a 2-D read of `(r+1,c)` that is legal in both iteration orders is refused. D5: keep values independent, nothing to share |
| P-2 | **Confirmed: `AxisKind` is dead** for surface programs | `axis m : ℕ`, `axis m : ℝ = 3` and no declaration give byte-identical plans. The two readers (`Structural.lean:968,970`) fire only for hand-built specs. D3: delete the checks |
| P-3 | **Confirmed**, narrower than feared | `Z[o, 2*t - t + 1]` passes the front end; the plan refuses it for a state read. For an *external* read `U[o, 2*t - t + 1]` nothing refuses it and plan and reference agree (read-ahead of an input), while the merged form `U[o, t+1]` is refused by the front end: an inconsistent policy, not a wrong value. Normalising before the check is a deliberate behaviour change (⚑) |
| P-4 | **Confirmed** coupling, diagnostic only | Two orphan bases share placeholder UID 4 and land in one scan node; both backends refuse (`noAdvancingAxis "Z"`), naming only the first |
| P-5 | **Falsified on values** | 18,124 index expressions: the two normalisers agree on coefficients, bias, source-free and multi-axis classification. Only axis list order differs (first-seen vs sorted by uid), 6,160 cases; latent float-summation-order risk, not a bug |
| P-6 | **Confirmed** in all three layers | Diagnostics name `Z__scatter` / `G__scatter`, not the user's `Z` / `G`. Existing `#guard`s pin these strings (`StateScatterTest.lean:536-537`, `ScatterSurfaceTest.lean:303-306`), so renaming is a ⚑ change |
| P-7 | **Confirmed** | `route` drops semantics: `A + B` and `A · B` route to equal values; `A` and `exp(A)` route equal; the scatter step's routed output is rank 0. Supports D1 (route is a shape certificate, historical) |
| P-8 | **Partial** | `Base/SizeExpr.lean` compiles standalone with `import Lean` in place of `import Mathlib`. **Update 2026-12-16:** the downstream modules do build with four narrow Mathlib imports (`Finset.Defs`, `Finset.Insert`, `Finset.Card`, `List.GetD`); library green, 16-module test sample green, golden empty diff, about 1.5 s saved per process (earlier estimates of ~9 s were too high). Still to do before merge: full `Tests` build and `golden.sh check` with drivers (B6). Import startup, warm: `import Lean` 3.5 s, narrow Mathlib 4.5 s, full Mathlib 13.4 s |
| P-9 | **Not run** | A `Carrier` timing prototype needs a quiet machine; prerequisite of D7 (Stage D) |
| P-10 | **Builds** | `lake build IndexedExecutionExperiment` completes (8,731 jobs) at current main; D7 frozen is cheap to keep |
| P-11 | **Not sensitive** | The Python runtime reads plan records by dict key; its only order-dependent code is a first-match lookup over fixed tables. Parse-compatible output suffices for correctness; byte-identity stays the stricter refactor gate |
| P-12 | **Route-only** | `isAffine` only selects `BrOp.scanAffine` vs `.scan` at routing; consumers are the routing code, the ACSet codec and routing tests. Goes with the D1 quarantine |
| P-13 | **Falsified (as worded)** | B2a audit, run 2026-12-16 after A0 (scratch file; tree untouched). `deriving Repr` on the four types, `PlanCompileCause` and `PlanCompileFailure` compiles, but the derived text is the full constructor path (`LeanNCD.Eval.Plan.PlanCompileCause.shape (LeanNCD.Eval.ShapeError.scatterImageOutOfRange "S#1" 0 0 0 0)`), not what any copy prints. Seven of the eight arms of the standard copy are `<tag>: {repr c}`; the `.shape` arm is `shape: {c}` through the curated `ToString`, which `Repr` would replace by a constructor dump. The grep has 13 hits, not 11: `golden/GoldenCapture.lean` (defines the golden text) and `spikes/F32DRV_CompileTest.lean:1467` (in no lib); of the review's 11, `OracleSortRules:367` is a classifier arm and `B5NativeTest:266` is `#eval ... reprStr`, not renderers. Eight copies print the same text as the golden copy, one (`ScanDense32Test` `causeTag`) differs. One is library text with pins (`Differential.lean:349` feeds `renderSourceComparison`; `SourceDifferentialScatterTest:410`, `SourceDiagnosticAdmissionTest:258`). `deriving Repr` does not change `ToString`, so no production renderer moves. **Consequence:** B2a becomes one exported `PlanCompileCause.render` that eight copies call: no text, pin or golden line changes |

## 10. Register of things that look redundant and must not be changed

Consolidated from all nine reports. Each item is load-bearing: a past bug, a mutation guard, an oracle or a proof depends on it.

- `CheckedScanPlan` evidence discipline (`private mk`, stored `sigs`, signature tie) and Step E's **re-check of compiler output** (share the *function*, not the *call*).
- First-failure **error order** (101 test assertions plus "fixtures pin guard order"); any merge of validators must keep an explicit ordered list.
- The guarded-causality kernel (`guardCertifies*`, `maxSlotOffset`) and the both-sides `or` rule; no-wildcard matches on `WriteRowKind` until a type replaces them.
- Desugar-before-core as a *pattern* (features land as denotation-preserving rewrites that the unchanged checker re-verifies); only the duplicated predicates move.
- The **independent reference oracle's value semantics** (own gather/affine/fold/scatter/scan loops; separate `allCoords`); only structural refusals are candidates for sharing (D5).
- Native `Float32` at every primitive, exact f32 bit-pattern constants, the two distinct `max`es (`maxNaN` for ⊕; Lean `max` for relu/softmax), `.bool` as a tag over the real carrier, guard-first order at every public door, `unaryDomain32`'s `UInt32` payload; `...32` names as thin aliases.
- Ordered folds (IEEE arithmetic is not a lawful semiring); `scalarOps.add` vs `AddCommMonoid +` kept as separate sources of addition.
- `checkStepGraph`/`WiringNode` (the shared wiring fold) and "one rule, two reporters" for scatter range/extent.
- `routeCore` as a 1:1 `mapM buildStep` and the `RouteSpec` per-index lemmas (Bridge depends on them); `compile_wellFormed` and the `wf_*` conjuncts; `fragmentClass` with no catch-all; `routeName`'s `####` scheme (the only proved-fresh naming).
- `Br`'s `Hom`/`Rel` quotient and the deliberately non-natural copy/discard (Fox); `Elemental` as an opt-in mixin; `AcsetCodec`'s unary-numeral encodings; the byte-for-byte Python fixture test for `Acset/Io`.
- `traverseAxes` (its instances are consumed by the Semantics proofs), the `assignUIDs` proofs, `CheckedScheduledProgram`'s private constructor, `isSortNeutral`/`writerVotes`, the closed keyword categories and `slotsBecomeScatter`/`producerSlots`/`toReadIdx` single definitions.
- Emitted JAX bytes, key order and optional-key omission; wildcard-free name tables; located-error order and the 1:1 `codegenErrorOfSupport` map; the five backstop errors; `inBoundsPerDim` before `flatIndex`.
- `Plan/Simulation.lean` (910 lines, an honest per-command case split); hand-written Bool checkers plus soundness/completeness in `Validity.lean` (the `decide` route hits the documented `Fintype.decidableForallFintype` trap).
- Test duplication *of coverage* across layers (Eval vs Plan vs Source vs JAX): the redundancy is the test; deduplicate declarations, never coverage. Test module names (87 manifests import them by name). The `Semantics/*Fixtures` fan-out and the Portfolio suite as the model organisation.
- The mutation tooling (`mutation-cycle.sh`, `mutation-manifest.sh`, selftests); only the manifest corpus needs triage.

## 11. Documentation plan

**Principle.** Each doc describes the *present contract*. History (why a rule changed, which bug found it, slice numbering) lives in the slice records under
`papers/`, not in module docstrings, AGENTS.md or READMEs. A newcomer should be able to answer "what does this module own and what must I not break?" from
the AGENTS node alone. Stale claims are bugs.

**Status of this work.**

- This assessment and its ten appendices are the new reference. Treat the appendices as dated evidence; their line numbers rot.
- The per-section **docs-drift tables** in the appendices list every wrong or historical statement found in code comments and AGENTS files (≈120 entries). Examples with high confidence:
  root `AGENTS.md:3-134` is 130 lines of `IndexedExecutionExperiment` narrative under "Doing slice work here: two skills" and `:371` says "No production imports" (false);
  `Plan/AGENTS.md:4` ("independent of the legacy evaluator") and `:90` ("positive-infinity initialization remain refused"); `Eval/AGENTS.md:95` (`Slots.outputShape` for scan state) and the incomplete
  "add a nonlinearity" checklist; `Seam/Adapter.lean` ("remain `sorry`"); `LeanNCD.lean` header (sizes, "8 phases", "three families cannot be merged"); [`realize.md`](../realize.md) §1/§6/§7/§8; `lakefile.toml`
  and `experiments/jax_bridge/README.md` ("globs only `EvalPlanCodegen`"); [`docs/test_portfolio.md`](test_portfolio.md) §1/§17/§18/§19.2; [`../papers/jax_evalplan_architecture.md`](../../papers/jax_evalplan_architecture.md) §5.3 and the claim at `:1408`.
- **Done in this change (docs only; no `.lean`, `lakefile.toml` or script was touched, and nothing was built or run):**
  root `AGENTS.md` rewritten (Intent Layer accurate; 130 lines of indexed-execution narrative moved to `experiments/indexed_execution/AGENTS.md`; the false "scan `where=` masks cannot see the live axis" pitfall replaced);
  `Semantics/AGENTS.md` rewritten (slice chronology removed, "what is and is not proved" box, Source entry modules and the differential-harness pointers restored);
  stale claims corrected in `DSL/`, `Bridge/`, `Acset/`, `Base/`, `Eval/Plan/` and `Semantics/Plan/` AGENTS nodes, `AGENTS_REFERENCE.md` (dead precedent link dropped);
  status banners added to `SORRY_INVENTORY.md` (current 14-sorry census), `realize.md`, `docs/test_portfolio.md`, `../papers/jax_evalplan_architecture.md`; `experiments/jax_bridge/README.md` glob claim fixed.
- **Not done (parked; see appendix `architecture_review/10-docs-inventory.md` for the per-file classification and the reader table):**
  - Deleting or archiving machine artifacts under `../papers/` (~40 MB of build logs, 6 MB of patches, 9 MB of PDFs; no reader found). Mutation manifests, `*_record.md`, `*_files/` and the two `expected_*.py` oracles stay put:
    `scripts/mutation-impact.py:161` globs `papers/**/*mutations*.json` and `scripts/buffer-fixture-probes.py:177` hard-codes two manifest paths.
  - Archiving `docs/superpowers/` (about 19 Lean comments cite it by bare path; two trees exist, `leanncd/docs/` and repo-root `docs/`), indexing the ~340 semantics records, splitting `jax_scan_record.md` (3.2k lines) into contract + log.
  - Rewriting `SORRY_INVENTORY.md` and `realize.md` bodies (banners only for now), trimming the 17 AGENTS cells over 1500 characters, new AGENTS nodes for `DSL/Pipeline`, `Semantics/Source`, `Semantics/Plan/ScanHistory`, restructuring the jax_bridge README by capability, and the code-comment drift listed in the appendices (needs `.lean` edits, so it rides with refactor slices because comment edits shift mutation-manifest line anchors).
  - Owner questions: Naperian docs plan Lean files that do not exist; refresh or retire `papers/code_walkthrough.md`; the two `IndexedRankedWitness*Audit` modules sit outside the lakefile globs; `papers/course/lean/MiniTensorLogic.lean` is in no Lake target; which `docs/` tree is canonical.
  - The inventory itself did not run `mutation-manifest.sh --check` and classified the semantics records by name, banner and inbound references, not by reading them.
- Proposed standing rules: (1) AGENTS.md nodes ≤ ~150 lines of contract, no slice narrative; (2) every `*_record.md` is linked from exactly one index; (3) the sorry census is generated, not
  written; (4) each module's docstring states its input language, output language and refusal class, and nothing about when it was written.

## 12. What is not covered by this review

No builds, tests or drivers were run during the review itself (the A0 probes of [§9](#9-probes-run-in-stage-a0-each-settled-an-unverified-claim) ran fixtures and two builds afterwards). Not read in depth: `RouteSpec` proof bodies, `AcsetCodec` proof bodies (outline only), `St` proofs, `Plan/{Memory,Run,Batch}`,
several `ScanHistory`/`Source` files, the interior of `experiments/indexed_execution`, test bodies (judged from headers and names), the Python runtime and generated Python, and `papers/` beyond filenames.
Counts of "producer-less" constructors, mirrored constructors and mutation-anchor staleness come from grep and may include doc mentions; each appendix says what it did not read. The three
largest unverified claims at the time of writing were P-1, P-3 and P-8; P-1 and P-3 are now settled and P-8 is settled for the library and a sample of tests (see its row; full `Tests` gate pending). Still untested: P-9 (the `Carrier` timing prototype), the staleness of the mutation-manifest anchors beyond the 34 of 87 that fail `--check`, and everything in the "Not read in depth" list above.
