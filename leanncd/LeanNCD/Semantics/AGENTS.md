# LeanNCD/Semantics

## Purpose

Formal specification and independent differential oracle for tensor logic: a typed expression language, finite additive program models, a relational reference
machine with soundness/progress theorems, a computable validated reference executor, a Part V *plan language* with
simulation proofs (`Plan/`), and a source layer that admits a bounded fragment of the production AST and relates it to
that semantic core. The library imports no production evaluator (`Eval.*`): the four-leg differential **harness** that compares
the semantic core against the production evaluators (tests, not theorems) lives in `test/Semantics/Harness/`, inside `SemanticsSpecTests`.
The tower belongs to the nondefault `SemanticsSpec` library on purpose; a plain default build does not exercise it.
Build `SemanticsSpec SemanticsSpecTests` with `scripts/lake-build.sh <leanncd-dir>`, or use either `scripts/full-build.sh`
or its `--fast` merge gate: both build the specification and run its tests, strict audit pair and independent oracle.

## What is and is not proved (read first)

- **Nothing here is connected to the compiler by a theorem.** `Semantics.Plan` is a reference plan language that
  `Eval/Plan` does not emit; no function builds a `Program.Plan` from an `EvalPlan`, and the Plan and Source proof branches
  never meet (`Plan/AGENTS.md` pitfall: "no theorem connects them"). "Theorem 31.3 proved" is about this plan language.
- **Source admits a narrow fragment**: bare-slot, sum-aggregation, identity-nonlinearity einsum; no `iter`, predicates,
  unary reads or Iverson factors. A second, *unproved* entry (`admitSourceAffine`) also admits integer-affine/constant LEFT slots and
  sum-only scatter.
- **Scans have almost no formal coverage**: `Plan/ScanHistory` certifies one fixed three-tensor recurrence, not `CheckedScanPlan`.
- **Production-facing guarantees** are only (a) the shared resolver seam (`Source.Adapter` calls the production
  `assignUIDs`/`resolveDecls`) and (b) the executed differential harness, which is evidence, not proof.
- Nothing in production outside this tower imports `LeanNCD.Semantics`; `LeanNCD.lean` does not re-export it.
- The tower is a specification and differential oracle, frozen at the einsum fragment. For the
  assessment and roadmap (one generic adequacy theorem and shared `admitAffineWrite` admission), see
  [`../../docs/lean_architecture_assessment.md`](../../docs/lean_architecture_assessment.md) section 07 evidence.

## Layers and entry modules

| Layer | Modules | Contract |
|---|---|---|
| Typed expressions | `Types`, `Expr`, `Interpret`, `Readiness`, `Completeness` | typed values/declarations/registries; structurally admitted expressions; strict interpretation with footprints; `evalReady` separates unavailable reads from ready undefinedness (`evalWith` alone does not: use the readiness entry to classify eligibility); whole-array completeness |
| Programs and models | `Collection`, `Program`, `Models` | `Collection`: Naperian coordinate families as functions, pullback contravariant, finite additive pushforward covariant (generic laws, not Cat/Functor/Kan machinery). `Program` uses it for finite typed statement/valuation tags and guard-admitted domains. `Models` tracks complete input presence (including empty tensors), all defined equations, equation-operator fixed points and a nonconstructive unique-model projection. Only defined carriers need `AddCommMonoid`; nonlinear body primitives do not acquire sum-preservation laws |
| Relational machine | `Machine`, `Invariants`, `Soundness`, `Ranks`, `Measure`, `Progress` | immutable published values, retained accumulators, finite tagged pending occurrences. Reached success is a complete model, unique among all models, projecting to the denotation; a reachable ready failure excludes every model. Dependency blocking is not failure. Ranks are per *address* (from each occurrence's strict footprint), not per tensor; ranked maximal runs succeed or explicitly fail |
| Executable machine | `ExecutableState`, `ExecutableSelection`, `ReferenceExecutor`, `RationalReference` | computational refinement of the `Step` edges (`Event.legal_step`); complete duplicate-free ordered `Executor.Schedule`; `runValidated` checks input presence first; `runFuel` is a debug API (exhausted is neither success nor failure); `run` uses a proved bound. Exact rational primitives and the closed reciprocal/square registry. No native floats, no runtime rank checker |
| Plan layer | `Plan/*` (see `Plan/AGENTS.md`) | Part V slices 1-5: singleton/fused commands, retirement and typed same-sort buffer reuse, exact boundary layout checker, Lemma 31.2, Theorem 31.3, Lemma 32.1, bounded full-history scan (`ScanHistory`) |
| Source layer | `Source/*` | see below |
| Differential harness | `test/Semantics/Harness/{Oracle,Observation,Diagnostics,NumericalProfile,NativeLegs,Differential,SortedDifferential,OracleSortRules,OracleMixedFixtures,OracleMixedEval,OracleMixedDifferential}` (test tree); `Source/Carrier` stays here | ~3,200 lines outside the library (2,103 first-moved plus 1,091 mixed-sort), **0 theorems**; see below |

### Source layer

Entry modules: `Source/Context.lean` (UID-keyed dependent valuations, coordinate equivalences, full-domain index pullbacks, generated-only alpha
transport), `Source/Adapter.lean` and `Source/Admission.lean` (admit resolved snapshots and raw parsed programs through the production resolver,
preserving original declaration and statement identities), `Source/Statement.lean`/`Program.lean` (lower admitted statements into term-local typed expressions
and role-based multi-target Programs), `Source/Schedule.lean` (every occurrence and full defined publication domain; runs the validated rational executor),
`Source/ProgramCorrespondence.lean` (actual Program collection agreement with independently specified original-read global fibers; `models_iff_global`),
`Source/RawCorrespondence.lean` and `Source/RawSemanticConnection.lean` (actual successful raw admission preserves declarations and indexed statements/terms/factors/slots
through the name-keyed resolver memo; certified raw-coordinate read/output witnesses).

- Admitted bare-slot fragment: pinned nat/real axes; real tensor/linear declarations with explicit roles; all input bindings (including unused/empty tensors);
  exact domains and shape/lengths; term-local contraction support.
- `admitRawSource_fields`/`_certified` require actual admission success; `admitRawSource_reached` requires an actual complete validated rational outcome. Equations and uniqueness are relative
  to `result.input`; denotation is output-restricted. **Not claimed:** independent raw denotation, parser correctness, global mint injectivity, input-buffer certification, unconditional completion, float parity.
- `Source.Provenance` certifies original-ID inverses; `Source.Permutation` preserves tagged collection and whole-store models (not event order); `StatementPermutation.successful_results` equates whole stores of completed rational executions
  under a statement permutation when inputs agree (it does not assert completion or equal traces).
- `interpret_contract_reindex` (`Source.Lowering`) preserves nested reduction interpretations under coordinate reindexing without changing factor order.
- **Two admission entries.** `admitSource` (default raw-parse chain) refuses affine and scatter statements. `admitSourceAffine` (the differential's reference entry, via `sourceDebugAffine`) also admits integer-affine and constant
  left-hand slots and sum-only scatter (colliding writes sum). Read slots stay bare; affine reads stay refused. `AdmittedOutput` carries `dest` (a function, for the proof chain) and `forms` (integer-affine `WriteForm` per destination axis, as data, for the oracle),
  tied by `AdmittedOutput.FormsSpec` (proved by `admitOutput_formsSpec`/`admitAffineOutput_formsSpec`; deliberately not a field). **Explicit gap:** affine statements have no raw-parse theorem (`admitStatement_fields` covers bare statements only), nothing proves a raw reading of `forms`,
  and the oracle's collision sum is tested, not proved. (`admitStatement`'s `.assign` arm and `admitAffineWrite` share one `admitAssignWith`; it is public because `admitStatement_original` unfolds it from `Provenance.lean`.)
- Tropical carriers: `admitSourceSorted` (a `sorted` flag on `admitSourceAffine`) admits `max`/`min` statements as sort-free structure and selects one carrier per program from `sortKeys`; a mix is `SourceCause.sortSelection`. The unsorted entries still refuse `max`/`min` (`nonSum`).

### Differential harness (evidence, not theorems)

Location: the modules are in `test/Semantics/Harness/` (module names `Semantics.Harness.*`, listed in the `SemanticsSpecTests` globs). They keep their
original namespaces (`LeanNCD.Semantics.Source.Oracle`, `.NativeLegs`, `.Differential`, ...) because pinned `#guard`/`info` strings print constructor
names; they are outside `#audit_axioms LeanNCD.Semantics` only because nothing the library imports reaches them, so do not import them from `LeanNCD/`.
`Source/Carrier.lean` (`Oracle.Carrier`, `Oracle.SelectionError`, the carrier table) belongs to the specification:
`SourceCause.sortSelection` (`Source.Adapter`), `sourceInputBindingAt` and `runSourceAt` (`Source.Schedule`) consume it inside this tower,
not in the production compiler/evaluator. The namespace `LeanNCD.Semantics.Source.Oracle` is split across two libraries
(`Carrier` in `SemanticsSpec`, `Harness/Oracle` in `SemanticsSpecTests`): a new library declaration can collide with a harness name
and fail only the `SemanticsSpecTests` build. The harness is also outside the hygiene ratchet (`check-hygiene.py` scans `LeanNCD/` only), so keep process markers and `#eval`/`run_cmd` out of it by hand.

The four legs: the independent exact oracle (`Source.Oracle`, generic in a scalar carrier: `Oracle.Carrier` = `admits`, `ofRat`, `observe`; `0/1/⊕/⊗` from `[Semiring K]`), the Core leg (reference executor via `runSourceAt`), the production
legacy leg (`TLProgram.eval`) and the production checked leg (`compileToScheduled` → `prepareEvalPlan` → `runPreparedDense`, `Source.NativeLegs`). Entry points: `Source.compareSource`/`renderSourceComparison` (real programs);
`Source.SortedDifferential.compareSortedSource` is a SIBLING harness (tropical profile: finite reads integers within ±2^20, per-occurrence sum of magnitudes within 2^20, `±inf` its own class);
mixed-sort/copy-form programs: `test/Semantics/Harness/OracleMixedDifferential.lean` (`compareMixedSource`, with `OracleMixedEval` and `OracleMixedFixtures`; test-side so production never imports the independent rule predictor `test/Semantics/Harness/OracleSortRules.lean`; scope and not-covered list in `../../../papers/semantics/oracle_sorts_record.md`).

- `Oracle.standardCarriers` is a first-match table keyed on (aggregation, destination element type): `sum` real, `max` max-plus (`Tropical (WithBot ℚ)ᵒᵈ`), `min` min-plus (`Tropical (WithTop ℚ)`). A further semiring is one carrier record plus one table entry
  (`SourceOracleCarrierTest` does it with a toy Boolean carrier; the limit is the DSL, `AggOp` is closed).
- Nothing in `Oracle`, `Observation`, `Diagnostics`, `NativeLegs`, `NumericalProfile` or `Differential` is a theorem: the oracle is tested against, not proved equal to, `globalFiber`, and bit parity holds only on the bounded-integer, f64-declared profile.
- **Independence caveat:** the oracle and the Core leg share the semiring instance and `ofRat`/`observe`, so their parity checks scheduling and where embedding and observation happen, not those functions or the algebra (pinned by hand-valued fixtures; `⊗ = +` is checked against production by the hand-valued tropical fixtures and the duality property).
- Production-only coverage (the oracle has no per-tensor sorts and no cast): the negation-duality property (`Eval.Plan.DualityTest`), the bool → tropical read cast (`Eval.Plan.BoolCastTest`), the real → bool coerce, and the copy-form multi-writer groups (`Eval.Plan.CollectPlanTest`).
- Known structural conditions (`StructuralCondition`: `usedDType`, the single-writer `scatterExtentOverridesDeclared`) and the B5/scatter eligibility predictor are documented with their fixtures in `../../../papers/semantics/source_correspondence_record.md`,
  `additive_b5_record.md`, `additive_s2a_record.md`, `additive_s2b_record.md`, `additive_s3b_record.md`. Scan-local multi-axis slots stay refused by capability (`multiAxisScatterLhs`). Same-LHS multi-statement programs are summed by every backend and compared by value on all four legs.
- Parked: merging the two sibling harnesses, tropical receipt re-check and Program theorems, f32 tropical comparison.

## Tests and audit

Nondefault `SemanticsSpecTests` (the `Semantics.*` entries of `lakefile.toml` are the authoritative list) includes `Semantics.{Expression,Native,Contract,CollectionModel,ReferenceMachine,RankedMachine,ExecutableReference}Test`, the `Semantics.Plan*Test` modules and `Semantics.PlanFixtures`
(see `Plan/AGENTS.md`), the `Semantics.Source*` fixture/test modules, and `Semantics.AxiomAudit`, which fails the build if any declaration under `LeanNCD.Semantics` reaches an axiom outside `propext`, `Classical.choice`, `Quot.sound` (no `sorry`, `native_decide`, new `axiom`).
New modules must be imported by `LeanNCD/Semantics.lean` **and** live in namespace `LeanNCD.Semantics` to be audited: the audit sees only what `LeanNCD.Semantics` imports, so a module under `test/` is unaudited whatever its namespace. `#print axioms` lines inside library modules are print-only noise: the audit is the mechanism.
Semantics tests build a `ResolvedProgram` only through `resolvedOf decls stmts` (`test/Semantics/SourceSnapshotBuilder.lean`); a new `ResolvedProgram` field is added there (or has a default), not in each test. The old anonymous constructors forced 39 edits in 21 files for `scanSeeds`.
The one link from the tower to the categorical base, `existing_stmat_seam` (the realized `StMat` for `-2 i + 3` against the raw affine value), lives in `test/Bridge/StMatSeamTest.lean` (the nondefault `CategoricalSpecTests` library; the default `Tests` library contains no `Bridge` modules).

## Scope

This is semantic validation, not an execution-backend replacement. Scalar sorts and carriers are open; operations are data, not assumed machine-float semiring laws. Contexts are typed valuation spaces with product extension, not named affine syntax.
Covered: the admitted array/heterogeneous expression fragment, finite additive program models, reference-machine soundness, bounded read-only pure-einsum correspondence, and the Part V slices 1-5 plan layer.
Deferred: general source checking beyond the finite read-only fragment; syntactic substitution (only reduction-binder reindexing is proved); raw writes beyond the unproved affine entry; rank synthesis; cyclic solving and general unique-model existence;
complete categorical/backend interpretation; any relation to `EvalPlan`, scans or the compiler (translation validation); general scan recognition, two-buffer last-reader liveness, copy/relocation, in-place kernels and cross-sort reuse.

Records: [implementation plan](../../../papers/semantics/expression_readiness_plan.md), [authoring verification](../../../papers/semantics/expression_readiness_authoring_record.md),
[Part V slice records](../../../papers/semantics/plan_layer_slice4_record.md) and `plan_layer_slice5_record.md`, [source correspondence record](../../../papers/semantics/source_correspondence_record.md).
