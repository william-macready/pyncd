# Section 7: formal semantics (`LeanNCD/Semantics`, `experiments/indexed_execution`)

> **Evidence appendix to [`../lean_architecture_assessment.md`](../lean_architecture_assessment.md).** Reviewed against commit `097db840` (14 Dec 2026); file:line references are valid at that commit only and will drift. Nothing here was built or run; `[verified]` = read in code, `[suspected]` = inference. Produced by an independent reviewer under the shared brief in [`00-method.md`](00-method.md).


Code state: `097db840`. All counts below are from grep/wc/git at this commit. Nothing was built.

## 1. Map

**Size.** `LeanNCD/Semantics/**/*.lean`: 16,088 lines in 68 files (including the two AGENTS.md files, 319 lines). The tree has three parts plus a sidecar.

**Core (top level, about 2,100 lines; last code change 2026-10-08).** These modules make up a typed semantic language and its reference machine:

| Layer | Modules | What it is |
|---|---|---|
| Typed expressions | `Types` (108), `Expr` (32), `Interpret` (68), `Readiness` (97), `Completeness` (197) | `Expr K σ r Γ τ`, an intrinsically typed expression family indexed by valuation space `Γ` (`lit/read/iverson/binary/reduce/tab/at/prim`). `interpret` is strict, `evalReady` separates unavailable reads from undefinedness, and footprints are included. |
| Programs and models | `Collection` (75), `Program` (96), `Models` (96) | `Program K σ r` is a dependent record (statements, valuations, guard, destination, body). `collect` is a finite additive pushforward. `Models` is the fixed point of the equations, and the denotation is the unique model. |
| Relational machine | `Machine` (89), `Invariants` (194), `Soundness` (120), `Ranks` (52), `Measure` (153), `Progress` (192) | Small-step `Step` (contribute/publish/undefined). Proved: success gives the unique model, and a ranked program never blocks. |
| Executable machine | `ExecutableState` (119), `ExecutableSelection` (122), `ReferenceExecutor` (192), `RationalReference` (29) | A computable executor whose events are proved `Legal` Machine steps (`Event.legal_step`). `run` and `runValidated` are built on it. |

**Plan branch (`Semantics/Plan`, 6,094 lines; last change 2026-10-15).** This is the "Part V" abstract plan language over the same `Program K σ r`: commands `initZero/acc/pub/retire` over an allocation-indexed `Memory`. `checkPlan` decides `Valid` exactly (`checkPlan_iff`). `step_R` and `step_failed` give a forward simulation into the reference executor's states (`refState`), and `terminal_adequacy` plus Theorem 31.3 follow from it. The Plan theorem families are:

- singleton: `Correctness`;
- fused, derived by `expand`: `Fusion` and `FusionCorrectness`;
- fault-wrapped: `Faults`;
- `ScanHistory/` (11 files, 2,115 lines): one hand-built `Plan` for one fixed recurrence, `H0 = X+Z`, `H(n+1) = X + F(Hn)` (`ScanHistory/Recurrence.lean:10-13`).

**Source branch (`Semantics/Source`, 7,197 lines; last change 2026-11-01).** The proof chain runs:

1. production resolver (`assignUIDs`/`resolveDecls`, called by `resolveSource`, `Adapter.lean:105`);
2. `adaptSource`;
3. `admitSource`, which produces `AdmittedSource` (`Admission.lean:752`);
4. `elaborateSource`, which produces `Program` (`Source/Program.lean:120`);
5. `runSource`, which goes through `ReferenceExecutor` (`Source/Schedule.lean:182`).

Correspondence then holds at three levels:
- body and fiber level: `Fiber`, `Correspondence`;
- program level: `ProgramCorrespondence.collect_correspondence`, `models_iff_global`, `sourceResult_global*`;
- raw-AST level: `RawCorrespondence.admitRawSource_fields`, then `RawSemanticConnection.admitRawSource_reached(_denotation)`.

**Sidecar (in the same Source namespace, about 2,250 lines, 0 theorems).** `Carrier` (133), `Oracle` (251), `Observation` (379), `Diagnostics` (182), `NumericalProfile` (396), `NativeLegs` (277), `Differential` (423), `SortedDifferential` (205). Together they form a four-leg differential harness:
- the independent exact oracle;
- the Core leg (reference executor);
- the production legacy leg (`TLProgram.eval`);
- the production checked leg (`compileToScheduled`, then `prepareEvalPlan`, then `runPreparedDense`; `NativeLegs.lean:217-245`).

**Spike.** `TensorLogicSemanticCoreSpike.lean` (364 lines) is its own `lean_lib SemanticCoreSpike` and is not imported by `LeanNCD`.

**Who calls whom.**
- Nothing in `LeanNCD` outside `Semantics/` imports `LeanNCD.Semantics` (only `LeanNCD.lean:158` re-exports it).
- In the other direction, `Semantics` imports production in 8 places:
  - `Exec.Uid` (Types);
  - `DSL.Ast` (Carrier);
  - `DSL.Pipeline.Structural` (Adapter);
  - `Eval.Entry` and `Eval.Plan.Adapter` (NativeLegs);
  - `Eval.Error`, `Bridge.Realize` and `DSL.Pipeline.Lowering` (Spike only).
- Consumers: 87 test modules in `test/Semantics`, plus `experiments/indexed_execution`.

**`experiments/indexed_execution`.** 139 files and 28,056 lines in the nondefault `IndexedExecutionExperiment` target, last changed 2026-11-14. It is organised by filename prefix:

| Prefix | Files | Lines |
|---|---|---|
| Component | 44 | 7,954 |
| Operational | 15 | 4,430 |
| Ranked | 22 | 4,185 |
| AffineScan | 17 | 4,141 |
| Composition | 15 | 2,869 |
| Witness | 13 | 2,543 |
| Source | 8 | 675 |
| Execution | 2 | 598 |
| Open | 2 | 539 |
| Effect | 1 | 122 |

Of the 139 files, 50 are Test/Fixtures/Audit modules. They build on `LeanNCD.Semantics.{Models, RationalReference, Ranks, Plan.ScanHistory.Core, ...}`. This is the only place in the repo that uses Mathlib `CategoryTheory` (3 files: an actual quotient category and `semantics` functors). `IndexedAffineScan*` is the only Lean code that inspects a production `CheckedScanPlan` from a semantics angle (`IndexedAffineScanProfile.lean:1-30` reads `c.raw.baseBlock`, `baseCaptures`, `boolToTropical`, `realToBool`). The directory has no AGENTS.md; its documentation is about 135 lines at the top of the root `leanncd/AGENTS.md`.

## 2. What is wrong or costly

### F1. The semantic tower runs in parallel to the compiler: no theorem reaches Pipeline, Compile or EvalPlan [verified]

- **No Semantics.Plan to Eval.Plan link.** `Semantics/Plan/AGENTS.md:48` says so itself ("no theorem connects them"). Grep finds no `EvalPlan`/`CheckedEvalPlan` reference in `Semantics` outside `NativeLegs`/`Differential`, which are executable.
- **`Semantics/Plan/Syntax` does not duplicate `Eval/Plan/Types`.** It is a different language. Its commands are over abstract `OccRef P`/`DefAddr P` of a dependent `Program K σ r`. `Eval/Plan/Types.lean` is a positional Float/bits IR (`TensorSlot := Nat`, `ScalarDType`, `ScalarConst` as bit patterns). Nothing keeps them in sync because nothing relates them.
- **The Plan layer has no producer.** No function builds a `Program.Plan` from anything except `ScanHistory.plan` (`ScanHistory/Plan.lean:28`), `Allocation.canonical` (`Syntax.lean:45`) and hand-built test plans. `checkPlan` is a complete decision procedure that nothing upstream calls.
- **The two proof branches never meet.** No `test/Semantics/Plan*` module imports `Semantics.Source` or uses `elaborateSource`.
- **Production moved on without Semantics.** Since 2026-11-03 there have been 103 commits touching `LeanNCD/Eval` or `LeanNCD/DSL` and 0 touching `LeanNCD/Semantics/*.lean`. These include scan alignment, guarded causality, mask propagation, state scatter, Boolean sorts and CTC.

Why it hurts: the owner may read "Theorem 31.3 proved" as a statement about the compiler. It is a statement about a reference plan language that the compiler never emits. The only production-facing guarantees are (a) the shared resolver seam (F10) and (b) the executed four-leg differential, which is evidence rather than proof (`Semantics/AGENTS.md:146-148` is honest about this).

### F2. Scans, the area that is actually tangled, have essentially no formal coverage [verified]

- **The proved Source fragment is narrow.** It is sum aggregation, identity nonlinearity, bare-slot einsum, f32/f64 element types and no iteration. Refusals:
  - `Adapter.lean:284,414` refuses `.iter` (`unsupported .iteration`);
  - `:418-420` refuses complex and predicate types;
  - `Admission.lean:508-509` refuses Iverson and unary reads;
  - `Admission.lean:662,664` refuse `nonSum` and `nonIdentity`;
  - `Admission.lean:803` refuses `.iterAt/.iterNext` slots (`scanSlot`).
- **Affine and scatter writes are admitted only by a second, unproved entry**, `admitSourceAffine` (`Admission.lean:917`). AGENTS lines 111-113: "EXPLICIT GAP".
- **`ScanHistory` covers exactly one program shape.** It is three tensors with `X`, `Z`, `H` hard-coded and UIDs 10, 11, 12 (`ScanHistory/Core.lean:28-40`). It spans 2,115 lines and 172 theorems. It shows that the Plan layer can express a bounded history. It says nothing about `CheckedScanPlan`, state rows, step masks, state scatter, scan seeds or tropical scans.
- **The core expression language can express more than Source admits.** `Expr` has `iverson`, `prim` and `tab`. The gap is admission, not the core.

### F3. A test harness lives inside the `LeanNCD` library and pulls the whole backend into "Semantics" [verified]

- **No theorems.** `Oracle`, `Carrier`, `Observation`, `Diagnostics`, `NumericalProfile`, `NativeLegs`, `Differential` and `SortedDifferential` contain 0 `theorem` declarations (per-file counts) and 132 defs.
- **They are the only reason the production `LeanNCD.Semantics` imports `Eval.Entry` and `Eval.Plan.Adapter`.** Every `import LeanNCD` therefore compiles a differential harness, and every change to `Eval.Entry` result types can break the Semantics library build, not only its tests.
- **There are two sibling harnesses.** `compareSource` and `compareSortedSource` are separate, and AGENTS line 136 lists "merging the harnesses" as parked. A third, mixed-sort harness lives test-side (`test/Semantics/OracleMixedDifferential.lean`). The placement is inconsistent: the mixed one is test-side and the first two are in the library.

### F4. The Spike is a superseded duplicate with a misleading location and no axiom audit [verified]

- **It duplicates the core.** `TensorLogicSemanticCoreSpike.lean` redefines `Bin` and `Ops.combine` (lines 26-32 against `Expr.lean:5-10`), an `Expr` with `lit/read/binary/reduce` (lines 34-39), `footprint`, `foldValues`, `evalWith`, `evalReady`, `ready_consistent` and `evalReady_stable`. All are names that `Interpret.lean` and `Readiness.lean` re-implement in typed form.
- **The audit does not cover it.** Its namespace is `LeanNCD.TensorLogicSemanticCoreSpike`, which is outside `#audit_axioms LeanNCD.Semantics` (`test/Semantics/AxiomAudit.lean:73`). The audit also imports only `LeanNCD.Semantics`, which does not import the spike.
- **One test uses it.** Its only consumer is `test/Semantics/ContractTest.lean:97-99` (`existing_stmat_seam`, one equation via `integerCoordinate_eq`).
- **That test is the only link from the semantic tower to the categorical base.** `Bridge.Realize`'s `StMat` is not referenced anywhere else in Semantics.
- **It is stale.** Last change 2026-10-06. It contains 55 `example`/`#eval`/`#print axioms` commands.

### F5. Admission has a copy-pasted second entry and an inversion-proof pattern [verified]

- **`admitAffineWrite` is a copy.** `Admission.lean:879-900` reproduces the `.assign` arm of `admitStatement` (`:660-680`) line for line. The differences are `outputForms` + `admitAffineOutput` in place of `outputIndices` + `admitOutput`, and one fewer constructor match. Because it is a copy, the affine path has no `StatementFields` theorem. The gap is structural, not inherent.
- **22 inversion theorems** (`*_fields`, `*_declarations`, `*_classifies`) re-derive after the fact what each `Except` function checked:
  - 12 in `Admission`/`Adapter`;
  - 10 in `RawCorrespondence`.

  Example: `admitStatement_fields` (`:697-746`) is 50 lines of `split at h` / `cases` that re-walk `admitStatement`'s control flow.
- **The cost.** `Adapter` + `Admission` + `RawCorrespondence` come to 2,335 lines for the bare read-only einsum fragment. Any added refusal or new `Stmt`/`LHSSlot` constructor needs edits in the function and also in its inversion proof.

### F6. The Theorem 31.3 corollaries are stated three times [verified]

- **The copies.** The five theorems `done_correct`, `failed_correct`, `done_or_failed`, `done_of_model` and `done_iff_model` exist in:
  - plain form (`Correctness.lean:114-181`);
  - `_F` form (`FusionCorrectness.lean:179-248`);
  - `_FE` form (`Faults.lean:201-268`), plus partial `_E`.
- **`done_correct_F` is `done_correct` with one lemma renamed** (`terminal_adequacy_F`). The bodies are token-identical.
- **The fused version subsumes the singleton one.** `Valid` contains `singleton : π.Singleton` (`Validity.lean:32`) and `expand_singleton` exists (`Fusion.lean:20`).
- **The pattern doubles every new variant.** A scan or reuse variant would add a fourth and fifth copy. Each copy is about 70 lines.

### F7. 354 `#print axioms` in library modules [verified]

- 31 library files contain 354 `#print axioms` lines in total, for example `Plan/Validity.lean` 28, `ScanHistory/Coverage.lean` 34, `ScanHistory/Prefix.lean` 31.
- `AxiomAudit` already audits the whole namespace and fails the build on violations, so these are pure build-log noise on every `lake build LeanNCD`.

### F8. Context binder-renaming machinery has no library consumer [verified]

- **The unused code.** `Source/Context.lean` lines 287-493 (about 200 lines) have no library consumer:
  - `Context.mapUID`/`mapUIDTransport`;
  - `BinderScope`, `renameBinders`, `binderTransport`;
  - `RequestFresh`, `requestedUID`, `renameBindersRequested`, `requestedBinderTransport`.

  Grep across `LeanNCD` outside `Context.lean` finds 0 users; only the `SourceBinding*Test` modules use them.
- **`IndexMap.comp` has 0 users anywhere.**
- AGENTS presents "generated-only alpha transport" as a feature, but nothing consumes it.

### F9. Semantics tests break on unrelated production record changes [verified]

- `SourceSnapshot.resolved : ResolvedProgram` embeds a production pipeline record. Commit `b7e32fa3` (state-scatter scan marker) added the `scanSeeds := []` field to `ResolvedProgram` (`DSL/Pipeline/Types.lean:33`).
- That forced 39 edits across 21 `test/Semantics` files, because the tests use anonymous constructors (`⟨decls, stmts, {}, ∅, []⟩`), which ignore field defaults.
- This is the observed maintenance cost of Semantics on a production change. It is test churn, not proof breakage.

### F10. The real proof burden on the compiler sits in the resolver seam [verified]

- **The seam.** `DSL/Pipeline/Structural.lean:648-720` holds proof-support code that exists for `RawCorrespondence`: `sourceUIDRelabel`, `AxisSpec.mapUID_sourceUIDRelabel*`, `assignUIDs_eq_inline`, `assignUIDs_mapUID(_covered)`.
- **How much the Source proofs lean on it.** They reference `traverseAxes*` 49 times, `sourceUIDRelabel` 31, `AxisSpec.mapUID` 8, `Decl.mapUID` 7 and `assignUIDs*` 4.

What breaks when someone changes the compiler:

| Change | What breaks |
|---|---|
| UID minting, `assignUIDs`, `Decl`/`AxisSpec` traversal | Production proofs in `Structural.lean` and Source proofs (`Adapter`, `Admission`, `RawCorrespondence`) |
| `Stmt`/`LHSSlot`/`IdxExpr`/`Decl` constructors | Match arms in `Admission` (9 sites) and `Adapter` (`tensorDecl` and its `_classifies` proof) |
| `ResolvedProgram` fields | 39 test constructor sites (F9) |
| Eval result/report types | The library harness (F3) |
| Anything in scheduling, routing, specialization, `Compile.lean`, `Check.lean`, scans, JAX | No proofs. Only the differential fixture expectations in `test/Semantics/SourceDifferential*`. |

### F11. Verbose dependent spellings and a name collision [verified]

- 147 occurrences of `(σ.signature t.val).axes`/`.sort`-style projections.
- 77 occurrences of `source.source.table.declarations` / `admitted.source.table.declarations`. `AdmittedSource.source : AdaptedSource` creates the `source.source` stutter.
- This is ergonomic noise in every Source and Plan signature and makes the 300-character theorem statements hard to read (for example `RawSemanticConnection.lean:269-283`).

### F12. `indexed_execution` couples to production but is never built by default [verified coupling; suspected rot]

- **It depends on production.** `IndexedAffineScanProfile.lean:1` imports `LeanNCD.Eval.Plan.Scan`, and `IndexedAffineScanRead.lean:1` imports `Eval.Plan.Coordinates`. 15 files import `LeanNCD.Semantics.*`.
- **Root `AGENTS.md:371` says "No production imports". That is false.**
- **Production has moved since its last change.** `Scan.lean`/`Coordinates.lean` have had 5 commits since its last change, and `defaultTargets = ["LeanNCD", "Tests"]` excludes the experiment.
- I could not build it. Whether it still compiles is unverified (see section 6).

### F13. Library modules mix proofs, fixtures and narrative [verified, minor]

- 48 `example`/`#eval`/`#guard` commands sit in library files (most in the Spike, plus `ScanHistory/*` and `Plan/Validity`).
- Comments carry slice tags (`S2b:`, `S3a`, `B5c`, `D5, D14`) that describe history rather than invariants, for example `Admission.lean:902-907,928-947`.

## 3. Category-theoretic / functional restructuring

**What the stack is.** It is a chain of languages joined by partial translations (Kleisli arrows in `Except SourceDiagnostic`) and by simulations between transition systems:

```
TLProgram ──resolve (production)──▷ ResolvedProgram ──admit⇀──▷ AdmittedSource ──elaborate──▶ Program K σ r
                                                                                                   │ Models / denotation (fixed point)
                                    Plan π  ──(R, lax square)──▷  Executor ──(Event.legal_step)──▷ Machine
```

Three structural observations follow, each with a concrete payoff. After them come the places where categorical vocabulary would not pay.

**(a) Admission is a partial map whose graph is proved after the fact. Make the graph the type (parse, don't validate).** Today `admitStatement : Stmt → Except D AdmittedStatement` is paired with `StatementFields ast a : Prop` and an inversion theorem. Sketch:

```
-- design sketch, not compiled
admitStatement : (ast : Stmt) → Except D {a : AdmittedStatement // StatementFields ast a}
-- or: each combinator (astRead, admitOutput, admitTerm) returns its own Fields witness,
-- and the do-block assembles them, so the proof is built alongside the value
```

- What it deletes: most of the 22 inversion theorems (F5), which are the "re-walk the control flow" proofs. The fields are then constructed where each check happens.
- What it fixes: `admitAffineWrite` gets its theorem by construction once it shares the combinators.
- Cost: L, and the payoff arrives only if the Source fragment grows (nonlinear, Iverson, scans). If the Source layer is frozen, do not do this. Do only the S-sized de-duplication (P2-a).

**(b) Simulation is a lax morphism of labelled transition systems, and Theorem 31.3 is a property of the morphism, not of each plan variant.**

```
structure LTS where State : Type; step : State → Option State; Obs : Type; obs : State → Option Obs
structure Simulation (A B : LTS) where
  R      : A.State → B.State → Prop
  step   : R a b → A.step a = some a' → ∃ b', B.Reaches b b' ∧ R a' b'    -- lax square
  final  : R a b → A.obs a = some o → B.obs b = some o
-- Theorem 31.3 (a)-(c) proved ONCE for any Simulation into Executor whose target is Machine-adequate
```

- **What it deletes.** The plain, `_F` and `_FE` copies of the five corollaries in F6 (about 140 lines now) become one-line instances.
- **What it makes cheap.** Each future plan variant (scan, reuse, a real compiled plan) proves only its own `Simulation`.
- **Fusion is a pullback.** `expand` is the monoid homomorphism `flatten : List (List Ann) → List Ann`. `runPlan_agree` says fused semantics is singleton semantics pulled back along it, so the fused simulation is the singleton simulation composed with a stuttering simulation.
- **Faults fit too.** The `Faults` wrapper is an LTS with an extra error observable.
- **Where to stop.** This is the one place where a small categorical interface (composable simulations) removes repeated code. Do not go further, for example to a `Category LTS` instance: nothing composes more than two simulations.

**(c) The missing arrow is a translation-validation square, not more theory.** What the owner wants from the semantics is a square:

```
ResolvedProgram ──compile (production)──▷ EvalPlan
      │ admit/elaborate                       │ decode? (missing)
      ▼                                       ▼
   Program  ◁──────────────────────────  Program.Plan  (checkPlan decides Valid; Valid ⇒ 31.3)
```

- **The decision procedure already exists.** `checkPlan_iff` is the decision procedure that translation validation needs. What is missing is `decode : EvalPlan → Option (Program.Plan (elaborate adm))` for the einsum fragment, plus a value-level link (`Dense` against a rational oracle; floats stay outside the theorem).
- **This is the only route by which the Plan layer's 6k lines constrain production.** It is L-sized research work.
- **The tower is lopsided.** All the categorical effort (the quotient categories and functors in `indexed_execution`) went into composition laws. Nothing went into this arrow.

**Already right; do not elevate.**
- `Collection.pullback`/`pushforward` (with id, comp and additive laws) is exactly the covariant/contravariant Naperian-family structure. `Program.collect` uses it directly. A Mathlib functor instance would add vocabulary and delete nothing.
- The same goes for `Context`'s `IndexMap` category: `IndexMap.comp` has 0 users (F8).

**Where categorical framing would NOT pay.**
- `Validity`'s Bool/Prop pairs. That is a decidability/reflection issue (and a documented instance-search trap, `Plan/AGENTS.md:40`), not a categorical one.
- `ScanHistory`. Calling a single hand-built instance a trace or Elgot construction is vocabulary only. It would pay only if the production scan were given semantics. Then the right shape is a uniform iteration operator on `Program` (an initial-algebra/catamorphism over `Fin (N+1)` with `history_unique` as the uniqueness law), and `ScanHistory/Recurrence.lean:22-29` already has that law.
- The differential harness. It is test plumbing, and a "four-leg cone" framing adds nothing.
- `indexed_execution`'s quotient categories. They are interesting, but nothing in production consumes them.

## 4. Concrete improvements

**P1 (do first; small, behaviour-preserving, high clarity gain)**

1. **Decide and document the status of the tower (S, no risk).** Add a short "What is and is not proved about production" box to `Semantics/AGENTS.md` and the root AGENTS. It should say:
   - no theorem reaches Pipeline, Compile, EvalPlan or scans;
   - the proved Source fragment is bare-slot sum einsum;
   - `Semantics.Plan` has no producer.

   Acceptance: both files state it in one place, and the Plan pitfall at `Plan/AGENTS.md:48` is promoted. (This depends on open question 1.)

2. **Move the differential harness out of the `LeanNCD` library (M, low risk).** The modules are `Oracle`, `Carrier`, `Observation`, `Diagnostics`, `NumericalProfile`, `NativeLegs`, `Differential` and `SortedDifferential`. Move them into a `SemanticsDifferential` lean_lib under `test/` (or a `Tests`-only directory), next to `OracleMixedDifferential`.
   - Behaviour preservation: these modules contain 0 theorems, so `AxiomAudit` is unaffected; `Tests` keeps importing them.
   - Risk: mutation manifests anchor on these paths (`Differential.lean` in `source_correspondence_mutations_post.json` (6) and in additive B5c/geometry A/B; `Observation`, `NativeLegs` and `Diagnostics` also appear). Update the `file` fields in the same commit and re-run those manifests.
   - Acceptance: `grep -rn "import LeanNCD.Eval" LeanNCD/Semantics` returns nothing, and `LeanNCD.Semantics` imports no `Eval.*`.

3. **Retire the Spike (S, low risk).** Inline `integerCoordinate`/`integerCoordinate_eq` (about 15 lines plus the `signedPresentation` it needs) into `ContractTest`, or into a `Bridge` test. Then either delete `TensorLogicSemanticCoreSpike.lean` and the `SemanticCoreSpike` lean_lib, or move them under `spikes/`.
   - Acceptance: no Spike file in `LeanNCD/`, and the lakefile has no `SemanticCoreSpike`.
   - Update the 4 papers that cite it (`tensor_logic_semantic_core_spike_{plan,record}.md`, `expression_readiness_{plan,authoring_record}.md`) with a pointer to the commit.

4. **Snapshot builders in Semantics tests (S, no risk).** Add one helper, `snap (decls) (stmts) : SourceSnapshot`, or use `{ decls, stmts, env := {}, extNames := ∅ }` structure-instance syntax so that defaults apply.
   - Acceptance: 0 matches for `{}, ∅, []⟩` in `test/Semantics`, and the next `ResolvedProgram` field addition touches 1 test file instead of 21.

**P2 (worthwhile de-duplication)**

5. **Merge `admitAffineWrite` into `admitStatement` (S, low risk).** Parameterise the `.assign` arm by an output-admission function (bare `outputIndices >=> admitOutput` versus `outputForms >=> admitAffineOutput`).
   - Acceptance: one `.assign` body, and `admitStatement_fields` unchanged (the bare instance).
   - Mutation anchors: `Admission.lean` has 11 entries, so re-run them.

6. **One generic adequacy theorem for Theorem 31.3 (M, medium risk).** Introduce the `Simulation`/adequacy record from 3(b). Keep `done_correct`, `done_correct_F` and the rest as one-line wrappers, because names are mutation and doc anchors.
   - Acceptance: the bodies of the 5 corollaries exist once, and `Correctness.lean` + `FusionCorrectness.lean` + `Faults.lean` shrink by at least 120 lines.
   - Risk: `Plan/FusionCorrectness.lean` (5 anchors) and `Faults.lean` (9 anchors) need their manifests re-run.

7. **Delete the 354 `#print axioms` from library modules (S, low risk).** `AxiomAudit` covers them. If any papers record cites specific output, keep it in the test.
   - Acceptance: `grep -rc '^#print axioms' LeanNCD/Semantics` gives 0, and `AxiomAudit` still passes.

8. **Context binder machinery (S).** If open question 3 says it has no planned consumer, move `Context.lean:287-493` to a test-support module (or delete it, with its `SourceBinding*Test` users).
   - Acceptance: `Source/Context.lean` is under 330 lines.

9. **Give `indexed_execution` its own AGENTS.md and a status (S/M).** Move root `AGENTS.md` lines 5-136 into it, fix the "No production imports" claim, and choose one option:
   - (a) add it to a periodic gate (`lake build IndexedExecutionExperiment` in a scheduled check), or
   - (b) mark it frozen at `72de2b9e` and stop updating it.

   Acceptance: the root AGENTS "two skills" section starts with the skills table.

**P3 (only if the semantics is meant to grow toward production)**

10. **Ergonomic abbreviations (S).** Add `P.Shape t`, `P.Sort t` and `AdmittedSource.decls`, and rename `AdmittedSource.source` to `adapted`. Acceptance: the 147 + 77 long spellings drop to under 20. Touches many proofs, so do it with the next real change, not alone.
11. **Parse-don't-validate admission (L)** per 3(a). Only before extending Source to nonlinear, Iverson or scans.
12. **Translation-validation bridge `EvalPlan → Semantics.Plan` for the einsum fragment (L, research)** per 3(c). Acceptance: one `#eval` fixture where `prepareEvalPlan`'s output decodes to a `Plan` that `checkPlan` accepts, and a theorem `decode_valid → done_correct`.

**Leave alone (they look heavy but carry load)**
- **`Plan/Simulation.lean` (910 lines).** The longest proofs (`step_acc` 87, `step_pub` 85, `step_retire` 69, `step_init` 54) are an honest per-command case split. Splitting the file would not remove work.
- **Hand-written Bool checkers plus sound/complete in `Validity.lean`.** The obvious `decide`-based replacement walks into the documented `Fintype.decidableForallFintype` through the noncomputable `definedFintype` trap (`Plan/AGENTS.md:40`). `Validity.lean` also anchors 17 mutation controls. `checkAccMat_of_rest` and `checkPlan_nodup_redundant` are documented redundancy facts, not dead code.
- **The Oracle versus ReferenceExecutor duplication.** It is deliberate independence for the differential. Do not "reuse" one in the other.
- **`ScalarOps.add` versus `AddCommMonoid` `+` as two sources of addition.** This is intentional: ordered float folds have no laws, and coherence is passed as hypotheses where needed (`Completeness.lean:94,105`).
- **The dependent `Program K σ r` encoding.** It is the source of the verbosity (F11) but also of the proofs' simplicity. Fix the spelling (P3-10), not the encoding.
- **`R.retPub`/`R.dead` extra fields and `Faults` as a wrapper.** They keep the kernels untouched (`Plan/AGENTS.md:24,45`).
- **`AxiomAudit`.** It is the right mechanism and should be the only one (P2-7).

## 5. Docs drift

| File / location | Problem | Action |
|---|---|---|
| `Semantics/AGENTS.md:5-6` "separate from the production DSL evaluator and execution backends" | False since `NativeLegs` runs both production backends inside the library | Update (or make true via P1-2) |
| `Semantics/AGENTS.md:8-21` "Current artifact" | Slice chronology ("merged and pushed through `e9ae73f1`", slice numbering, fixture totals) | Replace with a 5-line stack summary (section 1 Map) and archive the chronology to `papers/semantics/plan_layer_slice5_record.md` |
| `Semantics/AGENTS.md:101-182` | About 80 lines of S2a/S2b/S3a/S3b/B5/B5c/F3-b narrative, mostly about production and differential-harness behaviour (`declaredShapeWins`, `fG`, `r1Surf`, extent conditions) | Archive to the records it already cites; keep at most 10 lines: the two admission entries, the unproved affine gap, the carrier table |
| `Semantics/AGENTS.md:195-197` "New modules must be imported by `LeanNCD/Semantics.lean` to be audited" | Incomplete: they must also be in namespace `LeanNCD.Semantics`. The Spike satisfies neither and is unaudited. | Update |
| `Semantics/AGENTS.md:237-246` Spike paragraphs | Accurate but never say "superseded by `Expr`/`Interpret`/`Readiness`" | Delete along with P1-3 |
| `Semantics/AGENTS.md:248-262` Scope | Lists deferred items but omits the biggest one: no connection to the compiled pipeline or scans | Add (P1-1) |
| `Semantics/Plan/AGENTS.md` | Accurate. Fixture counts check out: 239 `#eval check`, 277 example/theorem, 18 test modules. Line 48 ("no theorem connects them") is the most important sentence in either file. | Promote line 48 to the Purpose; otherwise keep |
| Root `leanncd/AGENTS.md:3-136` | The heading "Doing slice work here: two skills" is followed by about 130 lines on `indexed_execution` before the skills table (line 138) | Move to `experiments/indexed_execution/AGENTS.md` (P2-9) |
| Root `leanncd/AGENTS.md:371` "No production imports" | False: `IndexedAffineScanProfile`/`Read` import `Eval.Plan.Scan`/`Coordinates`, and 15 files import `LeanNCD.Semantics.*` | Fix |
| Root `leanncd/AGENTS.md:366` Source table row | Fine, but mentions "merge 7a551faa", which is historical | Trim |
| Comments with slice tags (`S2b:`, `S3a`, `B5c`, `D5, D14`) in `Admission.lean:902-947`, `Plan/*` | Historical; the reason lives in the records | Leave the code; strip tags opportunistically when editing |

## 6. Open questions and unverified claims

**Open questions for the owner**
1. **What is the semantic tower's intended role?** (a) A specification plus differential test oracle, frozen at the einsum fragment, or (b) the start of a verified or translation-validated compiler? Under (a): do P1 and P2 and stop. Under (b): P3-12 is the only work item that makes the 6k-line Plan layer bear on production, and scans would need a uniform iteration construct in `Program`, not more `ScanHistory`-style instances.
2. **Is `ScanHistory` a template or a one-off demonstration?** Nothing generalises it to `CheckedScanPlan`.
3. **Is the `BinderScope`/requested-freshness alpha transport (`Context.lean:287-493`) waiting for a consumer?** If not, it can move to tests.
4. **Is `indexed_execution` alive?** Last change was 2026-11-14, and it holds the only categorical-semantics machinery (functors, quotient categories). Should it be gated, frozen or archived?
5. **Should the `Faults` (D7) wrapper stay in the library?** Its theorems (`_E`, `_FE`, `error_despite_model`) have only test consumers.

**Claims I could not verify**
- Whether `IndexedExecutionExperiment` still builds at `097db840`. I did not build it. The symbols it reads (`baseBlock`, `baseCaptures`, `boolToTropical`, `realToBool`) still exist in `Eval/Plan`, but `assign?` was not found by a `def assign?` grep (it may be a method or an `abbrev`).
- That `done_correct` could literally be derived from `done_correct_F` via `expand_singleton` plus an `expand π = π` lemma for singleton plans. I found `expand_singleton` but not the converse identity lemma.
- The exact line reduction for P2-6 (an estimate from reading `Correctness`/`FusionCorrectness`; the `Faults` bodies were read only by signature).
- Whether any papers record cites `#print axioms` output from library files as evidence (P2-7 risk).

**Not read**
- `Plan/Memory.lean`, `Plan/Run.lean`, `Plan/Batch.lean`, `ScanHistory/{Prefix,Coverage,Model,Validity}.lean`, `Source/{Fiber,Permutation,Provenance,Observation,NumericalProfile}.lean` (outlined only).
- The `indexed_execution` sources beyond file headers.
- `papers/semantics/*` (350 files) beyond filename references.
