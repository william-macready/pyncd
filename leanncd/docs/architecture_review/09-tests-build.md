# Section 9: Tests, experiments, spikes and build organization (cross-cutting)

> **Evidence appendix to [`../lean_architecture_assessment.md`](../lean_architecture_assessment.md).** Reviewed against commit `097db840` (14 Dec 2026); file:line references are valid at that commit only and will drift. Nothing here was built or run; `[verified]` = read in code, `[suspected]` = inference. Produced by an independent reviewer under the shared brief in [`00-method.md`](00-method.md).


Code state `097db840`. All counts were measured in the worktree (git-tracked content) unless marked otherwise. I did not run `lake build`. I did run `scripts/mutation-manifest.sh --check` (textual, no build) over all manifests, and small Python scripts over file/import graphs.

---

## 1. Map

**Build targets (`lakefile.toml`, 255 lines):**

| Lib | srcDir | Modules | Default? | Notes |
|---|---|---|---|---|
| `LeanNCD` | `.` | root `LeanNCD.lean` (59 explicit imports), 142 of 144 modules reachable | yes | `LeanNCD/` = 144 modules, 38.6k lines |
| `Tests` | `test/` | 220 explicit `globs` entries, 67.1k lines, 5 CSV fixtures | yes | by far the biggest default cost |
| `JaxExperiment` | `experiments/jax_bridge` | 4 (`EvalPlanCodegen` 3,099 lines + 3 `Scan*Test`) | no | the Lean JAX emitter |
| `SemanticCoreSpike` | `.` | 1 | no (but see F6) | `LeanNCD/Semantics/TensorLogicSemanticCoreSpike.lean` |
| `IndexedExecutionExperiment` | `experiments/indexed_execution` | 137 of 139 files, 28.1k lines | no | no importers anywhere |

`defaultTargets = ["LeanNCD", "Tests"]`.

**Outside every lib:**
- 10 Lean driver scripts in `experiments/jax_bridge/` (`EvalPlan*Smoke.lean`, `EvalPlanAffineCorpus`, `ScalingProbe`, `BridgeSmoke`; 11.6k lines in total with the other 4 `.lean` files). Eight of them are run (not just built) by `experiments/jax_bridge/check-lean-drivers.sh`. `BridgeSmoke` and `ScalingProbe` are in nothing.
- 2 `#check` scripts in `experiments/indexed_execution/` (`IndexedRankedWitnessAudit`, `...Stage2Audit`), run by hand via `lean-file.sh`.
- `spikes/`: 7 `.lean` + 6 `.output.txt` tracked (89 KB). Not in any lib.
- `LeanNCD/Eval/Plan/Executable.lean` (1,069 lines) is in `LeanNCD/` but is not reachable from the root. It is built only because `test/Eval/Plan/ExecutableTest.lean` imports it.

**Tracked sizes:** `test/` 3.54 MB (225 files), `experiments/` 2.67 MB (184), `docs/` 1.56 MB (45; `docs/superpowers/` = 1.48 MB, 37 plans + 4 briefs + 3 specs), `scripts/` 82 KB (9). `spikes/` is 112 KB tracked but about 30 MB on disk in the main checkout (untracked; see F10).

**Scripts:** `lake-build.sh` and `lean-file.sh` (permission-friendly wrappers); `mutate-and-build.sh` -> `mutation-cycle.sh` -> `mutation-manifest.sh` (JSON-driven; `--check` validates schema, files and "old string occurs exactly once", no build); `mutation-impact.py` (advisory selector); `buffer-fixture-probes.py`; two self-tests. There is no CI (no `.github`, the root `Makefile` has no Lean rule).

**Test mechanisms (counts over `test/`):** `#guard` 3,801; `run_cmd` 766; `#eval` 540; `theorem` 402; `#print axioms` 301; `example` 157; LSpec `#lspec` in 15 files (the Portfolio suite only). Tests "run" by elaboration: a failing `#guard`/`run_cmd` fails `lake build`.

---

## 2. What is wrong (or costly)

### F1. Test tree mirrors the directory names, not the pipeline stages; inside the big directories it accreted by slice [verified]
- Top level mirrors `LeanNCD/` (`Acset Algebra Base Bridge Core DSL Eval Exec Grothendieck Instances Mixins Props Seam Semantics`). Module-level mirroring is weak: only **46 of 143** source modules have a same-named `XTest`; 97 have none (68 of them in `Semantics`, 17 in `Eval`, 9 in `DSL`); 60 source modules are imported directly by no test.
- File creation by month (git `--diff-filter=A`): 52 (Jun), 32 (Jul), 24 (Aug), 11 (Sep), **98 (Oct)**, 3 (Nov), 4 (Dec). Oct 2026 is the "Wave C / B5 / S3 / F32" burst. 159 of 220 test files have not been touched since before 2026-10-30.
- 84 of 220 test files carry a process code (Task N / Wave X / Slice / Stage N / Milestone / Spike N / S3b / B5 / F32) in their first 40 lines. Examples: `Eval/Plan/CheckedPrivacyTest` ("Wave C C2"), `Eval/Plan/ScanContractTest` ("Wave F capability classification (F0)"), `Eval/Portfolio/ScatterNonlinRejectTest` ("Spike-3 Stage 0"), `Acset/FixtureTest` ("Task 5"). A newcomer cannot map these to a pipeline stage.
- `test/Eval/Plan/` has **43 files / 30.6k lines** for 20 source modules. `test/Semantics/` is flat (83 files / 18.7k lines, 48 named `Source*`) while `LeanNCD/Semantics/` has `Source/` and `Plan/` subtrees, so the mirror breaks exactly where the code is largest.
- **Scan tests are spread over 13 scan-named files (12.4k lines) plus about 18 other files with >= 20 "scan" mentions.** Biggest: `Eval/Plan/ScanTest` 3,319, `Eval/Plan/ScanCompileTest` 3,289, `Eval/ScanTest` 1,763, `Semantics/PlanScanHistoryTest` 1,371, `Eval/PropertyOracle/ScanUnroll` 1,340. There are two modules called `ScanTest` (`Eval.ScanTest` is the old Float evaluator, `Eval.Plan.ScanTest` is the plan IR). Each layer re-tests "the scan fixtures" (differential by design), but there is no single list saying which scan contract is pinned where. This is exactly the tangle the owner suspects, seen from the test side.
- 13 test files are >= 1,000 lines, 29 are >= 500. Elaboration is serialized per file, so these are the incremental-build and review hot spots.

What is organized well: `Eval/Portfolio/*` (18 files, 2.1k lines) mirrors `docs/test_portfolio.md` sections 2-15 one-to-one with a shared `Harness`; `Semantics/Source*` uses `*Fixtures` modules (6) shared by 7-10 test files each; `AxiomAudit` is namespace-driven. These are the models to copy.

### F2. Hand-maintained 220-entry glob list; no mechanism notices a test that stopped being built [verified]
`lakefile.toml:20-170` lists every test module. I checked: today the list equals the on-disk set exactly (220 = 220, no dupes, no orphans), so the invariant holds, but only by diligence. A new test file not added to the list silently never runs. The same holds for `IndexedExecutionExperiment` (137 listed vs 139 files; the 2 missing are the intentional `#check` audit scripts, but nothing records that intent) and the 10 JAX drivers.

### F3. "Default build" means different things in different docs; labels in the lakefile are stale [verified]
- `lakefile.toml` comment above `JaxExperiment` says it "Builds ONLY the reusable code generator `EvalPlanCodegen`" but globs now also contain three `Scan*Test` modules (the emission contract tests).
- The comment above `Tests` says "LSpec to be adopted at Milestone D/E"; 15 test files already use LSpec.
- `SemanticCoreSpike` is labeled "Non-default ... not imported by LeanNCD". It *is* built by the default build, because `test/Semantics/ContractTest.lean:4` imports it. The separate target is therefore redundant. (`LeanNCD/Semantics/AGENTS.md:245` says it is "checked indirectly", so the docs disagree with each other.)
- `Executable.lean` is production code (consumed by `EvalPlanCodegen`, the JAX emitter) living outside the `LeanNCD` root. `import LeanNCD` does not give it to a downstream user, but `lake build` builds it through a test. `Eval/Plan/AGENTS.md:11` documents this; the lakefile does not.
- Naming: the directory is `experiments/jax_bridge` and the lib `JaxExperiment`, but it contains the only Lean-to-Python emitter, with >100 landed fixture/mutant slices. The brief calls it production. "Experiment" understates its role, and a green default `lake build` says **nothing** about emission correctness: `EvalPlanCodegen` and its 3 tests are non-default, and the 8 fixture drivers (e.g. `EvalPlanNonlinSmoke` 4,795 lines, `EvalPlanMaxPlusSmoke` 932) are not even libs.
- Experiments import from `Tests` (`IndexedExecution*` imports `Semantics.AxiomAudit` 21 times and two test modules; `EvalPlanNonlinSmoke` imports `Eval.Plan.ScanCompileTest`). The "production -> test -> experiment" layering is real but undeclared; `check-lean-drivers.sh` has to know to build `Tests` first.

### F4. Duplicated test scaffolding [verified]
Method: single-line `def`/`abbrev` with identical normalized bodies in >= 3 test files.
- `tensorOf (shape) (xs) : DenseTensor := ⟨shape, xs.toArray⟩` is identical in **7** files (`Eval/{AffineShapeSolver,WaveBRegression,Scan,Contract,Scatter,EvalExamples}Test`, `DSL/MaxReduceTest`), plus `tl` with the same body in 3 more.
- `ax (nm) (u) : AxisSpec := { name := nm, uid := u, kind := .real }` identical in **8** files; `def a/b/k : AxisSpec` with the same literals in 6 files each; 13 files define some `ax|axis|mkAx` variant.
- Same-name, same-shape-but-different-type helpers (the closest thing to an un-abstracted pattern): `isOk`/`errOf` (`Except E X -> Bool/Option E`) in 5 `Eval/Plan/*CheckTest/EvalPlanTest/GraphCheckTest/CompileTest` files; `run32` in 5; `idRead` in 4; `agree` in 4; `snap` (SourceSnapshot builder) in **6 Semantics files with 3 different signatures** (`kExtent` present or absent, `stmts` vs `stmt`).
- Overall: 12 distinct one-line helpers account for 54 copies. That is small in line terms (the real cost is drift: 3 `snap` signatures, 2 spellings of `pinf/negInf`). The shared-helper pattern already exists locally (`Eval.ExplicitF64` imported by 19 tests, `Eval.Portfolio.Harness` by 18, `Semantics.Source*Fixtures` by 7-10 each) but not at the `test/` root, so unrelated subtrees re-invent it.

### F5. Axiom/sorry checking is duplicated, partially redundant, and the `sorry` ledger is unchecked [verified]
- `test/Semantics/AxiomAudit.lean` (`#audit_axioms LeanNCD.Semantics`) already fails the build on any `sorry`/`native_decide`/new axiom under the whole namespace. Yet **622** `#print axioms` lines remain in `LeanNCD/Semantics` and `test/Semantics` (e.g. 34 in `Plan/ScanHistory/Coverage`, 31 in `.../Prefix`, 89 in `PlanScanHistoryTest`). `#print axioms` only prints; it cannot fail a build. All 622 are redundant with the audit and add output noise.
- Outside `Semantics` there are 33 `#print axioms`, also print-only. No audit covers `Base/Eval/DSL` (where "sorry-free" claims live: `LeanNCD.lean` header, `SORRY_INVENTORY.md`).
- `SORRY_INVENTORY.md` (484 lines): last touched 2026-11-24. Its structure is "Milestone A ... I" history; its own header says the "complete census is Spike 7's job". Milestones D, E1, E2a, F, I ("zero sorries") are evaluator design notes, not a sorry inventory. Actual live `sorry` tokens in `LeanNCD/`, by a code-line grep: `Br` 1, `St` 2, `Instances/StBr` 10 (comments aside). A 484-line markdown file tracks 13 sorries and is verified by nothing.

### F6. Tests embedded in production modules [verified, small]
Six production modules contain `#guard`/`#eval`/`example`: `Semantics/TensorLogicSemanticCoreSpike` (48, a spike module in the production tree), `Bridge/AcsetCodec` (3), `Eval/Plan/Dense` (2), `Eval/Plan/Compile` (1), `DSL/Pipeline/Types` (1), `Base/ColoredPROP` (1). Total 56 lines; 48 of them in the spike. Not a systemic problem. The spike's own placement (`LeanNCD/Semantics/` with a `Spike` suffix, 364 lines, one commit, last 2026-10-06, imported by one test for one lemma `integerCoordinate_eq`) is the notable item. Separately, ~620 `#print axioms` (F5) are in-module "tests".

### F7. Regression fossils: few single-purpose modules, many fossil-flavored headers [verified/suspected]
Strictly single-bug test modules are rare. The candidates:
- `Eval/WaveBRegressionTest` (80 lines, 3 defects from a Wave B audit). It is a real current contract, but its header says "**expected to fail today** ... Task 3 (4a) turns #1 and #2 green; Task 5 (4c) turns #3 green" and the failure messages say "has no free-axis size check today". The file passes, so the header is false. Header-only fix.
- `DSL/TraverseAxesSpike` (443 lines, 36 commits) + `TraverseAxesEquiv` (535 lines): "E1 prototype" permanent equivalence theorems comparing `traverseAxes` instances with `*_ref` hand-written originals. Name says spike; content is a permanent law check (the best-shaped tests in the tree: theorem, not example). Rename, don't delete.
- `Eval/Portfolio/KnownGapTest` (84 lines): documentation, mostly comments ("historical text").
- 35 files mention "regression"; 12 have >= 2 hits. These are inline sections ("Regression: UNMASKED softmax must parse", 4 in `LoweringTest`) rather than whole modules.
- Conclusion: the fossils are **sections inside large themed files and stale headers**, not stand-alone probe modules. A purge by file would delete little. A header/section cleanup (rename "Wave C C2" to the contract it pins) is the lever. I could not classify the ~3,800 `#guard`s individually; tests whose purpose is a historical bug vs a current contract could not be separated mechanically (open question Q2).

### F8. Mutation-testing manifests: tracked but outside `leanncd/`, partly un-rerunnable [verified]
87 JSON manifests (567 KB) live in `../papers/**`, not under `leanncd/`. Run with `mutation-manifest.sh --check` against HEAD: **53 pass, 34 fail**. 19 fail with "old-string occurs 0 times" (or 2) in a production file (the mutated line has since changed; e.g. `additive_s2a_mutations_post.json` entry 0 on `Semantics/Source/Admission.lean`, `f32d_mutations.json` entry 0, `jax_scan_mutations_post.json` entry 7). 15 fail empty-handed because they are the Python-side schema (`*_python.json`, validated by `experiments/jax_bridge/mutation_python_manifest.py`, not by this script). Many `expect` strings pin line numbers (`"ExecutableTest.lean:2241:0: Expression"`), so any edit to a test file above them invalidates the entry. The tooling is sound and self-tested (`mutation-manifest-selftest.sh`, 489 lines; `mutation-impact.py`), but nothing distinguishes a *live* manifest (one a future slice is expected to re-run) from an *evidence record* (frozen history), and there is no gate over them. Surveyed only; I did not evaluate the mutation designs themselves.

### F9. `docs/test_portfolio.md` (838 lines) is part catalog (live), part stale design notes [verified]
- Sections 2-15 (catalog) back the Portfolio tests and look current. Section 18 "What needs fixing" says some tests "deliberately pin wrong evaluator output as regression alarms ... treat them as failing tests in disguise", then states "No soundness bugs are currently open". The framing paragraph is dead.
- **Section 19 (about 160 lines, 757-838)** "Design notes: deferred fixes (not yet implemented)". 19.2 ("General semiring notation: min-plus") has a one-line "Status (S3b-i): landed differently" banner, but the next ~55 lines still describe the unbuilt `agg(min,+)` proposal and its "proof-burden verdict", which cites `AggOp` and `spikes/BrNF.lean`. Candidate: delete 19.2 body, keep banner; move 19.1 (KG-gather) to a design-notes file.
- Section 1 says "~13 end-to-end examples" and "~130 entries"; section 17 "Follow-ups" is about error-constructor plumbing done long ago. Update or drop.

### F10. `spikes/`: tracked part is fine, untracked part is 30 MB of dead scratch [verified]
On disk in the main checkout (not tracked, gitignored by `spikes/*`): **97 entries, 30 MB**: 66 `.lean` (1.1 MB of `F32D*`, `_scratch_*`, `Spike*`, `T1/T2/T3*`, `f32d_*`), 18 `mut_*.log`, and four oleans dirs `f32d_rv_olean` 17 MB, `f32d_olean` 5.7 MB, `f32d_mut_olean` 4.6 MB, `f32d_rc_olean` 1.7 MB. File timestamps are 2026-09-25 (the F32-D slice); the F32-D work landed in Oct. Tracked: `BrNF.lean` (248 lines, last commit 2026-07-10, no importer, "parked", conclusion already folded into `Base/Br.lean:300-303`) and 6 Axis probes + 6 outputs (last commit 2026-09-07..10-22). The probes are the `[snippet]` evidence of `papers/pre_scatter_backend_audit.md`, and `AGENTS.md:408` states they "can rot silently". Only `AxisABoundaryProbe.lean` imports production (`Eval.Plan.Executable`).

### F11. Root `AGENTS.md` opens with a 130-line changelog under the wrong heading [verified]
Lines 3-134 of 413 (32%) are narrative about the `IndexedExecutionExperiment` (types, import hints, record links) placed under "## Doing slice work here: two skills"; the actual two-skills table is at 138-145. This is the first thing a newcomer reads, and it is about the least production-relevant subtree.

---

## 3. Category-theoretic / functional restructuring

Honest verdict: **little of the categorical vocabulary pays off in the test/build layer; the useful framing is "test = a law, over a generator, at one pipeline arrow".** Concretely:

1. **Tests as arrows' laws, not slices' memories.** The pipeline is a chain of maps *surface -> AST -> checked -> scheduled -> plan -> {Dense, Dense32, JAX text}* with a parallel semantics tower. Each test should be filed under the arrow it pins:
   - *syntactic* (parse/elab): `DSL/Parse*`, `SyntaxTest`
   - *per-phase contracts* (`DSL/Pipeline/*Test`)
   - *plan compile/check/privacy* (`Eval/Plan/*CompileTest/*CheckTest`)
   - *interpreter agreement* (the "naturality squares": Dense vs Dense32 vs reference, Plan vs Source oracle)
   - *emission* (`Scan*EmitTest`, drivers)
   The existing `Differential*`, `Duality`, `PropertyOracle*` are already law checks (commuting squares and a negation involution); they are the right shape. The per-slice `Scan*`/`B5*`/`Kernel*Dense*` are example tables for those squares. This is a classification rule, not new Lean abstraction.
2. **Fixture = free object; test = its image under a functor.** The same `tlprog!` fixture is pushed through `Eval.eval`, `Plan.Dense`, `Plan.Dense32`, `Source.Oracle`, and `EvalPlanCodegen` (661 `tlprog!` blocks in `test/Eval`, 320 in `jax_bridge`). The concrete code this would delete: the per-file re-declaration of fixtures and `isOk/errOf/run32/agree/snap` (F4). Mechanism: a shared `test/Common/Fixtures.lean` of named `TLProgram`s with metadata (expected sort, expected refusal, scan role) and a thin per-interpreter runner, so a new fixture automatically joins every square. This is the one reuse I recommend with confidence; it is a data table plus a combinator, not a type-class tower. It is the only place a "fibration over programs" intuition applies, and I would not name it as such in code.
3. **Would NOT pay:** modelling the test tree as a category, a "Test monad" or Writer for diagnostics, or an indexed-family encoding of fixtures. Fixtures are `Except`-valued checks; `Except` and `#guard` already do the job, and heavier machinery would hurt elaboration time (the real constraint: 3,801 `#guard`s are kernel/`decide` evaluations).
4. **Build coverage is a total function from files to {lib, driver, audit-script, archived}.** Today it is partial. Making it total (F2) is the "parse, don't validate" move for the build graph: one table (`lakefile` globs + a small allowlist) that a script proves exhaustive.

---

## 4. Concrete improvements

### P1: make "nothing silently stopped being built" mechanical (S, low risk)
Acceptance: `scripts/check-build-coverage.py` exits non-zero if any `*.lean` under `LeanNCD/`, `test/`, `experiments/`, `spikes/` is none of: (a) matched by a lib `globs`/`roots`, (b) transitively imported from a lib module, (c) listed with a reason in `scripts/build-coverage.allow`. Current classes the script must emit with 0 unexplained: 10 JAX drivers (8 gated by `check-lean-drivers.sh`; `BridgeSmoke`, `ScalingProbe` explicitly allow-listed), 2 `#check` audits, 7 spikes, `Executable.lean` (class b via `ExecutableTest`). The core of it is 40 lines of `tomllib` + a regex over `^import`; I used exactly that to verify 220 = 220 above. Also print which libs are default. Run it from `lake-build.sh --check` or a git pre-commit hook.
Second part (optional, S): replace the 220-entry `Tests.globs` with directory wildcards (`"Base.+", "Acset.+", "DSL.+", "Eval.+", "Semantics.+", ...`, about 14 entries; Lake's `.+` glob is `andSubmodules`) so a new test file is picked up automatically. [suspected: confirm that a root-less `Eval.+` is accepted by the pinned Lake; fall back to keeping the explicit list + the script.] Since all 220 files are already globbed, the set is identical; the cost is that a scratch file in `test/` would be built (and fail loud), which is desirable.

### P1: single "full gate" command and consistent labels (S, low risk)
`scripts/full-build.sh` = `lake build LeanNCD Tests JaxExperiment IndexedExecutionExperiment` + `check-lean-drivers.sh` + the two audit scripts + `check-build-coverage.py`. Today no one command covers what the memory notes call "landed". Fix the lakefile comments (F3), drop the redundant `SemanticCoreSpike` lib or move the spike module out of `LeanNCD/Semantics/` (see P3), and have `AGENTS.md` state the default-vs-gate split once.

### P1: pick the correct names for the JAX emitter (S, low-medium risk: touches docs/scripts/manifests)
Rename lib `JaxExperiment` -> `JaxEmit` and (later) `experiments/jax_bridge` -> `emit/jax`. Blast radius: manifests reference `JaxExperiment` as a `targets` entry and `experiments/jax_bridge/...` as `file` (I did not count how many of the 87), plus shell runners and docs. A Lake lib cannot be aliased, so the old target name breaks everywhere at once. So: change the labels in docs/comments now; do the actual rename together with the P2 manifest freeze.

### P2: triage mutation manifests into `live/` and `history/` with a gate (M, low risk)
Move frozen evidence (the 34 that already fail `--check`, plus anything for a closed slice) to `papers/**/history/` (an existing convention: `categorical_operational_associativity_artifacts/history/`). Keep manifests for still-evolving machinery (scan, state scatter, CTC) as `live`, with a script `mutation-manifest.sh --check-all` that runs `--check` over `live/` and fails if any entry went stale. Replace line-number `expect` strings by message-text anchors where possible. Acceptance: `--check` over `live/` = 0 failures; history excluded by path.

### P2: shared test scaffolding at `test/Common/` (M, low risk)
Create `Common/Tensors.lean` (`tensorOf`, `pinf/negInf`), `Common/Axes.lean` (`ax`, the standard `a b k j`), `Common/Except.lean` (`isOk/errOf/expectOk` generic over the error type, which also unifies the 5 `isOk/errOf` pairs), `Common/Snap.lean` (one `snap` with optional `kExtent`). Mechanical edit, one file at a time, `lake build` per subtree. Acceptance: identical single-line defs repeated >= 3x: 12 -> 0; `snap` signatures: 3 -> 1; `tensorOf`: 7 copies -> 1. Risk: names are `private`, so imports are the only coupling. Do it only as touched (Rule 3/14); do not sweep.

### P2: collapse the redundant axiom prints (S, low risk)
Delete or convert the 622 `#print axioms` in `Semantics` and `test/Semantics` (they cannot fail; `#audit_axioms LeanNCD.Semantics` already does). Extend `#audit_axioms` to `LeanNCD.{Base,Eval,DSL,Bridge,Acset}` with an explicit `allowedSorry := [names...]` list so that `SORRY_INVENTORY.md` becomes a checked ledger of 13 entries. Acceptance: `grep -c '#print axioms'` over Semantics = 0; adding a `sorry` anywhere in `LeanNCD` fails the build unless allow-listed. Risk: build output changes (fewer lines); no semantic effect. Mutation check: add a throwaway `sorry` and confirm failure (once).

### P2: split the scan tests by contract, not by layer file (L, medium risk; do last)
Goal: for each scan contract (alignment, causality/guard, mask propagation, state scatter, empty base, semirings, CTC) one table of fixtures (see item 2 in section 3) run through the squares. Start by writing the index (a `docs/test_scan_matrix.md` listing contract -> files/lines) from the 13+18 files before moving any code; the matrix itself will show the duplicates. Do not do this until the scan refactor (other sections) has an agreed shape, because moving tests first would invalidate manifests that pin lines.

### P3: proposed layout (target state; reach incrementally)
Keep module names stable (see "leave alone"); express the layering through *libs and docs*, not renames:

```
test/
  Common/            tensorOf, ax, isOk/errOf, snap, fixtures tables         (new, shared)
  Base/ Core/ Algebra/ Seam/ Mixins/ Grothendieck/ Props/ Instances/ Exec/   (track 1: unchanged)
  DSL/               Parse*, Syntax, Ast, + Pipeline/ (one file per phase)    (stage: front end)
  Eval/              Tensor/Shape/Gather/Contract/Nonlin/Scatter/Scan          (legacy Float interpreter)
  Eval/Plan/         compile+check+privacy  |  Dense/Dense32  |  Differential/Duality/PropertyOracle   (stage: plan IR; split into 3 sub-libs)
  Eval/Portfolio/    unchanged (catalog; model for the rest)
  Semantics/         Source*/Plan*/Oracle* (add subdirs Source/ Plan/ later)   (formal tower)
  Audit/             AxiomAudit + sorry allowlist                              (cross-cutting)
  Emit/              ScanAffineEmitTest, ScanIversonRefusalTest, ScanEmptyBaseTest (from jax_bridge, default)
experiments/
  indexed_execution/ frozen research, 1 lib, build in full gate only
  jax_bridge/        drivers + runners (move Codegen out, see P1 rename)
```
Libs: `Tests` split into `TestsCore` (Base..Exec + DSL + Eval legacy; fast), `TestsPlan` (Eval/Plan, the 30k-line one), `TestsSemantics`, `TestsEmit`; `defaultTargets` remains the union so `lake build` is unchanged, but a developer can build one stage. Acceptance: a change to `LeanNCD/DSL/**` rebuilds only `TestsCore` + `TestsPlan` + `TestsEmit` dependents, measurable by `lake build TestsSemantics` being a no-op.

### Migration approach (incremental, each step independently landable)
1. P1 coverage script + allowlist (no layout change). Land first; it makes every later step safe.
2. Fix lakefile comments, add `full-build.sh`, remove the `SemanticCoreSpike` lib or move the module.
3. Header cleanup of the 84 process-coded headers as files are touched (no moves).
4. `test/Common/` extraction, one subtree per commit; the coverage script and `lake build` are the gate.
5. Axiom-print collapse (can run in parallel with 4).
6. Split `Tests` into sub-libs *only after* step 1 exists (the script guarantees the union stays complete); then optionally rename directories together with a manifest freeze (P2 triage), never before.
7. Scan test matrix and consolidation, coordinated with the scan refactor.

### Archive / remove candidates (evidence)

| Path | Size | Tracked? | Staleness evidence | Proposal |
|---|---|---|---|---|
| `spikes/` untracked: `f32d_*_olean/` (4 dirs) | 29 MB | no | 2026-09-25 timestamps; F32-D landed Oct | delete (no value; regenerable) |
| `spikes/` untracked: 66 `.lean`, 18 `mut_*.log`, `_scratch_*` | ~1.2 MB | no | same | delete after eyeballing nothing is unique |
| `spikes/BrNF.lean` | 248 lines | yes | last commit 2026-07-10; no importers; conclusion in `Base/Br.lean:300-303`; `SORRY_INVENTORY.md` points to it | archive to a branch or tag; update references in `docs/test_portfolio.md:819,825`, `AGENTS.md:373,401,408` |
| `spikes/Axis*Probe.lean` + `.output.txt` | 12 files, ~80 KB | yes | last commit 2026-09-07..10-22; evidence for a superseded audit ("its scatter boundary is superseded", `AGENTS.md:374`) | keep as evidence or archive; at least put in the coverage allowlist; no build gate today |
| `experiments/indexed_execution/` | 139 files, 28.1k lines, 1.5 MB | yes | all commits within 2026-11-05..11-14; no importer in `LeanNCD/` or `test/` | freeze as research (one lib; full gate only); move the 130-line narrative out of root `AGENTS.md` (F11) |
| `docs/superpowers/plans` (37) + briefs/specs | 1.48 MB | yes | plans from 2026-06-26..12-07; each is a closed slice (per memory: landed) | move to `docs/archive/` or git tag; keep the index of "live" plans in `slice-plan` skill |
| `experiments/jax_bridge/EvalPlanNonlinSmoke.lean` + `evalplan_nonlin_smoke.py` | 247 KB + 483 KB | yes | active (commits 2026-12-14) | leave (fixture tables; see F4/item 2 for deduplication); Python side out of scope |
| `LeanNCD/Semantics/TensorLogicSemanticCoreSpike.lean` | 364 lines | yes | single commit, 2026-10-06 | keep (used by `ContractTest`), rename to `...SemanticCore` and drop the `Spike` target |
| `SORRY_INVENTORY.md` | 36 KB | yes | last 2026-11-24, Milestone narrative | rewrite as generated ledger (P2) |
| `realize.md` | 28 KB | yes | last commit 2026-09-13; referenced by 2 Lean docstrings | keep; check whether `Bridge/Realize` is still described accurately (other section) |
| 87 mutation JSON in `../papers/` | 567 KB | yes | 34 already fail `--check` | triage live/history (P2) |

---

## "Leave alone / do not change"
- **`AxiomAudit` namespace-driven design**: it removes the sync problem entirely; extend it, don't replace it.
- **`Semantics/*Fixtures` modules and the `Source*Test` fan-out**: the partition is for elaboration time (each file is a separate elaboration unit). Merging files would raise per-file time and block incremental rebuilds. Same for the 13 >= 1,000-line files: splitting them is a build-time win only if their `private` helpers get shared first (P2 scaffolding).
- **Differential/duality/property-oracle tests**: law checks at pipeline arrows; keep.
- **Duplicate fixtures across layers (Eval vs Plan vs Source vs JAX)**: the redundancy is the test. Deduplicate *declarations* (item 2), never the *coverage*.
- **Mutation tooling (`mutation-cycle.sh`, `mutation-manifest.sh`, selftests)**: heavily validated; only the corpus of manifests needs triage.
- **Test module names (top-level `Eval.*`, `Semantics.*`)**: they do not collide with `LeanNCD.*`, but 87 manifests, 20+ plan docs and `experiments/` import them by name. Renames carry a high blast radius for low gain; use libs/docs for structure.
- **`lake-build.sh` / `lean-file.sh` wrappers**: exist for permission-rule reasons (documented in `AGENTS.md`).
- **The 6 tracked Axis probes**: they are evidence with captured outputs; leave unless the audit paper is archived.

---

## 5. Docs drift

| File | Statement | Action |
|---|---|---|
| `AGENTS.md:3-134` | 130 lines about `IndexedExecutionExperiment` under "Doing slice work here: two skills" | move to `experiments/indexed_execution/AGENTS.md` (or `README`); keep a 3-line pointer |
| `lakefile.toml` (above `JaxExperiment`) | "Builds ONLY ... `EvalPlanCodegen`" (4 globs now, 3 are tests); "Deliberately absent from `defaultTargets`" | update; add a note that emission is gated by the full gate, not the default build |
| `lakefile.toml` (above `Tests`) | "LSpec to be adopted at Milestone D/E" | delete (15 files use it) |
| `lakefile.toml` (above `SemanticCoreSpike`) | "Non-default ... not imported by LeanNCD" | built by default via `Tests`; drop target or state this |
| `test/Eval/WaveBRegressionTest.lean:9-10` | "expected to fail today ... Task 3 turns #1 and #2 green" | rewrite header: these are passing contracts |
| `docs/test_portfolio.md` s.1, s.17, s.18, s.19.2 | counts ("~13", "~130"), fixed follow-ups, "failing tests in disguise" framing, unbuilt `agg(⊕,⊗)` proposal with proof-burden verdict citing `spikes/BrNF.lean` | trim; keep the catalog (2-15) |
| `SORRY_INVENTORY.md` (whole) | "Spike 7's job" census is not done; mixes inventory with Milestone D-I evaluator notes | replace by generated allowlist (P2), archive the rest |
| `AGENTS.md:373,408` | "thirteen tracked files ... `BrNF.lean` for its wiring-combinator technique" | consistent with `spikes/BrNF.lean` header? (it says parked; `AGENTS.md:401` says the bijective-wiring approach is proven inadequate); reword |
| `experiments/jax_bridge/README.md` (92 KB) | "six isolated experiment runners" but lists 6 + logic + max-plus + one check; fixtures counts are inlined | not read in detail; recommend splitting runner index from fixture-count prose |
| `LeanNCD.lean` header | accurately describes tracks; does not mention that `Eval.Plan.Executable` is outside the root | add one line |

---

## 6. Open questions and unverified claims

**Questions for the owner**
1. Is `experiments/indexed_execution` (28k lines, frozen since 2026-11-14) still an active research line or a completed investigation? That determines archive vs keep-in-full-gate.
2. Is the `JaxExperiment` name meant to stay (the emitter is "experimental" by policy), or is JAX emission now production? That determines whether `EvalPlanCodegen` and the 3 `Scan*Test` should be default targets.
3. Should historical mutation manifests remain rerunnable (live) or become frozen records? 34 of 87 already do not validate.
4. Is a CI/pre-merge hook wanted? Today the "green build" gate (Rule 13) is a convention: the full gate needs 5 libs plus `check-lean-drivers.sh`, and no tool runs them together.

**Not verified / not done**
- No build or timing measurements. Default build cost is unmeasured; I only used `.lake` olean sizes as a proxy (test oleans `Eval` 58 MB, `Semantics` 91 MB, `DSL` 12 MB vs `LeanNCD` 125 MB) which suggests the test tree is about as costly as the production tree.
- Lake `Foo.+` wildcard semantics for a root-less directory: [suspected], to be confirmed against the pinned toolchain before replacing the explicit glob list.
- I did not read test bodies in depth; "fossil vs current contract" was judged from headers, names and the 35 "regression" mentions. I did not read the 18 non-scan-named files with heavy scan content, or `experiments/jax_bridge/README.md` beyond its head.
- Mutation manifest results (53/34) come from `--check` at HEAD only; entries that fail on a *different* code path (e.g. 2 occurrences) were not individually triaged.
- The ~30 MB `spikes/` figure and the 97-entry count are from the main checkout (`/Users/williammacready/code/python/pyncd/leanncd/spikes`), not this worktree, which tracks only 13 files.
- Per-test-file "last touched" dates are from `git log -1` per file (merge commits may shift dates); creation months are from `--diff-filter=A` and may count files that were later renamed.
