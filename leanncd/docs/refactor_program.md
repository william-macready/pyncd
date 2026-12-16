# leanncd refactor program

Status: **decisions D8, D13, D6, D7, D1, D4, D2 taken 2026-12-14; D3 and D5 set to their defaults on A0 evidence; Stage A0 complete (probe table: assessment section 9); Stage A1 done (baseline recorded in the A1 row); Stages A1, A2, A3 and A4 done (Stage A complete); Stage B is under way (B1 and B3 done 2026-12-16). The ownership-fence spike (2026-12-16) revised C1 and added A5 (guardrails; the lint is done, the fence tests ride with C1); see [`fence_spike_findings.md`](fence_spike_findings.md).** Remaining decisions (D9-D12) are taken when Stage E is next.

This is the ordered work program that follows from [`lean_architecture_assessment.md`](lean_architecture_assessment.md) (the *assessment*). It says
what is done in what order, why that order, what gates every step, and which stages need which decision. It is a roadmap, not a plan: each stage gets
its own plan (or goes down the Direct path) **only when the previous stage has landed** (root `CLAUDE.md` Rule 13). Finding IDs like `[04 P1-b]` point
into the appendices under [`architecture_review/`](architecture_review/); wave numbers match assessment section 7.

## 1. Is the first step to scope the P1 refactors?

No. The P1 refactors are Waves 1-2, and three things have to come before scoping them:

1. **A safety net (Stage A).** The assessment's behaviour-preserving steps are only safe if "unchanged" can be checked mechanically. Today
   it cannot: no byte-identity capture of plans/errors/JAX outputs exists, there is no single full-build command, 34 of 87 mutation manifests already fail
   `--check`, and 24 manifest entries on the scan code and 48 on the JAX generator anchor on exact source text. Without the net, every refactor stage
   either re-derives its own safety check or ships on trust.
2. **Owner decisions (D8, D13 taken) and a batch of cheap probes.** D8 (which manifests stay live) decides the per-stage cost of every later step; D13 (a
   full-gate hook) decides whether the net is enforced. Probes P-2..P-12 turn the review's unverified claims into facts before any stage relies on them.
3. **Scoping each stage just in time.** P1 items are many, small and mostly independent; scoping all of them now would produce a plan that is stale by
   Stage C. Each stage below is scoped when it is next in line.

So the first step is **Stage A0: run the probes**, then Stage A (D8/D13 are decided). P1 scoping begins at Stage B.

## 2. Ground rules for every stage

- **One stage = one worktree = one branch = one merge to local `main`.** Never push (Rule 13). Merge only with full `lake build` green and a whole-branch review clean or adjudicated.
- **Process weight is chosen up front** (`slice-plan` section 0): *Direct* = localized, ~6 items or fewer, no new soundness surface (one test-first implementer, hand-mutation check, one review). *Full* = plan document,
  per-task patches, review. The stage table marks the default.
- **Behaviour-preserving stages must show an empty golden diff** (Stage A2) plus full build green. A stage that changes behaviour deliberately (marked ⚑) says so in its plan, adds a pinning fixture first, and is never mixed with a pure refactor.
- **Scope gate (Rule 14).** Side issues found mid-stage are parked in the register in section 7 with a one-line cost, not started.
- **Documentation travels with the code.** Each stage's commit updates the AGENTS node(s) it touches and removes the matching entry from the assessment's drift tables; history goes to the `papers/` record, not into AGENTS.
- **Build discipline.** Targeted builds while iterating, the full gate once per stage boundary (owner feedback: minimise build time; one mutation-manifest entry per mutant, full suites once per task boundary).
- **Mutation manifests.** Anchors on moved or rewritten text break. Under D8 (triage) scan, state-scatter, CTC and JAX manifests are live; every stage that touches their anchors ends with a re-anchor pass and `mutation-manifest.sh --check` on the live set.
- **Do not change what section 10 of the assessment lists** (looks redundant, is not).

## 3. Owner decisions

### Taken (2026-12-14)

| # | Decision | Consequence for the program |
|---|---|---|
| D8 | **Triage** the 87 mutation manifests: scan, state-scatter, CTC and JAX stay *live* (re-anchored each stage, gated by `--check`); the rest move to `history/` and are not gated | A3 does the sort and edits `mutation-impact.py:161`, `buffer-fixture-probes.py:177` and `.claude/skills/slice-plan/*` |
| D13 | **Local hook** with two modes: fast on merge to `main` (build-coverage check + default targets), full (`full-build.sh`, all four targets) run at each stage boundary | A1 writes the script; the hook is installed after A1 is green on main |
| D6 | JAX emission is **production, gated but not in the default build**: rename `JaxExperiment` (e.g. `JaxEmit`), keep out of `defaultTargets`, include in the full gate | B7 renames; the directory move rides with B7 or later; update paths cited in docs/scripts/comments |
| D7 | `experiments/indexed_execution` is **frozen**: kept, built only in the full gate, own AGENTS node (done) | P-10 (does it build?) in A0; if not, ask before fixing or archiving; its two `IndexedRankedWitness*Audit` modules outside the globs remain an owner question |
| D1 | `route` → `Br` → `Bridge` → ACSet/CSV is **historical**: quarantine into a nondefault library, keep `compile_wellFormed`, stop describing `realize` as the semantics | B6 does the quarantine (the full gate must still build it); the Stage E `route`/`ThreadedComposed` items are dropped unless a consumer appears |
| D4 | **Remove** `recurMorphism`/`scanPre` (125 mentions) | B8 deletes them after a grep shows no test or fixture relies on them; if one does, stop and ask. `Ast` then stops importing `Target` |

| D2 | The semantics tower is a **spec and differential oracle, frozen at the einsum fragment** (not translation validation, not a verified compiler). Revisit translation validation after Stage D2 splits `compileScan` | B5 goes ahead as written (harness out of the library, Spike retired); D9 stays a small proof cleanup (prove Theorem 31.3 once, merge `admitAffineWrite`); no Stage E item depends on a validator |

### Set to their defaults on A0 evidence (2026-12-14; reverse if you disagree)

| # | Decision | Evidence | Consequence |
|---|---|---|---|
| D5 | Reference values stay independent of the plan; no shared refusal family now | P-1: plan = reference on all 47 admitted fixtures; every non-causal program is refused by the plan; no divergence to unify | C3 proceeds without sharing; the reference still *accepts* non-causal programs, which is acceptable because it is only run on plan-admitted programs; the A4 snapshot/order law test guards this |
| D3 | **Checks, errors and the orphan constructor DELETED in B1 (2026-12-16); the `AxisSpec.kind` field is parked.** `AxisKind` is not semantic: delete the two checks and the kind metadata when the front end is next touched | P-2: declared kind never reaches the slot the checks read; plans byte-identical | Stage C or E item (delete `AxisSpec.kind` readers at `Structural.lean:968,970`, the orphan `Adapter.lean:44` constructor); touching `AxisSpec` DecidableEq shifts equality, so it needs the golden check |

### Still open (taken when the stage is next)

Stage E only: D9 (producer-less error constructors), D10 (assign + nonlinearity pair; needs a probe), D11 (largely answered by D1), D12 (cross-scan scratch widening).

## 4. Stages

Sizes: S ≈ one dispatch or less, M ≈ one slice, L ≈ several. Findings in brackets are the evidence; read them before scoping the stage.

### Stage A: safety net (Wave 0). Direct path for each item.

| # | Item | Size | Exit criterion |
|---|---|---|---|
| A0 | **DONE 2026-12-14 (results: assessment section 9). P-9 not run (needs an idle machine; prerequisite of D7), P-8 only partly settled (B6).** Probes P-2..P-12 (assessment section 9), read-only; P-1 (snapshot vs in-place, both axis orders) is the one that can change a later stage, run it first. Record results as a table in the assessment | S-M | each probe has a one-line outcome; any that falsifies a review finding strikes that finding; P-1 outcome decides whether a ⚑ behaviour-fix item enters Stage C |
| A1 | **DONE 2026-12-15.** Scripts live in `leanncd/scripts/` (`check-build-coverage.py`, `build-coverage.allow`, `full-build.sh [--fast]`). **Baseline, fresh worktree: all green** (coverage 524 files: 363 named by a lib, 142 imported only, 8 run by `check-lean-drivers.sh`, 11 allow-listed, 0 unexplained; `lake build LeanNCD Tests JaxExperiment IndexedExecutionExperiment` PASS in 2041 s, which includes rebuilding project oleans that came from a donor tree; drivers PASS in 179 s; `IndexedExecutionExperiment` builds, P-10). `--fast` (coverage + default targets) took 17 s warm. The D13 hook is `scripts/git-hooks/pre-merge-commit`, installed by `scripts/install-git-hooks.sh`. Original item: `scripts/check-build-coverage.py` (every `.lean` is in a lib, transitively imported, or allow-listed with a reason) and `scripts/full-build.sh` running `LeanNCD Tests JaxExperiment IndexedExecutionExperiment`, `check-lean-drivers.sh` and the coverage check [09 P1] | S | one command produces a single pass/fail; run once on main and record the baseline (including whether IndexedExecutionExperiment builds, P-10) |
| A2 | **DONE 2026-12-15.** `golden/golden.sh check|capture [--no-drivers]` (README in `golden/`): `GoldenCapture.lean` prints, per program, compile outcome, `RawEvalPlan` repr (binary64, binary32 and default compile), reference and plan values bit-exact, and rendered refusals over 3,897 programs (16 `DifferentialTest` scan fixtures, 7 CTC/reach, 17 `enumScanCases`, 7 `scanScatterPrograms`, 18 A0 **pins** of the known holes, 3,832 `enumPrograms`) plus sha256 of the 10 JAX driver outputs. Baseline `golden/baseline/{hashes.tsv,entries.txt}` (0.9 MB). Check on unchanged tree: empty diff (twice; deterministic); ~4 min warm with drivers, ~1 min without; first capture 16 min cold. Mutation: a one-token change in `Compile.lean` fails the check. Original item: **Golden capture** for byte-identity: `repr` of every `RawScanPlan`, `RawEvalPlan` and error value from `ScanCompileTest`, `ScanTest`, `DifferentialTest` and the JAX manifest fixtures, plus a `sha256` of each of the 8 JAX driver outputs [04 §4] [08 §4] | M | `scripts/golden.sh capture` and `golden.sh check`; check on unchanged main reports an empty diff; a deliberate one-token mutation in `Compile.lean` makes it fail |
| A3 | **DONE 2026-12-15, with two deviations from the wording below.** (1) History is by OMISSION from a registry, not by moving files: `leanncd/scripts/live-manifests.txt` lists the 25 live manifests (17 Lean, 8 Python; scan, f32 scan and JAX), the other 62 are history. Moving files would have broken the citations in 100+ records, plans and patches. `scripts/check-live-manifests.py` gates the live set (a step of `full-build.sh`, 25/25 green) and `mutation-impact.py` reads only it (131/139 Lean and 61/61 Python entries selectable; selftest extended). `buffer-fixture-probes.py:177` needed no change (it reads two history manifests by path). (2) **D8 named state-scatter and CTC manifests as live, but none exist**: those slices (sections 41-45 of the record) were validated by hand mutants only, so nothing of that family is registered; if they should be gated, their mutants have to be written as manifests (parked). Re-anchored 8 stale entries in 4 live manifests (`f32c_mutations_post` Q11/Q12, `jax_nonlin` T1-01/02/08, `jax_scan` L-e3, `jax_scatter` T1-05/06) and re-ran them: all killed, `expect` lines refreshed. 4 Python manifests (`tropical_scatter`, `jax_boolean_reach`, `jax_maxplus`, `jax_scatter`; 9 stale entries after the `_row` runtime refactor) are parked as history: re-anchoring needs the JAX venv (`setup-python.sh`). **Limit:** `--check` and the gate verify anchors, not `expect` line numbers; the other live manifests' `expect` lines are probably drifted too and are refreshed when a stage re-runs them. Original item: Manifest triage into `live/` and `history/`, `--check` gating only `live/`; update the readers (`scripts/mutation-impact.py:161` glob, `scripts/buffer-fixture-probes.py:177` hard-coded paths, `.claude/skills/slice-plan/*`) in the same commit [09 P2] (D8: triage) | S-M | `--check` on `live/` is green; the impact selector still sees every live manifest |
| A4 | **DONE 2026-12-15, with two deviations from the wording.** Law tests in `leanncd/test/Laws/` (`Syntax.lean`: renaming, batch lift, stack/unstack; `LawsTest.lean`: six laws, each a `run_cmd` that throws on a violation OR on vacuity), in the default `Tests` target (lakefile globs). **L1** α-invariance: `compile` commutes with renaming every tensor (77 programs) and values are bit-identical (25). **L2** `desugarStateScatter` idempotent (92) and the identity off its trigger (18); `propagateStepMasks` idempotent (85). **L3** reversing a scan's axis order leaves plan AND reference results bit-identical (13 admitted multi-axis programs: unequal extents, real/max-plus/min-plus/Boolean sorts, three iteration axes, two states, windows on one and both axes). **L4** every non-causal probe program (C1-C4, C6, P3a, P3c) is refused with `stateReadNotCausal` (7). **L5** batch lift commutes with reference evaluation (25). **L6** independent states in one scan evolve as in separate scans (6: real/real, real/max-plus, three sorts with three extents in two declaration orders, iteration axis at different positions, a scatter state beside a plain one). **Deviations:** (1) *snapshot-vs-in-place* is not a separate test: the two semantics differ only on non-causal programs, which the plan refuses, so L4 is what guards it (D5). (2) The *mutation proof* cannot go through `mutation-manifest.sh`: `LawsTest` imports the existing tests for its corpora, so a mutant they also catch stops that module's build before the law runs. `papers/a4_laws_mutations_post.json` (11 mutants: one per law, two more for L2, four for L6, one more for L3; registered live) is run by `scripts/laws-mutants.py`, which rebuilds `LeanNCD` and elaborates `LawsTest.lean` alone. **All 11 killed by their own law.** **Found while writing them:** no law failed on production code (no new behaviour bug); but L3 was first vacuous in practice (the 4 multi-axis programs admitted then could not tell a wrongly-ordered axis), so two unequal-extent diagonal programs were added; a max-plus-only mutant of `desugarStateScatter` (`ws.length ≥ 1`) is NOT a mutant of L2 (the rewrite declines a lone plain writer), so the L2 mutant is the commit keeping its written slots. Thin spots left: none by count (L6 was widened from 2 to 6 and L3 from 6 to 13 the same day, each with extra mutants; the plan's input signature is now declaration-aware so Boolean programs are admitted), but none of L1-L6 exercises a binary32 or Boolean program except through the shared corpora. |
| A5 | **PARTLY DONE 2026-12-16 (item 1); items 2 and the sort-comparison rule wait for C1, item 3 not done.** Types fence a *constructor*, not a *decision* (`fence_spike_findings.md`), so a lint closes the rest. (1) **DONE:** `scripts/check-hygiene.py` + `scripts/hygiene.baseline`, a step of `full-build.sh` (both modes) and a trigger of the pre-merge hook. A RATCHET, not an allow-list: per-file counts may neither rise (new residue) nor fall unrecorded (`--update` locks an improvement in and refuses to raise a count). Rules: process markers in comments (`Task N`, `slice N`, `F3-b`, `S2b`, `B5c`, `docs/superpowers`, TODO/FIXME), `#eval/#guard/run_cmd` in library files, escape hatches (`unseal`, `semireducible`, `unsafe`, `implemented_by`, `extern`). Baseline today: 222 marker hits in 50 files, 23 library checks in 3 files, 0 escape hatches. `--selftest` plants 8 violations and a stale baseline in a scratch tree; a plant in the real tree was also caught. The marker rule is a regex and over-matches (`S0`, `B3` read as slice IDs even in a legitimate comment): a false positive is reworded, not baselined. **Moves:** B1-B8 deletions will lower the counts; each such commit runs `--update`. (2) **Moved to C1:** the sort-constant comparison rule has nothing to guard until `SortAlgebra` has an owner file, and the negative-probe tests (rogue `match`, `⟨…⟩`, `{ s with }`, `Semiring.mk`, naming the private tag, a missing `Ops` case) test a fence that exists only on the spike branch; both land with C1. (3) **Not done:** a page-cache warm-up in `prepare-worktree.sh` is a guess until a cold-vs-warmed first build is measured; parked. | S-M, Direct | the lint passes on main and fails on a planted violation (done: selftest + real-tree plant) |

Stage A ends when `golden.sh check` and `full-build.sh` both run clean on main. Nothing later starts before that.

### Stage B: subtract and relocate (Wave 1). Direct path; behaviour-preserving; golden diff empty.

These are ordered so each removes a coupling the next stage would otherwise carry. B1-B3 are independent and can be done in any order or in one sitting.

| # | Item | Size | Gate / note |
|---|---|---|---|
| B1 | **DONE 2026-12-16 (7eb1d9de; see the result below the table).** Delete dead code: `checkPredicateOutputs` (fix its 5 citations), `linearWeightAmbiguous`, `readPosAxis`, the 4 no-op preflight checks, 4 uncalled nonlinearity wrappers [01 P1-4] [03 P1-5] [05 P2-3]; the `AxisKind` checks `iterAxisNotNat`/`normAxisNotReal` and the metadata they read (D3, probe P-2: dead for surface programs; `AxisSpec` derives `DecidableEq`, so the golden check must cover it); move regression-only `splitStmt/splitScan/splitNonlins` and `LinearProgram` to tests [02 P2-d] | S-M | grep shows zero callers before each deletion; re-anchor pass on touched manifests |
| B2a | **Reworded 2026-12-16 (the original row read as "delete the hand renderers", which would also delete the production ones).** Derive `Repr` on `ShapeError`, `SolveDiagnostic`, `UnsizedAxisSite`, `EvalWarning` (`Eval/Error.lean`), then on `PlanCompileCause`/`PlanCompileFailure`; delete the hand-written `PlanCompileCause → String` copies: **11 counted by the review** (`Semantics/Source/Differential.lean`, `experiments/jax_bridge/EvalPlanCodegen.lean`, 9 test files) **plus a 12th added by A2 in `golden/GoldenCapture.lean`** [03 F7 / P1-1]. The golden copy DEFINES the text hashed in `golden/baseline/`: leave it alone (or switch it to derived `Repr` only as a deliberate, marked ⚑ re-capture), and delete the other 11. **Keep** the production renderers in `Eval/Error.lean` (`ShapeError.render`, `EvalError.render`, ...): they are curated text with guidance, tests pin them byte for byte, and `deriving Repr` does not change `ToString`. | S-M | **Audit first (read-only):** for each of the 11 copies, does its output equal what the derived `Repr` prints? Copies whose text differs change test pins and the golden `plan64/plan32` refusal lines; decide per copy (switch the pin, or keep the copy and park it) before deleting. Acceptance: `grep -rn --include=*.lean -E '\| \.invalidPlan [a-z]* *=>' leanncd` lists only `golden/GoldenCapture.lean` (12 hits today), golden diff empty, no production renderer text changed |
| B2b | `compile := compileToScheduled >=> route` with named prefixes `toResolved` (through `desugarStateScatter`), `toScan` (through `propagateStepMasks`), `compileToScheduled` in `Compile.lean`, reused by tests; one `Except → FreshM` lift [02 P1-a] [01 P1-3] | S | `Agreement.compile_eq_physical_route`'s first conjunct becomes definitional (its proof may need a re-unfold, unverified). 3 of the 4 test copies of the chain omit `desugarStateScatter` (F5): moving them onto the shared prefix CHANGES what those tests exercise, so say so per test and keep each pin green. Acceptance: `rg -c "checkScatterNonlin >=>"` returns 1 (in `Compile.lean`), no test spells the chain, golden diff empty |
| B3 | **DONE 2026-12-16 (see the result below the table).** Accessors declared once: scan/`Decl` accessors, delete `routeWrites/Outputs/Reads` and their 4 drift theorems, move `idxToRow` into `Ast`, drop `Eval/Plan/Compile`'s import of `Lowering` [01 P1-2] [02 P1/b/c] | S-M | Plan build no longer depends on `Lowering` (check import graph) |
| B4 | Delete the unconsumed collector-proof block (`Structural.lean:83-341, 374-568`) and the `Eval.Contract` import [01 P1-1] ⟂ the file's "DO NOT retire" note, so ask the author-of-record via git blame before deleting | S | proof block confirmed unconsumed by `lake build` of every target |
| B5 | Semantics: move the 2,250-line differential harness out of the `LeanNCD` library into the test tree; retire the Spike after inlining its one witness; snapshot builder for Semantics tests [07 P1] | M | `LeanNCD` library no longer imports the harness; `Semantics.AxiomAudit` still green |
| B6 | Quarantine the uninstantiated categorical tower and the `route`/`Bridge`/ACSet path in a nondefault library (D1: historical; the full gate still builds it); drop `import Mathlib` from `Base/SizeExpr` after probe P-8 [06 P1-a] [06 P2-c] | S-M | default build time measured before and after. **Probe result (2026-12-16):** `import Lean` plus four narrow Mathlib imports suffices (`Mathlib.Data.Finset.Defs` in DSL/Elab, `Finset.Insert` in Pipeline/Types, `Finset.Card` in Lowering, `List.GetD` in RouteSpec); library green, 16-module test sample green, golden empty diff, saving about 1.5 s per process. **Gate before merging that change:** full `Tests` build and `golden.sh check` with drivers. |
| B7 | JAX: move the 1,870 test lines and the 7 driver fixtures out of `EvalPlanCodegen.lean`; make `renderScanBlockNodes` private again [08 P1-a] | M | JAX driver `sha256`s identical; the 48 JAX manifest anchors re-anchored |
| B8 | Delete the 622 print-only axiom lines; extend `#audit_axioms` with an allow-listed sorry ledger so `SORRY_INVENTORY.md` becomes a checked artifact [09 P2] [07 P2-7]; remove `recurMorphism`/`scanPre` (D4: remove; grep for dependent tests first) [01 P3] | S-M | audit fails if a new `sorry` appears off the ledger |

**B1 and B3 result (2026-12-16, one worktree, Direct path, done in-session).**
- **B1 (library −284/+43 lines; with tests, docs and the new test module −462/+176).** Deleted after an `rg` caller sweep over `LeanNCD/`, `test/`, `experiments/`, `spikes/`, `golden/`, docs: `checkPredicateOutputs` (its 5 citations now name `checkScheduledDtypes`, the real shared entry via `validateScheduled`), `CompileError.linearWeightAmbiguous`, `readPosAxis`, `reluT`'s four siblings `sigmoidT/tanhT/geluT/leakyReluT`, and the four no-op preflights `checkFactor/checkNonlinTopLevel/checkNonlinScanBlock/checkAggOp`. The review called them uncalled; they were CALLED (8 sites, all `pure ()`), so the call sites went too, and `checkStmt`/`checkScanBlockStmt` lost their now-unused `rhs` binders. D3: `checkStmtAxisKinds`, `iterAxisNotNat`, `normAxisNotReal`, the orphan `Source.Adapter.axisKind` constructor, and the tests that pinned them (3 in `StructuralTest`, the axis-kind block of `CompileTest`, `RouteFragmentDiagnosticTest` cases 6 and 7, now marked retired in its table; case 4's second defect is gone and its rank error still passes). `splitStmt/splitScan/splitNonlins` and `LinearProgram` moved to `test/DSL/Pipeline/SplitRegression.lean` (added to the `Tests` globs; imported by `LoweringTest`, `RouteWeaveTest`, `RouteFragmentCorpusTest`).
- **B1 deviation, parked (Rule 14): the `AxisSpec.kind` FIELD stays.** Nothing reads it now, but removing it touches about 450 positional/named literals in 82 files plus the surface `axis m : ℕ` syntax. Cost: one mechanical dispatch plus one owner call on whether `axis m : ℕ` keeps parsing (and is ignored) or stops parsing. `reclassifyLHSSlot` still writes `kind := .nat` on `.iterNext`; removing that write is part of the same sweep (it changes `AxisSpec` equality, which the golden check would see).
- **B3 (−151/+92).** `ScanStmt.writes/outputs/reads/sourceStmts/inputReadFactors` are declared once in `Pipeline/Types.lean`; `Stmt.readNames`, `idxToRow` and `idxToRow_fst_length` in `Ast.lean`. Deleted `routeWrites/routeOutputs/routeReads/routeInputReads` (the last had no caller), the four `*_eq` theorems, the drift-guard doc block, `scanStmtWriters`. The review's `ScanStmt.stmts` does not exist; the matching accessor was `ScanStmt.sourceStmts`, moved unrenamed. `MaskPropagation` keeps the writer multiplicity with `sourceStmts.map lhsName` PLUS the `.scanPre` name (the review's bare `stmts.map lhsName` would have dropped it; unreachable from the source pipeline, exact for hand-built programs). Import graph: `rg -n "import LeanNCD.DSL.Pipeline.Lowering" leanncd/LeanNCD` now lists only `Semantics/TensorLogicSemanticCoreSpike.lean`, `DSL/Compile.lean`, `DSL/Pipeline/RouteSpec.lean`, and a transitive-closure walk from `LeanNCD.Eval.Plan.Compile` reaches no `Lowering` (it did before). The AGENTS exception is removed.
- **Behaviour note (review finding, accepted under D3).** B1 is not a pure deletion for programmatic input: a hand-built `ScheduledProgram`/`TLProgram` with a real-kinded `iterAt`/`iterNext` axis or a nat-kinded `freeNorm` axis used to be rejected (`iterAxisNotNat`/`normAxisNotReal`) and is now accepted by `validateScheduled`, `prepareEvalPlan`, `evalScheduled` and `checkDtypes`. Surface programs never carry the declared kind into the slot (probe P-2), so the golden check cannot see this. `RouteFragmentDiagnosticTest` case 4 now uses a rank mismatch plus `predicateNonlin` so the `checkReadRanks`-before-`checkDtypes` order stays pinned.
- **Parked (one line each).** `ScanStmt.stepStmts` (`Lowering.lean`) is an exact duplicate of `ScanStmt.sourceStmts`: one dispatch to unify. `Eval/Entry.lean` imports `DSL.Compile` (which reaches `Lowering`): the Plan build is clear, the reference-evaluator entry is not; not in B3's stated scope.
- **Gates.** `golden.sh check --no-drivers`: EMPTY DIFF (3897 hashes) on the untouched tree and after each item. Hygiene ratchet 245 -> 240 hits (53 (rule, file) pairs), locked with `--update` in the B1 commit (`Compile.lean` 50->46, `Lowering.lean` 2->1). `check-live-manifests.py`: 26/26 green after each item, no re-anchor needed (no manifest anchor sat in a deleted region; the 11 law-mutant anchors were re-checked unique). `LeanNCD` + `Tests` build green after each item.

Documentation tail for B (cheap, same branch): code-comment drift from the appendices that B touches anyway; archive/delete `papers/` machine artifacts only after A3 (list in `architecture_review/10-docs-inventory.md`).

### Stage C: one owner per decision (Wave 2). Direct path per item; byte-identical.

Biggest quantitative defect in the review is *decision duplication* (a rule re-derived at several sites). These items are small, ordered by how much later code they shrink.

| # | Item | Size | Note |
|---|---|---|---|
| C1 | **Revised 2026-12-16 after the fence spike and its prototype (branch `worktree-spike-fence-sortalgebra`, not merged).** `SortAlgebra` becomes an opaque closed type in its own leaf file (`private mk ::`, `@[irreducible]` constants, no setters). One `SortAlgebra.Ops` record per sort (no defaults) owns a neutral `Contraction {factorOp, factorId, reduceOp, reduceId}`, `DestClass`, `stateAgg` and `display`; `isTropical` is derived. The plan layer (`ContractionAlgebra.ofSort/sort?/forDtype`, in `Plan/Types`) and the reference layer (`Combine.ofContraction`, in `Eval/Contract`) each map the neutral enums once and never read the sort. The 7 `admittedAlgebra*` constants and `Combine.tropical` become derived; `combineFor` and `Stmt.algebra` share one priority; `residualizeAssignment` selects its algebra (14 → ≤8 parameters) [03 P1-2] [05 P1-3] [04 P1-e] | M | measured targets: parameter count and priority. **Prototype evidence:** full `LeanNCD` + `Tests` green, golden empty diff (3897 hashes), derived tables equal the old literal tables (`test/Laws/ContractionOwnerTest.lean`), 2 mutants killed. **Fifth-sort drill:** with the sort owner as the only production edit the new sort compiled; baseline arm needed 4 forced edits in 3 files over 4 compile rounds; 2 silent sites remain outside the owner (`Lowering:473`, `checkAggOp`) plus the lint class (A5) and the parked JAX tables. **Caveats:** a new sort reaches the checker's admitted lists automatically, so the pin `#guard`s are the review gate for soundness; the 4 comparison sites (`Ast:596`, `Collect:158,201`, `ScheduledValidation:212`) need the A5 lint; re-anchor manifest `expect` lines when it lands. **Standing check:** rerun the fifth-sort drill after each Stage C item that touches a closed enumeration. |
| C2 | Warnings wrapped once at the boundary (33/75 sites → fewer than 10) [03 P1-3] [04 P1-a] | M | shrinks `compileScan` mechanically before Stage D |
| C3 | `StateInfo` record replacing 4 parallel arrays; one causality loop (`stepCausalityViolation`) and one mask derivation; one extent rule (`scanStateShape`, `firstExtentMismatch`) [04 P1-b/c/d] | M | P-1 found no reference/plan divergence on admitted programs, so this is a pure refactor; the snapshot and order law tests (A4) guard it |
| C4 | `sizeSchedule` shared by reference and plan; one tensor-vs-signature validation helper [03 P1-4] [05 P2-1/2] | S-M | |
| C5 | Publish kind-parametric checker cores; replace the 11 `match storageKind` dispatches [05 P1-1] | M | |
| C6 | Promote target-neutral geometry (`buildFactorTable`, `rowProjectionTarget`, scatter/scan write indices) to production; delete `Executable.lean`'s mirrors [08 P1-b] | M | |
| C7 | One source-level `SlotPlacement`/`LHSSlot.view` classifier with a pin test that the two coefficient normalisers list axes in the same order (P-5: values agree, only the order differs); delete `BaseDim` and the three source-free implementations [04 P2-c] [02 P2-c] | M | |
| C8 ⚑ | Behaviour changes found by A0, each its own pinned change, never inside a refactor item: (a) normalise index expressions before the front end's look-ahead check so `U[o, 2*t - t + 1]` and `U[o, t+1]` are treated alike (P-3); (b) name the user's tensor, not the generated scratch (`Z__scatter`), in diagnostics, which changes strings pinned at `StateScatterTest.lean:536-537` and `ScatterSurfaceTest.lean:303-306` (P-6) | S each | pinning fixture first, accept-neighbour fixture, update the pinned strings in the same commit |

### Stage D: structure (Wave 3). Full path per item (new types, soundness surface); each preceded by its Stage A4 law tests.

This is where the original concern ("the scan code is ugly") is resolved, and it is much smaller after B-C: `compileScan` (~590 lines today, `Compile.lean:922-1512`) is the target of D2.

| # | Item | Size | Depends on |
|---|---|---|---|
| D1 | `ScanNode` record, then `finalizeScans` as analysis → ordered checks → assembly with stored roles [01 P2-6] | L | C2, C3 |
| D2 | `analyzeScan` (pure), then `compileScan` = analysis + `emitBase`/`emitStep`/`assemble`; target ≤ 250 lines [04 P2-b] | L | D1 |
| D3 | One shared `emitStmt` in a lowering state monad for top level, scan base and scan step; fold `stepMaskOf/stepAssignPlans` into one per-step record [03 P2-8] [04 P1-f] | L | D2 |
| D4 | Checker parses write geometry into typed `CheckedWrite`s stored in `CheckedScanPlan` (`RawScanPlan` unchanged) [04 P2-a] | M | D2 |
| D5 | Preflight returns `AdmittedStmt`; evidence records its context; close the `PreparedPlan` constructor, record `publishedSlots` at compile time [03 P2-9/10/11] | M | |
| D6 | JAX: `PyLit` + `PlanRec`; fallible `lower`, total `encode/print`, built bottom-up with the byte-identity check at every step [08 P1-c] | L | B7 |
| D7 | `Carrier α` class and one `runXOf` core per door, **only after** the P-9 timing prototype shows acceptable elaboration cost [05 P1-2] | M | C5 |
| D8 | Collect: build the writer index once; `WriterGroup` record [01 P2-7] | M | |
| D9 | Admission: merge `admitAffineWrite`; prove Theorem 31.3 once [07 P2] | M | D2 decision |
| D10 | Test layout: `test/Common/`, sub-libraries `TestsCore/TestsPlan/TestsSemantics/TestsEmit`, scan-test contract matrix last [09 P2/P3] | L | after D1-D4 |

### Stage E: decision-gated (Wave 4). Scoped only after its decision.

Role of `route`/routed `Br` (D1); `desugarStateScatter` after `finalizeScans` (D12, after item D1 above); shared structural-refusal family (D5); fuse assign + nonlinearity (D10); `PlanStep := local | scan`, `Located` errors, `Decl` record, typed binding stage (D4); `EvalPlan → Semantics.Plan` translation validation (D2). Detail in assessment section 7.

## 5. Suggested sequencing over several working sessions

The sessions are units of attention, not calendar promises; stop at any stage boundary, since each leaves `main` green.

| Session | Work | Stops when |
|---|---|---|
| 1 | A0 probes; A1 | `full-build.sh` baseline recorded |
| 2 | A2 golden capture; A3 triage; A4 law tests | `golden.sh check` and live-manifest `--check` both green |
| 3 | B1 and B3 (pure deletion/relocation inside DSL and Eval); B2a (after its audit) and B2b as a second merge | one merge each |
| 4 | B4-B6 (proof block, Semantics harness, tower quarantine) | one merge |
| 5 | B7-B8 plus docs tail; archive `papers/` machine artifacts | Stage B merged; re-measure the baseline metrics |
| 6-7 | C1-C4 | metrics below have moved |
| 8+ | C5-C7, then D1 (plan written from the then-current code) | |

Stages A-C are expected to fit in the first ~7 sessions; D and E are scoped after C lands and measured against the metrics.

## 6. How we know it worked

Baselines come from the assessment and are re-measured at the end of each stage. A stage that moves none of its metrics is not finished.

| Metric | Baseline | Target |
|---|---|---|
| `compileScan` length | ~590 lines (`Compile.lean:922-1512`) | ≤ 250 |
| `scanErr warnings` / `warnings` sites | 33 / ~75 | < 10 |
| `residualizeAssignment` parameters | 14 | ≤ 8 |
| `match storageKind` dispatches | 11 | 1 per checker core |
| Hand-written `PlanCompileCause` renderers | 11 copies (03 F7) | 0 (derived `Repr`); the production `Eval/Error.lean` renderers stay |
| Print-only `#print axioms` lines | 622 | 0, replaced by one allow-listed audit |
| Differential harness inside `LeanNCD` | 2,250 lines | 0 |
| Manifests failing `--check` | 34 of 87 | 0 of the live set |
| Golden byte-identity | not available | empty diff gating every behaviour-preserving stage |
| Dead code named in the review | see B1 | deleted |

## 7. Parked register (not part of the stages until the owner says so)

| Item | Cost | Why parked |
|---|---|---|
| Archive/delete `papers/` machine artifacts (~40 MB logs, 6 MB patches, 9 MB PDFs) | S, after A3 | readers listed in `architecture_review/10-docs-inventory.md`; manifests must not move first |
| Archive `docs/superpowers`, index the ~340 semantics records, split `jax_scan_record.md` (3.2k lines) | M | ~19 Lean comments cite `docs/superpowers` by bare path; two trees exist |
| Rewrite `SORRY_INVENTORY.md` / `realize.md` bodies, new AGENTS nodes for `DSL/Pipeline`, `Semantics/Source`, `Plan/ScanHistory`, trim cells over 1,500 chars, restructure the `jax_bridge` README | M | banners and corrections are done; the rewrite rides with the stages that touch those areas |
| Naperian docs describing Lean files that do not exist; `papers/code_walkthrough.md` refresh or retire; two `IndexedRankedWitness*Audit` modules outside lakefile globs; `papers/course/lean/MiniTensorLogic.lean` in no target | S each | owner questions |
| GPT-review findings carried forward unverified (assessment section 6) | S each | verify through A0 before use |
| Lean `module` system for rebuild cutoff | M probe, then L conversion | A `module` consumer is not rebuilt after a body-only edit to a non-exposed def; non-`module` consumers are (measured in the spike). Tests are non-`module`, so they would need converting (feasibility with LSpec and the `tl!` macros unknown; probe on 5 files first). The premise (tests are about 90% of rebuild cost) weakened: the warm rebuild of the 24 slowest tests is about 41 s, and the 31-minute figure was mostly cold start and contention. The `module` keyword adds **no** fence strength in this tree. **Trigger:** warm full rebuilds stay slow after B-stage subtractions |
| `precompileModules` | none | probe 1 (2026-12-16): no speedup; dropped, branch deleted |
| `LEAN_NUM_THREADS` / fewer parallel jobs | none | `probe_threads.md`: default is best (t1 145 s, t2 77, t3 56, t4 49, default 41 s); the first cold run was 3.4x slower, a page-cache effect, addressed by A5(3) |
| JAX `TropicalDir` tables (3), duplicate enums (`StateInit`/`ZeroKind`, `ScalarBinOp`/`ContractOp`), `Lowering:473`, `checkAggOp` | S each | residual silent sites after C1; leave until JAX is next touched |

## 8. Review points and risks

- **Largest risk: byte-identity is only as strong as the captured fixtures.** A2 must include error values and warnings text, and the mutation check in its exit criterion must be run, or a refactor can pass while changing an unpinned behaviour.
- **Second: manifest line anchors.** Comment-only and relocation edits shift them; budget a re-anchor pass per stage that touches scan or JAX text (D8: triage; live manifests only).
- **Third: D2.** If the owner wants a verified compiler, Stage D9 and Stage E change character (translation validation becomes the goal and the harness-relocation in B5 should wait). If spec + oracle, B5 is as written.
- **Unverified review claims** are the probes in A0; P-1, P-2, P-3, P-4, P-5, P-6, P-7, P-10, P-11 and P-12 have outcomes (assessment section 9); a stage that depends on one still open (D7 on P-9, B6 on P-8's downstream rebuild) must not start before that probe has an outcome.
