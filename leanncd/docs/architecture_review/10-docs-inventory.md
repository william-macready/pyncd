# 10 - Documentation inventory (reviewer report, verbatim)

> Provenance: independent reviewer report on `leanncd/` + `papers/` at code state 097db840 (2026-12-14). Evidence for `../lean_architecture_assessment.md` section 11. File moves/deletions proposed here are NOT done; see the assessment.


Method: `git ls-files`, `git log -1 --format=%cs`, `du`, `git grep` for inbound references, a script that
extracts backticked paths and markdown links from every leanncd/papers `.md` and checks them against the
tree, and file-by-file comparison of each `AGENTS.md` with the Lean files and `lakefile.toml`. Read-only.
"Inbound" below is split as: **code** = `.lean/.py/.sh/.toml` outside papers (comments count, since nothing
else reads them), **AGENTS** = leanncd `AGENTS*.md`, **other** = other docs. A "comment-only" reference is
not a programmatic read.

Totals: `papers/` = 70 MB on disk, 1358 tracked files. `papers/semantics/` alone is 53.8 MB and 1070 files.
Of that: 164 `.log` files = 39.1 MB (11 `full-build*.log` = 29 MB), 300 `.patch` = 6.3 MB,
4 PDFs = 9.2 MB, 87 mutation JSONs = 0.7 MB, 601 `.md`. Cutting `.log` and `.patch` artifacts alone would
remove ~65% of the repo's papers weight. `leanncd/docs/superpowers/` = 1.5 MB (37 plans, 3 specs, 4 briefs).

## (a) What READS papers/ or docs/ programmatically (must not be moved blindly)

| Reader | What it reads | Mechanism | Consequence of moving/renaming |
|---|---|---|---|
| `leanncd/scripts/mutation-impact.py:161` | every `papers/**/*mutations*.json` (87 files) | `(repo/"papers").rglob("*mutations*.json")`, parses entries, builds the impact selector | Moving manifests out of `papers/` or dropping `mutations` from the name silently removes them from impact reports (no error). Must edit the glob. |
| `leanncd/scripts/buffer-fixture-probes.py:177` | `papers/semantics/plan_layer_slice{3,4}_mutations_post.json` | hard-coded paths | Script fails with FileNotFoundError. Also hashes them as inputs. |
| `leanncd/scripts/mutation-manifest.sh`, `mutate-and-build.sh`, `mutation-cycle.sh`, `experiments/jax_bridge/mutation_python_manifest.py` | a manifest path passed as an argument | CLI arg, no embedded `papers/` path | Location-agnostic. Only the docs/skills that quote the path need updating. |
| `leanncd/scripts/mutation-impact-selftest.py` | fake `papers/test_mutations*.json` inside a temp repo | synthetic, writes its own | Pins the `papers/` + `mutations` convention; must change together with `mutation-impact.py`. |
| `.claude/skills/slice-plan/SKILL.md` (lines 79-104, 182-184), `REFERENCE.md` (52,143,155,332,350), `split-handoff-template.md:22` | convention text: `papers/<plan>_mutations.json`, `papers/<plan>_mutations_post.json`, `papers/<plan>_record.md`, `papers/f32d_files/rv_build.py` as the example | instructions read by agents | Agents will author new slices into `papers/` unless these are updated. |
| `.claude/skills/paper-lint/SKILL.md` | `npx markdownlint-cli2 papers/*.md` (top level only; not `papers/semantics`, not `course`) | shell glob | Lints only the 100 top-level files; moving them changes what is linted. `.markdownlint.json` at repo root. |
| `leanncd/test/Acset/FixtureTest.lean` | `test/Acset/fixtures/*.csv` (NOT papers/) | `IO.FS.readFile` at elaboration | Not a papers read; listed because it is the only Lean file that reads a data file at build time. |
| `papers/course/tools/check_links.py`, `check_scan_numbers.py`, `renumber_chapters.py` (+3 tests) | `papers/course/*.md` | argv root | Self-contained within `course/`. Moving the whole dir is safe. |
| Lean files `lakefile.toml` | no entry under `papers/`, `docs/` or `course/` | - | `papers/course/lean/MiniTensorLogic.lean` (1056 lines, imports Mathlib) is in NO Lake target: it is never built by CI/lake. |
| `leanncd/scripts/lake-build.sh`, `lean-file.sh`, `.claude/skills/new-slice/prepare-worktree.sh` | none under papers/. `prepare-worktree.sh --plan <path>` copies a plan file (gitignored plans) | CLI arg | Safe. |

Comment-only (not programmatic, but break "traceability" if moved):
- Lean tests cite `papers/step_mask_files/expected_step_mask.py` (`ScanCompileTest.lean:1919,1983`, `NonlinCompileTest.lean:449`) and `papers/guarded_causality_files/expected_guarded.py` (`NonlinCompileTest.lean:574`) as the independent oracle. These two `.py` files are real evidence (a hand-written simulator), not logs: keep or promote to `leanncd/test/oracles/`.
- `experiments/jax_bridge/evalplan_nonlin_stepmask_fast.py:13` cites `papers/jax_step_mask_files/`.
- ~19 Lean comments cite `docs/superpowers/{plans,specs}/...`. Ambiguity: **two trees exist**: `leanncd/docs/superpowers/` (37 plans, 3 specs) and repo-root `docs/superpowers/` (10 plans, 31 specs, incl. all `e1-traverseaxes-*` specs that `DSL/TraverseAxes.lean`, `Structural.lean`, `test/DSL/TraverseAxesSpike.lean` cite as bare `docs/superpowers/specs/...`). Root `.gitignore:242` ignores `docs/superpowers/plans` (10 are force-tracked). Nothing leanncd-side says which tree a bare path means.
- Python side cites missing files: `papers/index_arithmetic_plan.md`, `papers/index_arithmetic_p2_plan.md` (`data_structure/TensorDSL.py`, `tests/test_torch_compile.py`) do not exist in `papers/`.
- Code citing papers docs (the CURRENT-REFERENCE core): nonlinearity_split_pair_direct_lowering (10), semantic_payload_audit (5), jax_evalplan_architecture (5), wave_c_evalplan_proposal (5), wave_f_scanplan_proposal (3), f32_jax_spike_results (3), index_arithmetic (3), oracle_sorts_plan_facts (3), f32_evalplan/f32b_evalplan (2 each), copilot_code_analysis (2: `Eval/Contract.lean:81`, `test/Eval/WaveBRegressionTest.lean:8`), restructure_suggestions (2: `Bridge/AcsetCodec.lean:115`, `Structural.lean:387`), graded_prop, leanncd.md (`DSL/Syntax.lean:7` cites §12.3), tropical_scatter_mutations.json, jax_scatter_mutations_post.json, jax_scan_fixture_survey, `implementation_seeds/.../*Seed.lean` (4 comment refs).

## (1) papers/ table

Columns: size | last commit | inbound code/AGENTS/other(papers+plans) | class | action | risk.
Dates are the last touch; most "2026-11-24" dates are a repo-wide link-fix commit, not a content review.

### 1A. Top-level `papers/*.md`, current and normative or cited

| File | Size | Last | Inbound c/A/o | Class | Action | Risk |
|---|---|---|---|---|---|---|
| backend_missing_functionality.md | 40K | 12-07 | 0/2/57 | CURRENT-NORMATIVE (living inventory) | keep; verify after each slice | links from AGENTS and many records |
| eval_ir.md | 60K | 11-05 | 1/1/22 | CURRENT-NORMATIVE (IR semantics) | keep; check vs `Eval/Plan/Types.lean` | AGENTS pointer |
| jax_evalplan_architecture.md | 148K | 11-05 | 5/0/29 | CURRENT-NORMATIVE but 3 stale banners: "candidate pending prototype; not canonical and not adopted" (lines 1176, 1205, 1674) for a design that is implemented | fix banners (or split Part I normative / Part II proposals) | 5 code comments |
| scatter_affine_lhs_writes.md | 60K | 10-31 | 0/2/27 | CURRENT-REFERENCE (S-A/S-B design, "implemented") | keep | AGENTS link |
| pre_scatter_backend_audit.md | 188K | 09-09 | 0/2/10 | CURRENT-REFERENCE (evidence for the 6 tracked `spikes/Axis*Probe`) | keep with spikes | spikes `.output.txt` |
| semantic_payload_audit.md | 28K | 09-13 | 5/1/7 | CURRENT-REFERENCE ("decisions OPEN", finding #6 still unaudited) | keep, it is the live open list | 5 code comments |
| nonlinearity_split_pair_direct_lowering.md | 148K | 08-30 | 10/1/33 | CURRENT-REFERENCE (route design, fully executed) | keep; candidate to condense | 10 code comments |
| predicate_boolean_backend_parity.md | 52K | 11-04 | 0/1/25 | CURRENT-REFERENCE | keep | - |
| boolean_predicate_output_evalplan.md | 84K | 09-06 | 0/1/25 | CURRENT-REFERENCE (Task 4, "Complete") | keep | - |
| max_min_aggregation.md | 32K | 11-02 | 0/0/18 | CURRENT-REFERENCE (has S3b "supersedes" banner) | keep | - |
| f32_evalplan.md | 172K | 11-04 | 2/3/33 | CURRENT-REFERENCE ("COMPLETED RECORD"; DSL AGENTS says read §1.1-1.3) | keep | AGENTS cites it |
| f32b_evalplan.md | 140K | 09-25 | 2/1/11 | CURRENT-REFERENCE (EXECUTED banner) | keep | - |
| f32c_record.md | 32K | 10-01 | 0/1/2 | CURRENT-REFERENCE (AGENTS pitfalls cite §4) | keep | - |
| f32_outside_paths_options.md | 8K | 10-07 | 0/1/3 | CURRENT-REFERENCE (AGENTS cite) | keep | - |
| boolean_dest_scatter_record.md, boolean_dest_jax_record.md | 8K each | 12-07 | 0/0/3 | CURRENT-REFERENCE (slice records, small) | keep | - |
| tropical_scatter_record.md | 20K | 12-07 | 0/1/9 | CURRENT-REFERENCE (AGENTS cite) | keep | - |
| min_plus_jax_record.md | 32K | 12-07 | 0/1/10 | CURRENT-REFERENCE | keep | - |
| jax_iverson_lift_record.md | 60K | 12-02 | 0/1/16 | CURRENT-REFERENCE | keep | - |
| jax_step_mask_record.md, step_mask_record.md, guarded_causality_record.md | 12K/16K/32K | 11-28..30 | 0/0/9-11 | CURRENT-REFERENCE | keep; `step_mask_record.md:3` says its plan is "gitignored" but the plan is tracked: fix | - |
| leanncd.md | 188K | 11-24 | 2/2/22 | CURRENT-REFERENCE (math-tower design, sections cited by `Syntax.lean`); lines 1-3 are a scratch "to do:" paragraph about cross-scan coupling before the title | delete the stray header; check vs Base | cited by SORRY_INVENTORY, Algebra AGENTS |
| graded_prop.md | 72K | 11-24 | 1/0/28 | CURRENT-REFERENCE (theory; cited in `SBrInstance.lean:63`) | keep | - |
| acset.md | 88K | 11-24 | 0/0/9 | CURRENT-REFERENCE (structure/data split, corrected 11-24) | keep | - |
| wave_f_capability_manifest.md | 32K | 11-06 | 0/1/26 | CURRENT-REFERENCE, partly stale (scan boundary moved since: state scatter, masks) | add "as of" banner or fold into backend_missing_functionality | AGENTS link |
| index_arithmetic.md | 16K | 06-09 | 3/0/2 | CURRENT-REFERENCE for Python DSL (cited by `TensorDSL.py`); its `_plan.md` siblings are missing | not a leanncd doc; leave | - |
| transformer_example.md | 20K | 06-02 | 2/0/5 | CURRENT-REFERENCE (Python tests extracted from it) | leave | - |

### 1B. Top-level `papers/*.md`, historical (finished work; archive or condense)

| File(s) | Size | Last | Inbound | Class | Action |
|---|---|---|---|---|---|
| f32_evalplan_handoff, f32b_evalplan_handoff, f32d_evalplan_handoff (3) | 16K/12K/8K | 09-21..25 | 0 code; f32d_handoff has 0 total | HISTORICAL (handoffs "WAS TAKEN") | archive |
| f32c_evalplan, f32d_evalplan, f32_jax_evalplan (3) | 48K/60K/60K | 09-30..11-04 | 0 AGENTS; 13/13/14 from other papers | HISTORICAL (authoring plans, EXECUTED) | archive; `f32c_evalplan.md` cited once in code (keep until comment fixed) |
| f32_jax_record, f32d_record, f32c_prototype_notes, f32_jax_prototype_notes, f32_flip_slice2_{log,record,review_A,review_B} (8) | 8K-36K | 09-26..10-07 | 0 code | HISTORICAL | archive |
| f32_jax_spike_results.md | 16K | 10-01 | 3 code (`EvalPlanCodegen.lean:166`, `EvalPlanAffineSmoke32.lean:20`) | CURRENT-REFERENCE (spike evidence cited as the 12/12 bit-exact claim) | keep |
| wave_c_evalplan_proposal.md | 140K | 10-16 | 5 code | HISTORICAL proposal | archive; update 5 comments |
| wave_c_capability_manifest.md | 16K | 09-21 | 0/1/15 | HISTORICAL (self-banner: "COMPLETED MILESTONE SNAPSHOT") | archive |
| wave_f_scanplan_proposal.md | 144K | 09-23 | 3 code | HISTORICAL (banner: authoring-time snapshot, superseded) | archive |
| unary_factor_functions.md | 40K | 09-24 | 0/0/7 | HISTORICAL (EXECUTED banner) | archive |
| f4_plan_thoughts.md (28K), post_audit_roadmap.md (36K, banner still says "BLOCKING PREREQUISITE for Slice 2"), restructure_suggestions.md (148K, 2 code cites), 2026-08-20-thread-4-nonlinearity-plan-review.md, intent_layer_drift_audit.md, ref_align_prototype_notes.md, jax_signature_evidence_ownership_spike_results.md, predicate_coordinate_parity_spike_results.md, named_masks_feasibility.md (+ `named_masks_files/survey.py`) | 8K-148K | 08-08..11-30 | 0-2 code | HISTORICAL | archive; fix 2 `restructure_suggestions` comments |
| nonlinearity_split_pair_reconstruction_archived.md, todo.md | 4K/8K | 08-25 | 0/0/3 | SUPERSEDED (self-declared "do not implement"; todo.md is the same archived item) | delete or archive |
| copilot_code_analysis.md | 184K | 11-24 | 2 code | SUPERSEDED (3627-line external analysis; its own header says status documents go stale) | keep only if the 2 comment refs (`Eval/Contract.lean:81`, `WaveBRegressionTest.lean:8`) are rewritten to cite the test; else archive |
| code_walkthrough.md | 148K | 09-13 | 0 code; 3 plans | UNKNOWN (tutorial linking to a GitHub branch `agents/tutorial-lean4-compilation-guide`, predates scan/scatter/mask work) | owner decision: refresh or archive |

### 1C. Top-level research/theory notes (not Lean-system docs; owner decides)

CDL_connections (44K, 0 code), cute_integration (44K), future_ideas (108K), generalized_tensors (64K), gnn (12K), grading_aware_reverse_differentiation (104K), prop_ideas (60K), tensor_networks (36K), tensor_logic_in_pyrel (12K), tensorLogicNCDIntegration (68K), equivariance_unification (32K), functor_proof (20K), iteration (68K), scan_route (60K), theory (88K, 14 inbound), weaves (12K), einsum_tensor_logic (12K), NaperianTyping (76K) + NaperianTypingIntegrationPlan (48K) + `archive/` (5 files, 176K). All: 0 code inbound; 38 of 47 inbound refs are inter-paper. Class: CURRENT-REFERENCE for theory.md, graded_prop.md, iteration.md; UNKNOWN for the proposals. **Naperian**: both docs plan `Core/Naperian.lean`, `Instances/StNaperian.lean`, `Eval/NaperianRuntime.lean`; none exists in `LeanNCD/` (verified), so they describe an unbuilt Track B (memory: "Track B unbuilt"). `archive/` says "do not treat as current" and is correctly labelled. Python-side docs (codebase.md 05-18, pytorch_compilation.md, visualization.md): not Lean; codebase.md is cited as background in the review brief but is 7 months old.

### 1D. Binary/odd assets

| File | Size | Inbound | Class | Action |
|---|---|---|---|---|
| flashAttentionOnANapkin.pdf (4.5M), weavesWiresMorphisms.pdf (4.0M, 5 paper refs), tensorLogic.pdf, einsumSemantics.pdf | 9.2M | 0 code | CURRENT-REFERENCE (external papers) | keep or move to a `refs/` dir; 0 programmatic readers; first two could be dropped from git |
| exec_summary.html (236K), einsum.py (8K), transformer_diagram.png, images/ (6 files, 79 refs, used by docs) | - | 0 | UNKNOWN (exec_summary.html and einsum.py unreferenced) | owner |

### 1E. Mutation manifests and slice artifact dirs at top level

| Family | Count/size | Reader | Class | Action |
|---|---|---|---|---|
| `*mutations*.json` at top level | 30 files, ~0.3 MB (additive_* 4, boolean_dest_* 3, explicit_empty_base 2, f32_jax/f32c/f32d 5, guarded_causality, jax_iverson_lift 2, jax_step_mask 2, min_plus_jax 2, oracle_sorts, ref_align, step_mask, tropical_scatter 2) | `mutation-impact.py` rglob (all); `mutation-manifest.sh` by arg; `buffer-fixture-probes.py` only the semantics ones | MACHINE-ARTIFACT, **live** (selector denominator "lean N/M python N/M") | keep in a path matching `*mutations*.json`; if moved, update the glob and slice-plan skill |
| `ref_align_mutations.json`, `f32c_mutations.json`, `f32d_mutations.json` (pre-state "code that exists" manifests) | 3 | same glob | MACHINE-ARTIFACT, likely stale `old` strings (files edited since); `--check` would tell | run `mutation-manifest.sh --check` over all 87; delete those failing and whose slice is closed |
| `*_files/` dirs (explicit_empty_base, f32_flip, f32_jax, f32c, f32d, guarded_causality, jax_iverson_lift, jax_step_mask, min_plus_jax, named_masks, step_mask, tropical_scatter) + `f32d_patches` | 13 dirs, 2.5 MB, ~110 files (.patch, review_*.md, proto_report*.md, blob_hashes) | NO script. Only comments in 3 Lean/Py files cite 3 files (`expected_step_mask.py`, `expected_guarded.py`, `jax_step_mask_files/`) | HISTORICAL-RECORD (review logs, prototype reports, patches of merged work; git history has the patches) | archive or delete after promoting the 2 oracles; `blob_hashes.md` is evidence-only |
| `implementation_seeds/` | 12 files, 172K | 4 comment refs from `test/DSL/Pipeline/*`, `Eval/Plan/*` | HISTORICAL (seeds for landed nonlinearity route-fragment work) | archive and fix 4 comments |

### 1F. papers/semantics (350 entries; README indexes only the spec + Lean guide)

`papers/semantics/README.md` lists 12 documents and none of the ~340 slice records, plans, reviews, ledgers or artifacts. Families (entries/files/size/last date/inbound outside papers):

| Family | Entries / files / size | Last | Inbound outside papers | Class | Action |
|---|---|---|---|---|---|
| **Spec**: tensor_logic_semantics{,_part_i..v,_examples,_reference}, lean_executable_semantics_path{,_part_1..6} | 15 files, ~560K | 10-19..11-02 | AGENTS (Semantics/Plan cite `tensor_logic_semantics.md`); README | CURRENT-NORMATIVE (the semantic authority per README) | keep; `lean_executable_semantics_path_part_5` (remaining work, 11-02) likely stale |
| Categorical synthesis: categorical_tensor_logic_{semantics (204K, 11-14), assessment, component_interfaces, lean_prototype, theorem_brief, proof_handoff/record, extensions}, categorical_operational_semantics, tensor_logic_boundary_policies, tensor_logic_semantic_gap_audit | ~12 files | 10-24..11-25 | `categorical_tensor_logic_proof_record` cited from root AGENTS | CURRENT-REFERENCE | keep; index in README |
| `jax_scan_record.md` | 320K / 3192 lines / 45 sections, **last touched today** | 12-14 | 12 refs (DSL AGENTS, Eval/Plan AGENTS via "record section N", root AGENTS, plans, jax_bridge README) | CURRENT-NORMATIVE for scans+scatter-into-state, but structured as an append-only changelog (sections 9-45 are per-slice) | split: "current scan contract" + archived per-slice log; keep section numbers stable (cited as "section 41", "section 45") |
| jax_scan_{mutations_post,mutations_python}.json, jax_scan_{proto_findings,fixture_survey}, scan_scratch_scatter_design | 5 | 11-22..12-10 | `jax_scan_fixture_survey` cited by `EvalPlanNonlinSmoke.lean:819`; `scan_scratch_scatter_design` by root AGENTS | mixed: manifests MACHINE-ARTIFACT live; design CURRENT-REFERENCE | keep |
| jax_* slice dirs: jax_boolean_reach (8/28 files), jax_maxplus (7/23), jax_nonlin (8/13), jax_scatter (8/14), plus 14 single-file `*_session_brief.md`, `jax_step_mask_scope`, `jax_causality_certificates_scope`, `jax_grid_scan_scope` | ~50 entries, ~2.0 MB | 11-08..12-08 | manifests live; records cited from jax_bridge README, plans; session briefs 0 | records CURRENT-REFERENCE; `*_plan*`, `*_patches`, `*_files`, `*_execution_brief`, `*_session_brief` HISTORICAL | archive plans/briefs/patches; keep records + manifests |
| additive_* (b5, b5b, b5c, b6, collection_slice1, f3a, f3b1, s2a, s2b, s3a, s3b, s3bii, scatter_geometry_a/b, minors, production_decision_note, single_writer_box, ...) | ~140 entries / ~210 files / ~4.1 MB | 10-17..11-03 | `additive_b5_record` (4 AGENTS refs), `additive_s3b_record` (2), `additive_b5b_record`, `additive_s2a_plan`, 3 `*_mutations_post.json` | records of b5/b5b/s2a/s3b CURRENT-REFERENCE; everything else (reviews T1..T6, ledgers, artifacts, verification, patches, plan_records) HISTORICAL | archive ~85% of the family; keep records named in AGENTS |
| plan_layer* (slices 1-5: plan, record, patches, artifacts, mutation_results, mutations_post.json) | 31 entries / ~107 files / ~2.3 MB | 10-12..10-21 | 5 AGENTS refs; manifests read by `buffer-fixture-probes.py` and counted in Semantics/Plan AGENTS (20+15+9+10+10+32) | manifests MACHINE-ARTIFACT live; records CURRENT-REFERENCE; plans/patches HISTORICAL | **do not move the slice3/slice4 `_mutations_post.json`** (hard-coded) |
| oracle_sorts_* (10) + oracle_extension_s2_design | 11 | 10-27/28 | root AGENTS (`oracle_sorts_record`), `test/Semantics/Oracle*` cite `oracle_sorts_plan_facts.md` (3) and `oracle_sorts_design.md` | record/plan_facts/design CURRENT-REFERENCE; ledgers/reviews/audit HISTORICAL | keep 3, archive rest |
| categorical_* slice families (affine_scan_alignment, operational_associativity (10.0 MB), operational_witness_comparison (+post, +acceptance, +stage2 artifacts: 9.2 MB), ranked_execution, ranked_operational_interpretation, source_functor (9.1 MB), witness_semantics) | ~45 entries / ~270 files / ~29 MB | 11-08..11-25 | root AGENTS lines 36-124 cite 7 plan/record files | records CURRENT-REFERENCE (they document the nondefault `IndexedExecutionExperiment`, untouched since 11-14); `*_artifacts` = build logs HISTORICAL/MACHINE-ARTIFACT, nothing reads them | delete the `full_build*.log` and `*-build*.log` (8 x ~2.9 MB); keep records |
| raw_source_admission (6 entries, 97 files, **12.5 MB**), source_correspondence(+readiness) (6/32, 1.2 MB), component_{composition,model_gluing,transport} (16/98), computable_reference_executor, reference_machine, collection_model, coordinate_ranks_finite_measure, expression_readiness | ~45 entries | 10-07..11-07 | `source_correspondence_record`, `component_*_record`, `expression_readiness_*` each cited once from AGENTS | records CURRENT-REFERENCE; artifacts/patches/authoring records HISTORICAL | `raw_source_admission_artifacts` alone is 12.2 MB, mostly 2.7 MB build logs repeated 4x: delete |
| `README.md` | 8K | 11-13 | 17 (name collision with other READMEs) | CURRENT-NORMATIVE index | extend to an index of the surviving records |

Largest single removals with zero readers: `raw_source_admission_artifacts` 12.2 MB, `categorical_operational_associativity_artifacts` 9.9 MB, `categorical_source_functor_artifacts` 6.0 MB + `categorical_source_functor_full_build.log` 2.9 MB, `categorical_operational_witness_comparison_{post,acceptance}_artifacts` 8.9 MB = ~40 MB, all build/mutation logs of finished experiment slices.

### 1G. papers/course (39 files, 1.0 MB, last 12-11) 

CURRENT-REFERENCE (an independent course; thesis + 9 chapters). `assessment/` (24 files, 348 KB, 12-10) is self-labelled historical in its README (cites old chapter numbers 6/7; they are now 7/8) and carries dangling `06-lean.md`/`07-outlook.md` links by design. `course/lean/MiniTensorLogic.lean` is not in any lakefile target (never built). `tools/` are self-contained. Inbound: root AGENTS none; repo `CLAUDE.md` none. Recommendation: leave in place; add a one-line pointer from `semantics/README.md`; owner decides whether MiniTensorLogic should be a CI target.

## leanncd/ markdown inventory (non-papers)

| File | Size / last | Inbound | Class | Action | Risk |
|---|---|---|---|---|---|
| AGENTS.md | 413 lines, 38.7K, 12-14 | CLAUDE.md, skills | CURRENT-NORMATIVE (restructure handled by main session) | see misc findings below | - |
| AGENTS_REFERENCE.md | 58 lines / 4.7K | AGENTS.md (Patterns) | CURRENT-NORMATIVE | **broken link**: `docs/superpowers/plans/2026-07-31-wave-b-eval-unification.md` exists nowhere in the repo | fix or drop the "concrete precedent" |
| SORRY_INVENTORY.md | 484 lines / 36K, 11-24 | AGENTS.md calls it "authoritative"; Base/Algebra/Bridge AGENTS and `LeanNCD.lean` point at it | HISTORICAL in form (milestone A..I narrative) while presented as CURRENT | rewrite as one table. Actual non-comment `sorry` today: `Instances/StBr.lean` x10 (lines 15-24), `Base/St.lean` x2 (269-270), `Base/Br.lean` x1 (307, `brCancelPoint`), `Core/Weave.lean` x1 (32) = 14. It still says Bridge is "signatures + sorry" (Milestone E2b), `Numeric = ℕ`, Milestone H instances `sorry` (deleted 17 fields), cites `test/Exec/ContextSpec.lean` and `scratchpad/Spike.lean` (do not exist) | AGENTS + comment cites |
| realize.md | 460 lines / 28K, 09-13 | AGENTS entry point | SUPERSEDED: §1 says "`realize` contains a `sorry`", §7/8 say `WellFormed` fails for compiled programs and the compiler must be fixed first, link to `docs/superpowers/plans/2026-06-25-wellformed-forall-p.md`. Code: `realize` sorry-free, `compile_wellFormed` proved in `Bridge/Agreement.lean` (per Bridge AGENTS and grep) | replace by 1 page, or archive; its §2-3 (data-flow, correspondence table) still useful | AGENTS entry-point row |
| docs/test_portfolio.md | 838 lines, 12-07 | Eval AGENTS | CURRENT-REFERENCE (catalog of `test/Eval/Portfolio`, 17 files) | §17 follow-ups, §19 "deferred fixes, holding off" (min-plus landed per its own status note), §18 tables are largely "none open"; prune | - |
| experiments/jax_bridge/README.md | 854 lines, 12-14 | AGENTS, code comments | CURRENT-NORMATIVE (runner guide) but written as a per-slice changelog: line 436 is a ~10 KB "before them ... before them" fixture chain; intro says "six runners" yet lists 6 + logic + maxplus + check-lean-drivers | restructure by capability; fixture list belongs in a generated table | scripts do not read it |
| docs/superpowers/plans (37) | 1.4 MB, 06-25..12-06 | 19 Lean comments cite them (see (a)); 0-7 other refs each | HISTORICAL-RECORD | archive; keep bare-path stubs or fix comments. Newest plan is 12-06: slices after (state scatter 1-3, CTC, batched CTC, source-free guard) have no plan files, only `jax_scan_record` sections 37-45 | comments |
| docs/superpowers/specs (3) | 12-14 newest | `2026-12-09-scan-state-scatter-design.md` cited by `scan_scratch_scatter_design` | CURRENT-REFERENCE (scan-state-scatter design, touched today); the other two HISTORICAL-ish | keep | - |
| docs/superpowers/briefs (4: task4 oracle x2, task5 stale-doc audit + RESULTS) | 08-28/29 | 1-3 | HISTORICAL | archive | - |
| experiments/indexed_execution (no md; 139 `.lean`, 28K lines, 1.5 MB, last 11-14) | | 137 in lakefile globs; **2 on disk not in globs**: `IndexedRankedWitnessAudit`, `IndexedRankedWitnessStage2Audit` | n/a | its only documentation is root AGENTS lines 5-136; needs its own README | owner: are those two audits intentionally unbuilt? |
| `.superpowers/sdd/*/progress.md` (4, repo root) | | 3 plans | HISTORICAL ledgers | archive | - |
| repo-root `docs/` (51 tracked; 31 specs, 10 plans, dsl_examples.md, 3 other `.md`) | | cited bare by ~20 Lean comments | out of requested scope; flagged | clarify "which docs/" | - |

## (3) Per-directory AGENTS.md stale-claim lists

Legend: STALE = wrong now; MISSING = exists in tree, not documented; NOISE = true but historical narrative that should move to a record.

### Base/AGENTS.md (61 lines; mostly accurate)
- STALE: Key Relationships "Import order ... `Numeric → ColoredPROP → St → Br → SizeExpr`". `St.lean` imports `SizeExpr` (and `Numeric`, `ColoredPROP`); SizeExpr is a leaf below St.
- STALE: Key Exports row `Br` "Used By: `Bridge/Realize.lean`, `Core/Weave.lean`". `Core/Weave.lean` imports only `Core/Graded`; it never imports `Br`.
- STALE (inherited): "Root `LeanNCD.lean` doc header is stale on this exact point (`Numeric = MvPolynomial String ℕ`)" is still true (header lines 15-16), but the header's other staleness (see Misc) is not listed.
- MISSING: `Core/`, `Seam/`, `Mixins/`, `Props/` and `Grothendieck/`, `Instances/` have no node; Base AGENTS is the only place that mentions `weave_unique`.
- NOISE: commit hashes (`21864f7`, `1843a81`), "post Spike-8c" history.
- Verified true: 6 files; `Numeric.lean` 12 lines; `swap_hexagon_fwd/rev` `by sorry` at `St.lean:269-270`; `brCancelPoint` sorry `Br.lean:307`; `BrWiring` imports only `Br`.

### Bridge/AGENTS.md (64 lines)
- STALE: "Nothing else in the tree depends on Bridge/ (verified via grep: only `LeanNCD.lean` matches)". Also imported by `Semantics/TensorLogicSemanticCoreSpike.lean` (`LeanNCD.Bridge.Realize`) and by `test/Bridge/*` (4 files), `test/DSL/Pipeline/RouteFragmentCorpusTest.lean`.
- STALE: Key Relationships "Bridge imports ... `DSL.Pipeline.RouteSpec`": only `Agreement.lean` does; `AcsetCodec`/`Realize`/`SBr` do not (DSL AGENTS says so itself).
- STALE: `Agreement.lean` row "`realize_fromThreadedComposed_agree` (Prop 8)" also defined/used in `SBr.lean`; minor.
- Contracts bullet "`LeanNCD.lean`'s top-of-file comment still lists the Bridge realize/agreement bodies among staged sorries - it is stale" is accurate and still unfixed in `LeanNCD.lean` (should be fixed there, then deleted here).
- Root AGENTS Downlinks says Bridge AGENTS holds "round-trip Task A-E staging": it does not (grep "Task A" = 0 hits except comments in code).
- Root AGENTS calls Bridge the "highest-churn subsystem": 4 commits since 2026-09-01 vs Eval/Plan 194, Eval 237, DSL 124, Semantics 130, jax_bridge 266. Wrong.
- NOISE: `897d515`, `a94e725` fix hashes, `wf_topo` history. Keep the invariant, drop the story.
- MISSING: nothing structural (4 files, all mapped).

### Acset/AGENTS.md (48 lines)
- STALE: Key Exports row `writeSBr : SBrInstance → List (String × String)`. Actual: `Except CsvError (List (String × String))` (`Io.lean:51`); the same file's Pitfalls bullet describes the Except change, so the doc contradicts itself.
- STALE: Pitfall "`readSBr (writeSBr inst) = .ok inst` ... only checked via `#guard` on three concrete fixture instances in `IoTest.lean`". `IoTest.lean` now has 14 `#guard`s and `test/Acset/FixtureTest.lean` additionally reads the five Python-generated CSVs and asserts a byte-for-byte `writeSBr (readSBr x) = x` reproduction; not mentioned. (Python CSV fidelity is therefore tested for one fixture, contradicting the nearby claim that Bridge/codec fidelity "does not imply" it; the unproved universal theorem claim stays true.)
- STALE: "Does not own... Bridge ... never touches this dir's Csv/Io": true, but also `Bridge/SBr.lean` imports `Acset.SBrInstance` only. fine.
- NOISE: whole "The Io.lean sorry is a false alarm" bullet; "became true only in Wave A (2026-07-30) ... audit finding #17" paragraph.
- References `pyncd/acset/instances.py`, `csv_io.py` (Python repo paths; fine but not resolvable relative to leanncd: write `../../acset/instances.py`).
- Counts: 3 files, 359 lines: matches.

### Algebra/AGENTS.md (45 lines)
- Accurate: 3 files; `TargetActegory` hits only Algebra + `test/Algebra/AlgebraTest.lean`; no live sorry in `Construct/Target`; `semiring_choice_split`.
- STALE: "`SORRY_INVENTORY.md`'s Milestone H entry is stale" is true and still true; the right fix is in SORRY_INVENTORY, then delete the bullet.
- NOISE: commit hashes `8f86671`, `eb09a6d`, long XOR-ring paragraph (valuable; keep, shorten).
- MISSING: `Instances/StBr.lean` (10 deferred `sorry` fields: `act, δ, δ0, υ, α, sh_act, act_unit_assoc, υ_nat, dist_coh, broadcast_gen`) is the actual home of Algebra's DGraded instance gaps and is documented nowhere except SORRY_INVENTORY.

### DSL/AGENTS.md (118 lines, 34.9K, 5 lines > 1500 chars, max 3732)
- STALE: Purpose "owns the 8-phase compile pipeline"; `Compile.lean` runs 12 passes: `assignUIDs, resolveDecls, reclassifyIterSlots, checkReadRanks, checkDtypes, checkScatterNonlin, desugarStateScatter, lowerArith, finalizeScans, propagateStepMasks, schedule, route` (+ `desugarMultiWriters` inside collection/route). `LeanNCD.lean` header says both "seven" and "8 phases".
- STALE: "Pipeline Order" paragraph omits `propagateStepMasks` (documented only in the Code Map row; it runs in BOTH `compile` and `compileToScheduled`).
- STALE: "Import structure" line: `Compile imports Structural, Lowering, Elab`; actual `Compile.lean` imports `Structural, Lowering, MaskPropagation, StateScatter, Elab`. `Collect`, `MaskPropagation`, `StateScatter` and `Pipeline/Types` ordering are not in the chain (`StateScatter -> Structural`, `ScheduledValidation -> Collect`, `Collect -> RouteFragments`).
- STALE: Pitfall "`unifyAxes`, `Exec/Context.lean`, and the `*_eq_old` scaffolding are deleted": fine but dead reference to a nonexistent file (`Exec/Context.lean`); `Exec/` has only `Uid.lean`.
- STALE (internal): Contracts "`Class 6 ... splitNonlins survives only as regression comparator`" fine; "Scatter into a scan state ... record sections 37-43 and 45" - section 44 (batched CTC) is not state-scatter; fine but fragile numbering.
- MISSING: `Traverse.lean`/`TraverseAxes.lean` yes present; `Pipeline/` has 9 files and no node (4406 lines) - it is documented inside the DSL node as a table, which is why this file is 118 dense lines; a `Pipeline/AGENTS.md` split is the natural fix.
- NOISE: "Observed precedence in `validateScheduled`", "Anonymous `⟨decls, stmts, env, extNames, seeds⟩` literals need the fifth field", each Contracts bullet carrying dates (`since 2026-11-26`) and slice names (S2a, S3b, B5c, F3-b).
- Code Map rows for `Ast.lean`, `Collect.lean`, `ScheduledValidation.lean` run 800-3700 chars: unreadable as table cells.

### Eval/AGENTS.md (95 lines)
- Verified: all 15 `Eval/*.lean` files appear in the Code Map; Portfolio files (`KnownGapTest`, `RejectTest`, `ScatterNonlinRejectTest`) exist; 3,832/17-case corpora are real.
- STALE: Public API `evalScheduled` row: a ~2400-char sentence listing execution order; any reordering silently stales it; also claims about `PropertyOracle` live in DSL AGENTS too (duplicated).
- STALE (cross-doc): root AGENTS Pitfall says scatter extents "converge on the stride-aligned rule"; Eval AGENTS says "Do not add a second extent formula", consistent; fine.
- NOISE: fix hashes (`fc10d70`), "S3a deleted `ScatterOpts` and `CollisionReduce`", "reference-alignment slice" history.
- MISSING: `Plan/` pointer is correct; no mention that tests under `test/Eval/PropertyOracle/` exist (the independent oracle, 3 cites).

### Eval/Plan/AGENTS.md (125 lines)
- Verified: 19 files and the Code Map rows are 1:1 with `LeanNCD/Eval/Plan/*.lean`; `Executable.lean` is not imported by `LeanNCD.lean` (only via `test/Eval/Plan/ExecutableTest.lean`).
- STALE/BOUNDARY: Purpose says "Does not own: the JAX code generator (`experiments/jax_bridge/`)" yet one Contracts bullet is a ~55-line spec of the JAX emitter and Python runtime tables (`_TROPICAL`, `_STATE_INIT`, `scatter_mode="fast"`). Duplicated in root AGENTS line 376 and jax_bridge README. Move to the README; keep only what constrains `Executable.lean`.
- STALE: "Current binary32 boundary" bullet points at `f32c_evalplan.md` §1.2 (historical plan) as the source of "what remains refused".
- STALE-RISK: "Nine match sites" for `WriteRowKind` exhaustiveness: count is a measurement taken at one date (13 `WriteRowKind` mentions in `Scan.lean`, 4 in `Compile.lean`, 19 in `ScanTest.lean` today); verify or drop the number.
- MISSING: `ScanCompileTest`, `CtcExampleTest`, `ScanJaxGateTest` not mentioned (test list); no `Scan`-section for state scatter beyond "StateWriteMap"; `StateScatter` desugar is in DSL, fine.
- NOISE: the "`(c)` cell" pitfall, "Don't delete producer-less constructors", slice IDs F32-C/S3b T7.

### Semantics/AGENTS.md (262 lines; one "Current artifact" section of ~240 lines, no Code Map)
- Verified: every file in `Semantics/*.lean` and `Semantics/Source/*.lean` is named somewhere in it (checked by name), `Semantics.AxiomAudit` exists.
- STALE: "Slice 4's follow-ups are merged and pushed through `e9ae73f1`" (git-state sentence, will rot); "S2a, landed, merge 7a551faa" same.
- STALE (structure): no file-level map for `Source/` (22 files, 7210 lines) or `Semantics/Plan/ScanHistory/` (12 files, 2115 lines); `ScanHistory/Operator.lean` is mentioned by no AGENTS file.
- STALE: "Semantic exploration" row in root AGENTS says "prior spike retains its non-default target" (`SemanticCoreSpike`): true (lakefile), but that spike imports `LeanNCD.Bridge.Realize`, contradicting the Bridge doc.
- NOISE: lines 132 (609 chars), 180 (475 chars) hold per-slice sort rules (S3b-ii coercions, S3b-i tropical) that belong in `additive_s3b_record.md`; "Scope" section re-states "Plan layer ... slices 1-5" a third time (lines 10, 255, and Plan/AGENTS).
- Counts: "516 fixtures (239/277)" is in both Semantics and Plan AGENTS; `Plan*Test.lean` = 18 + `PlanFixtures` = 19: matches; manifest counts 20/15/9/10/10/32: match the JSONs (verified).

### Semantics/Plan/AGENTS.md (57 lines)
- Verified: 11 base modules + `ScanHistory` umbrella; manifest sizes; fixture module counts.
- STALE: "Plan: `plan_layer_plan.md`; current slice: `plan_layer_slice5_...`" (slice 5 landed 10-15; "current slice" wording stale). `ScanHistory/Operator.lean` not described in the Code Map row (only "independent history; typed `RegisteredF`").
- MISSING: no list of the 12 `ScanHistory/*.lean` files.
- NOISE: "Mutation manifests: ... all 64 controls are verified ..."; buffer-fixture-probes paragraph (belongs next to the script).

### Cross-cutting facts for these nodes
- Directories with real code and no AGENTS node: `DSL/Pipeline` (9 files, 4406 lines), `Semantics/Source` (22, 7210), `Semantics/Plan/ScanHistory` (12, 2115), `Core, Mixins, Props, Seam, Grothendieck, Exec, Instances` (7 dirs, <170 lines each, covered by one root-AGENTS paragraph, accurate: Core 168, Seam 159, Exec 159), `experiments/indexed_execution` (139 files), `test/` (225 files, 220 Tests globs; layout documented only via Eval AGENTS and `docs/test_portfolio.md`).
- Total AGENTS volume: 183 KB across 11 files; 17 table cells or lines exceed 1500 characters.
- Root `LeanNCD.lean` header (the root AGENTS names it the "overall architecture" entry): says "seven transformation phases" and "compile (8 phases)", "`realize` [body deferred]", "`Bridge` realize/agreement bodies" among sorries, `Numeric` ℕ, and does not mention `Semantics/` (Source, Plan), `Eval/Plan`'s JAX phase, or state scatter.

## Misc findings that feed the (already decided) root-AGENTS rewrite
- Pitfall "A checked-plan scan `where=` mask can't see the live scan axis ... compiles and runs silently wrong" (root AGENTS line 403) is CONTRADICTED by newer code and docs: `lowerMaskPredicate` now takes `contextUids` binding the enclosing scan axes to the live step (`Eval/Plan/Compile.lean:701-704`, `maskContextRank`, step-aware masks landed 2026-11-27, DSL AGENTS). Delete or rewrite.
- Entry-point line 374 and Never-list say "the twelve tracked `spikes/Axis*Probe.lean` files"; tracked are 6 probes + 6 `.output.txt` + `BrNF.lean` = 13 (line 373 phrasing "twelve probes (... plus their .output.txt captures)" is a miscount of files vs probes).
- Lines 5-136 describe `experiments/indexed_execution` and sit under the heading "Doing slice work here: two skills"; the skills table is at lines 138-145.
- Missing from root AGENTS: a build-target table (`LeanNCD`, `Tests` default; `JaxExperiment`, `SemanticCoreSpike`, `IndexedExecutionExperiment` non-default), a `scripts/` table (9 scripts), a `test/` layout row, which `docs/` tree is meant.
- Verified correct: all links from root AGENTS into `../papers/...` resolve; small-subsystem sizes; `admitSourceAffine`, `compareMixedSource` (test-side), `TropicalDir.mem_all`, `physicalizeForRoute`, `LHSSlot.outExtent` exist.

## Recommended cleanup order (value / risk)
1. Fix wrong claims (no moves): root pitfall about `where=` masks; Bridge/Acset/Base/DSL stale lines above; `realize.md` and `SORRY_INVENTORY.md` replaced by a current 14-row table; `AGENTS_REFERENCE.md` broken link; `jax_evalplan_architecture.md` "not adopted" banners; `leanncd.md` stray header. Risk: none (no reader).
2. Delete zero-reader machine artifacts in `papers/semantics/*_artifacts` build logs (~40 MB) and `papers/**/full*build*.log`: verify with `git grep` for each filename; no script reads them. Reversible via git history.
3. Archive HISTORICAL families to `papers/archive/` or `papers/history/` while leaving manifests and records named by AGENTS/code in place; update the 19+~30 comment citations listed in (a). Do NOT move any `*mutations*.json` without editing `mutation-impact.py:161`, `buffer-fixture-probes.py:177`, the selftest and `.claude/skills/slice-plan/*`.
4. Index: extend `papers/semantics/README.md` (and a new `papers/README.md`) to list only surviving records; split `jax_scan_record.md` into contract + log.
5. Owner questions: Naperian docs (unbuilt Track B), `code_walkthrough.md` refresh or retire, `copilot_code_analysis.md` (2 comment refs), the 2 `IndexedRankedWitness*Audit` modules outside globs, whether `MiniTensorLogic.lean` should build, root `docs/superpowers` vs `leanncd/docs/superpowers`, pdfs/exec_summary.html.

Not verified: that every `old` string in the 87 manifests still matches (needs `mutation-manifest.sh --check`, which reads the tree but I did not run it); semantic accuracy of sections of `eval_ir.md`/`wave_f_capability_manifest.md` against current code (only banners and structure checked); contents of the ~340 per-slice records under `papers/semantics` (classified by name/family, banners and inbound refs, not read).
