> NOTE (controller, 2026-12-06): written against the ORIGINAL patches (base cf2fc7d5). The prototype was then rebased onto main 0d95710c and the patches and blob_hashes.md regenerated, so its findings about task4.patch not applying and the runtime blob are RESOLVED (see controller_notes.md and plan decision D1). review_plan.md holds the independent plan review and its fixes.

# Plan-writer notes (authoring dispatch b, 2026-12-06)

Plan: `leanncd/docs/superpowers/plans/2026-12-06-tropical-scatter-jax.md`, 382 lines. Written from artifacts; no code, patch,
manifest or other notes file was modified. The only repository side effect: `git apply --cached` into a SCRATCH index file
(`GIT_INDEX_FILE` in the session scratchpad) wrote loose blob objects; no ref, index or working file of the repo changed.

## Read
`controller_notes.md` (full), `blob_hashes.md`, `p1_notes.md`, `p2_notes.md`, `p3a_notes.md`, `mutation_runs.md`, `audit.md` (full);
patches by `rg -n "^diff --git|^@@"` then windows: task1 (all), task2 (all), task3 (lines 1-60, 60-325, 319-470, 471-645),
task4 (record hunk 215-340). Template `leanncd/docs/superpowers/plans/2026-12-03-min-plus-jax.md` (1-408 in three windows),
`papers/min_plus_jax_files/plan_writer_notes.md` (1-40), `.claude/skills/slice-plan/SKILL.md` (full), `split-handoff-template.md`.
Tree windows: `checkJaxScatterSupport` (Executable.lean), the pre-existing scatter-gate pins in ExecutableTest.lean,
`run-evalplan-scatter.sh`, `check-lean-drivers.sh` (head + run_driver lines), lakefile.toml (Tests globs).

## Discrepancies (reported, not fixed)
1. BASE DRIFT (load-bearing). `main` = `0d95710c`, three commits past the authoring base `cf2fc7d5` (zero-step runtime validation
   E1/E2: `189289a0`, merge `648e2bf4`, `0d95710c`). Main changed `evalplan_affine_runtime.py`, `README.md`, `test_portfolio.md`,
   `min_plus_jax_record.md` (and files the slice does not touch). Observed in a scratch index loaded from `main`:
   tasks 1-3 apply cleanly in order; every resulting blob equals `blob_hashes.md` EXCEPT `evalplan_affine_runtime.py`
   = `5d2a3f70d473a16ea023a08b2cc850fc98e18010` (not `c8677a4d9902`); `task4.patch` FAILS on `leanncd/docs/test_portfolio.md`
   (hunk at 355) and `papers/min_plus_jax_record.md` (hunk at 115): main added lines in their context. Main blobs:
   runtime `17a310d752b3`, README `9aaf42f00fbd`, test_portfolio `1e39912ae2c2`, min_plus_jax_record `a5701cf8eb65`.
   The plan's Step 0.3 STOPs until the controller regenerates task4.patch + its blob table (plan decision D1).
2. Combined runtime (main + task2) was never run. `diff -U0` prototype vs combined runtime: differences only in
   `_NONLIN_FNS`/`_check_fn`, pointwise/axiswise fn checks, `_check_slot`, `_bind_captures`, `_check_write_slots`, scan zero-step
   checks; none in `_algebra`, `_run_node`, `_run_term`, `_run_scatter_node`. Every Python mutant `old` in every
   `*mutations_python.json` has the same count in both files (only the known base-debt zero-count entries
   `BR-T3-iverson_admitted_in_maxplus-{64,32}`, `MAX-P-first_state_init-{64,32}`, `MAX-P-zero_init-{64,32}` are not 1).
3. controller_notes "~12 pins" for task 1: the patch adds 20 `#guard` lines in ExecutableTest.lean (`rg -c "^\+#guard"` = 20)
   plus 3 flipped inline guards in EvalPlanCodegen.lean; task 3 adds 2.
4. p3a_notes says the JS-T1-05 expect is "EvalPlanCodegen:3082"; the manifest says 3081. Not an error: the `#guard` is at
   3082 in the tree, and the JS-T1-05 mutant deletes one line above it (`requireJaxScatterSupport sigs nodeIndex checked`),
   so the mutated build reports 3081. mutation_runs.md shows it PASS.
5. Record prose (`papers/tropical_scatter_record.md`, "What landed" item 2) attributes the EvalPlanCodegen guard flips and the two
   appended pins to the runtime commit; in the patches the flips are task 1 and the two pins task 3. It also says "Three code
   commits and one tooling commit" while the code is tasks 1-2 and tooling task 3. Left as is (plan says so).
6. controller_notes: legacy entries "restored to their base text". Byte-wise, task3 still changes in `f32_jax_mutations_post.json`
   J7 and J12 `old`/`new` from `·` escapes to a literal `·` (JSON re-serialisation; same decoded string). J12 is legacy debt.
   Every other change in f32/boolean_reach/scan manifests is an `expect` remap of entries mutation_runs.md shows PASS.
7. The brief names "the three rewritten existing Lean manifests `min_plus_jax_mutations_post`, `semantics/jax_scatter_mutations_post`"
   (two names); task 3 rewrites five Lean manifests. The plan runs all five (legacy three as observed-PASS label subsets).
8. `rg --glob '!docs/superpowers/plans/**'` relative to an absolute search root did NOT exclude the plans dir in my run;
   the plan's command uses `'!**/docs/superpowers/plans/**'` (form not re-run; the only hit it must exclude is the historical
   plan `2026-11-28-jax-iverson-lift.md`, stated in the plan).
9. Pre-existing ExecutableTest comment at the old scatter-gate pins ("clone idScatter, change the compute algebra only (max-plus)
   and it is refused as `unsupportedAlgebra`") stays true: those pins call the gate with the default `.realOnly`. Not stale.

## Claims verified (command)
- Gate: one def + one production call with `.booleanReach`: `rg -n -e checkJaxScatterSupport -e requireJaxScatterSupport` (Lean);
  Read of the `checkJaxScatterSupport` window: no direction-specific code.
- Runtime: `rg -n` `_algebra\(node, dtype\)` (two hits: `_run_node`, `_run_scatter_node`); `_ordered_max|_ordered_min|"max_plus"|
  "min_plus"|jnp\.inf` hits only docstring/`_ordered_*`/`_TROPICAL`/`_algebra` lines, none in `_run_scatter_node`.
- Fixtures: `rg -n` in EvalPlanScatterSmoke.lean: no `minreduce`; one `TropicalDir.all` loop; `withDir d` once; two `tropCorpus emit*`.
- Entry counts via `json.load`: tropical 4, tropical_python 6, min_plus 17, jax_scatter_post 6, jax_scatter_python 16, f32 15,
  boolean_reach 9, scan 11.
- `mutation-manifest.sh --check`: `manifest OK: 4 entries, 4 selected, every old-string unique`; `17 ... 17`; `6 ... 6`.
- numstat: T1 118/13, T2 153/17, T3 264/70, T4 177/26; `wc -l` patches 215/278/645/340.
- Value greps (stale: only the historical plan hit; new: README 19/14 line and fast real-only lines, leanncd/AGENTS.md row).
- Paths `ls`/`rg --files`: all scripts named in the plan exist; `Eval.ExplicitF64`, `Eval.Plan.ExecutableTest` are Tests globs.
- Review-lens identifiers: `rg -n` of each `def` (all found; `renderScatterNode`/`renderAffineFields` are `private def`).

## Not verified (quoted from notes)
(SCATTER) output lines and times; every mutation verdict; MC-1 message; gate verdict list; `mutation-impact selftest: PASSED`
(read from the script source); `check-lean-drivers.sh` eight PASS lines (not run on the prototype either); the line-set `added` count.

## Budget
~53 tool calls (brief: <= ~50; slight breach, caused by the base-drift investigation: scratch-index apply, blob listing, runtime
diff, Python old-string counts). Context well under 220k.
