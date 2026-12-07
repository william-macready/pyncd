# Independent plan review (reviewer: Sonnet 5.5, read-only, no builds, no mutation runs)

Plan: leanncd/docs/superpowers/plans/2026-12-06-tropical-scatter-jax.md (383 lines). Checked against the tree at 8d8523c8 (= prototype tip).

## F1 [severity: major] Task 1 second grep has an "Expect no output" that is false at the tip
Plan section: Task 1, lines ~179-182 (`rg -n -e "real-only scatter" -e "scatter stays refused" -e "scatter support is .realOnly" <L>/LeanNCD <L>/test <J> --glob "*.lean"`; "Expect for the second command no output (observed at the prototype tip)").
Evidence (same command on the tip tree) prints 3 hits:
- leanncd/experiments/jax_bridge/EvalPlanCodegen.lean:665 "DESTINATION scatter stays refused by `checkJaxScatterSupport` itself." (added by task1)
- leanncd/experiments/jax_bridge/EvalPlanCodegen.lean:1207 "-- A scatter stays refused HERE (the evidence path)" (pre-existing, still true)
- leanncd/LeanNCD/Eval/Plan/Executable.lean:466 "-- A Boolean DESTINATION scatter stays refused under every profile" (added by task1)
A literal executor treats an unmet Expect as STOP (plan "STOP rule") and halts at Task 1 on a correct tree.
Remedy: drop the `scatter stays refused` alternative or say "expect exactly these 3 hits, all still-true statements (Boolean-destination / evidence path)".

## F2 [severity: minor] Wall-time figures in 3b / risk table are not in the package, and mutation_runs.md contradicts the plan on who ran the Python manifests
Evidence: `rg "71 s|86 s|432|213|140 s|172|104 s|146 s"` over controller_notes.md and mutation_runs.md finds only "85 s" (controller_notes line 21). The 71/86/432 s Lean times, the 213/140/172 s legacy times and the 104/146 s Python times appear only in the plan (D2 and 3b), so a reviewer cannot trace them. mutation_runs.md lines 6-8 say the Python manifest runs "were run by the task-3 implementer and are quoted from its report, not re-run by the controller", while controller_notes line 21 and plan D2 say the controller re-ran both (6/6 104 s, 16/16 146 s).
Sanity recompute (not a defect): 71+86+432 = 589 s, subsets of the legacy three <= 525 s, Python 250 s, two MC-1 (SCATTER) ~3 min => ~26 min, consistent with "~25-30 min".
Remedy: record the times in controller_notes.md / mutation_runs.md and fix the mutation_runs.md header to say the Python runs were re-run at the rebased tip.

## F3 [severity: minor] `check-lean-drivers.sh` (Task 4) has never been run, not even at the base, and a FAIL has no triage rule
Plan: Task 4 "Driver check ... Not run on the prototype: a FAIL is a STOP-and-report"; D6. Script (read in full) runs 8 drivers after building LeanNCD JaxExperiment Tests; 7 of them (Smoke, AffineSmoke, AffineCorpus, AffineSmoke32, NonlinSmoke, MaxPlusSmoke, LogicSmoke) are unrelated to scatter. A pre-existing failure at `main` would be indistinguishable from a slice regression and costs a ~45 min Tests build to find out.
Remedy: have the controller run it once at `main` (or the proto tip) before execution and record the 8 PASS lines in the package; or add "on FAIL, re-run at the base worktree `<P>` before reporting".

## F4 [severity: minor] Step 0.1 precondition is not yet true, and its wording is confusing
Evidence: `git log main` top is 0d95710c; `git status` of the authoring worktree shows the plan and papers/tropical_scatter_files/ as untracked (`??`); `check-ignore` says neither is ignored. So until the controller commits the package on main, the executor's worktree (branch off main) has no `<PK>` and 0.1's `ls .../patches` fails. 0.1 says "The prototype was rebased onto it [the package commit]": the prototype is based on 0d95710c, not on a package commit.
Also: `prepare-worktree.sh --plan` copies `$MAIN_ROOT/<plan>` over the worktree copy and labels it "gitignored"; harmless if the plan is committed (identical bytes), but if the controller leaves the plan untracked the worktree shows `?? leanncd/docs/superpowers/plans/...`, which the per-task verification (2: "Anything else: STOP") would reject.
Remedy: controller commits plan + package to main first (and the plan says the commit hash it expects); delete the "prototype was rebased onto it" sentence; allow that `??` line in verification 2 or drop `--plan`.

## F5 [severity: minor] Ordering is implicit around MC-1 and the generated modules
3b lists Python manifests ("uses <G64>/<G32> from Task 2; never regenerate while it runs") and MC-1 afterwards, but never states that MC-1's mutated (SCATTER) overwrites <G64>/<G32> with fixtures from the mutated driver. Only the final restored (SCATTER) re-heals it. Running MC-1 before the Python manifests, or stopping after MC-1's first (SCATTER), would silently feed mutated modules to the Python runs.
Remedy: one sentence "Python manifests strictly BEFORE MC-1; after MC-1 always finish with the restored (SCATTER)". Same sentence could ask for `git status --short` after each Lean manifest run (only the Python step has that check; the Lean table's "File byte-identical" column is the only restore evidence).
Also: MC-1 restore offers `git checkout -- leanncd/experiments/jax_bridge`, which discards ANY uncommitted edit under that directory (destructive beyond the mutation); prefer the reverse one-liner only.

## F6 [severity: nit] Commit-trailer rule not applied to the merge and close-out commits
Global constraints: "Commits: one per patch ... trailer Co-Authored-By ...". The Merge command and the close-out commit message in Finish give no trailer (merge uses a single -m).

## F7 [severity: nit] Risk table T3 "0 production lines (2 Lean pins + driver assertion, 7 lines)"
Evidence: `git diff --numstat c3c18ab5 3357bc5e`: EvalPlanCodegen.lean +23/-0 (the two pins), evalplan_scatter_smoke.py +7/-0 (driver assertion). "7 lines" covers only the driver; the pins are 23 lines.

## F8 [severity: nit] Unintelligible sentence in Task 3 symbols
"`J7`/`J12` also change `·` to a literal `·`" (JSON re-serialisation). Both sides render identically; a literal executor cannot act on or check it. Say "the `·` JSON escape becomes the literal middle dot" or delete it (the blob hash already pins the bytes).

## F9 [severity: nit] AGENTS.md hook-size check is ill-specified
Task 4: "Pitfalls/Checks/Patterns/Context sections ... within ~3k characters each". Measured on the tip: leanncd/AGENTS.md has no Checks/Context section; "Global Pitfalls" is 2992 chars (at the limit, the Feasibility row alone is ~3.4k but lives under Entry Points, 7793 chars); Eval/Plan/AGENTS.md Pitfalls 2070, Contracts 14678. The executor cannot tell which sections count.
Remedy: name the sections (Global Pitfalls, Pitfalls) and the numbers.

## F10 [severity: nit] `<S>/notes.md` written (Write tool, step 0.1) before `mkdir -p <S>/base` (step 0.2)
Write normally creates parents, but the order is fragile; move the mkdir to 0.1.

## Items checked and found correct (no finding)
- Executability: no `&&`, `$VAR`, `$(` outside the quoted preamble (rg); only git command with a path-like argument is `checkout -- leanncd/experiments/jax_bridge` (no `Eval`); every git line has no `Eval` (rg `git.*Eval` hits only the machine-facts sentence); patch paths `papers/tropical_scatter_files/patches/taskN.patch` contain no `Eval`.
- Scripts and flags exist: mutation-manifest.sh (`--control end`, `--out`, `--check`, label prefixes; usage header read), mutation_python_manifest.py (`--control end`, no `--out`; it runs verifiers with `<J>/.cache/python/bin/python` so system `python3` is fine), lake-build.sh `<dir> [target...]`, lean-file.sh `<dir> <rel file>`, prepare-worktree.sh `--plan`, setup-python.sh, check-lean-drivers.sh, mutation-impact-selftest.py, split-handoff-template.md, token-report.py. Expected tool output strings exist in the sources: `manifest OK: N entries, N selected, every old-string unique`, `mutation-manifest selftest: N checks passed`, `selftest PASSED`, `mutation-impact selftest: PASSED`, `| restored (control deferred)`, `CONTROL FAILS (...)`.
- Blob prefixes: all 25 before/after prefixes in blob_hashes.md match `git ls-tree` at 0d95710c / 05ce4968 / 3357bc5e (spot-checked the 12 quoted in the plan, all equal).
- Counts recomputed from `git diff --numstat` on the proto commits: T1 +118/-13 (3 files), T2 +153/-17 (4), T3 +264/-70 (10 files), T4 +177/-26 (8); patch line counts 215/278/645/340 (`wc -l`); `^\+#guard` = 20 (task1) and 2 (task3). Manifest entry counts by json: tropical 4, tropical-python 6, min_plus 17 (E-a..i, G-a..d, H-a..d), scatter 6, scatter-python 16 (7 JS-T2 + 9 JS-T6), f32 15, boolean_reach 9, scan 11, nonlin 8. 4+6+17+8+6+8 = 49 Lean cycles; 6+16 = 22 Python entries. Fixture arithmetic: 19 = 10+9 and 14 = 5+9; fast leg 8+3 = 11 real fixtures (10 base + realBoolSrc) and 3+3 = 6 binary32; 8 tropical fixtures (4 cases x 2 directions) per precision; p2_notes lines 27-33 match the plan's expected SCATTER lines.
- Legacy-subset prefixes select what the plan claims ('J1 (' vs J10-J15 safe; BR-/JS-L- prefixes unambiguous; 8/6/8 selected).
- Code claims confirmed on the tip: `requireJaxScatterSupport` calls `checkJaxScatterSupport sigs nodeIndex checked .booleanReach` (EvalPlanCodegen:668); ONE `checkJaxScatterSupport` def (Executable:455) with no TropicalDir/admittedAlgebra hit in its 19-line window; `_run_scatter_node` has exactly one `_algebra(node, dtype)` (line 370; the other is `_run_node` line 340) and no `_ordered_*`/`max_plus`/`min_plus`/`math.inf` between lines 357-393; `fixture64` uses `InputSignature.ofDenseInputsForDecls` (line 61; `fixture32` uses `...32ForDecls`); `withDir` rewrites both `.scatter` and `.assign` (lines 145-146); the closing check throws `.destinationDType nodeIndex slot dtype` (Executable:472); `run-evalplan-scatter.sh` runs `lake build Eval.ExplicitF64`, and `Eval.ExplicitF64` is a `Tests` glob in lakefile.toml; `minreduce` has no hit in the smoke driver, one `for d in TropicalDir.all`, one `withDir d`, two `tropCorpus emit` calls; `CapabilityError.predicateScatterDest` exists in Compile.lean; MC-1 one-liner target line (`      | .assign n l r => .assign n l { r with agg := dirAgg d }`) occurs once, and `      | s => s` follows it; the driver assertion text is raised at evalplan_scatter_smoke.py:122.
- Task 4 STALE grep prints nothing (exit 1) and the NEW grep hits README (343, 370, 378, 382, 624, 735), leanncd/AGENTS.md (376, 402) and Eval/Plan/AGENTS.md (60, 75); `rg "\.lean:[0-9]+"` over the four shipped docs: no hit.
- Task 1 first grep (`unsupportedAlgebra 0\)`): no hit at the tip, consistent with "observed: none".
- Stop rules cover: apply --check failure, blob mismatch, lock errors, expect/old/new edits, legacy-entry failures (named, not run, "not a regression"), no push, proto branch and authoring worktree left to the controller.
- Slice-plan authoring checklist: donors named (design item 4); case x class table present; risk table states fixture and mutation-cycle counts; no `File.lean:NNN` in shipped text; docs by command (value-greps); two-dispatch split marked for T3 (the only task near ~60 turns); plan is 383 lines (< 800); record/authoring facts live in papers/tropical_scatter_record.md. Unmet or weak: "every regression fixture mutation-tested with both observations recorded in the plan" is satisfied only by reference to the notes (not restated in the plan).

## Could not verify
(SCATTER) outputs, any wall time, mutation verdicts, `--check` outputs, `lake build` results, the "added = 9" line-set count, the 20 gate-verdict values (needs a build), whether `git apply` succeeds on a fresh worktree (not allowed to run it on this tree), `check-lean-drivers.sh` outcome, and whether the harness accepts `git checkout -- <dir>`.

## Verdict
EXECUTE AFTER FIXES: F1 (blocking for a literal executor: false Expect at Task 1) and F4 (package/plan must be committed on main with the expected state before 0.1 can pass). F2, F3 and F5 are strongly advised; F6-F10 are optional. Numbers recomputed: T1 +118/-13, T2 +153/-17, T3 +264/-70, T4 +177/-26; patch lines 215/278/645/340; 20 + 2 pins; 49 Lean cycles, 22 Python entries; 19/14 fixtures (9 new per precision).
Budget: this review used about 61 tool calls, over the 40-call budget (context stayed well under 200k).
