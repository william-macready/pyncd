# LN-7 plan review 1 (lens: FIDELITY) — findings

Plan: `docs/superpowers/plans/2026-12-26-ln7-jax-input-signatures.md` (268 lines). Base `91cfcac04`.
Checked: `git apply --check` of T1, T2, T3 each on base: all three pass (T1 7 files; T2 2 files; T3 1 file). T2 and T3 both
touch `evalplan_affine_smoke.py` (different hunks; T3 also passes on base) — plan never claims they are disjoint.

## F1 (Important) Baseline-log comparison instruction is false as written (T3 step 3)
Claim: "ignoring timing lines; the only expected difference is the added `input signatures: ...` line in the affine log.
Any other difference: STOP and report."
Evidence: baseline `/Users/williammacready/code/python/pyncd/leanncd/jax_emit/.cache/baseline/run-evalplan-affine.sh.log`
was captured 2026-12-23 (line 3) in `pyncd.worktrees/jax-runner-baseline`. It has NO `positional arity: missing/extra
inputs refused, ...` line (rg finds none in the baseline dir); that print was added by commit `e8b4355d6` (2026-12-25).
Line 704 also embeds the baseline worktree path (`Generated /Users/.../pyncd.worktrees/jax-runner-baseline/... with 20
fixtures`) and lines 1-703 are lake build output (info lines with `Replayed`, `Build completed successfully (18828 jobs)`).
So the executor will see at least TWO non-timing differences (arity line, path line) plus build noise, and the
STOP rule fires falsely (or is ignored).
Fix: say "compare only the python-driver tail (from the `Generated ... with N fixtures` line); expected differences: the
worktree path in that line, the `positional arity` line (added since the baseline), and the new `input signatures` line".
Re-derive the same for the other six logs (nonlin/scatter/logic print paths too).

## F2 (Important) Golden check: wrong expected string, wrong fallback (T1 step 4)
Claim: "`golden.sh check` must print `DIFF: 0` against the patched baseline"; if it prints any difference, `capture` and
expect 8 changed lines.
Evidence: `leanncd/golden/golden.py:63-65` prints `golden check: EMPTY DIFF (N hashes)` when clean and `golden check: DIFF: K
changed, ...` otherwise; there is no `DIFF: 0` line. Global Constraints and the close-out use the right wording (EMPTY).
With the T1 patch's baseline a clean run is `EMPTY DIFF (3907 hashes)`; an executor reading step 4 literally either
fails to match, runs `capture`, sees `git diff --stat` empty, and hits "Any other count: STOP".
Fix: "must print `golden check: EMPTY DIFF (3907 hashes)`; any `DIFF: K changed` line means the patch's hashes are stale: STOP".
Also state the cost (`check` is ~4 min warm per FINDINGS (vii); it runs all 8 drivers).

## F3 (Important) No fixture distinguishes "input slot" from "input position" (index/locator checklist item)
Claim (record, "Index/locator/order fixtures distinguish readings"): real-graph loop reshapes each input in turn.
Evidence: the real positional graph in the generated module has `"input_slots": [0, 4], "input_shapes": [[2], [2]]`
(`.cache/generated_evalplan_affine_smoke.py`): both inputs have the same shape, so reading `tensorSigs[position]`,
`tensorSigs[slot]` or either input's shape gives the same record. The three Lean `ntRender` fixtures each have the single
input at slot 0 / position 0; the `PlanRec.encode` guard is a literal record (no lowerer); the new named binary32 guard
(T1, last hunk) only pins the prefix `"storage": "float32", "input_shapes": [[` (any one-element nested list passes; the
plan says it pins "its input shape"). So a `lowerInputShapes` mutant that indexes by position, or by the wrong slot, or a
named lowerer that fills the wrong shape, survives L1-L3 and M1-M4 (L3 is killed only by `[]` vs `[[`).
Fix: add one fixture with two inputs at slots whose signatures differ (e.g. input slots `[0, 2]`, shapes `[2]` and `[3]`,
slot 1 a third shape) to the Lean pins (positional AND named) and as a manifest mutant `tensorSigs[slot]?` ->
`tensorSigs[pos]?`; the Python real-graph loop then also tests something. Without it, soften the verification-table claim.

## F4 (Important) The affine-corpus runner consumes the changed records and is not run
Evidence: `leanncd/jax_emit/run-evalplan-affine-corpus.sh` + `evalplan_affine_corpus.py` (calls `rt.run_named` on the full
corpus, line 100/102, also under `jax.jit`) exists; one of the 8 recaptured hashes is `jax/evalplan_affine_corpus.py`.
T3 step 3 lists 7 runners (affine, affine32, scatter, logic, maxplus, einsum, nonlin) and the baseline dir has 7 logs;
the corpus runner is in neither, and `full-build.sh` only echoes a note about runners (line 109), it runs none. The corpus
is the widest test of "can a valid program now be wrongly rejected" (the whole-branch lens in T3 step 6).
Fix: add the corpus runner to T3 step 3 (capture a base log first, or state it has no baseline and only exit 0 is checked),
or state the omission and its reason (cost unmeasured).

## F5 (Important) Guide requirement "pins in both precisions" is unmet and not listed as a deviation
Evidence: `docs/refactor_fix_guide.md` LN-7 Plan: "Pins: zero-node and same-element-count wrong-shape cases alongside a
numerical contraction in both precisions." The committed pins (T3 patch, `check_input_signatures`) are float64 records
only; the only binary32 call is a REFUSAL on a binary64 record. The accepted `float32` record + `float32` call exists only
in `probe.py` (P3 neighbour), which is not shipped as a test. Mutants M1-M4 do not touch `_STORAGE_DTYPES`; a wrong
float32 arm (`"float32": jnp.float64`) is killed only by the affine32 runner, not by any pin or manifest entry. The plan's
"Deviation from the guide" lists only the single-dtype column.
Fix: add one accepted binary32 record/call neighbour to `check_input_signatures` (the smoke is float64-gated, so jit-free
`jnp.float32` zero tensors work, as in the refusal pin) and an M5 `_STORAGE_DTYPES` mutant; or list the gap under Decisions.

## F6 (Minor) Count errors in the risk table / T3 text
- T1 "6 re-pointed `#guard`s": the patch re-points 7 (f64OneNodeRaw guard 1078, three `ntRender` text guards, retag guard,
  `PlanRec.encode` guard, `ScanAffineEmitTest` (b) guard); L1's "8 guards" = 7 + the new f32 guard, consistent with 7.
- T3 "10 assertions (7 refusals, 3 accepted neighbours)": the function has 3 accepted calls and 5 explicit
  `expect_refusal` + the real-graph loop (one refusal per input). `observed.md` repeats "7 refusal pins". Say "5 + loop".
- "Each refusal has its accepted neighbour on the line above": true only for 2 of 5 (the empty-buffer refusal's
  neighbour is a different record, the binary32 and `named under jit` refusals sit under another refusal).

## F7 (Minor) T1 step 1 "pins red before" is imprecise
The three weakened guards (`f64OneNodeRaw` guard, `ntRender` retag guard, `ScanAffineEmitTest` (b) guard) compare against
`.map (·.replace "float64" "float32")`; at base the text has no such token so the replace is a no-op and the guards stay
GREEN. Only the three exact-text `ntRender` guards, the `PlanRec` literal and the new f32 guard go red. The step's
STOP-if-green rule still works, but "errors at the re-pointed `#guard`s" is wrong for 3 of 7. (Disclosed as not observed.)

## F8 (Minor) Live-manifest statements contradict each other
Global Constraints: "With T1-T3 applied exactly one fails: J12 ... T1's patch carries the re-anchor". If T1 carries the
re-anchor, zero fail after T1. The record's "28 green, 1 failing" was measured before the re-anchor was added to the
patch; "29 green" on the shipped patch set is not in the record's "Not measured" list (step 6 expects it). Also "No other
live manifest anchors in the touched Lean files" is literally false: `live-expects.json` anchors BR-T2-*/JS-L-* in
`ScanAffineEmitTest.lean` (92-318) and J10-J15/JN-T1-* in `EvalPlanCodegenTest.lean` (max 1814). The conclusion holds
(verified: all T1 edits above those lines are line-neutral: hunks 10->10, 8->8, 7->7, 20->20; the +7 hunk is at 1899, past
the largest anchor 1814; J12 +9 +1 = +10 -> 1094:25, base line 1084 col 25 is `rfl` in `, aggregated := rfl }`).
Fix: reword; add "check-live-manifests on T1 as shipped" to the measured list or to T1 step 6 as observed-pending.

## F9 (Minor) Hygiene gate step is moot
T1 step 7 "`check-hygiene.py` green (a comment-only change may need `--update`)": `check-hygiene.py` counts only
`LeanNCD/**/*.lean` (line 87); T1 touches only `jax_emit/` and tests. Drop the sentence or say "no LeanNCD/ file touched".

## F10 (Minor) Docs step details (T3 step 4)
- `rg -n "Fast mode"` has two hits (366 `**Fast mode**` paragraph, 382 mid-sentence); the 366 paragraph sits in
  `### Scatter steps`, so a record-wide contract lands inside a scatter section. The AGENTS row text says "README section
  Input signatures" but it would be a bold paragraph, not a heading. Suggest a heading under
  `### Current rendering and evidence boundary` (README 226) or `## Ordered affine reference` (140) and anchor the row to it.
- `refactor_program.md` has no `boundary batch`/`LN-6` hit (checked): "append under the last stage heading" is vague;
  name the heading.
- "set the LN-7 row to Done with the merge commit": the hash does not exist when T3 is committed (merge comes after).
  Say "Done on branch worktree-ln7-jax-input-signatures; hash added in a docs commit on main after the merge".
- The claim "`rg -n "3907" leanncd/docs` hits only history rows in `refactor_program.md`" is false (also `design_rules.md:185`
  E2 row, `getd_audit.md`, `h2_probes.md`, `plan_ir_design.md`, `lean_architecture_reassessment.md`); the value stays 3907 so
  nothing needs editing, but the sentence should not claim the grep result.

## F11 (Minor) Shell shape and file handling
- Preamble says "absolute paths" but the steps use relative `leanncd/golden/golden.sh`, `bash leanncd/scripts/...`,
  `git apply papers/ln7_files/...`, `leanncd/jax_emit/.cache/python/bin/python papers/...`: they only work with cwd = worktree
  root. Compound shell / `$VAR`: none in the steps (`<abs leanncd>` is a placeholder, fine; `git apply --include='...*Test.lean'`
  is a single quoted glob). Suggest writing literal absolute paths once in the plan.
- `papers/ln7_files/` and `papers/ln7_record.md` are untracked and no step commits them (other slices track `papers/*_files`,
  e.g. `papers/min_plus_jax_files`); the plan's Parked 4 needs them tracked. Add `git add` to the T3 commit.
- T2 step 3 "against the base runtime the pins are ACCEPTED" has no runnable command once T2 is applied (the base runtime is
  gone); cite `observed.md` instead of asking for a rerun.
- T2's commit is verified by one runner (affine) only; the other six runners first see the runtime at T3. Fine for
  bisecting only if stated.

## F12 (Minor) Unpinned defensive arm and record gaps
- `lowerInputShapes` `| none => throw (.bindingSlotOutOfRange ...)`: no test reaches it (checkPlan already bounds input
  slots?), so it is an unpinned error arm (design rule E1); either pin it with a raw-plan fixture or say it is unreachable.
  Note `bindingSlotOutOfRange`'s existing producers are the two binding sites (lines 402, 454).
- Record: "Paths `ls`-ed: final mechanical check below" and "Live plan <= 800 lines: see final check" point at a check that
  is not in the file. (Done here: every path/script/log in the plan exists; plan is 268 lines.)
- Record budgets are estimates ("~100 turns", "~50 turns", "~227k subagent tokens"); Rule 6 says measure with
  `token-report.py`. FINDINGS says ~95 turns for the same dispatch; the record says ~100; the record says 25-minute nonlin
  runner, FINDINGS/plan say ~33 min. Authoring total vs the ~50M target is not stated.
- "Not measured" list should also name: `check-live-manifests` on the shipped T1 (F8), the corpus runner (F4), the six
  other runners at T2, and `golden.sh check` expected string (F2).

## Verified OK (evidence)
- All cited paths/identifiers exist: `PlanRec`, `PlanRec.encode`, `Block.encode` (extras between `input_slots` and `nodes`,
  PlanRec.lean:139), `renderShapeCheckLine` (EvalPlanCodegen.lean:399), `bindingSlotOutOfRange`, `StorageKind` doc comment
  on `bool` (Ast.lean:294-296), `Adapter.lean` `storageKindMismatch`/`InputBindingError`, `_require_dtype`,
  `run_assign` (736), `_run_scan_node` (609), `_run_term` empty-source branch (281), `check_positional_arity`,
  `run-evalplan-*.sh` (all 7 plus `-corpus`), 7 baseline logs, `.cache/python` symlink, `live-manifests.txt` = 29 entries.
- Script usage as written is valid: `lake-build.sh <leanncd-dir> [target]`; `mutation-manifest.sh [--check|--control end]
  <leanncd-dir> <manifest> [label-prefix]` (J12 prefix OK; `file` relative to leanncd dir); `check-live-manifests.py
  [repo-root]` prints `N listed, M green, K failing`; `mutation_python_manifest.py [--observe] [--control end] <manifest>`
  calls `<verifier> <precision> <module>` (matches the smoke's new optional PRECISION); `token-report.py <session-id>`.
- `git apply --check`: T1 on base OK (7 files, +57/-29), T1 `--include=...Test.lean` OK (2 files), T2 OK (2 files),
  T3 OK on base (1 file). Patch file sets match each task's prose. T1 touches nothing under `LeanNCD/`.
- Prose claims vs patches: "reads the plan's own tables" (`c.raw.tensorSigs`, `c.storageKind`); both lowerers fill both
  fields; the only 3 `PlanRec` producers are patched (rg); `storageName` and `lowerInputShapes` have no `| _ =>`, no
  `getD`, no placeholder; no existing owner of a StorageKind->string map (rg); `_require_signature` called by both entry
  points after `_require_dtype`; no `File.lean:NNN`, slice or finding IDs in any `+` comment (rg over the three patches; only
  the two J12 located-expect strings, which are gate strings). `LeanNCD.DSL.Ast` import is downward.
- Numbers: 3907 = 3897 + 10 JAX entries (hashes.tsv has 10 `jax/` rows; the patch changes 8), matches observed.md; 29
  manifests (counted); 1,097 = 234+516+347 (arithmetic); plan 268 lines; Rule 6 close-out line present; AGENTS row and README
  edits present as commands; the optional PRECISION argument is justified under Decisions 4 (Rule 14 satisfied).
- Manifest `expect`s: M1-M4 and the Lean L1-L3 strings are the recorded `--observe`/run results (observed.md, record);
  `old` strings L1-L3, M1-M4 occur once in the patched text by reading the + lines.

