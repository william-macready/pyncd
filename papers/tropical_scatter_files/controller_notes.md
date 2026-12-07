# Controller notes for the Slice A plan-writer (2026-12-06)

Slice A = tropical (max-plus AND min-plus) scatter plus Boolean-source scatter on the JAX bridge. Slice B (Boolean DESTINATION
scatter) is explicitly NOT in this plan; it is planned only after A lands (CLAUDE.md Rule 13: one plan per slice).

## Process weight
FULL path (new capability, soundness surface, four dependent tasks). Authoring followed `slice-plan` section 6: audit
(`audit.md`), then prototype dispatches P1..P4 on branch `proto-tropical-scatter`, then this write-up from artifacts only.

## The four prototype commits (the executable truth; patches in `patches/`, blobs in `blob_hashes.md`)
| Task | Prototype commit title | Patch |
|---|---|---|
| 1 | jax: gate admits tropical and Boolean-source scatter (checkJaxScatterSupport takes a profile) | `patches/task1.patch` |
| 2 | jax: tropical and Boolean-source scatter in the ordered runtime; max-plus/min-plus fixtures from one TropicalDir helper | `patches/task2.patch` |
| 3 | tooling: tropical scatter mutation manifests, driver direction assertion; rewrite G-d and JS-T1/T6 for the profile-aware gate | `patches/task3.patch` |
| 4 | docs: tropical and Boolean-source scatter on the JAX bridge (README, AGENTS nodes, record) | `patches/task4.patch` |

Controller-verified: the four patches `git apply --index` in order onto base `0d95710c` and reproduce the prototype tree
exactly (same tree hash). The prototype was authored on `cf2fc7d5`; `main` then gained three zero-step-validation commits, so it was
REBASED onto `0d95710c` (two doc conflicts resolved keeping both sides) and the patches and `blob_hashes.md` regenerated. At the rebased tip
the controller re-ran the scatter runner (exit 0, 85 s, 19 + 14 fixtures bit-identical) and both Python scatter manifests (6/6 and 16/16). Notes of each prototype dispatch (observed values, mutation expect strings, commands, wall times)
are `p1_notes.md`, `p2_notes.md`, `p3a_notes.md`; the controller-run manifest results are `mutation_runs.md`.

## Decisions already taken by the owner (do not reopen)
1. Boolean sources: IN Slice A. Boolean destinations: Slice B.
2. Tropical `scatter_mode="fast"` stays REAL-ONLY (loud `ValueError`).
3. max-plus and min-plus share ALL code: the gate is one profile-aware call, the runtime reuses `_algebra`'s
   `reduce_op`/`reduce_id`, the Lean fixtures come from one `TropicalDir.all` loop. The plan must state this as a Global
   Constraint and make the reuse evidence a verification step (a diff or grep, not an assertion).
4. Contextful, unary-read, einsum/evidence scatter and a real source into a Boolean destination stay refused.

## Things the plan MUST say (each was learned the hard way during authoring)
- The audit missed three inline `#guard`s in `EvalPlanCodegen.lean` that asserted blanket tropical-scatter refusal; task 1 flips them.
  A task that moves a refusal boundary must grep for guards asserting the old refusal, in every file, not only the test tree.
- Writing a direction-parameterised fixture builder: a scatter-shaped statement is an `.assign` with an affine LHS slot until
  lowering, so a direction rewrite that only touches `.scatter` silently leaves every "min" fixture max-plus and the bit
  comparison cannot see it. Task 3 adds the driver assertion on each node's algebra; its mutation observation is by hand
  (neither runner can regenerate Lean fixtures), recorded as such, not as a manifest entry.
- Legacy manifest debt is NOT this slice's: `f32_jax` J8-J14, `jax_boolean_reach` BR-T2-*, `jax_scan` JS-L-e3/e5/c1, all of
  `jax_nonlin` had `EvalPlanCodegen` locators already 79-240 lines stale at the base. The slice leaves them exactly as at the base
  (an earlier prototype remapped them blindly by +3; that was reverted because it could not be proven). The executor must NOT
  "fix" them and must not read their failure as a regression. Only entries run with `--control end` and shown passing are remapped.
- Mutants run in place: never run a build while a manifest run has a source file mutated (one prototype build was invalidated this way).
  One manifest run at a time per worktree.
- `lake build Eval.ExplicitF64` was added to `run-evalplan-scatter.sh` because the fixture generator imports it.
- Each worktree needs its own Python venv: `bash leanncd/experiments/jax_bridge/setup-python.sh` (network).
- Cost reality: P1 ~107, P2 ~97, P3a ~92, P4 ~78 tool calls against a ~60 target; every prototype dispatch breached Rule 6's turn
  cap. The executor tasks should be sized by fixtures and mutation cycles (state both counts in the risk table): task 1 (gate): 1
  production edit pair, ~12 pins, 4 Lean mutants (L1-L4) and 4 existing-entry rewrites; task 2: runtime ~24 lines, 9 fixtures per
  precision, ~100 s per full run, 6 Python mutants; task 3 is manifests only. Consider whether task 3 must be two dispatches.

## Parked, to carry into the plan's "not done" section (details in `papers/tropical_scatter_record.md`, created by task 4)
Iverson factor in a scatter compute half (gate does nothing); `context_pos` on a scatter node (runtime never reads it);
real-destination Boolean-algebra scatter (gate admits under `.booleanReach`, runtime refuses); weak Python mutant P4; shadowed
scatter-add-count assertion in JS-T6-03/04; legacy manifest debt; gradients through tropical scatter untested;
`requireJaxScatterSupport` hard-codes `.booleanReach`.

## Machine facts for the executor
Worktree sessions refuse compound shell, `$VAR`, and git arguments containing "Eval"; `git update-index --refresh` before
`git apply --index` after mutation runs; no `timeout` binary; BSD `sed` differs from GNU; `.claude/settings.json` may show as
modified in a worktree: never stage it.

## Measured wall times (controller, warm worktree)
Lean manifests, full entry lists, `--control end`: tropical_scatter 71 s, jax_scatter_post 86 s, min_plus_post 432 s, f32_jax 213 s,
jax_boolean_reach 140 s, jax_scan 172 s (the plan runs only the observed-passing subsets of the last three). Python manifests at the
rebased tip: tropical_scatter 104 s, jax_scatter 146 s. Scatter runner 85 s warm (377 s cold, P1).

## Driver check, observed
`bash leanncd/experiments/jax_bridge/check-lean-drivers.sh` at the rebased tip (warm worktree): all eight drivers PASS
(EvalPlanSmoke, EvalPlanAffineSmoke, EvalPlanAffineCorpus, EvalPlanAffineSmoke32, EvalPlanScatterSmoke, EvalPlanNonlinSmoke,
EvalPlanMaxPlusSmoke, EvalPlanLogicSmoke), exit 0, 142 s. Lean side only; the Python verifiers are separate.
