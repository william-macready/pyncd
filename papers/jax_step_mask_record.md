# Step-aware `where` masks on JAX: slice record

Plan: `leanncd/docs/superpowers/plans/2026-11-27-jax-step-aware-masks.md`. Prototype evidence and patches:
`papers/jax_step_mask_files/` (`proto_report.md`, `patches/`). Lean side: `papers/step_mask_record.md`. Scope and owner
decisions: `papers/semantics/jax_step_mask_scope.md`. Technical record: `papers/semantics/jax_scan_record.md` section 30.
Executed 2026-11-27 on branch `worktree-jax-step-masks` (the plan said `jax-step-masks`; `EnterWorktree` prefixes
`worktree-`), base `82f9aa61` (local `main` with the plan package; production base `4f0d5859`). Controller: Claude
(subagent-driven). Owner decisions taken: OD-1 = A (ship the fast Python driver in T2), OD-2 = mutants once at the final
gate. Nothing was pushed.

## What landed

The JAX renderer no longer refuses a step-aware mask: it emits a stacked step-major `"include"` table plus a
`"mask_context_rank"` marker, and the Python runtime slices row `r` at step `r` (contract in `jax_scan_record.md` section 30).
Four fixtures (`kv_where`, `kv_slide`, and the `32` siblings) bring the nonlin differential to 67 binary64 / 58 binary32; the 65 / 56
existing fixtures render byte-identically. No LeanNCD library module changed, so there was no library rebuild.

| Commit | What |
|---|---|
| `7833349f` | T1: renderer + runtime + `ScanAffineEmitTest` pins (patch 0001) |
| `4f626601` | T2: four fixtures, Python pins, `evalplan_nonlin_stepmask_fast.py`, `exact` pins (13,0,1) / (15,0,1) |
| `e688d558` | T3: README, two AGENTS.md rows, scope note, Lean-slice record row, `backend_missing_functionality` wording |
| `67c350d3` | review fix: gradient pins over interior steps, marker validation, five negative cases, README sentence |
| `7180fbe5` | review fix: what the `smGridProg` pin actually pins (comment only) |
| `87e21357` | the two review findings files |

## Gates (controller, on the branch tip)

| Gate | Result | Wall |
|---|---|---|
| T1 baseline generation (before any build) | 65 / 56 fixtures | 37 s (plan said ~15 s; first run) |
| T1 `JaxExperiment` build | green, 8526 jobs | 18 s |
| T1 / G2 generation + `bytecmp.py` | `changed []`, 65 -> 67 and 56 -> 58 | 14-15 s |
| T2 fast differential, float64 / float32 | exit 0, bit-identical to Lean | 21.3 / 20.9 s (27.1 / 26.8 s after the review fix) |
| G1 `Tests JaxExperiment` (final, after the comment fix) | green, 8846 jobs, no error lines; `ScanAffineEmitTest` rebuilt | 4.9 s for the rebuilt module (total not timed) |
| `mutation-manifest.sh --check` (Lean manifest, patched tree) | `manifest OK: 6 entries, 6 selected, every old-string unique` | no build |
| G5a Lean mutants J1-J6 | 6/6 PASS, restored files byte-identical, tree clean | not timed |
| G3a full verifiers | 67 float64 within 1e-12/1e-14, 58 float32 within 1e-5/1e-6, both exit 0 | not timed (the first pair was killed on purpose after the review, see Deviations) |
| G3b `check-lean-drivers.sh` | "all eight drivers ran clean" | not timed |
| G5b Python mutants P1-P4 through the real `mutation_python_manifest.py` | 4/4 `PASS ... killed | restored` | not timed |

Not rerun after the last commits: G2 (`EvalPlanNonlinSmoke.lean` is unchanged since T2, so the generated modules are current).
The headroom numbers match the plan's agent-reported reference values (`kv_where` 9007x values; binary32 25.6x), re-observed by
the T2 executor and again in the full binary32 run.

## Review (two lenses, read-only, committed blobs)

Soundness (Opus): 0 Critical, 0 Important, 2 Minor, 6 Notes. Runtime/fixtures (Sonnet): 0 Critical, 1 Important, 5 Minor, 4
Notes. Full text: `papers/jax_step_mask_files/review_soundness.md`, `review_runtime.md`.

| Finding | Disposition |
|---|---|
| runtime F1 (Important): gradient pins read only `Yh[:, 5]`, so on `kv_where` they equal the UNMASKED gradient | FIXED `67c350d3` (loss over columns 1..5, non-vacuity gaps 0.340 / 0.596 / 0.278). Not shown to fail ON ITS OWN: the fixer's mask-dropping runtime mutant was killed first by the value pins |
| runtime F3/F4, soundness F6 (marker validation holes, no negative tests, README overstated) | FIXED `67c350d3` (validation before the `assign` branch; five negative cases; README). Still no mutant on the validation `raise` lines |
| soundness F5 (`smGridProg` pin would pass with the mask deleted) | FIXED `7180fbe5` (comment) |
| runtime F6 (dangling link to this record, symlink prerequisite) | FIXED here (this file) + README sentence on the two `.cache` symlinks |
| runtime F2 (numpy pins never the thing that kills; shared worker `axiswiseIncluded`) | PARKED, see below |
| runtime F5 (only a rank-1 masked shape runs) | CLOSED by the 2026-11-30 addendum of papers/jax_iverson_lift_record.md |
| soundness S rows 138, 141, 146, 147, 154 | accepted with the reasons in `review_soundness.md` |
| soundness S rows 150, 151 (marker without slicer / wrong-length table untested) | now PINNED by the negative cases |
| soundness S row 152 (marker value) | now validated as an int >= 1; still not cross-checked against the table width (accepted, the length check is independent) |
| soundness S row 153 (two step-aware nodes in one step block) | accepted; `id(node)` keys cannot collide, no fixture has two |

## Parked (one-line cost each)

| Item | Cost |
|---|---|
| A mutant in the shared worker `axiswiseIncluded` (`LeanNCD/Eval/Plan/Nonlin.lean`) to show the numpy pins and the table-equals-definition assertion can fail | 1 dispatch + a ~6 min library rebuild |
| A fixture with a masked shape of rank above 1 (for example `[heads, s]` under one scan axis), so the row-major row order has a runtime witness | 2-3 dispatches. CLOSED, see papers/jax_iverson_lift_record.md addendum 2026-11-30 |
| A zero-step scan with a marker executed in Python (renderer is pinned; the runtime branch only by a negative case) | 1 small dispatch |
| A fixture with two step-aware masked nodes in one step block; a dead-step (all-masked row) fixture | 1-2 dispatches each |
| A Python mutant on the marker-validation `raise` lines | 0.25 dispatch |
| Multi-axis JAX scans (lift `jaxScanSingleAxis`); the reversed-context mutant becomes live | its own slice |
| CLOSED `da6a762a`, record `papers/guarded_causality_record.md`: (B) free-axis causality, Lean side | Iverson reads require compatible initialization |
| JAX Iverson lift and free-axis history fixtures | CLOSED, implementation `70a24a40`, final review/fix `7386261b`; record [papers/jax_iverson_lift_record.md](jax_iverson_lift_record.md) |
| Base-block masks, contracted/unbound mask axes | remain out of scope |

## Deviations and honest notes

- Branch name `worktree-jax-step-masks` instead of `jax-step-masks`.
- The first pair of full Python verifiers (G3a) was started on the pre-review tip and KILLED by the controller (exit 143) when the
  review required a change to `kv_stepmask_pins`; the recorded G3a is the rerun on the final tip.
- G3b (the drivers check) was held until G3a finished after a user interruption of its first launch; this cost no wall time.
- The plan writer found and fixed a defect in the prototype's Python mutation manifest (`file` paths relative to `leanncd/`
  instead of `jax_bridge/`); it is now proven by G5b.
- The `exact` pins (13,0,1) / (15,0,1) were counted from generated modules in the plan, not observed from a driver run; the T2
  generation passed without a mismatch, so the counts were right.
- Agent self-reports of tool calls were low again; harness-counted: prototype 152 (reported ~95), plan writer 57 (43), T1 19,
  T2 25, T3 41 (33), reviewers 36 and 36, fixer 25.

## Rule 6 budgets (`token-report.py`, whole session including authoring)

Cumulative input tokens: controller 18.0M (peak 266k, 102 turns), prototype 18.1M (peak 251k, 110 turns: over the ~60-turn
cap), plan writer 4.8M, reviewers 3.1M + 1.9M, T1 1.1M, T2 1.0M, T3 1.3M, fixer 1.3M; TOTAL 50.7M against the ~175M execution
cap and the ~50M authoring target (authoring alone is the prototype + plan writer + their share of the controller, about 23M
plus that share). Breaches: the prototype dispatch (turns 110 > ~60) and the controller context peak (266k > ~250k); no
per-implementer breach in execution.
