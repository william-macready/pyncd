# JAX Iverson lift: prototype report

Prototype stage (slice-plan section 6a). Base = local main `5c6d203b`. Prototype branch
`worktree-proto-jax-iverson-lift`. Commits: `8f20e88e` (T1), `ddca0dcb` (T2), `dd797c06` (T3), `78c67ea6` (T4),
`51c0eaaf` (patches + manifests); a follow-up patch 0005 (lin_hist guard window) is recorded in section 9 once it lands.
Written by the controller from the prototype agent's final message (the harness blocks subagents from writing this file).
Numbers below are the agent's measurements from this dispatch, except where marked NOT RUN.

## 1. What changed in production (two deletions)

- `renderAffineTerm` @ `leanncd/experiments/jax_bridge/EvalPlanCodegen.lean`: removed `unless boolean do throw (.iversonFactor ...)`.
- `_check_factors` @ `leanncd/experiments/jax_bridge/evalplan_affine_runtime.py`: removed the `"iverson factors require boolean algebra"` raise.
- `_run_term` and `_run_scan_node` needed NOTHING. `kv_hist` needs no production change.
- Unchanged and pinned: the einsum candidate path (`requireNoIverson`, `einsumOnly`) still refuses Iverson; min-plus is still refused by the JAX bridge.
- No file under `leanncd/LeanNCD/*.lean` or `leanncd/test/` changed; only `LeanNCD/DSL/AGENTS.md` and `LeanNCD/Eval/Plan/AGENTS.md` (docs). So NO full `Tests` library build is needed for correctness. (`check-lean-drivers.sh` builds `Tests` only because it is written to.)

## 2. Counts

| | before | after |
|---|---|---|
| nonlin fixtures (f64 / f32) | 67 / 58 | 70 / 61 |
| max-plus runner refusals per precision | 58 | 54 (the two `iverson_in_*_node` cases, eager and jit, are gone) |
| exact pins for new fixtures | n/a | kv_hist (7,0,1), lin_hist (9,0,0), dp_segment (2,0,0), both precisions |

The 67/58 baseline fixtures are byte-identical in the generated modules before and after T1 (plain `cmp` of both generated files).

## 3. Fixtures and gradients (observed)

- `kv_hist`: no Iverson factor; uses the step-aware mask table (30 entries).
- `lin_hist`: real Iverson factor; iteration shape [5, 2, 4, 6] ordered (t, v, k, s).
- `dp_segment`: max-plus, 6 steps, iteration shape [6, 3, 5] ordered (t, j, s); j = 3 with D0 = [0, -inf, -2] (a finite row, an absorbing -inf row, a third finite row); `W[0,3]` raised to 20 because with the scope note's W the unwindowed DP gave identical values and the window was untested.
- `require_close` refuses non-finite expectations, so `NEG_INF_FIXTURES = {"dp_segment", "dp_segment32"}` was added (identical -inf pattern, no NaN, no +inf). That is the only change to shared Python check code.
- `kv_hist`/`kv_hist32` were added to `TRANSFORMER_FIXTURES` so softmax outputs get the tolerance gate.

| fixture | vs numpy (scaled) | headroom | grad vs pure-JAX | grad vs central diff |
|---|---|---|---|---|
| kv_hist (f64) | 1.11e-16 | 9007x | 8.3e-17 | 5.6e-11 |
| lin_hist (f64) | 1.11e-16 | 9007x | 2.8e-16 | 8.9e-11 |
| binary32 worst case | 4.7e-8 | 21.3x | 6.0e-8 / 1.2e-7 | 2.1e-8 / 1.7e-7 |
| dp_segment | exact (integers) | n/a | finiteness and structure only | not checked (integer ties) |

No NaN gradients: `jax.grad` through the emitted max-plus scan is finite eager and jit, both precisions (D0 gradient sums to 12.0, W gradient to 30.0, the absorbing row contributes nothing).
The agent's printed `dp_segment` D matrix predates the `W[0,3] = 20` edit and is NOT an observation of the committed fixture; the pins compare against the numpy double loop, so the plan must not assert that matrix.

## 4. Cross-algebra pins (owner coverage gap a) in `ScanIversonRefusalTest.lean`

- Real reader of a max-plus history: refused at `prepareEvalPlan` with `PlanCompileCause.scan (.stateReadNotCausal "H" "H" 1 0 0)`, before any emitter runs. This is what a DSL user sees.
- Accepting neighbours: same program with the history in the reader's own algebra renders with one Iverson table (real/real and max-plus/max-plus); their values are pinned by `lin_hist` and `dp_segment`.
- Max-plus reader of a min-plus history (opposite infinity): NO legal source spelling reaches the Lean refusal; the DSL's cast check refuses first with `sourceInvariant (sortCastUnsupported "D" "H")`. Only a hand-built raw plan reaches `causalityFailure 1 1 0 0`, pinned in the library (`ScanTest.lean`, `gcCheck gcInitSigs (gcInitScan admittedAlgebraMin admittedAlgebra)`). Not reproduced at JAX level (needs hand-built min-plus writers).
- Raw plan with scan states re-initialised to +inf: `checkPlan` refuses with `stateInitAlgebraMismatch` (pinned).
- Max-plus reader of a real-written history: accepted when probed, NOT pinned (parked, 0.25).

## 5. Conservative-refusal gap (owner coverage gap b), legitimate programs lost

The certificate accepts a guarded read only if it is bare, the state's init is `.zero` or the reader's own 0_K, and the guard bounds s by t. Lost:
1. Unary read under an Iverson guard, e.g. `maxreduce(sin(D[j,s]) * W[s,t] * [s <= t])`: refused `stateReadNotCausal "D" "D" 0 0 0`. Deliberate (the reference really yields NaN from the unwritten -inf). The same program under a masked softmax is accepted. Finer rule: 1-2 dispatches.
2. Real reader of a max-plus (-inf init) history. Relaxing needs exclusion semantics (select the whole product instead of 0 * stored), a Lean certificate relaxation and a new oracle: about 3 dispatches, and it changes the bytes of existing Iverson fixtures.
3. Guards outside the normal form, e.g. `s <= t or s = 0`: causal but refused. About 1 dispatch.
Decision recorded: NO relaxation in this slice.

## 6. Mutants (all killed, files restored byte-identical)

| id | mutant | killed by |
|---|---|---|
| I1 | refusal restored in `renderAffineTerm` | `testIversonAffineAccepted` |
| I2 | include table ignores the predicate | `gridPin` |
| P1 | runtime swaps the select | `lin_hist` eager Y |
| P2 | guard ignored at runtime | `dp_segment` eager D only (see section 8) |
| P3 | max-plus annihilator replaced by 0 | `dp_segment` eager D |
| P4 | step reads row 0 of the stacked table | `lin_hist` eager Y |
| P5 | stacked table read shape-major | `lin_hist` eager Y |
| P6 | runtime refusal restored | `ValueError` |

I1/I2: `mutation-manifest.sh --check` passed (2 entries, every old-string unique); run: 2/2 cycles in 127 s (~64 s/cycle). P1-P6: `mutation_python_manifest.py --observe`: 6/6 killed in 248 s; the `expect` strings are the observed failures. GC14 (init rule) is not re-added: the cross-algebra refusal pin and the library pin kill it. Manifests: `papers/jax_iverson_lift_mutations_post.json`, `papers/jax_iverson_lift_mutations_python.json`.

## 7. Measured times (this worktree; NEEDED vs AVOIDABLE for the plan)

| command | wall | rebuilt | verdict |
|---|---|---|---|
| first `lean --run` of nonlin smoke driver (stale oleans) | 32 s, failed | | avoidable: build before generating |
| `lake-build.sh JaxExperiment`, first at base | 119 s | 8526 jobs (stale .lake sync) | needed once per fresh worktree |
| baseline generation (67/58) | 22.5 s | | needed before the first change |
| `lake-build.sh EvalPlanCodegen` | 32.8 s | Codegen 16 s | needed |
| `lake-build.sh JaxExperiment` after T1 | 30.6 s | Codegen + 2 test modules | needed |
| generation after T1 + `cmp` | 22 s | | needed |
| max-plus runner `run-evalplan-maxplus.py` | 208 s | library replay, both drivers, both precisions | needed at final gate |
| generation (70/61) | 22.4 s | | needed |
| fast differential f64 / f32 | 14.6 s / 16.1 s | | needed per task |
| `lake-build.sh ScanIversonRefusalTest` | 27-29 s | one module | needed per T3 iteration |
| `lake-build.sh JaxExperiment` after docs | 46 s | Codegen + 2 test modules for comment-only edits | avoidable on docs-only commit |
| Lean mutants I1-I2 | 127 s | | needed once |
| Python mutants P1-P6 | 248 s | | needed once |
| full nonlin verifiers, `check-lean-drivers.sh` | NOT RUN here | | previous slice: ~460 s per precision in parallel; ~77 s |

## 8. Finding: lin_hist does not test the guard

With zero-initialised unwritten cells, `[s <= t]` is redundant for values, so P2 survives `lin_hist` and is killed only by `dp_segment`. Disposition: owner-visible decision taken by the controller: make `lin_hist`'s guard a window (`s <= t` plus `s > t - 3`) so the real fixture demonstrates the runtime guard. Implemented as patch 0005 (section 9).

## 9. Gate commands (replace `<WT>` with the worktree path, `<py>` = `<WT>/leanncd/experiments/jax_bridge/.cache/python/bin/python`)

- Setup: in a fresh worktree `.cache/python` must be a symlink to a JAX Python environment. The prototype used `/Users/williammacready/code/python/pyncd.worktrees/task4-boolean-output/leanncd/experiments/jax_bridge/.cache/python`. (The plan must make this a verified T0 step.)
- Per-task Lean build: `bash <WT>/leanncd/scripts/lake-build.sh <WT>/leanncd JaxExperiment`.
- Generation: `~/.elan/bin/lake +leanprover/lean4:v4.30.0 -d <WT>/leanncd env lean --run <WT>/leanncd/experiments/jax_bridge/EvalPlanNonlinSmoke.lean <WT>/leanncd/experiments/jax_bridge/.cache/generated_evalplan_nonlin_smoke64.py <WT>/leanncd/experiments/jax_bridge/.cache/generated_evalplan_nonlin_smoke32.py` (absolute paths). TRAP: omitting `+leanprover/lean4:v4.30.0` pulls the wrong toolchain and fails with an incompatible-header error.
- Fast differential: symlinks `.cache/generated_evalplan_nonlin_ivlift_fast{64,32}.py` point at the generated modules; run `<py> <WT>/leanncd/experiments/jax_bridge/evalplan_nonlin_ivlift_fast.py float64 <module>` then `float32 <module32>`.
- Max-plus runner: `<py> <WT>/leanncd/experiments/jax_bridge/run-evalplan-maxplus.py`.
- Full verifiers: `<py> evalplan_nonlin_smoke.py float64|float32 <generated>` (NOT RUN).
- Drivers check: `check-lean-drivers.sh` (NOT RUN).
- Lean mutants: `bash <WT>/leanncd/scripts/mutation-manifest.sh --check <WT>/leanncd <WT>/papers/jax_iverson_lift_mutations_post.json`, then without `--check`; `--out` saves a table.
- Python mutants: from `jax_bridge`: `<py> mutation_python_manifest.py <WT>/papers/jax_iverson_lift_mutations_python.json` (`--observe` only to fill `expect`).

## 10. Size vs the previous JAX slice (`papers/jax_step_mask_record.md`)

Previous: 2 production patches, 4 fixtures. This: production smaller (two deletions, no runtime edit); test and fixture work larger (3 fixtures x 2 precisions with gradients, a `dp_segment` shared-code exception, cross-algebra pins). Overall about 1.2-1.4x the previous slice, the extra effort in fixtures. Proposed split: T1 (1 dispatch), T2 (1-2), T3 (0.5), T4 (0.5), plus 8 mutants and one final gate.

## 11. Parked (Rule 14), one-line costs

rank>1 masked-shape fixture 2-3 dispatches; zero-step runtime fixture 1 small; stale `RawStep.lean` / `stateReadCausalIn` docstrings 0.25; `log`/`recip` under a mask 1; finer unary rule 1-2; raw `causalityFailure` through the JAX emitter 1; finite-difference/pure-JAX gradient pin for `dp_segment` 0.5; pinned fixture for a max-plus reader of a real history 0.25.
Surprise: a Boolean-node record with its algebra/semantics keys stripped but carrying an Iverson factor is now a valid real record at runtime; only the emitter pins guard it (README sentence changed accordingly).

## 12. Authoring accounting

Prototype dispatch: 173 harness-counted tool calls (the agent self-estimated ~135) against the ~60 cap; 306k subagent tokens; wall ~2.4 h. This breaches Rule 6's per-dispatch cap (previous prototypes ran 152 and 101/96/64/77 calls). Lesson: a prototype of "fixtures x 2 precisions x numpy models + 8 mutants + docs" is not one dispatch; the plan stage should be a fresh dispatch from these artifacts only.

## 13. Patch 0005: lin_hist guard is a window (follow-up dispatch, commit 30a96829)

`lin_hist` and `lin_hist32` now use the single conjunctive Iverson `[s <= t and s > t - 3]` (the same form `dp_segment` uses); still certified causal by the Lean checker (the generator ran). Extents unchanged; width 3 is not vacuous at 5 steps and s extent 6 (t=3 cuts s=0; t=4 cuts s=0,1).
Python: numpy guard windowed (`IV_LIVE["lin_hist"]`), include-table pin uses the window, pure-JAX gradient model `hand_lin` windowed, new non-vacuity pin against the unwindowed prefix `s <= t`.
Observed (lin_hist): non-vacuity gap vs unwindowed 1.847e-01 (both precisions); worst scaled error vs numpy f64 1.110e-16 (Y 5.551e-17), f32 3.902e-08 (Y 2.242e-08); headroom to MODEL_TOL 9007.2x (tol 1e-12) / 25.6x (tol 1e-06); grad vs pure-JAX 2.776e-16 / 1.788e-07; grad vs central differences 5.606e-11 / 1.721e-07; gradient non-vacuity gap vs coordinate-0 guard 9.882e-01; other gaps (both precisions): coordinate-0 guard 4.577e-01, no guard 6.008e-01, strict `s < t` 2.644e-01.
Counts unchanged: drivers still print 70/61 (lin_hist modified, not added). Exact-pin tuples untouched (kv_hist, dp_segment unchanged by construction; before-numbers not captured, not compared).
Mutant P2 is now killed by `lin_hist` FIRST (`AssertionError: lin_hist eager Y`, raised from `require_close` as `not within rtol ... / atol ...`); the manifest `expect` for P2 was updated (one line in `papers/jax_iverson_lift_mutations_python.json`); P1, P3-P6 unchanged; whole Python manifest re-run once: 6/6 killed and restored, 235 s. Entries cannot be selected individually.
Patch 0005 excludes the manifest edit (the manifest is in none of patches 0001-0004, so it is shipped as a plan artifact on main, not applied by a patch). 0005 applies on base 5c6d203b + 0001..0004 and reproduces the tip byte-for-byte for `leanncd/LeanNCD` and `leanncd/experiments/jax_bridge`.
Timings: `JaxExperiment` 26 s, Lean generation 22 s, fast differential f64/f32 ~16 s each, Python mutation manifest 235 s. The follow-up dispatch used ~55 tool calls (budget 35, breached).
Left alone on purpose: the `gcLinHist` Lean test in `NonlinCompileTest.lean` (a separate program) and the planned-fixtures table at line ~196 of `papers/semantics/jax_causality_certificates_scope.md` (stale spelling; the plan may update it as part of docs).

## 14. Patch 0006 (D1): numerical pins for the UNSTACKED Iverson path (follow-up dispatch, commit fdd7dccc)

Gap: the lift also admits Iverson factors in non-scan real and max-plus nodes and scan base blocks (unstacked full-iteration-shape include table); only render pins covered it. The max-plus driver pair hosts all three (`rawFixture` accepts `admittedAlgebra` and `admittedAlgebraMax`; `blScanFixture` is algebra-generic), so no new driver. New Lean `ivUnstacked` (+ `ivBaseProg`) in `EvalPlanMaxPlusSmoke.lean`; the three fixtures are appended to `ADVERSARIAL` (the driver's `len(fixtures)` assert 14 -> 17), so they also get the generic Lean-vs-JAX bitwise check, eager and jit. Independent numpy loops and non-vacuity asserts sit in `evalplan_maxplus_smoke.py` next to `max_multi_term_winners`.

| fixture | program | X (excluded cells larger) | observed (identical eager/jit, f64/f32) | guard ignored would give |
|---|---|---|---|---|
| `iv_maxplus_node` | `Y[i] := max_j X[i,j] . [i <= j]` | [[1,2,3],[100,4.5,5.25],[90,80.5,6]] | [3.0, 5.25, 6.0] | [3, 100, 90] |
| `iv_real_node` | `Y[i] := sum_j X[i,j] . [i <= j]` | same X | [6.0, 9.75, 6.0] | [6, 109.75, 176.5] |
| `iv_maxplus_scan_base` | `D[j,0] := maxreduce(X[j,k] . [k <= j])`, `D[j,t+1] := maxreduce(D[j,t] . U[j])`, iter t = 4 | X=[[1,50,60],[2,3,70],[4,5,6]], U=[.5,1,-2] | [[1,1.5,2,2.5],[3,4,5,6],[6,4,2,0]] | base [60, 70, 6] |

All observed values equal the numpy loops exactly (values are binary-exact, `np.array_equal`, dtype checked). No refusal was needed: all three spellings are legal.
Runner (`run-evalplan-maxplus.py`, 135 s) prints, both precisions: `PASS max-plus64: 70 checked views, 54 refusals, 56 source views, 5 gradient input points, 20 point-forward views, 20 gradient views` (and `max-plus32` the same). Moved counts: checked views 64 -> 70 (+6 = 3 fixtures x eager/jit); refusals unchanged at 54; generator now prints `generated 17 checked edge cases, 18 Boolean raw fixtures` (was 14). Nonlin fixture counts unchanged (70/61); the nonlin driver was not touched, so no fast differential was run.
Mutants (appended to `papers/jax_iverson_lift_mutations_python.json`, now 8 entries, verifier `evalplan_maxplus_smoke`, runs float64): P7 `_run_term` unstacked branch ignores the include table (`jnp.ones(len(f["include"]), ...)` when `slicer is None`); P8 unstacked branch only uses annihilator `dtype(0)` instead of `reduce_id`. Both killed first by `iv_maxplus_node` eager: `AssertionError: (('iv_maxplus_node', False), array([  3., 100.,  90.]), array([3.  , 5.25, 6.  ]))` (same text for both, since every excluded cell is positive; they differ in mechanism, P8 leaves real nodes alone). Whole manifest run ONCE with `--observe`: 8/8 killed and restored (8 m 21 s: the max-plus verifier is the full one, about 25-30 s per run, much slower than the fast nonlin differential). P1-P6 `expect` strings unchanged by the observe run (diff is additions only); `evalplan_affine_runtime.py` byte-identical after (git clean). Entries P7/P8 depend on `.cache/generated_evalplan_maxplus_smoke{64,32}.py`, which `run-evalplan-maxplus.py` writes: run it first.
Patch `0006-test-jax-non-scan-and-base-block-Iverson-numerical-pins-real-and-max-plus.patch` (`git format-patch -1 -- leanncd`; excludes the manifest) applies after 0001..0005 on `git archive 5c6d203b` (`patch -p1`) and reproduces the tip byte-for-byte for `leanncd/experiments/jax_bridge` and `leanncd/LeanNCD`. README runner-count sentence updated (64 -> 70 checked views).
Timings: `JaxExperiment` build (replay only, not individually timed); one generation of the max-plus driver 13 s; direct verifier f64/f32 ~12 s each; full max-plus runner 135 s; Python mutation manifest 501 s. Tool-call count about 38 (budget 40).
