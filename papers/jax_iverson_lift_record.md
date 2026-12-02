# JAX Iverson lift: slice record

Plan: [2026-11-28-jax-iverson-lift](../leanncd/docs/superpowers/plans/2026-11-28-jax-iverson-lift.md).
Evidence: [jax_iverson_lift_files](jax_iverson_lift_files/) ([prototype report](jax_iverson_lift_files/report.md),
`patches/`); manifests: [Lean](jax_iverson_lift_mutations_post.json) and
[Python](jax_iverson_lift_mutations_python.json).
Lean prerequisite: [guarded causality record](guarded_causality_record.md);
scope: [step masks](semantics/jax_step_mask_scope.md) /
[causality certificates](semantics/jax_causality_certificates_scope.md).
Technical record: [jax_scan_record section 32](semantics/jax_scan_record.md#32-iverson-factors-in-real-and-max-plus-nodes-on-jax-2026-11-28).

Slice dated 2026-11-28; execution recorded 2026-11-29 on branch `jax-iverson-lift`, worktree
`/Users/williammacready/code/python/pyncd/.claude/worktrees/jax-iverson-lift`.
Execution base: `b931e7ba66d1fd907b447b10cc52249dbc53483e` (local main with the plan package);
production/prototype base: `5c6d203b`. Controller: GitHub Copilot, with task-scoped dispatches.
The prototype tip `d48087ee029e085fd31b446ebbcb03fe5aaa87f7` resolves in the local
object database but is NOT an ancestor of main; its worktree was not touched.
All six patches were applied unchanged.
**Status: LANDED. T0-T4 gates passed, both reviews adjudicated, merged
fast-forward to local `main` (tip `353f12df`, the close-out commit).**
The reviewed implementation is `6ceafc2c`; the documentation-only review fix and
both review reports are `7386261b`. Nothing has been pushed.

Fixed decisions: OD-1 affine-reference only; OD-2 no min-plus JAX; OD-3 no
cross-algebra/unary/non-normal-form certificate relaxation; OD-4 window the real
history guard; OD-5 serialize mutants within each family after final verifiers
and max-plus bundle generation (disjoint Lean/Python families may overlap);
OD-6 preserve the baseline byte-identity check.

## What landed

Two production deletions lift the non-Boolean Iverson refusal in `renderAffineTerm`
(`EvalPlanCodegen.lean`) and `_check_factors` (`evalplan_affine_runtime.py`).
`iversonIncludeTable` already emits static 0/1 tables, stacked step-major in scan
steps and unstacked in ordinary nodes/base blocks. `_run_term` already folds
`where(include, factor_id, reduce_id)` and `_run_scan_node` already slices step rows:
neither needs a change. Real identities are `1` / `0`; max-plus identities are
`0` / `-inf`. Guard-false contributions are evaluated then annihilated, not skipped.
The Lean checker and library tests are unchanged; this is experimental JAX rendering,
not executable-evidence certification. Einsum/candidate paths still refuse Iverson,
and min-plus remains refused by the algebra gate.

The nonlin fixtures `kv_hist`, `lin_hist`, `dp_segment` and their binary32 siblings
bring counts from 67 / 58 to 70 / 61, with exact tuples `(7,0,1)`, `(9,0,0)`,
`(2,0,0)`, each `scans := 1`. `kv_hist` is mask-only (30-entry table);
`lin_hist` uses `s <= t and s > t - 3`, width 3 at 5 steps and history extent 6.
`dp_segment` uses the same window, `iter t = 7` running 6 steps, `s` extent 5,
`j` extent 3, `D0 = [0,-inf,-2]` and `W[0,3] = 20`.
Independent numpy models, include-table/non-vacuity checks and real gradient
oracles ship; DP gradients are checked for structure and finiteness, not against
a pure-JAX or finite-difference oracle (integer ties).
`NEG_INF_FIXTURES` admits negative-infinity expectations only for the two DP
fixtures, requiring the identical `-inf` pattern and rejecting NaN / `+inf`.
`kv_hist` siblings join the transformer tolerance gate.

Patch 0006 adds unstacked-path pins in the max-plus driver pair, not the fast
nonlin runner. Prototype observations in both precisions, eager/JIT:
`iv_maxplus_node` -> `[3,5.25,6]` (ignored guard `[3,100,90]`);
`iv_real_node` -> `[6,9.75,6]` (ignored guard `[6,109.75,176.5]`) on
`X = [[1,2,3],[100,4.5,5.25],[90,80.5,6]]`, guard `i <= j`.
`iv_maxplus_scan_base` -> `[[1,1.5,2,2.5],[3,4,5,6],[6,4,2,0]]` on
`X = [[1,50,60],[2,3,70],[4,5,6]]`, `U = [0.5,1,-2]`, base guard `k <= j`,
`iter t = 4` (ignored-guard base `[60,70,6]`).
These independent numpy loops distinguish ignored guards using larger excluded
cells; their branch runtime gate passed. Observed runner counts are
70 checked views / 54 refusals per precision, 17 checked edge cases / 18 Boolean
raw fixtures. A real-algebra scan-base fixture is still missing.

| Commit | Task / what |
|---|---|
| `70a24a40` | T1 / 0001: lift refusals, preserving einsum and min-plus boundaries |
| `63d93283` | T2 / 0002: three history fixtures x two precisions, numpy/gradient pins, fast runner |
| `63e605e0` | T2 / 0003: cross-algebra refusal and accepting-neighbour guards |
| `360a2df9` | T2 / 0004: README, DSL/Plan AGENTS and Codegen-header stale-claim sweep |
| `149f264c` | T2 / 0005: `lin_hist` window makes the real guard value-visible |
| `6ceafc2c` | T2 / 0006: non-scan real/max-plus and max-plus scan-base numerical pins |
| `f13a2299` | T3: scope notes, parked rows, section 32, live AGENTS corrections and this record |
| `7386261b` | T4: both whole-branch review reports and corrected Iverson lowering descriptions |
| This documentation close-out | T4 measurements, dispositions, mutation evidence and integration clearance |

## Gates

T0-T2 results below are execution observations recorded by their dispatches and
supplied by the controller, not newly run by this markdown-only task.

| Gate | Result | Wall |
|---|---|---|
| T0 worktree/preparation | PASS; base `b931e7ba`, Mathlib 8101/8094 (100%), 490 project oleans; JAX/numpy 0.10.0/2.5.2 | Not measured here |
| T1 base `JaxExperiment` build | PASS, exit 0, no errors; 8526 reported jobs, 11 built records | 80.68 s |
| T1 baseline generation | PASS, 67 / 58 | 20.00 s |
| T1 after-0001 `JaxExperiment` build | PASS, exit 0, no errors; 8526 reported jobs, 3 built records | 22.54 s |
| T1 after-0001 generation + byte comparison | PASS, 67 / 58; both generated modules byte-identical to baseline | 14.89 s generation |
| T2 combined build after 0002-0006 | PASS, exit 0, no errors; 8526 jobs, 3 built records; all guards passed | 25.85 s |
| T2 generation and independent count helper | PASS, 70 binary64 / 61 binary32; fast-runner symlinks verified | 16.19 s |
| T2 fast differential f64 / f32 | PASS, exit 0, required `run_fixture ok` names; numpy, real gradient pins and finite DP gradients | 18.90 / 18.77 s process wall (17.3 / 17.2 s verifier wall) |
| T2 guard counts / prototype fidelity | Observed 11 `ScanIversonRefusalTest` guards, 105 `EvalPlanCodegen` guards; diff to `d48087ee` empty for `leanncd/LeanNCD` and `leanncd/experiments/jax_bridge` | Not timed |
| T3 documentation sweep | Markdown only; stale-value/pointer/identifier checks recorded by T3; no builds or Python execution | Not timed |
| T4/G-A max-plus runner | PASS, exit 0; exactly 70 checked views, 54 refusals, 56 source views, 5 gradient input points, 20 point-forward views, 20 gradient views in EACH precision; generator 17 checked edge cases / 18 Boolean raw fixtures | 153.04 s |
| T4/G-A full nonlin verifier f64 | PASS, exit 0: `70 float64 nonlinearity fixtures within rtol 1e-12 / atol 1e-14 of Lean (eager + jit)` | 624.98 s |
| T4/G-A full nonlin verifier f32 | PASS, exit 0: `61 float32 nonlinearity fixtures within rtol 1e-05 / atol 1e-06 of Lean (eager + jit)` | 618.61 s |
| T4/G-A eight Lean drivers | PASS, exit 0: `all eight drivers ran clean (Lean side only; the Python/JAX verifiers were not run)` | 214.59 s |
| Review-fix `JaxExperiment` build | PASS, 8526 jobs; comments only | 19.47 s |
| Review-fix generation | PASS, 70 / 61; both modules byte-identical to pre-fix generation | 15.13 s |
| Review-fix fast f64 / f32 | PASS, exit 0, all three required fixture names and numerical/gradient pins | 18.44 / 18.29 s |
| T4/G-B Lean manifest check and I1-I2 | PASS: `manifest OK: 2 entries, 2 selected, every old-string unique`; 2/2 killed with expected strings, byte-identical restoration and restored builds green | 48.18 s cycles |
| T4/G-B Python P1-P8 | PASS, exit 0; eight `PASS P<n> (...) | killed | restored` lines, no surviving or unrestored mutant; max-plus bundles generated first | 576.23 s |
| Clean source / reviews / integration clearance | PASS: no modified source after either mutation family; generated mutation report committed with close-out; ledger remains untracked through merge | Not timed |

G-A logs are `leanncd/.cache/g-maxplus.log`, `g-verify64.log`, `g-verify32.log`
and `g-drivers.log`; review-fix logs are `fix-build.log`, `fix-generation.log`,
`fix-fast64.log` and `fix-fast32.log`; mutation logs are `g-lean-mutants.log`
and `g-python-mutants.log`. The ledger and logs are archived before removal of
the implementation worktree. [Lean mutation table](jax_iverson_lift_files/mutation_run.md)
records expected failures and byte-identical restoration.

T2 re-observed value errors for both real history fixtures: f64 `1.110e-16`
(9007.2x headroom), f32 `3.902e-08` (25.6x; slightly better than the prototype's
worst `4.7e-08`, not a defect). Window-versus-prefix gap `1.847e-01` in both
precisions. `lin_hist` gradient errors versus pure-JAX `2.776e-16 / 1.788e-07`,
versus central differences `5.606e-11 / 1.721e-07`; coordinate-0 gradient gap
`9.882e-01`. `kv_hist` gradient errors `8.327e-17 / 5.960e-08` (pure-JAX),
`5.639e-11 / 2.053e-08` (central differences), non-vacuity gap `3.157e-01`.
DP matched its independent numpy loop exactly, preserved the absorbing `-inf`
row with no NaN, and had finite eager/JIT gradients in both precisions
(`D0` sum 12.0, `W` sum 30.0, zero NaN/infinity gradient entries).
No obsolete DP console matrix or integer-tie gradient-oracle claim is made.

## Review

Both whole-branch lenses passed with adjudicated, bounded claims:
[soundness](jax_iverson_lift_files/review_soundness.md) and
[tests/oracle adequacy](jax_iverson_lift_files/review_tests.md).
No critical/important or load-bearing unfixable finding remained.

| Finding / judgment | Disposition |
|---|---|
| Stale `JaxCodegenError` scatter and predicate-error descriptions | FIXED in `7386261b`; also corrected the directly related candidate-gate description; comments only |
| Eager non-finite arithmetic, unary factors and unchecked raw records | ACCEPTED documented trust boundary, not IEEE annihilation or a replacement Lean checker |
| All einsum/candidate modes, stripped Boolean metadata, strict DP infinity exception | ACCEPTED with the explicit entry-path and validation evidence in the soundness report |
| Combined mask/Iverson and residual real scan-base fixture | ACCEPTED as explicitly unprobed gaps; separate record keys/shared slicer and shared unstacked computation are static judgments, not new numerical pins |
| P7/P8 identical first killer | ACCEPTED: each independently corrupts the same observable unstacked fold; unique diagnostic text is not required and distinguishing coverage is not claimed |
| DP gradients, exact tuples, refusal neighbors and remaining S cells | ACCEPTED bounded coverage; every S cell and additional algebra/reader/writer/entry sibling adjudicated in the reports |

The comment-only fix received one rebuild, regeneration and both fast checks,
then the full required mutation families. Full nonlin, max-plus and eight-driver
gates were not repeated after comments; executable code was unchanged and both
regenerated modules were byte-identical. No patch was edited or hand-fixed.

OD-4 resolves the prototype P2 vacuity finding: zero-initialized unwritten cells
made the old `[s <= t]` guard redundant. Patch 0005 windows real nonzero history;
prototype P2 then failed first at `lin_hist eager Y`, and T2's non-vacuity pins
passed. The branch mutation rerun also passed with its expected first killer.
D1's missing unstacked witnesses shipped in patch 0006 and passed G-A.
P7/P8 retain the same first failure because excluded cells are positive; the
tests lens accepts detection of both mechanisms without claiming distinction.

| Mutant | Meaning | Expected killer / branch T4 result |
|---|---|---|
| I1 | Restore emitter refusal | `testIversonAffineAccepted` / PASS, expected failure and byte-identical restore |
| I2 | Ignore predicate in Lean include table | `gridPin` / PASS, expected failure and byte-identical restore |
| P1 | Swap guard select | `lin_hist eager Y` / PASS, killed and restored |
| P2 | Ignore runtime guard | `lin_hist eager Y` after 0005 (previously DP only) / PASS, killed and restored |
| P3 | Max-plus annihilator becomes 0 | `dp_segment eager D` / PASS, killed and restored |
| P4 | Stacked table always row 0 | `lin_hist eager Y` / PASS, killed and restored |
| P5 | Stacked table read shape-major | `lin_hist eager Y` / PASS, killed and restored |
| P6 | Restore runtime refusal | Committed refusal-source-line expectation / PASS, killed and restored; no expectation tightened |
| P7 | Unstacked branch ignores include | `iv_maxplus_node` eager assertion / PASS, killed and restored |
| P8 | Unstacked annihilator becomes 0 | Same `iv_maxplus_node` eager assertion / PASS, killed and restored |

## Conservative-refusal gap (OD-3)

The unchanged certificate allows only bare guarded state reads whose captured
initializer is finite `zero` or the reader's own `algebraStateInit`, with a guard
certifying `s <= t`. It does not justify whole-product exclusion. Cross-algebra
refusal is conservative, not a new blanket rule for every algebra pair:
`realOverMax` is pinned at `prepareEvalPlan` as
`.scan (.stateReadNotCausal "H" "H" 1 0 0)`; `realOverReal` / `maxOverMax`
render Iverson, with numerical neighbours in the history fixtures. `maxOverMin`
has no legal source spelling (earlier `sourceInvariant (sortCastUnsupported "D" "H")`).
A raw opposite-infinity plan reaches `causalityFailure 1 1 0 0` only in the
existing library pin `gcCheck gcInitSigs (gcInitScan admittedAlgebraMin admittedAlgebra)`;
`rawPosInfInit` instead pins `stateInitAlgebraMismatch`.
Max-plus over real-written history was accepted when prototyped, but is unpinned.

| Lost program class | Why refused / conservative estimated cost |
|---|---|
| Unary under Iverson: `maxreduce(sin(D[j,s]) * W[s,t] * [s <= t])` | `stateReadNotCausal "D" "D" 0 0 0`; reference actually yields NaN from unwritten `-inf`, masked-softmax neighbour accepted; finer rule 1-2 dispatches |
| Real reader of max-plus (`-inf` init) history | `0 * -inf` is NaN; whole-product exclusion, certificate relaxation and new oracle, about 3 dispatches; changes existing Iverson fixture bytes |
| Non-normal-form causal guard `s <= t or s = 0` | Conservative normal-form refusal; about 1 dispatch |

All remain out of scope; the costs are judgments, not measurements. The newer
Iverson plan's conservative costs govern this slice, not older scope-note estimates.

## Case x class coverage

Plan family: a path accepts Iverson but silently ignores a cell on a sibling path.
The required runtime gates passed; the explicitly unprobed cells remain gaps.

| Case | A: accepted pins | R: refusal pins | S: unpinned / judgment |
|---|---|---|---|
| 1 real scan step | `lin_hist`, `lin_hist32`, exact `(9,0,0)`, numpy/window/gradients; P1/P2/P4/P5 | — | Real scan BASE fixture absent; `iverBase` renders `[1,0]`, shared-path coverage only (0.25 dispatch) |
| 2 max-plus scan step | `dp_segment`, `dp_segment32`, exact `(2,0,0)`, absorbing `-inf`/window; P3 | — | — |
| 3 Boolean scan | Existing `bool_scan_step_iverson`, `bool_scan_step_iverson_ge` | — | Untouched; final runner passed |
| 4 non-scan real node | `iv_real_node`, `testIversonAffineAccepted`, `gridPin`; P7 family | — | D1 value check passed; P7's first killer is max-plus, not this real fixture |
| 5 non-scan max-plus node | `iv_maxplus_node`, `gateMatrix`; P7/P8 | — | D1 value check and P7/P8 cycles passed |
| 6 einsum candidate path | — | `testIversonEinsumRejectedLocated`, `loweringToAffineTableCandidate`, `loweringToEinsumCandidate`, `f32IversonPrepared?` (`iversonFactor`) | — |
| 7 min-plus | — | `gateMatrix` loops all three algebras; min-plus gate refuses | No Iverson-specific min-plus pin; refusal before factors is judgment, not separately probed |
| 8 cross-algebra scan read | `rendersIverson realOverReal`, `rendersIverson maxOverMax`, history value neighbours | `realOverMax`, `maxOverMin`, `rawPosInfInit`; raw `causalityFailure` library pin | Max-plus over real-written history accepted in prototype, unpinned (0.25 dispatch) |
| 9 unary under Iverson | — | Library `gcUnaryIverson` and `NonlinCompileTest` NaN witness | JAX-level refusal unpinned (0.25 dispatch); raw-record bypass accepted documented trust boundary |
| 10 mask-only history | `kv_hist`, `kv_hist32`, exact `(7,0,1)`, 30-entry table; no production change | — | No combined step-mask/Iverson fixture; static soundness judgment accepted, numerical gap retained |

The max-plus scan-base pin closes that part of D1. The residual real-algebra
scan-base cell is an empirical coverage gap, not silently declared equivalent.
Existing Boolean unstacked pins `bool_iverson_base` / `bool_iverson_reduction`
also share the path; they do not replace the missing real scan-base witness.

## Parked (Does NOT do; one-line costs)

| Item | Owner / estimated cost |
|---|---|
| OD-3 unary, cross-algebra and non-normal-form relaxations | Later owner-scoped work: 1-2, about 3, about 1 dispatch respectively |
| Sink-window natural KV cache: pin `kv_nat_sink` on JAX, and the `s = 0` sink-leaf completeness gap in the guard certificate | OPEN, about 0.5 dispatch each. The sink spelling `s ≤ t ∧ (s = 0 ∨ window)` already works (probed Lean-side 2026-11-30, JAX numerics not checked); only the outer-disjunction spelling is refused, and the `or` rule itself is sound. Details and the soundness caveat for any fix: the Parked table of [guarded_causality_record.md](guarded_causality_record.md) |
| Einsum Iverson (`requireNoIverson`) | Separate slice; cost not measured |
| Min-plus JAX | Its own slice; cost not measured |
| D1 non-scan real/max-plus and max-plus scan-base witnesses | CLOSED by 0006; T4 runtime and adequacy checks passed |
| Residual real-algebra scan-base fixture | PARKED, 0.25 dispatch; shared unstacked path is judgment, not a dedicated probe; CLOSED, addendum 2026-11-29 (2) |
| Rank>1 masked-shape fixture (multi-head step mask) | CLOSED, addendum 2026-11-30 (was 2-3 dispatches, probed down to 1-1.5). The probe, run in a throwaway worktree: the natural multi-head KV cache (`Kh(h, k, t)`, `Pa[h, s.] := softmax(where s ≤ t)(Kh[h, k, s] · Qr[t, h, k])`, value read guarded `[s ≤ t]`, extents h 2, k 4, v 3, s 6) is accepted by the checker and the JAX emitter, also with a head-DEPENDENT mask `s ≤ t ∧ (h = 0 ∨ t - s < 2)`; the emitted step-mask table has 60 entries equal to the row-major `[step, h, s]` table; Lean == JAX eager == JAX jit on every materialized output for both programs (binary64 only; float32 and gradients not run). So the runtime reads a rank-2 mask correctly today. CONTROL: transposing the runtime's mask reshape (`jnp.reshape(row, reversed(shape)).T` in `_run_axiswise_node`) makes both multi-head programs FAIL (`exact-zero pattern differs from Lean`) while the existing rank-1 `kv_nat` still PASSES, i.e. no landed fixture can see a layout bug at rank 2. Landed as `kv_mh`, `kv_mh_dep` (+ `32`) with `np_kv_mh`, `kv_mh_pins` and mutant P9. |
| Zero-step runtime fixture | 1 small dispatch; CLOSED, addendum 2026-11-29 (2) |
| Stale `RawStep` / `stateReadCausalIn` Lean docstrings | 0.25 dispatch plus rebuild; batch only with a necessary Lean fix |
| `log` / `recip` under a mask | 1 dispatch |
| Raw `causalityFailure` through the JAX emitter | 1 dispatch; hand-built min-plus writers needed, library pin exists |
| DP finite-difference / pure-JAX gradient oracle | 0.5 dispatch; integer ties require care; CLOSED, addendum 2026-11-29 (2) |
| Max-plus reader of real-written history fixture | 0.25 dispatch; accepted in prototype, unpinned; CLOSED, addendum 2026-11-29 (2) |
| JAX-level unary-under-Iverson refusal fixture | 0.25 dispatch; library `gcUnaryIverson` exists; CLOSED, addendum 2026-11-29 (2) |
| Combined step-aware mask + Iverson factor fixture | Static soundness judgment accepted; dedicated fixture parked, cost not measured; CLOSED, addendum 2026-11-29 (2) (already closed by the `kv_nat` work: a step-aware masked softmax and an Iverson-guarded value read share one scan step of `kv_nat`, both pinned numerically) |
| `gcLinHist` in `NonlinCompileTest` | Separate Lean program, intentionally left alone |
| Unrelated live AGENTS scan-mask coordinate-0 pitfall | Not required for this lift; separate documentation cleanup, roughly 0.25 dispatch; not changed |

## Deviations and honest notes

- T3 is markdown only. No Lean/Python file, evidence report, manifest or plan changed,
  and no build/runtime gate/mutant/review was run. Historical dated records retain
  their old 67 / 58 counts and pre-lift refusals; only the requested parked rows
  and new dated updates change. At T3 time the new LANDED notes meant implemented
  on the branch, not yet integrated; the wording was corrected after the merge.
- Prescribed stale-value searches found only historical non-Boolean refusal hits
  in the dated causality scope and Boolean-reach plan/evidence/patches. Evidence
  and Iverson manifest artifacts were excluded from that sweep as instructed.
  No live 67 / 58 count remained in the README or the two specified AGENTS files.
  Patch 0004 already fixed DSL/Plan AGENTS; T3 corrected the two remaining live
  `leanncd/AGENTS.md` claims. `test_portfolio.md` Iverson rows describe valid
  Lean fixtures or explicitly bounded oracle coverage, not the old JAX refusal:
  no change needed. README's relative lift-record link was already present.
- Scan headings ended at section 31 before the append; earlier sections stay dated.
  Before the T3 commit, discoverability passed for all seven required pointer
  locations, all new relative links resolved, both coverage tables had ten rows,
  no Lean line references occurred in this record or section 32, and
  `git diff --check` passed. The standalone identifier grep had no matches
  (expected exit 1); the documentation validator passed.
- T2's six window-grep hits were the four intended Iverson programs plus two
  existing `kvSlide` softmax program lines, not the two comments predicted by
  the plan. Patches stayed unchanged; this prose mismatch is not a defect.
- Prototype measurements and mutant kills are not execution-branch final gates.
  T2 observed prototype byte identity and fast nonlin success, but patch 0006's
  numerical fixtures were subsequently checked by the passing max-plus gate.
- No full `Tests` library build is needed for the production diff; the final
  Lean-driver check built its prescribed `LeanNCD JaxExperiment Tests` targets.
  T3 added no build. No other full build or nonlin runner wrapper was added.
- Measured timings differ from prototype estimates (notably full verifiers,
  eight drivers and the faster Lean cycles); these are record-only differences,
  not skipped checks. All exact counts, pins and mutant outcomes matched.
- The prototype object resolved for byte comparison but was not on main:
  `merge-base --is-ancestor d48087ee main` exited 1 at base `b931e7ba`.
  The earlier T3 phrase "available on main" was corrected here.
- The prescribed new `mutation_run.md` appeared as an additional untracked
  evidence artifact after G-B, not as a changed/unrestored source file.
  It is committed with this close-out; ledger-only status is checked afterward.

## Rule 6 budgets

Authoritative controller harness measurements, not agent self-estimates:

| Dispatch | Calls | Turns | Peak input tokens | Cumulative input tokens | Verdict |
|---|---|---|---|---|---|
| D1 / T1 | 46 | 40 | 57,092 | 1,919,644 | Within ~60 calls/turns and ~250k peak |
| D2 / T2 | 55 | 34 | 72,063 | 1,981,898 | Within ~60 calls/turns and ~250k peak |
| D3 / T3 | 44 | 16 | 88,523 | 989,715 | Within hard budgets; preferred 40-call aim exceeded |
| T4 soundness review | 49 | 17 | 88,153 | 844,442 | Within hard budgets; preferred 40-call aim exceeded |
| T4 tests/oracle review | 57 | 19 | 89,456 | 1,110,762 | Within hard budgets; preferred 40-call aim exceeded |
| Controller, through pre-closeout checkpoint | 104 | 49 | 116,531 | 4,155,176 | Aggregate calls EXCEED 60; controller spans T0-T4, not silently counted as an under-budget dispatch |

Agents' self-reports (49 / 60 calls for D1 / D2) differed from the harness;
the 46 / 55 above are authoritative. Their combined cumulative input is
3,901,542 tokens, **not the full slice total**. D2 exceeded its preferred call
aim, not the hard cap. At the pre-closeout checkpoint, measured execution
cumulative input was **11,001,637 tokens**, below the ~175M execution cap.
The archived accounting report is measured again after integration and includes
the remaining close-out/merge orchestration; this committed checkpoint does not
pretend to include its own later commit or cleanup tool calls.

Necessary accounting deviation: the prescribed `token-report.py` returned
`no transcript for session 02cbee9a-435f-4ff6-9041-415a0d7dd761`.
It reads Claude transcripts, not Copilot event logs; this is not a zero-token pass.
The controller instead measured Copilot `toolRequests` / `copilotUsage`
`tokenDetails`; `inputTokens` already includes cache, so cache tokens must not
be added again. Distinct `assistant.turn_start` event IDs count turns because
controller turn indices can restart between notification responses.
The controller's aggregate call breach is surfaced above. No task/review
dispatch exceeded 60 calls/turns or 250k peak; the direct review fix was a
small controller operation, not a hidden subagent.
Historical authoring is separate: the plan records prototype 173 calls,
follow-up about 59 and D1 authoring 55 (over their assigned budgets), plus
the plan writer; the prototype report records its 306k-token figure. These
breaches remain historical, not execution passes. This execution cannot
independently establish the earlier authoring total or the ~50M target.

## Addendum 2026-11-29: kv_nat natural KV cache fixtures

Added after the lift landed: four nonlin fixtures `kv_nat`, `kv_nat_win` and their `32` siblings, bringing the counts from 70 / 61 to 72 / 63. Exact pins are `(11, 0, 1)` for each, with `scans := 1`; they have 11 statements, against 14 for `kv_cache`, 15 for `kv_slide` and 13 for `kv_where`. `kv_nat` is a SIBLING model (history slot `s` written at step `t+1`, one initial `K0` / `V0` slot), not a rewrite of `kv_cache`; the old `kv_cache`, `kv_where` and `kv_slide` fixtures stay on purpose, because their exact pins and mutants depend on the slot-cache spelling. `kv_nat*` joined `TRANSFORMER_FIXTURES` like `kv_hist`.

Findings:
- (SUPERSEDED by the 2026-11-30 (2) addendum: `propagateStepMasks` now supplies this factor, so the unguarded program is accepted.) The value read needs its own certificate. Without the `[s <= t]` factor on `Yo[v] := Pa[s] . Vh[v, s]`, `prepareEvalPlan` refuses `stateReadNotCausal "Kh" "Vh" 3 0 1` (a masked softmax certifies only the key read it feeds). Pinned with its accepting neighbour in `ScanIversonRefusalTest`; the two programs differ in exactly that factor.
- The guard is value-redundant (`Pa[s]` is already zero past `t`), so these fixtures pin the certificate and the numerics but cannot detect a runtime that ignores the guard; that is `lin_hist`'s job (mutant P2).

Pins:
- Independent numpy model `np_kv_nat`, the softmax-mask table and the Iverson include table. Non-vacuity gaps: 7.03e-1 / 4.09e-1 / 5.93e-1 for `kv_nat`, and 2.633e-1 for the windowed against the unwindowed prefix.
- Gradient for `kv_nat`: against pure JAX 5.6e-17 / 6.0e-8 (f64 / f32), against central differences 1.5e-10 / 1.0e-7.

Hand mutation checks (restored afterwards): changing the window bound fails `('kv_nat_win', 'softmax mask table')`; a corrupted `np_kv_nat` fails `pin numpy model: kv_nat lean Y`.

## Addendum 2026-11-29 (2): parked-item batch

Five parked items from the table above were taken as three small direct-path dispatches (D1 Lean/driver pins, D2 gradient oracle, D3 fixtures and docs). Nonlin counts are now 74 binary64 / 65 binary32 (from 72 / 63). The full verifiers, mutation manifests and `check-lean-drivers.sh` were NOT run in this batch; the controller runs them as the final gates.

- Unary under Iverson: pinned at the bridge. `unaryUnderIverson` is refused `stateReadNotCausal "D" "D" 0 0 0`; the accepting neighbours are `bareUnderIverson` and `unaryUnderMask`. The mask neighbour does NOT cover `log` / `recip` of an unwritten `0` (the guard annihilates after evaluation), so `log` / `recip` under a mask stays parked.
- Max-plus reader of a real-written history: the Lean accept pin `maxOverReal` (in `ScanIversonRefusalTest`) now has a numeric twin, fixtures `dp_realhist` / `dp_realhist32` (exact pin `(4, 0, 0)`, `scans := 1`, `linear_ok`). `H` is real-written (scan `state_init` `["zero", "neg_inf"]`), every input in `H0` and `W` is negative and distinct, so an ignored guard would read the unwritten real `0`. Pins: the Iverson include table is `s <= t`, stacked step-major over `[5, 3, 6]`; values bit-identical to `np_dp_realhist` (Lean, eager, jit); non-vacuity gaps (scaled, capped by the `max(1, |b|)` denominator) 1.000 against the unguarded max and 2.500 against a coordinate-0 guard; gradient of a weighted loss w.r.t. `W` and `H0`: eager = jit, minimum best-vs-second gap 0.48, against NumPy central differences 2.44e-10 (f64) and 1.645e-9 (f32).
- Real-algebra scan base: `iv_real_scan_base` in the max-plus driver pair; the runner is now 72 checked views, 54 refusals, 18 edge cases. Values from the driver and numpy: X = [[1, 50, 60], [2, 3, 70], [4, 5, 6]], U = [0.5, 2, -1].
- DP gradient oracle `dp_grad_pins` (commit 30ffbce4): evaluated at a perturbed point, minimum best-vs-second gap 9.944e-01; weighted gradient against pure JAX 0 and against central differences 8.09e-10 (f64) / 7.99e-8 (f32); the unit-weight gradient entries are integer path counts (W in [0, 10], sum 30; D0 = [6, 0, 6]).
- CORRECTION of the tie claim. The landing record (What landed, and the parked row above) and the scope notes say DP gradients were not value-pinned because of "integer ties". In fact the finite candidates of the loss rows have best-vs-second gaps of at least 1.0 at the fixture's own integer point (an untied gap between integers is at least 1; the perturbed minimum 0.994 shows the original was exactly 1), so there was no tie there. The perturbation is insurance, not a necessity.
- Zero-step fixture: LANDED as `kv_nat_zero` / `kv_nat_zero32` (`kv_nat` with `iter t = 1`, `axis s = 1`, `X` of shape `[1, 3]`; exact pin `(11, 0, 1)`). Lean accepts it; the emitted scan has `step_count` 0 and every step-block include table is empty (softmax mask `[]`, Iverson `[]` with iteration shape `[0, 2, 1]`). `Y == Y0`, `Kh == K0`, `Vh == V0` exactly in Lean, eager and jit; the other exports match `np_kv_nat`.
- Combined step-aware mask + Iverson fixture: already closed by the `kv_nat` work (a step-aware masked softmax and an Iverson-guarded value read sit in one scan step, both pinned numerically).

Observed by the implementers: D2 mutations (hand-model window dropped) fail `gradient vs pure-JAX`; `_ordered_add_jvp` tangent `da + db` -> `da` fails on D0. D1's temporary string mutations all failed their `#guard`s; D1 skipped the hand mutation for `iv_real_scan_base`. D3 did NOT run hand mutations for `kv_nat_zero` / `dp_realhist` (tool-call budget exhausted; parked, about 0.25 dispatch: `iter t = 2` must fail the `step_count == 0` pin, `s < t` in `np_dp_realhist` must fail the value pin). Fast differential: PASS in both precisions, 33.0 s each.

## Addendum 2026-11-30: multi-head step-mask fixtures

Landed in three direct-path commits (fixtures, pins plus mutant, docs): `kv_mh`, `kv_mh_dep` and their `32` siblings, the natural softmax KV cache with two heads (`h = 2`, `k = 4`, `v = 3`, `s = t = 6`). `kv_mh`'s step mask `s <= t` ignores the head; `kv_mh_dep`'s is `s <= t and (h = 0 or t - s < 2)` (head 0 attends every causal slot, head 1 the last two); the value guard stays `[s <= t]`. Exact pin `(11, 0, 1)` for each (11 statements, as for `kv_nat`; `scans := 1`), so the nonlin counts go from 74 / 65 to 76 / 67. No production change.

Finding: the runtime reads a rank-2 mask correctly. The emitted softmax record has `shape [2, 6]`, `mask_context_rank 1` and 60 include entries equal to the row-major `[step, h, s]` table; the Iverson table of the value read has iteration shape `[5, 2, 3, 6]` (`[t, h, v, s]`). CONTROL: reshaping the mask row to `reversed(shape)` and transposing in `_run_axiswise_node` fails `kv_mh`, while `kv_nat` (masked shape of rank 1) passes, so no earlier fixture could see a layout bug at masked-shape rank 2. That closes the parked row `Rank>1 masked-shape fixture`.

Pins (`kv_mh_pins`, in `evalplan_nonlin_smoke.py`, run by the full verifier and the fast differential): the mask table and the Iverson table equal the definition; Y, Kn, Vn, Qr, Kh, Vh against the independent numpy model `np_kv_mh` in Lean, eager and jit; head separation (head 0 of `kv_mh_dep` is bit-equal to head 0 of `kv_mh`, head 1 differs by scaled gap 2.394e-1); non-vacuity gaps `kv_mh` / `kv_mh_dep`: coordinate-0 guard 8.375e-1 / 9.588e-1, no guard 5.854e-1 / 5.854e-1, strict `s < t` 8.375e-1 / 8.375e-1, the same table read in the wrong `[s, h]` layout 8.665e-1 / 8.815e-1 (identical in both precisions). Gradients (eager = jit = pure-JAX model, and NumPy central differences): f64 against pure JAX 2.776e-16 / 1.665e-16, against differences 1.234e-10 / 1.355e-10; f32 1.192e-7 for both against pure JAX, against differences 1.390e-7 / 7.226e-8.

Mutant P9 (manifest `jax_iverson_lift_mutations_python.json`, task `MH`): `inc = jnp.reshape(slicer(node)[1], shape)` becomes `inc = jnp.reshape(slicer(node)[1], tuple(reversed(shape))).T`. Observed under the float64 fast differential: the first failure is `AssertionError: kv_mh eager Y: exact-zero pattern differs from Lean` (the manifest `expect` prefix); `kv_nat`, run before `kv_mh`, passed. The mutation was restored by hand and both precisions pass on the restored tree.

Controller gates (2026-11-30): both full nonlin verifiers exit 0 (76 binary64 / 67 binary32), max-plus runner unchanged (72 checked views, 54 refusals), mutation manifest P1-P9 all killed and restored. Not run: `check-lean-drivers.sh` (no Lean driver changed beyond the fixture script). Fast differential: PASS in both precisions, 48.2 s (float64) and 47.2 s (float32) with the nine fixtures.

## Addendum 2026-11-30 (2): mask propagation, the value guard is no longer written

Phase `propagateStepMasks` (`LeanNCD/DSL/Pipeline/MaskPropagation.lean`, between `finalizeScans` and `schedule` in both `TLProgram.compile` and `compileToScheduled`) appends the producer's mask as an Iverson factor to a scan consumer term when ALL of: the term reads the masked tensor with the producer's own index tuple, has no Iverson factor already, reads at least one scan state, and every state factor is a plain read; the producer is a single-writer axiswise statement with a mask, the consumer has identity nonlinearity and sum aggregation. It is the identity elsewhere. Value-neutral because masked entries of softmax / normalize / l2normalize are exactly zero; causality is still decided by the unchanged checker, so a mask that does not certify gets the refusal the hand-written guard would get. Tests: `test/DSL/Pipeline/MaskPropagationTest.lean` (structural, three hand mutants M1-M3 killed) and `ScanIversonRefusalTest` (`kvNatUnguarded` flipped to accepted; the short and hand-guarded spellings give bit-identical `Y`, also windowed).

Source shortening: `kv_nat` and `kv_mh` (+ `32`) drop `· [s ≤ t]` from `Yo`; `kv_nat_win` and `kv_mh_dep` keep it written as the user-written-guard-untouched witnesses. Their pins are unchanged (the producer mask is `s ≤ t`, so the appended table equals the old one).

Reviewer note on a rejected finding: the implementer first reported that the checker ADMITS a `[s ≤ t + 1]` guard. That was an artifact: `refusalCause` returns `none` for a COMPILE error as well as for acceptance, and that program does not compile (`maskAxisNotOutput "Pa" "t"`). The pair of pins was removed. Pitfall for future tests: assert `prepared? ... isSome` or `rendersIverson`, never `refusalCause == none`, to mean "accepted".

## Addendum 2026-11-30 (3): normalize / l2normalize under propagateStepMasks

Landed in three direct-path commits (fixtures, pins plus mutant, docs); no production change. `kv_nrm` and `kv_l2` (+ `32`: `kv_nrm32`, `kv_l232`) are `kv_nat` with `normalize(where s <= t)` / `l2normalize(where s <= t)` as the masked producer and the SHORT value read `Yo[v] := Pa[s] . Vh[v, s]`, so the propagated guard is exercised end to end for producers other than softmax (Lean == JAX eager == JAX jit, with `np_kv_norm` as an independent numpy model). Exact pin `(11, 0, 1)` as for `kv_nat` (accepted first time). Nonlin counts go from 76 / 67 to 78 / 69. Strict float tolerances held, so `TRANSFORMER_FIXTURES` was not extended. `ScanIversonRefusalTest` gains short vs hand-guarded pairs for both producers (`rendersIverson`, `nonTrivial`, bit-equal `Y`, and the producers differ from each other and from softmax).

Conditioning: the signed stock inputs give a live `normalize` sum of 0.115 at step 0, so both fixtures use `kvPosEnv` (`1.5 * abs` of the stock inputs). At factor 1 (abs only) min |live sum| was 0.90 but softmax was nearly normalize (scaled gap 0.005, below the 1e-2 non-vacuity bar), hence 1.5: min live sum / L2 norm 3.049. Observed gaps (numpy model, both precisions): kv_nrm vs softmax producer 2.74e-1, vs no guard 7.95e-1, vs strict `s < t` 8.89e-1; kv_l2 vs softmax 5.65e-1, vs no guard 2.28, vs strict 8.89e-1; kv_l2 vs kv_nrm eager Y 1.20. Fast differential: PASS float64 (51.3 s) and float32 (50.5 s), run in parallel. Gradients are parked (not pinned), as is a head-dependent variant of these producers; the windowed variant is no longer parked (below).

Mutant P10 (manifest, not run by the manifest runner here): the masked normalize row sum treats live slot 0 as masked; first failure `AssertionError: kv_nrm eager Y: exact-zero pattern differs from Lean`. Honest finding: simply dropping the mask from the normalize row sum (`acc + xm[..., i]`) PASSES the fast differential, an equivalent mutant on these fixtures because the unwritten history slots are exactly 0 (their scores add 0), so a runtime that ignored the normalize mask would not be caught by these two fixtures. The windowed fixtures below close that gap (P11 and P12). The earlier "allowed but untested on JAX" claim for normalize / l2normalize producers was not found verbatim in this record or in `guarded_causality_record.md` (grep `untested`); the 2026-11-30 (2) statement that masked entries of all three are zero is now backed by JAX fixtures for all three.

Windowed variants (same addendum, two further commits): `kv_nrm_win` and `kv_l2_win` (+ `32`: `kv_nrm_win32`, `kv_l2_win32`) clone `kv_nrm` / `kv_l2` with the 3-slot window `s <= t and s > t - 3` of `kv_nat_win` as the producer mask (short value read kept: `propagateStepMasks` appends the whole windowed mask), same `kvPosEnv` inputs, pin `(11, 0, 1)` accepted first time. Nonlin counts go from 78 / 69 to 80 / 71 (two fixtures per precision, not four). Why the window: with a pure causal mask `s <= t` the masked slots are UNWRITTEN history cells, exactly 0 on a zero-initialised history, so they add nothing to the `normalize` row sum or the `l2normalize` sum of squares and their outputs are 0 anyway; the mask is value-invisible and a runtime that ignores it is bit-identical. A window masks WRITTEN, nonzero slots (slot 0 from step 3, slot 1 from step 4), so ignoring the mask changes the row sum / norm and the outputs. `kv_norm_pins` covers them with the same pins (window `include` table on the one axiswise node and on the one propagated Iverson factor, numpy model `np_kv_norm(inp, fn, live)` with `live` = the window, `Y[:, 0] == Y0`, `Y[:, 1:]` non-zero). Conditioning: min live sum / L2 norm over all steps 3.0489 for both (binding at step 0, where the window is the single slot 0, so unchanged from the causal fixtures). Non-vacuity gaps (scaled, identical in both precisions up to rounding): `kv_nrm_win` vs softmax-windowed 2.74e-1, vs no guard 7.95e-1, vs the plain causal mask `s <= t` 1.47e-1; `kv_l2_win` vs softmax 4.67e-1, vs no guard 2.28, vs causal 2.82e-1; `kv_l2_win` vs `kv_nrm_win` eager Y 7.13e-1. Fast differential (13 fixtures): PASS float64 53.4 s and float32 53.4 s, run in parallel. Not run here: the full verifiers, the mutation manifest, the max-plus runner.

Mutants (fast differential float64, each restored and the runtime `git diff` empty afterwards): P10 as above; P11 `normalize` row sum `acc + xm[..., i]` (mask ignored) is killed, first failure `AssertionError: kv_nrm_win eager Y: not within rtol 1e-12 / atol 1e-14` (it passes `kv_nrm`, as recorded above); P12 `l2normalize` sum of squares `acc + xm[..., i] * xm[..., i]` (mask ignored) is killed, first failure `AssertionError: kv_l2_win eager Y: not within rtol 1e-12 / atol 1e-14`. Both manifest entries use task `NORM`, verifier `evalplan_nonlin_ivlift_fast`, float64 only. A first run of the new pins failed because the numpy model was called with the default causal `live` instead of the window (Lean and the runtime were right: Lean `Y` matched the window subset exactly); fixed in the pin, no production change.

Parked list now: gradients through the normalize / l2normalize fixtures (not pinned); a head-dependent variant of these producers. The windowed variant is no longer parked.

## Addendum 2026-11-30 (4): kv_nat_inl, projections inlined into the history recurrences

Landed in three direct-path commits (fixture, pins, docs); no production change. `kv_nat_inl` (+ `32`) is `kv_nat` with `Kh[k, t +1] := Wk[k, i] . X[t, i]` and `Vh[v, t +1] := Wv[v, i] . X[t, i]` and no `Kn` / `Vn` statements: 9 statements instead of 11, prepared plan `(9, 0, 1)` against `(11, 0, 1)` (the first tuple component counts assign statements). Added ALONGSIDE `kv_nat`, not replacing it: every other `kv_*` fixture (`kv_hist`, `kv_nat`, `kv_nat_win`, `kv_nat_zero`, `kv_mh`, `kv_mh_dep`, `kv_nrm`, `kv_l2`, `kv_nrm_win`, `kv_l2_win`) and `lin_hist` keep the projection as a producer feeding the scan, and `kv_nat_inl` pins the other shape, a contraction over `i` inside the scan step. Nonlin counts go from 80 / 71 to 81 / 72 (one fixture per precision). The value-read guard is still supplied by `propagateStepMasks`.

Probe (read-only, before landing): the pipeline accepts the inlined program, the emitter renders the Iverson scan node, and `Y` is bit-identical to `kvNatUnguarded`. Omitting the BASE cases instead is a hard `CompileError.missingBaseCase "Kh"` at scheduling, before any plan exists; making that legal needs a semantic decision (an implicit init depends on the sort), so it stays parked.

Pins: `kv_nat_inl` joins `KV_NAT_LIVE`, so `kv_nat_pins` runs on it unchanged (softmax mask table, propagated Iverson table, Lean / eager / jit against `np_kv_nat`, three non-vacuity gaps 7.03e-1 / 4.09e-1 / 5.93e-1, `jax.grad` against pure JAX 5.6e-17 / 6.0e-8 and central differences 1.5e-10 / 1.1e-7 in f64 / f32). New for this shape: the exported tensors are exactly `{Y, Qr, Kh, Vh}`, the plan has 2 top-level nodes (`Qr`, the scan) against 4, and eager `Y` equals `kv_nat`'s within `MODEL_TOL` (observed scaled gap 0.0 in both precisions). `TRANSFORMER_FIXTURES` gained the two names (same tolerance regime as `kv_nat`). Fast differential (14 fixtures): PASS float64 58.4 s and float32 56.4 s, run in parallel. Not run here: the full verifiers, the mutation manifest, the max-plus runner.

Hand mutants (fixture only, restored afterwards, no manifest entry on the Direct path): `Kh` using `Wq` instead of `Wk` is killed by the input-set assertion (`Wk` becomes unused); `Kh` using `Wq` and `Qr` using `Wk` (all inputs still used) is killed by `pin numpy model: kv_nat_inl lean Y`, error 0.297.

Parked: windowed / multi-head / `normalize` variants of the inlined shape and inlining `Qr` into `Pa`: LANDED in addendum 2026-11-30 (5).

## Addendum 2026-11-30 (5): the inlined shape across the KV family, and Qr inlined

Landed in three direct-path commits (fixtures, pins, docs); no production change. Five programs per precision, generated from the source text of `kv_nat_win`, `kv_mh`, `kv_nrm` and `kv_l2` by dropping `Kn` / `Vn` and writing their right-hand sides into the `Kh` / `Vh` recurrences (the 32-bit twins come from the same transformation): `kv_nat_inl_win` (window `s <= t and s > t - 3`, short value read, so `propagateStepMasks` appends the whole window; `kv_nat_win` keeps the guard written), `kv_mh_inl` (two heads), `kv_nrm_inl` / `kv_l2_inl` (`normalize` / `l2normalize` on `kvPosEnv`, causal mask), and `kv_nat_qinl` (`kv_nat_inl` with `Qr` also inlined into the softmax argument, `Kh[k, s] . Wq[k, i] . X[t, i]`). Nonlin counts go from 81 / 72 to 86 / 77. Exact pins: `(9, 0, 1)` for the four, `(8, 0, 1)` for `kv_nat_qinl`, each accepted first time (predicted before running). Same envs as the originals.

Pins: the new fixtures join `KV_NAT_LIVE`, `KV_MH_LIVE` and `KV_NORM_FN`, so every existing pin runs on them (mask and Iverson include tables, Lean / eager / jit against the numpy models, non-vacuity gaps, conditioning 3.0489 for the two normalize fixtures, gradients against pure JAX and central differences for `kv_nat_inl_win`, `kv_nat_qinl`, `kv_mh_inl`). A shared helper `kv_shape_outputs` asserts the exported tensors and the top-level node count per shape (original: 4 nodes, `Kn` `Vn` `Qr` scan; `*_inl`: 2; `*_qinl`: the scan alone, exports `{Y, Kh, Vh}`), and `KV_INL_BASE` asserts each inlined fixture's eager `Y` equals its original's within `MODEL_TOL`: observed scaled gap 0.0 for every `*_inl` fixture in both precisions and, for `kv_nat_qinl`, 2.8e-17 in float64 and 1.5e-8 in float32 (tolerances 1e-12 and 1e-6). That settles the open question from the probe: inlining `Qr` changes the contraction order (`Kh . Wq . X` against `Kh . Qr`), so `Y` is not bit-identical to `kv_nat`'s, but the difference is rounding only. Fast differential (19 fixtures): PASS float64 95.7 s and float32 92.6 s, run in parallel. Not run here: the full verifiers, the mutation manifest, the max-plus runner.

Hand mutants (fixture only, restored afterwards, no manifest entry on the Direct path): `Wk` and `Wq` swapped in the `Kh` recurrence and in `Qr` (`kv_mh_inl`) or in the softmax argument (`kv_nat_qinl`) with all inputs still used, both KILLED by `pin numpy model: <fixture> lean Y`, error 0.297 for each (two separate runs; the printed `Y` rows agree to 15 digits, an observation not traced to a cause). The fast differential now takes about 95 s per precision (it was about 58 s with 14 fixtures), so each per-mutant run through `mutation_python_manifest.py` is about 60% longer.

Parked: base-case omission (`missingBaseCase`, needs an init-rule decision, Full path); windowed variants of the inlined `normalize` / `l2normalize` and head-dependent multi-head (`kv_mh_dep`) inlined fixtures (not run, cost not measured: the window is pinned on `kv_nat_inl_win` and head-dependence on `kv_mh_dep` only in the producer shape); inlining `Qr` in the multi-head, windowed and normalize fixtures.

## Addendum 2026-11-30 (6): explicit empty scan base

**What.** A scan state may start empty by an explicit statement, `Kh[k, 0] := ∅`. Slot 0 then holds the identity `0_K` of the STATE's sort (real `0`, max-plus `-inf`, min-plus `+inf`, Boolean `false`); the sort is decided by the state's other writers exactly as for an explicit base. Omitting a base statement stays `CompileError.missingBaseCase`; the marker is legal only on a statement with a numeric (`.iterAt`) LHS slot and is an elaboration error elsewhere (`H[j, t +1] := ∅`, `Y[i] := ∅`). This resolves the parked row "base-case omission (`missingBaseCase`...)" of addendum (5): the marker is the explicit spelling, omission itself stays an error. Rejected by the owner and not done: a per-tensor `init` marker (would change `Decl`) and implicit omission.

**The trap and the one-arm fix.** The marker elaborates to empty terms with the default `sum` annotation. Task 1 alone is therefore UNSOUND for tropical states: the marker votes `sum`, flips the state to real (observed `maxOverMax` H slot 0 = `0.0`, `realOverMax` accepted). Task 2 adds one arm, `Stmt.isSortNeutral` `| [] => true` (identity nonlinearity is still checked first): an empty sum abstains from `writerVotes`, the recurrence's annotation decides, and `scanStateStmts` rewrites the marker's annotation to the state's `stateAgg`. Observed `maxOverMax` H: `[0,2,3]` before, `[-inf,2,3]` after (equal to an explicit `-inf` twin). The branch was never merged between the two commits.

**Certificate control.** `termCausalityGuards` is unchanged: the marker's init is the state algebra's init, so a real reader of a max-plus marker history is refused exactly as for an explicit base (`stateReadNotCausal "H" "H" 1 0 0`; the reference evaluator gives `D = [0, NaN, -inf]`, the NaN is real), and `maxOverMin` stays refused (`sortCastUnsupported "D" "H"`). Before Task 2 these were accepted.

**Fixtures.** `kv_nat_empty` (`kv_nat_inl` with `Kh[k, 0] := ∅`, `Vh[v, 0] := ∅`, no `K0` / `V0`) and `dp_empty` (`dp_realhist` with `H[j, 0] := ∅` and `H[j, t +1] := maxreduce(W[j, t])`, all `W` negative so a spurious `0.0` slot wins the max in every column), each with a `32` sibling: 86 / 77 to 88 / 79. Pins `(9, 0, 1)` and `(4, 0, 0)` accepted first time. `dp_empty` is exact (diff 0 including `-inf`, no NaN) in Lean / eager / jit; `kv_nat_empty` is 1.1e-16 against numpy in float64 and 3.9e-08 in float32 (tolerances unchanged). Fast differential: 21 fixtures, PASS float64 78.5 s and float32 78.0 s in parallel (it was 95 s with 19).

**Sink slot (not a bug).** With both history bases `∅`, slot 0 is a zero key and a zero value, and still takes softmax weight because `s <= t` includes slot 0: `Kh[:,0] == Vh[:,0] == 0` exactly, and dropping the sink moves `Y` by 0.26 (the non-vacuity gap).

**Reverse trap (documented, not pinned).** The marker cannot pick a tropical sort by itself: `H[j, 0] := ∅` with a plain-`sum` copy recurrence makes the state REAL (slot 0 = `0`); the tropical annotation has to sit on the recurrence, as `dp_empty` does.

**Open edges (parked, Rule 14).** OD-2: a HAND-BUILT AST with empty terms and no `.iterAt` slot (a recurrence, a top-level writer) bypasses the elaborator restriction and compiles; beside a tropical writer the verdict flips `multiWriterAlgebra` to accepted (about 2 dispatches: a new `CompileError` and a `Structural.lean` check). OD-4: `H[j, 0] := ∅; H[j, t +1] := ∅` is a `shape` refusal (the base no longer sizes `j`); a recurrence whose only inputs are scalars is expected to behave the same (NOT run). The categorical `compile` / `tl!` lowering of a marker scan was not audited or run. The `∅` variants of the windowed, multi-head and `normalize` / `l2normalize` KV fixtures and a head-dependent one stay parked, as does a Lean-side mutant that kills `kv_nat_empty` (EB1 cannot: its state is real whatever the vote). Min-plus on JAX is unchanged.

**Mutants.** Lean manifest `papers/explicit_empty_base_mutations_post.json` (EB1-EB6) and the Python half `papers/explicit_empty_base_mutations_python.json` (P1-P3, `kv_nat_empty` / `dp_empty` through `evalplan_nonlin_ivlift_fast`): all observed killed at authoring. EB1 (`| [] => true` reverted) is killed by the Lean `ScanOracle` pin and `ScanEmptyBaseTest`, and on the JAX side only by `dp_empty_pins` (`state_init` of `H` flips to `["zero","neg_inf"]`); the Lean-vs-JAX comparison itself PASSES under EB1 because Lean is consistently wrong. `kv_nat_empty` survives EB1 by construction and pins the marker semantics, the JAX emission of an empty base and the 9-statement plan shape. One equivalent mutant is not in the manifest: skipping the base write when the base node has no terms (the empty node's value equals the state's initial value).

**Execution (2026-12-01/02).** Tasks 1-4 applied from the unmodified patches, one commit each (`b1cbcc07`, `d4278ec0`, `5c7ea4ab`, `5f0a61dd`); no patch needed a hunk change. Task builds: Task 1 targeted 41 s, Task 2 targeted 111 s, Task 3 `LeanNCD` + `JaxExperiment` + `Eval.Plan.ScanCompileTest` plus fixture generation 288 s (88 / 79 fixtures generated). Gates at the final tree: G1 green, default 8846 jobs in 1129 s, then `JaxExperiment` (8528 jobs), `SemanticCoreSpike` (8498) and `IndexedExecutionExperiment` (8730, 1111 s), no `error:` line; G2 green, `88 float64 nonlinearity fixtures within rtol 1e-12 / atol 1e-14` (509 s) and `79 float32 nonlinearity fixtures within rtol 1e-05 / atol 1e-06` (517 s), run in parallel; G3 green, `mutation-manifest.sh --check` printed `manifest OK: 6 entries`, the run killed EB1-EB6 (every cycle broke and restored, every file byte-identical, 2156 s) and `mutation_python_manifest.py` killed P1-P3 and restored the runtime (628 s, float64 only). No survivor, no failing gate, no patch that did not apply.

**Reviews and adjudication.** Three per-task reviews and the two final lenses (`papers/explicit_empty_base_files/review_task{1,2,3}.md`, `review_soundness.md`, `review_wrongreject.md`): no finding above Info. Task 1 and Task 3 diffs are byte-identical to their patches (Task 2's hunks were confirmed equal too). Lens B confirmed no ordinary surface program reaches an empty-terms statement and the `∅` token collides with nothing. Lens A found one Info item, adjudicated as documentation only: a HAND-BUILT top-level group of an empty writer plus a neutral `maxreduce` copy used to be accepted as real (the copy run as `sum`) and is now accepted as max-plus, the correct value under the marker semantics; it is a second hand-built-AST cell of OD-2, not reachable from source. Task 2's review also noted a LOW, parked (about 0.2 dispatch): production `isSortNeutral` returns true for `[]` whatever the LHS, while the test-side `oracleNeutral` still rejects an empty statement whose LHS has a colliding two-axis slot; no surface program or pin has that shape. Not done (Rule 12): the reviewers ran no builds (the controller owned the worktree), so the claims about test and fixture values rest on the controller's gates above.

**Tokens (Rule 6).** `token-report.py` on the execution session, measured before this closing edit: 14.9M cumulative input in total (controller 9.0M over 72 turns, peak context 165k; lens A 3.2M, lens B 0.7M, Task 1 / 2 / 3 reviews 0.4M / 0.7M / 1.0M), against the 175M execution cap and the per-dispatch caps of about 3M and 6M. No overrun. The authoring session's cumulative input was never measured (see the plan), so there is no authoring figure to record.

**Parked items carried forward.** OD-2 (hand-built AST bypass, now with two cells), the reverse-trap pin and a probe of the categorical `compile` / `tl!` lowering (about 0.5), the base-conflict pin (about 0.3), the `∅` variants of the windowed, multi-head and `normalize` / `l2normalize` KV fixtures (about 1 per family), a Lean-side mutant that kills `kv_nat_empty` (about 1), the `isSortNeutral` / `oracleNeutral` LHS-slot disagreement (about 0.2), min-plus on JAX (unchanged). Branches `proto-empty-base` and `proto-empty-base-tasks` were kept for provenance per the plan; see the merge note in the close-out.

## Addendum 2026-12-02 (7): follow-ups to the explicit empty base

Direct path, four items parked by addendum (6), three test commits and one docs commit on top of the merge (Rule 14: only what the owner approved). All values observed with a scratch probe; the scratch file is not committed.

- **Reverse-trap pin (row 14 of `ScanEmptyBaseTest`).** `∅` base + plain-`sum` copy recurrence gives `H = [0, 2, 3]` (real); the explicit `maxreduce(N0[j])` base with the same recurrence gives `[-inf, 2, 3]`; the two differ. Killed by the EB5 mutation (marker carries `max`) on that row.
- **Base-conflict pin (row 15).** `∅` + a `minreduce` base + a `maxreduce` recurrence is refused as `.sourceInvariant (.scanStateAlgebraMismatch "H")`, the same cause as the program without the marker. The refusal is at `prepareEvalPlan`: `compileToScheduled` succeeds for both (so `refusalCause` is the observable; a compile-error probe returns nothing). Killed by replacing the conflict throw in `scheduleAlgebras` with `pure .real`.
- **`isSortNeutral` vs `oracleNeutral` (the Task 2 LOW).** Production returns neutral for an empty statement whatever its LHS slot (observed for a slot over two axes); the test oracle still rejected it. Production is right (an empty sum writes only the identity, and combining identities gives the identity), so the oracle's `collidingSlot` check now applies only to non-empty statements, with one standalone `#guard` in `ScanOracle` (not a `neutralShapes` row: the EB manifests quote line numbers). The shape is unreachable from source (a multi-axis slot in a scan fails `multiAxisScatterLhs`). Killed by reverting the oracle tail.
- **Categorical lowering probe (row 16).** `TLProgram.compile` (what `tl!` runs) accepts every marker program tried (`copyM "max"`, `maxOverMaxM`, the Boolean seed, the coupled scan, the output base, the one-step scan, min-over-min; observed with the scratch probe, row 16 pins only the first three): no error, no phantom initial-state wire. A marker scan routes to the same step count and operator as its explicit twin with exactly one external input fewer (1 vs 2, 2 vs 3, 1 vs 2). The routed operator is `scanAffine` whatever the sort (a max-plus and a real marker scan route to identical steps; observed with the scratch probe, NOT pinned, since pinning a limitation would make a later improvement look like a failure), so the routed term carries neither a scan's sort nor its initial value, marker or not: no new categorical hazard, and nothing evaluable to check against. Row 16 pins the wire COUNT only (the relation to the explicit twin for three pairs, and the absolute counts 1 and 2 for `copyM "max"` and its twin), not which wire. Limits: routing has no marker-specific code, so no marker-specific mutant exists. Mutation F4 (drop the base statements from `ScanStmt.stepStmts`) SURVIVED because that function feeds only the step's degree axes, not its wires (wrong site, not a vacuous pin); F4b (`route` reports `nExternal + 1`) is killed on row 16.
- **Gates.** The three scratch-manifest mutation runs (F1-F3 and F4b) each broke, restored green and left the file byte-identical; the existing manifests' `--check` still passes and the guards they quote (the `neutralShapes` check in `ScanOracle`, rows 1, 2, 4 and 6 of `ScanEmptyBaseTest`, `EmptyMarkerTest`) have not moved, because every addition sits after the last row they reference. Full build at the final tree: default 8846 jobs (989 s) and `JaxExperiment` 8528 jobs, green, no `error:` line. The whole-branch review (`papers/explicit_empty_base_files/review_followups.md`) found the pins and the oracle change sound and three LOW documentation issues (claims not backed by a pin, bare line numbers, wording), fixed here.

Still parked: the hand-built-AST bypass (OD-2, two cells, about 2 dispatches); the `∅` variants of the windowed, multi-head and `normalize` / `l2normalize` KV fixtures (about 1 each); a Lean-side mutant that kills `kv_nat_empty` (about 1); min-plus on JAX.
