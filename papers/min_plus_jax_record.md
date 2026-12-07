# Min-plus on the JAX bridge: slice record (v2, descriptor first)

Slice: make MIN-PLUS (`(+, min, +inf, 0)`, `admittedAlgebraMin` / `admittedAlgebraF32Min`) render and run on the JAX bridge
(`affineReference`), for assignments and single-axis scans, in binary64 and binary32. Max-plus is the template
(`papers/semantics/jax_maxplus_record.md`); the Iverson lift (`papers/jax_iverson_lift_record.md`) is the neighbouring slice.
Base commit `b4597a67` on `main`; prototype branch `proto-min-plus-v2`. An earlier prototype (v1, branch
`proto-min-plus-tasks`) mirrored max-plus and was superseded by this one. The sections down to "Parked" are authoring-time
evidence; the two sections after it are filled at close-out.

## Decisions

1. Owner decision 2026-12-03, "Option B, refactor first": after v1 worked but duplicated max-plus, make the tropical DIRECTION one
   descriptor first (a behaviour-preserving refactor with max-plus as the only member), then add min-plus as one table row (compile-guided in Lean, `TropicalDir.all` included via `TropicalDir.mem_all`; the Python tables and the emitter strings are guarded only by the runner and fixtures).
2. No new render-profile constructor. `.maxPlus` (and its superset `.booleanReach`) keep their meaning and admit every direction;
   the constructor `.maxPlus` keeps its historical name. The default `.realOnly` profile refuses all of it, so every non-affine caller
   (evidence, einsum, candidate, scatter) is unchanged.
3. A Boolean source read by a min-plus statement is admitted (true -> `0`, false -> `+inf`, exact checked cast flag preserved); so is
   an Iverson factor (`where(include, 0, +inf)`).
4. Scatter, pointwise and axiswise stay out by design (default `.realOnly` scatter gate; pointwise/axiswise nodes carry no algebra field). (Scatter superseded 2026-12-06: see `papers/tropical_scatter_record.md`.)
5. One slice, no plan-layer change: the plan layer already admitted and evaluated min-plus.
6. No `File.lean:NNN` locators in shipped prose; identifiers only.

## What the audit found (read-only audit, 2026-12-02)

The audit inventoried 41 places that assert, or silently assume, "min-plus is refused on JAX": 33 in the JAX layer (12 to flip, 9 to
keep, 9 doc rows, 1 new-only, plus 2 Python refusal cases whose meaning changes silently) and 4 plan-layer rows that must NOT change.
The load-bearing finding was four SILENT rows, places that are not refusals but fall-throughs reached only because an upstream gate
refuses first: the emitter chose its record keys from the algebra (`renderAffineFields`, `renderAffineFactor`) and the state-init marker
(`renderScanNode`, `.posInf` would render as `"zero"`) independently of the gate, and the runtime started a scan state from a
two-way `zero`/`neg_inf` conditional, so adding `pos_inf` to the accepted tuple alone starts a min state at `-inf`. A gate-only change
therefore renders min-plus as REAL with init `0`: no error, wrong values. The audit also found 25 legacy manifests already failing
`--check` at the base, and two parked runtime hardening items (zero-step validation, zero-step negative tests).

## The descriptor design and why

The hazard is structural: three independent places (gate, emitter, runtime) each had to learn a new direction, and forgetting one
compiles and runs. v2 gives each layer ONE descriptor and makes every match wildcard-free:

- Production `LeanNCD/Eval/Plan/Executable.lean`: `inductive TropicalDir` (`max`, `min`) with `.algebra` (per storage kind),
  `.initValue`, `.all`, `.ofAlgebra?` (storage-kind agnostic, used by the emitter) and `.ofAlgebraFor?` (the gate). ONE
  `JaxRenderProfile.admitsTropical` (replaces `admitsMaxPlus`), `JaxRenderProfile.admitsStateInit` (`.zero` always; `.negInf`/`.posInf`
  iff the profile admits tropical AND some direction starts there) and the `tropical` flag of `jaxAssignSupported`. Adding a direction
  is a compile error until every table has its row.
- Emitter `experiments/jax_bridge/EvalPlanCodegen.lean` (the JAX strings live here): `tropicalAlgebraTag`, `tropicalSemantics`,
  `stateInitMarker` (the `.posInf` arm renders `pos_inf`; the base's silent `"zero"` fallback is gone); node keys selected through
  `TropicalDir.ofAlgebra?`; the affine renderers take one `tropical` flag.
- Runtime `experiments/jax_bridge/evalplan_affine_runtime.py`: tables `_TROPICAL` (`max_plus`, `min_plus`: semantics, reduce op,
  reduce identity, display name) and `_STATE_INIT` (`zero`, `neg_inf`, `pos_inf`); `_algebra` returns a 5-tuple carrying an explicit
  tropical flag (replacing the base's `factor_op is _ordered_add` identity test, a real second use now existed). Unknown tag or
  marker raises, never defaults.
- Reuse: numpy models for the DP fixtures take a direction (`TROPICAL_NP`, `reader_include`); the runner cases are shared by
  direction. The three `dp_min_*` Lean programs are deliberate clones of their donors, because `tlprog!` literals cannot be
  parametrised by direction.

## v1 (mirror) versus v2 (descriptor) in numbers

Same non-docs paths (`leanncd/LeanNCD`, `leanncd/experiments`, `leanncd/test`), `git diff --shortstat`:

| | v1 `b4597a67..64d8e0b4` | v2 `b4597a67..da713897` |
|---|---|---|
| files / insertions / deletions | 13 / +1019 / -164 | 11 / +1073 / -251 |
| the three production files (gate, emitter, runtime) | +223 / -77 | +299 / -88 |
| prototype commits (excl. docs) | 8 | 10 (T1a, T1b, T1c x2, T2a, T2b, T3, T4, T5a, T5b) |
| Lean mutants in the new manifest | 6 (E1-E3, G1-G3) | 10 (E-a..E-g, G-a..G-c); 17 after the review follow-up (adds E-h, E-i, G-d, H-a..H-d) |
| Python mutants | 5 (R1-R5) | 5 (R1-R5); 6 after the hygiene commit (adds R6) |

v2 is NOT smaller: it adds about 75 more inserted lines in the three production files (the refactor touches the max-plus path too)
and takes ten prototype commits against v1's eight. What it buys is that the audit's central hazard class cannot be reintroduced by a gate-only or table-only change, and
the next direction is a table row. v1 guarded the same hazard with pins after the fact; v2 prevents it at compile time and keeps the pins.

## Verification summary (observed)

- Fixtures: nonlin differential 88/79 -> 91/82 (`dp_min_segment`, `dp_min_realhist`, `dp_min_empty`, each with a `32` sibling),
  last observed `wrote 91 binary64 fixtures ... and 82 binary32 ...`. Fast differential `evalplan_nonlin_ivlift_fast.py`: 21 -> 24
  fixtures; observed 78.7 s float64 at the restore check of manual cycle MC-1 (was 78.5 s / 78.0 s with 21).
- Max-plus runner, per precision, old `72 checked views, 54 refusals, 56 source views, 5 gradient input points, 20 point-forward views,
  20 gradient views`; new `106 checked views, 80 refusals, 56 source views, 5 gradient input points, 20 point-forward views,
  20 gradient views, 8 min-plus gradient views` (observed final lines for both precisions).
- Lean pins: `tropicalDirListed` (exhaustiveness of `TropicalDir.all`) at the end of `test/Eval/Plan/ExecutableTest.lean`; emission pins
  `MAX-T1-NODE-KEYS`, `MAX-T1-SCAN-MIN` (flipped: now an acceptance pin), `MIN-T1-DEFAULT` (default profile stays real-only),
  `MIN-T1-SCAN-F32`, `MIN-T1-SCAN-MIXED`, `MIN-T2-NODE-KEYS` in `EvalPlanCodegen.lean`; `ScanIversonRefusalTest` min-plus matrix
  (`minOverMin` accepted, `realOverMin` refused `stateReadNotCausal`, `minOverMax` a `sourceInvariant` refusal); `ScanEmptyBaseTest`
  Row 17 (the `∅` min-plus scan). `EvalPlanMaxPlusSmoke.lean` has 17 min-plus driver cases; `evalplan_maxplus_smoke.py` merges max and
  min cases by direction (`bool_min_tie_order`, `min_multi_term_tie_grad`).
- Hazards and their pins: (1) gate-only admission -> removed by the descriptor, guarded by the emission pins above; (2) runtime
  marker-to-value map, guarded by `dp_min_segment` / `dp_min_empty` and mutant R2; (3) empty-term base takes its keys from the
  recurrence's algebra, see MC-1.

## Mutation evidence

Lean manifest `papers/min_plus_jax_mutations_post.json` (17 entries, all killed; E-h, E-i, G-d and H-a..H-d were added by the review follow-up, see below): E-a `TropicalDir.algebra` min float32 arm returns the
f64 algebra; E-b `TropicalDir.initValue` min starts at `-inf`; E-c `tropicalAlgebraTag` min renders the max tag; E-d `tropicalSemantics`
likewise; E-e `stateInitMarker` renders a `posInf` state as `zero`; E-f `TropicalDir.ofAlgebra?` searches only max; E-g `TropicalDir.all`
drops min (since the `mem_all` follow-up it dies at that theorem's build error, before `tropicalDirListed` runs); G-a `boolSourceOk` loses the tropical flag; G-b the default `.realOnly` profile admits tropical;
G-c `admitsStateInit` stops admitting `posInf`. Python manifest `papers/min_plus_jax_mutations_python.json` (R1-R5 at execution, all killed; the hygiene commit later added R6, the tag lookup hashing a 0-d numpy tag): R1 the
`min_plus` reduce identity is `-inf`; R2 `pos_inf` starts at `-inf`; R3 the empty-term fill returns zeros under min-plus; R4
`_ordered_min` is `jnp.minimum` (killed by `bool_min_tie_order`: every factor product starts at `+0`, so the nonlin fixtures cannot see a
signed-zero tie); R5 a false Boolean source casts to `-inf` under every tropical algebra. R4, R5 and R6 need the gitignored
`.cache/generated_evalplan_maxplus_smoke{64,32}.py` bundles: regenerate with `run-evalplan-maxplus.py --python <venv python>`.

MC-1, a MANUAL cycle (it is not a manifest entry: `mutation-manifest.sh` reads only the build log, and this mutant builds green, so the tool
would report a survivor). Mutant: in `renderAffineFields` the node-key selection tags any assignment with no terms max-plus
(`if a.terms.isEmpty then some TropicalDir.max else TropicalDir.ofAlgebra? a.algebra`). Observed: targeted `JaxExperiment` build
green (8528 jobs, 54 s); regenerate 91/82 fixtures (24 s); the fast verifier fails after 6 s with `kv_nat_empty eager Kh: non-finite
value` (slot 0 is `-inf`). Probing the 24 fast-verifier fixtures one by one on the mutated module: 22 pass and exactly two die,
`kv_nat_empty` (the ONLY killer among the real-sort fixtures, the point of the cycle) and `dp_min_empty` (slot 0 gets `-inf`, not `+inf`);
`dp_empty` passes (already max-plus). Restore: `git checkout --` the emitter, rebuild green (48 s), regenerate, fast verifier exit 0.

Legacy manifest repairs (so every legacy manifest keeps passing exactly as at the base): ten entries re-anchored in T1c because the
refactor removed their `old` text (J4, BR-T1-BOOL-SRC-LEAKS-REALONLY, MAX-L-DEFAULT, JS-L-g1, BR-T2-NO-BOOLEAN-NODE-META,
BR-T2-IVERSON-ADMITTED-EVERYWHERE, MAX-P-first_state_init-64/32, MAX-P-zero_init-64/32; the T1c commit message says nine but lists
ten); in T5a `f32_jax` J15 now mutates `requireNoIverson` (its old anchor was gone) and the JS-L-e4 killer is the `unsupportedScanAxes`
pin (the old killer, `MAX-T1-SCAN-MIN`, flipped to acceptance). A failing `#guard` prints only `File.lean:LINE:0: Expression`, so an
`expect` string of a `#guard` mutation quotes a line of the PATCHED tree and goes stale on any later line shift.

## Parked (Rule 14; none is needed for the goal)

Historical list at min-plus landing. Follow-up 2026-12-06: E1/E2 are now implemented together on the
Direct path (runtime guards and genuine Lean zero-step fixture provenance); the entries below retain
the original pre-fix observations. Current scope/counts: the bridge README's zero-step follow-up.

- Min-plus on scatter, pointwise and axiswise: the gates are default `.realOnly` / absent by design; owner decision. (Scatter superseded 2026-12-06: see `papers/tropical_scatter_record.md`; pointwise and axiswise remain parked.)
- `∅` KV-variant fixtures (windowed, multi-head, normalize) in min-plus or max-plus: about 1 dispatch each.
- Zero-step runtime validation (audit E1): pointwise/axiswise `fn`, captures and step writes are not validated at zero steps; a naive
  fix hits `ZeroDivisionError` in `len(idx) // steps`. About 1 Direct dispatch.
- Zero-step test record (audit E2): the zero-step Python negative tests start from records Lean never emits. About 1 Direct dispatch.
- OD-2: a raw plan built by hand bypasses the explicit-empty-base restriction (hand-built-AST bypass). About 2 dispatches.
- 35 pre-existing stale line locators in legacy manifests (J8-J14, BR-T2 four entries, JN-T1-01..08, JS-L-e3/e5/c1, JS-T1-01..05) and
  about 90 legacy entries whose `old` anchor no longer occurs once at the base (B5-C02, JN-T1-01/02/08, BR-T3
  `iverson_admitted_in_maxplus-64/32` among them): pre-existing drift, untouched.
- The three `dp_min_*` Lean programs stay clones of their max-plus donors (observation, not a task: `tlprog!` literals cannot be
  parametrised by direction).
- Algebra tag / state-init marker hashing (executor review): FIXED by the hygiene commit "min-plus hygiene: match algebra tag and
  state-init marker by equality, as base did" (`_row` in the runtime; pinned by a numpy 0-d metadata check in
  `evalplan_maxplus_smoke.py` and by the Python mutant R6; the max-plus runner summaries are unchanged).
- Duplicated NumPy oracles (executor review): FIXED by two hygiene commits ("share the NumPy winner-count and tie-freedom oracles
  by direction", "share the prefix winner-count oracle by direction"): `segment_tie_model` and `prefix_winner_counts` take a
  direction and read `np.argmax`/`np.argmin` from `TROPICAL_NP`; min is never evaluated as negated max. Full float64 and float32
  smokes were run after the first commit, the fast differential after both.
- Stale inline emitter comments (executor review): FIXED by the follow-up commit "min-plus follow-up: fix emitter and runtime
  comments that contradict the code" (same line count, so no manifest locator moved).
- Pre-existing numeric Lean line locators in prose: FIXED in the maintained docs (every `AGENTS.md`, `leanncd/docs/*.md`, the
  READMEs) by the hygiene commit "docs: replace numeric Lean locators with identifiers in maintained docs". Left as dated records:
  `docs/superpowers/`, `leanncd/docs/superpowers/` and `papers/`. `leanncd/docs/test_portfolio.md` was also stale (it named
  `StMatP'.toStMatP_wellFormed`, which no longer exists, quoted an outdated predicate-aggregation guard, and mis-stated the
  theorem inventory and the AggOp steps): FIXED by merges 7320f44d and bb11f75a. A later audit of the rest of that doc
  (every backticked identifier against the repo, the linked files, the `#lspec` file count, the `KG-*` count, the
  `predicatePrograms` (10) and `scatterPrograms` (9) corpus sizes against their `#guard`s) found three further stale claims,
  now fixed: 17 files (18 on disk; `ScatterNonlinRejectTest` was unlisted), "105 assertions" (136 named `test` entries) and
  "all 19 `KG-*` gaps" (`KnownGapTest` cross-references 18). Not verified: the "7 entries" of the curated three-way scan set
  (no `length` guard exists for it) and the prose status of each gap row.

## Follow-up after independent review (2026-12-05)

Two independent reviewers (adversarial soundness; evidence and docs) found nothing above Low. The follow-ups, each a Direct commit
on top of the merge: the stale emitter and runtime comments, the cast-metadata refusal naming its algebra (`min-plus read requires
explicit cast metadata`; the max-plus text is byte-identical), `TropicalDir.mem_all` (an incomplete `TropicalDir.all` is a build
error), the doc wording on what is compile-guided (Lean only; the Python tables are guarded by the runner and fixtures), this
parked-list completion, and the mutation-coverage gaps, closed by seven new Lean entries (observed failure logs, every `expect`
copied from them): E-h and E-i (`tropicalAlgebraTag`/`tropicalSemantics` render the max direction with the min text; killed by the
message pin `MAX-T1-NODE-KEYS`); H-a (`termCausalityGuards` admits only the max identity) and H-b (a real-written history no longer
certifies a tropical reader) kill `rendersIverson minOverMin`/`minOverReal` and the `ScanEmptyBaseTest` Row 17 render guards; H-c (an
opposite-infinity history certifies any reader) kills the `realOverMin` refusal; H-d (`checkSortCasts` rejects only a max-plus
statement) kills the `minOverMax` refusal; G-d (the scatter compute half graded under the tropical-admitting profile) kills the
scatter refusal pins; G-b now also builds `JaxExperiment` and lists every observed failing pin. Not killable as a separate
mutant: the Row 17 `pos_inf` marker clause (any `posInf` marker mutant also breaks `EvalPlanCodegen`'s own pins, and the Row 17 test
module is downstream of that module, so it never builds; H-a kills the Row 17 guards by refusing the render). E-g's `expect` was re-observed for that reason: `TropicalDir.mem_all` now fails first (an `unsolved goals` error at the theorem; the exact locator is in the manifest entry), so no mutant reaches the `tropicalDirListed` pin separately (it is redundant to the theorem). Locator-only `expect`s
of older entries are unchanged and still go stale on a line shift. Parked, not addressed: Python-side gaps (R1-R6 run float64
only; no mutant for the Iverson annihilator under min or for the min gradient views).

## Value-grep sweep (slice-plan checklist; stale values and wording this slice moved)

Live-doc scope: whole repo minus `.lake`, `.cache` (ignored), `papers/` (dated records, patches, authoring files), `leanncd/docs/superpowers/plans/`
and one unrelated test label (`RouteFragmentCorpusTest`, "21 fixtures"). Two README sentences quote the PREVIOUS runner counts on purpose
and are excluded by their marker text. Command (run from the worktree root; it MUST print nothing and exit 1):

    git grep -n -I -E -i -e '88 float64|79 float32|88/79|88 fixtures|88 binary64|79 binary32|21 fixtures|twenty-one Iverson-lift|72 checked views|54 refusals|max-plus is the only|refuses min-plus|min-plus is refused|min-plus (refused|unsupported)|admitsMaxPlus|jaxMaxAlgebra|min-plus stays refused|min-plus,? non-real scatter|`realToBool`, min-plus|no min-plus|min-plus[^.|]{0,40}not supported|min-plus and native traceback|min-plus[^.|]{0,40}not enabled' --and --not -e 'as of the Iverson-lift slice' --and --not -e 'was `72 checked views' --untracked -- . ':(exclude).lake' ':(exclude)papers' ':(exclude)leanncd/docs/superpowers/plans' ':(exclude)leanncd/test/DSL/Pipeline/RouteFragmentCorpusTest.lean'

Result at the T6 working tree: zero hits (exit 1). The same command with `-c` against `HEAD` before T6 (`... HEAD -- . ':(exclude)...'`):
`leanncd/AGENTS.md:2`, `leanncd/docs/test_portfolio.md:1`, `leanncd/experiments/jax_bridge/README.md:4` (7 stale lines, all fixed by T6;
the `test_portfolio.md` line said min-plus is not enabled by the max-plus JAX capability).
Historical hits deliberately left (dated records and plans, per the rule not to rewrite history): `papers/jax_iverson_lift_record.md`
(OD-2 "no min-plus JAX", the 88/79, 21-fixture and 72/54 runner values of its own addenda), `papers/semantics/jax_scan_record.md`,
`papers/semantics/jax_causality_certificates_scope.md` ("Min-plus is refused by the JAX bridge altogether"),
`papers/semantics/jax_boolean_reach_*` and `jax_maxplus_*` (plans, patches, evidence: `admitsMaxPlus`, `jaxMaxAlgebra`),
`papers/jax_iverson_lift_files/` and `papers/explicit_empty_base_files/` (reports, patches), `leanncd/docs/superpowers/plans/2026-11-28-jax-iverson-lift.md`
and `2026-11-30-explicit-empty-base.md`.

## Execution results (filled at close-out)

| Item | Value |
|---|---|
| Base commit / branch tip | Pre-package main `598e92f8`; required package fast-forward to execution base `12133a60`; branch `min-plus-exec`. Gated/reviewed tip `f9d1c5ecb4199ee133cfc403520a971cec4f13c8`; measured pre-close-out tip `218d8440dde6e15a4607377c8750eae0bd615038` after owner-authorized non-rebasing integration of local main `c812eef8bd277166e12a4c4354310f03aba98ec1` (three unrelated course docs only). Non-course tree unchanged; reviewed and integrated binary branch diffs byte-identical. |
| Per-task commits (T1a..T6) | T1 `e8f70a06ae6007b839561dcb9199cdcdeb07748c`; T2 `b9ae2af9b6ba2f2d30c8a1ad6b16ced8ca016bfd`; T3 `fa4821acc743e9f3c219f24f5b87c04235301afe`; T4 `3c3cf1c84f11f2e5156f1a3bc2158624a34e5141`; T5 `8be99611bfed2592ab43e80e307acfe91408e749`; T6 `f9d1c5ecb4199ee133cfc403520a971cec4f13c8`. Six unmodified patches, exact staged statuses/post-image blobs and working-tree spot hashes verified per task; all patch SHA-256 fingerprints rechecked unchanged. Required attribution in every task commit. |
| Builds run (commands, seconds) | All builds through `bash leanncd/scripts/lake-build.sh` with the execution worktree's `leanncd` directory. Baseline `JaxExperiment`: exit 0, 8528 jobs, real 132.39 s. T1 and T2 `JaxExperiment Eval.Plan.ExecutableTest Eval.Plan.ScanJaxGateTest`: exit 0, 8533 jobs each, real 26.48 / 27.57 s. G1 single call `LeanNCD Tests JaxExperiment SemanticCoreSpike IndexedExecutionExperiment`: exit 0, `Build completed successfully (8990 jobs).`, real 1448.05 s, no error diagnostics or skipped target. MC-1 mutant/restored `JaxExperiment`: exit 0, 8528 jobs each, real 23.27 / 19.53 s. Runner-owned targeted builds included in runner timings below; mutation/control builds included in mutation timings below. GEN real seconds: baseline 16.55; T1 16.44; T4 16.57; G3 step 2 16.65; MC-1 mutant/restored 16.95 / 16.77; conditional final revalidation 16.70. |
| Full smokes (`evalplan_nonlin_smoke.py float64`, `float32`) | G2 both exit 0. Real float64 line: `91 float64 nonlinearity fixtures within rtol 1e-12 / atol 1e-14 of Lean (eager + jit)`; real 841.64 s. Real float32 line: `82 float32 nonlinearity fixtures within rtol 1e-05 / atol 1e-06 of Lean (eager + jit)`; real 823.51 s. These summaries appear first, not last; additional pins run afterward. Final non-timing line in both: `jit(grad) finite and non-trivial for gelu, softmax and causal softmax`. Counts match; no silently skipped checks. |
| Fast differential, both precisions | T1: 21 expected fixtures each, exit 0, wall 91.5 / 91.1 s (real 93.31 / 92.92 s). T4: 24 expected fixtures each, exit 0, wall 94.4 / 93.4 s (real 96.14 / 95.13 s), ending `dp_min_segment`, `dp_min_realhist`, `dp_min_empty` and their `32` siblings. Both T4 line-set comparisons: `missing 0 added 3`. Conditional post-G3 refresh: GEN 91/82, both fast runs exit 0, 24 expected fixtures, wall 98.8 / 97.9 s (real 100.70 / 99.88 s). T1 byte oracle: both nonlin modules and all eight max-plus files byte-identical to pre-patch baselines; every cmp silent exit 0, including both runtime logs. |
| Max-plus runner, both precisions | Baseline and T1: `PASS max-plus64: 72 checked views, 54 refusals, 56 source views, 5 gradient input points, 20 point-forward views, 20 gradient views` and `PASS max-plus32: 72 checked views, 54 refusals, 56 source views, 5 gradient input points, 20 point-forward views, 20 gradient views`. Both runs exit 0; real baseline 130.02 s / T1 118.16 s. T3: driver `max-plus: generated 18 checked edge cases, 17 min-plus cases, 18 Boolean raw fixtures`; `PASS max-plus64: 106 checked views, 80 refusals, 56 source views, 5 gradient input points, 20 point-forward views, 20 gradient views, 8 min-plus gradient views` and `PASS max-plus32: 106 checked views, 80 refusals, 56 source views, 5 gradient input points, 20 point-forward views, 20 gradient views, 8 min-plus gradient views`; exit 0, real 132.06 s. G3 regeneration and final conditional refresh repeat those exact final summaries, exit 0, real 152.55 / 144.07 s. |
| Manifest verdicts (`mutation-manifest.sh --check` and run; `mutation_python_manifest.py`) | Tool selftests exit 0: `mutation-manifest selftest: 128 checks passed`; `selftest PASSED`. G3 seven unfiltered --checks exit 0: `manifest OK: N entries, N selected, every old-string unique`, N = 10 min-plus, 15 f32, 11 scan, 9 Boolean reach, 2 max-plus, 6 explicit empty, 6 scatter. T1 filtered --checks 9 entries/3 selected and 2 entries/1 selected green; legacy Lean Boolean 3/3 (86.48 s) and max 1/1 (34.50 s) final tables PASS with `Control build at end: PASS (1/1 exit 0).` T1 Python four MAX-P entries each `PASS ... \| killed \| restored (control deferred)`, exit 0, no CONTROL FAILS, real 194.37 s. G3 new Lean E-a..E-g/G-a..G-c: 10 verdicts, final table 10/10 PASS, real 164.00 s. G3 legacy scan/Boolean/f32/empty/scatter: 5/1/8/2/1 verdicts and all final-table PASS, real 103.37 / 23.54 / 132.60 / 267.79 / 37.11 s. Every Lean run exit 0, expected failure seen and byte-identical restore yes, final `Control build at end: PASS (1/1 exit 0).` G3 Python R1-R5 each `PASS ... \| killed \| restored (control deferred)`, exit 0, no CONTROL FAILS/FAIL/SURVIVED/NOT RESTORED, real 365.57 s. Successful Python final controls intentionally silent per owner ruling. MC-1: mutant build green, GEN 91/82, FAST64 exit 1 at `AssertionError: kv_nat_empty eager Kh: non-finite value:` (Kh slot 0 -inf rather than 0.0), real 7.60 s; restored emitter blob `4dd43986b8d58f0490ff01c7148de27f1429607f`, diff empty, restored build/GEN green, FAST64 exit 0 with 24 expected fixtures, wall 93.5 s / real 95.09 s. Global --check delta exactly f32 125 -> 0 plus new min-plus Lean 0/Python py-bad=0 rows; 19 pre-existing Lean exit-125 manifests and one Python py-bad=2 manifest remain unchanged/parked. Every post-mutation index refresh silent exit 0. No survivor, failed expect or unrestored file. |
| Value-grep sweep re-run | T6 and close-out exact sweeps with required `.superpowers` exclusion: empty output, exit 1 each. Close-out sweep ran after measured results-table fill and advanced-main integration. |
| Whole-branch review | Initial T1 review incomplete after the stale-index STOP and does not count. Restart after T2 commit completed all eight immutable diffs and ten re-anchors (185 s): one P3 non-emitted array-metadata compatibility finding, adjudicated no-action/parked. Final Lens A complete (334 s), no findings. Lens B complete (391 s), all 23 changed paths/count evidence reviewed: three P3 findings (optional gradient-oracle reuse, stale inline emitter comments, pre-existing prose locators), each adjudicated no-action/parked. No load-bearing finding, no fix dispatch or source change. Review findings persisted verbatim by controller when agent scratch writes were unavailable. Reviews are clean Lens A and adjudicated T1/Lens B, not all finding-free. After authorized advanced-main integration, binary whole-branch diff is byte-identical to the reviewed diff. |
| Deviations | The Task 5 patch carries the one-line locator refresh of `BR-T2-NO-BOOLEAN-NODE-META` (Task 1 re-anchors it, Task 5 refreshes it for the final tree). Two historical STOPs withdrawn by owner: over-broad Python final-table requirement (Python controls intentionally silent), and T2 stale cached index stat after mutation restoration (authorized refresh/retry succeeded). Standing index refresh applied immediately before every later indexed patch apply and after mutation/restoration. Task 6 stale README spot hash overridden by authoritative `blob_hashes.md` (`d300851363d70c9ee0cb625dfe867129c77395c8`; AGENTS `4ad03bacc4e60b6ba4e952c494bcc88f3dc06fba`); no patch or expect edited. Owner accepted cheap baseline C capture before B, initially blank-line notes file and rejected 1200-second wait (600-second wait then completed; no run rerun for that rejection). Required initial three-command order took precedence over interleaved branch/status checks. T1 review restarted from beginning after T2, by ruling; the extra incomplete dispatch is recorded. Reviewer scratch write denial handled by owner-authorized controller persistence. Read-only seven G3 --checks parallel; actual mutation/build/regeneration runs serial. G2 summaries first rather than last; G1 literal error-colon grep has one informational PlanFaultsTest fixture-label hit, no actual diagnostic. MC-1 exact source edit via apply_patch, then prescribed single-file restore; optional one-by-one probe not repeated, as plan permits. Conditional post-G3 GEN/RUNNER/both FAST revalidation run. Unrelated primary course work never edited/staged/stashed/reverted; owner cleaned it and authorized one non-rebasing integration merge `218d8440dde6e15a4607377c8750eae0bd615038` before close-out, preserving six task hashes and identical reviewed diff. Four P3 review items remain parked, about one Direct dispatch each if wanted; no scope expansion. No required gate skipped, no push. |
| Execution tokens | not measured (no Claude Code session id). Reviewers reported no turn/context breach; their cumulative totals and context peaks were not measured. No measured token total or proven cumulative-budget claim is substituted. Authoring token total remains for the controller. |

## Authoring token total (filled by controller)

| Item | Value |
|---|---|
| Authoring + prototype + review tokens | not measurable per slice: the authoring session (id `99c15b45-61c8-4e1a-96f3-0b35a9c7d60b`) also covers earlier slices, the tooling slices and the follow-ups, so `slice-plan/token-report.py` on it gives a session total, not a min-plus total. Rule 6's authoring target (about 50M) is therefore neither shown met nor shown breached. |
