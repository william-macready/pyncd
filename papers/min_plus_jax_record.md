# Min-plus on the JAX bridge: slice record (v2, descriptor first)

Slice: make MIN-PLUS (`(+, min, +inf, 0)`, `admittedAlgebraMin` / `admittedAlgebraF32Min`) render and run on the JAX bridge
(`affineReference`), for assignments and single-axis scans, in binary64 and binary32. Max-plus is the template
(`papers/semantics/jax_maxplus_record.md`); the Iverson lift (`papers/jax_iverson_lift_record.md`) is the neighbouring slice.
Base commit `b4597a67` on `main`; prototype branch `proto-min-plus-v2`. An earlier prototype (v1, branch
`proto-min-plus-tasks`) mirrored max-plus and was superseded by this one. The sections down to "Parked" are authoring-time
evidence; the two sections after it are filled at close-out.

## Decisions

1. Owner decision 2026-12-03, "Option B, refactor first": after v1 worked but duplicated max-plus, make the tropical DIRECTION one
   descriptor first (a behaviour-preserving refactor with max-plus as the only member), then add min-plus as a compile-guided table row.
2. No new render-profile constructor. `.maxPlus` (and its superset `.booleanReach`) keep their meaning and admit every direction;
   the constructor `.maxPlus` keeps its historical name. The default `.realOnly` profile refuses all of it, so every non-affine caller
   (evidence, einsum, candidate, scatter) is unchanged.
3. A Boolean source read by a min-plus statement is admitted (true -> `0`, false -> `+inf`, exact checked cast flag preserved); so is
   an Iverson factor (`where(include, 0, +inf)`).
4. Scatter, pointwise and axiswise stay out by design (default `.realOnly` scatter gate; pointwise/axiswise nodes carry no algebra field).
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
| Lean mutants in the new manifest | 6 (E1-E3, G1-G3) | 10 (E-a..E-g, G-a..G-c) |
| Python mutants | 5 (R1-R5) | 5 (R1-R5) |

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

Lean manifest `papers/min_plus_jax_mutations_post.json` (10 entries, all killed): E-a `TropicalDir.algebra` min float32 arm returns the
f64 algebra; E-b `TropicalDir.initValue` min starts at `-inf`; E-c `tropicalAlgebraTag` min renders the max tag; E-d `tropicalSemantics`
likewise; E-e `stateInitMarker` renders a `posInf` state as `zero`; E-f `TropicalDir.ofAlgebra?` searches only max; E-g `TropicalDir.all`
drops min (killed by `tropicalDirListed`); G-a `boolSourceOk` loses the tropical flag; G-b the default `.realOnly` profile admits tropical;
G-c `admitsStateInit` stops admitting `posInf`. Python manifest `papers/min_plus_jax_mutations_python.json` (R1-R5, all killed): R1 the
`min_plus` reduce identity is `-inf`; R2 `pos_inf` starts at `-inf`; R3 the empty-term fill returns zeros under min-plus; R4
`_ordered_min` is `jnp.minimum` (killed by `bool_min_tie_order`: every factor product starts at `+0`, so the nonlin fixtures cannot see a
signed-zero tie); R5 a false Boolean source casts to `-inf` under every tropical algebra. R4 and R5 need the gitignored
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

- Min-plus on scatter, pointwise and axiswise: the gates are default `.realOnly` / absent by design; owner decision.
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
| Base commit / branch tip | |
| Per-task commits (T1a..T6) | |
| Builds run (commands, seconds) | |
| Full smokes (`evalplan_nonlin_smoke.py float64`, `float32`) | |
| Fast differential, both precisions | |
| Max-plus runner, both precisions | |
| Manifest verdicts (`mutation-manifest.sh --check` and run; `mutation_python_manifest.py`) | |
| Value-grep sweep re-run | |
| Whole-branch review | |
| Deviations | |

## Authoring token total (filled by controller)

| Item | Value |
|---|---|
| Authoring + prototype + review tokens | |
