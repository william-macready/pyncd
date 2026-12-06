# Min-plus on the JAX bridge: read-only audit (2026-12-02)

Worktree: `.claude/worktrees/min-plus-plan` (branch `worktree-min-plus-plan`, HEAD b4597a67).
Auditor ran NO build/lake/lean/python; no tracked file edited. Line numbers are locators only.
(Heredoc appends were refused by the harness; this file is maintained with Write/Edit instead.)

## B. GATE ANATOMY (written first: A's actions depend on it)

### B.1 The production gate (`leanncd/LeanNCD/Eval/Plan/Executable.lean`, PRODUCTION file)

| Site (identifier) | Current predicate (verbatim) | Min-plus analogue |
|---|---|---|
| `inductive JaxRenderProfile` (~L248) | `realOnly \| maxPlus \| booleanReach`, `deriving BEq`; doc: "`booleanReach` is a SUPERSET of `maxPlus`" | Two choices. (a) ADD a constructor (e.g. `tropical`/`minPlus`) and decide whether `booleanReach` becomes a superset of it, since both emitter call sites pass `.booleanReach`; (b) widen `maxPlus`/`booleanReach` to "both tropical directions". Emitter call sites only ever pass `.booleanReach` (B.2), so (b) is the smaller diff; (a) also needs every `JaxRenderProfile → Bool` match to gain an arm (no wildcard arms in `admitsMaxPlus`, `admitsBoolean`). |
| `JaxRenderProfile.admitsMaxPlus` (private, ~L256) | `.realOnly => false \| .maxPlus => true \| .booleanReach => true` | new `admitsMinPlus` (same table under (b)). |
| `jaxMaxAlgebra : StorageKind → ContractionAlgebra` (private, ~L267) | `.float64 => admittedAlgebraMax \| .float32 => admittedAlgebraF32Max` | new `jaxMinAlgebra`: `.float64 => admittedAlgebraMin \| .float32 => admittedAlgebraF32Min` (both exist in `Check.lean`: `admittedAlgebraMin := tropicalAlgebra .min (1.0 / 0.0)`, `admittedAlgebraF32Min := tropicalAlgebraF32 .min 0x7f800000`). |
| `jaxAssignSupported` (private, ~L309): `let maxPlus := profile.admitsMaxPlus && a.algebra == jaxMaxAlgebra kind` | | add `let minPlus := profile.admitsMinPlus && a.algebra == jaxMinAlgebra kind` |
| same: `let boolSourceOk := maxPlus \|\| boolean \|\| (profile.admitsBoolean && a.algebra == realAlgebra)` | Boolean SOURCE admitted under max-plus | add `\|\| minPlus` IF Boolean->min-plus reads are in scope (B.4: the DSL CAN spell them). |
| same: `unless a.algebra == realAlgebra \|\| maxPlus \|\| boolean do throw (.unsupportedAlgebra nodeIndex a.algebra)` | the ALGEBRA admission | add `\|\| minPlus` |
| same: dest dtype `destSig.dtype == realDType \|\| (boolean && destSig.dtype == .bool)` | tropical dest must be real dtype | unchanged. |
| same: source dtype `(srcSig.dtype == realDType && !boolean) \|\| (boolSourceOk && srcSig.dtype == .bool)` | | unchanged text; follows `boolSourceOk`. |
| `checkJaxScanSupport` (~L423): `unless raw.states[si].initValue == .zero \|\| (profile.admitsMaxPlus && raw.states[si].initValue == .negInf) do throw (.scanNonRealState nodeIndex si)` | `.posInf` refused under every profile | add `\|\| (profile.admitsMinPlus && raw.states[si].initValue == .posInf)`. The gate does NOT tie init to algebra; that tie is `checkScanPlan`'s (`stateInitAlgebraMismatch`, pinned by `ScanIversonRefusalTest.lean::rawPosInfInit`). |
| `checkJaxScatterSupport` (~L396) | `jaxAssignSupported sigs nodeIndex checked.storageKind checked.plan.compute` with DEFAULT profile `.realOnly` | KEEP: tropical scatter stays refused (`unsupportedAlgebra`). |
| docs: `JaxSupportError.scanNonRealState` comment (~L216-222), `JaxRenderProfile` doc (~L242-247), `admitsMaxPlus` doc (~L254), module header (~L33-36) | "a min-plus `.posInf` state is refused under every profile" | DOC rewrite. |

### B.2 The emitter (`leanncd/experiments/jax_bridge/EvalPlanCodegen.lean`)

Profile call sites: exactly two pass a non-default profile, both `.booleanReach`:
`renderAffineNode` (`requireJaxSupport sigs nodeIndex checked (allowUnary := true) (profile := .booleanReach)`, ~L768) and
`renderScanNode` (`checkJaxScanSupport nodeIndex checked (profile := .booleanReach)`, ~L921).

SILENT-MISRENDER HAZARDS (the single biggest risk): the emitter picks record keys from the ALGEBRA / INIT VALUE,
independently of the gate. If the gate is flipped without these edits, min-plus renders as REAL and runs wrong values
with no error:
1. `renderAffineFields` (~L624): `let maxPlus := a.algebra == admittedAlgebraMax || a.algebra == admittedAlgebraF32Max` and
   `(if maxPlus then ", \"algebra\": \"max_plus\", \"semantics\": \"ordered_max_plus_v1\"" else if boolean then ... else "")`.
   A min-plus node gets NO `algebra` key, so runtime `_algebra` treats it as `real` (multiply/add), and its factors carry no
   cast metadata (the real format), so `_check_factors` accepts it. Needs `minPlus := a.algebra == admittedAlgebraMin ||
   a.algebra == admittedAlgebraF32Min`, keys `"algebra": "min_plus", "semantics": "ordered_min_plus_v1"`, and
   `renderAffineTerm ... (maxPlus || minPlus)`.
2. `renderAffineFactor` (~L586) parameter `(maxPlus : Bool := false)` emits `"tag": "read", "bool_to_tropical": True|False,
   "real_to_bool": False`. Min-plus needs exactly these keys (the cast values differ only through the runtime's
   `factor_id`/`reduce_id`), so pass the tropical flag; renaming the parameter is optional.
3. `renderScanNode` (~L937-942): `let maxPlus := raw.states.any (fun st => st.initValue == .negInf)` gates the `state_init`
   pair and the marker is `pyStrLit (if st.initValue == .negInf then "neg_inf" else "zero")`. A `.posInf` state renders as
   `"zero"`, and a scan whose only non-zero state is `.posInf` omits `state_init` altogether (runtime starts it at 0).
   Needs `raw.states.any (·.initValue != .zero)` (or a total match) and a 3-arm match `.zero => "zero" | .negInf =>
   "neg_inf" | .posInf => "pos_inf"`. `StateInit` has exactly three constructors (`RawStep.lean`: `zero | negInf | posInf`),
   so a wildcard-free match makes any future fourth init a compile error instead of a silent `"zero"`.
4. `renderAffineTerm` doc (~L600-604): "(Min-plus is refused by the gate; ...)" -> DOC.
5. `renderScanNode` docstring (~L872-919): key grammar `"state_init": ["zero" | "neg_inf", ...]`, `"max_plus"` only -> DOC.
6. Module header (~L15-32), `JaxCodegenError.unsupportedScanState` comment (~L132-136), `affineReference` policy doc
   (~L1020-1021) -> DOC.
7. `codegenErrorOfSupport` (~L186/191) maps `.unsupportedAlgebra n _ => .unsupportedAlgebra n` and `.scanNonRealState n si
   => .unsupportedScanState n si`: unchanged.

### B.3 Identity values and per-node semantics (min-plus: `⊗ = +`, `⊕ = min`, `0_K = +inf`, `1_K = 0`)

| Quantity | max-plus today (runtime `_algebra`) | min-plus |
|---|---|---|
| algebra tag / semantics | `"max_plus"` / `"ordered_max_plus_v1"` | `"min_plus"` / `"ordered_min_plus_v1"` |
| factor op, factor id | `_ordered_add`, `dtype(0)` | same |
| reduce op, reduce id | `_ordered_max`, `dtype(-math.inf)` | `_ordered_min`, `dtype(math.inf)` |
| out-of-range gather pad | `jnp.where(mask, gathered, reduce_id)` | `+inf` (generic via `reduce_id`) |
| empty term array (`_run_node`, `if not terms`) | `jnp.full(output_shape, reduce_id)` = `-inf` | `+inf` (generic) |
| zero reduction / zero output extent (`_run_term`) | `jnp.full(out_extents, reduce_id)` | `+inf` (generic) |
| empty factor product | `jnp.full(iter_shape, factor_id)` = 0 | 0 (generic) |
| Iverson include | `jnp.where(include, factor_id, reduce_id)` = `0` / `-inf` | `0` / `+inf` (generic) |
| `bool_to_tropical` | `jnp.where(gathered != 0, factor_id, reduce_id)`: true `0`, false `-inf` | true `0`, false `+inf` (generic) |
| tropical unary read | `apply(unary, where(mask, gathered, 1))`, then pad `reduce_id` unapplied | same code path; keyed on `max_plus = factor_op is _ordered_add`, which is ALSO true for min-plus (D) |
| scan `state_init` marker | `"neg_inf"` -> `-math.inf` | `"pos_inf"` -> `math.inf` (NOT generic: D) |
| Lean side | `Dense.lean` gather `if f.boolToTropical \|\| f.realToBool then (if ops.isTrue v then one else pad) else v`; `Scan.lean::runDenseScanWith (zero negInf posInf)` maps `.posInf => posInf` | already implemented; nothing to change |

Ordered min: runtime `_ordered_min` mirrors Lean `minNaN` (first NaN wins; a tie keeps the FIRST operand, `min(+0,-0)=+0`);
`_ordered_max` keeps the SECOND on a tie. Boolean already uses `_ordered_min` as its FACTOR op; min-plus would be its first
use as a REDUCE/term-fold op, so a min-plus fixture should pin the tie order through the reduction and term folds.
UNVERIFIED: that Lean's `tropicalAlgebra .min` reduce is `minNaN` with that tie order (not re-read this session).

### B.4 Boolean source in a min-plus statement: SPELLABLE in the DSL

* `LeanNCD/DSL/Pipeline/ScheduledValidation.lean::checkSortCasts` throws `.sortCastUnsupported nm src` only when
  `a.isTropical && (k == .bool || (k.isTropical && a != k))`: the SOURCE must be tropical (tropical->bool, max<->min).
  A Boolean source (`a = .bool`) is not tropical, so a Boolean read in a `minreduce(...)` statement is ACCEPTED.
* `Eval/Plan/Compile.lean` (~L793, ~L824): `let tropical : Bool := match agg with | .sum => false | .max | .min => true` and
  `boolToTropical := tropical && isBoolSlot sourceSlot`: the read carries the cast in a min-plus statement.
* JAX today: refused at the algebra check (`unsupportedAlgebra`) before any source check.
* Recommendation: INCLUDE (one disjunct in `boolSourceOk`; runtime generic). Excluding it leaves a DSL-legal program refused
  as `sourceDType ... .bool`, which would itself need a new pin. Pin with a min clone of `bool_to_tropical_{true,false}`
  (`EvalPlanMaxPlusSmoke.lean::adversarial`): false must become `+inf`, a `-inf` would be the max-plus bug.
* A max-plus reader of a min-plus history (or reverse) has NO legal spelling (`sortCastUnsupported`): pinned by
  `ScanEmptyBaseTest.lean` Row 5 and `ScanIversonRefusalTest.lean` ("Max-plus reader of a MIN-plus history"). KEEP.

### B.5 Mixed sorts

* Gate: per-state loop in `checkJaxScanSupport`, per-assignment algebra check: a scan with a `.negInf` and a `.posInf` state,
  or a program with max- and min-plus nodes, is admitted item by item once both disjuncts exist; no cross-item coupling.
* Runtime: `_algebra` is per node and `state_init` per state, so mixing is representable. The emitter's `state_init` trigger
  must become "any non-zero init" (B.2 item 3), or a mixed max/min scan emits `neg_inf` for the max state and `zero` for
  the min state.
* Precedent: `EvalPlanMaxPlusSmoke.lean::mixedContextFixture` (`scan_mixed_init_holes`: `S` real/zero + `R` max/negInf in
  one scan, asserted by `sc.states.any (·.initValue == .zero) && sc.states.any (·.initValue == .negInf)`). Pins to add:
  a min clone (`S` real + `R` min/posInf) and a three-way scan (`S` real, `R` max, `Q` min), the only fixture that kills a
  `neg_inf`-for-every-nonzero-state marker bug.

## A. REFUSAL INVENTORY

Search: `rg -n -i "min-plus|minPlus|posInf|pos_inf|min_plus|admittedAlgebraMin|F32Min|MAX-T1-SCAN-MIN|scanNonRealState|unsupportedScanState|unsupportedAlgebra"`
over `leanncd/LeanNCD/Eval/Plan`, `leanncd/experiments`, `leanncd/test/Eval/Plan`, the AGENTS.md files, `papers/jax_*`,
`papers/semantics/jax_*`, READMEs, plus every `papers/**/*.json` manifest.

Layer key: **JAX** = render profile / emitter / runtime (must change); **PLAN** = plan layer, already admits min-plus (must NOT change).
Action key: FLIP (assert acceptance), KEEP (still refused), NEW PIN, DOC. **SILENT** marks a cell that today is not a
refusal at all but a silent fall-through, reached only because an upstream gate refuses first.

| # | Location (identifier) | What it asserts today | Layer | Action when min-plus admitted |
|---|---|---|---|---|
| A1 | `Executable.lean::jaxAssignSupported` (`unless a.algebra == realAlgebra \|\| maxPlus \|\| boolean do throw (.unsupportedAlgebra ...)`) | min-plus assignment refused under every profile | JAX | FLIP (B.1) |
| A2 | `Executable.lean::checkJaxScanSupport` (`initValue == .zero \|\| (profile.admitsMaxPlus && ... == .negInf)`) | `.posInf` state refused (`scanNonRealState`) under every profile | JAX | FLIP |
| A3 | `Executable.lean::jaxAssignSupported` `boolSourceOk` | Boolean source only under max-plus / Boolean / real(booleanReach) | JAX | FLIP if Boolean->min-plus is in scope (recommended, B.4) |
| A4 | `Executable.lean::checkJaxScatterSupport` (default `.realOnly`) | tropical scatter refused (`unsupportedAlgebra`) | JAX | KEEP |
| A5 | `Executable.lean` evidence/candidate path (`jaxSupportOk`, `validateAndConstructKernel`, `einsumStorageAdmitted`; all default `.realOnly`) | tropical evidence refused | JAX | KEEP |
| A6 | `Executable.lean` docs: module header (~L33-36), `scanNonRealState` comment (~L216-222), `JaxRenderProfile` + `admitsMaxPlus` docs (~L242-256) | "min-plus `.posInf` state is refused under every profile" | JAX | DOC |
| A7 | `EvalPlanCodegen.lean::renderAffineFields` (`maxPlus := ... admittedAlgebraMax \|\| ... admittedAlgebraF32Max`) | no refusal: a min-plus node would render as a REAL record | JAX | SILENT -> FLIP (emit `min_plus` keys) |
| A8 | `EvalPlanCodegen.lean::renderAffineFactor` (`maxPlus : Bool`) | cast metadata only for max-plus | JAX | SILENT -> FLIP |
| A9 | `EvalPlanCodegen.lean::renderScanNode` (`raw.states.any (... == .negInf)`, marker `if ... .negInf then "neg_inf" else "zero"`) | `.posInf` would render as `"zero"` / no `state_init` | JAX | SILENT -> FLIP (3-arm total match) |
| A10 | `EvalPlanCodegen.lean` `run_cmd ... "MAX-T1-SCAN-MIN: checked min-plus scan must remain refused"` on `scanMinRefusalRaw` (~L2743-2754) | rendering a checked min-plus scan errors `unsupportedScanState 1 0` | JAX | FLIP: assert `.ok` and `"state_init": ["pos_inf"]` once (clone of `MAX-T1-SCAN`, ~L2722-2736). COUPLED: manifest `papers/semantics/jax_scan_mutations_post.json` entry `JS-L-e4` (gate call dropped) is killed ONLY by this message; it needs a new killer (e.g. a render-side `scanMultiAxis` refusal pin) |
| A11 | `EvalPlanCodegen.lean` `run_cmd ... "MAX-T1-DEFAULT: shared support must remain real-only"` (~L2738-2741) | default-profile support refuses max-plus | JAX | KEEP; NEW PIN: same for `admittedAlgebraMin` |
| A12 | `EvalPlanCodegen.lean` scatter guards with `algebra := admittedAlgebraMax` -> `.unsupportedAlgebra 0` (~L2561-2580) | tropical scatter not rendered | JAX | KEEP; optional NEW PIN min twin |
| A13 | `EvalPlanCodegen.lean` docs: header (~L15-32), `iversonFactor`/`unsupportedScanState` comments (~L100-103, ~L132-136), `renderAffineTerm` doc (~L600-604), `renderScanNode` doc (~L872-919), `affineReference` policy doc (~L1020-1021) | "Min-plus is refused by the gate", key grammar lacks `pos_inf`/`min_plus` | JAX | DOC |
| A14 | `EvalPlanMaxPlusSmoke.lean::gateMatrix` (`run_cmd ... "MAX-T3-GATE-MATRIX"`): `else unless (renderAffineAssign sigs c).toOption.isNone` for `admittedAlgebraMin` | min-plus renderAffineAssign refused; candidate/einsum/kernel doors shut for all three | JAX | FLIP the render half for min; KEEP the four other doors |
| A15 | `ScanEmptyBaseTest.lean` Row 8 comment (~L206) "(The JAX renderer does not take min-plus, with or without the marker.)"; `minOverMinM` accepted (`prepared?`, `valuesAre ... [inf, 2, 3]`) | min-plus only checked on Lean backends | JAX | DOC + NEW PIN `rendersIverson minOverMinM minIns` (UNVERIFIED that the donor carries exactly one Iverson table; the max twins `rendersIverson maxOverMaxM` do) |
| A16 | `ScanEmptyBaseTest.lean` Row 5 (~L148-150) and `ScanIversonRefusalTest.lean` (~L96, ~L138): max reader of a min history `sortCastUnsupported` | no legal spelling | PLAN/DSL | KEEP |
| A17 | `ScanIversonRefusalTest.lean::rawPosInfInit` (~L179-192) | raw +inf init on a real scan refused by `checkPlan` (`stateInitAlgebraMismatch`) | PLAN | KEEP |
| A18 | `test/Eval/Plan/ExecutableTest.lean` Fixture 3 (~L656-672): `rejectedBy (.unsupported (.unsupportedAlgebra 0 admittedAlgebraMin))` via `affineOutcome`/`einsumOutcome` | evidence path refuses min-plus | JAX (evidence) | KEEP |
| A19 | `ExecutableTest.lean` `minPlusScan` (~L2037-2048): `scanVerdictP .maxPlus/.booleanReach ... == some (.scanNonRealState 5 0)` (+ comment ~L2038) | every profile refuses `.posInf` | JAX | FLIP for the admitting profile(s); NEW PIN `.realOnly` still refuses |
| A20 | `ExecutableTest.lean` (~L2055-2059) Boolean state with `.posInf` -> `stateInitNotAdmitted 0 .posInf .bool` | plan checker | PLAN | KEEP |
| A21 | `ExecutableTest.lean` (~L2139-2148) `profVerdict .maxPlus/.booleanReach ... admittedAlgebraMin == some (.unsupportedAlgebra 7 admittedAlgebraMin)` (+ comment ~L2139) | min-plus refused by all three profiles | JAX | FLIP; NEW PIN `.realOnly` refuses min; NEW PIN Boolean source in a min statement (B.4) |
| A22 | `ExecutableTest.lean` (~L1994-2000) `scanVerdict outerSigs tropicalScan == some (.scanNonRealState 5 0)` (realOnly) | realOnly refuses tropical state | JAX | KEEP (also the anchor of manifest `JS-L-g1`) |
| A23 | `ExecutableTest.lean` (~L1681-1688) scatter `algebra := admittedAlgebraMax` -> `unsupportedAlgebra` | tropical scatter refused | JAX | KEEP |
| A24 | Plan layer: `Check.lean::admittedAlgebraMin/F32Min` and lists, `Compile.lean` (`.min => admittedAlgebraMin`, `.minPlus => .posInf`), `Scan.lean` (`.add, .min => .posInf`, `runDenseScanWith ... posInf`), `RawStep.lean::StateInit.posInf`, `Dense.lean`, `Types.lean`, `Kernel.lean`; tests `CompileTest`, `ScanTest`, `KernelDense*Test`, `BoolCastTest`, `ScanCompileTest`, `DualityTest` etc.; `papers/guarded_causality_mutations_post.json` (`gcInitScan admittedAlgebraMin ...`) | min-plus ADMITTED and evaluated | PLAN | no change |
| A25 | `evalplan_affine_runtime.py::_algebra` (`raise ValueError(f"unknown algebra {tag!r}")`) | `"min_plus"` unknown | JAX | FLIP (new branch) |
| A26 | `evalplan_affine_runtime.py::_run_scan_node` (`any(i not in ("zero", "neg_inf") ...)` and `dtype(0 if i == "zero" else -math.inf)`) | `"pos_inf"` invalid | JAX | FLIP; the init expression is a 2-way ternary: adding `"pos_inf"` to the tuple ALONE starts a min state at `-inf` (SILENT) |
| A27 | `evalplan_affine_runtime.py` module docstring (~L18-30, ~L46-47, ~L71-73) | three algebras real/max_plus/boolean, inits zero/neg_inf | JAX | DOC |
| A28 | `evalplan_maxplus_smoke.py` `("unknown_algebra", {"algebra": "min_plus"})` (~L271) on a max-plus node | refusal | JAX | SILENT CHANGE: once `min_plus` exists the case still raises, but for `semantics` mismatch, so it stops testing "unknown algebra". FLIP to a genuinely unknown tag + NEW PIN `min_plus` with wrong semantics |
| A29 | `evalplan_maxplus_smoke.py` `("unknown_init", {"state_init": ["pos_inf"]})` (~L287) | refusal | JAX | FLIP (fails loudly once accepted); use another unknown marker + NEW positive pin |
| A30 | `evalplan_maxplus_smoke.py` `empty_step_unknown_algebra` sets step node `algebra = "min_plus"` (~L294-298) | refusal at zero steps | JAX | SILENT CHANGE as A28; FLIP tag |
| A31 | `evalplan_nonlin_smoke.py` `NEG_INF_FIXTURES` (~L345-361): `np.isposinf(g)` is a failure for those fixtures | -inf-only comparison helper | JAX | NEW (only if min-plus nonlin fixtures are added: a `POS_INF_FIXTURES` twin) |
| A32 | `evalplan_maxplus_smoke.py` `bool_max_plus_semantics` refusal (~L408) | Boolean node with max semantics refused | JAX | KEEP; optional NEW `bool_min_plus_semantics` |
| A33 | `experiments/jax_bridge/README.md` support matrix row "`f64`, min-plus (`admittedAlgebraMin`) \| required \| forbidden (`unsupportedAlgebra`) \| forbidden" (~L229) | forbidden on affineReference | JAX | DOC (affineReference column flips; einsum/evidence stay forbidden) |
| A34 | README scatter table "tropical, Boolean, contextful or unary-read scatter ... `unsupportedAlgebra`" (~L361) | refused | JAX | KEEP |
| A35 | README scan section (~L437-438) "an unsupported initialization such as min-plus positive infinity (`scanNonRealState` / `unsupportedScanState`)" | refused | JAX | DOC |
| A36 | README (~L601-603) "Min-plus, non-real scatter and executable evidence remain outside this capability"; gradient tie note (~L594-600, max-plus only) | refused | JAX | DOC (+ min tie rule: `_ordered_min` keeps the FIRST minimum, so the FIRST minimal element takes the gradient) |
| A37 | README Iverson-lift section (~L628) "Min-plus stays refused by the whole bridge." | refused | JAX | DOC |
| A38 | `leanncd/AGENTS.md` (~L367, ~L393) "... `realToBool`, min-plus, non-real scatter ... remain refused" | refused | JAX | DOC |
| A39 | `LeanNCD/Eval/Plan/AGENTS.md` (~L55) "Real sources in Boolean statements (`realToBool`), min-plus and outer non-empty ... [refused by the JAX gate]" | refused | JAX | DOC; ~L37/41/46 are PLAN facts: no change |
| A40 | `papers/jax_iverson_lift_record.md` (OD-2 ~L24, ~L41, row 7 ~L207, ~L224, ~L415/425/437), `papers/semantics/jax_maxplus_record.md` (~L177, row "Min-plus \| Forbidden" ~L231), `papers/semantics/jax_boolean_reach_record.md` (~L379) | historical "min-plus refused" | records | DOC via addendum/strike-through, never rewrite history |
| A41 | `papers/semantics/jax_maxplus_files/prerequisite_contract.json` `"min_plus"` block | max-plus authoring contract | records | read-only reference (has `min_plus_recip_bits`) |

Counts: 41 rows; JAX-layer action rows 33 (FLIP 12 incl. 3 SILENT emitter + 1 SILENT runtime init, KEEP 9, DOC 9, NEW-only 1,
plus 2 silent-meaning-change Python refusal rows A28/A30); PLAN/no-change rows 4 (A16, A17, A20, A24).

## C. NODE COVERAGE (max-plus on JAX today)

| Node kind | Max-plus rendered? | Gate identifier / evidence | Min-plus scope |
|---|---|---|---|
| outer assign | YES | `renderAffineNode` -> `requireJaxSupport ... (profile := .booleanReach)`; fixtures `iv_maxplus_node`, `adversarial` in `EvalPlanMaxPlusSmoke.lean` | IN |
| scan (base + step assigns, `.negInf` states) | YES | `renderScanNode` -> `checkJaxScanSupport ... (profile := .booleanReach)`; `MAX-T1-SCAN`; `scan_context_holes`, `scan_mixed_init_holes`, `dp_segment`, `dp_empty`, `dp_realhist` | IN |
| scatter | NO | `checkJaxScatterSupport` calls `jaxAssignSupported ... checked.plan.compute` with the default `.realOnly` -> `unsupportedAlgebra`; pinned `EvalPlanCodegen.lean` (~L2561-2580, `.unsupportedAlgebra 0`) and `ExecutableTest.lean` (~L1681-1688); README scatter row | OUT (KEEP) |
| pointwise / axiswise | n/a: no `ContractionAlgebra` field; `checkJaxScanSupport` has `.pointwise _ \| .axiswise _ => pure ()` and outer `renderPointwiseNode`/`renderAxiswiseNode` have no algebra gate | sort-agnostic real arithmetic in both Lean and the runtime. Whether the DSL admits a pointwise/axiswise over a tropical-sorted tensor is UNVERIFIED | OUT (no gate to change) |
| einsum candidate / evidence | NO | `gateMatrix` asserts `checkJaxAssignSupport`, `loweringToAffineTableCandidate`, `loweringToEinsumCandidate`, `validateAndConstructKernel` all refuse max/min/bool | OUT (KEEP) |

## D. RUNTIME ANATOMY (Python)

`leanncd/experiments/jax_bridge/evalplan_affine_runtime.py`:

| Site | Max-plus today | Min-plus analogue / note |
|---|---|---|
| `_algebra` | `"max_plus"` requires `semantics == "ordered_max_plus_v1"`, returns `(_ordered_add, dtype(0), _ordered_max, dtype(-math.inf))`; unknown tag raises | add `"min_plus"` requiring `"ordered_min_plus_v1"`, returning `(_ordered_add, dtype(0), _ordered_min, dtype(math.inf))` |
| `_check_factors` | `max_plus = factor_op is _ordered_add` -> each read needs `tag == "read"`, bool `bool_to_tropical`, `real_to_bool is False`; `boolean = factor_op is _ordered_min` | GENERIC BY IDENTITY: min-plus's factor op is also `_ordered_add`, so the tropical metadata rule applies unchanged. Hazard: if the plan gives min-plus a distinct factor function, min-plus silently falls into the REAL branch (no metadata check). Rename `max_plus` -> `tropical` optional |
| `_run_term` `max_plus` uses | (a) empty source: `if "unary" in f and not max_plus` (tropical: no unary on the pad); (b) unary read: `where(mask, gathered, 1)` -> apply -> `where(mask, value, reduce_id)` | generic via the same identity test; correct for min-plus (pad is `0_K` unapplied, Lean `gatherFactorWith ... (alg.factorOp == .add)`) |
| padding / fills | `jnp.where(mask, gathered, reduce_id)`; Iverson `where(include, factor_id, reduce_id)`; `bool_to_tropical` `where(gathered != 0, factor_id, reduce_id)`; empty output/reduction `jnp.full(..., reduce_id)`; empty factors `jnp.full(iter_shape, factor_id)` | all generic through `reduce_id = +inf` |
| `_run_node` empty-term branch (`if not terms: return jnp.full(output_shape, reduce_id)`) and term fold seeded `reduce_id` | `-inf` | `+inf`, generic |
| `_run_scan_node` `state_init` | accepted `("zero", "neg_inf")`, `dtype(0 if i == "zero" else -math.inf)` | NOT generic: accept `"pos_inf"` and use a 3-way map (A26) |
| `_ordered_add` custom_jvp | tangent `da + db`; primal keeps IEEE signed zeros | generic; tangent at `+inf` finite |
| `_ordered_min` | `where(isnan(a), a, where(isnan(b), b, where(a <= b, a, b)))`: first NaN wins, tie keeps FIRST | used as the reduce/term-fold op for the first time (Boolean uses it as its factor op) |

Runner reference models keyed on `-inf` (max-plus-specific, need min twins only where a min fixture is added):
`evalplan_maxplus_smoke.py::native_path_oracle` (~L20-65, `best = np.full(..., -np.inf)`, Viterbi logic fixtures from
`EvalPlanLogicSmoke.lean::viterbiProg`), `verify` checks (`np.isneginf(holes[1, 0])` ~L225, `false_source_opposing_infinity`
NaN ~L227, `max_multi_term_winners` expected `[2, -inf, 5, 7, 9, nan]` ~L234, `max_reciprocal_partial_oob` `isneginf` ~L462,
mixed init `sorted(node["state_init"]) == ["neg_inf", "zero"]` ~L466-472), `evalplan_nonlin_smoke.py` `NEG_INF_FIXTURES` (~L345-361)
and the dp numpy loops (`np.full(..., -np.inf)` ~L2984, ~L3208).

NaN / inf hazards:
* `+inf + (-inf) = NaN` in a min-plus factor product (pad/false-cast `+inf` meets a `-inf` source). Mirror of max-plus
  `false_source_opposing_infinity` (`-inf` false cast + `+inf` source -> NaN). Lean Dense computes the same IEEE NaN, so it is an
  AGREEMENT pin, not a bug; handled generically. Min clone of that fixture recommended.
* `0 * inf` arises only in REAL statements (Iverson annihilation `0 * stored`, real reader of a `+inf` history). A real reader of
  a min-plus history is refused by causality (`stateReadNotCausal`, Plan AGENTS.md ~L46); post-scan real reads of `+inf` cells are
  plain IEEE in both backends. Generic.
* `jnp.where` + inf under `jax.grad`: branches are the operands themselves (identity derivatives), so no NaN cotangent; max-plus
  `dp_segment` grad pins confirm "no NaN from where + -inf". Expected generic for `+inf`, but UNPINNED: a min twin of
  `dp_grad_pins` is the evidence.
* Tie gradients: `_ordered_min` keeps the FIRST minimum, so the FIRST minimal element in fold order takes the whole gradient
  (max-plus: the LAST maximal, README ~L594-600). Document, do not promise.
* NaN order: first NaN wins in both ops (generic).

## E. THREE-ITEM VERIFICATION (re-derived on the current tree)

**E1. Zero-step validation of pointwise/axiswise `fn`, captures and step writes: STILL OPEN.**
`_run_scan_node` validates, before `if steps == 0: return states`, only (a) the `mask_context_rank` marker on step nodes and
(b) `_check_factors(n["terms"], _algebra(n, dtype))` for `kind == "assign"` step nodes (comment "validate the step block even
when it never runs"). Not validated at zero steps: pointwise/axiswise `fn` (checked only when `_exec_node` runs them), unknown
step-node `kind`, `step_captures` (bound in `body` via `_bind_captures`), and `step_writes` (the `write_idx` loop with
`_check_index` runs after the early return). GOTCHA for the fix: that loop computes `out_size = len(idx) // steps`, a
ZeroDivisionError at `steps == 0`, so the write validation cannot simply be hoisted. Cost: 1 Direct dispatch (hoist capture/write/fn
validation with a zero-step-safe write check; 3-4 negative cases in `evalplan_maxplus_smoke.py`'s empty-step list).

**E2. Zero-step tests start from a record Lean never emits: STILL OPEN.**
`evalplan_maxplus_smoke.py` `empty_step_unknown_algebra`, `empty_step_bad_factor_metadata`, the accept-neighbour (~L294-307)
and `bool_scan_empty_step_bad_include` / `bool_scan_empty_step_include_entry_2` (~L424-441) all take a multi-step Lean record
(`scan_context_holes`, `iter t = 4`) and set `step_count = 0`, leaving stacked tables sized for the original steps; same pattern
in `evalplan_nonlin_smoke.py` `zero_steps_no_table` (~L2942-2945). Lean DOES emit genuine zero-step scans now, with EMPTY
stacked tables: `scan_extentone` (`EvalPlanNonlinSmoke.lean` ~L824; pin `step_count == 0` ~L5599) and `kv_nat_zero`
(`kv_nat_zero_pins`: `aw["include"] == []`, Iverson `([0, 2, 1], [])`), but both are REAL; no max-plus or Boolean Lean-emitted
zero-step record exists, and none of the negative cases uses one. Cost: 1 Direct dispatch (an `iter t = 1` twin of
`contextProg` in `EvalPlanMaxPlusSmoke.lean`, re-point the 4 cases + accept-neighbour). A min-plus slice adding a min
context fixture could add its `iter t = 1` twin at no extra dispatch.

**Follow-up 2026-12-06 (E1/E2 implemented; observations above retained as pre-fix evidence).**
The Python runtime now validates step kinds/functions, captures and local/state/external slots, stacked
factor tables and zero-step-safe writes before returning the base overlay. Empty tables remain legal;
a write output can be a block input. No step executes during zero-step validation.
`scan_context_zero`, `scan_context_zero_min` and `bool_scan_zero` are Lean-emitted extent-one donors
with reference values, consistent inputs and empty stacked tables. The old synthetic zero-step mutations
are replaced; `kv_nat_zero` now includes a step-only relu so function-name regressions also use a genuine
zero-step pointwise node. Both precisions run the same rejection and accept-neighbour checks.
See the bridge README's dated follow-up for current counts and targeted commands; E3 and the other
parked observations are unchanged.

**E3. `JS-T1-04` baseline anchor: RE-OPENED (was fixed 2026-11-22, `a4552839`; line drift broke it again).**
The control lives in `papers/semantics/jax_scatter_mutations_post.json` (not the f32 manifest). Its `old`
(`    | .scatter s => entries := entries.push (← renderScatterNode sigs ni s)\n`) occurs exactly once (`renderAffineNodesArray`),
but its expect `EvalPlanCodegen.lean:2475:0: Expression` now points at an `#eval` line, not a guard. Same drift for JS-T1-01/02
(L2470, a `HashMap.insert` line), JS-T1-03 (L2492, inside a `def`), JS-T1-05 (L2515, blank); only JS-T1-06
(`ExecutableTest.lean:1686`, a `#guard`) still lands on a guard line. `mutation-manifest.sh` requires every expect string in the
mutated log, so 5/6 entries would now fail as "expected text not in mutated build log". Predicted killer of JS-T1-04: the
`#guard (match b5ScatterPrepared with ... renderAffinePlanNamed ...)` at ~L2529 (the mutation is one line for one line, so lines
do not shift). Cost: 1 Direct dispatch (run each mutant once, record observed lines). Same disease elsewhere (see F).

## F. STALE MANIFEST ENTRY (`papers/f32_jax_mutations_post.json`, 15 entries, not ~16)

Method: a read-only Perl counter (scratchpad, decodes JSON and file as UTF-8, counts exact `old` occurrences, prints each
expect pin's target line).

* `old` counts: J1-J14 occur exactly once; **J15 occurs 0 times**: `"        unless boolean do throw (.iversonFactor nodeIndex termIndex fi)\n"`.
  `mutation-manifest.sh` (`old-string occurs {n} times ... (expected 1)` -> exit 125) therefore refuses the WHOLE manifest at `--check`.
* What replaced it: the Iverson lift (`70a24a40`, `papers/jax_iverson_lift_record.md`) deleted that affine rejection;
  `renderAffineTerm` now lowers every Iverson factor to its include table. The inverse ("refusal restored") is already mutant
  `I1` in `papers/jax_iverson_lift_mutations_post.json`. The surviving Iverson refusals are `requireNoIverson` (candidate
  conversions, called by `loweringToAffineTableCandidate` and `loweringToEinsumCandidate`) and `lowerTerm`'s own
  `| .iverson _ => throw (.iversonFactor nodeIndex termIndex fi)` (einsum body).
* Proposal: REPLACE J15 with a live mutant of the candidate-conversion gate (the einsum body arm would be an EQUIVALENT
  mutant for `loweringToEinsumCandidate`, because `lowerTerm` throws the same located error, so mutate `requireNoIverson`):
  ```json
  { "label": "J15 (candidate-conversion Iverson gate requireNoIverson dropped)", "task": "1",
    "file": "experiments/jax_bridge/EvalPlanCodegen.lean",
    "old": "      | .iverson _ => throw (.iversonFactor nodeIndex ti fi)\n",
    "new": "      | .iverson _ => pure ()\n",
    "targets": ["JaxExperiment"],
    "expect": ["EvalPlanCodegen.lean:1716:0: Expression"] }
  ```
  `old` occurs exactly once (rg: only `requireNoIverson` has `ti fi)`). Predicted killers: Fixture 5 `#guard` (~L1716,
  `rejectedWith (.iversonFactor 0 0 1) (loweringToAffineTableCandidate idSigs 0 checked)`: the affine-table candidate would now
  be built, silently filtering the Iverson factor away) and the f32 guard `#guard (match f32IversonPrepared? with ...)` (~L2416,
  `rejectedWith (.iversonFactor 0 0 1) (lowerCheckPlanToCandidate p)`), which is the binary32 reading J15 was written for. Use
  the 2416 pin if one expect is wanted for the f32 manifest's theme. Controller to observe.
* Other entries: no other `old` is 0 or >1. BUT 7 entries carry stale line-pinned expects: J8 (L2196 blank, L2209 a def body),
  J9/J10 (L2208 a `def`), J11 (L2224 a `def`, L2244 a match arm), J12 (`1149:25: Type mismatch` lands in a doc comment), J13
  (L2349 a `def`), J14 (L2375 blank), J15 (L1519 a `def`, L2362 a match arm). J1-J7 pin `ExecutableTest.lean` lines that are
  still `#guard` lines (not verified to be the killing guard). So even with J15 replaced, an unfiltered run would fail J8-J14 on
  "expected text not in mutated build log".
* The same drift hits `papers/semantics/jax_scan_mutations_post.json` (JS-L-e3 L2630, JS-L-e4 L2665, JS-L-e5 L2673, JS-L-c1
  L2684 land on comments/blank lines; JS-L-e4 also depends on A10's message). The newer manifests
  (`jax_iverson_lift_mutations_post.json`, `explicit_empty_base_mutations_post.json` EB3/EB4) use identifier expects
  (`testIversonAffineAccepted`, `did not evaluate to \`true\``), which survive edits elsewhere in the file. A min-plus slice WILL
  add lines to `EvalPlanCodegen.lean`, shifting every line pin below its edits: its own manifest should use identifier/message
  expects only.

## G. kv_nat_empty LEAN-SIDE MUTANT CANDIDATES

Blind spot first: `kv_nat_empty`'s states are REAL, so its empty base yields `0_K = 0`, which equals the scan's default
`"zero"` init. Any mutant that drops the empty base node, drops its base write, or re-sorts it to another sort whose `0_K` is
0 (Boolean) is VALUE-INVISIBLE to it. Only mutants that make slot 0 nonzero can be killed by its pins (`check_np` of Lean/eager/jit
against `np_kv_nat`, `assert np.all(kh0 == 0) and np.all(vh0 == 0)`, and the `kv_nat_empty` vs `kv_nat_inl` gap).
Pipeline for every emitter candidate: build `JaxExperiment`, regenerate with the `EvalPlanNonlinSmoke` driver, run the nonlin
verifier (`evalplan_nonlin_ivlift_fast.py float64|float32`, ~80 s each, covers `kv_nat_empty`).

| Rank | Mutant | Exact `old` (occurs once) | `new` | Build target | Predicted kill |
|---|---|---|---|---|---|
| 1 | G-A empty node tagged max-plus (emitter) | `    (if maxPlus then ", \"algebra\": \"max_plus\", \"semantics\": \"ordered_max_plus_v1\""` (`renderAffineFields`) | `    (if maxPlus \|\| a.terms.isEmpty then ", \"algebra\": \"max_plus\", \"semantics\": \"ordered_max_plus_v1\""` | `JaxExperiment` (compiles; no Lean guard expected to fire: `ScanEmptyBaseTest.rendersIverson` only counts `"iverson"`) | runtime fills Kh/Vh slot 0 with `-inf` -> `kv_nat_empty eager ...` `check_np` AssertionError (the emitter twin of Python P1/P3, same message family `AssertionError: kv_nat_empty eager Kh`/`Y`). Real-sort-only: `dp_empty` is already max-plus (unchanged), so `kv_nat_empty` (+32) should be the ONLY killer. Highest value. Must be re-anchored after the min-plus slice edits this line. |
| 2 | G-B phantom scalar term for an empty node (emitter) | `  let terms := String.intercalate ", " termStrs.toList` (`renderAffineFields`) | `  let terms := if termStrs.isEmpty then "{\"iteration_shape\": [], \"output_pos\": [], \"reduction_pos\": [], \"factors\": []}" else String.intercalate ", " termStrs.toList` | `JaxExperiment` | runtime: one factor-free scalar term = `1_K` broadcast into the output: real slot 0 = `1` -> `kv_nat_empty eager` `check_np`/`kh0 == 0`; also kills `dp_empty` (max: `0` instead of `-inf`) and `max_empty_terms` in the max-plus driver. Not exclusive. |
| 3 | G-C empty term fold seeded `1_K` (production Dense) | `  return foldScalars reduceOp reduceId termAccs` (`Dense.lean::denseValueAtWith`) | `  return foldScalars reduceOp (if a.terms.isEmpty then factorId else reduceId) termAccs` | production `LeanNCD` (large rebuild) then `JaxExperiment` | killed EARLY by `ScanEmptyBaseTest.lean` `#guard valuesAre realOverRealM xIns "H" [0, 2, 3]` (~L133; `valuesAre` compares `runPreparedDense`), likely also test/Eval/Plan empty-assign tests; on the Python side `kv_nat_empty lean ...` vs numpy. Poor kv_nat_empty discriminator, expensive. |
| 4 (control) | G-D `state_init` marker inverted (emitter) | `      pyStrLit (if st.initValue == .negInf then "neg_inf" else "zero")) ++` (`renderScanNode`) | `      pyStrLit (if st.initValue == .negInf then "zero" else "neg_inf")) ++` | `JaxExperiment` (`MAX-T1-SCAN` text pin `"state_init": ["neg_inf"]` should fire at build) | expected to SURVIVE `kv_nat_empty` (real-only scan emits no `state_init`); killed by `MAX-T1-SCAN`, `dp_segment` (`dsc["state_init"]`), `scan_mixed_init_holes`. Demonstrates the blind spot. |

Recommendation: G-A as the Lean-side `kv_nat_empty` killer (1 manifest entry, 1 cycle). To make `kv_nat_empty`-style pins
see sort votes (EB1) at all, the fixture needs a TROPICAL empty-base twin (e.g. a min-plus `kv`-free DP with `D[j, 0] := ∅`),
which becomes possible only after min-plus lands on JAX (dp_empty is the max-plus one).

## H. TEST FILES TO CLONE

| File | Lines | Max-plus-specific | Generic |
|---|---|---|---|
| `experiments/jax_bridge/EvalPlanMaxPlusSmoke.lean` | 458 | `gateMatrix` (~30 lines, must FLIP anyway), `rawFixture`'s `a32` mapping (only `admittedAlgebraMax -> admittedAlgebraF32Max`), `adversarial` (~48, all `admittedAlgebraMax`), `mixedContextProg`/`contextProg` (`maxreduce` DSL) and `mixedContextFixture`/`contextFixture` (~110, near-duplicate bodies), `ivBaseProg`/`ivUnstacked` (~40) | `dense`, `retag32`, `compile`, `prepare`, `pyTensor32`, `vectorRaw`, `blScanFixture` (generic DSL-program scan fixture), `main`; Boolean section (~160 lines, unrelated) |
| `experiments/jax_bridge/evalplan_maxplus_smoke.py` | 561 | `native_path_oracle` + `verify_gradient_points` (~150, Viterbi logic fixtures), `verify` max-plus asserts (~L224-330, ~L445-561) | loaders/`run`, refusal-case harness (copy/deepcopy + expect raise), Boolean section (~L330-445) |
| `experiments/jax_bridge/run-evalplan-maxplus.py` | 55 | names only (`.cache/maxplus`, bundle names) | builds `JaxExperiment Eval.Plan.ScanJaxGateTest`, runs drivers `EvalPlanLogicSmoke.lean` (logic.py) + `EvalPlanMaxPlusSmoke.lean` (checked.py), both precisions |
| `experiments/jax_bridge/EvalPlanLogicSmoke.lean` | 213 | `viterbiProg` (`maxreduce`, Boolean `Allow` source = bool->tropical cast) | `reachProg` (Boolean) |

Registration points: `experiments/jax_bridge/check-lean-drivers.sh` (`run_driver EvalPlanMaxPlusSmoke "$OUT/evalplan_maxplus_smoke.py"`,
~L60; a new driver needs one `run_driver` line); `lakefile.toml` `JaxExperiment` globs = `["EvalPlanCodegen", "ScanAffineEmitTest",
"ScanIversonRefusalTest", "ScanEmptyBaseTest"]`: drivers are NOT globbed (run via `lake env lean --run`), so a new driver needs no
lakefile change; only a new library test module would. README: run line (~L31), "Current rendering and evidence boundary"
matrix (~L229), scan section (~L437), (~L601-603), Iverson-lift (~L628), "Verified environment and commands" (~L707+).

Recommendation: EXTEND IN PLACE (parametrize by algebra), not clone. Reasons: (1) drivers cannot import each other (not in a
lib glob), so a clone duplicates ~120 lines of helpers; (2) `gateMatrix` in the max-plus driver must change anyway; (3) the
runner, `check-lean-drivers.sh` and both precisions come for free. Concretely: give `rawFixture` a total `toF32Algebra` map
(Max->F32Max, Min->F32Min, real->F32), add `minAdversarial` (min twins of `bool_to_tropical_{true,false}`, `*_empty_terms`,
`*_bare_oob`, `false_source_opposing_infinity` with a `-inf` source, multi-term winners, reciprocal oob), a `minreduce`
`contextProg` twin, a three-way real/max/min mixed scan, and its `iter t = 1` zero-step twin (E2); add a `minreduce`
shortest-path twin of `viterbiProg` in `EvalPlanLogicSmoke.lean` for the Boolean->min cast at DSL level. Python: a
`verify_min` block plus `native_path_oracle(..., op=min)`. Expected growth ~+200 Lean, ~+250 Python lines; rename of the
driver files is optional and NOT recommended (manifests and records name them). If GPT-executed patches must stay small,
split: T1 production gate + emitter + runtime (+ flips A10/A14/A19/A21/A26/A28-A30), T2 fixtures/verifier, T3 docs/manifest.

## Budget

~70 tool calls of 90; context well under the 6M-token cap. No build, lake, lean or python run; no tracked file edited.
One scratch Perl script (read-only counter) in the session scratchpad.
