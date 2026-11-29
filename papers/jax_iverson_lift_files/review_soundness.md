# T4 SOUNDNESS review

Scope: committed branch `5c6d203b..f13a2299`; mutable source read only from `leanncd/.cache/review-snapshot`. Static review only: no builds, probes, mutations, staging, or source edits. Gate results remain the controller's responsibility.

## Checkpoint 1

`renderAffineTerm` preserves every factor's order and emits an `iversonIncludeTable` over the same full positional iteration basis as sibling read tables. `_run_term` selects algebra identities for the predicate factor, folds from the factor identity, then reduces from the reduction identity. It does not short-circuit excluded reads. Thus real `0 * NaN/inf` and max-plus `-inf + +inf` remain nonfinite; annihilation claims require the causality restrictions and finite/domain assumptions, not IEEE absorption for arbitrary values.

`_check_factors` validates the include table's length and exact integer 0/1 entries but does not certify causality or validate an Iverson record's extra keys. These unchecked-record cases are being assessed against the documented boundary, not treated as a new checked-plan guarantee.

## Checkpoint 2

`algebraStateInit`, `termCausalityGuards`, both source-facing and raw scan causality loops, and the final `prepareEvalPlan` check remain unchanged. Source failures use `PlanCompileCause.scan`; raw checker failures use the `invalidPlan` channel. Cross-algebra compatibility and bare-read restrictions have not been relaxed.

The runtime rejects explicit `"pos_inf"` initialization, but accepts unchecked `"neg_inf"` state read by a real assignment and unchecked unary-plus-Iverson records: no runtime causality certificate exists. README accurately distinguishes this from the checked emitter contract. Dropping only Boolean node algebra/semantics while retaining read cast keys still fails; TOTAL metadata removal can run as real, including pre-existing empty-factor/no-Iverson cases.

Scan step tables and axiswise step masks occupy distinct `id(record)` entries and share the same step slicer. Base execution has no slicer/shape shift; zero-step returns after validating assignment factors and step-mask markers. `require_close` requires matching negative-infinity locations and rejects positive infinity and NaN before finite comparison.

Entry sweep: `generateForward` reaches refusing `lowerTerm`; both candidate conversions invoke `requireNoIverson` before filtering; plan candidates refuse unsupported node kinds; binary32 einsum remains storage-refused and binary32 affine candidates retain the located Iverson refusal.

## Final verdict

**ACCEPT soundness, with one minor documentation FIX below.** No high-confidence introduced wrong-value/NaN regression for checked emitted plans was found. No load-bearing unfixable finding: **not BLOCKED**. This is not a build, runtime, gradient, mutation, or integration pass. Those gates remain pending.

### Concrete findings and dispositions

| Finding | Disposition | Evidence and consequence |
|---|---|---|
| Stale `JaxCodegenError` Iverson descriptions | **FIX**, minor documentation only | `iversonPredicateFailed` still says “Boolean-algebra nodes only”, although `renderAffineTerm` now invokes its evaluator for real/max-plus too. `iversonFactor` still lists a scatter compute-half refusal, although `renderScatterNode` has no `requireNoIverson` and now shares the unconditional Iverson renderer. Correct the descriptions; retain all existing algebra/unary/causality guards. This is not evidence of an incorrect numerical fold. |
| Guard-false nonfinite and unary records can reach Python without certification | **ACCEPT with reason**, documented unchecked-record boundary | `_check_factors` checks include syntax, not causality, finite inputs, unary domains, or state/reader compatibility. The runtime is an executor of emitted checked records, not a replacement Lean checker. The lift expands supported factor algebras, not that trust boundary. Do not relax the owner-fixed guards. |
| Missing dedicated real scan-base and combined-mask fixtures | **ACCEPT with reason**, owner-parked gaps | Shared unstacked computation and distinct stacked mask/factor keys support static correctness; they are not substitutes for dedicated numerical observations. No new fixture requested here. |

### Demanded hazards

| Hazard | Verdict | Adjudication |
|---|---|---|
| (a) Eager guard-false real `0*x` / max-plus `-inf+x` | **ACCEPT with reason** | Real `x=NaN,+inf,-inf` can produce NaN; max-plus `x=NaN,+inf` can produce NaN, while finite or `-inf` operands remain absorbing. Reads, unary operations, and earlier factor products are evaluated before exclusion. The same factor order/identities are used as Lean, so no blanket finite-output guarantee follows. Compatible unwritten state initializes at finite zero or the reader's identity; arbitrary input nonfinites, domain failures, or overflowing written computations are not certified away. |
| (b) Opposite infinity / raw and JSON bypass | **ACCEPT with reason** | `checkStateInitTie` ties direct assignment writers in both blocks to initialization; `termCausalityGuards` excludes incompatible init from Iverson certification. Source `realOverMax` has its located `.scan` refusal; max-over-min is rejected earlier by the DSL cast gate. Checked raw `+inf` retagging fails `stateInitAlgebraMismatch`; consistent opposite-infinity raw writers have library `causalityFailure` pins. Python explicitly rejects `pos_inf`, but an unchecked neg-inf history read as real can yield NaN. Removing scan init and semantics together silently changes all states to zero. These are unchecked-record cases, not an admission route through `CheckedScanPlan`. |
| (c) Unary beside Iverson / unwritten `sin(-inf)` | **ACCEPT with reason** | An Iverson guard cannot certify a unary state read. A normally causal unary read, external unary read, or mask-certified unary may coexist with Iverson: unary-plus-Iverson is not universally forbidden. Unchecked Python records accept such pairs and evaluate the unary first, so unwritten `sin(-inf)` can produce NaN. Affine rendering's existing unary support and mask sole-consumer rule are unchanged; candidate/einsum unary refusal remains. |
| (d) `where` gradients, absorbing rows, f32 infinity, signed zero | **ACCEPT with reason** | Include is static, and the selected identities are constants, not an input-dependent inactive `inf` expression. Max-plus factor addition uses `_ordered_add`'s explicit JVP `da+db`; ordered max is selection, not multiplication by infinity. `iverson_hist_pins` checks finite eager/JIT gradients in both precisions, excludes the absorbing output row from the loss, and checks its `D0` derivative is zero with total derivative 12. It does not prove every tropical gradient or supply the parked DP finite-difference oracle. Real multiplication by a genuinely nonfinite operand can still cause nonfinite derivatives. The real JIT `+0 + -0` seed divergence is pre-existing, explicitly documented, and not fixed or claimed bit-exact here. |
| (e) Every einsum mode refuses | **ACCEPT with reason** | `lowerTerm` throws at the original all-factor index; `lowerAssign`, `lowerPlan`, `generateForward`, and `generateNamed .einsumOnly` reach it behind their support/storage gates. Both standalone candidate conversions call `requireNoIverson` before `filterMap`. `lowerCheckPlanToCandidate` uses the affine candidate conversion and rejects scan/scatter/nonlinear kinds. Binary32 forward/einsum doors fail storage admission; binary32 affine candidates retain the located Iverson refusal. Earlier dtype/algebra/unary failures can legitimately take precedence. |
| (f) Stripped Boolean records and silent keys | **ACCEPT with reason** | Removing just node algebra/semantics leaves read cast keys and is refused. Removing those AND every read's Boolean metadata yields a real record, including Iverson-only, empty-factor, and reduction records; the no-Iverson variants predate the lift. Max-plus has the analogous total-loss boundary. Unknown node/factor tags and explicit wrong semantics are refused; unknown extra fields are not generally schema-checked. In particular an Iverson record ignores extra `unary`, source/gather, and cast fields because its validated tag/include branch returns first; missing real read `tag` defaults to read. Scan init/semantics total loss defaults to zero, and a capture with both `external` and `state` chooses external. Low-level helpers also do not furnish whole-plan certification. The emitted records preserve those discriminators; README honestly describes total metadata loss. |
| (g) `NEG_INF_FIXTURES` exception | **ACCEPT with reason** | Applies only to `dp_segment`/`dp_segment32` by fixture token. Shape/dtype are checked first; NaN and positive infinity in the result fail; negative-infinity masks must match coordinate-for-coordinate. Replacing matched cells by zero then requiring both arrays finite catches bad expectations too. A wrong-sign infinity, NaN, shifted pattern, or finite replacement cannot be concealed. Independent DP pins additionally require exact arrays and the absorbing-row pattern. |
| (h) Unstacked/base indexing and step mask plus Iverson | **ACCEPT with reason** | `allCoords` enumerates the full positional basis, not output-only coordinates. No scan/base slicer means include reshapes to that basis; `output_pos ++ reduction_pos` controls transpose afterward. Step context is required at position zero by `renderScanBlockNodes`, and `_exec_node` drops only that leading axis. `_run_scan_node` separately keys `id(axiswise node)` and `id(Iverson factor)`; both select the same step row, so neither overwrites the other. Base tables remain unstacked; zero-step avoids stacked reshapes and returns the base overlay after factor/mask validation. The combined case is unprobed; residual real-base coverage remains parked. |

### Every coverage-table S cell

“No S cell” means no additional silent/unpinned issue is asserted by that row, not complete universal test coverage.

| Row | S-cell disposition | Reason |
|---|---|---|
| 1 real scan step | **ACCEPT with reason** | Real scan-base fixture explicitly parked. `iverBase` render pin plus max-plus base value pin exercise the common unstacked path; neither is a dedicated real-base execution pin. |
| 2 max-plus scan step | **ACCEPT with reason** | No listed S cell. `dp_segment` includes the absorbing row and both precision fixtures; final numerical gate pending. |
| 3 Boolean scan | **ACCEPT with reason** | No listed S cell; existing grow/shrink tables exercise step dependence. Boolean factor semantics are unchanged. |
| 4 non-scan real node | **ACCEPT with reason** | D1 implementation gap closed by `iv_real_node`; excluded large positive values make ignored include numerically visible. Final execution evidence belongs to G-A. |
| 5 non-scan max-plus node | **ACCEPT with reason** | D1 implementation gap closed by `iv_maxplus_node`; excluded large positive values expose either ignored include or zero instead of `-inf`. Same first mutant assertion is not an ambiguity in this soundness mechanism. |
| 6 einsum candidates | **ACCEPT with reason** | No listed S cell; explicit gates dominate extraction, including binary32 routing. |
| 7 min-plus | **ACCEPT with reason** | No Iverson-specific min-plus pin is needed for this lift's admission policy: algebra/state gates refuse before rendering factors. Owner explicitly keeps min-plus refused. |
| 8 cross-algebra state read | **ACCEPT with reason** | Max-plus reader of real-written history is compatible with zero initialization, hence can use Iverson certification. Dedicated fixture is owner-parked; not grounds to relax the opposite-infinity guard. |
| 9 unary state read | **ACCEPT with reason** | JAX-level unary-under-Iverson refusal pin parked; the unchanged bare-read check and library witness are load-bearing. Raw-record bypass adjudicated above. |
| 10 mask-only history | **ACCEPT with reason** | No combined-mask-plus-Iverson fixture. The same step extent, separate record keys, and shared slicer establish no static indexing conflict; dedicated pin remains parked. |

### Cells outside the coverage table

For guard-only free-axis reads, classify the **reading algebra versus history-writing algebra/init**, not source-name spelling:

| Reader | Real / zero writer | Max-plus / neg-inf writer | Min-plus / pos-inf writer | Boolean / zero writer |
|---|---|---|---|---|
| Real | **ACCEPT**: compatible zero | **ACCEPT refusal**: incompatible guard init | **ACCEPT refusal**: incompatible guard init; JAX min-plus writer refused too | **ACCEPT**: Boolean-capable rendering admits Boolean source with zero init; no hidden cast |
| Max-plus | **ACCEPT**: compatible zero; parked pin | **ACCEPT**: own identity | **ACCEPT refusal**: opposite infinity; DSL/raw/JAX gates | **ACCEPT**: supported Boolean-to-tropical source conversion; zero init compatible |
| Min-plus | **ACCEPT refusal**: JAX algebra gate regardless of compatible zero | **ACCEPT refusal**: JAX gate plus incompatible guard init | **ACCEPT refusal**: JAX gate even though own identity | **ACCEPT refusal**: JAX min-plus gate |
| Boolean | **ACCEPT refusal**: real source in Boolean destination is unsupported | **ACCEPT refusal**: unsupported source and incompatible init | **ACCEPT refusal**: unsupported source and incompatible init | **ACCEPT**: zero init, existing Boolean semantics |

These are guard-certification decisions, not blanket cross-algebra bans on already-causal reads. A strictly causal read does not need Iverson permission. All rows retain the existing source/assignment/storage gates; no cross-algebra, unary, or non-normal-form guard relaxation is proposed.

Other positions and kinds:

- **ACCEPT with reason — base versus recurrence writers:** direct assignment outputs in both blocks are initializer-tied. Nonlinear-produced outputs and base capture pass-throughs have no assignment algebra tie, as documented by `checkStateInitTie`; their stored values are not certified finite. This is unchanged, not a newly introduced numeric guarantee.
- **ACCEPT with reason — own state, another state, external input, published earlier-scan state:** captured current-scan states are checked individually by input slot and state initializer. Every original read factor index is preserved. External inputs have no unwritten-state causality obligation. `checkScanBlockStatePins` remains responsible for earlier published histories; base capture of a current state is rejected. No string-name rematching was introduced.
- **ACCEPT with reason — assignment, scatter, pointwise, axiswise, scan:** assignment/base/step share the factor renderer; real scatter compute shares it too, while scatter keeps real-only/unary/context admission and unchanged placement. A scatter-specific Iverson numerical fixture is not claimed. Pointwise/axiswise nodes carry no factor array; masked axiswise include has its own validated marker. Scan blocks have only assignment/pointwise/axiswise evidence, so unchecked nested-scan/scatter records do not establish checked support.
- **ACCEPT with reason — empty/multiple/permuted factors and terms:** Iverson preserves factor order and seed, including unary neighbours and multiple predicates. Empty product/reduction/output boundaries preserve each algebra's identities. Hand-built checked non-scan terms may permute positional axes; tables and transpose agree on that basis. Scan step permutation is explicitly refused unless context is at zero.
- **ACCEPT with reason — entries beyond candidates:** named/positional affine plans, standalone `renderAffineAssign`, fixture construction, `renderScanNode`, and both Python public plan entries share the same rendering/execution primitives. Both precision carriers use those folds. Public lower-level render/build helpers are not substitutes for the outer support/scan checker. Scatter fast mode changes placement reduction, not Iverson evaluation; no new fast-mode equivalence guarantee is made.

### Documentation and pending gates

Live README/AGENTS scope changes correctly describe real/max-plus affine admission, unchanged einsum/min-plus refusal, finite-gradient fixture scope, and signed-zero limitations. The new lift record labels T4 gates, mutants, reviews, integration, and runtime closure of D1 **PENDING**. Historical `report.md` describes prototype observations, not this branch's final gate evidence. “LANDED”/“CLOSED” in scope notes is explicitly qualified as implemented on the slice branch with integration pending; read with that qualification, not as a claim of merged/green status. The minor stale emitter descriptions above should be corrected in closeout.

No parked work was implemented or widened. No test or mutation result was independently observed in this review. Two attempted searches for nonexistent standalone core `Scatter.lean`/mislocated `NonlinCompileTest.lean` produced path errors; they were not evidence. The existing support body and emitter paths were read directly; no unverified standalone checker claim is used as a blocker.

## Budget / persistence

Self-count: **60 tool invocations including 10 parallel wrappers** (50 underlying operations), **15 assistant tool-call turns**. The <=40-call aim was exceeded; the <=60-call / <=60-turn hard limits were not exceeded. Context peak was not measured locally; no apparent 250k breach, controller supplies harness measurement. Windows were at most 60 lines; large committed outputs that the tool truncated were subsequently narrowed rather than read from temporary output files. Only this report was created/updated, via `apply_patch`, with progress checkpoints.
