# Guarded causality: independent SOUNDNESS review

Review frozen at committed tip `ece3e12f`, against base `a008ae51`. This is Task 4's SOUNDNESS lens only. The five supplied review snapshots and explicit committed diffs are the production/test sources; supporting modules are read as committed blobs. Live mutant-edited production files and the other review report are not read.

The owner's fixed IEEE-qualified bare-Iverson decision is a premise, not reopened here. Builds, probes, tests, mutation runs, implementation changes, and new coverage pins are outside this dispatch. Only this report is written.

## Incremental findings

### Affine certificate and guard normal form

`guardCertifiesRow` requires the read's own-context coefficient to be zero, the guard's to be one, and both rows to have zero coefficients at every other context position. Let `r(x)` be the addressed state coordinate, `t` the own context coordinate, and `g(x) >= 0` the normalized guard. Then

`r(x) - t <= r(x) - t + g(x)`.

The own-coordinate coefficient cancels on the right. `maxSlotOffset` bounds the remaining affine expression by adding each positive coefficient times its dimension's maximum coordinate, and dropping each nonpositive contribution. Therefore the accepted bound implies `r(x) <= t` wherever the guard holds. For an empty iteration dimension there is no reachable iteration point; otherwise all coordinates lie in the bounded box. This argument is extent-independent, not an inference from the finite oracle.

`guardLeafRows` normalizes integer strict comparisons with the required subtraction of one and equality with both implied inequalities. `guardCertifies` correctly uses either conjunct, requires both disjuncts, and refuses `not`. Refusing `ne`, non-affine `mul`, and `iabs` leaves is conservative.

`stateReadCausalGuarded` retains the advancing-dimension/context-rank equality check and universally checks advancing dimensions. Different dimensions may choose different guards only because every supplied guard must hold simultaneously for a contribution to survive. The adapters and execution semantics remain under inspection.

### Strict admission remains separate

The committed production diff introduces the guarded adapter without changing `causalAdvancingRow`, `stateReadCausal`, `causalAdvancingRowIn`, `stateReadCausalIn`, or `maxSlotOffset`. No hunk was returned for the explicit `IndexedAffineScanProfile` path in the initial combined diff; the profile's committed location and caller will also be verified.

### Coordinate binding, exclusion, and raw-plan escape checks

`TermPlan.positionsPartition`, `outputProjection`, and `contextProjection`, enforced by `checkAssignCore` before raw-scan causality checking, make output, context, and reduction positions a disjoint, complete iteration basis with matching extents. `denseValueAtWith` binds context values at `contextPos`, tensor output coordinates at `outputPos`, and enumerated reduction coordinates at `reductionPos`. `axiswiseIncluded` evaluates the mask at the tensor coordinate followed by the same block context.

Consequently `maskGuardOnTerm`'s basis `outputPos ++ contextPos` is exactly the runtime binding, not an independently guessed coordinate convention. Its width/rank/bounds checks and coefficient accumulation preserve each affine expression; positional comparison evaluation uses integer arithmetic in `evalPosBool`. The mask is independent of the term's reduction coordinates, so when an output cell is included, its re-indexed guard holds at every reduction point contributing to that cell.

`softmaxRowWith` excludes false-mask entries from the maximum and exponential sum; `normalizeRowWith` and `l2normalizeRowWith` exclude them from their sums. All three produce zero for excluded entries without using their stored value in a surviving result. This validates exclusion even for non-finite preactivation values, conditional on assignment evaluation completing.

`BlockStep.sourceSlots` covers assignments, pointwise operations, and axiswise operations. `soleConsumerMask` requires exactly one consuming step, specifically a masked axiswise consumer, and excludes block outputs and write sources. `checkPlanBlockCore`/`checkStepGraph` prohibit overwritten inputs, duplicate producers, and nonlinear reads of anything but a preceding assignment destination. Together with `checkCaptures`' input provenance, this prevents the skipped nonlinear arms in `checkScanCore` from concealing direct captured-state reads.

### Compiler side-array indexing

`compileScan` appends exactly one `stepAssignPlans` entry per `recurParts` iteration, and exactly one `stepMaskOf` entry in each successful recurrence arm: `none` for identity, `none` for pointwise, and the recurrence's own lowered mask/context-rank pair for axiswise (including `none` for an unmasked axiswise operation). Both nonlinear arms emit two block steps without appending two side-array entries. Phase 5 indexes assignments and masks by the same `ri`, not by block-step index, state index, or number of masked statements.

Fresh preactivation/result slots, `resolveSource` resolving scratch names to result slots, and result-slot state writes establish the compiler's sole-consumer premise. Two masked recurrences and an intervening pointwise recurrence therefore cannot share or shift certificates. Raw-plan checking remains a second independent check of that premise.

The correct committed profile path, `leanncd/experiments/indexed_execution/IndexedAffineScanProfile.lean`, has an empty base-to-tip diff and its `stateReadCausal` call remains strict.

### Same-term Iverson factors and cast reads

`termCausalityGuards` gathers only `t.factors`, never factors of another additive term. It excludes all Iverson certificates for a read whose `unary` is present, while preserving independently justified mask certificates for that read. `denseValueAtWith` evaluates each Iverson at the same full iteration coordinate as that term's reads and maps false to the admitted algebra's `reduceId`.

Multiple same-term Iverson factors and a simultaneous sole-consumer mask all apply to the same surviving contribution. Thus the existential guard choice within each advancing dimension is sound: no surviving contribution can have one chosen guard false while relying on another chosen guard for a different dimension.

`gatherFactorWith` applies `boolToTropical`/`realToBool` only to an in-bounds gathered value, converting it to `factorId` or `reduceId`; casts do not change the addressed coordinate. `checkAssignCore` permits these flags only on bare reads and in their destination algebras. The cast paths therefore do not bypass the unary restriction or invalidate the annihilation premise.

## Final outcome: BLOCKED

**Production defect: a bare Iverson-certified read can gather an unwritten opposite-algebra initialization, even when every future state value is finite.** The affine certificate, adapter binding, raw sole-consumer checks, and compiler indexing inspected above are sound conditional on guard-false contributions being annihilated. That condition is not enforced across captured states and assignment algebras.

This does not reopen the owner's fixed non-finite-FUTURE/unary qualification. The counterexample uses no unary and has finite future values. It violates the separately stated operational premise that the read's actual unwritten initialization is annihilated.

### Concrete finite-future counterexample

A well-formed one-axis raw scan has `historyExtents = #[3]`, `stepBlock.contextShape = #[2]`, two f64 history states `H` and `D` of shape `#[3]`, and the usual immutable-pre-step snapshot and successor writes. Both have `advancingDims = #[0]`.

- `H.initValue = .posInf`. Its scalar base assignment uses `admittedAlgebraMin` to write `H[0] = 1`. Its scalar recurrence also uses `admittedAlgebraMin`, reading an external array `W = #[2, 3]` at the context coordinate and writing `H[t+1] = W[t]`. Thus the complete history is the finite array `[1, 2, 3]`.
- `D.initValue = .zero`. Its base assignment uses `admittedAlgebra` to write `D[0] = 0`. Its scalar recurrence uses `admittedAlgebra` with the single term `H[s] * [s <= t]`, reducing over `s` of extent 3, and writing `D[t+1]`.
- The `D` term has `iterationShape = #[2, 3]`, `contextPos = #[0]`, `outputPos = #[]`, `reductionPos = #[1]`. Its bare captured-`H` read has `sourceShape = #[3]`, `map.coeffs = #[#[0, 1]]`, `map.bias = #[0]`, `.zeroPad`, no unary, and neither cast flag. The Iverson predicate is `.rel .le (.affine ⟨#[0, 1], 0⟩) (.affine ⟨#[1, 0], 0⟩)`.

For fully explicit wiring, use outer signature slots 0/1 for scalar external base inputs `1`/`0`, slot 2 for external `W` of shape `#[2]`, and slots 3/4 for states `H`/`D`. The base block has scalar input slots 0/1, scalar assignment destinations/output slots 2/3, and captures of outer slots 0/1. The step block has input slot 0 of shape `#[3]` capturing state 0 (`H`), input slot 1 of shape `#[2]` capturing external outer slot 2 (`W`), and scalar assignment destinations/output slots 2/3 for `H`/`D`. The `H` recurrence term has `iterationShape = #[2]`, `contextPos = #[0]`, no output/reduction positions, and reads local slot 1 with affine row `#[1]` and bias 0. Both blocks' signatures are f64. Base write maps to states 0/1 use `coeffs = #[#[]]`, `bias = #[0]`; step write maps use `coeffs = #[#[1]]`, `bias = #[1]`. Each output has exactly one state write, each input exactly one capture, and every non-input slot exactly one producer.

All structural obligations pass:

1. `checkAssignCore` admits min-plus writers and real sum-product readers with f64 source/destination signatures. It does not require the captured state's writing algebra to equal the reading assignment's algebra.
2. `checkStateInitTie` checks the assignments producing state-write outputs, not assignments reading captures. It correctly accepts `.posInf` for the min-plus `H` writers and `.zero` for the real `D` writers.
3. `stepWriteRowsOk` accepts the canonical successor maps, and `checkWrites`/`checkCaptures` accept the wiring above.
4. `termCausalityGuards` extracts `[s <= t]` because the read is bare. `guardLeafRows` produces `g = ⟨#[1, -1], 0⟩`. `guardCertifiesRow` accepts: read own coefficient 0, guard own coefficient 1, summed row `#[1, 0]`, and `maxSlotOffset = 0`. Therefore `checkScanCore` accepts the `D` read.

At reachable context `t = 0`, `runDenseScanWith` presents the immutable snapshot `H = [1, +inf, +inf]`. `denseValueAtWith` eagerly gathers each read before folding the factors. At `s = 1` and `s = 2`, the guard is false, but `gatherFactorWith` returns the **in-bounds stored initialization `+inf`**, not the real reading algebra's zero padding. `floatOps` implements multiplication and addition as native Float arithmetic, without an absorbing-zero special case. `foldScalars` computes `+inf * 0 = NaN`, which contaminates the sum. Thus accepted execution writes `D[1] = NaN`.

Using the finite completed history `[1, 2, 3]`, the same guard-false terms are `2 * 0 = 0` and `3 * 0 = 0`; the intended histories are `D = [0, 1, 3]`. No future `H` value is non-finite, and no read has an inline unary. The positive infinity is exclusively the unwritten min-plus initialization. A max-plus reading assignment gives the analogous failure `+inf + -inf = NaN` and intended prefix-max history `[0, 1, 2]`.

This is a static code-derived counterexample, not a claimed executed probe. No build or test was run. **Fix required before integration; do not classify this under the fixed non-finite-future caveat.** Estimated cost: one focused fix/pin dispatch, followed by the controller's batched targeted/full gates and affected mutations. No fix or pin is made by this review.

### Extents and recurrence geometry

For a guard-true read, the affine argument proves componentwise advancing coordinates no greater than the current context. Canonical successor writes and `mixedRadixUnrank` order make any positive-coordinate producer earlier; a boundary coordinate uses the initialized/base-overlaid state, and an out-of-bounds coordinate is padded. Zero-sized term domains have no iteration points. This geometry does not repair the counterexample: its dangerous read occurs where the guard is false, and the adapters rely on annihilation rather than geometry there.

## Every S-cell disposition

Costs are incremental estimated dispatch costs, not measured runtime. “Accept” means no new pin or implementation change for that cell in this review; it is not approval to integrate past the blocker. Optional future coverage is not newly required.

| Plan S cell | Disposition and reason | Cost / owner |
|---|---|---|
| M: certifying `gt` leaf | **Accept.** `t > s` produces `t - s - 1 >= 0`, the correctly oriented integer strict bound. The unpinned acceptance arm is verified algebraically, not claimed exercised by `gcWindowMask`. | 0 now; optional focused coverage in a later agreed test batch. |
| M: certifying `ieq` leaf | **Accept.** `evalPosBool` implements integer equality, and `guardCertifies` routes it through the same two-direction equality normalization as `.rel .eq`. No modular-equality strengthening is inferred. | 0 now; optional later coverage. |
| M: `ne` / `mul` / `iabs` unpinned refusals | **Accept each refusal.** `ne` returns no rows; either non-affine operand prevents leaf normalization. An `and` containing such a leaf may still certify through another valid conjunct, which is sound and is not an acceptance through the unsupported leaf. | 0; retain fixed normal form. |
| M: preactivation as block output | **Accept existing evidence.** The specific raw fixture reaches `blockOutputNotWritten` before causality; the function-level `soleConsumerMask` pin verifies escape prevention. Do not claim these particular pins exercise a causal refusal. Nor infer that every coherently wired escaping plan is rejected earlier: the exclusion clause still protects the general raw interface. | 0; defence in depth retained. |
| M: preactivation as state-write source | **Accept existing evidence.** The specific fixture reaches `writeSourceNotBlockOutput`; `checkWrites` enforces output/write agreement before the causal loop, and the function-level pin checks the write-source exclusion directly. This is not itself a reachable causal-refusal pin. | 0; defence in depth retained. |
| M: negative other-context coefficient / GC5 | **Accept conservative refusal.** `s <= t1 - t0` implies `s <= t1` since `t0 >= 0`; the explicit other-context clause nevertheless refuses it. Its removal being sound for this box example explains the survivor, not a production acceptance defect. GC5 stays dropped. | 0 now; preserve OD-2. A future relaxation was estimated by the plan at about 0.5 dispatch; no new pin. |
| M: `log` / `recip` under a mask | **Accept as parked loud-error limitation, individually.** Assignment evaluation is eager and precedes the axiswise consumer. A zero-initialized excluded cell triggers `UnaryOp.applyChecked`'s `log` nonpositive-input or `recip` zero-input error, propagated by `mapM`, before any result can be returned. This is a domain failure, not silent wrong-value acceptance. `gcUnaryMask`'s exp pin and the raw log-admission pin do not exercise that runtime error. | 0 now; plan's runtime exclusion work is about 1 dispatch. |
| M: two masked recurrences | **Accept.** The second recurrence owns a second lowered mask entry; no guard sharing occurs. The indexing invariant is established by all successful loop arms and Phase 5's same-`ri` lookup. Existing fixtures do not exercise two masked recurrences; this is inspected reasoning, not test evidence. | 0; no coverage-only pin added. |
| M: pointwise side-array arm | **Accept.** Exactly one `none` is pushed although the arm emits two block steps. It cannot shift a later mask or borrow another recurrence's mask. | 0; no coverage-only pin added. |
| I: min-plus | **Fix required, coupled to the blocker.** A min-plus reading term does annihilate finite bare factors with `+inf`; however a captured max-plus state's unwritten `-inf` is not annihilated (`+inf + -inf = NaN`). This is the symmetric cross-algebra defect, with finite future values possible. Merely adding a same-algebra min-plus fixture would not address it. | Same one fix/pin dispatch as the blocker; no separate coverage work. |
| I: Boolean | **Accept with qualification.** `admittedAlgebraBool` uses literal `min`/`max`, and stored Boolean-tagged values are not restricted to 0/1. Do not assume `min(0,x)=0` for arbitrary negative finite `x`: a false-factor product is at most 0, and the term reduction and term-combination folds are `max` seeded at 0, so such a product cannot affect a finite result. Cast reads yield exact 0/1. NaN caveats remain qualified, not newly certified away. | 0; no Boolean fixture claimed or newly required. |
| I: harmless unary `exp` refused | **Accept conservative refusal.** `f.unary.isSome` removes all Iverson candidates irrespective of operator; a geometrically causal or independently masked read can still pass. An exp-only exemption is not needed for soundness. | 0 now; finer unary rule is the plan's parked approximately 0.5 dispatch. |
| I: cast reads | **Accept.** Both cast flags leave coordinates unchanged and map values to the reading algebra's identities. Bare-read admission and `castNotAdmitted` checks prevent a unary/cast bypass. In particular, opposite infinite initializations cast to a finite identity rather than entering arithmetic as the infinity responsible for the blocker. | 0; no coverage-only pin added. |
| I: several same-term Iversons | **Accept scope/composition, subject to fixing annihilation.** The adapter collects only that term's factors. Every surviving contribution satisfies every required Iverson; using any one sufficient inequality is valid. This does not waive the cross-algebra initialization defect for an uncast bare read. | 0 additional; no separate composition pin required. |
| I: combined mask + Iverson | **Accept composition, subject to the same premise.** Guards describe the same contribution; a mask-false cell is genuinely excluded, and an included nonzero Iverson contribution requires its factors to hold. A unary read receives only the mask candidates. The presence of a mask does not cure an eager guard-false Iverson NaN in an included cell. | 0 additional; blocker work owns annihilation. |
| I: non-finite FUTURE values | **Accept fixed owner decision.** Ordinary IEEE `0 * inf` and tropical opposite-infinity addition need not annihilate declarative future values. No finite-only value restriction or unconditional equality theorem is claimed. This remains distinct from the blocker, whose future history is entirely finite. | 0; fixed decision, no new pin. |
| Any: different advancing dimensions use different guards | **Accept logical composition.** `stateReadCausalGuarded` uses an outer `all`; each dimension must pass. Both adapters refer to simultaneously required guards at the same iteration point. A term such as `H[s0,s1] * [s0 <= t0] * [s1 <= t1]` can select a different sufficient guard for each advancing row; it never trades safety in one dimension for another. `gc2Read` exercises a strict-plus-guard mixture, not this two-guard example. Annihilation remains subject to the blocker. | 0 additional; no multidimension coverage-only pin added. |

No other production blocker was found on the specified surfaces. The independent TESTS lens owns oracle/manifest adequacy; its report was not read. JAX files, the stale DSL AGENTS sentence, the RawStep docstring, and renumbering labels remain out of scope. No production, test, manifest, plan, or other worktree was changed.

## Review accounting

- Tool calls: **59 total tool invocations, including 7 parallel-wrapper invocations; 52 underlying operations**, including incremental report writes and the final report search. This exceeds the feasible 40-call target by 19 including wrappers (12 excluding them), but remains below the hard approximately 60-call limit. There were 15 assistant tool-dispatch rounds.
- Token usage / peak context: **not available as measured telemetry**. The no-script-run restriction precludes the token-report script. No context/token total or measured compliance is invented; no known context-budget overrun occurred.
- Validation: static committed-code review only. No build, probe, script, test, or mutation run was attempted; none is represented as passing. The finite-future counterexample is derived from the checked raw-plan obligations and native IEEE operations.
- Persistence: this report was written incrementally with `apply_patch`; a final report search checks the section/disposition inventory and prohibited numeric Lean-location citation pattern. Only this report was written. No commits were made.

## Owner-authorized initializer compatibility fix review

**Outcome: APPROVE the specified fix. The original finite-future counterexample is NOW REFUSED.** This fresh review compares frozen fixed tip `da6a762a` with pre-fix `2c562379`, using only the supplied immutable snapshots and explicit committed diffs. The historical review and counterexample above remain unchanged; their blocker is resolved by this fix, not reclassified as a non-finite-future caveat. No additional scoped blocker was found.

### Findings and dispositions

- **Original real reader — resolved.** `termCausalityGuards` now requires a bare read AND (`initValue == .zero` OR `initValue == algebraStateInit alg`) before collecting that term's Iverson factors. For the original captured min-plus `H`, `.posInf` is neither `.zero` nor the real reader's initializer. There is no mask, so the candidate list is empty. The history-read row has own-context coefficient zero and cannot pass `causalAdvancingRowIn`; `stateReadCausalGuarded` therefore refuses it. The historical state ordering would identify `causalityFailure 0 1 0 0`. `gcInitScan` deliberately orders `D` before `H`, and its real/min counterpart pins `causalityFailure 1 1 0 0`, not a different causal obligation.
- **Max reader and mirrored infinity — resolved.** A max-plus reader of that same min-plus `.posInf` history is also refused: its own `algebraStateInit` is `.negInf`. `gcInitScan` pins this refusal with the same locator. Conversely, a min-plus reader of max-plus `.negInf` initialization receives no Iverson candidates; `gcInitGuards` pins this mirrored incompatibility.
- **Raw arguments — correct.** `checkScanCore` resolves the read's `sourceSlot` through `stateCaptureFor`, obtains the captured `raw.states` entry, and passes its actual `st.initValue` together with the READING assignment's `a.algebra`. It does not substitute the destination state's initializer or the captured state's writing algebra. The shared core covers both storage kinds.
- **Compiler arguments — correct and consistent.** `stepCaptureOf` and `capturedState` use the same `stepCapNames` order, so the read selects the captured state, not the recurrence destination. `stepAssignPlans` carries the reading assignment's destination-selected algebra. `compileScan` defines `stateInitOf` before Phase 5, with the single `scanStateAlgebra` match keyed by that state's name; Phase 5 passes `a.algebra` and `stateInitOf si`, and Phase 6 initializes that same state through `stateInitOf si`. This shares the derivation, rather than claiming the function is evaluated only once.
- **Masks, unary restriction, strict predicates — preserved.** Mask candidates are concatenated outside the compatibility/unary condition. `maskGuardOnTerm`, `soleConsumerMask`, recurrence-mask indexing, and exclusion premises are unchanged. Inline unary reads still receive no Iverson certificates, but can retain independent masks. `gcInitGuards` and the incompatible-initializer unary-mask assertion pin the intended separation. `causalAdvancingRow`, `stateReadCausal`, the extent-aware predicates, and the guard normalizer have no changed logic; empty candidates retain geometric causality rather than causing blanket rejection.
- **Legitimate-program loss — intentional conservatism, not a blocker.** Some previously certified, semantically safe Iverson-only programs DO lose certification. For example, a Boolean reader with `realToBool` over min-plus history converts unwritten `.posInf` to Boolean one; a false Boolean Iverson factor then contributes zero safely. Nevertheless, the initializer-only rule removes its certificate because `.posInf` is neither zero nor Boolean `algebraStateInit`. Safe cast/Boolean cases are not distinguished from unsafe uncast opposite-infinity arithmetic. No old fixture flipping would prove absence of this loss. This is the owner's specified conservative boundary, not an implementation bug or a required cast exemption/redesign.

### Evidence and scope

`gcInitMinSource` establishes a legal DSL real reader over min-plus state with source-facing `stateReadNotCausal` rejection. `gcInitRealSource` changes the history-writing algebra and retains the `diffEqB` neighbour. Raw real and max-plus neighbours execute expected histories `[0, 1, 3]` and `[0, 1, 2]`; the function grid covers zero for all four admitted algebras, each own initializer, opposite infinities, and incompatible-initializer unary mask preservation. These statements describe the inspected pins. Targeted and full G1 successes at jobs `8522`/`8846` are controller-supplied evidence, not validation rerun here.

Approval is limited to the owner-fixed rule and original initializer defect, retaining the existing IEEE/non-finite-future qualification; it is not an unconditional semantic-equivalence theorem. Unrelated parked items and the original tests-lens issues were not reopened.

### Scoped review accounting

- **25 underlying tool operations; 5 parallel wrappers; 30 total invocations; 7 dispatch rounds**, including this append and the final committed-report diff. The approximately 25-operation aim and hard approximately 60-call budget were not breached.
- Context telemetry was unavailable and no measurement script was run. No known turn/context breach occurred; measured harness usage remains the controller's responsibility.
- No builds, probes, scripts, tests, mutations, commits, Lean/manifest edits, or live production/test reads occurred. Only this existing report was modified, by appending this section with `apply_patch`.
