# Scope note: guard-based causality certificates for free-axis scan-state reads ("B" and its general form)

**LANDED 2026-11-28 (Lean side), record `papers/guarded_causality_record.md`.** The dated sections below remain as written.

**JAX lift LANDED 2026-11-28, record [papers/jax_iverson_lift_record.md](../jax_iverson_lift_record.md).** Real and max-plus Iverson factors now lower on the affine-reference path; the einsum candidate path, min-plus and incompatible cross-algebra history reads remain refused. Final gates, both reviews and local integration are done (local `main` tip `353f12df`, not pushed). The pre-slice table and estimates below remain dated history.

Read-only scoping pass, 2026-11-27, local `main` 047e0947. One scratch probe (four runs of one file
while fixing its imports; nothing left in the repo). Tags: [read] = read in source, [probe] = observed
in the scratch run, MEASURED = taken from a recorded run, ESTIMATE / [judgment] = not observed.

**Summary.** Both forms of the certificate reduce to ONE predicate already almost present: the
landed window rule `maxSlotOffset` applied to the read row PLUS a guard row (a mask or Iverson
conjunct normalised to `t - L(x) + c >= 0`). This is a Farkas certificate with multiplier 1. It is sound
for every extent by the same box argument as record section 29. B is useful beyond KV caches, but
the non-KV customers (prefix dynamic programming in max-plus, linear attention over the full history)
cannot be written with a `where` mask: there is no masked max axiswise function. Their only
spelling is `maxreduce(... · [s ≤ t])` / `... · [s ≤ t]`, an Iverson factor in an ordinary assignment. The
probe shows that spelling already elaborates, schedules, and evaluates correctly in the reference
evaluator. Only Phase 5 `stateReadNotCausal` refuses it. So "general B" is not a new
surface feature. It is (i) a second adapter feeding the same predicate and (ii) lifting the JAX
emitter's Iverson refusal for real and max-plus nodes, a small code change but about a dozen pins.
**Recommendation:** one Lean slice that builds the shared predicate over ITERATION positions with BOTH
adapters (mask and Iverson). It is N plus about half a dispatch, with no extra library rebuild cycle. Then a
separate JAX slice lifts the Iverson refusal and adds the prefix-DP fixture. G2 collapses into G1 for
max-plus. Min-plus DP would need JAX min-plus support, which is out of scope.

## 1. Current behaviour (verified)

| Identifier @ file | Input | Decides |
|---|---|---|
| `maxSlotOffset shape row bias ctxPos` @ `Eval/Plan/Scan.lean` | the term's `iterationShape`, one read row (coefficients over iteration positions), its bias, the row's own context position | `bias + Σ_{p≠ctxPos, c_p>0} c_p·(shape_p − 1)`: the largest slot offset above `t` over the box |
| `causalAdvancingRowIn shape ctxAll row bias ctxPos` @ same | as above plus all context positions | `row[ctxPos] == 1` ∧ no OTHER context position nonzero ∧ `maxSlotOffset ≤ 0` |
| `stateReadCausalIn shape advancingDims contextPos f` @ same | one `ReadPlan` of a captured state | every advancing dimension passes `causalAdvancingRowIn` |
| `causalAdvancingRow` / `stateReadCausal` @ same | row only | strict form (single coefficient `1`, bias ≤ 0); kept for `IndexedAffineScanProfile` |

Quote (`causalAdvancingRowIn`): `row.getD ctxPos 0 == 1 && (List.range row.size).all (fun p => p == ctxPos || row.getD p 0 == 0 || !ctxAll.contains p) && decide (maxSlotOffset shape row bias ctxPos ≤ 0)`.
A bare `Kh[k, s]` fails the first conjunct: the own-context coefficient is 0.

**Call sites and what they see.**
- `checkScanCore` @ `Scan.lean` walks `raw.stepBlock.steps`: `| .pointwise _ | .axiswise _ => pure ()`,
  `| .assign a =>` checks every `t.readFactorsIndexed` whose source is a `.state` capture, error
  `causalityFailure si ai ti fi`. Every factor's Iverson predicate is in the SAME term (`t.factors`,
  `FactorPlan.iverson : PosBoolExpr`), so the Iverson guard is reachable here directly. The mask is NOT in
  the assign. It sits on a LATER block step, `.axiswise { sourceSlot := preSlot, mask : Option PosBoolExpr,
  maskContextRank }` (`RawAxiswisePlan` @ `Eval/Plan/Nonlin.lean`). The walk would have to look it up
  by `sourceSlot == a.destinationSlot`. `Block.lean`'s `nonlinearSourceNotLocalAssignment` guarantees
  that an axiswise step's source is a preceding local assign. Nothing in the checker guarantees that this
  assign has ONE consumer, so a raw plan could read the same `preSlot` from another step.
- Compile Phase 5 @ `Eval/Plan/Compile.lean` loops `stepAssignPlans` (one per recurrence `ri`, same
  index as `recurParts`) with error `stateReadNotCausal scan state ri ti fi`. The masked nonlinearity is
  separate by then. In the `recurParts` loop, `.axiswise fn m` pushes `.assign plan` and then
  `.axiswise { sourceSlot := preSlot, ..., mask := m.map (fun e => lowerMaskPredicate outputUids e maskCtx),
  maskContextRank := maskCtx.length }`. The "internal preSlot" is the preactivation slot
  `preSlot := stepSigs.size`. Its consumer is only that axiswise step, because `resolveSource` maps a
  scratch name to its RESULT slot (comment: "a consumer reads the nonlinear output, never the
  preactivation"). The LOWERED mask (`PosBoolExpr` over `outputUids ++ ctxUids`) exists in this loop
  but is not kept per `ri`. Phase 5 would need a side array `stepMaskOf : Array (Option PosBoolExpr)`.
  So the mask is reachable at both sites after lowering to plan IR. Neither site needs the source `BoolExpr`.
- Mask semantics: masked entries are EXCLUDED, not multiplied. `softmaxT` @ `Eval/Nonlin.lean`:
  "masked entries … excluded from the row MAXIMUM too … An all-masked row normalizes to zeros". The same
  `perRowCoreWith` serves `normalize`/`l2normalize`.
- Iverson semantics: multiplicative. `denseValueAtWith` @ `Eval/Plan/Dense.lean` maps a predicate to
  `if v then factorId else reduceId` and folds it with `factorOp` (real: 1/0 by `*`; max-plus: 0/−∞ by `+`).
- Unwritten slots hold the init value: dense `zeroThenBaseOverlay` + `immutablePreStep`. In JAX,
  `_run_scan_node` @ `evalplan_affine_runtime.py` starts `jnp.full(..., 0 or -inf)` and writes slot `t+1`
  on a copy of the carry.

## 2. Narrow B (masked axiswise; the KV/pointer case)

**One predicate for both forms** [judgment, derivation below]. Normalise a guard leaf to the affine form
`g(x) = 1·t + Σ_{p∉ctx} g_p x_p + g_b ≥ 0` over ITERATION positions. A read row has own-context
coefficient `a`. Whenever `g(x) ≥ 0`: `slot − t = (a−1)t + Σ r_p x_p + b ≤ (a−1+λ)t + Σ (r_p+λg_p) x_p + b + λg_b`
with λ ∈ {0,1}. Require `a − 1 + λ = 0`. Then λ=0 is today's rule and λ=1 (with `a = 0`) is
`maxSlotOffset shape (r + g) (b + g_b) ctxPos ≤ 0`. Reduction positions the mask cannot see are bounded by
extents, so the old "a non-causal reduction position is refused" rule (`jax_step_mask_scope.md` §4) is
subsumed: refused unless extents bound it.

| Accepted guard (any conjunct of an `and`; BOTH sides of an `or`) | Normal form | Example obligation |
|---|---|---|
| `s ≤ t`, `t ≥ s`, `t − s ≥ 0` | `t − s ≥ 0` | read `Kh[k, s]`: `maxSlotOffset(0) = 0 ≤ 0` ✓ |
| `s < t` | `t − s − 1 ≥ 0` | ✓ (offset −1) |
| `s ≤ t + 1` | `t − s + 1 ≥ 0` | ✗ (offset +1, slot `t+1` unwritten) |
| `s ≤ t ∧ s > t − W` (window) | the first conjunct certifies; the second is irrelevant to causality | ✓ |
| `s = t` (`rel .eq` / `ieq`) | implies `t − s ≥ 0` | ✓ |
| `s ≤ t ∨ s = 0` (sink) | both disjuncts must certify; `s = 0` has no `t` | ✗ (window spelling still works) [judgment: extend later with a "slot ≤ 0" leaf] |
| `ne`, `mul`, `iabs`, `not` | none | refused (`not` over `rel` could flip the relop; optional) |

Each leaf needs context coefficient exactly 1 at the row's own position and 0 at other context
positions. Mask leaves are `outputShape.size + maskContextRank` wide. Local output index `i` maps to
`t.outputPos[i]` and context index `j` to `t.contextPos[j]`. A rank-0 mask (no `t`) never certifies.

**Soundness argument.** (1) Box bound: identical to record §29 (positive coefficients reach `extent−1`,
the others reach 0), so the result holds for any extents. (2) Dataflow: at every (output cell, step) the
guard holds, so all reads are `≤ t` (written, base, or zero-padded). Where the guard fails, the
preactivation cell is EXCLUDED by the axiswise step, so its value (whatever it is, NaN included) cannot
reach the output. This needs `preSlot` to have exactly one consumer (the masked step) and not to be a
block output or a write source. That holds by construction in Compile. `checkScanCore` must CHECK it
for raw plans. (3) Gradients: excluded cells get a zero cotangent. [judgment: the masked-softmax JAX
lowering already pins this for `kv_where`]

**What must flip or be added.**
| Change | Where |
|---|---|
| `guardCertifiesRow` (λ=1 branch, uses `maxSlotOffset`) + `guardLeaves` normaliser over `PosBoolExpr` | `Eval/Plan/Scan.lean`, beside `causalAdvancingRowIn` |
| `stateReadCausalGuarded shape advDims ctxPos f guard?` = `stateReadCausalIn ∨` guard branch | `Scan.lean` |
| `checkScanCore`: for `.assign` at `ai`, find the `.axiswise` step with `sourceSlot = a.destinationSlot`; single-consumer check; re-index the mask onto iteration positions | `Scan.lean` |
| Phase 5: keep `stepMaskOf[ri]` beside `stepAssignPlans`; call the guarded predicate | `Eval/Plan/Compile.lean` (recurParts loop + Phase 5) |
| Docs: `Scan.lean` module docstring; `Eval/Plan/AGENTS.md` "Not tripwired" list (new predicate) | |

**Pins that flip** (rg `stateReadNotCausal|causalityFailure` in `test/`: ScanCompileTest 13, ScanTest 19,
IndexedAffineScanCompilerExamples 2). **None flip.** No existing pin reads a state at a bare renamed
axis under a mask. The `s ≤ t` users (`kvWhereProg`, `kvSlideProg`, NonlinCompileTest §6, DifferentialTest)
read a slot CACHE `Kw[s, k]`, not a history. These must STAY refused and become non-vacuity guards:
the locator pins with constant-true guards (`[0 = 0]` in ScanCompileTest "Source causality factor
locator", `scanDoublePred = [0 < 1]` in ScanTest Task 5.1). Neither has a `t` coefficient, so neither certifies.

**Oracle** (sized like `ecBruteSafe`/`ecCases`, 24,300 rows MEASURED in ScanTest). Positions: one output,
one reduction, one context. Extents {1,3}³. Row: out −1..2, red 0..1, own ctx 0..1, bias −2..1 (64).
Guard: ctx coeff {0,1}, out −1..1, red {−1,0} (Iverson only; 0 for masks), bias −2..1 (48).
8·64·48 = **24,576 cases (ESTIMATE of the size, chosen to match §29)**. Brute force: ∀ box points with
`g ≥ 0`, `slot ≤ t`. Guards to check: soundness, λ=0 parity with `causalAdvancingRowIn`, accept/refuse
non-vacuity, a ctx-coefficient-0 guard never certifies, and the case count. Plus 4–6 hand mutants
(drop the `a = 0` test; ignore `g_b`; let `or` take either side; skip the single-consumer check; use the
mask's local index as an iteration position).

**Fixture (N):** `kv_hist`, the natural `Kh[k, t+1] := Kn[t, k]`, `Pa[s.] := softmax(where s ≤ t)(Kh[k, s] · Qr[t, k])`.
It is compared with `np_kv_history` (independent numpy model) in both precisions, with grads. Caveat
[probe]: `s` must be sized by an input or a declaration. Slot 0 is the base key and slot `t` holds the
key from step `t−1`.

**Dispatches (N): 3–5 ESTIMATE.** Lean predicate, both call sites, and compile/differential pins (1).
Oracle and mutants (1, may merge with the first). JAX fixture, no production change expected (1).
Review (1). Fix (0–1).

## 3. General B: guard forms in the surface language

| Form | Surface today | Spelling | Elaborates? | Certificate needed |
|---|---|---|---|---|
| (a) `where` mask on axiswise | yes (`Nonlin.axiswise fn (Option BoolExpr)`, step-aware since 2026-11-26) | `Pa[s.] := softmax(where s ≤ t)(Kh[k, s] · Qr[t, k])` | yes; refused only by `stateReadNotCausal Pa Kh 0 0 0` [probe] | §2 (exclusion) |
| (b) Iverson in an assignment | yes (`Factor.iverson : BoolExpr`) | `H[j, t +1] := H[j, s] · [s ≤ t] + B[t, j]` | parses; my probe failed `s` sizing ("contracted axis … has no inferable size") because no input carries `s` [probe]; add an `s`-sized input or `axis s` | same predicate, guard read from `t.factors` (no cross-step lookup) |
| (c) guarded max/min reduction | yes, as (b) under `maxreduce` (`tl_agg`, `AggOp.max`); there is NO masked max axiswise fn (`AxiswiseFn = softmax \| normalize \| l2normalize`) | `D[j, t +1] := maxreduce(D[j, s] · W[s, t] · [s ≤ t])` | yes; refused only by `stateReadNotCausal D D 0 0 0`; the reference gives `D = [0, 1, 5, 9]`, equal to the hand DP for `W` rows `[1,5,2,7],[0,3,1,2],[0,0,4,1],[0,0,0,6]` [probe] | same as (b) |

**"Sound by annihilation" (Iverson): verified only in a qualified form.** At a guard-false cell the factor is
the semiring zero `z` (0 real, −∞ max-plus) and the term is `z ⊗ v ⊗ rest`, with `v` the read slot. In
the exact semiring this is `z` for every `v`. In IEEE it is not: real `0·∞ = NaN`, max-plus
`−∞ + (+∞) = NaN`. All three backends READ the init value (`0` / `−∞`) at unwritten slots, so the
operational result is deterministic and backend-agnostic: `0·0 = 0`, `−∞ + −∞ = −∞`. It matches the
declarative fixpoint reading whenever the future value is not absorbing-breaking (finite real, or
`≠ +∞` in max-plus). This is the same caveat every accepted Iverson factor on external data already
carries (`[s ≤ t]·H[s,t]` with `H = ∞`). The mask route (a) is strictly stronger: exclusion, with no IEEE caveat.

## 4. JAX side per form

| Form | JAX today | What lifting needs |
|---|---|---|
| (a) | renders (step-aware stacked include table, `mask_context_rank`, section 30). A non-causal read row is just a gather over the carry. P2 relaxed-check evidence (record §26): Lean == reference, eager/jit == numpy [not re-run] | nothing in production; fixture only |
| (b) real | `renderAffineTerm` @ `EvalPlanCodegen.lean`: `unless boolean do throw (.iversonFactor …)`; runtime `_check_factors`: `if not boolean: raise ValueError("iverson factors require boolean algebra")`. NOTE: the support GATE (`checkJaxScanSupport`) admits; the EMITTER refuses (ScanIversonRefusalTest header) | delete both refusals. `_run_term` is already generic (`jnp.where(include, factor_id, reduce_id)` folded with `factor_op`), and `_run_scan_node` already stacks `tag == "iverson"` tables step-major (`stacked[id(f)]`, `slicer`) [read] |
| (c) max-plus | same two refusals; the max-plus branch of `_check_factors` runs AFTER the iverson `continue`, so no cast metadata is needed on an Iverson record | same deletion; `factor_id = 0`, `reduce_id = −∞` gives 0/−∞ [read]. Min-plus is refused by the JAX bridge altogether (`EvalPlanCodegen` header), so a min-plus DP is out of scope |

Pins that flip with the lift (rg `iversonFactor` / `require boolean algebra`): `EvalPlanCodegen.lean` Slice-5.4
affine-reference refusal (`idIversonAssign`), the `.booleanReach` emitter pin (real and max refusals), `gridPin`'s
real refusal, and the 2404 block (affine-reference arm only). `ScanIversonRefusalTest.lean` (whole module: becomes an accept
plus value pin). `EvalPlanMaxPlusSmoke.lean` gate matrix (`.iversonFactor 0 0 _`). `evalplan_maxplus_smoke.py`
refusals `iverson_in_real_node` / `iverson_in_max_plus_node`. That is roughly 8–10 Lean guards and 2
Python refusals. KEEP refused: `requireNoIverson` (einsum/affine-table CANDIDATE conversions), unless the owner
wants Iverson on the einsum path too. Risk: the real-path `-0` jit seed divergence (memory: known) when an
all-masked sum is `-0`.
**Size (JAX lift, separate from the checker): 1–2 dispatches** (renderer+runtime+flipped pins; fixtures 1).

## 5. Build budget (owner requires minimal build time)

MEASURED (`papers/step_mask_files/proto_report.md`, `papers/jax_step_mask_files/proto_report.md`): lake overhead
~25–30 s per invocation. Targeted `Plan.Nonlin` 29 s. Targeted `Plan.Compile` chain 133 s, or 48 s when
only Compile changed. Library `LeanNCD` 348 s (42 modules, Nonlin chain), or 106 s when only Compile changed (8
modules). `JaxExperiment` 31–57 s. One test module (`ScanTest`) 33 s. Full `Tests` 837 s (a failing run;
a green one is at least as long). JAX Lean mutants ~27 s/cycle. Python fast differential ~20 s. Full
nonlin runner ~460 s per precision, run in parallel. Direct importers of `Plan.Scan`/`Plan.Compile` [read]: `EvalPlan`,
`Adapter`, `IndexedAffineScanProfile` and 7 test modules.

| Design | Modules edited | Targeted builds per task | Final gate | Total wall ESTIMATE |
|---|---|---|---|---|
| N | `Plan/Scan.lean`, `Plan/Compile.lean`; tests `ScanTest`, `ScanCompileTest`, `NonlinCompileTest`; fixture driver | `LeanNCD.Eval.Plan.Compile` (Scan→Compile chain, ~60–135 s), then 2–3 test modules (~35–60 s each); library mutants ~80–190 s each × 4–6 | library (~110–200 s) + full `Tests` (14–20 min) + `JaxExperiment` + fast differential + one full nonlin runner pair (~8 min, in parallel with drivers) | 45–65 min |
| G1 | N + `EvalPlanCodegen.lean`, `evalplan_affine_runtime.py`, `ScanIversonRefusalTest`, `EvalPlanMaxPlusSmoke`, Python smoke | N's + `JaxExperiment` (~31–57 s) per JAX task; JAX mutants ~27 s; Python mutants ~40 s | N's gate + max-plus smoke runner (time not measured) | 60–90 min |
| G2 | = G1 (no new surface for max-plus) | = G1 | = G1 | = G1 |

Minimising lever [judgment]: do the Lean-side Iverson adapter IN the N slice. A second Lean library slice
costs another library rebuild plus a full `Tests` run (~17–25 min). The JAX lift touches only
`experiments/`, so `Tests` replays (~3 s MEASURED) there.

## 6. Comparison

| | N (masked axiswise) | G1 (mask + Iverson, JAX lift) | G2 (G1 + guarded max/min) |
|---|---|---|---|
| Changes | §2 table | §2 + Iverson adapter at both sites (guard from `t.factors`, iteration width, no single-consumer check) + §4 deletions | G1; no surface change (probe); min-plus JAX not included |
| Soundness surface | exclusion; one-consumer obligation | + annihilation (IEEE caveat, §3) | same as G1 |
| Oracle | 24,576-case brute force (ESTIMATE) + 4–6 mutants | same oracle with reduction-guard rows + 2–3 Iverson mutants + 2 JAX gate mutants | same |
| Existing pins flipping | none | ~8–10 Lean guards + 2 Python refusals + ScanIversonRefusalTest | same |
| New fixtures | `kv_hist` (natural history read) | + `lin_hist` (real, `Y[v] := Kh[k,s]·Qr[t,k]·[s ≤ t]·Vh[v,s]`) + `dp_segment` (below) | same |
| Dispatches | 3–5 ESTIMATE | 6–9 ESTIMATE (Lean 1–2, JAX 1–2, fixtures 1–2, review 1–2, fix 0–1) | 6–9 (8–12 with min-plus JAX) |
| Build | 45–65 min | 60–90 min | = G1 |
| Risks | raw-plan single-consumer check missed; mask/iteration index re-mapping | + `-0` jit seed; einsum path still refuses (mode-dependent surprise) | min-plus customers unserved |
| Owner decides | normal-form coverage (`or`, `not`) | accept IEEE-qualified annihilation | min-plus on JAX? |

**Prefix-DP fixture `dp_segment` (max-plus, semi-Markov segmentation with a maximum segment length).**
Spelling: `iter t = 7`; `axis s : ℕ = 5`; `tensor f64 D0(j), W(s, t), D(j, t)`; `D[j, 0] := D0[j]`;
`D[j, t +1] := maxreduce(D[j, s] · W[s, t] · [s ≤ t ∧ s > t − 3])`. Extents `j = 2, s = 5, t = 7` are pairwise distinct,
so `W` is non-square and a transposed read fails the shape check. Recurrence:
`D[j, t+1] = max_{s < 5, t−3 < s ≤ t} (D[j, s] + W[s, t])`, with `−∞` where the set is empty. Independent model:
a plain numpy double loop. Inputs are small integers (exact in max-plus, so the check is bit equality),
with some `−∞` entries in `W` and one `D0[j] = −∞` (absorption), and no `+∞`. Unverified: that `∧` parses
inside an Iverson bracket, and what the last step does when it writes slot 7 of a 7-slot `D` (the probe's
4-slot `D` showed 4 values and no error).

**As built (2026-11-28).** `dp_segment` ships with `iter t = 7` running 6 steps, `s` extent 5, `j` extent 3 and `D0 = [0, -inf, -2]`; `W[0,3] = 20` makes the window value-visible. `lin_hist` uses the window `s <= t and s > t - 3`. The planned paragraph above stays as historical analysis; T2 generation and fast pins passed, and the final gates passed (see the [lift record](../jax_iverson_lift_record.md).

**Recommendation.** First: a Lean slice "guarded causality" with the shared predicate
`guardCertifiesRow` over ITERATION positions and two thin adapters. The mask adapter re-indexes
`outputPos`/`contextPos` and checks single consumption. The Iverson adapter reads the term's own
factors. Use the N oracle extended with reduction-position guards, and add the `kv_hist` fixture. That is N plus
half a dispatch and one library cycle. Second: a JAX slice that lifts the Iverson refusal for real and
max-plus and adds `lin_hist` and `dp_segment`. If the owner wants only KV, ship N but keep the predicate in
iteration coordinates so the Iverson adapter is a later ~30-line add with no new oracle.

## 7. Unverified, and claims in the brief that were wrong

- Not verified: the JAX render of a non-causal history read was not re-run (P2 evidence only). The
  `lin_hist`/`dp_segment` JAX path is unobserved. Which JAX mode (einsum vs affine reference) production uses for
  top-level real nodes, so whether the lift reaches them. The oracle size and #guard cost. Every dispatch and
  wall-time figure marked ESTIMATE. The `∧`-inside-Iverson parse. The last-step slot behaviour.
- Brief "the JAX gate refuses Iverson factors": the support gate ADMITS them. The EMITTER (`renderAffineTerm`)
  and the runtime (`_check_factors`) refuse.
- Brief "B = a syntactic conjunct match on the fused form": correct but incomplete. The same predicate serves
  Iverson factors, which are EASIER to reach (same term, no cross-step lookup).
- Prototype "Iverson route sound by annihilation": true in the exact semiring and operationally (init values are
  read). For IEEE, only modulo non-finite future values (§3).
- `jax_step_mask_scope.md` §4 "a row whose non-causal position is a REDUCTION axis is refused": subsumed.
  Under the unified predicate such a row is accepted when extents bound it.
- Stale doc: `LeanNCD/DSL/AGENTS.md` says the Iverson factor and data mask "are the other step-dependent
  forms, and the only ones JAX accepts". JAX refuses Iverson in real/max-plus nodes, and it now
  accepts step-aware `where` masks. Flag for cleanup; not edited here.

## Decisions needed from the owner

1. Lean slice scope: N alone, or N + Iverson adapter in the same slice (recommended; saves one library + `Tests` cycle)?
2. Accept the IEEE-qualified annihilation argument for the Iverson certificate (§3), or require exclusion semantics only (mask-only, N)?
3. Guard normal form: `and`-any / `or`-both only, or also `not`-over-`rel` flipping and a `slot ≤ 0` sink leaf?
4. JAX lift: affine-reference path only (recommended), or Iverson on the einsum candidate path too?
5. Min-plus DP (shortest-path segmentation) on JAX: out of scope (recommended) or a follow-on?
