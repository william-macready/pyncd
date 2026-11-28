# Guarded causality: prototype stage 1a report

Branch `worktree-proto-guarded-causality`, base local `main` a008ae51. Production commit: see
`patches/0001-feat-plan-guarded-causality-for-free-axis-scan-state.patch` (`git apply --check` clean
onto base copies of the three touched files, and `patch -p1 --dry-run` clean with no fuzz or offset).
Tags: [built] = compiled, [test] = an existing test module passed, [probe] = observed in a scratch run,
[judgment] = argued, not observed.

## (a) Build necessity

All wall times are `/usr/bin/time -p` real seconds; "jobs" is lake's job count.

| # | Command (target) | Wall s | Jobs | Rebuilt | Verdict |
|---|---|---|---|---|---|
| 1 | `lake-build.sh … LeanNCD.Eval.Plan.Compile` | 73.4 | 8511 | Scan 14 s, EvalPlan 13 s, Prepared 12 s, Compile 17 s | NEEDED-IN-PLAN (once, after both production edits; the first try compiled clean) |
| 2 | `lake-build.sh … Eval.Plan.ScanTest` | 33.6 | 8495 | ScanTest 17 s | NEEDED-IN-PLAN (stage 1b edits it anyway; run it once after the 1b edits, not before) |
| 3 | `lake-build.sh … Eval.Plan.ScanCompileTest` | 46.4 | 8521 | Adapter 12 s, ScanCompileTest 17 s | NEEDED-IN-PLAN (same: once, after the 1b edits) |
| 4 | `lake-build.sh … Eval.Plan.NonlinCompileTest` | 62.1 | 8521 | NonlinCompileTest 42 s | AVOIDABLE in the plan if 1b adds no pin here: the final full `Tests` run covers it |
| P | 5 probe runs (`lake env lean` on scratch files) | 13–21 each, ~73 total | n/a | none | AVOIDABLE (prototype evidence only; the plan pins the same programs in the test modules) |

The 1b/plan rows that remain NEEDED: the Compile chain once (73 s; 48 s if a later task touches only
`Compile.lean`), each edited test module once after its edits (34–62 s each), and the final gate.

Note: the scan test modules were green BEFORE any test edit, so a plan that edits them should build each
ONCE after its edits. A pre-edit regression run is AVOIDABLE (this report is that evidence).

## (b) Edit list

- `guardLeafRows`, `guardCertifies`, `guardCertifiesRow`, `stateReadCausalGuarded`,
  `PosPredArith.mapAffine`, `PosBoolExpr.mapAffine`, `maskGuardOnTerm`, `termCausalityGuards`,
  `soleConsumerMask` (all new, public) @ `leanncd/LeanNCD/Eval/Plan/Scan.lean`, placed right after
  `stateReadCausalIn`.
- `checkScanCore` @ `Scan.lean`: the `.assign` arm computes `mask? := soleConsumerMask raw.stepBlock
  raw.stepWrites a.destinationSlot` and, per term, `guards := termCausalityGuards a.outputShape.size mask? t`;
  the check is now `stateReadCausalGuarded … f guards` (error unchanged: `causalityFailure si ai ti fi`).
  Its docstring gained a "Guarded causality" paragraph.
- `compileScan` (the step-block construction + Phase 5) @ `leanncd/LeanNCD/Eval/Plan/Compile.lean`: new side
  array `stepMaskOf : Array (Option (PosBoolExpr × Nat))`, pushed once per recurrence in each of the
  three `rhs.nonlin` arms (`none`, `none`, `lowered.map (·, maskCtx.length)`); the axiswise arm binds
  `lowered` once and uses it for both the step and the side array. Phase 5 computes
  `guards := termCausalityGuards a.outputShape.size (stepMaskOf.getD ri none) t` and calls
  `stateReadCausalGuarded` (error unchanged: `stateReadNotCausal scan state ri ti fi`). Two comments that
  named `stateReadCausalIn` now name `stateReadCausalGuarded` (Phase 5 header, `checkScanBlockStatePins` doc).
- `leanncd/LeanNCD/Eval/Plan/AGENTS.md`: the `Scan.lean` row and the "Not tripwired" list name the new layer.
- Unchanged on purpose: `causalAdvancingRow`, `stateReadCausal` (profile door), `maxSlotOffset`,
  `causalAdvancingRowIn`, `stateReadCausalIn`.

## (c) Design as built

**Predicate.** `stateReadCausalGuarded shape advDims ctxPos f guards` holds iff `advDims.size == ctxPos.size`
and, for EVERY advancing dimension `i` (row `r = f.map.coeffs[advDims[i]]`, bias `b`, context position `cp`):
`causalAdvancingRowIn shape ctxPos r b cp` (the landed λ = 0 rule) OR some guard in `guards` satisfies
`guardCertifies (guardCertifiesRow shape ctxPos r b cp)`. With `guards = []` it is exactly `stateReadCausalIn`.
The OR is per dimension (the brief wrote it per read). This is sound because every guard in the list holds
simultaneously at every iteration point whose read reaches the result (see below), so different dimensions
may use different guards. [judgment]

**`guardCertifiesRow shape ctxAll r b cp g`** (λ = 1): `r[cp] = 0`, `g[cp] = 1`, for every other context
position `p` both `r[p] = 0` and `g[p] = 0`, and `maxSlotOffset shape (r + g) (b + g.bias) cp ≤ 0`.
Derivation: where `g(x) = t + Σ_{p≠cp} g_p x_p + g_b ≥ 0`, `slot − t = r·x + b − t ≤ r·x + b − t + g(x) =
Σ_{p≠cp} (r_p + g_p) x_p + b + g_b`, and the box maximum of the right side is `maxSlotOffset` of the sum row
(the record §29 box argument, unchanged).

**Normaliser.** `guardLeafRows op a b : List PosAffine` takes ONE comparison leaf and returns rows `g` with
`g·x + g.bias ≥ 0` implied by the leaf: only `.affine` vs `.affine` of equal width; `le` → `b − a`,
`lt` → `b − a − 1`, `ge` → `a − b`, `gt` → `a − b − 1`, `eq` (and `ieq`) → both directions, `ne` → none;
any `mul`/`iabs` operand → none. `guardCertifies ok : PosBoolExpr → Bool`: `rel`/`ieq` leaf → any of its rows
passes `ok`; `and` → either side; `or` → both sides; `not` → false. Input: a positional guard whose leaves
are already over the term's iteration positions. Output: a Boolean (no explicit normal form is materialised).

**Mask adapter (re-indexing).** `maskGuardOnTerm outRank t mask ctxRank`: `none` when `ctxRank = 0` (a rank-0
mask has no step coordinate, so it can never certify), or `t.outputPos.size ≠ outRank`, or
`t.contextPos.size ≠ ctxRank`, or some position is outside `t.iterationShape`. Otherwise every affine leaf
`c` (width `outRank + ctxRank`) becomes a leaf of width `t.iterationShape.size` with
`c'[t.outputPos[i]] += c[i]` for `i < outRank` and `c'[t.contextPos[j]] += c[outRank + j]`; bias unchanged.
This matches the runtime: `denseValueAtWith` binds `outputPos.zip oc` and `contextPos.zip ctx`, and the
axiswise mask is evaluated at `oc ++ ctx` (the source cell of the axiswise step IS the assignment's output cell).
`outRank` is `a.outputShape.size` at both call sites.

**Single-consumer check (raw plans).** `soleConsumerMask blk writes slot` returns the mask (with its
`maskContextRank`) only when `slot` is NOT a block output, NOT any state write's `outputSlot`, and EXACTLY ONE
step of the block has `slot` in `BlockStep.sourceSlots`, that step being an `.axiswise` with `mask = some _`.
`checkScanCore` applies it to every assignment's `destinationSlot`. Compile Phase 5 does not call it: by
construction the preactivation `preSlot` is read only by the masked step (`resolveSource` maps a scratch name
to its RESULT slot; write maps use result slots), and `checkScanPlan` (Step E) re-checks with `soleConsumerMask`.

**Iverson adapter: any one certifying factor suffices.** `termCausalityGuards outRank mask? t` = the
re-indexed mask (if any) followed by EVERY `.iverson` factor of `t`. The term's value at an iteration point is
the `factorOp` fold of all its factors, and a false Iverson factor contributes the algebra's `reduceId`
(`denseValueAtWith`: `if v then factorId else reduceId`), which is ABSORBING for `factorOp` in every admitted
algebra (real `0` under `*`, max-plus `−∞` under `+`, min-plus `+∞` under `+`, bool `false` under `min`). So
at any point where ANY one Iverson factor is false, the term is the semiring zero whatever the state read
returns; the read only matters where ALL factors hold, where in particular the certifying one holds. Several
factors: each is a separate candidate guard (their conjunction is not formed: λ stays ≤ 1, per the scope note).
No cross-step lookup and no single-consumer check: the guard and the read are in the same term. A factor on
ANOTHER term certifies nothing (guards are collected per term). IEEE qualification (scope note §3, accepted by
the owner): absorption holds in the exact semiring; operationally the unwritten slot holds the init value
(`0`/`−∞`/`+∞`/false), and `zero ⊗ init` is `zero` for every algebra, so the evaluated result is deterministic;
it can still differ from the declarative reading when a `unary` read maps the init to a non-absorbable value
(e.g. `log` of a real `0` gives `−∞`, and `0·(−∞) = NaN`), the same caveat every Iverson factor on external
data carries. [judgment; not probed]

## (d) Probe results

Three scratch files (`ProbeA.lean`, `ProbeB.lean`, `ProbeD.lean` in the session scratchpad, importing only the
freshly built `Eval.Plan.NonlinCompileTest`; nothing in the repo). Each run prints the reference evaluator
(`TLProgram.eval ∘ explicitF64`) and then `prepareEvalPlan` → `runPreparedDense`. Values print to 6 digits;
"equal" below means equal at that precision (stage 1b must pin with `approxEq`/bit equality). Wall: A 21 s,
B 13 s, D 13 s (plus two 13 s A runs lost to `Repr` instances missing on `EvalError`/`PlanCompileCause`/
`PlanRunFailure`; the probes print `causeStr` by hand, which stage 1b does not need since `#guard … ==` works).

**(a) `kv_hist`, ACCEPTED, reference == plan.** `iter t = 4`; `Kh[k,0] := K0[k]`; `Kh[k, t +1] := Kn[t,k]`;
`Yh[s,0] := Y0[s]`; `Pa[s.] := softmax(where s ≤ t)(Kh[k,s] · Qr[t,k])`; `Yh[s, t +1] := Pa[s]`. Inputs
`K0=[0.5,-1]`, `Y0=[0,0,0,0]` (sizes `s` to 4), `Kn=[[1,0],[0,1],[1,1],[0,0]]`, `Qr=[[1,0],[2,1],[1,-1],[0,0]]`.
Both give `Yh` shape `[4,4]` = `[0, 1, 0.119203, 0.592201, 0, 0, 0.880797, 0.359188, 0, 0, 0, 0.048611, 0, 0, 0, 0]`.
This also shows `checkScanPlan`'s `soleConsumerMask` accepting the compiled raw plan (Step E re-check passed).

**(b) max-plus prefix DP, ACCEPTED, reference == plan.**
- b1 `iter t = 4`, `D[j, t +1] := maxreduce(D[j,s] · W[s,t] · [s ≤ t])`, `D0=[0]`, `W` rows
  `[1,5,2,7],[0,3,1,2],[0,0,4,1],[0,0,0,6]`: `D = [0, 1, 5, 9]` (shape `[1,4]`), the scope note's value.
- b2 `dp_segment` exactly as scope note §6 (`iter t = 7`, `axis s : ℕ = 5`, `tensor f64 D0(j), W(s,t), D(j,t)`,
  `[s ≤ t ∧ s > t - 3]`), `D0 = [0, −∞]`, `W` 5×7 with two `−∞`: `D` shape `[2,7]`, row 0
  `[0, 1, 5, 9, 15, 19, 16]`, row 1 all `−∞` (absorption). Hand-checked against the recurrence.
- b3 = b2 without the `axis s` declaration (s sized only by input `W`): identical result.
- **The three unknowns.** (1) `∧` DOES parse inside an Iverson bracket and certifies through its first conjunct.
  (2) `s` is sized either by `axis s : ℕ = 5` or by any input carrying `s` (here `W`); the scope note's sizing
  failure was a program with no `s`-carrying input. (3) There is NO "slot 7" write: `iter t = 7` declares the
  HISTORY extent 7 (slots 0..6, base + 6 steps `t = 0..5`), `D` has extent 7 (shape `[2,7]`), the last step
  writes slot 6, and `W`'s column `t = 6` is never read. No error. (Same convention as `kvMaskCausal`: `iter t = 4`
  with `Yh` shape `[3,4]`.) So `dp_segment` as spelled makes 6 steps, not 7.

**(c) real Iverson history sum, ACCEPTED, reference == plan.** `iter t = 4`, `axis s : ℕ = 4`, states `Kh`, `Vh`
(base + `Kn`/`Vn` writes) and `Y[v, t +1] := Kh[k,s] · Qr[t,k] · [s ≤ t] · Vh[v,s]`, `Y0=[0,0]`, `V0=[1,2]`,
`Vn=[[3,1],[-1,2],[0,5],[1,1]]`: `Y` shape `[2,4]` = `[0, 0.5, 6, 5.5, 0, 1, 2, 2]` (first two steps hand-checked).

**(d) refusals, all REFUSED with `PlanCompileCause.scan (ScanCompileError.stateReadNotCausal scan state ri ti fi)`**
(the scan is named after its first state, `"Kh"`; the reference evaluator ACCEPTS every one of them):

| Probe | Spelling | Locator |
|---|---|---|
| d1 | `softmax(where s ≤ t + 1)(…)` | `stateReadNotCausal "Kh" "Kh" 1 0 0` |
| d2 | `softmax(where s ≤ t ∨ s = 0)(…)` | `stateReadNotCausal "Kh" "Kh" 1 0 0` |
| d3 | data mask only: `softmax(Kh[k,s] · Qr[t,k] + Mk[s,t])`, `Mk` = −∞ above the diagonal | `stateReadNotCausal "Kh" "Kh" 1 0 0` |
| d4a | `softmax(where s ≥ 0)(…)` (no `t`) | `stateReadNotCausal "Kh" "Kh" 1 0 0` |
| d4b | Iverson `[0 = 0]` in the lin-hist term (no `t`) | `stateReadNotCausal "Kh" "Kh" 2 0 0` |
| d5 | `Kh[k,s]·Qr[t,k]·Vh[v,s] + [s ≤ t]·Z[v,s]` (guard on ANOTHER term) | `stateReadNotCausal "Kh" "Kh" 2 0 0` |
| d6 | Iverson `[s ≤ t + 1]` | `stateReadNotCausal "Kh" "Kh" 2 0 0` |
Raw-plan refusals (`causalityFailure` from `checkScanCore`: second consumer of the preactivation, preactivation
as block output / write source, unmasked axiswise, rank-0 mask) were NOT probed: stage 1b's job (section h).

## (e) Existing test modules

All three built green with NO test edit: `Eval.Plan.ScanTest` (33.6 s), `Eval.Plan.ScanCompileTest` (46.4 s),
`Eval.Plan.NonlinCompileTest` (62.1 s). **No pin flipped.** The two constant-true locator pins stay refused:
ScanTest Task 5.1 (`scanDoublePred = [0 < 1]` on `constReadG`, `causalityFailure` at `ai = 2, fi = 1`) and
ScanCompileTest "Source causality factor locator" (`[0 = 0]` before `S[l + 1]`, `stateReadNotCausal "sc" "S" 0 1 2`).
Neither guard has a `t` coefficient; the second read also has own-context coefficient 1 (bias +1), which λ = 1
cannot certify at all, so that pin is not a non-vacuity guard for the guard path (only `scanDoublePred` is).

## (f) Problems and deviations from the brief

- Per-dimension OR (section c) instead of a per-read OR; sound for the reason given; strictly more permissive.
- `stateReadCausalGuarded` takes `guards : List PosBoolExpr` (mask + every Iverson factor), not `guard? : Option`.
- No explicit normal-form datatype: the normaliser is `guardLeafRows` (leaf → implied rows) plus the Boolean
  combinator `guardCertifies`. Same accepted/refused set as the brief.
- `maskGuardOnTerm` does NOT re-check each leaf's width against `outRank + ctxRank`: it relies on
  `checkAxiswise`'s `maskWidthMismatch` (runs in `checkPlanBlock` before the causality loop) and on
  `lowerMaskPredicate` building exactly that width in Compile. A wider leaf would map its extra coefficients to
  position 0 (`posOf.getD k 0`): stage 1b may want a mutant or a defensive `affineWidths` check (1 line).
- `BlockStep.sourceSlots`'s docstring (`RawStep.lean`) still says "it has no call site today"; it now has one
  (`soleConsumerMask`). Not edited: touching `RawStep.lean` widens the rebuild far past the Compile chain.
- Probe helper needed hand-written cause printing (no `Repr` on `PlanCompileCause`); cost two extra probe runs.
- No problem found in the scope note's claims I relied on; its "probe's 4-slot `D` showed 4 values" is explained
  by the history-extent convention (b, unknown 3).

## (g) Parked items (one-line cost)

- `RawStep.lean` docstring nit above: fold into any later slice that rebuilds `RawStep` (0 dispatches alone).
- `not`-over-`rel` flipping and a "slot ≤ 0" sink leaf (d2's spelling): owner decision 3 in the scope note;
  ~0.5 dispatch + oracle rows.
- Defensive leaf-width check in `maskGuardOnTerm`: 1 line, inside stage 1b if wanted.
- `LeanNCD/DSL/AGENTS.md` stale sentence (scope note §7): docs only, ~0 dispatch, outside this slice's doc scope.
- JAX Iverson lift (`lin_hist`, `dp_segment` on JAX): separate JAX slice, 1–2 dispatches (scope note §4).

## (h) What stage 1b should pin

Identifiers (all in `LeanNCD.Eval.Plan`, `Scan.lean`): `guardLeafRows`, `guardCertifies`, `guardCertifiesRow`,
`stateReadCausalGuarded`, `maskGuardOnTerm`, `termCausalityGuards`, `soleConsumerMask`; errors
`ScanPlanError.causalityFailure`, `ScanCompileError.stateReadNotCausal`; test helpers already present:
`NonlinCompileTest.diffEqB`/`compiledEqB`/`sourceEvalOf`/`tl`, ScanCompileTest `rej`, ScanTest's
`deepHistoryScan`/`outerSigsDeepHistory`/`termG`/`constReadG` raw-plan donors.

Source programs (ScanCompileTest or NonlinCompileTest, with `diffEqB`-style reference == plan):
- ACCEPT: (a) `kv_hist` with its value; (b1) DP prefix `[0,1,5,9]`; (b2) `dp_segment` with `∧` window
  (row 0 `[0,1,5,9,15,19,16]`, row 1 `−∞`); (c) `lin_hist` `[0,0.5,6,5.5,0,1,2,2]`; also `where s < t`
  (offset −1) and `where s = t` (eq leaf) for leaf coverage; the window MASK `where s ≤ t ∧ s > t − 2`.
- REFUSE (`stateReadNotCausal`, locators as in (d)): d1, d2, d3, d4a, d4b, d5, d6.
Raw plans (ScanTest, `checkScanPlan`, `causalityFailure si ai ti fi`):
- ACCEPT: `constReadG` (slot 1, own coeff 0) under an Iverson `[1 ≤ t]` (guard row `t − 1 ≥ 0`, sum row
  bias 0) — the non-vacuity twin of `scanDoublePred`; a masked axiswise sole consumer of a history read.
- REFUSE: the same masked block with (i) a second reader of the preactivation slot, (ii) the preactivation in
  `outputs`, (iii) the preactivation as a `stepWrites` `outputSlot`, (iv) `mask := none`, (v) a rank-0 mask
  (`maskContextRank := 0`, mask over the tensor coordinates only), (vi) a guard `t ≥ s` whose read row has
  own-context coefficient 1 (λ would be 2), (vii) a guard mentioning ANOTHER context position (2-axis scan).
Oracle and mutants: as scope note §2 (brute force over extents {1,3}³; mutants: drop `r[cp] = 0`, ignore
`g.bias`, `or` takes either side, skip `soleConsumerMask`, map mask local index straight to iteration position).

## (i) Cost and what is unverified

- Tool calls: ~70 (over the ~60 budget: BREACH of ~10, mostly probe-printing retries and the patch check).
  Context: ~150k ESTIMATE (under 250k).
- Builds: 4 lake invocations, 215.5 s total wall (Compile chain 73.4 s). Probes: 5 `lake env lean` runs, ~73 s.
- Unverified: exact (bit) equality of reference vs plan for (a)/(c) (6-digit print only); binary32 path (all
  probes ran `explicitF64`); the raw-plan single-consumer refusals; gradients; the IEEE caveat with `unary` reads;
  the library build `LeanNCD` and full `Tests` (not run by design: the only other importers of `Scan`/`Compile`
  are `EvalPlan`-downstream modules, `IndexedAffineScanProfile` (strict pair, untouched) and 7 test modules).
