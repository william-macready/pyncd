# Guarded causality: prototype stage 1b-i report

Branch `worktree-proto-guarded-causality`. Commits this stage: `effe258f` (production, patch 0002) and
`52cc1472` (ScanTest oracle + raw-plan pins, patch 0003; the commit also carries the 0002 file).
Patches 0001, 0002, 0003 apply in order with `patch -p1` (no fuzz, no offset) onto base `a008ae51` copies
of the four touched files, and the results are `cmp`-identical to the worktree tip.
Tags: [built], [test] (a `#guard` in a green module), [probe] (scratch run), [judgment].

## (a) Build necessity

Wall = real seconds. Probes are `lake env lean` on scratch files importing BUILT modules only.

| # | Run | Wall s | Jobs | Result | Verdict |
|---|---|---|---|---|---|
| P1 | `ProbeU.lean` (unary hazard), first try | 13.1 | n/a | parse error: `recip(` is not surface syntax (recip is `/`), no `Repr PlanRunFailure` | AVOIDABLE (spelling; the plan pins the raw form) |
| P2 | `ProbeU.lean` fixed | 13.1 | n/a | section (b) | AVOIDABLE in the plan (evidence for the decision; pin (viii) carries it) |
| B1 | `lake-build.sh … LeanNCD.Eval.Plan.Compile` | 103.6 | 8511 | green first try; Scan 44 s (stage 1a: 14 s, machine load), EvalPlan 12, Prepared 12, Compile 17 | NEEDED-IN-PLAN (once, after the production edit) |
| P3 | `ProbeOracle.lean` (oracle counts) | 14.1 | n/a | counts in (d), all checks true | AVOIDABLE in the plan (the counts are now pinned) |
| B2 | `… Eval.Plan.ScanTest` | 38.4 | 8495 | FAILED: structure-instance syntax (`{ x with a := v` then a field on the next line) | AVOIDABLE (write `with` at line end, fields comma-separated) |
| P4/P5 | `ProbeMH.lean` x2 (diagnose masked raw plan) | ~13 each (not timed) | n/a | first run hit the same syntax trap; second showed two plan-level preconditions (section f) | AVOIDABLE (the plan states the preconditions) |
| B3 | `… Eval.Plan.ScanTest` | 32.8 | 8495 | FAILED: 2 pins wrong (preconditions below) | AVOIDABLE |
| B4 | `… Eval.Plan.ScanTest` | 31.6 | 8495 | FAILED: same syntax trap in one more place | AVOIDABLE |
| B5 | `… Eval.Plan.ScanTest` | 34.2 | 8495 | green; ScanTest 18 s (stage 1a: 17 s) | NEEDED-IN-PLAN (once, after the ScanTest edits) |

NEEDED for the plan: B1 once (~73-104 s), B5 once (~34 s). Everything else this stage cost ~180 s of
avoidable wall (three failed ScanTest builds, five probes).

## (b) The unary-read hazard under an Iverson certificate

Probe (stage 1a production, i.e. before this stage's change). `iter t = 4`, `D[j, 0] := D0[j]`,
`D0 = [1]`, `W` 4x4 all ones, `s` sized by `W`. Output verbatim:

```
== R1 real recip under [s <= t]      (D[j, t +1] := [s ≤ t] · W[s, t] / D[j, s])
  ref ERROR: div domain error: 1/0.000000 undefined for zero input
  runPreparedDense ERROR (fail loud)
== R2 real log under [s <= t]        (D[j, t +1] := log(D[j, s]) · W[s, t] · [s ≤ t])
  ref ERROR: log domain error: log(0.000000) undefined for non-positive input
  runPreparedDense ERROR (fail loud)
== R3 real exp under [s <= t]
  ref D: some ([1, 4], #[1.000000, 2.718282, 17.872544, 57802603.688275])
  plan D: some ([1, 4], #[1.000000, 2.718282, 17.872544, 57802603.688275])
== M1 max-plus sin under [s <= t]    (D[j, t +1] := maxreduce(sin(D[j, s]) · W[s, t] · [s ≤ t]))
  ref D: some ([1, 4], #[1.000000, NaN, NaN, NaN])
  plan D: some ([1, 4], #[1.000000, NaN, NaN, NaN])
== M2 max-plus exp under [s <= t]
  ref D: some ([1, 4], #[1.000000, 3.718282, 42.193556, 2110709191693964544.000000])
  plan D: some ([1, 4], #[1.000000, 3.718282, 42.193556, 2110709191693964544.000000])
```

**Verdict: hazard CONFIRMED, in a different shape from stage 1a's guess.** Real `log 0`/`1/0` do not
give `-inf`/`inf`: `UnaryOp.applyChecked` refuses them (`log` rejects `<= 0`, `recip` rejects `0`), so the
real case fails LOUD in both evaluators (a certified program that can never run, not a wrong value).
Max-plus is silent: the unwritten slot holds `-inf`, `sin(-inf) = NaN`, and `-inf + NaN = NaN`, so
`D[1] = NaN` where the declarative reading gives `max(sin 1 + 1, -inf, ...) = 1.84`. Reference and plan
AGREE on the NaN (the reference has no causality check, so the differential cannot catch it); only the
certificate claims an equality that is false. Min-plus is the mirror case (`sin(+inf)`). `exp` (and,
by `applyChecked`, `sqrt`/`sin`/`cos` at real `0`) are harmless.

**Rule chosen (the brief's default):** the Iverson adapter certifies BARE reads only.
`termCausalityGuards` now takes the read `f` and contributes the term's Iverson factors only when
`f.unary = none`; the mask (exclusion) is unaffected. Why not a finer rule (refuse only `sin`/`cos`
in tropical, `log`/`recip` in real): it would encode carrier/algebra/function tables in the
certificate for programs that were refused before this slice anyway; the coarse rule is sound for
every future unary op and costs one line. Casts (`boolToTropical`, `realToBool`) are safe and stay
certified: they map the init value to `pad`/`one`, both absorbed [judgment].
Production behaviour change: R3/M2-style programs (Iverson-guarded history read under ANY unary) are
now refused (`stateReadNotCausal` / `causalityFailure`); they were refused before stage 1a too.
Parked [judgment, not probed]: under a MASK, a `log`/`recip` history read still evaluates the
guard-false preactivation cells, so it fails loud (domain error) although the cells are excluded.
That is a spurious loud failure, not a wrong value.

Also in this commit: `maskGuardOnTerm` returns `none` when any mask leaf is not `outRank + ctxRank`
wide (`mask.affineWidths.any (· != outRank + ctxRank)`), the 1-line defensive check stage 1a parked.

## (c) Edit list

- `termCausalityGuards` (new parameter `f : ReadPlan`; Iverson guards only for `f.unary = none`;
  docstring states why) @ `leanncd/LeanNCD/Eval/Plan/Scan.lean`.
- `maskGuardOnTerm` (leaf-width check + docstring) @ `Scan.lean`.
- `checkScanCore` `.assign` arm (`guards` computed per read, inside the factor loop) @ `Scan.lean`;
  its "Guarded causality" docstring paragraph names the bare-read restriction.
- `compileScan` Phase 5 (same move, comment updated) @ `leanncd/LeanNCD/Eval/Plan/Compile.lean`.
- `Scan.lean` row of `leanncd/LeanNCD/Eval/Plan/AGENTS.md` ("Iverson guards for bare reads only").
- `leanncd/test/Eval/Plan/ScanTest.lean`, two new sections at the end: oracle (`gcBruteSafe`,
  `gcCases`, `gcRead`, `gcLeaf`, 9 `#guard`s) and raw-plan pins (`gcCheck`, `ivScan`, `ivOneLeT`,
  `ivZeroLeT`, `mhMask`, `mhMaskGe`, `mhRead`, `mhAx`, `mhSigs`, `mhBlock`, `mhScan`,
  `mhBlockTwoReaders`, `gc2Read`, 25 `#guard`s).

## (d) Oracle

Positions: 0 = scan context `t`, 1 = output, 2 = reduction; extents {1,3}^3 (8 boxes). Read row: own
context {0,1}, output -1..2, reduction {0,1}, bias -2..1 (64). Guard: context {0,1}, output -1..1,
reduction {-1,0}, bias -2..1 (48). Ranges exactly as the scope note; nothing adjusted.
Ground truth `gcBruteSafe`: every box point with `g(x) >= 0` has `slot <= x_0`.

| Quantity | Observed [probe, then pinned in ScanTest] |
|---|---|
| cases | 24,576 |
| certified (`guardCertifiesRow`) | 3,778 |
| certified but brute-UNSAFE | 0 |
| in class (own coeff 0, guard ctx coeff 1) and refused | 2,366 |
| of those, brute-safe (completeness gap inside the class) | 569 |
| brute-safe but refused by BOTH rules (all classes, incl. unsatisfiable guards) | 7,429 (probe only, not pinned) |

`#guard`s: count; soundness (all cases); λ = 0 parity two ways (`stateReadCausalGuarded … []` ==
`causalAdvancingRowIn`, and with one `g >= 0` leaf == `causalAdvancingRowIn || guardCertifiesRow`, which
also exercises `guardLeafRows .ge` and `guardCertifies`); exact certified / in-class-refused /
in-class-gap counts; context-coefficient-0 guard never certifies; own-coefficient-1 read never
certified by a guard. Time: ScanTest compiled in 18 s vs 17 s in stage 1a, so the marginal cost is
about 1 s (not isolated; the probe evaluated all checks in ~4 s user after ~10 s of loading).

## (e) Raw-plan pins (all [test], ScanTest green)

Iverson, on `deepHistoryScan` via `ivScan r g` (term `[g] · r`, so the read is factor 1):

| Pin | Observed |
|---|---|
| ACCEPT `constReadG` under `[1 ≤ t]` (twin of `scanDoublePred`) | ok |
| REFUSE same under `scanDoublePred = [0 < 1]` | `causalityFailure 0 0 0 1` |
| REFUSE same under `[0 ≤ t]` (guard bias matters) | `causalityFailure 0 0 0 1` |
| (viii) REFUSE `constReadG` with `unary := some .log` under `[1 ≤ t]` | `causalityFailure 0 0 0 1` |

Masked sole consumer, on `nonAdvancingScan` (`Gj[j, l]`): `Pa[s] := Gj[0, s]` (slot 1),
`Y[s.] := softmax(where s ≤ t)(Pa)` (slot 2, rank-1 mask), `Gj[j, t+1] := Y[j]`:

| Pin | Observed |
|---|---|
| ACCEPT base (`s ≤ t`, local index re-indexed) | ok |
| ACCEPT mask spelled `t ≥ s` (`.ge`) | ok |
| ACCEPT read with `unary := some .log` under the mask (exclusion unaffected by (A)) | ok |
| (vi) REFUSE `t ≥ s` with read `Gj[0, t + s]` (λ would be 2) | `causalityFailure 0 0 0 0` |
| (i) REFUSE second reader of `Pa` (an `.assign` into slot 3) | `causalityFailure 0 0 0 0` |
| (i) neighbour: the same assignment reading `Y` | ok |
| (ii) `outputs := #[2, 1]` | `blockOutputNotWritten false 1` (refused EARLIER, see f) |
| (ii) function level: `soleConsumerMask {blk with outputs := #[2,1]} #[] 1` | `none`; base block `some` |
| (iii) write from slot 1 | `writeSourceNotBlockOutput false 0 1` (refused EARLIER) |
| (iii) function level: `soleConsumerMask blk #[write from 1] 1` | `none`; write from 2: `some` |
| (iv) `mask := none, maskContextRank := 0` | `causalityFailure 0 0 0 0` |
| (v) rank-0 mask `s ≤ 0` | `causalityFailure 0 0 0 0` |
| width: `maskGuardOnTerm 1 termGj <3-wide leaf> 1` | `none`; `mhMask` (2-wide): `some` |
| (vii) predicate level, positions `[t0, t1, s]`, read `G[t0, s]`: guard `s ≤ t1` | certified |
| (vii) guard `s ≤ t0 + t1` / no guard | refused / refused |

## (f) Deviations and problems

- **(ii) and (iii) are unreachable as causality refusals in raw plans.** `checkScanCore` refuses a
  block output that no state write reads (`blockOutputNotWritten`) and a write source that is not a
  block output (`writeSourceNotBlockOutput`) BEFORE the causality loop, so for a plan that reaches the
  loop, outputs = write sources. Both `soleConsumerMask` clauses are therefore defence in depth; the
  pins assert the earlier constructor AND pin each clause at function level (one-field neighbours).
- **(i) needed an assignment as the second reader.** A nonlinear step may read only a local
  assignment (`nonlinearSourceNotLocalAssignment`), so a `relu(Y)` neighbour is ill-formed.
- **(iv) and (v) change two fields** of the axiswise step (`mask` and `maskContextRank`), because a plan
  with no mask must have rank 0 and a rank-0 mask is 1 leaf-column narrower (`maskWidthMismatch`
  otherwise). The neighbour is the base plan.
- **(vii) is predicate level** (`stateReadCausalGuarded` with two context positions), not a raw plan:
  no two-axis raw scan donor exists and building one was outside the budget.
- Lean syntax trap (cost three builds/probes): in `{ x with a := v` a field on the NEXT line does not
  parse; write `{ x with` and then comma-separated fields.
- No source-level programs were touched (1b-ii's job); `ScanCompileTest`/`NonlinCompileTest` were
  not rebuilt this stage, although `termCausalityGuards`'s signature changed (both callers are in
  `Scan.lean`/`Compile.lean`, built in B1; no test module calls it by name — `rg` before 1b-ii to confirm).

## (g) Parked (one-line cost)

- Spurious loud domain error for a `log`/`recip` history read under a MASK (guard-false cells are
  still evaluated): document, or skip evaluation of excluded cells (runtime change, ~1 dispatch); not soundness.
- Finer unary rule (keep Iverson certificates for unary ops whose image of the init value is
  absorbed, e.g. `exp`): ~0.5 dispatch + a per-carrier table; no known user need.
- Completeness gap of 569 in-class cases (a single λ = 1 multiplier cannot use guard slack across
  extents); no action unless a program needs it.
- `maskGuardOnTerm`'s `ctxRank == 0` clause is redundant with `t.contextPos.size != ctxRank` for every
  term with a context (equivalent mutant); keep it as documentation.
- Carried from stage 1a: `RawStep.lean` docstring nit, `not`-over-`rel`, sink leaf, DSL AGENTS stale sentence, JAX Iverson lift.

## (h) For stage 1b-ii

**Source-level pins** (ScanCompileTest or NonlinCompileTest, reference == plan via `diffEqB`), names
suggested: `gcKvHist` (kv_hist value from report 1), `gcDpPrefix` `[0,1,5,9]`, `gcDpSegment` (`∧`
window; row 0 `[0,1,5,9,15,19,16]`, row 1 `-∞`), `gcLinHist` `[0,0.5,6,5.5,0,1,2,2]`, `gcWhereLt`
(`where s < t`), `gcWhereEq` (`where s = t`), `gcWindowMask` (`where s ≤ t ∧ s > t − 2`); refusals
d1-d6 with locators from report 1; PLUS (new this stage) `gcUnaryIverson`: report 1's lin-hist or the
DP with `sin(D[j, s])` (max-plus) or `log(Kh[…])` under `[s ≤ t]` must be refused with
`stateReadNotCausal <scan> <state> ri ti fi` (the M1 program here is a ready value witness:
reference gives `[1, NaN, NaN, NaN]`); and `gcUnaryMask`: the same unary read under `softmax(where s ≤ t)`
stays accepted (use `exp` so no domain error fires).
Also add to ScanTest (cheap, no new donor) direct `guardCertifies` pins for `or`, `and`, `not` and an
`lt` leaf, since NO current ScanTest pin reaches those arms.

**Mutation manifest** (line numbers at tip `52cc1472`, `Scan.lean` unless noted):

| Mutant | Target | Killer (ScanTest unless noted) |
|---|---|---|
| drop own-coefficient test `row.getD ctxPos 0 == 0` | L273 | oracle (4b) and pin (vi) |
| ignore `g.bias` (`bias + g.bias` -> `bias`) | L277 | oracle soundness/counts; pin `ivOneLeT` accept flips |
| `or` takes either side (`&&` -> `||`) | L261 | NONE today: needs the new `or` pin or d2 (source) |
| `and` needs both (`||` -> `&&`) | L260 | NONE today in ScanTest: `gcDpSegment`/`gcWindowMask` (source) or a new pin |
| drop other-context check `g.coeffs.getD p 0 == 0` | L275 | (vii) predicate pin |
| local mask index straight to iteration position (`posOf.getD k 0` -> `k`) | L323 | mask ACCEPT pin |
| drop leaf-width check | L318 | width pin |
| Iverson guards for unary reads (drop `if f.unary.isSome`) | L338 | (viii) |
| skip single-consumer (`soleConsumerMask` -> first masked axiswise reading the slot) | L340-351 | (i) |
| drop outputs clause / writes clause of `soleConsumerMask` | L346 | function-level (ii)/(iii) pins |
| Compile Phase 5 ignores the mask (`stepMaskOf` pushes `none`) | `Compile.lean` axiswise arm | `gcKvHist` (source level; ScanTest cannot see Compile) |
| Compile Phase 5 drops Iverson guards | `Compile.lean` Phase 5 | `gcLinHist`/`gcDpPrefix` (source level) |

Redundant from the scope note: "drop the `a = 0` test" is killed twice (keep one manifest entry, killer
the oracle); "skip the single-consumer check" and "drop outputs/writes clause" overlap only partly
(keep both: the clauses are unreachable through `checkScanPlan`). Equivalent: dropping `ctxRank == 0`.

## (i) Cost

Tool calls: ~95 by my count (harness count will be higher if it counts differently): a BREACH of the
~60 budget by ~35. Causes: one probe spelling error, the Lean structure-syntax trap (3 extra
builds/probes), two raw-plan preconditions found only by building. Context: ~130k ESTIMATE (under 250k).
Builds: 5 lake invocations, 240.6 s wall (2 NEEDED: 137.8 s). Probes: 5 runs, ~66 s.
