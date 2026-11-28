# Guarded causality: prototype stage 1b-ii report

Branch `worktree-proto-guarded-causality`. Commits this stage: `ab9db451` (all test pins, patch 0004)
and `cb834886` (mutation manifest, `expected_guarded.py`, the patch file). Patches 0001..0004 apply in
order with `patch -p1` (no fuzz, no offset) onto `a008ae5` copies of the five touched files
(`git show a008ae5:<path>`, not the primary checkout, whose `main` may have moved), and all five
results are `cmp`-identical to `ab9db451`. Tags: [built], [test] (a `#guard` in a green module),
[run] (mutation cycle), [judgment].

## (a) Build necessity

| # | Run | Wall s | Jobs | Result | Verdict |
|---|---|---|---|---|---|
| B1 | `lake-build.sh … Eval.Plan.ScanTest Eval.Plan.NonlinCompileTest` | 60.0 | 8522 | green FIRST try; rebuilt `LeanNCD.Eval.Plan.Adapter` 34 s (stale since 1b-i's Compile edit), ScanTest 41 s, NonlinCompileTest 8.9 s | NEEDED-IN-PLAN (once, after the test edits) |
| C1 | `mutation-manifest.sh --check` (13 entries) | <1 | n/a | OK | NEEDED (cheap) |
| M0 | manifest run with `--out leanncd/.cache/…` | 0.05 | n/a | refused: `.cache` does not exist in a worktree | AVOIDABLE (put `--out` in an existing dir) |
| M1 | manifest run, 13 entries | 1282.0 | ~8521 per cycle | 12 killed, GC5 survived (section d) | NEEDED-IN-PLAN for the 12 kept entries (~1180 s) |
| C2 | `--check` after dropping GC5 (12 entries) | <1 | n/a | OK | NEEDED (cheap) |
| V | patch 0001..0004 replay + `cmp` (scratch script) | <1 | n/a | 5/5 identical | NEEDED (cheap) |
| G | `lake-build.sh … Tests JaxExperiment` | see (e) | see (e) | see (e) | NEEDED-IN-PLAN (the single final gate) |

No probes were needed this stage: every guessed locator and value built green on the first try.

## (b) Pins added (all [test], green in B1)

ScanTest (end of file, after the 1b-i pins), `guardCertifies` arms directly. Positions `[t, s]`,
extents 3, read row `s + b`, `gcOk b = guardCertifiesRow #[3,3] #[0] #[0,1] b 0`, `gcGood = s ≤ t`,
`gcBad = s ≤ t + 1`:

| Pin | Guards | Observed |
|---|---|---|
| `gcGood` certifies, `gcBad` refuses (b = 0) | leaf baseline | true / false |
| `or gcGood gcGood` | `or` with both sides certifying | certified |
| `or gcGood gcBad`, `or gcBad gcGood` | `or` needs BOTH sides | refused, refused |
| `and gcGood gcBad`, `and gcBad gcGood` | `and`: EITHER conjunct | certified, certified |
| `and gcBad gcBad` | `and` not vacuous | refused |
| `not (s > t)` | `not` never certifies (not-over-rel parked) | refused |
| `s < t` at b = 1; `s ≤ t` at b = 1 | `lt` offset -1 is load-bearing | certified / refused |

NonlinCompileTest (new section "Guarded causality, source level"), every ACCEPT is `diffEqB`
(reference AND compiled plan) against the values printed by `expected_guarded.py`:

| Pin | Guards | Observed |
|---|---|---|
| ACCEPT `gcKvHist` | the natural `kv_hist` (mask certifies a free-axis history read) | `[4,4]` value, (c) |
| ACCEPT `gcWhereLt` (`s < t`) | `lt` leaf; step 0 all-masked → zeros | (c) |
| ACCEPT `gcWhereEq` (`s = t`) | `eq` leaf | one-hot (c) |
| ACCEPT `gcWindowMask` (`s ≤ t ∧ s > t - 2`, history read) | `and` mask through the first conjunct | (c) |
| ACCEPT `gcUnaryMask` (`exp(Kh[k,s])` under the mask) | bare-read restriction is Iverson-only | (c) |
| d1 REFUSE `where s ≤ t + 1` | look-ahead mask | `stateReadNotCausal "Kh" "Kh" 1 0 0`; neighbour `gcKvHist` |
| d2 REFUSE `where s ≤ t ∨ s = 0` | `or` needs both | `… "Kh" "Kh" 1 0 0`; neighbour `s < t ∨ s = t` ACCEPTED with `gcKvHist`'s value |
| d3 REFUSE data mask `+ Mk[s, t]` | data is not a guard | `… "Kh" "Kh" 1 0 0`; neighbour `gcKvHist` |
| d4a REFUSE `where s ≥ 0` | no `t` | `… "Kh" "Kh" 1 0 0`; neighbour `gcKvHist` |
| ACCEPT `gcLinHist` | Iverson factor of the read's own term | `[0,0.5,6,5.5,0,1,2,2]` |
| d4b REFUSE Iverson `[0 = 0]` | constant guard | `… "Kh" "Kh" 2 0 0`; neighbour `gcLinHist` |
| d6 REFUSE Iverson `[s ≤ t + 1]` | look-ahead Iverson | `… "Kh" "Kh" 2 0 0`; neighbour `gcLinHist` |
| d5 REFUSE `… · Vh + [s ≤ t] · Z` | guard on ANOTHER term | `… "Kh" "Kh" 2 0 0`; neighbour (guard on both terms) ACCEPTED `[0,1.5,9,11.5,0,6,13,20]` |
| ACCEPT `gcDpPrefix` | max-plus Iverson | `[0,1,5,9]` |
| ACCEPT `gcDpSegment` (`iter t = 7`, `axis s = 5`, `∧` window) | Iverson `and`; -inf absorption | row 0 `[0,1,5,9,15,19,16]`, row 1 all -inf |
| REFUSE `gcUnaryIverson` (max-plus `sin(D[j,s])` under `[s ≤ t]`) | Iverson certifies bare reads only | `stateReadNotCausal "D" "D" 0 0 0` (the scan is named after its first state `D`) |
| reference on `gcUnaryIverson` | WHY: the hazard is real | `isNaN` = `[false, true, true, true]` |
| neighbour: bare `D[j, s]` | | ACCEPTED `[1,2,3,4]` |

Every pin carries a WHY comment in the file. `rg termCausalityGuards` over `LeanNCD` and `test`: only
the two production callers (`Scan.lean:790`, `Compile.lean:1436`) and docs; no test caller, nothing to fix.

## (c) Independent-value check

`python3 -I papers/guarded_causality_files/expected_guarded.py` (plain Python, declarative reading:
history extent N, step t writes slot t + 1, guard-false cells removed, all-masked softmax row = zeros):

```
gcKvHist      where s <= t: [0.0, 1.0, 0.11920292202211755, 0.5922010701861591, 0.0, 0.0, 0.8807970779778823, 0.3591881057825386, 0.0, 0.0, 0.0, 0.04861082403130227, 0.0, 0.0, 0.0, 0.0]
gcWhereLt     where s < t: [0.0, 0.0, 1.0, 0.6224593312018546, 0.0, 0.0, 0.0, 0.37754066879814546, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
gcWhereEq     where s = t: [0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0]
gcWindowMask  where s <= t and s > t - 2: [0.0, 1.0, 0.11920292202211755, 0.0, 0.0, 0.0, 0.8807970779778823, 0.8807970779778823, 0.0, 0.0, 0.0, 0.11920292202211755, 0.0, 0.0, 0.0, 0.0]
gcUnaryMask   exp(Kh) under where s <= t: [0.0, 1.0, 0.05889815079291173, 0.3848273226480794, 0.0, 0.0, 0.9411018492070883, 0.5959964555619095, 0.0, 0.0, 0.0, 0.019176221790011074, 0.0, 0.0, 0.0, 0.0]
gcLinHist: [0.0, 0.5, 6.0, 5.5, 0.0, 1.0, 2.0, 2.0]
gcGuardBoth   (d5 neighbour): [0.0, 1.5, 9.0, 11.5, 0.0, 6.0, 13.0, 20.0]
gcDpPrefix: [0.0, 1.0, 5.0, 9.0]
gcDpSegment   [s <= t and s > t - 3]: [0.0, 1.0, 5.0, 9.0, 15.0, 19.0, 16.0, -inf, -inf, -inf, -inf, -inf, -inf, -inf]
gcDpBare      (gcUnaryIverson neighbour): [1.0, 2.0, 3.0, 4.0]
```

Agrees with every stage-1a probe value (6-digit prints) and the Lean pins use exactly these digits;
`diffEqB` (`approxEq`, ε = 1e-6, `-inf == -inf`) is green for both evaluators [test].

## (d) Mutant table (one run, [run]; manifest `papers/guarded_causality_mutations_post.json`)

The script prints no per-entry wall time; the run total was 1282.0 s for 13 entries (mean 98.6 s per
cycle = mutated build + restored build). Restored builds: ~41 s (Scan → ScanTest chain), ~41 s (Compile →
Adapter → NonlinCompileTest). "Failing lines" are the `#guard` lines the mutated build reported.

| Entry | File | Killer | Failing lines | `expect` | Status |
|---|---|---|---|---|---|
| GC1 drop own-coefficient test | Scan.lean | ScanTest | 3057 (soundness), 3066, 3074, 3153 (vi) | `gcBruteSafe` | KILLED |
| GC2 ignore `g.bias` | Scan.lean | ScanTest | 3057, 3066, 3067, 3069, 3099 (`[0 ≤ t]`), 3202, 3206, 3209, 3214 | `gcBruteSafe` | KILLED |
| GC3 `or` either side | Scan.lean | ScanTest | 3206 (new `or` pin) | `gcBad` | KILLED |
| GC4 `and` needs both | Scan.lean | ScanTest | 3208 (new `and` pin) | `gcBad` | KILLED |
| GC5 guard may mention another context | Scan.lean | ScanTest (vii) | none: build GREEN | `gc2Read` | SURVIVED, dropped from manifest (f) |
| GC6 mask index → iteration position | Scan.lean | ScanTest | 3148, 3149, 3151, 3159 (mask ACCEPT pins) | `mhScan` | KILLED |
| GC7 drop leaf-width check | Scan.lean | ScanTest | 3181 (width pin) | `maskGuardOnTerm` | KILLED |
| GC8 Iverson guards for unary reads | Scan.lean | ScanTest | 3107 (viii) | `UnaryOp.log` | KILLED |
| GC9 skip single consumer (`.axiswise ax :: _`) | Scan.lean | ScanTest | 3158 (i) | `mhBlockTwoReaders` | KILLED |
| GC10 drop outputs clause | Scan.lean | ScanTest | 3164 (ii) function level | `outputs` | KILLED |
| GC11 drop writes clause | Scan.lean | ScanTest | 3170 (iii) function level | `soleConsumerMask` | KILLED |
| GC12 Phase 5 ignores the mask (`stepMaskOf.push none`) | Compile.lean | NonlinCompileTest | 594, 608, 621, 632, 646, 671 (kv family) | `diffEqB gcKvHist` | KILLED |
| GC13 Phase 5 drops Iverson guards (`{ t with factors := #[] }`) | Compile.lean | NonlinCompileTest | 717, 754, 768, 779, 800 (lin/DP family) | `diffEqB gcLinHist` | KILLED |

12 killed, 1 survived. Every `expect` was seen in its mutated build log (the manifest verdict column);
they were authored before the run and CONFIRMED by it, not copied afterwards. `GC10`'s `outputs` is a
weak string (it appears in the pinned expression `{ blk with outputs := … }`); tighten at plan time
if wanted.

## (e) Full gate

`lake-build.sh <WT>/leanncd Tests JaxExperiment` on the committed, clean tree (`cb834886`):
**GREEN, 8846 jobs, 475.6 s wall** (earlier full runs 837-1218 s; the targeted B1 build and the
mutation run's restored builds had already rebuilt the Scan/Compile/Adapter chain). 59 modules
rebuilt (`✔ … Built` lines), including `Eval.Plan.ScanCompileTest` (49 s, its first rebuild since
1b-i's `termCausalityGuards` signature change), `Eval.Plan.EvalPlanTest` (43 s),
`LeanNCD.Eval.Plan.Dense32` (43 s) and the Semantics test modules. No `error:` line in the log:
**no existing pin flipped or failed.** `experiments/jax_bridge/check-lean-drivers.sh`: [not run]
(budget; the gate built `JaxExperiment` green, and no JAX-side file changed).

## (f) Problems and deviations

- **GC5 survived (the report-2 table predicted (vii) kills it; it does not).** `maxSlotOffset` bounds
  every non-own position, other context positions included, by its box extent, so a guard with a
  POSITIVE coefficient on another context position (`s ≤ t0 + t1`, pin (vii)) is already refused by the
  slot bound. The clause `g.coeffs.getD p 0 == 0` only matters for a NEGATIVE other-context coefficient,
  e.g. `s ≤ t1 - t0`, which IS sound under the box model (`t0 ≥ 0`) [judgment]. So the clause is a
  conservative restriction mirroring `causalAdvancingRowIn`, equivalent on soundness; killing GC5 would
  need a pin that asserts the refusal of a sound guard. Not done: dropped from the manifest, parked (g).
- Source pins all live in ONE module (`NonlinCompileTest` already had `diffEqB`, `sourceEvalOf`,
  `sourceCompileCauseOf`, `tl`); ScanCompileTest's `rej` was not needed (`sourceCompileCauseOf` is the
  source-level counterpart).
- Extra inputs are passed only where needed (`gcKvIn.insert "Mk" …`, `gcLinZIn`) rather than added to
  the shared input maps, so no accepted program sees an unused input.
- The d2 neighbour (`s < t ∨ s = t`) and d5 neighbour (guard on both terms) are full `diffEqB`
  differentials, not just "accepted".
- `--out leanncd/.cache/…` failed (directory absent in a worktree); the plan should name an existing
  directory or the scratchpad.
- Per-entry mutation wall seconds are NOT available (the script prints none); only the total is measured.

## (g) Parked (one-line cost)

- GC5: decide whether a guard may mention another context position with a negative coefficient (sound by
  the box argument): either pin the refusal of `s ≤ t1 - t0` (conservative intent, ~0 dispatch: one
  `#guard` + one cycle) or relax the clause (needs a soundness argument for nested-scan ordering, ~0.5).
- Carried from 1b-i: spurious loud domain error for `log`/`recip` under a mask; finer unary rule;
  569-case completeness gap; `ctxRank == 0` equivalent clause; `RawStep.lean` docstring; not-over-rel /
  sink leaf (d2 is exactly that gap); DSL AGENTS stale sentence; JAX Iverson lift.

## (h) Minimal final gate set (for the plan)

1. Targeted after production edits: `lake-build.sh … LeanNCD.Eval.Plan.Compile` (~73-104 s, 1b-i B1).
2. Targeted after test edits: `lake-build.sh … Eval.Plan.ScanTest Eval.Plan.NonlinCompileTest` (60 s here,
   incl. Adapter 34 s).
3. Mutations: 12 entries ≈ 1180 s serial (measured 98.6 s mean). Under 40 min, so one batch is fine;
   to halve wall in two worktrees use label prefixes (note `GC1` alone also matches GC10-GC13; use
   `"GC1 ("`): batch A `"GC1 (" "GC2 " "GC3 " "GC4 " "GC6 " "GC7 "` (6 Scan entries, ~590 s est.),
   batch B `"GC8 " "GC9 " "GC10 " "GC11 " "GC12 " "GC13 "` (~590 s est.).
4. Full gate `Tests JaxExperiment` once (section e), can run in parallel with step 3 only in a
   SEPARATE worktree (the mutation cycles edit `Scan.lean`/`Compile.lean` in place).

## (i) Cost and what is unverified

Tool calls: ~55 by my count (harness count may be higher). Context: ~110k estimate. Builds: B1 60 s,
mutations 1282 s, gate (e). Unverified: per-mutant wall times; GC5's soundness claim for negative
other-context coefficients is [judgment] (box argument), not probed; `check-lean-drivers.sh` see (e).
