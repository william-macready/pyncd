# Guarded causality: Lean slice record (2026-11-28)

**Final clearance:** the owner-authorized initializer fix `da6a762a` resolves the
original soundness finding. The fix's full gate, eight drivers, affected mutations
and fresh scoped soundness review are green. The historical stop below is
preserved; the final fix measurements and approved conservative boundary follow it.

Plan: [guarded causality Lean implementation](../leanncd/docs/superpowers/plans/2026-11-28-guarded-causality-lean.md).
Evidence package: [prototype reports and patches](guarded_causality_files/).
The four prewritten patches were applied without edits, starting from the five
files at prototype base `a008ae51`; all five results are byte-identical to
verified production/test tip `ab9db451`.

## What landed

Production commit `299510db` adds the shared guarded predicate and its two adapters;
test commit `796eec82` adds the oracle, raw-plan, combinator and source-level pins.
Local-main integration awaits the final gates and whole-branch review.
No JAX file, runtime worker, strict profile predicate, or existing test pin changes.

`guardCertifiesRow` is the lambda = 1 certificate over iteration positions:
where `g(x) >= 0`, `slot - t <= slot - t + g(x)`. A read's own-context coefficient
must be 0, the guard's must be 1, and neither may mention another context
position. `maxSlotOffset` bounds the sum row and sum bias over the box.
`stateReadCausalGuarded` makes the affine-only/guarded choice per advancing
dimension; all guards hold simultaneously wherever a read reaches the result.
The strict `causalAdvancingRow`/`stateReadCausal` pair and the lambda = 0 helpers
remain unchanged.

`guardLeafRows` normalizes affine comparisons `<=`, `<`, `>=`, `>`, `=` and
integer equality. `guardCertifies` accepts either conjunct of an `and`, requires
both sides of an `or`, and refuses `not`, `ne` and non-affine operands.
`maskGuardOnTerm` reindexes output/context mask coordinates through the term's
`outputPos`/`contextPos`, with width and position checks. `soleConsumerMask`
requires exactly one masked axiswise consumer and excludes block-output and
state-write escapes. Compile Phase 5 retains one `stepMaskOf` entry per recurrence;
the raw checker independently checks the consumer obligation.

`termCausalityGuards` contributes the read's own term's Iverson factors only for
bare reads with compatible captured-state initialization: finite `zero` or the
reading assignment's own `algebraStateInit` (`0_K`). A unary can map the unwritten initializer to a non-absorbed value:
max-plus `sin(-inf)` gives NaN, and the reference witness `gcUnaryIverson` has
`isNaN = [false, true, true, true]`. Its bare neighbour is accepted. A mask excludes
cells instead of multiplying them, so its certificate can cover unary reads,
subject to the existing loud runtime domain checks.

## Fixed owner decisions

- Both mask and Iverson adapters use one predicate in this Lean slice.
- The exact-semiring annihilation argument is accepted with the IEEE qualification
  for non-finite future values; unary Iverson reads are not certified.
- Guard normal form is fixed as above; rank-0 masks do not certify.
- OD-1: run the 12 kept mutants once, serially in the background.
- OD-2: GC5 remains dropped and listed as a silently-ignored cell.
- OD-3: run the eight Lean drivers once after G1.
- No remote push. No JAX implementation, fixture or gradient work in this slice.

## Evidence verified through Task 2

| Quantity | Plan | Observed |
|---|---|---|
| Targeted build jobs | 8522 | 8522, exit 0, no errors |
| Targeted wall seconds | 60.0 prototype; 111-221 fresh-worktree estimate | 66.04 |
| `ScanTest` guards | 77 -> 116 (+39) | 77 -> 116 (+39) |
| `NonlinCompileTest` guards | 59 -> 79 (+20) | 59 -> 79 (+20) |
| Oracle cases | 24,576 | 24,576, built pin |
| Certified | 3,778 | 3,778, built pin |
| Certified but brute-unsafe | 0 | 0, built universal soundness pin |
| In-class refused | 2,366 | 2,366, built pin |
| Brute-safe in-class refused | 569 | 569, built pin |
| Post-code manifest | 12 entries, unique old strings | 12 entries, 12 selected, check passed |
| Prototype fidelity | five files identical to `ab9db451` | empty five-file diff |
| Injected `AGENTS.md` tail | 2094 bytes, <= ~3000 | 2094 bytes |

The targeted command was
`bash <WT>/leanncd/scripts/lake-build.sh <WT>/leanncd Eval.Plan.ScanTest Eval.Plan.NonlinCompileTest`,
timed with `/usr/bin/time -p`, logged to `leanncd/.cache/t2-build.log`.
All Lean edits preceded this first build. The test commit and count/fidelity checks
preceded it, following the owner's explicit order of work.
Original G1/G2/G3 results and review dispositions are recorded below. The first
soundness review blocked integration; the authorized fix and fresh review later
resolved that finding, as recorded in the final clearance section.

The values come from `diffEqB`: reference AND compiled-plan approximate equality
against literals independently computed by [expected_guarded.py](guarded_causality_files/expected_guarded.py).
The accepted families are `gcKvHist`, `gcWhereLt`, `gcWhereEq`, `gcWindowMask`,
`gcUnaryMask`, `gcLinHist`, `gcDpPrefix` and `gcDpSegment`, with accepted d2/d5
and unary-refusal neighbours. Refusals retain their typed source locators.

## Parked: owner and one-line cost

| Item | Owner / cost |
|---|---|
| JAX Iverson lift and history fixtures | CLOSED, implementation `70a24a40`, final review/fix `7386261b`; record [papers/jax_iverson_lift_record.md](jax_iverson_lift_record.md) |
| Min-plus JAX and einsum/candidate boundaries | OPEN; separate slices, not part of the affine-reference lift |
| GC5, negative other-context coefficient, no two-axis raw pin | keep dropped; ~0 dispatch to pin conservative refusal, ~0.5 to relax; raw pin ~1 dispatch |
| `not`-over-`rel` and the `s = 0` sink leaf: a COMPLETENESS gap in the guard certificate | OPEN, ~0.5 dispatch plus oracle rows. Probed 2026-11-30: the guards `[s = 0]` and `[s = 0 ∨ s ≤ t]` are refused (`stateReadNotCausal`) although they are causal, because `guardCertifiesRow` is a one-multiplier Farkas branch that needs the guard row to mention the context position with coefficient exactly 1, and `s = 0` has no `t` term. Such a leaf could be certified using `t ≥ 0` (guard row `-s ≥ 0`: `slot - t ≤ -t ≤ 0`). The both-sides rule for `or` in `guardCertifies` is CORRECT and must stay (soundness: `[s ≤ t ∨ s ≤ t + 1]` is refused; accepting "either side" would let it read slot `t + 1`). Any change needs oracle rows for `or`, `not` and leaf combinations. Workaround that already works: `s ≤ t ∧ (s = 0 ∨ window)` (any conjunct of an `and` certifies); the outer-disjunction spelling `s = 0 ∨ (s ≤ t ∧ window)` is refused on the mask's key read. |
| Pin the natural sink-window KV cache on JAX (`softmax(where s ≤ t ∧ (s = 0 ∨ t - s < 3))`, value guard plain `[s ≤ t]`) | OPEN, ~0.5 dispatch: a `kv_nat_sink` fixture pair. Probed 2026-11-30 on the Lean side only (checker, JAX emitter and Lean reference accept it; output equals the 3-slot window until slot 0 leaves it, then differs); JAX numerics, jit, float32 and gradients not checked, and nothing pins the spelling today, so a later change to the guard certificate could break it silently. |
| Mask propagation: let the softmax mask certify the consumer's causality so the value read needs no explicit `[s ≤ t]` | CLOSED by the narrowed L2, `propagateStepMasks`, see papers/jax_iverson_lift_record.md addendum 2026-11-30 (2) (L1 not done). Original note: ergonomic only; recommendation: do not do L1, L2 optional. Read-only probe 2026-11-30 (code reading, nothing built). The mask is keyed to the PRODUCER assignment of the scores (`stepMaskOf`, used by the checker loop in `Eval/Plan/Compile.lean`), so the consumer `Yo := Pa · Vh` has no guard of its own and the explicit `[s ≤ t]` is value-redundant (masked entries are exactly `0`, an all-masked row is zeros, `softmaxRowWith` in `Eval/Nonlin.lean`) but needed by the certificate. L1, a plan-level third guard source in the checker: about 2-3 dispatches plus a library rebuild, and it widens the soundness surface (the checker would trust a fact about another statement's output). L2, a DSL desugar that inserts the Iverson factor (`RHSExpr.nonlin = axiswise fn (some mask)` to `Factor.iverson` on the sole consumer): lowest soundness risk because the unchanged checker re-verifies the result, but not cheaper in dispatches and it must be demand-driven (only when the consumer is a bare read of the masked output). Gain is source brevity only; no capability is missing. |
| 569-case completeness gap | no action unless a program needs it |
| `log`/`recip` under a mask fails loudly on excluded cells | runtime change to skip evaluation, ~1 dispatch |
| Finer unary Iverson rule (`exp` can be harmless) | later, ~0.5 dispatch plus per-carrier table |
| Stale `BlockStep.sourceSlots` and `stateReadCausalIn` docstrings | later, ~0 dispatch plus rebuild cost; not edited |
| Stale DSL `AGENTS.md` sentence | next JAX slice |
| Redundant `ctxRank == 0` clause | keep as documentation; equivalent mutant |
| Remaining silently-ignored case/class cells | individually adjudicated in [soundness review](guarded_causality_files/review_soundness.md); cross-algebra annihilation is a blocker, not parked |

## Preflight corrections and execution accounting

The first two attempts stopped at Task 0 as required: preparation created an
untracked ledger, and the first correction named the wrong status line.
Main plan fixes `e919ec30` and `754d7694` were fast-forwarded, changing only the plan.
The sole permitted untracked line is
`?? .superpowers/sdd/2026-11-28-guarded-causality-lean/`.
The ledger remains untracked, unmodified, unexcluded and uncommitted.
Preparation used a fixed Python `chdir`/`exec` adapter because the shell tool lacks
a working-directory argument; the preparation script itself was unchanged.

Initial stopped preflight: 44 underlying tool calls plus 7 parallel wrappers.
First correction/stop: **8** underlying calls plus 2 parallel wrappers. The earlier
stop response incorrectly called this 10 underlying calls; 10 was the total
including wrappers. Harness events independently confirm the corrected counts below.

## Task 4 first outcome: STOP (resolved by the authorized fix below)

The independent soundness reviewer reported:

> BLOCKED: bare Iverson reads can accept unwritten cross-algebra initialization.
> A min-plus state's +inf initialization produces 0 * +inf = NaN in a real
> recurrence, even with entirely finite future values and no unary. This is
> outside the fixed future-value caveat.

The complete, statically derived raw-plan construction is in
[review_soundness.md](guarded_causality_files/review_soundness.md).
No counterexample probe was run, and no claim is made that it is an executed test.
There was no failing shell command: the stop was triggered by the read-only
SOUNDNESS lens of Task 4.

Concretely, a min-plus history `H` has initializer `+inf` but completed finite
values `[1, 2, 3]`. A real recurrence `D[t+1] = sum_s H[s] * [s <= t]` is
accepted by the bare-read Iverson adapter. At `t = 0`, the immutable snapshot is
`[1, +inf, +inf]`; eagerly evaluating the excluded terms produces `+inf * 0`
and NaN, instead of the finite-history result `[0, 1, 3]`.
`checkStateInitTie` validates writers, while `termCausalityGuards` does not check
whether the reading algebra absorbs the captured state's initializer. The
opposite tropical reading has the corresponding opposite-infinity hazard.
This is not the owner's fixed non-finite-FUTURE/unary caveat.

**Disposition:** accept as a blocking production finding. Do not merge, change
Lean, invent a new patch, run a fix build, or remove the branch/worktree.
Recommendation: the plan owner supplies a verified focused production/test patch
for cross-algebra initializer annihilation, then updates the prescribed batched
gates and affected mutation reruns. No such fix was attempted here.

### Gates actually run

`<WT>` is `/Users/williammacready/code/python/pyncd/.claude/worktrees/guarded-causality-lean`.
Each command ran serially, in the background, with `/usr/bin/time -p` and output
redirected to its named log. Both reviews ran during G3 against committed snapshots.

| Gate | Command | Wall s | Jobs | Result |
|---|---|---:|---|---|
| T2 | `bash <WT>/leanncd/scripts/lake-build.sh <WT>/leanncd Eval.Plan.ScanTest Eval.Plan.NonlinCompileTest` | 66.04 | 8522 | exit 0; all guards pass |
| G1 | `bash <WT>/leanncd/scripts/lake-build.sh <WT>/leanncd Tests JaxExperiment` | 124.53 | 8846 | exit 0; no Lean error diagnostics or existing pin failures |
| G2 | `bash <WT>/leanncd/experiments/jax_bridge/check-lean-drivers.sh` | 64.19 | not observable: internal build log suppressed and removed by driver script | exit 0; all eight drivers clean |
| G3 | `bash <WT>/leanncd/scripts/mutation-manifest.sh --out <WT>/papers/guarded_causality_files/mutation_run.md <WT>/leanncd <WT>/papers/guarded_causality_mutations_post.json` | 486.05 | 8495 for each Scan-target restoration; 8521 for each Compile-target restoration | exit 0; 12/12 PASS |

Logs: `leanncd/.cache/t2-build.log`, `g1.log`, `g2.log`, `g3.log`.
Total measured gate wall time: **740.81 s**. Per-mutant wall seconds are not emitted
by the harness and were not independently timed; none are invented.
The G1 log has one `error:` substring in the expected informational
`faults-good-plan-error` label, not a Lean error diagnostic. The exact surrounding
informational outputs and the absence of diagnostic `error:` lines were inspected.
G1 rebuilt **81** modules, versus the prototype's **59**.

| Mutant | Expected failure seen | Restored jobs | Result |
|---|---|---:|---|
| GC1 | `gcBruteSafe` | 8495 | PASS |
| GC2 | `gcBruteSafe` | 8495 | PASS |
| GC3 | `gcBad` | 8495 | PASS |
| GC4 | `gcBad` | 8495 | PASS |
| GC6 | `mhScan` | 8495 | PASS |
| GC7 | `maskGuardOnTerm` | 8495 | PASS |
| GC8 | `UnaryOp.log` | 8495 | PASS |
| GC9 | `mhBlockTwoReaders` | 8495 | PASS |
| GC10 | `outputs` | 8495 | PASS |
| GC11 | `soleConsumerMask` | 8495 | PASS |
| GC12 | `diffEqB gcKvHist` | 8521 | PASS |
| GC13 | `diffEqB gcLinHist` | 8521 | PASS |

The generated [mutation_run.md](guarded_causality_files/mutation_run.md) records
every killed build, successful restoration, byte-identity check and observed
expected failure string. The controller read all twelve PASS rows, independently
counted twelve manifest PASS verdicts and zero FAIL verdicts, and obtained an
empty five-file diff against `ece3e12f` after G3. GC5 remains dropped.
The supplied mutant set does not test the newly found cross-algebra defect.

### Two independent review lenses and dispositions

- **SOUNDNESS:** independent session `876f08e4-a82e-4d89-ab5e-3a1082f5e992`;
  [report](guarded_causality_files/review_soundness.md). The affine bound,
  per-dimension composition, coordinate binding, mask escape check, strict door
  and recurrence indexing were accepted. Every S cell was individually
  adjudicated. Min-plus opposite-algebra initialization requires the same
  focused fix as the blocker; other S cells were accepted with the report's
  stated reasoning, qualifications and parked costs. Integration is not approved.
- **TESTS:** independent session `36a93910-8c31-46df-b0f6-e2a0cdb67a11`;
  [report](guarded_causality_files/review_tests.md). No blocking test defect.
  Patch 0003 has **9 oracle + 23 raw-plan/predicate/function guards = 32**,
  not 9 + 25; patch 0004 adds seven combinator guards. This reconciles +39.
  Some accepting neighbours require multiple structural field changes, so the
  blanket one-field wording in a Lean comment is qualified, not edited.
  GC3/GC4 are killed by combinator pins only, not the affine oracle. GC10's
  weak `outputs` string is accepted together with the exact clause, isolated
  function pin, accepting twin and observed failure; no unobserved replacement
  string or manifest edit was made.

### Re-measured differences and unverified work

- T2: 66.04 s versus 60.0 s prototype and 111-221 s estimate; jobs match 8522.
- G1: 124.53 s versus 475.6 s prototype and 8-20 min estimate; jobs match 8846;
  rebuilt modules 81 versus 59.
- G2: 64.19 s versus 1.5-2.5 min estimate (no same-slice prototype measurement).
- G3: 486.05 s for the 12 kept entries versus ~1180 s estimate; prototype
  1282.0 s was for 13 entries including GC5 and is not a like-for-like timing.
  Actual restored jobs are 8495/8521, not the report's approximate 8521 for all cycles.
- Guard counts, pinned oracle counts, byte identity and AGENTS tail size match
  the plan. Raw guard subgroup count differs by two as explained above.
- Tests review's estimated peak below 60k was not measured and was low:
  harness peak is 98,522. Soundness peak is 104,355. Both are below ~250k.
- Historical timings, the old 13-entry mutant run, GC5's negative-coefficient
  soundness remark and old JAX fixture measurements were not rerun.
- No JAX/Python verifier, independent expected-value Python execution, binary32
  guarded fixture, gradient check, counterexample probe, fix build, gate replay,
  merged-tree build or merge was run. The specified G2 generators are Lean-only.
- Local main remains **14 commits ahead, zero behind origin/main** at the
  measured stop point. It was not pushed. There is no merge SHA or cleanup:
  the named implementation branch/worktree, ledger, snapshot and logs remain.
  Other worktrees and branches were not modified.

### Harness accounting and Rule 6

Counts below are actual `tool.execution_start` events, separated by
`ownerNativeSessionId`; parallel-wrapper calls are not recorded by that harness.
The reviewer counts therefore exclude their separately reported wrappers.

| Dispatch/stage | Harness calls |
|---|---:|
| Initial stopped preflight | 44 |
| First correction/stop | 8 |
| Corrected Task 0 | 6 |
| Task 1 | 32 |
| Task 2 | 28 |
| Task 3 | 17 |
| Task 4 controller, through accounting measurement | 43 |
| SOUNDNESS reviewer | 52 |
| TESTS reviewer | 48 |

Soundness self-report was 52 operations + 7 wrappers = 59; tests self-report
was 48 operations + 9 wrappers = 57. Both underlying counts were independently
verified. Both exceeded the feasible 40-call aim, not the ~60 hard ceiling.
Controller stage counts do not include the reviewers' 100 calls.
Final stop-record persistence calls occur after this measurement and are
reported separately in the final response.

The required
`python3 <WT>/.claude/skills/slice-plan/token-report.py 69da3417-a749-4ba3-9526-13b061c37e32`
ran and printed `no transcript for session 69da3417-a749-4ba3-9526-13b061c37e32`;
it supports Claude transcripts, not this Copilot session.
Instead the controller measured the local Copilot harness `session.usage_record`
events, deduplicated by native session plus accounting sequence. `inputTokens`
already includes cache-read/write tokens; summing the three billing-detail
categories confirmed that invariant, avoiding double counting.

| Session | Model calls | Cumulative input | Peak input |
|---|---:|---:|---:|
| Controller, through accounting measurement | 75 | 10,399,529 | 203,212 |
| SOUNDNESS | 16 | 1,094,134 | 104,355 |
| TESTS | 16 | 973,176 | 98,522 |
| Total, at measurement | 107 | **12,466,839** | — |

Measured input is below the ~175M execution budget; all measured context peaks
are below ~250k. **Controller call/turn breach:** 75 model calls across this
continuous controller session exceeds the ~60-turn dispatch guideline. It spans
two mandatory preflight stops, the implementation and documentation stages, and
Task 4. This is surfaced rather than claiming compliance. Reviewer turns are
within budget. Finalization usage is additional and will be measured in the
final response; it is not silently included in these snapshot figures.

## Owner-authorized fix and final clearance

The owner confirmed the counterexample is real, fixable and in scope. New
production commit **`da6a762a`** makes `algebraStateInit` public above the adapter,
passes the reading `a.algebra` and captured `st.initValue` to `termCausalityGuards`,
and permits its Iverson half only when the read is bare and the initializer is
finite `.zero` or the reader's own `0_K`. The mask half remains outside this
condition. `compileScan` defines its single `stateInitOf` match before Phase 5
and uses it in both Phase 5 and Phase 6; the derivation is shared, not claimed to
be evaluated only once. No guard-row, mask-adapter or strict-profile logic changes.

### Regression observations

| Evidence | Before fix | After fix |
|---|---|---|
| `ScanTest` guards | 116 at `2c562379` | **123**, +7 |
| `NonlinCompileTest` guards | 79 at `2c562379` | **81**, +2 |
| Raw min-plus history, real reader | accepted by the defective adapter | `causalityFailure 1 1 0 0` |
| Raw min-plus history, max-plus reader | accepted by the defective adapter | `causalityFailure 1 1 0 0` |
| Real history / real reader neighbour | admitted | admitted and `D = [0, 1, 3]` |
| Max-plus history / max-plus reader neighbour | admitted | admitted and `D = [0, 1, 2]` |
| Four reading algebras | bare-read-only filter | finite zero and own `0_K` certify; opposite infinities do not |
| Incompatible init, unary, sole-consumer mask | mask certificate | mask certificate preserved |
| Legal source real reader over min-plus history | admitted by defective Phase 5 | `stateReadNotCausal "H" "H" 1 0 0` |
| Source real-history neighbour | admitted | reference AND compiled `D = [0, 1, 3]` |
| AGENTS injected tail | 2094 bytes before fix | 2095 bytes, within ~3000 |

Before counts were independently obtained from the exact pre-fix committed
blobs; after counts were obtained from the restored built files. The seven raw/
function guards accompany one `run_cmd` that executes both accepted neighbours.
That runtime block is additional evidence, not another `#guard`.
Every old guard passed the corrected targeted build and the full G1 gate.
The unchanged oracle still pins 24,576 / 3,778 / 0 / 2,366 / 569.

### Fix validation commands, in execution order

The commands below ran separately and in the background with timed logs. No
Lake-using jobs overlapped. `<WT>` has the same absolute meaning as above.

| Step | Command / targets | Wall s | Jobs | Outcome |
|---|---|---:|---:|---|
| Targeted attempt 1 | `bash <WT>/leanncd/scripts/lake-build.sh <WT>/leanncd Eval.Plan.ScanTest Eval.Plan.NonlinCompileTest` | 47.01 | 8522 | FAILED: new raw-fixture structure layout; production and new source pins compiled |
| Targeted attempt 2 | same command | 12.71 | 8522 | FAILED: new fixture's bang-index required an unavailable `Inhabited TensorSignature` |
| Corrected targeted | same command | **14.31** | **8522** | PASS, all existing and new pins |
| G1 | `bash <WT>/leanncd/scripts/lake-build.sh <WT>/leanncd Tests JaxExperiment` | **103.05** | **8846** | PASS, zero diagnostic errors, 81 modules rebuilt |
| G2 | `bash <WT>/leanncd/experiments/jax_bridge/check-lean-drivers.sh` | **63.20** | not exposed | PASS, all eight Lean drivers |
| GC14 discovery | `env MUTATION_LOG=<WT>/leanncd/.cache/fix-gc14-mutated.log bash <WT>/leanncd/scripts/mutation-cycle.sh 'GC14 (Iverson guards ignore captured-state initialization)' <WT>/leanncd LeanNCD/Eval/Plan/Scan.lean '!(initValue == .zero || initValue == algebraStateInit alg)' 'false' Eval.Plan.ScanTest` | **39.80** | 8495 restored | KILLED; restored build PASS |
| G3 verification | `bash <WT>/leanncd/scripts/mutation-manifest.sh --out <WT>/papers/guarded_causality_files/mutation_run_fix.md <WT>/leanncd <WT>/papers/guarded_causality_mutations_post.json 'GC8 ' 'GC12 ' 'GC13 ' 'GC14 '` | **170.19** | 8495 / 8521 restored | **4/4 PASS**, every expected failure observed, byte-identical restoration |

Total fix gate wall time, including failed attempts and discovery: **450.27 s**.
The one-targeted-attempt budget was breached by two controller mistakes, adding
**59.72 s**. They were fixed only in the new fixture; no old pin was adjusted.
GC14 ran twice: once to observe its actual diagnostic, once to verify the
manifest with that observed `expect`. This is explicit additional work, not a
claim of a single cycle. No extra full build or driver replay ran.

The first and final unfiltered manifest checks reported 13 entries, 13 selected,
every old string unique. GC8's replacement preserves the initializer condition;
GC12's find-string was unchanged; GC13's includes the new reader/init arguments.
GC14's expected failure was copied verbatim from its full discovery diagnostic:
`gcCheck gcInitSigs (gcInitScan admittedAlgebraMin admittedAlgebra) == some (ScanPlanError.causalityFailure 1 1 0 0)`.
The discovery also failed the symmetric raw refusal and opposite-infinity grid;
it did not fail from a parser/setup error.

| Fix mutation | Restore jobs | Expected failure seen | Result |
|---|---:|---|---|
| GC8 | 8495 | `UnaryOp.log` | PASS |
| GC12 | 8521 | `diffEqB gcKvHist` | PASS |
| GC13 | 8521 | `diffEqB gcLinHist` | PASS |
| GC14 | 8495 | observed complete raw counterexample refusal expression | PASS |

The [four-entry results](guarded_causality_files/mutation_run_fix.md) supplement,
not overwrite, the [original 12-entry run](guarded_causality_files/mutation_run.md).
After the reruns, an explicit five-file diff against `da6a762a` was empty.
GC1-4, GC6, GC7 and GC9-11 were **not rerun on the fix**: their mutated regions
were untouched; the oracle/combinator paths remain unchanged, and their old
Iverson fixtures use compatible zero initialization or unchanged mask guards.
All their original killer fixtures passed the corrected targeted and full gates.
Their original PASS outcomes are carried with this qualification. GC5 remains
dropped, not silently counted as a pass.

### Fresh soundness disposition

Fresh reviewer session `3944d4da-0e3c-46f7-8593-95b64ce76472` appended its review
to [review_soundness.md](guarded_causality_files/review_soundness.md), preserving
the original finding. **APPROVE:** the original and mirrored opposite-infinity
counterexamples are now refused, both call sites pass the correct reader/captured
initializer, and masks, unary exclusion and strict predicates are preserved.
No new blocker was found. The original tests lens was not rerun, as directed.
Its raw-count and multi-field-neighbour documentation qualifications are corrected.

**Intentional legitimate-program loss:** the exact initializer-only rule also
refuses some safe cast/Boolean Iverson-only programs previously certified. A
Boolean reader with `realToBool` over min-plus history maps unwritten `posInf` to
one, which a false Boolean factor safely removes, but the prescribed condition
still rejects that initializer. This is accepted owner-authorized conservatism,
not a claim that no possible legal program lost certification. No old fixture
flipped, no cast exemption was invented, and the remaining non-finite-future
qualification is unchanged.

### Final accounting snapshot

Harness `tool.execution_start` events confirm **42** controller fix-implementation
calls before G1, **29** validation/close-out calls through the measurement point,
and **25** fresh-review operations. The review's five parallel wrappers are not
included by that harness; its reported 30 invocations therefore reconciles.
Later record/integration calls are additional and measured in the final response.
The metadata accounting probe itself failed once on string-form arguments and
was corrected; that failed tool call is counted, not omitted.

| Session, at accounting snapshot | Model calls | Cumulative input | Peak input |
|---|---:|---:|---:|
| Controller, whole execution | 129 | 23,779,159 | **275,316** |
| Original SOUNDNESS | 16 | 1,094,134 | 104,355 |
| Original TESTS | 16 | 973,176 | 98,522 |
| Fresh fix SOUNDNESS | 8 | 324,263 | 53,579 |
| Total | 169 | **26,170,732** | — |

Execution is below ~175M at this snapshot. **Controller breaches are explicit:**
129 model calls exceeds the ~60-turn guideline, and peak 275,316 exceeds ~250k.
The controller crosses multiple committed stages and mandatory earlier stops,
but that does not erase the breaches. Fresh review is within its call/context
budgets. The Claude-only token-report command's lack of a transcript remains
documented above; these values come from Copilot harness telemetry, with cache
tokens counted once. Finalization usage is measured separately in the response.

The ledger remains untracked through integration. Only this named branch and
worktree are eligible for cleanup; evidence is copied before removal. No remote
push, JAX verifier, gradient run, binary32 guarded fixture or unrelated cleanup
is part of this close-out. Production passed G1 and the scoped review is clear,
so local integration is authorized.
