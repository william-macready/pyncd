# Guarded causality: Lean slice record (2026-11-28)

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
bare reads. A unary can map the unwritten initializer to a non-absorbed value:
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
Final G1/G2/G3 results and review dispositions are pending.

The values come from `diffEqB`: reference AND compiled-plan approximate equality
against literals independently computed by [expected_guarded.py](guarded_causality_files/expected_guarded.py).
The accepted families are `gcKvHist`, `gcWhereLt`, `gcWhereEq`, `gcWindowMask`,
`gcUnaryMask`, `gcLinHist`, `gcDpPrefix` and `gcDpSegment`, with accepted d2/d5
and unary-refusal neighbours. Refusals retain their typed source locators.

## Parked: owner and one-line cost

| Item | Owner / cost |
|---|---|
| JAX Iverson lift, history fixtures, min-plus JAX and einsum/candidate boundaries | next slice; its own plan after this one lands |
| GC5, negative other-context coefficient, no two-axis raw pin | keep dropped; ~0 dispatch to pin conservative refusal, ~0.5 to relax; raw pin ~1 dispatch |
| `not`-over-`rel` and the `s = 0` sink leaf | later, ~0.5 dispatch plus oracle rows |
| 569-case completeness gap | no action unless a program needs it |
| `log`/`recip` under a mask fails loudly on excluded cells | runtime change to skip evaluation, ~1 dispatch |
| Finer unary Iverson rule (`exp` can be harmless) | later, ~0.5 dispatch plus per-carrier table |
| Stale `BlockStep.sourceSlots` and `stateReadCausalIn` docstrings | later, ~0 dispatch plus rebuild cost; not edited |
| Stale DSL `AGENTS.md` sentence | next JAX slice |
| Redundant `ctxRank == 0` clause | keep as documentation; equivalent mutant |
| Remaining silently-ignored case/class cells | Task 4 soundness lens will adjudicate each, with reasons and costs |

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
First correction/stop: 10 underlying calls plus 2 parallel wrappers.
These are transcript counts, not independently harness-measured counts.
Task 4 will append the final accounting and available cumulative-token measurements.
