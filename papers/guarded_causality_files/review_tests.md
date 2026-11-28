# Task 4 — independent tests/evidence review

Review frozen at `a008ae51..ece3e12f`. Production/test reads use only the supplied
review snapshots; supporting evidence uses committed `ece3e12f` blobs. This lens
does not implement, redesign, or read the other reviewer's report.

## Oracle evidence

`gcCases` enumerates eight `{1,3}³` boxes, 64 read rows/biases, and 48 guard
rows/biases: 24,576 cases. Read coefficients range over own-context `{0,1}`,
output `{-1,0,1,2}`, reduction `{0,1}`, bias `{-2,-1,0,1}`; guard coefficients
range over context `{0,1}`, output `{-1,0,1}`, reduction `{-1,0}`, with the same
bias range.

`gcBruteSafe` independently evaluates affine addresses at every box point and
requires `slot <= t` only where the guard holds. The pins require 3,778 certified,
zero certified unsafe, 2,366 refused inside the decision class, and 569
brute-safe-but-refused inside that class. These are executable assertions in the
frozen tests, not counts recomputed during this review.

Unsatisfiable guards make the brute predicate vacuously true; the nonzero
certification count and accepting neighbours are therefore important additional
evidence. Separate universal pins exclude guard context coefficient zero and
read own-context coefficient one. The lambda-zero pins compare the unguarded
adapter with the existing extent-aware predicate, and the leaf-guard adapter with
the disjunction of that predicate and the certificate.

## Review limitations

No builds, tests, probes, Python/JAX execution, mutation runs, or implementation
changes are performed. Recorded successful builds and mutation outcomes must
not be described as independently rerun here.

## Findings and dispositions

- **Documentation count discrepancy:** the frozen test diff adds 39 `ScanTest`
  guards and 20 `NonlinCompileTest` guards, with no removed guards. Patch 0003
  contains **32**, comprising **9 oracle + 23 raw-plan/predicate/function guards**;
  patch 0004 adds seven combinator guards. The report-2 claim of nine plus 25
  is an overcount of two, not evidence that two tests are missing. The stated
  totals reconcile as 77 → 116 and 59 → 79.
- **Neighbour wording is too strong:** accepting neighbours exist, but not all
  differ in exactly one field. Mask removal and rank-zero masks must change
  both `mask` and `maskContextRank` to stay structurally valid. Report 2 already
  explains this accurately; the blanket raw-test introductory claim should not
  be repeated as a literal one-field guarantee. The data-mask source refusal
  likewise has a semantic nearest neighbour, not an otherwise identical
  one-field source program. These are documentation qualifications, not missing
  accepting evidence or implementation defects.
- **GC3/GC4 attribution:** their recorded kills are the new direct `or`/`and`
  combinator pins only. The affine-leaf oracle does not cover these combinators,
  and the manifest targets only `ScanTest`, not the source-value tests.

## Accepting/refusing neighbours and values

All added refusal categories have an accepting valid neighbour:
`ivOneLeT` neighbours constant-true, insufficient-bias, and unary Iverson reads;
the base `mhScan` neighbours the own-context, absent-mask and rank-zero-mask
refusals; `mhBlockTwoReaders 2` neighbours the unmasked second reader of slot 1.
Block-output and state-write escapes have paired `soleConsumerMask` function
pins as well as earlier checker-error pins. Leaf-width rejection has the
two-wide `mhMask` acceptance. `gc2Read` accepts `s <= t1` beside rejection of
`s <= t0 + t1` and an absent guard. The combinator pins include good/good,
good/bad in both orders, bad/bad, and the load-bearing strict-offset neighbour.
The deliberate `not` refusal has the semantically equivalent accepted `gcGood`
leaf, without pretending the parked normalization is implemented.

Source refusals d1/d3/d4a neighbour `gcKvHist`; d2 neighbours the accepted
`s < t or s = t` mask; d4b/d6 neighbour `gcLinHist`; d5 neighbours a guard on
both terms; `gcUnaryIverson` neighbours the bare max-plus read. Eight main
acceptances plus these three source neighbours use `diffEqB`, totaling eleven
value guards. Eight compile-error guards and one reference-NaN guard account
for the other nine source guards.

`diffEqB` conjunctively checks the compiled pipeline and reference output
against a supplied expected tensor: it is not merely reference-versus-plan
agreement. The independent Python artifact uses declarative history lists,
masked softmax and scalar loops, imports only `math`, and imports no Lean or
checker implementation. Its recorded report-3 outputs match all eleven frozen
Lean expected tensors, including the shared value for the equivalent d2 mask,
the d5 guarded-both sum and the bare DP neighbour. No Python was run here.

The unary witness is deliberately different: reference evaluation pins
`Float.isNaN` to `[false, true, true, true]`, while compilation must refuse the
guarded `sin` read. It is not an accepted NaN differential. Agreement of two
evaluators on NaN would not justify the Iverson certificate; the independent
declarative reading excludes unwritten cells, and the accepted bare neighbour
has finite `[1,2,3,4]`.

## Oracle non-vacuity qualification

The 3,778 certificates are entirely within the 6,144-case own-coefficient-zero /
guard-context-coefficient-one class: 3,778 + 2,366 = 6,144. They do not count
lambda-zero acceptances or the excluded coefficient classes. They can include
unsatisfiable guards; no separate satisfiable-certified count is pinned.
For example, directly substituting the enumerated singleton box, constant read
slot 1 and guard `t - 2 >= 0` yields a vacuous certificate. Conversely the
enumerated row `s`, guard `t - s >= 0`, bias zero and box `{0,1,2}³ has reachable
guard-true points and a certificate. These are static substitutions, not probes.
The real accepting raw/source programs provide further non-vacuous evidence.

`ecBoxPoints` enumerates with `List.range` and recursion; `ecSlotAt` computes a
plain affine fold. Neither calls the production bound or certificate. Thus the
soundness oracle is independent of `maxSlotOffset`, although the lambda-zero
parity assertion deliberately compares two related implementation doors and
must not be sold as an independent soundness proof. The 569 gap is documented
conservatism, not a failed soundness assertion or an instruction to add fixtures.

## All 12 kept mutation entries

Each exact replacement was checked against the frozen function or explicit
committed diff. The `expect` column is the committed manifest spelling.
“Recorded kill” below means the prototype report's observed failing guard,
not a mutation rerun or a current G3 result independently observed here.

| Entry | Mutation and intended killer | `expect` | Disposition |
|---|---|---|---|
| GC1 | Remove `row.getD ctxPos 0 == 0`; the soundness oracle detects newly certified future reads, with own-coefficient exclusion and raw own-context pins also failing. | `gcBruteSafe` | Recorded behavioral kill, not setup failure. |
| GC2 | Replace summed `bias + g.bias` by `bias`; oracle soundness/counts and the insufficient-bias Iverson refusal fail. | `gcBruteSafe` | Recorded behavioral kill; guard bias is load-bearing. |
| GC3 | Change the `.or` certificate from `&&` to `||`; the new mixed `gcGood`/`gcBad` refusal pin fails in both orders. | `gcBad` | Recorded combinator-pin kill **only**, not oracle coverage. |
| GC4 | Change the `.and` certificate from `||` to `&&`; the new mixed good/bad accepting pin fails. | `gcBad` | Recorded combinator-pin kill **only**, not oracle coverage. |
| GC6 | Replace `acc.modify (posOf.getD k 0)` by `acc.modify k`; local `[s,t]` is mistaken for iteration `[t,s]`, flipping mask acceptances including the reader neighbour. | `mhScan` | Recorded accepting-guard failure, not parse failure. |
| GC7 | Remove `mask.affineWidths.any (· != outRank + ctxRank)`; the three-wide `maskGuardOnTerm` refusal becomes `some`. | `maskGuardOnTerm` | Recorded function-pin kill; earlier raw mask-width checks are not the killer. |
| GC8 | Replace `if f.unary.isSome` by `if false`; the guarded inline `.log` raw read incorrectly accepts. | `UnaryOp.log` | Recorded typed-causality refusal pin fails; the independent source `sin`/NaN witness explains the policy, but is not this manifest target's killer. |
| GC9 | Replace singleton `[.axiswise ax]` by `.axiswise ax :: _`; `mhBlockTwoReaders 1` incorrectly accepts the escaping preactivation. | `mhBlockTwoReaders` | Recorded second-reader behavioral kill. |
| GC10 | Replace `if blk.outputs.contains slot || writes.any (·.outputSlot == slot) then none else` by the writes-only clause. The `soleConsumerMask` pin uses `outputs := #[2,1]`, empty writes and slot 1, so it now returns `some`. | `outputs` | Recorded function-pin kill. Weak string accepted with the qualification below. |
| GC11 | Replace the same disjunction by the outputs-only clause. The function pin writes from slot 1 while block outputs are only slot 2, so it now returns `some`. | `soleConsumerMask` | Recorded function-pin kill; the earlier `writeSourceNotBlockOutput` raw error is not its killer. |
| GC12 | Replace the axiswise `stepMaskOf.push (lowered.map ...)` by `stepMaskOf.push none`; Phase 5 wrongly refuses the accepted mask-history source. | `diffEqB gcKvHist` | Recorded acceptance/differential failure, with the kv-family guards failing. |
| GC13 | Pass `{ t with factors := #[] }` to Phase 5 `termCausalityGuards`; compilation loses the own-term Iverson guard. | `diffEqB gcLinHist` | Recorded acceptance/differential failure, also affecting guarded-both and DP neighbours. |

All replacements are syntactically plausible local Lean changes, and the
committed report identifies intended failing guards and states that each
expected string was observed. Its separate missing-output-directory attempt
and earlier prototype parsing mistakes are not counted as these kills.
No raw mutated build logs are present in the frozen evidence reviewed here,
so accidental diagnostics cannot be independently ruled out beyond that
recorded evidence and the direct static connection to each pin.

GC10's `outputs` is not a unique diagnostic. Nevertheless, its exact mutated
clause, isolated function pin, accepting twin and recorded failing expression
suffice to attribute this recorded kill. A generic string alone would not.
No stronger specific diagnostic was observed in this review; the manifest is
left unchanged and no hypothetical replacement string is recommended.

GC5 remains dropped, with labels unrenumbered. The positive-other-context
predicate refusal does not kill it because the existing box bound already
rejects that case. Negative-other-context refusal and a two-axis raw donor
remain the fixed owner's parked decisions, not missing work for this lens.

## Closure and accounting

No implementation/test defect requiring a fix was found by this lens. The
two concrete documentation qualifications above should be carried into the
controller's dispositions; they do not invalidate the added guard counts.
Baseline and snapshot counts were independently recounted as 77/116 and
59/79, and the frozen added-guard diff confirms +39/+20.

The explicit production diff preserves the lambda-zero and strict profile
helper definitions. `compiledEqB` reaches scheduling, `prepareEvalPlan` and
`runPreparedDense`; every compile/run/missing-output failure returns false.
Thus accepting value pins cannot pass on parser/compiler failure or on a
reference-only successful result.

The supplied current G1 success at 8,846 jobs and byte-identical fidelity to
verified tip `ab9db451` are accepted existing gate evidence, not rerun here.
The committed prototype report also records a green 8,846-job gate. The frozen
slice record still says final G1/G2/G3 dispositions are pending; this review
does not invent current G2/G3 results. Python/JAX, binary32 numerical fixtures,
gradients, multi-mask recurrence fixtures and additional coverage remain outside
scope. Earlier broader scope-document suggestions do not override the newer
fixed Lean-only plan.

Transcript accounting, including the final report-window verification:
**48 underlying tool calls + 9 parallel wrappers = 57 total invocations**.
This exceeds the approximate 40-call aim (by eight underlying calls, or 17
including wrappers), but not the approximately 60-call hard ceiling. Two
oversized outputs and one beyond-EOF read are included, not silently omitted;
oversized output files were not opened, and narrower reads recovered the
needed evidence. Only this report was written, incrementally with `apply_patch`.

Exact model-token/cumulative-input usage and measured context peak are not
available in this dispatch. The token-report script was not run because this
lens forbids execution/probes. Context peak is estimated below 60k, not a
measured figure; no 250k peak breach is observed. The controller must supply
measured execution-wide usage if available.
