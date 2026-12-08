# Boolean-destination scatter, Slice B1: the Lean compile path

Status: landed (local main 2cac4d99). B2 (JAX) is `papers/boolean_dest_jax_record.md`.

## Goal and result

A scatter into a `predicate` destination used to be refused at capability preflight
(`CapabilityError.predicateScatterDest`) because the checked plan's Boolean algebra had not been compared with the
reference. It has now been compared, agrees, and the refusal and its constructor are gone.

## Verification of the checked path (observed)

The refusal was bypassed in a scratch copy and a scatter-into-predicate corpus was run through the reference, the
binary64 plan and the binary32 plan. All three agree on every program listed below (the corpus is hand-picked, not exhaustive):

| Program | Result (cells) |
|---|---|
| Boolean source, collision over a contracted axis `j` | `[1,0,0,0,1,0]` (a real sum would give `2` in cell 0) |
| real source `[0.25, -2, NaN]` | cells 0, 2, 4 true: `stored != 0`, NaN true (the plain-assign coercion, now also on scatter) |
| real source `[-2, 0, 0]` | only cell 0 true (a clamp would read `-2` as false) |
| diagonal `Out[i, i]`, Boolean source | identity, off-diagonal `0` |
| `E[i,j] · X[j]` | AND inside a term, OR across the collision |
| two terms | OR across terms |
| real source, collision over `j` | cell true iff any contributing read is nonzero |
| real `E[i] · D[i]` | identical in all three |
| `exp(E[i])`, `sqrt(E[i])`, `E[i] / D[i]` | REFUSED by the source compiler (`predicateNonBoolean`), added after B1 (see Parked 1) |
| scan-local predicate scatter (`scanConstPred`) | row `j = 2` true, others `0`, all three agree |

Not a divergence: a tropical aggregation (`maxreduce`/`minreduce`) into a predicate destination is rejected by the source
compiler (`CompileError.predicateAgg`) for reference and plans alike, so the reference's tropical `combineFor` arm never
meets the checked Boolean algebra on a predicate destination. Pinned in `BoolDestScatterTest`.

Probe artifact, not a defect: a schedule whose tensors are all `predicate`s derives binary64 storage and cannot run in the
binary32 plan (`storageKindMismatch`); the f32 fixtures carry one unrelated `f32` statement.

## What changed

1. `Compile.lean`: the predicate-destination check is gone from `capabilityPreflight`; its docstring and the `algebraForDest`
   note were rewritten. `Error.lean`: `CapabilityError.predicateScatterDest` deleted (no producer left; precedent
   `scatterFillNotIdentity`, S3b T7).
2. Pins flipped to acceptance: `CompileTest` (scan-body and the two top-level shapes), `ScatterSurfaceTest`
   (`scanConstPred`: compile, reference and both plans run, cells agree), `DifferentialTest` (dead category arm removed).
   Stale prose fixed in `ScanTest`, `BoolCastTest`, `ExecutableTest`, `Executable.lean`.
3. New `test/Eval/Plan/BoolDestScatterTest.lean`, registered in the `Tests` globs. It reuses `BoolCastTest.agree`/`assertAgree`
   (reference, binary64 plan, binary32 plan against one value); six fixtures plus the `predicateAgg` pin.
4. Mutants `papers/boolean_dest_scatter_mutations.json`: BD1 (refusal reinstated; killed by `CompileTest`, `ScatterSurfaceTest`
   and `BoolDestScatterTest`), BD2 (scatter compute half takes the real algebra for a predicate destination; killed by
   `BoolDestScatterTest`), BD3 (no real-to-bool cast on the scatter compute half; killed by the "real source reads stored != 0"
   fixture). BD2's first form (`algebraForAgg rhs.agg`) was killed by the existing `BoolCastTest` instead, because it is the
   wrong precision for f32 plans; it was narrowed to change only the Boolean-destination case so the new fixtures are what kill it.

## State of the JAX side (unchanged by B1)

A compiled Boolean-destination scatter now reaches `checkJaxScatterSupport`, where the closing destination-dtype check refuses
it as `destinationDType` under every profile; the Python runtime still refuses a Boolean-algebra scatter. Both came off in B2
(`papers/boolean_dest_jax_record.md`).

## Parked (Rule 14; B2 does not need them)

1. RESOLVED after B1 (2026-12-07, owner decision: raise an informative error). A Boolean destination written through a
   unary function or a division held that value, not a clamped truth value (`exp(-1)` stayed `0.3679`), identically in
   the reference and both plans. `checkPredicateOutput` now refuses any `exp/log/sin/cos/sqrt` or `/` factor in a
   predicate-destination statement with `CompileError.predicateNonBoolean dest factor`, for plain assigns, scatters and
   scan bodies alike. The rule is syntactic (`sqrt` of a 0/1 source would have stayed Boolean and is refused too). Still
   parked: a predicate INPUT that holds non-0/1 values is not validated at run time.
2. Unverified shapes: multi-writer collection into one predicate destination (the reference refuses
   `multiWriterScatter` on the probe program, so there is nothing to compare yet). A predicate scatter inside a scan body
   (strided and pinned-constant, with collisions) was verified afterwards, in B2's review: `ScatterSurfaceTest`.
3. No numeric constant factor exists in the DSL, so a constant in a Boolean-destination scatter cannot be written.
