# Boolean-destination scatter, Slice B2: JAX

Status: landed on the `worktree-boolean-dest-b2` branch. B1 (the Lean compile path) is `papers/boolean_dest_scatter_record.md`.

## Goal and result

A compiled scatter into a `predicate` destination now renders and runs on JAX, bit-identical to the Lean reference worker in
binary64 and binary32, eagerly and under `jax.jit`.

## What changed

1. `Executable.lean`: the closing destination-dtype check of `checkJaxScatterSupport` is gone. The shared policy
   (`jaxAssignSupported`) already decides the destination: the graph's real carrier under every profile, or a Boolean destination
   under a Boolean-capable profile with `admittedAlgebraBool`. So `.booleanReach` admits a Boolean destination reading Boolean
   sources, `.realOnly`/`.maxPlus` refuse it as `destinationDType`, and a real source into it is still `sourceDType` (a
   `realToBool` read has no JAX form, for assignments too). `requireJaxScatterSupport` is unchanged.
2. `evalplan_affine_runtime.py`: `_run_scatter_node` no longer refuses `"algebra": "boolean"`. `_algebra` already returned the
   Boolean pair for assignments (`_ordered_min` product from `1`, `_ordered_max` reduce from `0`), and the scatter fold and
   seed already use that pair, so no new fold code exists. Fast mode still refuses any non-real algebra.
3. `EvalPlanScatterSmoke.lean`: `boolDestCases` (collide, diag, andOr, twoTerms: the Boolean-source programs of
   `BoolDestScatterTest`) appended to `tropCorpus`, so both precisions emit them. Each carries `Z[m] := W[m]`, which makes the
   schedule binary32 (an all-predicate schedule is binary64).
4. `evalplan_scatter_smoke.py`: the algebra pin checks the scatter nodes of a `boolDest_*` fixture are Boolean (a fixture that
   silently stayed real-sum would agree with Lean on collision-free input), value pins for `boolDest_collide`, `boolDest_andOr` and `boolDest_twoTerms`, and the old
   hand-built "Boolean destination refused" block became "4 Boolean-destination fixtures refused under fast mode".
5. `ExecutableTest.lean`: the Boolean-destination guard was rewritten in place (same line count, so every manifest locator
   stays valid) to refuse under `.realOnly`/`.maxPlus` only; the `.booleanReach` acceptance pin is appended at the end of the file.

## Verification (observed)

| Check | Result |
|---|---|
| `run-evalplan-scatter.sh` | 23 float64 and 18 float32 fixtures bit-identical to Lean (eager + jit) |
| Boolean-destination pins | `boolDest_collide` and `boolDest_twoTerms` read `[1,0,0,0,1,0]`, `boolDest_andOr` reads `[1,0,1,0,1,0]`, in both precisions |
| fast mode | 12 non-real fixtures (4 Boolean-destination) refused as real-only |
| Lean mutant BJ1 (closing check back) | killed at the appended `ExecutableTest` guard |
| Python mutants BP1-BP5 | all killed, by `boolDest_collide` bits (BP2, BP4, BP5), the fast-mode loop (BP3) and the raise (BP1); BP5 also dies on `boolDest_andOr` alone (checked per fixture, both precisions) |
| Slice A manifests | L1, L2, L4 pass (3/3); P1-P3, P5, P6 pass (5/5); the older JS-T manifest passes |

Retired: slice A's L3 (closing check deleted) and P4 (runtime Boolean refusal dropped) mutated code that no longer exists; BJ1
and BP1 are their B2 counterparts, pointing the other way.

## Parked (Rule 14)

1. A REAL source into a Boolean destination (`realToBool`) has no JAX form, for scatter and assignment alike.
2. (Resolved: unary and division factors into a predicate destination are now a compile error, `predicateNonBoolean`.)
3. The stale `renderScatterNode` docstring in `EvalPlanCodegen.lean` (zero seed / addition): fixing it shifts the line locators
   of manifests that pin that file (tropical L1/L2 and others), so it needs a targeted rebuild and manifest reruns.
4. Multi-writer collection into one predicate destination is still unverified (the reference refuses `multiWriterScatter`).
   Boolean-destination scatter INSIDE a scan body is now verified (strided and pinned-constant shapes, with collisions) and
   pinned in `ScatterSurfaceTest`; JAX scan bodies do not render scatters, so there is no JAX fixture for it.
5. (Resolved 2026-12-07.) `boolDest_andOr` now folds two true writes into one cell, so it kills a silently real-summing Boolean
   scatter (BP5) independently of `boolDest_collide`, binary64 and binary32; checked by running BP5 per fixture. `diag` cannot
   collide, and `twoTerms` ORs inside the compute half, so neither exercises the scatter fold; the driver's scatter-node
   algebra pin remains a further guard.
6. (Resolved with item 2 for unary and division factors only: the `exp`/division fixtures in `BoolDestScatterTest` became
   rejection pins. A predicate INPUT holding non-0/1 values is still not validated; see `boolean_dest_scatter_record.md`
   Parked 1.)
