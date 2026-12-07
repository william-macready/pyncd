# p3a notes: mutation manifests + driver direction assertion (uncommitted)

## Impact selector (`mutation-impact.py --repo WT --since 5b10f9a8^`)
SUMMARY lean 79/870 python 123/123 unknown 0 unmatched 1. UNMATCHED: leanncd/experiments/jax_bridge/run-evalplan-scatter.sh.
The selector is file-level: it lists 12 Lean and 14 Python manifests. Entries the slice REALLY changed (by running):
- jax_scatter_mutations_post.json JS-T1-01..05 and min_plus G-b/G-d (EvalPlanCodegen-line expects, see below), JS-T1-06 and G-d (`old` text).
- jax_scatter_mutations_python.json JS-T2-01/02/03/04/06 (`old`), JS-T6-03/04 (expect).

## Existing entries changed
Lean
- G-d (min_plus): old `jaxAssignSupported ... checked.plan.compute\n` -> `... checked.plan.compute false false profile\n`; new `... (profile := .maxPlus)` -> `... false false .maxPlus`. Expect (observed): ExecutableTest 1686,1737,1739,1747,1773 + EvalPlanCodegen:3067 (the L2 pin; the old EvalPlanCodegen expects 2584/2596/2613 are obsolete: the render path no longer depends on the default profile).
- G-b (min_plus): old expects incl. EvalPlanCodegen 2584/2596/2613 + `MAX-T1-DEFAULT`/`MIN-T1-DEFAULT` strings: obsolete for the same reason; now the observed first ten ExecutableTest lines only (Lean prints at most ten errors per build).
- JS-T1-06: old `...checked.plan.compute\n` -> `...checked.plan.compute false false profile\n` (new `pure ()` unchanged); expect unchanged (observed PASS).
- JS-T1-01..04: expects were ALREADY stale at base (EvalPlanCodegen lines 2470-2515 vs real 2550+): replaced by observed lines (01: 2553,2558,2603; 02: 2553,2558,2577,2603; 03: 2575; 04: 2558,2603).
- JS-T1-05: SURVIVED after task 1 (observed: build green). Reason: once the gate admits tropical scatter, the end-to-end tropical render guard renders with or without the gate. Fixed with ONE pin (`unaryScatterRaw` + #guard at EvalPlanCodegen.lean end: a unary-read scatter must fail to render with `.unaryFactor 0 0 0`); expect now EvalPlanCodegen:3082.
- Mechanical line remap (git hunks base->3f85b0bc) of `ExecutableTest.lean:N` / `EvalPlanCodegen.lean:N` expects in f32_jax (18), min_plus (27), boolean_reach (5), jax_nonlin (10), jax_scan (8), jax_scatter (5). Verified right by running for G-a, G-c, JS-T1-06 (ExecutableTest lines). NOT re-run: f32_jax, boolean_reach, jax_nonlin, jax_scan, the other min_plus entries. EvalPlanCodegen-line expects were already stale at base in the entries I ran, so treat the remapped EvalPlanCodegen lines in the not-run manifests as UNVERIFIED.
- Pre-existing, not touched: jax_nonlin JN-T1-02/JN-T1-08 old-strings occur 0 times at base AND HEAD; python BR-T3-iverson_admitted_in_maxplus-{32,64}, MAX-P-first_state_init-{32,64}, MAX-P-zero_init-{32,64} old-strings occur 0 times at base.
Python (jax_scatter_mutations_python.json, all 16 PASS under --control end, 146 s)
- JS-T2-01/03/04: old now `reduce_op(acc[c], source[k])` form; JS-T2-02/06: old `jnp.full((_prod(list(dest_shape)),), reduce_id, dtype=dtype)`; JS-T2-02 relabelled (ones seed; P1 covers tropical).
- JS-T6-03 expect -> `raise ValueError(f"scatter_mode='fast' is real-only; ...` (default-fast dies on the first tropical fixture); JS-T6-04 expect -> bits differ, trop_boolSrc_max eager Out (+32). The scatter-add-count assertion is now shadowed for these two (earlier tropical fixtures die first): candidate gap.

## New mutants
Lean `papers/tropical_scatter_mutations.json` (no `_post`: the code exists at the base). L1 killed EvalPlanCodegen 2588,2603,2623; L2 SURVIVED first run, then killed by the new pin at EvalPlanCodegen:3067; L3 ExecutableTest:1767; L4 ExecutableTest 1733-1736,1742-1744,1747,1760,1773.
Python `papers/tropical_scatter_mutations_python.json`: P1 (seed 0) first killed trop_boolSrc_max; P2 (add) trop_boolSrc_max; P3 (fast refusal dropped) "fast mode ran a tropical scatter" trop_boolSrc_max; P4 killed ONLY by the message check (`not boolean`): the mutant falls into `_check_factors`, whose ValueError ("boolean read requires explicit tag read...") is raised because the driver's hand-built plan keeps tropical read metadata; a well-formed Boolean scatter plan would NOT be refused without line 366-367: weak kill, candidate gap; P5 (non-real -> _ordered_max) killed by trop_boolSrc_min only (max and real untouched); P6 (scatter source zeros -> -0.0) killed by trop_zeroCollide_max.
P7 (withDir rewrites only `.scatter`): not expressible in either runner (the Python runner does not regenerate the Lean fixtures; the Lean runner only builds Lake targets). Observed once by hand: `AssertionError: trop_boolSrc_min: node algebras ['max_plus'], expected every node min_plus` (full run-evalplan-scatter.sh, exit 1). Not in a manifest.
Driver assertion in `run_fixture`: every node's algebra == max_plus for `trop_*_max*`, min_plus for `trop_*_min*`, real (absent key) for everything else (observed: realBoolSrc has no `algebra` key).

## Sibling case x class (read from the code, not run)
`checkJaxScatterSupport` (profile) vs `checkJaxAssignSupport` / `checkJaxScanSupport` / `jaxAssignSupported`: R = required/admitted, F = forbidden/refused, S = SILENTLY IGNORED.
| case | scatter gate | assign gate | scan gate |
|---|---|---|---|
| real | R | R | R |
| max / min | profile.admitsTropical | same | same (+ stateInit by profile) |
| boolean-source | tropical or boolean or (admitsBoolean and real alg) | same | same |
| boolean-destination | F (closing check, every profile) | admitted only by `.booleanReach` with boolean algebra | same as assign |
| contextful | F (allowContext false) | F | R (allowContext true) |
| unary | F (allowUnary false) | F unless allowUnary (affineReference passes true) | R |
| Iverson factor | S in `jaxAssignSupported` (`pure ()`, "existing located rejection owns it"): relies on checkAssign/checkScatter | same | same |
Python `_run_scatter_node` vs `_run_node`/`_exec_node`/fast path: real R both; max/min R in ordered, F in fast; boolean algebra F in scatter (message-pinned only); unary: handled inside `_run_term` for any node (scatter included), no separate refusal; contextful: `_exec_node` demands a slicer for `context_pos` on assign nodes, a scatter node carrying `context_pos` is S (never read; scatter calls `_run_node` without slicer/shift); empty source box: early return after the seed, algebra-aware; `_check_factors` runs for scatter via `_run_node`.
SILENTLY-IGNORED candidates: (1) Iverson factor in a scatter compute half (gate `pure ()`; runtime handles it); (2) `context_pos` on a scatter node (runtime ignores); (3) Boolean-algebra scatter with a REAL destination and Boolean source: gate admits under `.booleanReach` (dest real, algebra boolean, source bool), `checkScatter` may refuse it but I did not observe, the runtime refuses it with a ValueError at run time; (4) fast-mode scatter-add count assertion shadowed in JS-T6-03/04; (5) `requireJaxScatterSupport` hard-codes `.booleanReach`: a profile-per-caller choice not exposed.

## Blob hashes
(filled after commit)
leanncd/experiments/jax_bridge/EvalPlanCodegen.lean c9e5a09ed9e17f8f71b6d04e442bc94f3a701995
leanncd/experiments/jax_bridge/evalplan_scatter_smoke.py 9cb1f741270d83cc89b8f8508d6e22891697f621
papers/tropical_scatter_mutations.json b59f26f334940dcf8f9b45c546d9f7a716e28640
papers/tropical_scatter_mutations_python.json 55ba8c47add73182fd2f6aecca4ee46a95cccf18
papers/min_plus_jax_mutations_post.json ff4661d2d81b81c41b4dcf8e57f1b1adaa01479f
papers/semantics/jax_scatter_mutations_post.json b8bf76008f61410cce682a95ecae3debf4a94272
papers/semantics/jax_scatter_mutations_python.json 3beedc78dc2b200dcd80ef758ff6550121671a74
