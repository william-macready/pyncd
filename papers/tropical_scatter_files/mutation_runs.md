# Mutation manifest runs at the prototype tip (--control end, controller-run)

Observed on the prototype branch with the three code commits and the manifests applied (before the docs commit; docs do not
affect any manifest). `jax_nonlin_mutations_post.json` is unrunnable: its `--check` fails at the base too (two `old` strings
match 0 times). In `f32_jax`, `jax_boolean_reach` and `jax_scan` the FAIL rows are legacy entries whose `EvalPlanCodegen`
locators were already stale at the base (observed 79 to 240 lines off); they were restored to their base text in the manifests.
The Python manifest runs were first run by the task-3 implementer and then RE-RUN by the controller at the rebased tip
(base `0d95710c`): `tropical_scatter_mutations_python.json` 6/6 in 104 s, `jax_scatter_mutations_python.json` 16/16 in 146 s, tree clean.

Controller-observed wall times of the Lean runs below (full manifests, `--control end`): tropical_scatter 71 s, jax_scatter_post 86 s,
min_plus_post 432 s, f32_jax 213 s, jax_boolean_reach 140 s, jax_scan 172 s. The scatter runner `run-evalplan-scatter.sh` took 85 s warm.

## tropical_scatter_mutations.json

| Mutation | Cycle (broke, then restored build green) | File byte-identical | Expected failure seen | Result |
|---|---|---|---|---|
| L1 (the render path's scatter gate runs under .realOnly: tropical scatter refused again, in both directions) | deferred (control at end: yes) | yes | yes | PASS |
| L2 (the render path's scatter gate runs under .maxPlus, not .booleanReach: a real destination reading a Boolean source is refused) | deferred (control at end: yes) | yes | yes | PASS |
| L3 (closing destination-dtype check of checkJaxScatterSupport deleted: a hand-built Boolean destination passes under .booleanReach) | deferred (control at end: yes) | yes | yes | PASS |
| L4 (checkJaxScatterSupport ignores its profile: the compute half is always graded under .realOnly) | deferred (control at end: yes) | yes | yes | PASS |

Control build at end: PASS (1/1 exit 0).

4/4 cycles passed.

## jax_scatter_mutations_post.json

| Mutation | Cycle (broke, then restored build green) | File byte-identical | Expected failure seen | Result |
|---|---|---|---|---|
| JS-T1-01 (placement table off by one) | deferred (control at end: yes) | yes | yes | PASS |
| JS-T1-02 (placement table in reversed source order) | deferred (control at end: yes) | yes | yes | PASS |
| JS-T1-03 (out-of-range placement backstop dropped) | deferred (control at end: yes) | yes | yes | PASS |
| JS-T1-04 (affineReference refuses scatter again) | deferred (control at end: yes) | yes | yes | PASS |
| JS-T1-05 (scatter support gate not applied) | deferred (control at end: yes) | yes | yes | PASS |
| JS-T1-06 (checkJaxScatterSupport skips the compute-half policy) | deferred (control at end: yes) | yes | yes | PASS |

Control build at end: PASS (1/1 exit 0).

6/6 cycles passed.

## min_plus_jax_mutations_post.json

| Mutation | Cycle (broke, then restored build green) | File byte-identical | Expected failure seen | Result |
|---|---|---|---|---|
| E-a (TropicalDir.algebra: the min float32 arm returns the f64 algebra) | deferred (control at end: yes) | yes | yes | PASS |
| E-b (TropicalDir.initValue: min starts at -inf) | deferred (control at end: yes) | yes | yes | PASS |
| E-c (tropicalAlgebraTag: min renders the max-plus tag) | deferred (control at end: yes) | yes | yes | PASS |
| E-d (tropicalSemantics: min renders the max-plus semantics) | deferred (control at end: yes) | yes | yes | PASS |
| E-e (stateInitMarker: a posInf state renders as zero) | deferred (control at end: yes) | yes | yes | PASS |
| E-f (TropicalDir.ofAlgebra? searches only the max direction) | deferred (control at end: yes) | yes | yes | PASS |
| E-g (TropicalDir.all drops min) | deferred (control at end: yes) | yes | yes | PASS |
| G-a (boolSourceOk loses the tropical flag) | deferred (control at end: yes) | yes | yes | PASS |
| G-b (the default realOnly profile admits tropical) | deferred (control at end: yes) | yes | yes | PASS |
| G-c (admitsStateInit stops admitting posInf) | deferred (control at end: yes) | yes | yes | PASS |
| E-h (tropicalAlgebraTag: max renders the min-plus tag) | deferred (control at end: yes) | yes | yes | PASS |
| E-i (tropicalSemantics: max renders the min-plus semantics) | deferred (control at end: yes) | yes | yes | PASS |
| H-a (termCausalityGuards: Iverson admission is max-only, direction-blind) | deferred (control at end: yes) | yes | yes | PASS |
| H-b (termCausalityGuards: a real-written history no longer certifies a tropical reader) | deferred (control at end: yes) | yes | yes | PASS |
| G-d (scatter compute half is graded under the tropical-admitting profile) | deferred (control at end: yes) | yes | yes | PASS |
| H-c (termCausalityGuards: an opposite-infinity history certifies any reader) | deferred (control at end: yes) | yes | yes | PASS |
| H-d (checkSortCasts: only a max-plus statement rejects a tropical cast of another direction) | deferred (control at end: yes) | yes | yes | PASS |

Control build at end: PASS (1/1 exit 0).

17/17 cycles passed.

## f32_jax_mutations_post.json

| Mutation | Cycle (broke, then restored build green) | File byte-identical | Expected failure seen | Result |
|---|---|---|---|---|
| J1 (einsumStorageAdmitted admits float32) | deferred (control at end: yes) | yes | yes | PASS |
| J2 (jaxRealCarrier float32 arm reverted to binary64) | deferred (control at end: yes) | yes | yes | PASS |
| J3 (destination dtype check widened to admit bool) | deferred (control at end: yes) | yes | yes | PASS |
| J4 (algebra check widened to any binary32 algebra) | deferred (control at end: yes) | yes | yes | PASS |
| J5 (unary check skipped for float32 evidence) | deferred (control at end: yes) | yes | yes | PASS |
| J6 (affine kernel label hardcoded to orderedReference64) | deferred (control at end: yes) | yes | yes | PASS |
| J7 (aggregation not keyed off storage kind) | deferred (control at end: yes) | yes | yes | PASS |
| J8 (einsumOnly mode admits every storage kind) | deferred (control at end: yes) | yes | NO | FAIL |
| J9 (lowerAssign standalone storage gate deleted) | deferred (control at end: yes) | yes | NO | FAIL |
| J10 (loweringToEinsumCandidate storage gate deleted) | deferred (control at end: yes) | yes | NO | FAIL |
| J11 (affineReference refuses float32) | deferred (control at end: yes) | yes | NO | FAIL |
| J12 (lowerCheckPlanToCandidate aggregates under binary64) | deferred (control at end: yes) | yes | NO | FAIL |
| J13 (bool source admitted under float32 evidence) | deferred (control at end: yes) | yes | NO | FAIL |
| J14 (context check skipped for float32 evidence) | deferred (control at end: yes) | yes | NO | FAIL |
| J15 (requireNoIverson: the einsum-candidate Iverson rejection dropped) | deferred (control at end: yes) | yes | yes | PASS |

Control build at end: PASS (1/1 exit 0).

8/15 cycles passed.

## jax_boolean_reach_mutations_post.json

| Mutation | Cycle (broke, then restored build green) | File byte-identical | Expected failure seen | Result |
|---|---|---|---|---|
| BR-T1-REAL-SRC-IN-BOOLEAN | deferred (control at end: yes) | yes | yes | PASS |
| BR-T1-BOOL-SRC-LEAKS-REALONLY | deferred (control at end: yes) | yes | yes | PASS |
| BR-T1-MAXPLUS-ADMITS-BOOLEAN | deferred (control at end: yes) | yes | yes | PASS |
| BR-T2-INCLUDE-ORDER | deferred (control at end: yes) | yes | NO | FAIL |
| BR-T2-NO-CONTEXT-COORDS | deferred (control at end: yes) | yes | yes | PASS |
| BR-T2-ERROR-AS-INCLUDED | deferred (control at end: yes) | yes | NO | FAIL |
| BR-T2-NO-BOOLEAN-NODE-META | deferred (control at end: yes) | yes | yes | PASS |
| BR-T2-NO-BOOLEAN-READ-TAG | deferred (control at end: yes) | yes | NO | FAIL |
| BR-T2-IVERSON-ADMITTED-EVERYWHERE | deferred (control at end: yes) | yes | yes | PASS |

Control build at end: PASS (1/1 exit 0).

6/9 cycles passed.

## jax_scan_mutations_post.json

| Mutation | Cycle (broke, then restored build green) | File byte-identical | Expected failure seen | Result |
|---|---|---|---|---|
| JS-L-g1 (scan gate: the initValue check replaced by true) | deferred (control at end: yes) | yes | yes | PASS |
| JS-L-g2 (scan gate: the jaxScanSingleAxis check replaced by true) | deferred (control at end: yes) | yes | yes | PASS |
| JS-L-g3 (scan gate: the assign arm replaced by pure ()) | deferred (control at end: yes) | yes | yes | PASS |
| JS-L-g4 (scan gate: allowUnary true -> false) | deferred (control at end: yes) | yes | yes | PASS |
| JS-L-g5 (scan gate: allowContext true -> false) | deferred (control at end: yes) | yes | yes | PASS |
| JS-L-e1 (step write contexts shifted by -1: the +1 of the write bias is dropped, writes land on row r) | deferred (control at end: yes) | yes | yes | PASS |
| JS-L-e2 (buildScanWriteIndex returns the table step-minor instead of step-major) | deferred (control at end: yes) | yes | yes | PASS |
| JS-L-e3 (step-block context_pos check #[0] -> #[1]) | deferred (control at end: yes) | yes | NO | FAIL |
| JS-L-e4 (renderScanNode: the scan gate call dropped) | deferred (control at end: yes) | yes | yes | PASS |
| JS-L-e5 (buildScanWriteIndex: the out-of-range backstop dropped) | deferred (control at end: yes) | yes | NO | FAIL |
| JS-L-c1 (buildScanWriteIndex: the scanWriteCollision test replaced by if false) | deferred (control at end: yes) | yes | NO | FAIL |

Control build at end: PASS (1/1 exit 0).

8/11 cycles passed.
