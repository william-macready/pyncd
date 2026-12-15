# A0 probe report: scanprobes (P-1, P-3, P-4, P-6, P-7)

> Provenance: reviewer-agent report, A0 of `../refactor_program.md`, run at main `2c890f1f`+. Probe sources are kept as `probes/*.lean.txt` in this directory; to re-run, copy one to `leanncd/probes/<name>.lean` and use `bash scripts/lean-file.sh $PWD probes/<name>.lean`. Paths below that say `probes/<file>.lean` refer to those copies.

Run with `bash LEANNCD/scripts/lean-file.sh LEANNCD probes/<file>.lean`. No production, test/, lakefile or script edits.
Raw outputs: /private/tmp/claude-501/s/665841589262/scratchpad/p{1,3,4,6,7}_out.txt

| probe | outcome | one-line evidence |
|---|---|---|
| P-1 (04 F8) | Mechanism CONFIRMED; no divergence in the corpus; checker never admitted an order-dependent program | Over 47 corpus fixtures (4 multi-axis), all admitted: plan == reference bit for bit, snapshot == in-place, axis order makes no difference. Constructed non-causal programs: the reference accepts them and their results depend on snapshot (C2, C3) or iteration order (C4, C6). The plan refuses every one with `stateReadNotCausal`. |
| P-3 (01 F15) | CONFIRMED | `Z[o, 2*t - t + 1]` elaborates to `.affine 1 [(2,t),(-1,t)]` and passes `compileToScheduled`. State read: the plan refuses it (`stateReadNotCausal`); the reference accepts and computes. External read `U[o, 2*t - t + 1]`: the front end, the plan and the reference all accept it and read ahead (Z=[1,3,6,10]). The shift-form twin is refused as `causalityViolation`. |
| P-4 (01 F2) | CONFIRMED (coupling); consequence limited to the diagnostic | After `assignUIDs`, two orphan bases share placeholder UID 4. `finalizeScans` builds ONE node `scan Z axes=[] base=[Z, W]`. Both backends refuse it, naming only Z: `noAdvancingAxis "Z"` / "scan node has no iteration axis". A single orphan is refused the same way. |
| P-6 (02 F8) | CONFIRMED in all 3 layers | Front end: `shapeMismatch "Z__scatter: per-step intermediate spans multiple scan components"`. Plan: `scatter G__scatter: dimension 0: writes span [0, 3] ...`. Reference: `evalScatter G__scatter: write to output coord [3] ...`. The user wrote Z / G. |
| P-7 (GPT 3.1/3.3) | CONFIRMED (pins only) | (a) The scatter step's output weave is `[tiled]` (rank 0), and the reader takes a rank-0 input and outputs rank 1; the reference gives O shape [6]. (b) sum and product route to EQUAL `ThreadedComposed` (`decide (a = b) = true`). (c) bare and exp also route equal. |

## P-1: probes/p1_scan_snapshot_order.lean
The probe has local copies of `evalScan` and `evalScheduled` with two switches: `inPlace` (production) vs a frozen pre-step snapshot (plan semantics), and axis-0-fastest (production `cartesianList`) vs last-axis-fastest. The (inPlace, axis0) copy equals `evalScheduled` bit for bit on every row (`copyFaithful=true`).
Corpus: 16 DifferentialTest scanFixtures + nonlinear groups, 17 `enumScanCases`, 7 `scanScatterPrograms`, 6 CTC main fixtures, and reachProg.
```
SUMMARY corpus: total=47 planAdmitted=47 multiAxis=4 copyUnfaithful=0 planDisagreesRef=0 snapshotDiffersInPlace=0 orderDependent=0
C1 S[j,l+1] := S[j,2*l]   plan REFUSED stateReadNotCausal "S"; ref (all 4 variants) S=[1,1,0,0 | 10,10,0,0]
C2 B[j,l+1] := A[j,2*l]   plan REFUSED; ref in-place B=[1,1,3,0|...]  ref snapshot B=[1,1,0,0|...]   (snapshot-dependent)
C3 B[j,l+1] := A[j,2*l-l+1] plan REFUSED; ref in-place B=[1,2,3,4|...] ref snapshot B=[1,0,0,0|...]  (snapshot-dependent)
C4 2-D G[r+1,c+1] := G[r,c]+G[2*r-r+2,c]+X  plan REFUSED; ref axis0-fastest != last-axis-fastest (order-dependent)
C6 2-D ... G[r,2*c-c+2] ...                 plan REFUSED; ref order-dependent
C5 2-D CAUSAL G[r+1,c+1] := G[r,c]+G[2*r-r+1,c]+X  plan REFUSED stateReadNotCausal; ref same value under all 4 variants
```
- Reference vs plan: no divergence on any admitted program.
- Checker soundness: it never admitted a program that is order-dependent or snapshot-dependent.
- Side finding (not a soundness issue): the checker is conservative. C5 reads (r+1, c), which step (r, c-1) writes. That step comes earlier in both iteration orders, so the result is the same in all four variants, yet the plan refuses it.
- F8's claimed observable divergence is real only for programs the plan refuses. The reference accepts them; C1 is the Plan/AGENTS example.

## P-3: probes/p3_lookahead_unmerged.lean
```
(a) Z[o,t+1] := Z[o, 2*t - t + 1]   compileToScheduled ok; read = IdxExpr.affine 1 [(2,t),(-1,t)]
    prepareEvalPlan: REFUSED scan: stateReadNotCausal "Z" "Z" 0 0 0
    evalScheduled: ok; Z=[1,0,0,0, 10,0,0,0]
(a') Z[o, t + 1]                    compileToScheduled: ERROR causalityViolation "Z"
(b) Z[o,t+1] := Z[o,t] + U[o, 2*t - t + 1]  compileToScheduled ok; plan ok and ref ok, both Z=[1,3,6,10, 10,30,60,100]
(b') U[o, t + 1]                    compileToScheduled: ERROR causalityViolation "Z"
(c) B[o,t+1] := A[o, 2*t - t + 1]   front end ok; plan REFUSED stateReadNotCausal "A"; ref ok, B = A (in-place read)
```
For state reads the checked plan is the layer that catches it. For external reads nothing refuses the unmerged form, while the shift form is refused by the front end.

## P-4: probes/p4_orphan_bases.lean
```
(i) two orphan bases: after assignUIDs iterAt slots [(Z, [("",4,0)]), (W, [("",4,0)])]
    compileToScheduled ok; nodes = [scan Z axes=[] base=[Z, W] base-iter-uids=[[("",4)],[("",4)]] recur=[]]
    prepareEvalPlan: REFUSED capability: noAdvancingAxis "Z";  evalScheduled: ERROR scan node has no iteration axis
(ii) one orphan: scan Z axes=[] base=[Z]; same two refusals
(iii) two orphans beside real scan S: S adopts t (uid 1); Z and W still coupled into one node (uid 5)
(iv) iter extents declared for the orphans' dims: identical to (i)
```

## P-6: probes/p6_state_scatter_diag.lean
These diagnostics are already pinned by #guard at test/DSL/Pipeline/StateScatterTest.lean:536-537 and test/Eval/Plan/ScatterSurfaceTest.lean:303-306.
```
crossScan:      compileToScheduled: ERROR shapeMismatch "Z__scatter: per-step intermediate spans multiple scan components"
scanMultiStep:  decls = [l, G, X, W, G__scatter]
                prepareEvalPlan: REFUSED shape: scatter G__scatter: dimension 0: writes span [0, 3] but the destination extent is 3
                evalScheduled: ERROR evalScatter G__scatter: write to output coord [3] (from source coord [2, 1]) is outside the destination extent
twin (user scratch S): same errors naming S
```

## P-7: probes/p7_route_skeleton.lean
```
(a) O[2*i] := X[i]; Y[j] := O[j]   route ok
  step 0: op=scatter  inRanks=[1] outRanks=[0] outWeaves=[[tiled]]
  step 1: op=contract inRanks=[0] outRanks=[1] routing=[internal 0 0]
  evalScheduled O: shape=[6] data=[1,0,2,0,3,0]; Y: shape=[6]
(b) Y := A + B vs Y := A · B: routed equal = true (both one `contract` step, identical weaves/reindexings)
(c) Y := A vs Y := exp(A):    routed equal = true
```
