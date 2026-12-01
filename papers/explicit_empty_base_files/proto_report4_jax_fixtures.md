# a3b findings (JAX fixtures kv_nat_empty, dp_empty; Task 3)

## Fixtures (Lean: leanncd/experiments/jax_bridge/EvalPlanNonlinSmoke.lean; Python: evalplan_nonlin_smoke.py)
### kv_nat_empty (+ kv_nat_empty32)
- Donor: `kvNatInlProg` / `kvNatInlProg32` (fixture64 "kv_nat_inl" ... ivLinEnv64 0 1 (some (9,0,1)) true (scans := 1)).
- Change (one field of the program text): `Kh[k, 0] := K0[k]` -> `Kh[k, 0] := ∅`, `Vh[v, 0] := V0[v]` -> `Vh[v, 0] := ∅`; `K0(k)`, `V0(v)` dropped from the tensor decl. Same env (ivLinEnv64/32; the unused K0/V0 stay in the env but only required inputs are exported -> exported inputs {X,Wq,Wk,Wv,Y0}). Same pin (9, 0, 1), scans 1: accepted first time.
- Python: `KV_NAT_LIVE["kv_nat_empty"]` (s<=t) so every kv_nat pin runs on it. np_kv_nat: K0/V0 absent -> ZEROS. Slot 0 under the marker is a SINK: key 0 -> score 0, value 0, still takes softmax weight since `s <= t` includes slot 0 (not a bug; pinned by the non-vacuity alt "sink slot 0 dropped (1<=s<=t)" gap 0.26 and by Kh[:,0]==Vh[:,0]==0 exactly).
  Also: kv_nat_empty vs kv_nat_inl (real K0/V0) eager Y scaled gap 0.593 > 1e-2 (non-vacuity of "slot 0 is zeros, not K0/V0").
  kv_shape_outputs: `_empty` counts as inl-shaped (no Kn/Vn, 2 top-level nodes); kv_nat_pins input-set assertion is per stem (no K0/V0 for _empty); gradient names per stem (X,Wq,Wk,Wv); `hand` falls back to zero slot 0; the "inputs differ" assertion is over each fixture's own inputs.
- EB1 does NOT kill kv_nat_empty (the KV state is real regardless of sort vote): see EB1 section.
### dp_empty (+ dp_empty32)
- Donor: `dpRealProg` (dp_realhist; fixture64 "dp_realhist" dpRealProg ivRealEnv64 0 0 (some (4,0,0)) true (scans := 1) + linear_ok replace). Env ivRealEnv64/32 (H0 unused, not exported; exported {D0, W}).
- Program: `H[j,0] := ∅; H[j,t+1] := maxreduce(W[j,t]); D[j,0] := D0[j]; D[j,t+1] := maxreduce(H[j,s] · [s ≤ t])`. Differences from dp_realhist: base H0[j] -> ∅, H recurrence `W[j,t]` -> `maxreduce(W[j,t])` (needed: the all-neutral recurrence's annotation decides the sort; the marker abstains), H0 dropped. Pin (4,0,0) accepted first time. `linear_ok` replace (no pointwise/axiswise/unary).
- Values: W entries all negative, distinct. Correct D = [-inf, W-max...] ; a state flipped to real (slot 0 = 0.0) gives D[:, 1:] == 0 everywhere (every one of the 5 columns differs: trap D row0 = [0,0,0,0,0], correct = [-inf,-0.5,-0.5,-0.5,-0.5]).
- Pins (dp_empty_pins): inputs {W, D0}, state_init == ["neg_inf","neg_inf"] (EB1 -> ["zero","neg_inf"]), Iverson table s<=t, exact (np.array_equal incl. -inf, no NaN) H and D in lean/eager/jit, trap differs everywhere, grad of sum(cw*D[:,2:6]) wrt W (finite, eager==jit==analytic argmax gradient).
- NEG_INF_FIXTURES += dp_empty, dp_empty32 (require_close -inf pattern path). `print_conv_stats` NOT usable for it (arrays compared with array_equal, NUM_STATS empty -> ValueError; first run failed on that, removed).

## Runs (fixture driver generated 88 binary64 / 79 binary32 on first try)
Fast ivlift differential (21 fixtures per precision): float64 PASS wall 76.4 s, float32 PASS wall 76.9 s (run in parallel).
- kv_nat_empty f64: vs numpy max scaled 1.11e-16 (tol 1e-12, headroom 9007x); Lean vs JAX bit-identical Kh/Qr/Vh, Y 22/24 bit-identical max rel 2.2e-16; grad vs pure-JAX 5.6e-17, vs FD 5.4e-11.
- kv_nat_empty32: vs numpy max scaled 3.90e-08 (tol 1e-06, headroom 25.6x); Lean vs JAX 24/24 bit-identical; grad vs pure-JAX 2.98e-08 (tol 1e-4), FD 7.2e-08. No tolerance changed, no documented gap needed.
- dp_empty / dp_empty32: JAX == numpy EXACT (diff 0) in Lean/eager/jit; grad vs analytic 0.0 (f64), 2.98e-08 (f32; tol 1e-4).

## EB1 (revert `| [] => true` -> `false`, Ast.lean:593) result
Built LeanNCD.Eval.Entry LeanNCD.DSL.Compile LeanNCD.Eval.Plan.Adapter32 EvalPlanCodegen Eval.Plan.ScanCompileTest (mutant), regenerated fixtures to scratchpad eb1_gen64/32.py (88/79 generated, pins (4,0,0)/(9,0,1) still pass: Lean is consistently wrong, so `run_fixture` Lean-vs-JAX PASSES under EB1: only the semantic pins kill).
- dp_empty / dp_empty32: KILLED by `dp_empty_pins`: AssertionError ('dp_empty', 5, ['zero','neg_inf']) (state_init of H flips to zero). Mutant Lean H row0 = [0.0,-0.5,...] (slot 0 = 0 not -inf), D row0 = [0.5,0,0,0,0,0] (all of D[:,1:] = 0, the trap). Also value pin would fail.
- kv_nat_empty(+32): SURVIVES EB1 (all kv_nat_pins pass): the KV state is REAL whatever the sort vote, so kv_nat_empty is not an EB1 killer; it pins marker semantics only (zeros slot 0, sink), the JAX emission of an empty base, and 9-statement plan shape.
Restored byte-identical (git diff --stat showed only the 3 intended files), rebuilt LeanNCD JaxExperiment Eval.Plan.ScanCompileTest green.

## Full smoke (both after restore, run in parallel against .cache generated modules, python venv .cache/python)
float64: "88 float64 nonlinearity fixtures within rtol 1e-12 / atol 1e-14 of Lean (eager + jit)", exit 0; float32: "79 float32 nonlinearity fixtures within rtol 1e-05 / atol 1e-06", exit 0. Wall: both finished within <= 521 s of launch (parallel; upper bound from my polling).
Printed side effect: float64 "scan survey: 14 donor scan fixtures within tolerance" — that count is `linear_ok` fixtures; dp_empty carries linear_ok so it counts one more than before (print only, no assertion).
