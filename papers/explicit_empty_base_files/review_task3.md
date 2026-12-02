# Review of Task 3 (commit 5c7ea4ab, parent d4278ec0): JAX fixtures kv_nat_empty, dp_empty

Verdict: NO FINDINGS (clean). No build/lake/lean/python was run (controller's build was running); static review only.

Checks:
- (a) Hunks: `git show 5c7ea4ab -- leanncd` redirected to a scratch file is byte-identical (`cmp`) to `papers/explicit_empty_base_files/task3.patch`.
- (b) Files: exactly three, all `M`: EvalPlanNonlinSmoke.lean (+64), evalplan_nonlin_smoke.py (+112 net of its deletions), evalplan_nonlin_ivlift_fast.py (15 lines changed). Totals 171 insertions / 20 deletions. Nothing outside `leanncd/experiments/jax_bridge/`.
- (c) kv_nat_empty vs donor kvNatInlProg/kvNatInlProg32: identical except `Kh[k, 0] := ∅`, `Vh[v, 0] := ∅`, and `K0(k), V0(v)` dropped from the decl. dp_empty vs dpRealProg/dpRealProg32: base `∅`, recurrence `maxreduce(W[j,t])`, `H0(j)` dropped, rest identical. Pins (9,0,1) and (4,0,0); `linear_ok` replace on dp_empty only (as the donor). `kv_nat_empty32`/`dp_empty32` registered in corpus32 in the same relative positions (after kv_nat_qinl32 / dp_realhist32); 64-bit likewise.
- (d) dp_empty_pins asserts `sc["state_init"] == ["neg_inf", "neg_inf"]`, `np.array_equal` (exact, bitwise, plus no-NaN) for Lean/eager/jit on H and D, and the trap (`slot0=0.0`) differs from the correct D in every cell of D[:, 1:]. NEG_INF_FIXTURES gains dp_empty, dp_empty32. Wired into main() and the fast script (names list, docstring, call).
- (e) Tolerances: no tolerance constant touched. `GRAD_TOL` (1e-12 / 1e-4) and `MODEL_TOL` are only read, not edited; the new tests use exact equality or the existing `GRAD_TOL`. The one changed assertion ("inputs differ": `for n in ins[o]` instead of `ins["kv_nat"]`) is needed because kv_nat_empty has fewer inputs and is not weaker for the existing fixtures (identical input sets).
- (f) Stray files: `git status --short` shows only the untracked `.superpowers/sdd/2026-11-30-explicit-empty-base/` ledger (not part of the commit); the commit has no other paths.

Notes (not findings, Rule 14, no action): kv_nat_empty is not in `KV_INL_BASE`, so `kv_inl_equal` skips it by design (its Y is intentionally different from kv_nat_inl; covered by the new gap > 1e-2 assertion). The commit does not itself run the Python side (controller build/smoke pending); the run-time counts 88/79 and the pass of the fast differential are NOT verified by this review.
