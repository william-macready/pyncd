# Opus affine-scan audit (PY-10 parked family)

## Step 1: reproduction on HEAD 781b623c3 (detached worktree, module paths asserted)
Fresh corpus run (out_auditmain.pt) == stored out_ctl10b.pt: 87 match, 20 error, identical statuses.
u18/u24/v26 EinopsError y0, t03 EinopsError y1 (forward, A_module via _batch_module); v09 StopIteration at
construct of the A module (BroadcastedCategory.degree on zero reindexings).
Hand probes (chk.py) on HEAD:
- Neighbours N1..N10 (vector per-step, vector invariant, batched diag full, matrix per-step, matrix invariant,
  rank-2 diag, rank-0 scalar, Iverson*tensor coef, identity coef, Iverson-supplies-axis scalar coef
  `(i>0)*a[l]*H[i,l]`): all fast=True and match.
- C1 A[b,i,j,l]*H[b,j,l] (batched matrix, FULL coverage): RuntimeError einsum. CONFIRMS H2.
- C2 A[i,k,j]*H[j,k,l] (rank-2 state, FULL coverage): RuntimeError einsum. CONFIRMS H2.
- C3 a[l]*H[i,k,l]: EinopsError (H1). C9 c[i,l]*H[j,l]+b (coef lacks the contracted axis): EinopsError (H1).
- C4 a[j,l]*H[j,l]+b[i,l], C5 H[j,l]+b[i,l], C6 (j>0)*H[j,l]+b[i,l]: fail on HEAD in the affine path; with any
  fix they fail in the STEP module (a sum term lacking an output axis is not compilable at all). Different
  pre-existing gap, error-to-error, out of scope (park).
- C7 a[l]*A[i,j]*H[j,l]: fast, match.
H1 confirmed. H2 confirmed. H3 confirmed in substance (cause = coefficient with no tensor factor, so the A morphism
has no input; `a_positions == ()` with factors present is the same condition once .linear() is declined).
Sonnet's guard WITHOUT the rank-1 clause would leave C1/C2 crashing; with coverage computed from tensor factors only
it would decline N10 (lost fast path).

## Timing (i=64, l=512, median of 5, CPU)
HEAD: vector a[i,l] fast fwd 1.54 ms / bwd 1.04 ms; sequential fwd 16.2 / bwd 16.3 ms.
u18 shape a[l] on HEAD: fast path errors; sequential fwd 16.2 / bwd 13.7 ms.
Option E': u18 shape fast fwd 1.48 / bwd 1.03 ms vs sequential 16.7 / 14.3 ms -> 11x fwd, 14x bwd.

## Prototypes (real code edits in throwaway worktree)
Option A (decline-only): recognizer declines when a coefficient lacks a tensor factor, lacks any A_lhs axis, or a
  contracted state has rank > 1. Pins 20/20 (u18/v26/C3/C9 sequential), corpus 87 unchanged / 5 fixed /
  15 error-to-error / 0 regression / 0 silent-wrong, pytest 607 passed (606 + path guard), 1 known warning.
Option E' (hybrid lift, recommended): diff in optionEprime.diff (+20/-1, 2 files). Pins 20/20 incl. fast-vs-seq
  gradients; corpus 87/5/15/0/0 (u18, v26 fixed ON the fast path; u24, t03, v09 fixed sequentially); pytest 607.
Mutants on E' (mutants.py), each killed by a named pin:
  M1 drop Iverson-only decline -> v09 StopIteration
  M2 drop rank-1 matrix condition -> u24, t03, C1, C2 RuntimeError
  M4 drop unsqueeze -> u18, v26, C3, C9 error
  M5 build A on full lhs -> u18, v26, C3, C9 EinopsError
  M6 ignore Iverson axes in coverage -> N10 SILENT wrong value (only N10 kills it)
  M7 decline every empty a_positions -> N9 identity coefficient loses fast path
  (An earlier E variant also declined matrix-mode broadcast; that condition's mutant survived on values: torch.einsum
  broadcasts size-1 dims correctly in combine/apply, values+grads match, so the condition was dropped.)
