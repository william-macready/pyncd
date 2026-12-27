# Universal affine fast path (role-based) — findings

## Baseline on HEAD 781b623c3 (worktree proto2, module paths asserted), harness u.py
- u.py check: 10/25 pass. Fail: the five corpus programs (u18/u24/v26/t03 EinopsError, v09 StopIteration),
  E03 per-step scalar, E06 free-axis matrix, E12 c[i,l]*H[j,l], E17 shared+free+paired, E18 free-before-paired
  (EinopsError, cause 1); E07 A[b,i,j,l]*H[b,j], E08 A[i,k,j]*H[j,k], E09 A[i,k,j,m]*H[j,m] (RuntimeError,
  cause 2); E11, E20 Iverson-only (StopIteration, cause 3). E19 (j>0)*c[i]*H[j] already fast on HEAD.
- Timing HEAD (i=64, l=512, CPU, median of 5):
  u20 a[i,l]*H[i] fast 1.51/0.98 ms (fwd/bwd), seq 16.06/16.45
  matrix A[i,j,l]*H[j] fast 14.41/27.27, seq 24.98/180.08
  u18 a[l]*H[i] fast ERROR, seq 16.50/14.51
  free A[i,j]*H[j,k] (k=4) fast ERROR, seq 22.36/76.52
## Prototype (proto2): role-based affine scan, CONFIRMED and refined
- Recognizer classifies each state position from UIDs: SHARED / FREE / PAIRED / ROW (refinement: ROW = paired
  position whose in axis the coefficient lacks, e.g. c[i,l]*H[j,l]); in_axis_of for diagonal reads H[j,j];
  a_unit_input (rank-0 unit witness) for Iverson-only coefficients. A built over a_dims only.
- Torch: one generated einsum triple (compose, apply-to-b, apply-to-H0); is_matrix fork and hard strings gone.
- Two remaining `return None`s are for programs the sequential step also refuses (state term lacks an output
  axis; state read of the wrong rank): parity, not a capability decline.
- u.py check: 27/27 fast + value + grad (5 corpus + 22 hand shapes incl. rank-2 paired operator, diagonal read,
  Iverson-only paired (i>j)); refusals 3/3 still raise.
- pytest (prototype root): HEAD 606 passed + 1 known warning; prototype 606 passed + same warning.
- Corpus vs out_auditmain.pt: 87 unchanged-match (no route change) / 5 fixed (u18 u24 v09 v26 t03, all fast) /
  15 error-to-error / 0 REGRESSION / 0 SILENT-WRONG.
- Timing prototype (fwd/bwd ms): u18 fast 1.74/1.15 vs seq 16.40/13.44; u20 fast 1.90-1.96/1.07-1.30 (HEAD 1.51/0.98);
  matrix 14.0-14.4/27.1 (HEAD 14.4/27.3); free A[i,j]*H[j,k] fast 9.4-10.6/19.6-21.0 vs seq 20.8-22.9/74-84.
  Microbench (mb.py): combine einsum vs mul under associative_scan 1.23 vs 1.15 ms (a[i]), 1.35 vs 1.08 (scalar).
- Final diff: universal.diff (TensorDSL.py +94/-? , torch_compile.py +57; 117 ins / 34 del total). pytest 606 + 1 warning.
- Mutants (mutants2.py, all killed by named pins): M1 SHARED/FREE swap (silent wrong E02/E04/E05/E10/E11/E15, v09);
  M2 ROW->PAIRED (E12 loud); M3 torch ROW not split (E12 SILENT, only E12 kills); M4 unit fed 0 (v09/E11/E20/E21
  silent); M5 unit not appended (StopIteration x4); M6 combine A1·A2 (E07/E09/E12/E14/E16 silent); M7 mid labels
  swapped (15 loud); M8 FREE kept in A (9 loud); M9 b1 on out labels (14 silent); M10 diagonal labels not shared
  (E22 silent, only E22 kills); M11 diagonal in-axis repeated in A (E22 loud); M12 uncovered out axis -> ROW (survived
  value pins, still loud by accident; killed by R01/R02 error-parity pins); M13 rank check dropped (R03 SILENT VALUE
  where sequential refuses: load-bearing); M14 name instead of UID (AttributeError everywhere).
- Ill-formed reachability (q.py): (i>j)*H[j] works sequentially, now fast. a[l]*H[j]+b[i], H[j]+b[i], a[j]*H[j]+b[i],
  rank mismatch: sequential refuses at forward (EinopsError/RuntimeError); prototype gives the same error.
- Memory (computed, not measured): A_all is N x prod(shared) x prod(paired out) x prod(paired in) dense; for a
  Kronecker-style coefficient B[i,j]*C[k,m]*H[j,m] that exceeds the inputs (|i||j|+|k||m|) by far; pre-existing for
  rank-1 invariant matrices (u07/u13). A size guard is a user policy decision.
- Harness note: TL caches to_morphism; the sequential reference must patch `_recognize_affine` BEFORE
  building a fresh program (u.py seq_module(factory) asserts the route).
