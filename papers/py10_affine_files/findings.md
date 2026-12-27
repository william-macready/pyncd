# py9-proto adversarial review — findings (appended as found)

## Static reading notes
- No other consumer of `Scan`/`ScanAffine` fields outside TensorDSL.py and torch_compile.py
  (rg -w Scan over acset/ display/ graphs/ data_transfer/ construction_helpers/ term_utilities/: no hits).
  No hand-built `Scan(` anywhere in tests/ or library code.
- `step_state_deps` remains only in papers/scan_route.md, papers/tensorLogicNCDIntegration.md, papers/iteration.md.
- `to_program()` raises for iterative TLs (`_require_non_iterative`), so "scan via to_program()" is not testable
  on either side.
- Coupled-scan hand-built fallback removed: `_init_coupled` now reads `target.step_args[k]` and
  `target.step_x_l_positions` with no default; a coupled `Scan` built without them (default `()`)
  gets `n_step_xs == []` and IndexError on `self.step_args[k]`. Main had the "all states in order"
  fallback. No producer builds one by hand, so latent only.

## Batch 1 (probe.py, 65 programs: 51 uncoupled u01-u51, 14 coupled c01-c14)
Counts: fixed 40, same 18, error-on-both 7, REGRESSION 0, silent-wrong-on-branch 0.
Error-on-both (pre-existing, unchanged by the branch):
- u18 `H[i,l+1] = a[l]*H[i,l] + b[i,l]` (coefficient missing a state axis): EinopsError Unknown axis y0 (affine A module).
- u24 `H[b,i,l+1] = A[i,j]*H[b,j,l] + G[b,i,l]` (batch axis + matrix state): EinopsError in affine path.
- u31 `H + A*H`: refused, state read twice (intended).
- u36 where over l: refused (intended).
- u39 `Y[x] = W[x,y]*Q[y] + H[x,4]` with W .linear(): AttributeError 'Linear' has no attribute 'operator' (sum + LINEAR outside the scan; unrelated).
- u46 base `H[i,0] = X[i]*X[i]`: einsum size error. SAME slot-collapse defect as the one fixed for the step, but in the BASE:
  `n_base = len(base_module._caller_positions)` = 2 slots while `_base_external` routes 1 distinct name. Branch did not touch it.
- u47 input look-ahead `G[i,l+1]`: refused (causality check).

## FINDING 1 — SILENT WRONG ANSWER on branch: a step input read twice with `l` at different positions
Batch 2 (v01, v03, v05). Root cause: step inputs are DISTINCT names, and `step_x_l_positions` holds ONE
l position per distinct name (`_l_position(recur_value, nm_, l)` returns the position in the FIRST read),
while `_slot_names` keeps one slot per READ. Every slot of that tensor is then indexed at the first read's
position by `_at_step` (sequential/coupled) or by `in_dims` (vmap batched affine path).
- v01 (sequential): `i=4, l=4; H[i,0]=X[i]; H[i,l+1] = relu(H[i,l] + G[i,l] + G[l,i])`.
  Reference (plain torch) step: `relu(h + G[:,s] + G[s,:])`. Branch computes exactly `relu(h + G[:,s] + G[:,s])`
  (verified: allclose to that hypothesis). Main: ValueError (einops). -> main error, branch silently wrong.
  ref col 4 = [0, 0.0127, 4.9274, 0]; branch col 4 = [0, 1.9100, 4.0243, 0].
- v03 (affine fast path, vmap): `H[i,l+1] = a[i,l]*H[i,l] + a[l,i]` -> branch computes `a[:,s]*h + a[:,s]`
  (verified). Main: IndexError.
- v05 (coupled): `A[i,l+1] = A[i,l] + G[i,l] + G[l,i]*B[i,l]; B[i,l+1] = B[i,l]*A[i,l]` -> branch computes
  G[:,s] for both reads (verified). Main also wrong (different numbers).
- Neighbour v02/v04 (same tensor read once with l and once WITHOUT l, `G[i,l] + G[i,m]*V[m]`, m size 4 = N):
  error on both (branch: einsum dims error, because the whole-tensor read is sliced). Same root cause, loud.
Suspected lines (branch): TensorDSL.py `_step_x_l_positions = (tuple(_l_position(recur_value, nm_, l) for nm_ in _step_external),)`
(one per distinct name) and coupled `step_l_positions.append(tuple(_l_position(recur_value, nm_, l) for nm_ in own))`
(per slot, but still "first read of the name"); `_l_position` itself ("in the first read of name").
Fix direction: positions per READ (slot), not per name; or refuse a step input whose reads disagree on l's position.
Precondition: the square case needs a tensor whose non-l axis has the same size as l (or an undeclared input
read with transposed index order) — legal in the DSL, no declaration required.

## FINDING 2 — SILENT WRONG ANSWER on branch (contrived name): an input named `<state>_state`
w03: `H[i,0]=X[i]; H[i,l+1] = relu(H[i,l] + H_state[i,l])`. The proxy for state H is `H_state`, so the
user tensor `H_state` is (a) excluded from `_input_names` (`_exclude = {state_proxy_dn, ...}`), so the module
takes only X, and (b) mapped by `_pool.index(nm_)` to slot 0, the state. The step computes `relu(h + h)`
and the caller's `H_state` is silently dropped (module arity 1). Main: einops ValueError (loud).
The name collision itself is pre-existing (proxy naming `name + '_state'`, coupled uses the same scheme);
the branch turns it from loud to silent. Suspected line: `_pool = (state_proxy_dn,) + _step_external` /
`_pool.index(nm_)` — first match wins. Low likelihood in real programs; a refusal on collision would close it.

## Pre-existing silent wrong (same on main and branch)
- v10 Iverson over the step axis inside the step body: `H[i,l+1] = H[i,l] + (l > 0)*G[i,l]` (affine path).
  Main and branch give the same wrong numbers (col1 -8.18 vs ref -0.447: H[.,1] should equal H[.,0]).
  Not introduced by the branch; `where=` over l is refused, but an Iverson FACTOR over l is not.
- v09 Iverson in the state coefficient `(i > 0)*H[i,l] + G[i,l]`: StopIteration at construct, both sides.
- t01 transposed state read accepted as affine: `H[i,k,l+1] = H[k,i,l] + G[i,k,l]` (i,k size 3). The affine
  recogniser sets `state_in_axes = ()` (both axes are in step_out) and the elementwise combine ignores the
  transpose; main and branch give the same wrong numbers. The relu twin (t02, sequential) is correct on both.

## Other checks
- Gradients (finite differences vs autograd, branch) OK for u01, u05, u13 (all-invariant expand path), u14
  (mixed vmap in_dims), u16, c05, c06, u06; also OK under `torch.compile(mod)` (only recompile-limit warnings,
  caused by the probe toggling no_grad).
- Pre-built `.recur()` (r01 with a .linear() step, r02 plain): same and correct on both. `.recur()` cannot take
  step inputs (docstring: state is the sole input), so the "state first, step inputs l-last" fallback is reachable
  only through a hand-built Scan, which no code builds.
- ACSet: acset/convert.py converts TensorEquation/TensorProgram only, and `to_program()` refuses iterative TLs,
  so no scan program round-trips through ACSet on either side; nothing to compare.
- A `.linear()` weight read in two equations (u37 base+step, v15 step+downstream) becomes two independent
  parameters on both sides (v15 main also params=2): pre-existing, not tied.
- v14/v24 (two scans on the same l followed by a downstream equation) are grouped as one coupled scan with
  `input_names=()`, i.e. the documented "coupled scans must be terminal" limitation; my harness passed no
  arguments, so those two are harness-invalid. Terminal re-runs w01/w02: branch correct (w01 fixed, w02 same).

## Corpus totals (107 programs)
fixed 54, same 31, REGRESSION (main right -> branch wrong/error) 0, SILENT-WRONG-ON-BRANCH 4
(v01, v03, w03: main errored; v05: main also wrong, different numbers), still-wrong-on-both with identical
numbers 2 (v10, t01), error-on-both 14, harness-invalid 2 (v14, v24).
