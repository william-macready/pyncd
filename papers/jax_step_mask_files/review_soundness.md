# Whole-branch review, lens 1: SOUNDNESS (jax-step-masks, 82f9aa61..e688d558)

Reviewer 1, read-only. All quotes are from committed blobs (`git diff 82f9aa61 HEAD`, `git show HEAD:`) or
from frozen library files not in the diff (`LeanNCD/Eval/Plan/{Nonlin,Scan,Block,Executable}.lean`).
Question: can a step-aware mask be computed or accepted differently on JAX than on the Lean worker?

### F1 [Note] The stacked table is the worker's own predicate under the worker's own contexts (no divergence found)

Evidence:
- `buildAxiswiseInclude` @ `experiments/jax_bridge/EvalPlanCodegen.lean` (HEAD) calls the worker's private
  predicate through `open private axiswiseIncluded from LeanNCD.Eval.Plan.Nonlin in`:
  `for ctx in stepCtxs.getD [] do match axiswiseIncluded a ctx with | .error e => throw (.axiswiseIncludeRefused nodeIndex e) | .ok inc => out := out ++ coords.map fun c => if inc c then 1 else 0`.
  So width checks, the context-length check (`unless env.length == a.maskContextRank do throw (.predicateWidthMismatch ...)`)
  and the fail-open evaluation (`(evalPosBool (coord.map (Int.ofNat ·) ++ env) m).toOption.getD true`: an
  evaluation error counts as included) are literally shared, not copied.
- The workers use the same function for both carriers: `runDenseAxiswiseAt` and `runDenseAxiswiseAt32`
  @ `LeanNCD/Eval/Plan/Nonlin.lean` both do `let included? ← axiswiseIncluded c.raw ctx`.
- Contexts: `renderScanNode` builds `stepCtxs := (List.range (mixedRadixDomainSize checked.stepExtents)).map fun r => (mixedRadixUnrank checked.stepExtents r).toList.map Int.ofNat`;
  `runDenseScanWith` @ `LeanNCD/Eval/Plan/Scan.lean` does `for r in [0 : domainSize] do let q := mixedRadixUnrank c.stepExtents r ... let ctx : List Int := q.toList.map Int.ofNat`
  with `domainSize := mixedRadixDomainSize c.stepExtents`. Same expression, same order, same width. The same
  `stepCtxs` list also drives `renderScanWrites` for the step writes, so mask row `r` and write row `r` cannot
  drift apart.
- Width: the step block is checked with `checkAxiswise block.tensorSigs a block.contextShape.size`
  (@ `Block.lean`) and `checkScanCore` forces `raw.stepBlock.contextShape == stepExtents` (@ `Scan.lean`), so a
  checked step-aware mask has rank exactly `stepExtents.size`, which is the length of every `stepCtxs` entry.
- Coordinate order inside a row: `DenseTensor.allCoords a.shape.toList` (unchanged from the rank-0 path, already
  validated by the 65/56 existing fixtures); the runtime reshapes row `r` to `shape` row-major.
- Row selection: runtime `body(carry, r)` with `jax.lax.scan(body, ..., jnp.arange(steps))` reads
  `jax.lax.dynamic_index_in_dim(mask, r, 0)` of `jnp.reshape(include, (steps, -1))`: row `r` at step `r`.

Failure scenario: none found. Every refusal the worker can raise for a step-aware mask is context-length or leaf
width, both step-independent, so the renderer's all-steps-at-render-time evaluation refuses exactly the plans
on which the worker would fail at its first step (and, for `steps == 0`, see F3).

Suggested fix: none. Disposition: accept.

### F2 [Note] (a) Rank-0 byte identity holds on every path, by reading

Evidence (`EvalPlanCodegen.lean` diff): for `maskContextRank == 0` the new `buildAxiswiseInclude` skips the
guard (`if a.maskContextRank != 0 && stepCtxs.isNone`), returns `none` for `mask = none`, and otherwise takes
`if a.maskContextRank == 0 then match axiswiseIncludedPredicate a with ...` with the same `coords.map` as
before; `stepCtxs` is never read. `renderAxiswiseNode` appends the marker only inside the `some t` branch and
only `if a.raw.maskContextRank != 0` (written `== 0 then ""`). `renderScanBlockNodes` replaced `isStep` by
`stepCtxs.isSome`, and the only two callers pass `none` (base) / `some stepCtxs` (step), i.e. the old
`false`/`true`; the assign `"context_pos": [0]` text is unchanged. The top-level caller
`renderAffineNodesArray` uses the default `none`. Error precedence for rank > 0 without contexts is unchanged
(the guard is still the first statement). The one runtime edit on the rank-0 path
(`jnp.asarray(np.moveaxis(inc, ...))` -> `jnp.moveaxis(jnp.asarray(inc), ...)`) is value-preserving for a
concrete numpy bool table.

Failure scenario: none; no code path lets a rank-0 record differ. (The G2 `bytecmp.py` gate checks this
empirically; I did not run it.)

Disposition: accept. Covers case-table row "Runtime, `_run_axiswise_node` rank-0 record" (**S**, traced rank-0
tables): accept with reason, the edit is a pure reordering of `asarray`/`moveaxis` and the full runner G3a
exercises every masked rank-0 fixture; cost of a dedicated pin 0.5 dispatch, not worth it.

### F3 [Note] (c) `steps == 0`: worker and JAX agree, including on would-be refusals

Evidence: `runDenseScanWith` never calls `runBlock c.checkedStep` when `domainSize = 0`; the renderer's
`for ctx in stepCtxs.getD []` loop runs zero times, so `axiswiseIncluded` (and its width checks) is never called
and the table is `[]` with the marker (pinned by `smZeroProg`: `"include": [], "mask_context_rank": 1}`). The
runtime validates `len(include) == steps * prod(shape)` (0 == 0) BEFORE `if steps == 0: return states`.
So for a zero-step scan both sides accept even a (checker-impossible) mis-width mask: they agree.

Failure scenario: none. The runtime zero-step branch is not executed by any fixture (plan Open items; case-table
row 151), so the runtime half of this is by reading only.

Disposition: accept; the parked zero-step runtime fixture stays parked (cost ~1 dispatch, as already recorded).

### F4 [Note] (d) No hand-built plan can reach the renderer's checked-evidence paths; rows 138 and 141 are unreachable and, where reachable, agree or refuse

Evidence: `structure CheckedAxiswisePlan where private mk ::` (@ `Nonlin.lean`), `structure CheckedPlanBlock where
private mk ::` (@ `Block.lean`), `structure CheckedScanPlan where private mk ::` (@ `Scan.lean`).
`renderAxiswiseNode`, `renderScanBlockNodes` and `renderScanNode` take only checked evidence, so every input is
checker-produced: `checkAxiswiseCore` enforces `a.maskContextRank == 0 || a.maskContextRank == contextRank`, a
maskless plan has rank 0 (`maskContextRankMismatch 0 ...`), and the base block's `contextShape == #[]` forces rank
0 there. The only public raw entry is `buildAxiswiseInclude` itself (pinned at function level in
`EvalPlanCodegen.lean`: `stepAwareStep` with `[[0], [2]]`, no contexts, wrong-width context).

Row 138 (base block, rank > 0): unreachable through `renderScanBlockNodes` (needs a `CheckedPlanBlock`, which the
checker refuses); if forced, `renderScanBlock nodeIndex none ...` hands `none` and `buildAxiswiseInclude` throws
`axiswiseContextMask` first. Refuses, never renders. Accept with reason (unconstructible input; a block-level
pin would need `open private CheckedPlanBlock.mk`, cost ~0.5 dispatch, no value).

Row 141 (step block, rank > 0, `mask = none`), examined: `buildAxiswiseInclude` returns `none` (no table), so
`renderAxiswiseNode` emits NO `"include"` and NO marker (the marker text lives inside the `some t` branch); the
runtime then takes `elif table is None: inc = np.ones(shape, dtype=bool)`. The worker's `axiswiseIncluded` with
`mask = none` skips every check (`| none => pure ()`) and returns `fun _ => true`. Both include everything: they
agree. At the top level / base block the renderer is STRICTER than the worker (`axiswiseContextMask` vs
all-included), which is a refusal, not a wrong render. Accept with reason (checker-unreachable, and agreeing).

Failure scenario: none. Disposition: accept both rows.

### F5 [Minor] (b) Multi-axis refusal is gate-first by reading, but `smGridProg` cannot observe the order and does not pin the rank its comment claims

Evidence: `renderScanNode` @ `EvalPlanCodegen.lean` starts with
`match checkJaxScanSupport nodeIndex checked (profile := .booleanReach) with | .ok _ => pure () | .error e => throw (codegenErrorOfSupport e)`,
and `checkJaxScanSupport` @ `Executable.lean` starts with `unless jaxScanSingleAxis raw do throw (.scanMultiAxis nodeIndex)`
(`jaxScanSingleAxis raw := raw.historyExtents.size == 1`; `stepExtents := raw.historyExtents.map (· - 1)`, so one
history axis means rank-1 contexts). `stepCtxs` and every table are built after the gate. Confirmed by reading.

The pin (`ScanAffineEmitTest.lean`):
`#guard match (brPrepared? smGridProg smGridEnv false).map renderAffinePlanNamed with | some (.error (.unsupportedScanAxes _)) => true | _ => false`
passes whatever the mask is: it would pass with the `where r ≤ c` mask deleted, with rank 0, or with the gate
moved after table construction (a 2-wide context is well-formed for a rank-2 mask, so building first and refusing
later yields the same error). The comment "a two-axis step-aware mask (`where r ≤ c`, rank 2) is refused by the
gate's single-axis rule before any table is built" therefore overclaims what the pin checks. Also
`smGateAgrees smGridProg smGridEnv` is agreement by construction: `renderScanNode` calls the very gate it is
compared against, so gate-refuses implies renderer-refuses.

Failure scenario: no wrong output today (order is unobservable while the gate stands). The risk is a future
slice lifting `jaxScanSingleAxis` reading this pin as evidence that the rank-2 path was exercised.

Suggested fix: reword the comment to "refused by the gate's single-axis rule (the pin does not observe the mask
or the ordering)", or add a guard that the compiled step block's axiswise node has `maskContextRank == 2`.
Cost: comment-only fix folded into any other fix dispatch (~0.1); the rank guard ~0.5 dispatch.
Disposition: fix the comment (cheap); accept the rest. Row 146 (stacking order across axes, **S**): accept with
reason: by construction (F1) mask rows and write rows share the single `stepCtxs` list in `mixedRadixUnrank`
order, the same order the worker uses, so lifting the gate cannot introduce a mask/write order skew; what the
future slice must re-verify is only the runtime's flat `r` <-> multi-index correspondence, which is already
shared with the write tables.

### F6 [Minor] Runtime: a marker on a non-axiswise step node is silently ignored (the `kind` check is dead for `assign`)

Evidence (`evalplan_affine_runtime.py`, HEAD, `_run_scan_node`):
```
for n in node["step"]["nodes"]:
    if n.get("kind", "assign") == "assign":
        _check_factors(n["terms"], _algebra(n, dtype))
    elif "mask_context_rank" in n:
        if n.get("kind") != "axiswise" or len(n.get("include", ())) != steps * _prod(list(n["shape"])):
```
The `n.get("kind") != "axiswise"` arm can only fire for `pointwise` (an `assign` node, including a kind-less one,
took the first branch). An assign record carrying `"mask_context_rank"` then reaches
`stacked[id(n)] = (None, jnp.reshape(jnp.asarray(n["include"], ...), (steps, -1)))`: a `KeyError` if it has no
`include`, and if it does, a stacked entry nothing reads (the assign path uses `context_pos`), i.e. the marker is
silently ignored. A `pointwise` record with the marker is refused correctly.

Failure scenario: none from Lean output: `renderAxiswiseNode` is the only emitter of the marker, and only on an
axiswise record. Only a hand-edited or foreign record triggers it, and then it is either a loud `KeyError` or a
no-op on an assign node whose own semantics are unchanged. No wrong number can result.

Suggested fix: check the marker first (`if "mask_context_rank" in n:` before the `assign` arm, requiring
`kind == "axiswise"`). Cost ~0.25 dispatch (Python-only, no Lean build), could ride with any other fix.
Disposition: accept-or-fix at the controller's choice; it is a record-format hardening, not a soundness defect.

### F7 [Note] Adjudication of the remaining runtime **S** rows (150, 151, 152, 153, 154)

- Row 150 (marker with no slicer, or marker with no include): `_run_axiswise_node` raises
  `ValueError("a step-aware axiswise mask needs a step slicer and an include table")`; `_exec_node` passes
  `slicer` only from `_run_block(step, ..., slicer)`, so a marker at top level or in a base block fails loud.
  Lean emits the marker only inside a step block (marker requires `include = some _` with rank > 0, which
  requires `stepCtxs = some _`, i.e. the step block; F2/F4). Accept with reason: fail-loud, unreachable from Lean.
  Pin cost if wanted: ~0.25 dispatch (a Python unit call on a literal record), bundle with row 151.
- Row 151 (wrong-length table, any `steps`): validated in the pre-`steps == 0` loop, fail-loud; the stacked
  reshape uses `(steps, -1)`, so after validation the row width is exactly `prod(shape)`. Accept with reason
  (fail-loud, Lean emits `steps * prod(shape)` by construction: one `coords.map` of length `prod(shape)` per
  context). Same optional ~0.25-dispatch pin as row 150.
- Row 152 (marker VALUE `n` never read): soundness-neutral. The table already IS the worker's predicate under
  every context (F1); the runtime needs only `steps` to select a row, and `n` is the context width Lean already
  used. With the single-axis gate, `n` is always 1. Accept with reason; when `jaxScanSingleAxis` is lifted,
  `n` still does not need reading (row `r` is flat, as for write tables).
- Row 153 (two step-aware nodes / two scans): `stacked` is local to each `_run_scan_node` call; keys are
  `id()` of dict objects that all stay alive inside `node` for the whole call, so node keys and factor keys
  cannot collide; each `{...}` in the generated module is a distinct dict object (UNVERIFIED that the generated
  module never aliases one record object twice; the renderer emits text, so aliasing would need a
  post-processor I did not see). Accept with reason; a two-mask fixture would cost ~1-2 dispatches for no
  identified failure mode.
- Row 154 (all-masked row at some step): `_axiswise` handles `inc` purely through `jnp.where`/`jax.lax.fori_loop`
  (no Python branching on `inc` values: `m = jnp.where(seen, m, row0)`, `ok = inc & (s != zero)[..., None]`), so a
  traced row behaves exactly as the static table whose all-masked behaviour is already pinned. Accept with
  reason (by reading; a fixture with a dead step would cost ~1 dispatch).

### F8 [Note] (f) Vacuity audit of the new `#guard`s: none passes vacuously; two are redundant by construction

Each pin checked for "both readings coincide":
- `EvalPlanCodegen.lean` `stepAwareStep` (`causalStep` clone, `shape := #[3, 3]`, mask `s <= ctx0` over
  `[q, s, ctx0]`, contexts `[[0], [2]]`, expected `#[1, 0, 0, 1, 0, 0, 1, 0, 0] ++ Array.replicate 9 1`):
  discriminates context ignored (width error instead), context prepended instead of appended (would read
  `q <= s`: `[1,1,1,0,1,1,0,0,1]` twice), rows in reversed step order, and coordinate-major interleaving.
  Non-vacuous. The two refusal guards (`axiswiseContextMask 5 1`; `predicateWidthMismatch 3 4` on `[[0, 0]]`)
  match exact constructor arguments. Non-vacuous.
- `ScanAffineEmitTest.lean` `smStepProg` (`"include": [1, 0, 0, 1, 1, 0, 1, 1, 1], "mask_context_rank": 1}`,
  `steps = 3`): lower-triangular `M[r][j] = j <= r`; its transpose (shape-major), the coordinate-0 reading
  `[1,0,0]` x3, and the off-by-one history-coordinate reading (`ctx = r + 1`: `[1,1,0,1,1,1,1,1,1]`) all differ.
  The closing `}` and `brCount ... == 1` pin the marker's position and uniqueness. Non-vacuous. (The table
  equals the existing `brStepInclude` list; a reuse was possible, cosmetic only.)
- `smOutputProg` (`"include": [1, 1, 0]}`, marker count 0): the closing `]}` also rejects a rank-0 table wrongly
  stacked `steps` times. Non-vacuous.
- `smZeroProg`: distinguishes the old refusal and a non-empty table. Non-vacuous (renderer only, F3).
- `smGateAgrees` on `smStepProg`/`smOutputProg`/`smZeroProg`: can fail only in the gate-ok/renderer-refuses
  direction (the reachable one, plan row 144), which the `smRendered?` pins above already cover for the same
  programs; on `smGridProg` it is agreement by construction (`renderScanNode` calls `checkJaxScanSupport`
  first). Redundant, not vacuous: a plan with no scan node would make `all` true, but each program's other pin
  proves a scan node exists (`"step_count"` text, or `unsupportedScanAxes`). See F5 for the `smGridProg` comment.
- Pre-existing pin (a), edited: `renderScanBlockNodes i (some [[0], [1]]) c.checkedStep` hard-codes contexts.
  On `scanProg64` (`T = 2`) these equal the real contexts, and its only mask (`where s ≤ q`) is rank 0, so the
  argument's VALUE is never consulted; the pin exercises only `stepCtxs.isSome` (the `context_pos` text), as
  before. Not vacuous for its original purpose; it would fail loudly, not pass silently, if a step-aware mask
  were ever added to that donor with `T != 2`.

Also by reading (UNVERIFIED by execution): a zero-extent `shape` with `steps > 0` reshapes a size-0 include via
`jnp.reshape(..., (steps, -1))` to `(steps, 0)`, then `_run_axiswise_node` returns `x` early (`if x.size == 0`);
no divergence expected. No fixture covers it.

Disposition: accept; optional cosmetic reuse of `brStepInclude` (0 dispatches unless bundled).

## Verdict

Critical: 0. Important: 0. Minor: 2 (F5 `smGridProg` pin/comment overclaims rank-2 and gate-first ordering;
F6 runtime marker on an `assign` node silently ignored / `KeyError`, unreachable from Lean). Notes: 6 (F1-F4,
F7, F8).

No path found on which a step-aware mask is computed or accepted differently on JAX than on the Lean worker:
the renderer delegates to the worker's private `axiswiseIncluded`, under the identical `mixedRadixUnrank`
context list, with identical width/refusal semantics, and the rank-0 output is byte-identical by reading.

**S** rows: recommend FIX none as defects. Recommend a cheap comment fix for row 146's pin (F5, ~0.1 dispatch,
bundle) and, optionally, the F6 Python hardening (~0.25 dispatch). ACCEPT with reason: 138, 141 (F4), 146
(F5), 147 (F2), 150, 151, 152, 153, 154 (F7); for the record's Parked table: optional runtime pins for 150+151
(~0.25 dispatch together), zero-step runtime fixture (~1, already parked), two-mask fixture for 153 (~1-2),
dead-step fixture for 154 (~1).

Tool calls used by this reviewer: 34 (budget ~45); no breach. Findings were appended in five batches
(F1; F2-F3; F4-F5; F6-F7; F8+verdict), not strictly one write per finding.
