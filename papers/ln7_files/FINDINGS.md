# LN-7 findings (dispatch (a): explore + prototype). Base 91cfcac04. No line numbers are meant to ship.

Status: prototype builds (`lake-build.sh JaxEmit` green), 6 fast JAX runners green, nonlin runner result below,
golden moves 8 driver hashes only. Budget: this dispatch used ~95 turns (limit 60) and breached it; context stayed
under ~250k only thanks to persisted-output truncation. State that in the plan's authoring record (Rule 6).

## Verified facts

(i) **The checker's signature and its owner.** `TensorSignature {shape : Array Nat, dtype : ScalarDType}`
(`ScalarDType = f64 | f32 | bool`) @ `LeanNCD/Eval/Plan/Types.lean`; the table is `RawEvalPlan.tensorSigs` and the
ordered input list is `RawEvalPlan.inputSlots` @ `LeanNCD/Eval/Plan/Graph.lean`. The checked plan adds
`CheckedEvalPlan.storageKind : StorageKind` (`float32 | float64`) @ `LeanNCD/Eval/Plan/EvalPlan.lean`, derived by
`deriveStorageKind` @ `LeanNCD/Eval/Plan/Check.lean` (first real dtype wins; empty or bool-only table defaults to
`.float64`; `StorageKind` itself is declared in `LeanNCD/DSL/Ast.lean`). `checkPreparedBindings` @
`LeanNCD/Eval/Plan/Prepared.lean` returns only the NAME sidecar (name<->slot), never shape/dtype: the signature
owner is `raw.tensorSigs` indexed by slot, plus `storageKind`. `ScalarDType.bool` is an algebra tag, not a storage
(comment on `StorageKind` @ Ast.lean): a bool-signature input is still a `float32`/`float64` tensor holding 0/1
(`_require_dtype` @ `evalplan_affine_runtime.py` already forces every input tensor to the call's float dtype).
So the record needs ONE dtype (the plan's `storageKind`) plus one shape per input. The prototype reads them in
`lowerInputShapes` @ `EvalPlanCodegen.lean` from `c.raw.tensorSigs[slot]` and `c.storageKind` (A1/A2: call the
owner, nothing re-derived; a slot out of range throws the existing `bindingSlotOutOfRange`, no `getD` invention, B4).
The einsum emitter already has this precedent: `renderShapeCheckLine` @ EvalPlanCodegen.lean emits
`if tuple(inputs[nm].shape) != shape: raise ValueError(...)` from the same `raw.tensorSigs`. The affine path never did.

(ii) **Record producers/consumers.** Producer: `PlanRec.encode` @ `jax_emit/PlanRec.lean` (`Block.encode` takes an
`extra` list placed between `input_slots` and `nodes`; plan bindings already use it). Lowerers building a `PlanRec`:
`lowerAffinePlanPositional`, `lowerAffinePlanNamed` @ `EvalPlanCodegen.lean` (printed by `renderAffinePlanPositional/
Named`). `renderAffineAssign` (standalone node, no `PlanRec`, no inputs list) is a different record. Lean call sites:
`EvalPlanCodegenTest.lean` (45), `EvalPlanLogicSmoke`, `EvalPlanMaxPlusSmoke` (6 each), `EvalPlanAffineSmoke32` (4),
`ScanAffineEmitTest` (4), `EvalPlanAffineSmoke` (3), `EvalPlanNonlinSmoke`/`EvalPlanScatterSmoke` (2), `ScalingProbe`
(1; `renderAffineAssign` only), `EvalPlanAffineCorpus` (via `buildNamedFixture`). Python consumers of
`run_plan_positional`/`run_named`/`run_assign`: `evalplan_affine_{smoke,smoke32,corpus}.py`, `evalplan_scatter_smoke.py`,
`evalplan_nonlin_smoke.py` (~90 `run_named` calls), `evalplan_maxplus_smoke.py`, `scaling_probe.py` (run_assign).
Only ONE hand-built plan record exists: `empty = {...}` in `check_positional_arity` @ `evalplan_affine_smoke.py`
(it lacks the new keys; the prototype adds them). All other records are Lean-emitted or mutated copies of them
(`evalplan_nonlin_smoke.py` mutates scan blocks via `s["step"]["input_slots"]`: blocks keep their own keys, unchanged).
The Adapter pack/unpack path is NOT a record consumer: `Adapter.unpack` is only named in the `run_named` docstring.

(iii) **Entry points.** `run_plan_positional(plan, inputs, dtype, scatter_mode)`: base checks count (ValueError),
`_require_dtype` (dtype arg supported, x64, every tensor dtype == arg); NO shape check, NO relation of `dtype` to the
record. `run_named(plan, inputs_by_name, dtype, scatter_mode)` (the "second entry point", docstring mentions
`Adapter.unpack`): `_require_dtype` only; a missing name is a loud `KeyError`; an extra name is ignored; no shape check.
Third and fourth doors with no plan header: `run_assign(node, store, dtype)` and `_run_scan_node(scan, store, dtype)`
(store passed directly; used by maxplus/scaling smokes). They carry no input signatures (see Decisions).

(iv) **Sibling table** (case x site; R required / F forbidden-today / S silently ignored today -> after prototype)

| site | shape | rank | dtype vs record | dtype vs arg | count | storage kind |
|---|---|---|---|---|---|---|
| `run_plan_positional` | S -> R | S -> R | S -> R | R (`_require_dtype`) | R (arity fix) | S -> R |
| `run_named` | S -> R | S -> R | S -> R | R | missing name R (KeyError), EXTRA NAME S (parked) | S -> R |
| `_run_term` source flatten (`jnp.reshape(source,(-1,))`) | S (cause) | S | n/a | n/a | n/a | n/a: unchanged, guarded upstream only |
| empty source branch in `_run_term` (`int(src_flat.shape[0]) == 0` -> zeros) | S -> R via shape | | | | | |
| zero-node plan | S -> R | S -> R | S -> R | R | R | S -> R |
| scan captures / state inputs (internal slots, not caller supplied) | n/a: derived from outer slots | | | | | |
| scatter inputs (sources are internal slots; plan-level inputs only) | n/a beyond plan-level | | | | | |
| `run_assign(node, store)` / `_run_scan_node` | S (parked) | S | S | R | n/a | S |
| logic/maxplus/nonlin runners | no entry of their own: all call the two above | | | | | |
| einsum `forward(inputs)` (other emitter) | R already | R | S (dtype not asserted; storage gated binary64-only) | | | |

(v) **Storage kind.** Already a Lean type, `LeanNCD.StorageKind` (Ast.lean), carried by `CheckedEvalPlan` and by every
evidence; `modeAdmitsStorage .affineReference` admits both. The record previously carried no trace of it.

(vi) **dtype selection.** f32 is the front-end default, f64 the explicit/reference spelling; the reference evaluator and
Dense runner are f64-only. At the record boundary the caller passes `dtype` (default `jnp.float64`); base only checks
tensors == arg. Prototype: record `"storage"` is `"float32"`/`"float64"`, runtime asserts `dtype == storage` (TypeError,
`plan storage is float64, but dtype is float32`) AFTER `_require_dtype` (so an unsupported dtype or a tensor/arg mismatch
keeps its existing message). An f32 record called with the default dtype now fails loud instead of needing the caller to
guess (`evalplan_affine_smoke32.py` always passes `dtype=f32`; its two bare `run_named` calls are negative controls).

(vii) **Golden.** `leanncd/golden/golden.sh` (NOT `scripts/golden.sh`): 3,897 Lean-capture entries + 10 driver-output
sha256 = 3,907 hashes; `check` ~4 min warm, `check --no-drivers` ~1 min. Base: `EMPTY DIFF (3907 hashes)`. Prototype:
`DIFF: 8 changed` (the 8 driver outputs that contain affine plan records; `evalplan_smoke.py` einsum text and
`evalplan_maxplus_smoke.py` unchanged), 0 Lean-capture entries change. Marking convention (E2 + refactor_program ⚑):
an item marked ⚑ in its plan row, a PINNING FIXTURE FIRST (red before), `golden.sh capture` in the SAME commit as the
change, the commit message naming the changed hashes (the 8 driver files), and the `refactor_program`/AGENTS row
saying "golden deliberately re-captured". Precedents: `git log -- leanncd/golden/baseline/hashes.tsv` (C8, C9, D12).

(viii) **Live manifests.** `check-live-manifests.py <worktree root>`: base 29 listed. After the naive prototype 7 failed
(line shifts in `EvalPlanCodegenTest.lean`/`ScanAffineEmitTest.lean`). After making every edit line-neutral except at
end of file, 3 fail: (a) `papers/f32_jax_mutations_post.json` entry 11 (J12) anchors the f32/f64-render `#guard`
whose text I changed (re-anchor after rerunning the mutant); (b) `jax_boolean_reach_mutations_post.json` entry 4 and
`semantics/jax_scan_mutations_post.json` entry 8 anchor `ScanAffineEmitTest.lean` lines after the edited guard: fixed by
keeping that edit to the same number of lines (done in the final prototype; re-run to confirm). The plan must say: every
Lean test edit is line-neutral or at end of file; then `check-live-manifests.py` shows only J12. Python-side
`*_python.json` manifests (history, not examined by the checker) anchor `evalplan_affine_runtime.py` lines: the
prototype inserts the helper before `_index_dtype` (about 18 lines), which shifts every later anchor; if the plan wants
them stable, place the helper after `run_named` (not done or measured here).

(ix) **AGENTS coverage.** Only `leanncd/AGENTS.md` (12,398 chars, hook-injected; trim to ~3k per slice-plan §5 or accept
in writing) covers `jax_emit/`. `jax_emit/` has no AGENTS.md; its contract text lives in `jax_emit/README.md` (91K: edit
only by `rg -n` windows; the section on the runtime's "one precision per call" contract and the record grammar need
one sentence each). `EvalPlanCodegen.lean` header comment documents the record grammar (BLOCK = {...}).

## Design questions (answered)

1. **Where to store.** New plan-level keys `"storage"` and `"input_shapes"` (parallel to `"input_slots"`), emitted via
   `Block.encode`'s `extra` list; slots are NOT reused. Runtime joins them by `dict(zip(input_slots, input_shapes))`
   and looks up by slot, so `run_named` does not depend on `required_inputs` order. Scan base/step blocks keep their own
   `input_slots` unchanged (internal; not caller-supplied). `PlanRec` gets two fields (`storage`, `inputShapes`).
2. **Lean-side Adapter pack/unpack.** Not needed: they already check shape and storage against the checked signature
   (`InputBindingError`/`storageKindMismatch` @ Error.lean, `packBodyOf` @ Adapter.lean). LN-7 is about the serialized
   record's Python consumer only.
3. **Under `jax.jit`.** Works: tracers have static `.shape`/`.dtype`; the refusal fires at trace
   time (observed: P4 under `jax.jit` raises the same ValueError). That it adds no runtime cost and no jaxpr change
   follows by construction (only static attributes are read) and was not measured.
4. **dtype.** One dtype per record (`storage`), not per input (bool signatures hold storage-dtype 0/1).
5. **0-d / zero-size.** `()` compares equal to a record shape `[]`; a zero extent matches only a record with that zero
   extent (P2 neighbour). **Empty-buffer-becomes-zeros** is covered by the shape assertion (P2, P6): the `_run_term`
   empty-source branch becomes unreachable for caller inputs of the wrong shape, and stays correct for a checked zero-size
   input. It needs no assertion of its own.
5b. **Missing `storage` key.** The runtime indexes `plan["storage"]` directly: a record from before LN-7 fails with a
   `KeyError` (fail loud, the specialization contract). No fallback (B3/B4).

## Decisions for the owner (recommended default in brackets)

- D-a: should `run_assign` / `_run_scan_node` (header-less node records, used by maxplus/scaling smokes) also carry
  signatures? [Default: NO in LN-7; `store` is positional with no declared input list; cost ~1 task + a second record
  change. Park.]
- D-b: extra names in `run_named` are ignored. [Default: park; one `if set(inputs) - set(names): raise` + 1 pin, ~1
  fixture, could ride in T2 if the owner wants it.]
- D-c: trim `leanncd/AGENTS.md` (12.4K, injected on every edit) as part of T3 or accept. [Default: accept in writing,
  add two lines to the jax_emit row.]

## Parked (Rule 14)

- Extra-name acceptance in `run_named` (above), ~1 dispatch.
- Header-less node records (`run_assign`), ~2 dispatches.
- Hygiene of `jax_emit/README.md` (91K) and AGENTS size: ~1 dispatch.
- `papers/jax_signature_evidence_ownership_spike_results.md` (the Boolean-support spike) is unrelated to this change;
  its open einsum exact-axis item is untouched.

## Runners

See `observed.md` (table). Central risk: any smoke constructing a record by hand or feeding a deliberately wrong-shape
tensor. Found: exactly one hand-built record (`check_positional_arity`) which the prototype updates; no runner feeds a
wrong shape on purpose. Nonlin: `run-evalplan-nonlin.sh` exit 0 on the prototype (about 33 minutes wall, run once in
the background after the other runners; its log is in the dispatch scratchpad only, the primary baseline log is 2,072
lines). Every `run_named` call in it (~90) already passes inputs of the checked shape, so the assertion is not too
strict for any existing runner. The three patches are disjoint by file (T1 Lean+golden, T2 runtime, T3 smoke), each
`git apply --check`s on base 91cfcac04 and so in any order; T2 alone fails the unchanged smoke runner (old records
lack `storage`), so land T1 before T2. After the final line-neutral edits I re-ran only `JaxEmit` build, golden capture
and the affine smoke path, not `check-live-manifests.py`: re-run it in T1.

## Task split (see the patches)

T1 Lean + golden (+ live-manifest re-anchor J12): `PlanRec.lean`, `EvalPlanCodegen.lean`, 5 `#guard` re-points in
`EvalPlanCodegenTest.lean` + 1 in `ScanAffineEmitTest.lean`, 1 new `#guard`; golden `capture` (8 driver hashes) in the
same commit; fixtures: 1 new pin (f32 storage) + 6 re-pointed; mutation cycles: 2 (swap `storageName` arms; drop the
`inputShapes` field to `#[]`). [Superseded by the fix dispatch: 7 re-pointed (3 `ntRender` text guards, retag guard,
`f64OneNodeRaw` guard, `PlanRec.encode` guard, `ScanAffineEmitTest` (b) guard), 2 new `#guard`s (f32 named record with
its full shape; slot-not-position), mutants L1-L5.] T2 Python runtime: `_require_signature` + two call sites; fixtures 0 (killed by T3 pins) but
T2 alone makes the old smoke's hand-built record fail, so T2 and T3 may be one reviewer unit: recommended order T1, T2+T3
merged is NOT proposed because a reviewer could approve the runtime and reject the pins: keep separate, T2 verified
by `probe.py`. T3 pins: `check_input_signatures` (7 refusals, 3 neighbours, positional graph per-input) + hand-record
update + docs; mutation cycles: 4 (M1 shape off, M2 storage off, M3 positional call site, M4 named call site).
[Superseded by the fix dispatch: 12 explicit refusals + 7 accepted neighbours + the per-input loop; cycles M1-M11.]
