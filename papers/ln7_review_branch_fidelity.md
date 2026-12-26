# LN-7 whole-branch review 2/2: diff vs plan, design rules, pin and comment quality

Reviewed `91cfcac04..HEAD` (3 commits). Read-only; no builds or runners.

Critical: 0. Important: 0. Minor: 3.

## Fidelity to the plan (all confirmed)
- T1 `--stat` = PlanRec, EvalPlanCodegen, the 2 test files, hashes.tsv (8/8 lines), live-expects.json, f32_jax_mutations_post.json (J12 1084 -> 1094 in both). 7 re-pointed guards + 2 new `#guard`s counted in the diff.
- T2 = runtime `_STORAGE_DTYPES` + `_require_signature` + 2 call sites after `_require_dtype`, and the `empty` record's two keys. Nothing else.
- T3 = 12 `expect_refusal` calls + 7 accepted neighbours + the real-graph loop; README `### Input signatures` before `### Current rendering...`; AGENTS row clause; fix-guide row split with the placeholder `(merge commit: close-out step 6)` intact. README text identical to the plan paragraph.
- Commit messages: lowercase `area: sentence` style, co-author trailer on all three, T1 body carries `golden deliberately re-captured: 8 JAX driver-output hashes (...)`. No `papers/` file committed except the tracked J12 manifest; `git status --short` shows only untracked `papers/ln7_*`.

## Design rules (Rule 15 list)
- A1/A2: `lowerInputShapes` reads `raw.tensorSigs`, `storage` reads `storageKind`; no copy. `storageName` is the only StorageKind-to-text map in the tree (rg).
- B3/B4/B6: no `getD`, no `| _ =>`; the out-of-range arm throws the existing `bindingSlotOutOfRange`. B5: `storage`/`inputShapes` have two producers each (both lowerers) and one consumer (`encode`).
- D1: no slice/finding IDs or history in any added comment/docstring (the `LN-7` row id in the fix guide is a status-table key). `PlanRec`, `lowerInputShapes`, `_require_signature` docs state the present contract and match the code.
- E1/E2: each Lean pin has a nearest legal neighbour (f32 vs f64 retag guards; slot-vs-position fixture) and a named mutant (L1-L5 per commit body); golden recapture is marked.

## Rule 9
Pins encode WHY: the docstring and the same-element-count cases (`(1,2)` into `(2,)`, `(2,1)` into `(2,)`, transposed `(3,2)`, empty buffer) fail only if the tensor is reinterpreted. Every refusal asserts kind plus an exact message fragment that only `_require_signature` produces (arity text, `_require_dtype` text and the shape text are disjoint); `expect_refusal` lets a wrong exception type propagate loudly. No pin passes for the wrong reason.

## Minor
1. `evalplan_affine_smoke.py` `main`: the optional leading PRECISION is accepted but never read (`sys.argv[-1]` is the module), so `... float32 module` silently runs the float64 smoke. The scatter/nonlin smokes validate `float64|float32`. Fix: when `len(sys.argv) == 3`, require `sys.argv[1] == "float64"` (else `SystemExit` with usage). Not a gate-weakening today because the manifest's runs are float64-only.
2. `PlanRec` doc comment still opens with the bindings sentence, then adds `storage`/`inputShapes`; a reader sees one comment on a three-field structure. Optional: lead with the structure, then bindings. `storageName` has no doc comment (self-evident).
3. `_require_signature` compares `_STORAGE_DTYPES[storage] != dtype`: a `dtype` passed as the string `"float32"` is accepted by `_require_dtype` (`jnp.dtype(dtype)`) but refused here (`jnp.float32 != 'float32'` is True, measured). np/jnp dtype objects and classes compare equal (measured). No caller passes a string; unpinned.

## Not checked
No builds, golden, mutation manifests or runners (told not to); hashes.tsv content (only line counts); that the 9 L1 failures and M1-M11 reproduce; `check-live-manifests`/hygiene gates; `papers/ln7_files` patches vs committed text beyond reading the diff.
