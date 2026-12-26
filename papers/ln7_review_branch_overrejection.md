# LN-7 whole-branch review 1 (lens: wrongful rejection / residual over-acceptance)

Range `91cfcac04..HEAD`. Read-only; no builds or runners. Counts: Critical 0, Important 0, Minor 3.

## Evidence
- Static fixture check (`scratchpad/ln7-branch-review/check_fixtures.py`) over the generated modules the runners load: for every
  plan, `storage` is present, `len(input_slots) == len(input_shapes)`, `required_inputs` slots == `input_slots` (same order), every
  required name is in the fixture's `inputs` with shape == `input_shapes[slot]`, no extra fixture inputs. Results: nonlin64 109/109,
  nonlin32 100/100, scatter64 23/23, scatter32 18/18, affine smoke32 48 plans (+8 header-less assigns), smoke64 10 plans (+10),
  affine corpus 3832/3832, maxplus logic (jax/jaxpos x 32/64) 56 records: 0 mismatches; storage is float32 exactly in the 32-bit
  modules and float64 in the 64-bit ones.
- Nonlin smoke call patterns (all 65 sites read or classified): every input comes from `reconstruct`/`lean_array` of the fixture's own
  entry; perturbations are `.copy()` + in-place add or `dict(jin, X=jnp.asarray(xp))` with xp a copy of `fin["X"]` (same shape, NDT);
  GQA/MQA equivalence runs build `np.repeat(...)` K/V of shape (3, n_h, n_k, n_m) that the smoke asserts (L651, L597) equal the mha
  fixture's; cross-hoisted W_Kc/W_Vc substituted into the cross plan are asserted shape-equal (L783); scan-vs-unrolled each uses its own
  fixture inputs; `must_reject` and `_zero_scan_checks` mutate only scan/node tables, never `input_slots`/`input_shapes`/`storage`, so
  their expected ValueError text still comes from node execution (the signature check precedes it but passes); zero-size inputs
  (`unary_empty`, `Ae` shape [0]) compare `(0,) == (0,)`; 0-d scalars (`Sc`, `Eps`) compare `() == ()`. No call pattern found that
  could fail the new assertion.
- grad/jit: `_require_signature` reads only `.shape`/`.dtype` (static on JVPTracer and under jit). Grad through `run_named` exists in
  scatter smoke (L256, L259), nonlin (many), maxplus; those runners pass. vmap/pmap over either entry point: none anywhere
  (`jax.vmap` only at runtime L352 inside a node, and nonlin L6509 over a pure-JAX reference). Under a future vmap a BatchTracer's
  `.shape` excludes the batch axis, so a per-example input is correctly accepted and an explicitly stacked batch correctly refused.
- Lowerers: `lowerAffinePlanPositional` and `lowerAffinePlanNamed` both set `storage := storageKind` and `inputShapes :=
  lowerInputShapes` (tensorSigs by slot in `inputSlots` order, `bindingSlotOutOfRange` if absent). `PlanRec` is constructed only in
  `EvalPlanCodegen.lean` (the two lowerers); `EvalPlanCodegenTest.lean` only consumes it.

## Minor
1. `run_assign` / `_run_node` / `_run_scan_node` bind a caller store with no signature check (`scaling_probe.py` L73 uses `run_assign`).
   Documented in README ("header-less node records carry no signatures"), so not an over-claim; just a third door that still accepts a
   wrong shape with a right dtype.
2. A Python scalar / list input (no `.shape`) now raises `AttributeError` from `_require_signature`; `_require_dtype` already did so
   on `.dtype`, so no behaviour change, but not a clean message.
3. `run_named` does not check that `required_inputs` slots cover `input_slots` (positional checks the count). Lean emits them equal
   (verified above on every generated plan), so only a hand-edited record could leave an input slot `None`; a `required_inputs`
   slot absent from `input_slots` raises a bare `KeyError` at `shapes[slot]`. Duplicate `input_slots` would silently collapse in
   `dict(zip(...))`; the checker never produces one (verified above).

## Not checked
- Did not execute any runner (the nonlin runner uses the generated files); conclusions on it are static (fixtures + code reading of
  call sites). Of the 65 nonlin call sites, lines 2999, 3143, 3227, 3419, 5354, 5527, 5892, 6013, 6122, 6170, 6288, 6455, 6816 were
  classified by their `inp`/`dict(jin, ...)` form and the fixture check, not read line by line.
- Did not rebuild Lean to confirm the encoder claim "a plan whose inputs are all Boolean (or absent) records float64" for plans
  outside the generated corpora (no such fixture is run under float32 in any corpus I inspected).
- Did not run `evalplan_logic_smoke` (it has no entry-point call) or `papers/f32_jax_files/python_mutations.py`.
