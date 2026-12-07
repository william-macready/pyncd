# Tropical and Boolean-source scatter on the JAX bridge: slice record

Slice A: make max-plus AND min-plus scatter, and Boolean-source reads in a scatter compute half, render and run on the JAX
bridge (`affineReference`, ordered mode), in binary64 and binary32. The JAX scatter slice (`papers/semantics/jax_scatter_record.md`)
is the template for the real case; the min-plus slice (`papers/min_plus_jax_record.md`) supplies the `TropicalDir` descriptor
this slice reuses. Base: local `main` after the min-plus record fixes; prototype branch `proto-tropical-scatter`. Written
2026-12-06.

## What landed

Three code commits and one tooling commit, then this documentation commit:

1. Gate: `checkJaxScatterSupport` (`Eval/Plan/Executable.lean`) takes a `JaxRenderProfile` (default `.realOnly`) and forwards it
   to `jaxAssignSupported`; `requireJaxScatterSupport` (`experiments/jax_bridge/EvalPlanCodegen.lean`) passes `.booleanReach`. A
   closing check refuses any non-real destination under every profile. Pins: the block "The scatter gate under each
   `JaxRenderProfile`" in `ExecutableTest.lean`.
2. Runtime and fixtures: `_run_scatter_node` (`evalplan_affine_runtime.py`) seeds the destination with `_algebra`'s `reduce_id`
   and folds `reduce_op(dest[c], v)` in table order; it refuses a Boolean-algebra scatter; `scatter_mode="fast"` stays real-only.
   The Lean fixtures come from one `TropicalDir.all` loop (`tropCases`, `withDir`, `tropCorpus` in `EvalPlanScatterSmoke.lean`).
   `EvalPlanCodegen.lean` inline guards flipped (tropical scatter now renders) plus two appended pins (a real destination reading
   a Boolean source, and the unary-read scatter refusal `JS-T1-05`).
3. Mutation tooling: new manifests `papers/tropical_scatter_mutations.json` (Lean) and
   `papers/tropical_scatter_mutations_python.json` (Python); the driver `evalplan_scatter_smoke.py` asserts each fixture's node
   algebra; the existing scatter, min-plus and legacy manifests were rewritten for the profile-aware gate.
4. This commit: README scatter section, the `leanncd/AGENTS.md` jax_bridge row and global pitfall, the
   `LeanNCD/Eval/Plan/AGENTS.md` JAX node, `leanncd/docs/test_portfolio.md`, dated pointers in superseded records.

Admitted now: real, max-plus and min-plus scatter, with plain or Boolean-source reads (a Boolean source under max/min casts true
to `0.0` and false to `-inf`/`+inf`; under a real destination, `1`/`0`). Still refused: unary-read scatter, contextful scatter
(refused earlier by `checkScatter`), einsum and evidence scatter, Boolean-destination scatter (Lean's compile preflight
`CapabilityError.predicateScatterDest`, and the closing check for a hand-built plan), real source into a Boolean destination.

## Decisions

1. `scatter_mode="fast"` stays REAL-ONLY (owner decision): the vectorised scatter-add is a sum. A tropical fixture under fast mode
   raises `ValueError`, and the driver asserts it.
2. The profile is chosen at the call site: `requireJaxScatterSupport` passes `.booleanReach`; the checker's default stays
   `.realOnly`, so every non-affine caller is unchanged.
3. A closing destination-dtype check refuses any non-real destination under every profile, so widening the profile cannot admit
   a Boolean destination.
4. Boolean DESTINATION scatter is Slice B, not this slice.
5. Reuse, no per-direction code: the runtime uses the one `reduce_op`/`reduce_id` pair `_algebra` already returns for the compute
   half; max-plus and min-plus share every runtime line. The Lean side iterates `TropicalDir.all`. Adding a direction to the
   descriptor therefore adds scatter fixtures with no new scatter code.
6. No `File.lean:NNN` locators in shipped prose; identifiers only.

## Verification summary (observed)

| Check | Result |
|---|---|
| Scatter smoke, binary64 | 19 fixtures (10 base + 9), eager and jit bit-identical to Lean |
| Scatter smoke, binary32 | 14 fixtures (5 base + 9), eager and jit bit-identical to Lean |
| Fast mode on tropical fixtures | asserted to refuse (`ValueError`) |
| Driver direction assertion | `trop_*_max*` is max_plus, `trop_*_min*` is min_plus, the rest real; observed once by hand to fire on a `withDir` that rewrote only `.scatter` (not a manifest entry: neither runner can express it) |
| New Lean manifest `tropical_scatter_mutations.json` | 4 entries (L1-L4), 4/4 observed killed |
| New Python manifest `tropical_scatter_mutations_python.json` | 6 entries (P1-P6), 6/6 observed killed |
| Rewritten `min_plus_jax_mutations_post.json` | 17/17 observed |
| Rewritten `semantics/jax_scatter_mutations_post.json` | 6/6 observed |
| Rewritten `semantics/jax_scatter_mutations_python.json` | 16/16 observed |
| Manifest totals after the slice (`mutation-impact.py` summary) | Lean 874 entries, Python 129 entries (870 and 123 before); by a plain count of `papers/**/*mutations*.json`, 73 Lean manifests with 880 entries and 11 Python manifests with 129 entries (the two definitions differ by one manifest and six entries at the base too; not reconciled) |

The new Lean mutants: L1 (the render path's scatter gate runs under `.realOnly`; killed by `EvalPlanCodegen` guards), L2 (the
render path runs under `.maxPlus` instead of `.booleanReach`, so a real destination reading a Boolean source is refused; first
run SURVIVED, then killed by the new pin), L3 (the closing destination-dtype check deleted; killed by the `ExecutableTest` gate
block) and L4 (the gate ignores its profile; killed by the same block). The new Python mutants: P1 seed `0` whatever the
algebra (killed first by `trop_boolSrc_max`), P2 add instead of the algebra's reduce, P3 fast-mode refusal dropped, P4 Boolean
refusal dropped (weak kill, parked item 4), P5 every non-real algebra folds with `_ordered_max` (killed by `trop_boolSrc_min`
only), P6 the source's zeros become `-0.0` (killed by `trop_zeroCollide_max`). `JS-T1-05` (unary-read scatter) SURVIVED once the gate admitted tropical
scatter, because the end-to-end tropical render guard renders with or without the gate; one pin (`unaryScatterRaw`) fixed it.

## Silently-ignored cells (case x class, read from the code, not run)

R = required or admitted, F = forbidden or refused, S = silently ignored (no gate arm says anything).

| Case | Scatter gate | Assign gate | Scan gate |
|---|---|---|---|
| real | R | R | R |
| max-plus / min-plus | R iff the profile admits tropical | same | same, plus state init by profile |
| Boolean source | R under tropical, Boolean, or real algebra with `admitsBoolean` | same | same |
| Boolean destination | F under every profile (closing check) | `.booleanReach` with Boolean algebra only | as assign |
| contextful | F | F | R |
| unary read | F | F unless `allowUnary` | R |
| Iverson factor | S (`jaxAssignSupported` is `pure ()`; relies on `checkAssign`/`checkScatter`) | S | S |

In the Python runtime the corresponding silent cells are a scatter node carrying `context_pos` (never read: scatter calls
`_run_node` without a slicer or shift) and a Boolean-algebra scatter with a real destination (admitted by the gate under
`.booleanReach`, refused only at run time). The fast-mode scatter-add-count assertion is shadowed in two legacy Python entries.

## Parked (Rule 14; none is needed for the goal)

1. Iverson factor in a scatter compute half: the gate does nothing and relies on `checkScatter`.
2. `context_pos` on a scatter node: the Python runtime never reads it.
3. Real-destination Boolean-algebra scatter: the gate admits it under `.booleanReach`, Python refuses it at run time,
   `checkScatter`'s verdict was not observed.
4. Python mutant P4 (Boolean refusal dropped) is a WEAK kill: the mutant falls into `_check_factors`, whose `ValueError` is raised
   because the driver's hand-built plan keeps tropical read metadata, so only the message check catches it; a well-formed Boolean
   scatter plan would not be refused without the dropped lines.
5. The scatter-add-count assertion is shadowed in `JS-T6-03` and `JS-T6-04` (earlier tropical fixtures fail first).
6. Legacy manifest debt, not caused by this slice: `f32_jax_mutations_post.json` 8/15, `jax_boolean_reach_mutations_post.json` 6/9
   and `jax_scan_mutations_post.json` 8/11 (observed passing out of the entries each lists), and `jax_nonlin_mutations_post.json`
   unrunnable; the failing entries (`J8`-`J14`, `BR-T2-*`, `JS-L-e3`/`e5`/`c1`, all of `jax_nonlin`) expect `EvalPlanCodegen` locators
   already 79 to 240 lines off at the base, so this slice (43 insertions and 10 deletions in that file) cannot have caused it. They
   are left exactly as at the base. Every other remapped entry in those manifests was run with `--control end` and passes.
7. Tropical `fast` mode stays real-only by owner decision.
8. Gradients through tropical scatter are untested.
9. `requireJaxScatterSupport` hard-codes `.booleanReach`: a profile-per-caller choice is not exposed.

## Slice B entry conditions (not started; do not claim)

Boolean DESTINATION scatter on JAX needs, in order: lift `CapabilityError.predicateScatterDest` (`Compile.lean`, `Error.lean`);
flip the pins that assert it in `CompileTest`, `ScatterSurfaceTest`, `DifferentialTest` and `ScanTest`; verify the checked path
against the reference `Combine.bool` collision-OR and unwritten-`0` semantics; then JAX support (the closing destination-dtype
check and the runtime Boolean refusal both come off, with fixtures and mutants).

## Execution results

| Item | Value |
|---|---|
| Execution tokens | not measured per slice |
| Authoring tokens | not measured per slice |
