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
(Update 2026-12-07: Boolean-destination scatter with Boolean sources has since been admitted, Lean side in B1 and JAX in B2:
`papers/boolean_dest_scatter_record.md`, `papers/boolean_dest_jax_record.md`; the closing check and the runtime refusal are gone.)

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

## Slice B entry conditions

Boolean DESTINATION scatter on JAX needs, in order: lift `CapabilityError.predicateScatterDest`; flip the pins; verify the
checked path against the reference `Combine.bool`; then JAX support (the closing destination-dtype check and the runtime
Boolean refusal both come off, with fixtures and mutants). The first three steps are B1, done: see
`papers/boolean_dest_scatter_record.md`. The JAX step (B2) is done: `papers/boolean_dest_jax_record.md`.

## Execution results

| Item | Value |
|---|---|
| Execution tokens | not measured: prescribed reporter returned `no transcript for session f3ef55f0-82b4-45a7-8c37-6170a9050122` on both attempts |
| Authoring tokens | not measured per slice |
| Execution base (`main`) | `cc7563ec392d586ed59d4d284f3e0fcab2427797` |
| Tip before close-out | `855232dd054f85887578e200ae21af8fe80f34d8` |
| Task 1 | `c6bdd3ec280523e9e41567228c01b4d064f8aafc` |
| Task 2 | `6898799b233bb763e7088d1c50b9842d288edbe7` |
| Task 3 | `8304f2077219b64ffb4536b943084022eb6f05cd` |
| Task 4 | `855232dd054f85887578e200ae21af8fe80f34d8` |
| Patch integrity | All four applied unmodified, in order; every staged after-blob and touched-file list matched `tropical_scatter_files/blob_hashes.md` |
| Setup | Mathlib 8101 built / 8094 sources (100%); 492 project oleans; per-worktree JAX 0.10.0, CPU |
| Tool selftests | Lean mutation runner 128 checks passed; Python runner `selftest PASSED`; mutation-impact `PASSED` at setup and Task 4 |
| Baseline B | Exit 0; 10 float64 and 5 float32 scatter fixtures bit-identical eager + jit; fast 8 collision-free + 2 colliding at rtol 1e-12, and 3 + 2 at rtol 1e-05 |
| Task 1 checks | Old tropical-refusal guard search empty; exactly three still-true refusal comments; build exit 0, 8530 jobs, no errors; observed-verdict pins passed |
| Task 2 differential | Exit 0; 19 float64 / 14 float32 bit-identical eager + jit; 81.32 seconds; signed-zero and fast-mode/refusal checks passed |
| Original base line-set output | Both precisions: `missing 1 added 10`; execution stopped under the original check |
| D8 corrected base-preservation check | Both precisions: `missing 1 comma-only 1 new 9`, exit 0; the sole missing base record occurs with one appended separator comma in the regenerated module |
| Reuse R, Task 2 and final Lens B | PASS: one profile-aware scatter gate, two runtime `_algebra` call sites sharing its reduction identity/operator, one direction loop and rewrite use, two precision emit calls, no `minreduce` clone or direction-specific scatter fold |
| Task 3a | Build exit 0, 8528 jobs, 26.23 seconds; V64/V32 exit 0 on reused Task 2 generated modules; manifest applicability checks 4/4, 17/17 and 6/6 selected with unique old strings |
| Tropical Lean manifest | 4/4 PASS; final control PASS (1/1 exit 0); 73.30 seconds |
| Existing scatter Lean manifest | 6/6 PASS; final control PASS (1/1 exit 0); 90.01 seconds |
| Min-plus Lean manifest | 17/17 PASS; final control PASS (1/1 exit 0); 457.62 seconds |
| f32 authorized Lean subset | 8/8 PASS; final control PASS (1/1 exit 0); 132.57 seconds |
| Boolean-reach authorized Lean subset | 6/6 PASS; final control PASS (1/1 exit 0); 116.40 seconds |
| Scan authorized Lean subset | 8/8 PASS; final control PASS (1/1 exit 0); 151.86 seconds |
| Lean restoration | All 49 cycles had byte-identical restoration and expected killers; after each of six runs status showed only the permitted untracked ledger |
| Tropical Python manifest | 6/6 PASS, killed/restored, exit 0 including deferred final controls; 118.59 seconds |
| Existing scatter Python manifest | 16/16 PASS, killed/restored, exit 0 including deferred final controls; 162.68 seconds |
| Python ordering/restoration | Both manifests completed before MC-1; no tracked modification after both runs |
| MC-1 mutant | Exit 1, 68.34 seconds: `AssertionError: trop_boolSrc_min: node algebras ['max_plus'], expected every node min_plus` |
| MC-1 restore, D9 | Original reverse-one-liner anchor failed its assertion; controller restored with the actual closing-brace anchor; executor confirmed empty diff and status only the permitted ledger |
| MC-1 restored differential | Exit 0, 81.49 seconds; regenerated modules replaced mutant output; 19/14 bit-identical and all signed-zero, fast-mode and refusal lines passed |
| Task 4 prose checks | Exact stale-value grep empty, exit 1; new-value hits present; no numeric Lean locators in the four checked prose files |
| AGENTS hook sizes | Global Pitfalls 2992 and plan Pitfalls 2070 characters excluding heading text but retaining its trailing newline; including headings 3011 / 2081 |
| Eight-driver check | Exit 0, 269.80 seconds; `LeanNCD JaxExperiment Tests` built; eight PASS lines listed below |
| G1 full build | Exit 0, no errors, 8990 jobs, 1027.10 seconds; all requested targets supplied: `LeanNCD Tests JaxExperiment SemanticCoreSpike IndexedExecutionExperiment` |
| G2 | Completed Task 3b evidence stands; Task 4 and close-out touch no manifest input; no manifest rerun |
| Per-task reviews | Tasks 1, 2 and 3: no findings requiring a fix; no action |
| Final soundness lens | No new load-bearing findings or silently ignored cell; 306 seconds elapsed |
| Final reuse/drift lens | Reuse R PASS; one P3 stale `renderScatterNode` docstring, adjudicated no action as below; 315 seconds elapsed |
| Review-fix commits | None |
| Measured command wall-time subtotal | 2857.31 seconds; excludes unmeasured setup, baseline, Task 1 build, V64/V32, review durations, and controller STOP waits; not total elapsed execution time |
| Budget reporting | No reviewer reported exceeding 60 turns or 250k context peak; cumulative input tokens unavailable, so no numerical total or cap-compliance claim |
| Planned omissions | Only the explicitly excluded legacy entries/nonlin manifest and parked scope; no required step left skipped at close-out |

Observed final restored scatter output (the signed-zero line appeared in both precisions):

```text
19 float64 scatter fixtures bit-identical to Lean (eager + jit)
tropical signed zero pinned: every written zero cell is +0.0 in Lean's output
fast mode: 8 collision-free fixtures bit-identical to Lean, 3 colliding within rtol 1e-12 (eager + jit); default/ordered traced without scatter-add, fast with it
fast mode: 8 tropical fixtures refused (real-only); boolean scatter destination refused
14 float32 scatter fixtures bit-identical to Lean (eager + jit)
tropical signed zero pinned: every written zero cell is +0.0 in Lean's output
fast mode: 3 collision-free fixtures bit-identical to Lean, 3 colliding within rtol 1e-05 (eager + jit); default/ordered traced without scatter-add, fast with it
fast mode: 8 tropical fixtures refused (real-only); boolean scatter destination refused
```

Step R observed outputs: a single `checkJaxScatterSupport` definition and production call
`checkJaxScatterSupport sigs nodeIndex checked .booleanReach`; gate window has no direction branch.
Direction/algebra references in `Executable.lean` lie outside the gate. `_run_node` and
`_run_scatter_node` each call `_algebra(node, dtype)` once (the literal grep also matches the helper
definition); the scatter body has no direction-specific grep hit. Fixture hits are one
`for d in TropicalDir.all do`, one `(withDir d prog)`, `tropCorpus emit64`, and `tropCorpus emit32`;
`minreduce` has no hit. Both directions share the one placement fold.

Observed driver output:

```text
PASS  EvalPlanSmoke
PASS  EvalPlanAffineSmoke
PASS  EvalPlanAffineCorpus
PASS  EvalPlanAffineSmoke32
PASS  EvalPlanScatterSmoke
PASS  EvalPlanNonlinSmoke
PASS  EvalPlanMaxPlusSmoke
PASS  EvalPlanLogicSmoke
```

### Execution deviations and review adjudication

- D1's controller-regenerated patches were used as supplied, not edited. Task 4 applied cleanly;
  the Task 2 runtime after-blob was exactly `5d2a3f70d473a16ea023a08b2cc850fc98e18010`.
- D8 (controller ruling): raw line comparison counted the final base fixture's newly required
  list-separator comma as a missing/added record. The authorized replacement check proved exactly
  one comma-only difference and nine genuinely new records in each precision; no fixture edit.
- D9 (controller ruling): the plan's reverse-one-liner anchor omitted the closing brace in
  `      | s => s }\n`. The failed restore wrote nothing; the controller inserted the original
  `.assign` arm using the corrected anchor. Source restoration was independently confirmed and
  restored SCATTER regenerated clean fixtures. No manifest was rerun.
- All commits carry the requested Claude trailer plus an additional Copilot trailer, including
  Task 1. Setup used a plain Python exec command to set the required working directory because
  the shell tool has no directory parameter. Measured commands used `/usr/bin/time -p`.
- The first executor-written hook-size measurement command had a Python quoting SyntaxError;
  simple read-only measurements replaced it. No repository code or patch was changed.
- Both final reviewers could not append to the temporary report path. The executor persisted
  their inline results on receipt rather than as findings were discovered. Reports are in
  `tropical_scatter_files/review_*.md`; no-finding reviews contain one line.
- Final Lens B P3: the pre-existing, untouched `renderScatterNode` docstring still describes
  seed zero and addition. Adjudication: no action in this execution; this is not a gate/runtime
  defect, updated primary docs are truthful, patched-file tidying is forbidden and changing this
  manifest-input file would require reruns prohibited on resume. Park a focused docstring correction
  (about 0.5-1 Direct dispatch plus required validation). No load-bearing finding remains.
- G1 was green but not the expected near-no-op: measured 1027.10 seconds. Other observed times
  above replace prototype estimates. Final reuse grep includes the helper definition in addition
  to the required two call sites; this is not a duplicate implementation.
- Primary checkout modifications to `.claude/settings.json` and `papers/course/00-prerequisites.md`
  were never staged, edited, stashed, reverted or committed. No push was performed.
