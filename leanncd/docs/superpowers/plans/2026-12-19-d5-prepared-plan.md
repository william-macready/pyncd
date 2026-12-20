# D5 (reopened): `PreparedPlan` becomes unforgeable by construction

Row: `docs/refactor_program.md` D5 (was PARKED BY MEASUREMENT; reopened by the owner after the park). Path: FULL.
Source: `architecture_review/03-backend-ir.md` P2-9/10/11, corrected by a probe (2026-12-19).

## Decision and why it differs from the parked scope

The park assumed closing the constructor kills `checkPreparedBindings` and ~40 fixtures. Probe result: keep the
independent re-derivation, run it once at construction.

* `PreparedPlan.mk` private; the only public builder is `PreparedPlan.ofParts plan bindings warnings :
  Except PreparedBindingsError PreparedPlan`, which runs `checkPartsBindings` (the old `checkPreparedBindings`
  body, taking the parts instead of a `PreparedPlan`). `checkPreparedBindings` stays as a one-line wrapper.
* `prepareEvalPlan` builds through `ofParts`; a failure is the new `PlanCompileCause.preparedBindings` (the
  compiler-bug channel, like `invalidPlan`), so a bookkeeping bug is still caught by the independent
  `rawPublicationSlots` re-derivation, now at compile time.
* `PreparedPlan.mapWarnings` replaces the struct update in `prepareEvalPlan` (plan and bindings unchanged).
* Not changed (Rule 14, parked): the ~8 boundary re-checks (`pack`/`unpack`/`runPreparedDense` and their binary32
  siblings, the JAX generators, `Executable`) and `Executable`'s `preparedBindingsTied` conjunct. They are now
  redundant but true; removing them is a separate cleanup (S) with its own risk (located-error ordering pins).

## Probe measurements (patch applied by task 1)

`LeanNCD` builds with three files changed (+30/-11). `Executable.lean` needs no edit. Tests and `JaxEmit`: 32
construction sites stop compiling (`CompileTest` 6, `ExecutableTest` 10, `AdapterTest` 8, `EvalPlanCodegenTest` 8)
plus exhaustive matches over `PlanCompileCause` in `OracleSortRules.lean`, `ScanDense32Test.lean` and
`golden/GoldenCapture.lean` (its own copy of `render`).

## Tasks

1. Production + exhaustive matches: apply the probe patch; add the `preparedBindings` arm to the three matches
   above; update the stale `Prepared.lean` doc comments ("constructor is public and stays public",
   "producer-discipline fact") and the Plan AGENTS rows. Verify: `lake build LeanNCD`, then `golden.sh check`.
2. Tests, two shapes. Valid hand-built plans: `PreparedPlan.ofParts … |>.toOption` (a `PreparedPlan` is
   `Option` in the fixtures already). Forged-sidecar fixtures (struct update with a bad `materializedNames`,
   `privateSlots`, `requiredInputs`): the forged value can no longer exist, so each becomes an assertion on
   `ofParts`'s error, with the SAME expected `PreparedBindingsError`; where a fixture also pinned that a door
   (`unpack`, `materializedSignatures`, JAX generators) rejects it, one door pin is kept only if the door can still
   be reached with a hand-built valid plan, otherwise it collapses into the `ofParts` assertion. Every forged
   fixture keeps its donor and its accept-neighbour (the unmodified plan).
3. Gates: `full-build.sh` ALL GREEN; `golden.sh check` EMPTY (3907); `laws-mutants.py` 11/11; live manifests
   (`check-live-manifests.py`, plus whole re-run of any manifest whose `expect` names an edited test file);
   hand mutant: drop the `checkPartsBindings` call from `ofParts` and see the `ofParts` rejection fixtures fail.

## Not done

Boundary re-check removal and the `preparedBindingsTied` conjunct (above); recorded `publishedSlots` (it would
live in the sidecar the check distrusts, so `rawPublicationSlots` stays the only source).
