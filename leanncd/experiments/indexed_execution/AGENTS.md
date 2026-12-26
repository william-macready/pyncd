# AGENTS.md — experiments/indexed_execution

Nondefault research target `IndexedExecutionExperiment` (`lakefile.toml`): ~139 modules, ~28k lines of categorical
semantics experiments (witness spans, operational categories, ranked execution, affine-scan histories) built on
`LeanNCD.Semantics`.

**Current:** the full gate builds this library (`scripts/full-build.sh` lists it among its explicit targets, and
`check-build-coverage.py` counts it as a gated library), so a green gate means it compiles at that `main`; the
"unverified" note below is superseded. It is still nondefault, and still no theorem relates it to the compiled
pipeline's floating-point execution (its checked affine-scan interpretation is exact-rational, for a restricted profile).

**Historical status (as of the 2026-12-14 architecture review, `097db840`; see `../../docs/lean_architecture_assessment.md` §8 D7). Dated: read it for the reasoning, not as the present state.**
- Last changed 2026-11-14. Nothing in `LeanNCD/` or `test/` imports it; it is built only by
  `lake build IndexedExecutionExperiment` (not by the default targets `LeanNCD` and `Tests`).
- It is **not** independent of production: `IndexedAffineScanProfile` imports `LeanNCD.Eval.Plan.Scan` and
  `IndexedAffineScanRead` imports `LeanNCD.Eval.Plan.Coordinates`; 15 files import `LeanNCD.Semantics.*`.
  Production scan/coordinate code has changed since its last change, so whether it still compiles at current `main` is
  **unverified** (run `lake build IndexedExecutionExperiment` before relying on it).
- Two `#check`-only audit scripts (`IndexedRankedWitnessAudit`, `...Stage2Audit`) are outside the library glob and are
  run by hand with `scripts/lean-file.sh`.
- It holds the only uses of Mathlib `CategoryTheory` in the repo (actual quotient categories and `semantics` functors).
  No theorem relates any of it to the compiled pipeline.

The material below is the per-entry-point guide that previously sat at the top of `leanncd/AGENTS.md`, moved here unchanged
(except links, which are now relative to this directory).

The nondefault checked affine-scan bridge starts at
[`IndexedAffineScanSemantics`](IndexedAffineScanSemantics.lean).
Its `AffineScan.Profile` certifies actual checked tables for one spatial/time
history, an identity-assignment base, complete successor writes, and real
sum/product reads with f64 storage metadata. It constructs affine admission,
ordered padded footprints, the matched ranked component, and exact rational
whole-history/model/default-execution/categorical interpretations. Actual
external-capture slots (never the history's own slot) and zero-extent history-port metadata are retained. The scan checker,
default source admission and administrative wires are unchanged. This is not
Float `runDenseScan` correctness, arbitrary scan reindexing or padded-gather
fusion. Compiler-example certificates remain separate from this public import.
`IndexedAffineScanNamespaceAudit` checks the complete new API/compiler/test
namespace; its live donor consumers retain model, full-store execution and
categorical meaning rather than just numeric fixture parity.

The additive, nondefault comparison entry point is
`import IndexedRankedWitnessSemantics`. It supplies the ranked operational
target-to-complete-witness functor, rank/provenance-forgetting source functor,
commuting functor diagram, and actual checked/reference domain and full-store
outcome theorems. Rank excludes blocking, not strict failure; private model
stores and both exterior legs are retained. The witness image forgets histories,
failure diagnostics and provenance, and is not claimed faithful or equivalent.
`IndexedRankedWitnessNamespaceAudit` audits all new API/test namespaces using
the standard-only axiom helper. Acceptance and control modules remain solely
under `IndexedExecutionExperiment`; no unranked or arbitrary-frame extension.

The nondefault `IndexedExecutionExperiment` has a denotational entry point
`import IndexedWitnessSemantics`. `IndexedWitness` supplies whole interfaces,
complete-model spans up to span isomorphism, pullback composition and ordinary
category laws, explicit boundary/exterior transports, nested component
coherence through compatible model triples, and injective-left partial maps.
See [the witness semantics plan](../../../papers/semantics/categorical_witness_semantics_plan.md)
and [record](../../../papers/semantics/categorical_witness_semantics_record.md).
The source entry point is `import IndexedSourceSemantics`.
`IndexedSource` wraps whole interfaces in distinct source objects, presents
matched leaves and certified port/coordinate wires with a generated
syntactic congruence, and supplies a quotient category and actual Mathlib
`semantics` functor into `IndexedWitness`. `source_assembly` relates actual
`compose` to wired leaves; `left_eq_triple` and `right_eq_triple` compare both
actual bracketings after explicit inherited transports. See the
[source plan](../../../papers/semantics/categorical_source_functor_plan.md) and
[record](../../../papers/semantics/categorical_source_functor_record.md).
These modules belong only to `IndexedExecutionExperiment`, not production
`LeanNCD`. `IndexedSourceTest` retains strict undefinedness, hidden complete
stores and empty metadata. Observation probes and separate parity modules
are test-only. This witness interpretation does not claim a core identity
computation or event-sensitive process category.

The ranked operational entry point is `import IndexedRankedOperationalSemantics`.
`IndexedRankedOperationalCategory.Target` has an actual Mathlib category of
typed normal arrows modulo fixed-transport, all-input full observation agreement.
Administrative wires preserve inherited state without a core program.
Computations retain ranks, explicit exterior wires and opaque/joined `Origin`
provenance; original certified boundaries are not reconstructed from addresses.
`composition_congruence` derives actual binary execution agreement through
full-state scope lifts and raw exterior gluing. The distinct ranked source
category has a generated congruence, decorated assembly, derived bracket
agreement and a genuine `IndexedRankedOperationalSource.semantics` functor.
Opaque compiled leaves are not silently identified with joined origins.
`Realizes` connects these normal/source arrows to inherited-state histories:
administrative branches execute `runWire`, while computations lift actual local
histories through explicit fresh frames with preserved outside values and ordered
prefixes. `source_history`/`semantics_history` preserve these realizations under
structural frame coherence; successful boundary views are derived, not assumed.
`actualReferenceObservation` retains actual reference execution and every full
`Relation`, including pending occurrences and accumulators. No runner, scheduler,
default budget, witness-source equation or core operator changes.
The test/audit modules remain nondefault; see the
[ranked operational record](../../../papers/semantics/categorical_ranked_operational_interpretation_record.md).

The associative operational entry point is `import IndexedOperationalSemantics`.
`CompleteObservation.Agrees` retains whole ports, validated Option-valued input,
explicit domain/boundary adapters, ordered events, all private availability and
ordered ledgers; its concrete identity/inverse/composition laws are proved.
`BinaryHistory` connects compatible shared-cut splicing to actual binary default
execution. `binary_associativity` reassociates its full-state leaf lifts, and
`actual_nested_histories` instantiates both actual nested constructors without
assuming execution agreement. `nested_observations` additionally retains native
whole-interface metadata. `triple_phases` exposes failure in each leaf or success,
ordered/coincident cuts and both original boundary inputs. Actual reference runs
retain the full `Relation`, including pending occurrences and accumulators.
Budgets are `nA+nB+nC+1`; malformed raw-input validation is not reassociated.
All these modules remain nondefault under `IndexedExecutionExperiment`.
This associativity layer alone claims no event-free core identity or full
process category; see the
[operational associativity record](../../../papers/semantics/categorical_operational_associativity_record.md).

The binary operational entry point remains `import IndexedRankedExecutionSemantics`.
`compositeRankCertificate` constructs a full-footprint composite rank from
both component certificates. `compose_default_phases` proves actual default
`runChecked` upstream-first execution, strict failure and full state/ledger
projections; `reference_default_phases` transfers the shared phase cut to
`Program.Executor.run` and normalized `referenceSnapshots`, including pending
occurrences and accumulators. Inputs are validated and lifted with `liftInput`;
downstream input is obtained from the completed whole upstream boundary.
Empty tensor presence and the composite's own default budget are retained.
No runtime gate, synthetic boundary event, general trace algebra or process
category law is added. These APIs and their acceptance/audit modules remain
nondefault under `IndexedExecutionExperiment`; see the
[ranked execution record](../../../papers/semantics/categorical_ranked_execution_record.md).

Typed declaration/read/expression transport is implemented and proved by
`IndexedComponentTransport`, `IndexedComponentTransportExpr`,
`IndexedComponentTransportEval`, and `IndexedComponentTransportTest` in
`experiments/indexed_execution/`. They belong only to the non-default
`IndexedExecutionExperiment` target, not the production `LeanNCD` import.
`IndexedComponentTransportProbe` is the generated test-only copied-computation
consumer used for mutation observations. The explicit experiment entry point
is `import IndexedComponentTransportEval`; see
[component transport execution](../../../papers/semantics/component_transport_execution_record.md).

Static sealed whole-tensor composition is implemented by
[`IndexedComponentComposition`](IndexedComponentComposition.lean).
`compose` returns a matched component; `compose_match` derives all nine
`SourceContractMatch` fields from two local matches and an explicit `Boundary`.
Checked even/odd identities separate retained tensor UIDs, tags and
capabilities. Import `IndexedComponentComposition` after building the
nondefault `IndexedExecutionExperiment` target. No rank, runtime phase barrier,
model gluing or categorical laws are claimed; see the
[composition record](../../../papers/semantics/component_composition_record.md).

Complete-model restriction/gluing is proved by `IndexedComponentModelInputs`,
`IndexedComponentModelTransport`, and `IndexedComponentModelWitnesses`.
`witnessesEquiv` is rank-independent and retains whole private stores.
`IndexedComponentModelDenotation` derives domain equality and successive
denotation only under explicit `AtMostOneModels` hypotheses for both components;
these hypotheses do not assert existence. Use `import IndexedComponentModelDenotation`
for this API or `import IndexedComponentModelTest` for all seven acceptance cases
and namespace axiom audits. Both belong only to `IndexedExecutionExperiment`,
not the default `LeanNCD` import. See the
[model-gluing record](../../../papers/semantics/component_model_gluing_record.md).
Rank stitching, execution phases/traces, and categorical laws remain separate.
