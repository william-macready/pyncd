# AGENTS.md — leanncd

## Doing slice work here: two skills

The nondefault checked affine-scan bridge starts at
[`IndexedAffineScanSemantics`](experiments/indexed_execution/IndexedAffineScanSemantics.lean).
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
See [the witness semantics plan](../papers/semantics/categorical_witness_semantics_plan.md)
and [record](../papers/semantics/categorical_witness_semantics_record.md).
The source entry point is `import IndexedSourceSemantics`.
`IndexedSource` wraps whole interfaces in distinct source objects, presents
matched leaves and certified port/coordinate wires with a generated
syntactic congruence, and supplies a quotient category and actual Mathlib
`semantics` functor into `IndexedWitness`. `source_assembly` relates actual
`compose` to wired leaves; `left_eq_triple` and `right_eq_triple` compare both
actual bracketings after explicit inherited transports. See the
[source plan](../papers/semantics/categorical_source_functor_plan.md) and
[record](../papers/semantics/categorical_source_functor_record.md).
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
[ranked operational record](../papers/semantics/categorical_ranked_operational_interpretation_record.md).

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
[operational associativity record](../papers/semantics/categorical_operational_associativity_record.md).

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
[ranked execution record](../papers/semantics/categorical_ranked_execution_record.md).

Typed declaration/read/expression transport is implemented and proved by
`IndexedComponentTransport`, `IndexedComponentTransportExpr`,
`IndexedComponentTransportEval`, and `IndexedComponentTransportTest` in
`experiments/indexed_execution/`. They belong only to the non-default
`IndexedExecutionExperiment` target, not the production `LeanNCD` import.
`IndexedComponentTransportProbe` is the generated test-only copied-computation
consumer used for mutation observations. The explicit experiment entry point
is `import IndexedComponentTransportEval`; see
[component transport execution](../papers/semantics/component_transport_execution_record.md).

Static sealed whole-tensor composition is implemented by
[`IndexedComponentComposition`](experiments/indexed_execution/IndexedComponentComposition.lean).
`compose` returns a matched component; `compose_match` derives all nine
`SourceContractMatch` fields from two local matches and an explicit `Boundary`.
Checked even/odd identities separate retained tensor UIDs, tags and
capabilities. Import `IndexedComponentComposition` after building the
nondefault `IndexedExecutionExperiment` target. No rank, runtime phase barrier,
model gluing or categorical laws are claimed; see the
[composition record](../papers/semantics/component_composition_record.md).

Complete-model restriction/gluing is proved by `IndexedComponentModelInputs`,
`IndexedComponentModelTransport`, and `IndexedComponentModelWitnesses`.
`witnessesEquiv` is rank-independent and retains whole private stores.
`IndexedComponentModelDenotation` derives domain equality and successive
denotation only under explicit `AtMostOneModels` hypotheses for both components;
these hypotheses do not assert existence. Use `import IndexedComponentModelDenotation`
for this API or `import IndexedComponentModelTest` for all seven acceptance cases
and namespace axiom audits. Both belong only to `IndexedExecutionExperiment`,
not the default `LeanNCD` import. See the
[model-gluing record](../papers/semantics/component_model_gluing_record.md).
Rank stitching, execution phases/traces, and categorical laws remain separate.

Implementation slices (Wave C's C0/C1/C2…, and any other plan executed via
subagent-driven-development) have two mechanized steps. Use them rather than
redoing the setup by hand:

| When | Skill | What it covers |
|---|---|---|
| Writing the plan | `.claude/skills/slice-plan/` | task right-sizing; compiling plan code before it ships (`check-snippet.sh`) |
| Executing the plan | `.claude/skills/new-slice/` | worktree creation, stale-base fix, `.lake` sync, plan copy, ledger scaffold |

## Invoking Lake

Always build through the wrapper, passing the target checkout's `leanncd/` directory (primary checkout
or any worktree) and optional Lake targets:

```bash
bash leanncd/scripts/lake-build.sh /path/to/checkout/leanncd [target...]
```

The wrapper runs from inside `leanncd/`, so that checkout's pinned `lean-toolchain` is honoured, and it
uses the absolute Elan `lake` (not on `PATH`). Repository permissions allow its relative and
primary-checkout absolute forms. **Do not hand-roll the invocation.** Running `lake` from the repository
root (no `lean-toolchain` there) resolves the Elan DEFAULT toolchain, not the project's, and can rebuild
and clobber `.lake` package oleans (once overwrote ~109 Batteries oleans in a worktree); a compound
`cd leanncd && lake build` is also rejected by the agent shell harness. Other Lake commands: extend the
wrapper deliberately rather than bypassing it.

### Single-file typechecks: always use the wrapper

**Automatic command-routing rule:** whenever a task requires typechecking exactly one `.lean` file
with `lake env lean`, invoke `leanncd/scripts/lean-file.sh`. This applies to the current checkout and
to every worktree; do not construct a direct `cd <worktree>/leanncd && lake env lean <file>` command
even when it would be shorter.

```bash
bash leanncd/scripts/lean-file.sh \
  /path/to/worktree/leanncd test/Eval/Plan/CompileTest.lean
```

The wrapper accepts exactly one `.lean` file contained in this repository's `leanncd/` checkout in
any worktree. Repository permissions allow relative and primary-checkout absolute invocations, so
the checkout and file can vary without a confirmation prompt while the executable operation
remains fixed. If a task needs multiple files, extra Lean options, or another Lake command, do not
force it through this wrapper; use an existing constrained command or extend the wrapper and its
validation deliberately.

### Mutation testing

For a mutation that is one exact textual replacement in one Lean file, always use
`leanncd/scripts/mutation-cycle.sh` rather than editing, restoring, and rebuilding the file manually.
Pass the target worktree's `leanncd/` directory as the second argument; the wrapper delegates the
unique-match mutation to `mutate-and-build.sh`, verifies an optional hash manifest after restoration,
and runs the same Lake targets again to record the restored pass. It exits successfully only when
the mutation reaches Lake and breaks the build, restoration succeeds, and the restored build passes;
missing/ambiguous strings and other setup refusals fail the cycle rather than counting as mutations.

```bash
bash leanncd/scripts/mutation-cycle.sh \
  'M7 (Boolean reduction identity)' \
  /path/to/worktree/leanncd LeanNCD/Eval/Plan/Check.lean \
  ', reduceId := .bool false }' ', reduceId := .bool true }' \
  Eval.Plan.KernelCheckTest Eval.Plan.KernelDenseTest
```

Two optional flags, given first if used: `--cd <dir>` changes directory before resolving anything
else — equivalent to prefixing the whole command with `cd <dir> &&`, but self-contained, so a
single fixed permission rule covers every worktree instead of needing a literal `cd
<worktree> &&`-anchored rule per worktree; `--hashes <manifest>` runs `shasum -c` against a
pre-recorded manifest (paths resolved relative to `<leanncd-dir>`, same as `<file>`) after
restoration, for stronger evidence than the wrapper's own restore alone.

The repository permissions allow both relative and primary-checkout absolute invocations of this
wrapper so mutation cycles and Lake builds do not require confirmation. If a mutation requires
multiple files, multiple intentional matches, a non-Lake command, or verification beyond build
failure, extend the wrapper for that case instead of using an ad hoc mutate/restore command.
When a plan ships its cycles as a JSON manifest, run them all with
`bash leanncd/scripts/mutation-manifest.sh [--task <id>] [--out <table.md>] [--control end] <leanncd-dir> <manifest.json>`
(`--control end` skips per-entry restored rebuilds for one final control build, ~2.5x faster; see the script header):
each entry goes through `mutation-cycle.sh` unchanged, plus a byte-identical restore check and optional
`expect` strings that must appear in the mutated build's log, proving it broke for the intended reason.
It prints a markdown results table for the close-out record. Schema and duplicate-label checks
cover every manifest entry; file existence and old-string uniqueness are checked only for entries
selected by `--task` and/or label prefixes (all entries without filters). `--check` performs those
checks without building and reports when entries outside the selection were not filesystem-validated,
so post-code manifests can be checked task by task before later tasks' code exists. Validate a
manifest at authoring time with `--check` WITHOUT filters, since a filtered check leaves the other
entries unvalidated. Schema, duplicate-label and selected-file problems are reported in one pass,
in entry order. An empty selection is an error. Optional `task` fields must be strings not starting with `--` and match `--task` exactly;
an unknown task ID reports the manifest's available IDs (or none). The script's header documents the format.

Companions to `--control end`: Python `only` selects fixtures/pins for mutated runs of the two
`*_fast` verifiers, never baselines or controls. Measured gain is small (min-plus 389.7 s to 335.6 s,
explicit-empty 216.3 s to 187.9 s, verdicts identical): baseline, final control and per-process
startup dominate, so do not expect more from further `only` work. `python3
leanncd/scripts/mutation-impact.py --repo <checkout> --since <git-rev>` (or `--files <path>...`)
reports advisory impact; UNKNOWN entries still need running, UNMATCHED files (a non-doc file no entry
depends on, e.g. a runner script) mean the selector cannot say, and no gate is skipped.

The controlling session should invoke mutation cycles directly rather than delegating the shell
command to a subagent: subagent permission scope is loaded from the creator session's worktree,
which may predate these allow rules even when the target implementation worktree contains them.

For buffer fixture observations hidden behind library proof failures, run
`python3 leanncd/scripts/buffer-fixture-probes.py <leanncd-dir> <evidence-dir>`.
It refreshes `Semantics.PlanReuseTest`, extracts definitions and fixture expressions into
fresh namespaces, proves unmutated copy parity, and applies the existing manifest substitutions
only to those copies. No production definition or proof is changed or admitted. It requires
the intended fixture/consumer failure and a clean copied control afterward, and checks source
hashes. These are component observations (plus an isolated `R.dead` consumer), not whole
mutated executor runs; the production manifests remain separate evidence.

**`lake env lean <file>` does not rebuild the file's dependencies — it only typechecks that one
file against whatever `.olean`s already exist.** If you edit module `A.lean` and then run
`lake env lean` on a file `B.lean` that imports `A`, `B` is checked against `A`'s STALE `.olean`
from before your edit — you can get a clean pass, or a failure that references A's old behavior,
either way silently wrong. Real incident: editing `Check.lean` to wrap an error constructor with
extra context, then running `lake env lean test/…/GraphCheckTest.lean` (which imports `Check.lean`)
showed the *old*, unwrapped error value on the first attempt — not because the test was wrong, but
because `Check.lean`'s `.olean` hadn't been refreshed yet. Fix: `lake build <TheModuleYouEdited>`
(e.g. `lake build LeanNCD.Eval.Plan.Check`) before `lake env lean`-checking anything that imports
it. When in doubt, `lake build` the whole project — the cost is proportional to what actually
changed, not a full rebuild, once `.lake` is already warm (see the cold-build note below).

## New worktree / fresh checkout: don't cold-build Mathlib

This project depends on Mathlib (thousands of files). A `lake build` from a
checkout that has never been built compiles Mathlib from source, which can
take several hours — even though `.lake/packages` (the source fetch) may
already be present, `.lake/build` (the compiled `.olean`s) starts empty.

**Do not do this by hand — run the script.** From inside a newly-created
worktree (after `EnterWorktree`, which the script cannot do for you):

```bash
bash .claude/skills/new-slice/prepare-worktree.sh --plan <plan-path>
```

It finds the fullest donor checkout, rsyncs its `.lake`, and then *verifies*
the result is ≥95% built before declaring the worktree ready — plus it
fast-forwards the branch to local `main` (see the stale-base trap below) and
scaffolds the SDD ledger. See `.claude/skills/new-slice/SKILL.md`.

If you ever do need to sync manually, the counts to compare are:

```bash
git worktree list   # candidate checkouts
find <candidate>/leanncd/.lake/packages/mathlib/.lake/build/lib -name "*.olean" | wc -l
find <candidate>/leanncd/.lake/packages/mathlib/Mathlib -name "*.lean" | wc -l  # total to compare against
rsync -a "<candidate>/leanncd/.lake/" "./leanncd/.lake/"
```

Note the source path is `.lake/packages/mathlib/Mathlib`, **not**
`leanncd/Mathlib` — the latter does not exist and silently counts 0, which
makes a completely unbuilt checkout look "complete" by comparison.

**Use plain `rsync -a`, not `--info=progress2` or other GNU-rsync-only flags.**
macOS ships `openrsync` (protocol 29) by default, not GNU rsync — passing a
flag it doesn't recognize causes it to print usage and silently copy nothing,
while still exiting 0. Check `rsync --version` if unsure; don't trust a
"completed, exit 0" report alone — verify the `.olean` count in the
destination afterward.

After syncing, run `bash leanncd/scripts/lake-build.sh <checkout>/leanncd` — it will only need to compile the
handful of `LeanNCD`-specific modules (and whatever the new worktree's edits
touch), typically well under a minute instead of hours.

## New worktree: the stale-base trap

`EnterWorktree` branches from `origin/<default-branch>`, **not** from local
`main`. This repo's local `main` routinely runs far ahead of `origin/main`
(it is never pushed unless asked), so a new worktree silently starts on
stale code — and every edit you make is against the wrong base.

This has been hit repeatedly and was always caught by eyeballing `git log`,
never by tooling. `prepare-worktree.sh` (above) now fast-forwards for you and
refuses to proceed if the branches have genuinely diverged. If you set a
worktree up by hand instead, check `git status -sb` / `git log --oneline -3`
against local `main` **before** making any edits.

## Intent Layer

> TL;DR: LeanNCD formalizes the category-theoretic core of pyncd (a "math tower": `St`/`Br` in
> `Base/`, meeting a computable pipeline: `DSL/` parses+routes, `Eval/` gives reference semantics,
> `Bridge/` proves the two agree, `Acset/` mirrors Python's CSV schema). Start at Entry Points,
> check Subsystems for deep dives.

## Purpose
Owns: the Lean 4 formal verification of pyncd's category-theoretic model (a separate lakefile/toolchain subproject within the pyncd repo, not a standalone git repo).
Does not own: the Python implementation (`../data_structure/`, `../acset/`, etc. at the pyncd root) — leanncd mirrors that design in Lean to prove properties about it, it does not execute or replace it.

## Code Map (subsystem-level — see each child AGENTS.md for file-level maps)

### Subsystems

| Area | Location | Description |
|------|----------|-------------|
| Math tower | `LeanNCD/Base/AGENTS.md` | `ColoredPROP`, `St` (affine morphisms), `Br` (free strict SMC), `SizeExpr` |
| DSL + routing | `LeanNCD/DSL/AGENTS.md` | `tl!{...}` parse/elaborate/compile/route pipeline (largest, most active subsystem) |
| Bridge | `LeanNCD/Bridge/AGENTS.md` | `realize`, acset codec + round-trip proofs, DSL/CSV agreement — highest-churn subsystem |
| Evaluation | `LeanNCD/Eval/AGENTS.md` | reference-semantics interpreter + the Portfolio test suite |
| Checked plan backend | `LeanNCD/Eval/Plan/AGENTS.md` | checked, positional plan IR: source compiler, checkers, binary64/binary32 dense workers, adapters, JAX executable phase; tropical sorts, casts and constants (S3b): `papers/semantics/additive_s3b_record.md` |
| Acset schema | `LeanNCD/Acset/AGENTS.md` | row-table schema + CSV text mechanics (mirrors Python `acset/`) |
| Algebra | `LeanNCD/Algebra/AGENTS.md` | algebra-functor signatures (`Algebra`/`TargetActegory`); deliberately no concrete instance yet |
| Semantic explorations | `LeanNCD/Semantics/AGENTS.md` | typed expression/readiness, finite additive collection/models, reference-machine soundness, coordinate-ranked progress, finite termination, and a computable validated reference executor with exact rational primitives via `LeanNCD.Semantics` and default semantic fixtures; Part V slices 1-5 plan layer, including certified bounded full-history scans (`Semantics/Plan/`; not the `Eval/Plan` checked backend); prior spike retains its non-default target |

Small subsystems (no dedicated node — each <170 lines, single-file or near it): `Core/` (`Graded.lean` — `sh_act`/DGraded machinery consumed by `Algebra`; `Weave.lean` — `weave_unique`, itself a deferred sorry), `Mixins/`, `Props/` (`Generic.lean`), `Seam/` (`Adapter.lean` — strictifies `ColoredPROP` onto Mathlib's `MonoidalCategory`/`SymmetricCategory`, fully sorry-free), `Grothendieck/`, `Exec/` (`Uid.lean` — `CompileError` variants, incl. the S3b sort rejections `tropicalNonlin`/`scanStateAlgebraMismatch`/`sortCastUnsupported`, raised from `DSL/`), `Instances/` (`StBr.lean`).

### Downlinks

| Area | Node | What's There |
|------|------|--------------|
| Base | `LeanNCD/Base/AGENTS.md` | `brCancelPoint`/BrNF situation, St hexagon gap |
| DSL | `LeanNCD/DSL/AGENTS.md` | 8-phase pipeline, Track A routing proofs, `readArityOk` gap |
| Bridge | `LeanNCD/Bridge/AGENTS.md` | round-trip Task A-E staging, `wf_topo` history |
| Eval | `LeanNCD/Eval/AGENTS.md` | `LHSSlot.outExtent` sync contract, fail-loud sizing, Portfolio test patterns |
| Eval/Plan | `LeanNCD/Eval/Plan/AGENTS.md` | storage-kind guards, current binary32 boundary, write-geometry exhaustiveness, JAX gates |
| Acset | `LeanNCD/Acset/AGENTS.md` | schema/CSV split from Bridge's round-trip proofs |
| Algebra | `LeanNCD/Algebra/AGENTS.md` | the R=Bool XOR-ring trap |

### Entry Points

| Task | Start Here |
|------|------------|
| Understand overall architecture (two tracks + bridge) | `LeanNCD.lean`'s header doc comment (note: has some stale spots, cross-check against code — see Base/AGENTS.md Pitfalls) |
| UID-keyed semantic binding, finite read-only source execution and correspondence | `LeanNCD/Semantics/Source/Context.lean`, `Source/Admission.lean`, `Source/Schedule.lean`, and `Source/ProgramCorrespondence.lean`; `Source/RawCorrespondence.lean` and `Source/RawSemanticConnection.lean` certify actual successful raw admission and conditional existing-semantic applicability. All reachable through `LeanNCD`; differential diagnostic gates remain separate. `Source/Admission.lean` has a second entry, `admitSourceAffine` (affine/constant write slots and sum-only scatter, S2a; landed, merge 7a551faa), with no raw-parse theorem: see `LeanNCD/Semantics/AGENTS.md` |
| Check or run a Part V reference plan (not `EvalPlan`) | `LeanNCD/Semantics/Plan/Validity.lean` (`checkPlan`), `Plan/Correctness.lean` (`done_correct`) |
| Debug finite resolved source or compare exact shared-fragment results | `LeanNCD/Semantics/Source/Diagnostics.lean` (`Debug.sourceDebug`) and `Source/Differential.lean` (`compareSource`); explicit oracle dependency order and bounded-integer profile, with typed refusals |
| Bounded multi-writer scatter (B5), shape obligations and precision boundaries | `LeanNCD/DSL/Pipeline/Collect.lean`, `LeanNCD/Eval/CollectorShape.lean` (reachable through `LeanNCD` via `Eval.Eval` and plan compilation); native fixtures `test/Eval/Plan/B5NativeTest.lean` / `B5BoundaryTest.lean` / `B5bBoxTest.lean` / `B5cSingleBoxTest.lean`; current evidence `../papers/semantics/additive_b5_record.md` |
| Differential-check a mixed-sort or copy-form Source program (per-tensor sorts) | `test/Semantics/OracleMixedDifferential.lean` (`compareMixedSource`; test-side only, so production never imports the independent rule predictor `test/Semantics/OracleSortRules.lean`); `fourLegParity` needs the stratified Core leg, `threeLegParity` states why it did not run; scope and not-covered list in `../papers/semantics/oracle_sorts_record.md` |
| Check current sorry/proof status authoritatively | `SORRY_INVENTORY.md` (more current than scattered doc comments) |
| Understand the `realize` bridge problem in depth | `realize.md` (companion to `SORRY_INVENTORY.md`) |
| Design history / past decisions | `docs/superpowers/plans/`, `docs/superpowers/specs/` |
| Build the project | `bash leanncd/scripts/lake-build.sh <checkout>/leanncd` (see "Invoking Lake" and the Mathlib cold-build pitfall above) |
| Run the test suite | the same `lake-build.sh` command (Tests is a default target — `lakefile.toml`'s `globs` list elaborates every test module, firing all `#guard`/example/`#print axioms` checks) |
| Indexed Tensor Logic prototype and conditional correspondence | `experiments/indexed_execution/` — non-default `IndexedExecutionExperiment` target; proof-free runners plus separate `IndexedCompositionValidated` and `IndexedCompositionProofAudit` entry modules. `SourceContractMatch` supplies local occurrence/body/priority obligations; closure derives collector fibers. No production imports. Scope and validation: [`categorical_tensor_logic_proof_record.md`](../papers/semantics/categorical_tensor_logic_proof_record.md) |
| Check the JAX-bridge Lean drivers after changing a precision default, storage rule, or `InputSignature` constructor | `bash leanncd/experiments/jax_bridge/check-lean-drivers.sh` — runs the eight drivers' Lean side (no Python); they are outside every Lake target, so `lake build` cannot catch their run-time rejections |
| Experimental/scratch work | `spikes/` — gitignored except thirteen tracked files, all off the default build: `spikes/BrNF.lean` (for its wiring-combinator technique) and the twelve pre-Scatter audit probes (`spikes/Axis*Probe.lean` plus their `.output.txt` captures). The semantic-core prototype lives separately in `LeanNCD/Semantics/` and is checked by the non-default `SemanticCoreSpike` target. ⚠️ The ignore pattern is `spikes/*`, **not** `spikes/` — a directory-pattern ignore short-circuits before per-file `!` negations are consulted for *untracked* paths, so `!spikes/<file>` only works under the `spikes/*` form. `!spikes/BrNF.lean` appeared to work under the old `spikes/` form only because that file was `git mv`'d while already tracked and so never faced the ignore check at all. |
| What the checked-plan backend does NOT support, and the write-geometry/boundary audit of it | `../papers/backend_missing_functionality.md` is the active inventory. `../papers/pre_scatter_backend_audit.md` is the pre-Scatter findings record; its `[snippet]` evidence is the twelve tracked `spikes/Axis*Probe.lean` files, but its scatter boundary is superseded by the shipped S-A/S-B implementation. |
| Scatter/affine-write design and current boundary | `../papers/scatter_affine_lhs_writes.md`. S-A admits top-level scatter; S-B admits positive one-axis affine placement in non-advancing scan-state dimensions for both base and recurrence writes. State writes stay `AssignPlan` compute followed by `StateWriteMap` placement (scatter INTO a scan state keeps the S-B rows; a multi-axis state row is still `multiAxisScatterLhs`). A scatter into step-local scan SCRATCH is `BlockStep.scatter` (single writer per scratch, real sum sort only, multi-axis rows admitted, placed by the shared top-level scatter worker; `../papers/semantics/scan_scratch_scatter_design.md`, record section 35). |
| Feasibility experiments: checked `EvalPlan` -> JAX | `experiments/jax_bridge/` — see its README for runners and exact boundaries. `affineReference` renders real sum-product, max-plus and min-plus assignments and single-axis scans in both precisions (the two tropical directions are ONE descriptor, `TropicalDir` in `Eval/Plan/Executable.lean`: algebra per storage kind, scan-state init, one `JaxRenderProfile.admitsTropical`, wildcard-free matches, so a new direction is compile-guided in Lean, `TropicalDir.all` included via `TropicalDir.mem_all`; the emitter strings and the Python runtime tables are guarded only by the runner and fixtures, `state_init` marker `pos_inf` for min-plus); `run-evalplan-maxplus.py` (max and min-plus, merged by direction) checks Viterbi values and unique-winner gradients, and runs the six Boolean reachability fixtures against the BFS oracle. Its `.maxPlus` render profile preserves explicit Boolean-source cast flags, algebra-specific padding and zero/negative-infinity state initialization; `.booleanReach` (what `renderAffineNode`/`renderScanNode` pass) is a superset that also runs Boolean destinations and Boolean-algebra Iverson factors (static `include` tables) over the real carrier. Default evidence/einsum policies and the default scatter profile (`checkJaxScatterSupport` defaults to `.realOnly`) remain real-only; max rendering is not an executable-evidence claim. Real, max-plus and min-plus Iverson factors are admitted on the affine-reference path (static `include` tables, `where(include, factor_id, reduce_id)`; [slice record](../papers/jax_iverson_lift_record.md); min-plus: [record](../papers/min_plus_jax_record.md)); the einsum candidate path, `realToBool`, outer contextual assignments and multi-axis scans remain refused. Scatter steps run real, max-plus, min-plus and Boolean-destination scatter with plain or Boolean-source reads (`requireJaxScatterSupport` passes `.booleanReach` to `checkJaxScatterSupport` (no closing destination check: the shared policy decides, so a Boolean destination reading Boolean sources renders under the Boolean algebra); the runtime's `_run_scatter_node` folds with `_algebra`'s `reduce_op`/`reduce_id`, shared by both directions; `scatter_mode="fast"` stays real-only; [record](../papers/tropical_scatter_record.md)). Inline unary reads retain the documented unchecked domain precondition. The full 3,832-case affine corpus runner builds `JaxExperiment` plus `Tests`, checks every materialized output eagerly and JIT-checks representatives; data stays in ignored `.cache/`. These are empirical experiments, not production imports. |

### Global Invariants (Contracts)

- **Fail loud, never silently drop semantics** — the intended convention across `DSL/` and `Eval/`: cyclic dataflow, non-injective scatters, nonlinear scatters, inconsistent scan axis orders, unsized axes are all explicit errors, not silent miscompiles or wrong answers. ⚠️ **Read this as "enforced where audited, aspirational where not."** This line previously stated the convention as achieved; the 2026-07-30 audit (`papers/semantic_payload_audit.md`) found **five past violations of it** — `evalScan` panicked on an unsized iteration axis instead of erroring, `brOpOfIdx` mapped any unknown tag to `.contract`, `writeSBr` swallowed CSV encode errors, `checkScatterNonlin` accepted `.recurMorphism` then discarded it, and (historically) `splitNonlins` dropped `rhs.agg`. Wave A closed six findings; **finding #6 (the boundary *decoder* defaults — `realizeStMat` zero-fill, `realizeBrBaseP`, `AcsetCodec`, `realizeSBr`) is still UNAUDITED.** The `splitNonlins` `agg`-drop entry is retained as accurate history — `splitNonlins` is now off-chain (regression-only helper in `Pipeline/Lowering.lean`; the production nonlinearity split happens at the `route` boundary via `physicalizeForRoute`), and the drop is provably vacuous even there (a non-sum `agg` statement has `nonlin = .identity` by construction, so the split never carries a droppable non-sum `agg`) — but it was a real bug at the time of the audit, and its lesson (a split that reconstructs a per-node body must carry every field of the source, not just the ones the split's arithmetic uses) still applies. Treat the convention as a goal to verify, not a guarantee to rely on.
- **Isolate hard proofs, keep load-bearing instances sorry-free (`Br` only)** — `Br`'s core `ColoredPROP` instance is fully proved; its deferred content (`brCancelPoint`) is pushed into the opt-in `Elemental` mixin, never left inside the instance. `St` does NOT follow this pattern — `swap_hexagon_fwd`/`swap_hexagon_rev` (in `St.lean`) are `by sorry` directly inside the `St` instance; see `Base/AGENTS.md`.
- **Doc comments and status docs drift out of date faster than code** — `SORRY_INVENTORY.md` is the closest thing to authoritative, but even it has stale entries (see Algebra/AGENTS.md). Always verify a "sorry-free" or "X sorries remain" claim by reading the actual file, not by trusting a comment or a memory of one.

### Patterns

Use shared validators and typed diagnostics rather than divergent copies.
Read [the detailed patterns](AGENTS_REFERENCE.md#patterns) before changing
shared evaluation rules or parity fixtures. Requirements, examples,
and explicit-f64 coverage live there to limit automatic
context injection. The default element type is binary32 (`f64` is the explicit
spelling): see the last bullet there before writing an eval-based test.

### Global Pitfalls

- **`lake env lean <file>` checks against stale `.olean`s for anything that file imports** — see
  "Invoking Lake" above. `lake build <edited-module>` first, or you may verify a fix against the
  pre-edit behavior without realizing it.
- **`grep sorry` produces false positives constantly in this codebase** — many files have prose doc comments that mention the word "sorry" (e.g. "fully executable, zero `sorry`") without containing one. Always read the surrounding line, don't just count grep hits.
- **The R=Bool XOR-ring trap** (`Algebra/AGENTS.md`) — Mathlib's `Bool` ring instance is XOR, not `(∨,∧)`; `Mat Bool` typechecks but computes the wrong thing.
- **Top-level, inferred, and checked-scan scatter extents must share `LHSSlot.outExtent`** (`Eval/AGENTS.md`) — a real, previously-shipped duplicate-formula soundness bug is fixed; `scatterOutShape`, `scatterOutputShapes`, and checked scan geometry's `scatterDestExtent` adapter now converge on the stride-aligned rule.
- **`brCancelPoint` (`Base/`) is a known-hard, well-scoped open sorry**, not a mystery — it needs a non-bijective gs-monoidal/cospan model; the bijective-wiring approach (`spikes/BrNF.lean`) is proven inadequate. Nothing load-bearing (Bridge/Eval/DSL) depends on it.
- **"Boolean outputs are admitted" ≠ "the backend has a Boolean carrier, or JAX runs them"** — in the checked `Eval/Plan/` backend `ScalarDType.bool` is a semantic algebra/signature tag over the graph's real carrier — `Float` or `Float32` storage (destination selects the algebra; source/destination dtypes need not match; runtime values are NOT validated as 0/1). JAX runs Boolean outputs only under the `affineReference` `.booleanReach` profile, over the real carrier (Boolean destinations and Boolean-algebra Iverson lowering); under tropical (max/min-plus) rendering a Boolean-source (mask-tensor) read is admitted with its checked cast flag. Real, max-plus and min-plus Iverson factors are also admitted on the affine-reference path (static `include` tables, `where(include, factor_id, reduce_id)`); the einsum candidate path (`iversonFactor`), `realToBool` stay refused (a Boolean-destination scatter reading Boolean sources is admitted). See `LeanNCD/Eval/Plan/AGENTS.md` Contracts and `papers/boolean_predicate_output_evalplan.md`.
- **A checked-plan scan `where=` mask can't see the live scan axis** (`lowerMaskPredicate`, `Eval/Plan/Compile.lean`) — its basis is deliberately the statement's non-seeded output axes only, so a mask referencing the scan's own `.iterAt`/`.iterNext` axis densifies that axis to a constant 0 instead of erroring. This means the top-level pyncd `CLAUDE.md`'s "causal masking goes through `softmax(..., where=predicate)`" guidance does not carry over to a scan recurrence in the checked backend — that specific shape compiles and runs silently wrong, not rejected. Tested/documented as an intentional Slice 5 scope limit, not a bug (`papers/predicate_boolean_backend_parity.md`, `backend_missing_functionality.md`'s masks/predicates entry).

### Boundaries

#### Never
- Treat an *untracked* `spikes/*.lean` as stable or reviewed — the directory is gitignored precisely because it's scratch work. The thirteen **tracked** files are deliberate exceptions: `BrNF.lean` and the twelve pre-Scatter audit probes (review-gated evidence for `../papers/pre_scatter_backend_audit.md`, expected to reproduce against their committed `.output.txt`). They remain off the default build and can rot silently — run the relevant explicit check after changing a dependency, rather than assuming a default build covers them.
- Trust a top-of-file doc comment's sorry/status claims without cross-checking `SORRY_INVENTORY.md` and the actual `sorry` occurrences in the file.

#### Ask First
- Attempting to close `brCancelPoint` via the bijective `BrNF` route — this was tried and found structurally inadequate (see `Base/AGENTS.md`); a cospan/gs-monoidal model is the documented next step, a large undertaking.
- Instantiating `TargetActegory _ (Mat Bool) Bool` for boolean/predicate semantics — read `Algebra/AGENTS.md`'s XOR pitfall first.
