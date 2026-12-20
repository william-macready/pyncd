# AGENTS.md — leanncd

## Doing slice work here: two skills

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

**Live vs history manifests (D8).** Only the manifests listed in `leanncd/scripts/live-manifests.txt` (scan, JAX
emitter/runtime, f32 scan) are *live*: `python3 leanncd/scripts/check-live-manifests.py` (a step of `full-build.sh`)
fails if any listed manifest's `old` text no longer occurs exactly once, and the impact selector reads only them. Every
other `papers/**/*mutations*.json` is history (frozen evidence of a closed slice; its `--check` may fail). A refactor
that edits text a live manifest anchors on re-anchors that entry in the same commit. `--check` and the gate verify
anchors, and that a `File.lean:LINE:COL` `expect` still names a command's first line, not that a mutant is still killed
(a shifted line landing on a neighbouring command, or a kill that now happens in an upstream test the target imports,
pass the gate): re-run an entry (`mutation-manifest.sh`) after re-anchoring it, and the whole manifest after changing a
test's imports. Keep test modules independent: a target that imports another test module is shadowed by that module's
failures (`Eval/ScanTest` once was, and its pins stopped firing for `Eval/Scan.lean` mutants).

**Law tests (A4).** `test/Laws/LawsTest.lean` holds six cross-cutting laws (α-invariance of `compile`, idempotence of `desugarStateScatter` and
`propagateStepMasks`, scan-axis-order invariance, non-causal refusal, batch-lift commutation, scan split); each throws on a violation or
when it checked fewer cases than its floor. Their mutants (`papers/a4_laws_mutations_post.json`, live) are run with
`python3 leanncd/scripts/laws-mutants.py [A4-L1 ...]`, not `mutation-manifest.sh`: `LawsTest` imports the existing tests, so a mutant
they also catch fails that module first and never reaches the law. A refactor that changes what a law pins edits the law in the same commit.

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
fast-forwards the branch to local `main` (see the stale-base trap below),
neutralises stale `.ilean` files, and scaffolds the SDD ledger. See `.claude/skills/new-slice/SKILL.md`.

**Editor Lean server "crashed ... will not be restarted" on startup** = a `.ilean` in the previous index format left by
a toolchain bump (`Failed to load ilean ...: Lean.Server.Ilean.references: array expected`). `scripts/prune-stale-ileans.py`
owns the rule (stale = not the version the toolchain's own `Init/Prelude.ilean` carries; a stale file becomes an empty
index, so lake rebuilds nothing). `prepare-worktree.sh` runs it; run
`python3 -I leanncd/scripts/prune-stale-ileans.py leanncd` by hand in the primary after a toolchain bump.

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

> TL;DR: leanncd is a Lean 4 implementation of tensor logic. The **executable pipeline**
> (`DSL/` → `Eval/` → `Eval/Plan/` → Dense interpreters and JAX emission) is what runs. Three tracks sit
> beside it and are **not on the execution path**: the categorical presentation (`Base/`, `Bridge/`, `Acset/`
> and the small math directories), the formal semantics tower (`Semantics/`), and the nondefault research
> experiments (`experiments/indexed_execution/`). For a current architectural assessment, the known
> tangles, and a prioritised refactoring roadmap, read
> [`docs/lean_architecture_assessment.md`](docs/lean_architecture_assessment.md) first.

## Purpose
Owns: the Lean 4 implementation of the tensor logic language: surface syntax and elaboration, binding and
scheduling, size/shape inference, the numerical plan IR with its checker, binary64/binary32 dense interpreters,
Lean-written JAX table emission, plus the mechanized models of it (categorical presentation, formal semantics).
A separate lakefile/toolchain subproject within the pyncd repo.
Does not own: the Python implementation (`../data_structure/`, `../acset/`, ...) or the Python runtime that
consumes emitted JAX data (`jax_emit/*.py`).

## Code Map (subsystem-level; see each child AGENTS.md for file-level maps)

### Tracks and subsystems

| Track | Location | Node | Status |
|---|---|---|---|
| Front end, collection, scheduling, routing | `LeanNCD/DSL/` | `LeanNCD/DSL/AGENTS.md` | executable. 12-phase `compile` (`DSL/Compile.lean`); `route` is a side branch feeding `Bridge` only |
| Reference evaluator, sizing, Portfolio suite | `LeanNCD/Eval/` (not `Plan/`) | `LeanNCD/Eval/AGENTS.md` | executable; binary64 oracle (refuses f32 permanently) |
| Checked plan backend | `LeanNCD/Eval/Plan/` | `LeanNCD/Eval/Plan/AGENTS.md` | executable: compiler, checkers, binary64/binary32 workers, adapters. `Executable.lean` (JAX support gate) is outside the `LeanNCD` root and is built by default only through a test |
| Lean-written JAX emission | `jax_emit/` | its `README.md` | nondefault lib `JaxEmit` plus 8 driver scripts outside every target; checked by `check-lean-drivers.sh` |
| Formal semantics | `LeanNCD/Semantics/` | `LeanNCD/Semantics/AGENTS.md`, `Semantics/Plan/AGENTS.md` | **parallel**: no theorem or import runs from the compile pipeline into it (see "What is and is not proved") |
| Math tower | `LeanNCD/Base/` | `LeanNCD/Base/AGENTS.md` | **parallel**: `St`, `Br` (free strict SMC), reached only from `route` through `Bridge` |
| Bridge | `LeanNCD/Bridge/` | `LeanNCD/Bridge/AGENTS.md` | `realize` (type-correctness certificate for `route`), acset codec and its round trip |
| Acset schema | `LeanNCD/Acset/` | `LeanNCD/Acset/AGENTS.md` | row-table schema + CSV mechanics mirroring Python `acset/` |
| Algebra signatures | `LeanNCD/Algebra/` | `LeanNCD/Algebra/AGENTS.md` | classes with no instance |
| Research | `experiments/indexed_execution/` | its `AGENTS.md` | nondefault, ~28k lines, unchanged since 2026-11-14, built by nothing by default |

Small directories without their own node: `Core/` (`Graded`, `Weave`), `Mixins/`, `Props/`, `Seam/` (strictifies `ColoredPROP` onto Mathlib monoidal categories; sorry-free),
`Grothendieck/`, `Instances/` (`StBr`), `Exec/` (`Uid.lean`: `UID`, `FreshM`, and the `CompileError` enum raised from `DSL/`).
`Core`, `Mixins`, `Props`, `Grothendieck`, `Algebra` and `Instances` have no consumer outside the tower itself.

**Build targets** (`lakefile.toml`): default = `LeanNCD` + `Tests`. Nondefault: `CategoricalSpec` + `CategoricalSpecTests` (the
quarantined categorical tower, `route`/`Bridge` and the ACSet/CSV path: B6, decision D1; the files stay at their `LeanNCD/...` paths and
nothing in `DSL`/`Eval`/`Semantics` imports them, so `import LeanNCD` does NOT reach them: build them by name or via the full gate),
`JaxEmit` and `IndexedExecutionExperiment` (the `SemanticCoreSpike` library was retired in B5). **A green default build says nothing about
JAX emission or the quarantined stack**: the one-command gate is `bash leanncd/scripts/full-build.sh` (builds all six libraries, runs `check-lean-drivers.sh`, and runs `python3 leanncd/scripts/check-build-coverage.py`, which proves every tracked `.lean` file is built, imported, a driver, or in `scripts/build-coverage.allow` with a reason). `python3 leanncd/scripts/check-hygiene.py` (also a `full-build.sh` step) is a ratchet over `LeanNCD/`: no new slice/task/finding IDs in comments, no `#eval`/`#guard`/`run_cmd` in library files, no `unseal`/`semireducible`/`unsafe`/`implemented_by`/`extern`; counts are in `scripts/hygiene.baseline` and may only go down (`--update` locks in a reduction, so a deletion commit updates it). There is no CI.

**Shared test fixtures** live in `test/Common/` (`Axes` `ax`, `Tensors` `tensorOf`/`negInf`/`pinf`, `Except` generic `isOk`/`errOf`), all in namespace `TestCommon`: `import Common.X` then `open TestCommon` (or `open TestCommon (name)` on its own line: `open A B (x)` does not parse). Before adding a local copy of one of these helpers, use the shared one. A single-use or differently-typed helper stays local (the five `snap` variants in `test/Semantics/` differ in signature and were left; so were the infinities spelled `ninf`/`posInf`, which several Semantics modules share under those names). The test tree is deliberately one `Tests` library: `Semantics.Source` imports `DSL`, and 18 test modules import across stage groups, so per-stage libraries would not isolate anything (D10 measurement); `JaxEmit` already holds the emit tests.

### What is and is not proved
- Proved and load-bearing: `compile_wellFormed` (every routed DAG is well-typed); the private-constructor evidence discipline in `Eval/Plan/`; the `Semantics` Source/Plan results *about their own languages*.
- The "§8 agreement" theorem (`Bridge/Agreement.lean`) is the acset codec round trip; it does not relate `realize` to execution. `route`/`realize` erase masks, Iverson factors, unary names, sorts, scatter placement and scan bodies.
- `Semantics.Plan` (Part V, Theorem 31.3) is a reference plan language that the compiler does not emit; `Semantics.Source` admits only bare-slot sum einsum (plus an unproved affine entry). Nothing connects either to `Eval/Plan` or to scans.
- About 14 real `sorry`s remain (10 in `Instances/StBr`, 2 `St` hexagons, `brCancelPoint`, `weave_unique`), all in the nondefault `CategoricalSpec` library since B6; none is load-bearing for the executable pipeline. Verify with the actual files, not comments or `SORRY_INVENTORY.md`.

### Downlinks

| Area | Node | What's there |
|---|---|---|
| DSL | `LeanNCD/DSL/AGENTS.md` | the 12-phase pipeline order, collection/B5, state-scatter rewrite, Track A routing proofs |
| Eval | `LeanNCD/Eval/AGENTS.md` | `LHSSlot.outExtent` sync contract, fail-loud sizing, Portfolio test patterns |
| Eval/Plan | `LeanNCD/Eval/Plan/AGENTS.md` | storage-kind guards, binary32 boundary, write-geometry exhaustiveness, scans, JAX gates |
| Semantics | `LeanNCD/Semantics/AGENTS.md` | typed expressions, models, machine soundness, Source admission/correspondence; the differential harness is test-side (`test/Semantics/Harness/`) |
| Base / Bridge / Acset / Algebra | their `AGENTS.md` | `brCancelPoint`/St hexagon gap; codec staging; schema/CSV split; the R=Bool XOR-ring trap |

### Entry Points

| Task | Start Here |
|---|---|
| Understand the architecture, known tangles and the refactoring roadmap | [`docs/lean_architecture_assessment.md`](docs/lean_architecture_assessment.md); section evidence in `docs/architecture_review/` |
| Add a source-language feature or phase | `LeanNCD/DSL/Compile.lean` (phase list), then `DSL/AGENTS.md` |
| Compile/run a program through the checked backend | `LeanNCD/Eval/Plan/Compile.lean` (`prepareEvalPlan`), `Eval/Plan/Adapter.lean` |
| Run the reference evaluator | `LeanNCD/Eval/Eval.lean` (`evalScheduled`); `Eval/Entry.lean` |
| Bounded multi-writer scatter (B5) and its shape obligations | `LeanNCD/DSL/Pipeline/Collect.lean`, `LeanNCD/Eval/CollectorShape.lean`; native fixtures `test/Eval/Plan/B5*Test.lean`; record `../papers/semantics/additive_b5_record.md` |
| Scatter / affine writes, current boundary | `../papers/scatter_affine_lhs_writes.md`; scratch scatter in scans: `../papers/semantics/scan_scratch_scatter_design.md` |
| What the checked backend does NOT support | `../papers/backend_missing_functionality.md` (active inventory) |
| Source semantics, admission, correspondence, differential checks | `LeanNCD/Semantics/AGENTS.md` (entry modules listed there) |
| Check or run a Part V reference plan (not `EvalPlan`) | `LeanNCD/Semantics/Plan/Validity.lean` (`checkPlan`), `Plan/Correctness.lean` (`done_correct`) |
| Emit JAX data and check the Lean drivers after changing a precision default, storage rule or `InputSignature` constructor | `jax_emit/README.md`; `bash leanncd/jax_emit/check-lean-drivers.sh` (the drivers are outside every Lake target, so `lake build` cannot catch their run-time rejections) |
| Indexed categorical experiments | `experiments/indexed_execution/AGENTS.md` |
| Current sorry/proof status | the files themselves (`grep -rnw sorry LeanNCD`, read the line); `SORRY_INVENTORY.md` is a narrative that is known to be partly stale |
| The `realize` bridge problem | `realize.md` (partly historical: its `sorry` status lines are out of date; see `Bridge/AGENTS.md`) |
| Design history and past decisions | `docs/superpowers/plans/`, `docs/superpowers/specs/`; slice records in `../papers/` |
| Build the project | `bash leanncd/scripts/lake-build.sh <checkout>/leanncd` (see "Invoking Lake" and the Mathlib cold-build pitfall above) |
| Run the full gate (all libraries + drivers + coverage) | `bash leanncd/scripts/full-build.sh [leanncd-dir]`; the coverage check alone is `python3 leanncd/scripts/check-build-coverage.py`; the sorry ledger (`scripts/sorry.ledger`, gated by `check-sorry-ledger.py`) must be updated with any `sorry` added or removed, in both directions |
| Check a behaviour-preserving refactor for byte-identity (plans, errors, values, JAX text) | `bash leanncd/golden/golden.sh check` (README in `golden/`); `capture` only for a deliberate behaviour change |
| Run the test suite | the same command: `Tests` is a default target and elaboration fires every `#guard`/`example`/`#audit_axioms` (`Semantics/AxiomAudit`, `Semantics/AxiomAuditTests`) |
| Experimental/scratch work | `spikes/`: gitignored (`spikes/*`) except thirteen tracked files, all off every target: `BrNF.lean` (parked) and twelve pre-Scatter audit probes with captured `.output.txt` (evidence for `../papers/pre_scatter_backend_audit.md`; they can rot silently). The ignore pattern must stay `spikes/*`, not `spikes/`, or the `!` negations stop working for untracked paths |

### Global Invariants (Contracts)

- **Fail loud, never silently drop semantics**: the convention across `DSL/` and `Eval/` (cyclic dataflow, non-injective or nonlinear scatters, inconsistent scan axis orders, unsized axes are explicit errors). It is enforced where audited and aspirational elsewhere. The 2026-07-30 audit (`../papers/semantic_payload_audit.md`) found five past violations; the boundary *decoder* defaults (`realizeStMat`, `realizeBrBaseP`, `AcsetCodec`, `realizeSBr`) are still permissive (15 silent defaults in the codec decode). Treat the convention as a goal to verify.
- **Isolate hard proofs, keep load-bearing instances sorry-free (`Br` only)**: `Br`'s core `ColoredPROP` instance is fully proved; its deferred content (`brCancelPoint`) is in the opt-in `Elemental` mixin. `St` does not follow this: its two hexagon lemmas are `sorry` inside the instance.
- **Contracts live in AGENTS.md and module docs; history lives in the slice records.** Status claims in comments drift faster than code; verify a "sorry-free" or "N sorries" claim in the file.
- **First-failure error order is part of the contract** (101 test assertions pin it): validators may be merged only as an explicit ordered list.
- **Rules against code deterioration** (`docs/design_rules.md`): one owner per decision, no second copy, no silent defaults, no process residue in code, imports point down. Adopted; the reviewer's checklist (section F) is Rule 15 of the root `CLAUDE.md` and applies before every change under `LeanNCD/`.

### Patterns

Use shared validators and typed diagnostics rather than divergent copies. Read
[the detailed patterns](AGENTS_REFERENCE.md#patterns) before changing shared evaluation rules or parity fixtures.
The default element type is binary32 (`f64` is the explicit spelling): see the last bullet there before writing an eval-based test.

### Global Pitfalls

- **`lake env lean <file>` checks against stale `.olean`s for anything that file imports** (see "Invoking Lake"). `lake build <edited-module>` first.
- **`grep sorry` has many false positives** (prose comments mention the word). Read the line.
- **The R=Bool XOR-ring trap** (`Algebra/AGENTS.md`): Mathlib's `Bool` ring is XOR, not `(∨,∧)`; `Mat Bool` typechecks but computes the wrong thing.
- **Top-level, inferred, and checked-scan scatter extents must share `LHSSlot.outExtent`** (`Eval/AGENTS.md`); a shipped duplicate-formula soundness bug is fixed this way.
- **`brCancelPoint` is a known-hard, well-scoped open sorry**: it needs a non-bijective gs-monoidal/cospan model; the bijective-wiring approach (`spikes/BrNF.lean`) is inadequate. Nothing in Bridge/Eval/DSL depends on it.
- **"Boolean outputs are admitted" does not mean a Boolean carrier**: in `Eval/Plan/`, `ScalarDType.bool` is an algebra/signature tag over the real carrier (`Float` or `Float32`); runtime values are not validated as 0/1. JAX runs Boolean outputs only under the `affineReference` `.booleanReach` profile. See `Eval/Plan/AGENTS.md` and `../papers/boolean_predicate_output_evalplan.md`.
- **Scan `where=` masks are step-aware** (`lowerMaskPredicate` takes `contextUids`, binding the enclosing scan axes to the live step; `propagateStepMasks` appends a producer's mask to scan consumers). The older "mask cannot see the live scan axis" limit no longer holds; see `../papers/jax_scan_record.md` and `LeanNCD/DSL/AGENTS.md`.
- **Mutation manifests anchor on exact source text and line numbers**: editing a scan, `Compile`, `EvalPlanCodegen` or `Executable` file (even comments) can orphan entries. Run `scripts/mutation-manifest.sh --check` on the manifests for the touched file. 34 of 87 manifests already fail `--check` (stale anchors / Python-schema); see the assessment §7 Wave 0.

### Boundaries

#### Never
- Treat an untracked `spikes/*.lean` as stable or reviewed. The thirteen tracked files are deliberate exceptions and can rot silently (no build covers them).
- Trust a top-of-file status claim about sorries without reading the file.

#### Ask First
- Closing `brCancelPoint` via the bijective `BrNF` route: tried and found structurally inadequate (`Base/AGENTS.md`); a cospan/gs-monoidal model is the documented next step.
- Instantiating `TargetActegory _ (Mat Bool) Bool`: read `Algebra/AGENTS.md`'s XOR pitfall first.
- Starting any refactor from `docs/lean_architecture_assessment.md` §7 Waves 3-4 without the Wave 0 byte-identity capture and law tests.
