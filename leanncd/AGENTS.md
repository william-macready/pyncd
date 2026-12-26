# AGENTS.md — leanncd

See the root [Quickstart](../README.md#quickstart) and [support and verification matrix](../README.md#what-is-supported-and-how-it-is-checked).

## Doing slice work here: two skills
Choose the Direct/full process weight before implementation; Direct changes get no plan document.
| When | Skill | Contract |
|---|---|---|
| Planning | `.claude/skills/slice-plan/` | sizing, measured premises, snippet checks, verification budget |
| Preparing a worktree | `.claude/skills/new-slice/SKILL.md` | local-main base, cache sync, stale-index repair; optional plan/ledger |

## Invoking Lake

Run wrappers as `bash <script>`; they are not executable entry points. From the repo root:
```bash
bash leanncd/scripts/lake-build.sh /path/to/checkout/leanncd [target...]
```
The wrapper uses absolute Elan Lake (not on `PATH`) from the target `leanncd/`, honouring its pinned
`lean-toolchain`. Never invoke Lake from the repo root: Elan's default can clobber package oleans.
Use plain, separate shell commands and absolute paths / `git -C`; no compound `cd ... && lake ...`.
For unsupported Lake operations, extend a constrained wrapper deliberately; do not bypass it.

### Single-file typechecks: always use the wrapper

```bash
bash leanncd/scripts/lean-file.sh /path/to/checkout/leanncd test/Eval/Plan/CompileTest.lean
```
Accepts exactly one contained `.lean` file, not multiple files or extra Lean options.
**It does not rebuild imports.** Refresh edited dependencies with `lake-build.sh` before checking
their consumers; donor project oleans also need refreshing against the worktree's sources.

### Mutation testing

```bash
bash leanncd/scripts/mutation-cycle.sh 'label' /path/to/checkout/leanncd LeanNCD/Eval/Plan/Check.lean 'old' 'new' Eval.Plan.KernelCheckTest
bash leanncd/scripts/mutation-manifest.sh [--task <id>] [--out <table.md>] [--control end] <leanncd-dir> <manifest.json>
```
Use `mutation-cycle.sh` for one unique textual replacement: success requires a mutated build failure,
byte restoration and a passing control. Setup failures are not kills; `--hashes <manifest>` adds a
restoration hash check; `--cd <dir>` fixes relative-path resolution. Broader mutations need a deliberate wrapper extension.
Manifest `expect` strings must occur in the mutated log; `--control end` uses one final control.
`--check` validates without building; authoring checks run without filters. Filtered checks validate
only selected files/anchors; empty selections and invalid task IDs fail. See the script header for schema.
Only `scripts/live-manifests.txt` entries are live; other `papers/**/*mutations*.json` are history.
Re-anchor live entries in the same commit, re-run each changed entry, and run the whole manifest
after changing test imports. Anchor validation is not proof of a kill: upstream test failures can shadow pins.
Located Lean `expect` source lines and columns are pinned in `scripts/live-expects.json`.
After reviewing re-anchors and rerunning affected mutants, refresh with
`python3 leanncd/scripts/check-live-manifests.py --update-expects`. Identical lines still need runtime checks.
Every other (free-text) Lean `expect` must occur whole in a tracked `.lean` under `leanncd/test`, `LeanNCD`,
`jax_emit` or `experiments` (>= 12 characters, <= 20 occurrences) or be listed with a class
(`diagnostic`/`rendered`/`token`) and reason in `scripts/live-expect-text.allow`; a `token` (short or common
string) must occur in a `.lean` its reason names; a dead allow entry fails.
Keep test modules independent; run mutation shells in the main session (subagent permissions can be stale).
Law mutants use `laws-mutants.py`, not `mutation-manifest.sh`; update a law when its contract changes.
`python3 leanncd/scripts/buffer-fixture-probes.py <leanncd-dir> <evidence-dir>` checks isolated copied fixtures/consumers,
with parity, source hashes and restored controls; it is not a whole mutated executor run.
`python3 leanncd/scripts/mutation-impact.py --repo <repo> --since <rev>` is advisory: UNKNOWN/UNMATCHED never authorize skipping gates.

## New worktree / fresh checkout: don't cold-build Mathlib

Create an isolated worktree from **local `main`**, then run from that worktree:
```bash
bash .claude/skills/new-slice/prepare-worktree.sh
```
Use `--plan <repo-relative-path>` only for plan work. Preparation syncs the fullest donor's `.lake`,
verifies ≥95% Mathlib coverage, repairs stale `.ilean` indexes and preserves branch/origin/tags.
Stop if a build starts compiling Mathlib from source. Manual sync uses plain `rsync -a`, not GNU-only
flags; verify destination oleans against sources in `.lake/packages/mathlib/Mathlib`, not `leanncd/Mathlib`.
Lean-server index crashes: `python3 -I leanncd/scripts/prune-stale-ileans.py leanncd`.
Detached HEAD/foreign origin after editor setup: `bash <repo>/.claude/skills/new-slice/repair-worktree-race.sh <repo>`.

## New worktree: the stale-base trap

`EnterWorktree` uses `origin/<default>`, not local `main`. Preparation fast-forwards to local main
and refuses divergence. Verify branch/base before edits. Never commit owner `.claude/settings*.json`.
Do not overlap builds/mutation runs in one worktree or edit sources during either.

## Intent Layer

The executable path is `DSL/` → reference `Eval/` or checked `Eval/Plan/` → dense workers/JAX data.
Categorical presentation, formal semantics and indexed experiments are separate tracks, not interchangeable executors.

## Purpose
Owns the Lean tensor-logic subproject: parsing, scheduling, sizing, checked plans, numerical workers and models.
Does not own Python `../data_structure/`, `../acset/` or the emitted-data runtime `jax_emit/*.py`.

## Code Map (subsystem-level; see each child AGENTS.md for file-level maps)

### Tracks and subsystems
| Owner / role | Location and guidance |
|---|---|
| Front end; `compileToScheduled`; `route` is a categorical side branch | `LeanNCD/DSL/AGENTS.md` |
| Binary64 reference oracle; refuses f32; sizing and Portfolio | `LeanNCD/Eval/AGENTS.md` |
| Checked compiler, evidence, binary64/binary32 workers, adapters, JAX support | `LeanNCD/Eval/Plan/AGENTS.md` |
| Lean-written JAX tables; drivers outside Lake targets | `jax_emit/README.md`; record signatures: README section Input signatures |
| Specification/differential oracle, not compiler correctness | `LeanNCD/Semantics/AGENTS.md`, `LeanNCD/Semantics/Plan/AGENTS.md` |
| Categorical `St`/`Br`, not numerical execution | `LeanNCD/Base/AGENTS.md` |
| `route` realization and codec round trip | `LeanNCD/Bridge/AGENTS.md` |
| Row schema / CSV mechanics | `LeanNCD/Acset/AGENTS.md` |
| Algebra/target signatures | `LeanNCD/Algebra/AGENTS.md` |
| Nondefault research | `experiments/indexed_execution/AGENTS.md` |

Tower support under `LeanNCD/`: `Core/` (graded/weave), `Mixins/`, `Props/`, `Seam/` (Mathlib adapter),
`Grothendieck/`, `Instances/`; executable UID/freshness/compile errors: `LeanNCD/Exec/Uid.lean`.
Defaults are `LeanNCD` + `Tests`; nondefault libraries are `SemanticsSpec`, `SemanticsSpecTests`,
`CategoricalSpec`, `CategoricalSpecTests`, `JaxEmit`, `IndexedExecutionExperiment` (`lakefile.toml`).
`import LeanNCD` reaches neither specification stack nor `LeanNCD/Eval/Plan/Executable.lean`; a default test reaches the latter.
A plain default build does not exercise Semantics: build `SemanticsSpec SemanticsSpecTests` explicitly.
Both `full-build.sh` and its `--fast` merge gate build the two Semantics libraries and run their audits/differential tests.
No default build certifies all tracks.

### What is and is not proved
`compile_wellFormed` certifies routed typing; checked evidence has private constructors.
`Br`'s core instance is proved; its `brCancelPoint` mixin is deferred. `St`'s hexagon gaps are inside its instance.
Bridge agreement is a codec round trip, not execution agreement; routing erases semantic payload.
Semantics theorems concern its own Source/Plan languages; no theorem ties them to the checked compiler's plans/scans.
Proof gaps belong to nondefault libraries; use the generated sorry ledger, not narrative status claims.

### Entry Points
| Task | Start here |
|---|---|
| Architecture / adopted design rules | `docs/lean_architecture_assessment.md`; `docs/design_rules.md` section F = root `CLAUDE.md` Rule 15 |
| Architecture evidence | `docs/architecture_review/` |
| Checked backend limitations (active inventory) | `../papers/backend_missing_functionality.md` |
| Predicate-output contract record | `../papers/boolean_predicate_output_evalplan.md` |
| Scatter boundary audit (historical snapshot) | `../papers/pre_scatter_backend_audit.md` |
| Routed payload audit (historical snapshot) | `../papers/semantic_payload_audit.md` |
| Source compilation / checked execution / reference | `LeanNCD/DSL/Compile.lean`; `LeanNCD/Eval/Plan/Compile.lean` (`prepareEvalPlan`), `LeanNCD/Eval/Plan/Adapter.lean`; `LeanNCD/Eval/Entry.lean` |
| Shared test fixtures | `test/Common/` (`Axes.ax`, `Tensors.tensorOf/negInf/pinf`, `Except.isOk/errOf`); `import Common.X`, `open TestCommon`; differently typed/single-use helpers stay local |
| Full gate (all libraries, quarantine boundaries/targets, drivers, coverage, live manifests (anchors and free-text expects), hygiene, sorry ledger, axiom-audit coverage, sort and construction fences; native build and static checks only, it prints what it does not cover: golden identity and JAX execution are separate commands) | `bash leanncd/scripts/full-build.sh <leanncd-dir>` |
| Semantics specification and independent oracle (nondefault) | `bash leanncd/scripts/lake-build.sh <leanncd-dir> SemanticsSpec SemanticsSpecTests`; both full/fast gates run them |
| Coverage / hygiene / sorry census | `python3 -I leanncd/scripts/check-build-coverage.py <leanncd-dir>`; `python3 -I leanncd/scripts/check-hygiene.py <leanncd-dir>`; `python3 -I leanncd/scripts/check-sorry-ledger.py <leanncd-dir>`; `python3 -I leanncd/scripts/check-axiom-audit-coverage.py <leanncd-dir>` |
| Golden identity / deliberate behaviour change | `bash leanncd/golden/golden.sh check`; `capture` only for a marked intentional change |
| Live manifests: anchors, pins and free-text expects (run from repo root) / law mutants | `python3 leanncd/scripts/check-live-manifests.py`; `python3 -I leanncd/scripts/laws-mutants.py` |
| Driver runtime rejections (not caught by Lake) | `bash leanncd/jax_emit/check-lean-drivers.sh` |
| Contracts / history | child nodes; `docs/superpowers/plans/`, `docs/superpowers/specs/`, `../papers/` records |

Stage new `.lean` files before coverage/full gate. Hygiene ratchets process markers, library tests,
escape hatches, sort comparisons and exact wildcard arms; `--update` locks reductions.
A legitimate new open-shape wildcard needs a reviewed baseline bump; closed families name constructors.
Update `scripts/sorry.ledger` for additions **and** removals.

### Global Invariants (Contracts)
- Fail loud; never silently drop semantics. Permissive categorical decoders are not numerical validation.
- Preserve first-failure error order, independent reference value loops and the compiler-output re-check.
- One decision, one owner; imports point down; current contracts live here, history in git/records.

### Patterns

Read [AGENTS_REFERENCE.md#patterns](AGENTS_REFERENCE.md#patterns) for shared validators and source-generated parity fixtures.
The default is binary32; reference-based tests needing binary64 must explicitly spell `f64`.

### Global Pitfalls

- Top-level, inferred and checked-scan scatter extents use `LHSSlot.outExtent` (`LeanNCD/Eval/AGENTS.md`).
- `ScalarDType.bool` is an algebra tag over a real carrier, not a runtime 0/1 validation; JAX admission is separate (`LeanNCD/Eval/Plan/AGENTS.md`).
- Scan `where=` masks bind the live step (`lowerMaskPredicate`, `propagateStepMasks`); see `LeanNCD/DSL/AGENTS.md`.
- Mathlib's `Bool` ring is XOR, not `(∨,∧)`; `Mat Bool` can typecheck with wrong semantics (`LeanNCD/Algebra/AGENTS.md`).

### Boundaries

#### Never
- Treat untracked `spikes/*.lean` as reviewed/stable; tracked probes are also off build targets and can rot.
- Change the `spikes/*` ignore pattern to `spikes/`: negated exceptions would stop working.
- Trust prose `sorry` counts; read actual tokens and the generated ledger.
#### Ask First
- Closing `brCancelPoint` by bijective `BrNF`: inadequate; consult `LeanNCD/Base/AGENTS.md` for the cospan/gs-monoidal direction.
- Instantiating `TargetActegory _ (Mat Bool) Bool`: read `LeanNCD/Algebra/AGENTS.md` first.
- Structural refactors from assessment §7 without byte-identity capture and law tests.
