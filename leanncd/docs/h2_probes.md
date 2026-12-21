# H2 implementation evidence

Read-only audit/probes at pinned base `0851f199d85469089c2b69ead2e6dc0bb092b936`.
Only documentation lands; prototype code and build configuration are disposable evidence.

## B. Semantics quarantine probe

<a id="b-semantics"></a>

Pinned base: `0851f199d85469089c2b69ead2e6dc0bb092b936`.
Measured 2026-12-21.

**Question:** can the decided quarantine remove Semantics from the default build
without losing its specification, audit, or compiler-differential coverage from
the mandatory merge/full gates, and what build-time evidence supports doing so?

**Status:** the inventory, four once-only timing runs, and quarantine prototype
are complete. The prototype is validated but **has not landed**.

Relevant rules: C1 (dependency direction), C2/C3 (quarantined specification and role),
D4 (corrected counts), E4 (measure the premise). Assessment section 10 explicitly
protects independent oracle value semantics, traversal proofs, named test modules,
and cross-layer duplicate coverage. No source/test deletion is recommended here.

### B.1. Inventory

Premise corrected: `LeanNCD/Semantics/**/*.lean` contains **60 modules / 12,999
lines**, not approximately 15.8k. Its sibling facade `LeanNCD/Semantics.lean`
adds **one module / eight lines**: **61 / 13,007** including the facade.
Counts include comments and blank lines (`splitlines()`); the 60-module count does
not include AGENTS documents.

The original default `Tests` stanza has **215 explicit globs**, of which **92**
are `Semantics.*`, all matching files under `test/Semantics/`; **11** are harness
modules. There are exactly **92 physical Lean files** under that test directory.
There are **zero** Semantics importers elsewhere under `test/`, and therefore
zero additional default or categorical test globs to move by that criterion.
Of the 92 files, 91 directly import a Semantics module; the remaining
`Semantics.Harness.OracleSortRules` imports production-side syntax instead.

The comment-aware, repository-wide import census scanned Lean files outside
`.lake`, `.git`, environments and dependency directories, including root modules,
experiments and historical `papers` artifacts. It found **136 external files /
255 import edges** naming `LeanNCD.Semantics` or test-side `Semantics`:

| Location | Importing files |
|---|---:|
| `LeanNCD.lean` and `LeanNCD/Semantics.lean` facade | 2 |
| `test/Semantics/` | 91 |
| `experiments/indexed_execution/` | 36 |
| historical `papers/semantics/` Lean artifacts | 7 |

The facade is not an independent production consumer. Excluding that facade,
**zero production modules under `LeanNCD/` outside `Semantics/` import it**.
The root `LeanNCD.lean` re-exports it. No non-Semantics test module imports it.
The complete [module inventory](#b-module-inventory) and
[external importer list](#b-external-importers), including every experiment and
historical importer, are embedded in Appendix A.

Exactly three direct outgoing LeanNCD dependency edges leave the source tower:

| Semantics owner | Imports |
|---|---|
| `Source/Adapter.lean` | `LeanNCD.DSL.Pipeline.Structural` |
| `Source/Carrier.lean` | `LeanNCD.DSL.Ast` |
| `Types.lean` | `LeanNCD.Exec.Uid` |

Other dependencies are Mathlib and Aesop. All three are downward dependencies
from the specification to production syntax/resolution; none imports `Eval`,
Bridge, categorical modules, tests, harnesses, or experiments. The complete
[outgoing dependency list](#b-outgoing-dependencies) is embedded in Appendix A.

**Carrier premise corrected:** `sourceInputBindingAt` and `runSourceAt` are in
`LeanNCD/Semantics/Source/Schedule.lean`; `SourceCause.sortSelection` is in
`LeanNCD/Semantics/Source/Adapter.lean`. Their `Oracle.Carrier` /
`Oracle.SelectionError` consumer relationships are real, but entirely **inside
the Semantics specification**, not the production compiler/evaluator. Keep
Carrier with that tower; no API removal or namespace renaming is needed.

### B.2. Baseline non-import references and gate implications

| Surface | Observed state / later quarantine obligation |
|---|---|
| `lakefile.toml` | Defaults `LeanNCD` + `Tests`; six libraries total. `LeanNCD` has its implicit root, not an explicit recursive Semantics glob. Move the 92 explicit test globs and remove the root re-export; keep file paths/module names. |
| B6 model | `CategoricalSpec` has 22 globs; `CategoricalSpecTests` has 24, including the later-added route differential test. Do not copy the dated 23-module figure uncritically. |
| `full-build.sh` | Both fast and full modes build the two categorical libraries. Only full mode builds `JaxEmit` and `IndexedExecutionExperiment`. Both future Semantics libraries must be in both modes because they consume evolving production DSL code. No explicit Semantics string currently occurs here. |
| `check-build-coverage.py` | Generic TOML-driven roots/globs/import closure; labels nondefaults “gated” without checking full-build target membership. It has no hardcoded categorical/Semantics library list. Preserve all-file coverage and separately verify both full-build target lists. |
| `build-coverage.allow` | No Semantics entries. No new exception is warranted: the later libraries must build these files. |
| sorry checker / ledger | Checker scans `LeanNCD`, `test`, experiments, JAX and golden independent of library membership. Ledger still says `SourceRawCorrespondenceTest` is in default Tests; its **10 tokens** remain checked after quarantine, but that prose must change. No source Semantics sorry entry exists. The read-only checker invocation observed **14 files / 34 tokens, all accounted for**. |
| `mutation-impact.py` | Reads libraries and source directories from TOML; resolves transitive imports generically. No literal Semantics special case. Stable paths/module targets avoid re-anchoring unrelated live manifests. Advisory impact never permits skipping gates. |
| hygiene checker / baseline | Scans physical `LeanNCD/`, not default-library membership: quarantine must not exempt it. Seven Semantics baseline rows, **18 process-marker hits**: Fusion 1, FusionCorrectness 1, Adapter 1, Admission 7, Carrier 4, Program 2, Schedule 2. Keep them unchanged for path-preserving quarantine. |
| `golden/` | No literal Semantics references; `GoldenCapture` imports production evaluators/corpora, not Semantics. `golden.sh` explicitly builds `LeanNCD` and production tests before capture. No baseline mutation or recapture was performed. |
| `AxiomAudit` | Imports `Lean` plus `LeanNCD.Semantics`; the umbrella must keep reaching all 60 modules. Namespace-only audit sees imported declarations, not arbitrary modules merely present on disk. Move this module with the gated Semantics tests. |
| `AxiomAuditTests` | Imports AxiomAudit plus **23 test modules**, then audits the expanded Semantics namespace, three strict Source test namespaces, the bounded sorry-waived SourceRawCorrespondenceTest namespace, and two assignUIDs theorem namespaces. Keep the pair and imports together. Private-name exclusion remains. |
| indexed experiments | Nondefault `IndexedExecutionExperiment`, 146 globs. Its 36 direct Semantics importers include imports of `Semantics.AxiomAudit` and semantic fixture modules: the full gate must retain both specification and test libraries, not just source Semantics. |
| `buffer-fixture-probes.py` | Additional script found by the all-scripts sweep: imports/builds `Semantics.PlanReuseTest`, reads PlanRetire/PlanReuse fixtures, and fingerprints source/test Plan files. Stable paths/module names preserve it; do not silently orphan this hand-run probe when renaming libraries. |

`full-build.sh` does **not** itself execute golden or law mutants; those were run
separately after the full gate, as reported in B4.

#### Mutation registry, not filename-derived liveness

Parsed all **200 JSON files** in the inspected repository tree. Recognized
mutation-shaped arrays by entry content (`old`, `new`, and `file` or `targets`),
and included every registry entry regardless of shape. This gives **93 artifacts**:
**26 LIVE**, exactly the paths listed in `scripts/live-manifests.txt`, and
**67 HISTORY**. All 26 registry paths were found.

**Zero of the 26 live manifests names Semantics** in any JSON string field.
**42 historical mutation-shaped artifacts** name a dotted Semantics module or
namespace; **38** have Semantics-named entries in `targets`. Of the 42, 36 have
“mutations” in the filename and six do not (five stage artifacts and one
`evidence.json`). These descriptive filename counts do not determine LIVE/HISTORY.
The earlier “37 history manifests” estimate is not reproduced by this broader,
content-based census; do not silently reuse it or call every historical evidence
array a currently runnable manifest.

Full [LIVE registry membership](#b-mutation-registry) and
[historical artifact paths and counts](#b-historical-artifacts) are embedded in
Appendix A. Matching JSON fields and non-mutation exclusions are retained as
external provenance. No historical anchors were validated or repaired, and no
new manifest/script/lint/mutant was created.

### B.3. Four measurements, once each

Exact wrapper commands, in execution order:

```text
bash /Users/williammacready/code/python/pyncd.worktrees/h2-probe-semantics/leanncd/scripts/lake-build.sh /Users/williammacready/code/python/pyncd.worktrees/h2-probe-semantics/leanncd LeanNCD
bash /Users/williammacready/code/python/pyncd.worktrees/h2-probe-semantics/leanncd/scripts/lake-build.sh /Users/williammacready/code/python/pyncd.worktrees/h2-probe-semantics/leanncd Tests
bash /Users/williammacready/code/python/pyncd.worktrees/h2-probe-semantics/leanncd/scripts/lake-build.sh /Users/williammacready/code/python/pyncd.worktrees/h2-probe-semantics/leanncd LeanNCD
bash /Users/williammacready/code/python/pyncd.worktrees/h2-probe-semantics/leanncd/scripts/lake-build.sh /Users/williammacready/code/python/pyncd.worktrees/h2-probe-semantics/leanncd Tests
```

| Run | Wall seconds | Exit | Output |
|---|---:|---:|---|
| baseline LeanNCD | 52.938860 | 0 | Build completed successfully (18679 jobs). |
| baseline Tests | 72.150515 | 0 | Build completed successfully (19136 jobs). |
| stripped LeanNCD | 29.242306 | 0 | Build completed successfully (18557 jobs). |
| stripped Tests | 5.313032 | 0 | Build completed successfully (18826 jobs). |
| baseline sequential total | 125.089375 | | |
| stripped sequential total | 34.555337 | | |
| observed reduction | **90.534038 (72.3755%)** | | |

LeanNCD-only observed reduction: **23.696555 s**. Tests-stage observed reduction:
**66.837484 s**, subject to the important retained-cache qualification below.

Each timing used inline Python `time.monotonic()` immediately around one wrapper
process, collecting combined stdout/stderr into a persistent log. No persistent
timing script was added. JSON records retain exact argv, cwd, base, exit, duration
and log path. [Timing/output excerpts](#b-raw-output) are embedded in Appendix C;
complete logs are external provenance, not required to interpret the results.
No Mathlib compilation was observed, and no process termination was needed.

#### Cache safety and limitations — do not call Tests fully cold

Resolved build paths were inspected and persisted **before each deletion**.
Only explicit children of this probe's
`leanncd/.lake/build/lib/lean/` beginning `LeanNCD` or `Tests` were eligible.
Each candidate and descendant was checked for containment and symlinks before
Python removed the identified files/tree. No wildcard recursive shell deletion
was used. `.lake/build` as a whole, IR/binary artifacts, other namespaces,
packages, and toolchain caches were not deleted.

| Deletion | Files | `.olean` | `.ilean` | `.trace` | `.hash` | Other retained oleans |
|---|---:|---:|---:|---:|---:|---:|
| before baseline | 740 | 148 | 148 | 148 | 296 | 398 |
| before stripped | 590 | 118 | 118 | 118 | 236 | 398 |

**There is no `Tests*` artifact root.** Actual tests cache under `Semantics`,
`DSL`, `Eval`, etc. Those **398 other oleans were retained**, as explicitly
required by the prefix restriction. Baseline Tests rebuilt 120 modules, including
all 92 Semantics test modules; stripped Tests rebuilt only two modules. Thus the
sequential total compares an initially reused donor test cache with a later,
warmer surviving test cache. The numbers are an observed operational delta,
**not an unbiased cold-test Semantics build-time share**. No extra cold run was
performed and no disallowed namespace was deleted to improve this measurement.

Before/after package-artifact metadata fingerprints are identical over **27,817
files**: **9,255 oleans, 9,255 ileans, 9,307 traces**. This includes **8,805
Mathlib oleans** seeded by preparation. The comparison hashes path, size and
mtime metadata; it is not a claim of per-file content hashing. Packages were
initialized by the required donor sync but untouched by the deletion/build
experiment. Stale-ilean preparation reported zero rewrites.

B6's documented 110.7 s is not a controlled comparator: it used a different
revision and described clearing `.lake/build`, whereas this probe obeyed the
narrower prefix-only deletion limit. Our baseline sequential 125.089 s
is 14.389 s above that historical figure, and our stripped total is 34.555 s;
neither justifies a cross-run speedup claim.

This machine/environment was **not dedicated**. The four measured commands ran
sequentially, but unrelated machine load was not controlled or measured. No
concurrency/resource tuning or resource hacks were applied.

#### Preparation and timing-only configuration

Created the probe from the exact pinned hash, not moving `main`. The existing
`prepare-worktree.sh --base 0851f199d85469089c2b69ead2e6dc0bb092b936`
normally copies differing local settings and marks them skip-worktree. Its
permission-copy/index block alone was omitted **in memory**, invoking the
remaining script body with its original `$0` and probe cwd. This was a
**conservative, self-imposed deviation**, not a requirement of the ground rule:
that rule forbids **committing** settings, not the normal preparation copy.
No on-disk script or settings was edited. Preparation reported donor sync
8,805/8,785 Mathlib oleans/sources, project cache present, stale indexes rewritten
0, repair clean, exit 0. No timings were rerun because of this deviation.

The timing-only configuration changed only:

- `leanncd/LeanNCD.lean`: remove its single `import LeanNCD.Semantics`.
- `leanncd/lakefile.toml`: remove 92 Semantics test globs (51 physical lines).

That timing-only state was **two files / 52 deleted lines**, no added lines.
Defaults remained `LeanNCD` + `Tests`; no new library or gate change existed.

### B.4. Quarantine prototype

The prototype follows the B6 shape without moving or renaming any source/test:

- `SemanticsSpec`, nondefault, `globs = ["LeanNCD.Semantics.*"]`: **61 modules**
  including the facade. Lean 4.37's `Lake.Glob.andSubmodules` confirms that `.*`
  includes the named module as well as descendants.
- `SemanticsSpecTests`, nondefault, `srcDir = "test"`: the **same 92 globs in the
  same order** formerly in `Tests`, including all 11 harness modules and both
  `Semantics.AxiomAudit` / `Semantics.AxiomAuditTests`.
- `defaultTargets` remains exactly `["LeanNCD", "Tests"]`; default Tests now has
  **123** globs. `LeanNCD.lean` no longer imports the Semantics facade.
- Both actual branches of `full-build.sh` name both specification libraries,
  alongside the two categorical libraries. This deliberately keeps the
  independent differential oracle in the merge-hook gate, not only a
  stage-boundary build.
- Coverage derives ownership and nondefault labels from those TOML stanzas:
  no hardcoded second library registry or new lint was added. Its docstring now
  explicitly documents SemanticsSpec coverage.
- Root/Semantics AGENTS contracts describe the nondefault entry points and
  corrected Carrier ownership. The sorry ledger changes membership prose only:
  SourceRawCorrespondenceTest's 10-token bound is unchanged.

Prototype delta against the pinned base:

| File | Added lines | Deleted lines |
|---|---:|---:|
| `leanncd/AGENTS.md` | 5 | 3 |
| `leanncd/LeanNCD.lean` | 0 | 1 |
| `leanncd/LeanNCD/Semantics/AGENTS.md` | 13 | 6 |
| `leanncd/lakefile.toml` | 14 | 4 |
| `leanncd/scripts/check-build-coverage.py` | 1 | 0 |
| `leanncd/scripts/full-build.sh` | 6 | 4 |
| `leanncd/scripts/sorry.ledger` | 1 | 1 |
| **Total: 7 files** | **40** | **19** |

This is the diff algorithm's physical-line count, not the number of relocated
glob entries: most of the original 92-glob block is recognized as unchanged
context between the added stanzas. No executable/proof body or test guard was
edited. No imports in indexed experiments, historical artifacts, or other tests
needed changing.

**Fixes required:** no compile failure or golden change occurred. The measured
premise corrections were the source/test counts, Carrier's specification-only
consumers, and the history-artifact census. The directly related node/ledger
wording was corrected in the prototype. No source-pin baseline was refreshed.

The preserved prototype patch is **15,031 bytes**,
SHA-256 `684c2ef03b9b642ac5c925defd65c835208d2d0959f360b320d2ad1eac4540ba`.
`git apply --check --reverse` succeeded against the final prototype at the
pinned base. The patch is external provenance; the complete configuration
changes, counts, coverage loss and gate outputs are described here.

#### Executed commands

All commands ran with cwd equal to the probe root. Existing wrappers were
used; no direct Lake invocation was introduced. Their scratch was confined to
the probe via `TMPDIR=<probe>/.h2-probe-runtime`; the full run also used
`DRIVER_OUT_DIR=<probe>/.h2-probe-runtime/full-drivers`. Durable wrapper outputs
and full/fast per-step logs were copied into the session evidence directory.

```text
bash /Users/williammacready/code/python/pyncd.worktrees/h2-probe-semantics/leanncd/scripts/full-build.sh /Users/williammacready/code/python/pyncd.worktrees/h2-probe-semantics/leanncd
bash /Users/williammacready/code/python/pyncd.worktrees/h2-probe-semantics/leanncd/golden/golden.sh check
python3 /Users/williammacready/code/python/pyncd.worktrees/h2-probe-semantics/leanncd/scripts/check-live-manifests.py
python3 -I /Users/williammacready/code/python/pyncd.worktrees/h2-probe-semantics/leanncd/scripts/laws-mutants.py
bash /Users/williammacready/code/python/pyncd.worktrees/h2-probe-semantics/leanncd/scripts/full-build.sh --fast /Users/williammacready/code/python/pyncd.worktrees/h2-probe-semantics/leanncd
```

The full gate ran to its end first. Golden was EMPTY before continuing. The last
fast gate ran after the laws restored their edited sources, both to exercise the
actual merge-gate branch and to refresh restored project artifacts. Unrelated
builds could run during verification; these are verification durations, not
additional controlled benchmark runs.

#### Actual full/fast gate outputs

<a id="b-gate-outputs"></a>

Full wrapper: **exit 0, 214.438467 s**.

```text
  build-coverage   PASS              0s
  manifest-selftest PASS              8s
  live-manifests   PASS              1s
  hygiene          PASS              1s
  sorry-ledger-selftest PASS              0s
  sorry-ledger     PASS              1s
  lake-build       PASS            119s
  lean-drivers     PASS             68s
  sort-fence       PASS             16s
ALL GREEN
```

Restored-tree fast wrapper: **exit 0, 40.399768 s**.

```text
  build-coverage   PASS              1s
  manifest-selftest PASS              8s
  live-manifests   PASS              1s
  hygiene          PASS              0s
  sorry-ledger-selftest PASS              0s
  sorry-ledger     PASS              2s
  lake-build       PASS             14s
  sort-fence       PASS             15s
ALL GREEN
```

The full run's individual gates reported:

```text
553 tracked .lean files: 477 named by a lib, 56 imported only, 8 run by check-lean-drivers.sh, 12 allow-listed, 0 unexplained
  lib LeanNCD                      default  1 files
  lib Tests                        default  123 files
  lib SemanticsSpec                gated    61 files
  lib SemanticsSpecTests           gated    92 files
  lib CategoricalSpec              gated    22 files
  lib CategoricalSpecTests         gated    24 files
  lib JaxEmit                      gated    8 files
  lib IndexedExecutionExperiment   gated    146 files
mutation-manifest selftest: 138 checks passed
live manifests: 26 listed, 26 green, 0 failing; 62 history manifests not examined
hygiene OK: 122 baselined hits in 44 (rule, file) pairs, none new
check-sorry-ledger selftest: PASSED
sorry ledger: 14 files, 34 tokens, all accounted for
Build completed successfully (19549 jobs).
all eight drivers ran clean (Lean side only; the Python/JAX verifiers were not run)
sort fence: 11/11 probes as expected
```

The checker's “62 history” is its documented `*mutations*.json` filename corpus,
not the broader content-recognized historical-artifact census in B2. Those
different denominators must not be conflated.

The library-only AxiomAudit reported **4,361** constants under
`LeanNCD.Semantics`; the test audit reported **6,142** under that namespace, plus
7/77/79 constants in its three strict Source test namespaces and 132 in the
explicitly sorry-waived SourceRawCorrespondenceTest namespace. Its two assignUIDs
theorem audits each reported one constant. The 10-token sorry bound remains in
the separate ledger gate. The audit's private-declaration limitation remains;
none of this is a theorem about production compiler correctness.

The full log explicitly records `Built Bridge.StMatSeamTest (9.4s)`. The seam
stays in `CategoricalSpecTests`; it is not stranded in default Tests or moved
into the wrong library. The indexed experiment also built to completion, including
its imports of semantic audit/test modules.

Separate golden: **exit 0, 85.473361 s**:

```text
== building the modules the capture imports
== lean capture
== JAX drivers
golden check: EMPTY DIFF (3907 hashes)
```

Separate live/source-pin gate: **exit 0**:

```text
live manifests: 26 listed, 26 green, 0 failing; 62 history manifests not examined
```

`scripts/live-expects.json` is byte-unchanged: SHA-256
`ea9094bc190b8c5a13973287abbf9eef958ddcb208e267836da0f5a49314a920`.
No `--update-expects` was applied to the real baseline.

Separate laws: **exit 0, 172.064140 s**, all **11/11 KILLED**:

```text
A4-L1: KILLED (LeanNCD build exit 1)
A4-L2a: KILLED (LeanNCD build exit 0)
A4-L2b: KILLED (LeanNCD build exit 0)
A4-L3: KILLED (LeanNCD build exit 0)
A4-L4: KILLED (LeanNCD build exit 0)
A4-L5: KILLED (LeanNCD build exit 0)
A4-L6: KILLED (LeanNCD build exit 0)
A4-L6b: KILLED (LeanNCD build exit 0)
A4-L6c: KILLED (LeanNCD build exit 0)
A4-L6d: KILLED (LeanNCD build exit 0)
A4-L3b: KILLED (LeanNCD build exit 0)
```

**Important qualification:** the known pre-existing A4-L1 mutated-library build
failure reproduced exactly as `LeanNCD build exit 1`; do not summarize this as
all eleven mutated library builds passing. The law runner still observed its
required violated-law expectation and marked it killed. Source hashes before
and after all eleven mutations match, and the subsequent unmutated fast gate
is ALL GREEN. The pre-existing classification was reported, not independently
re-diagnosed here; this probe observed the quoted status line.

After verification, package metadata still matched the initial fingerprint over
all **27,817 package artifact files**. During measurement and verification, no
Mathlib build, package artifact deletion/rebuild, toolchain-cache edit, golden
recapture, new mutant, or resource hack was used.

### B.5. What default loses, and what merge/full retain

The harness must live in **SemanticsSpecTests**: it imports both the Semantics
specification and the production evaluators. Putting it in source Semantics
would restore an upward dependency; putting it only in a full-only experiment
would lose regression protection from the merge hook.

The saved comment-aware local import-closure calculation gives:

| Invocation / target set | Local files reached | Semantics sources | Semantics test modules | Categorical seam |
|---|---:|---:|---:|---|
| default `LeanNCD` + `Tests` | 180 | 0 | 0 | absent, as already before this probe |
| fast merge gate, six libraries | 379 | 61 | 92 | retained |
| full gate, eight libraries | 533 | 61 | 92 | retained |

These are local Lean-file reachability counts, not assertions about external
package modules or how many cached commands Lake re-elaborates each invocation.
Both wrapper modes were actually run, not merely inferred from the table.

**Default loss list:** every one of the **92** original Semantics module roots
listed in [Appendix A's complete glob block](#b-default-loss) is absent from plain
default Tests. This includes specification proof fixtures, both audits, the
eleven harness modules, and all their numerical/differential/refusal/protocol
checks. They are module roots, not 92 individual assertions. The 123 surviving
default test roots are unchanged. No non-Semantics test importer was found.

The following **13 test modules** directly call the compiler/Semantics
comparison drivers and move out of default execution:

```text
Semantics.SourceDifferentialAlgebraTest
Semantics.SourceDifferentialGeometryTest
Semantics.SourceDifferentialIdentityTest
Semantics.SourceDifferentialNumericalTest
Semantics.SourceDifferentialPolicyTest
Semantics.SourceDifferentialScatterTest
Semantics.SourceDifferentialCorpusTest
Semantics.SourceDiagnosticComparisonTest
Semantics.SourceDiagnosticAdmissionTest
Semantics.SourceDiagnosticNativeTest
Semantics.SourceSortedDifferentialTest
Semantics.OracleMixedValueTest
Semantics.OracleMixedRefusalTest
```

The first suites use `compareSource`, tropical tests use `compareSortedSource`,
and mixed-sort tests use `compareMixedSource`. This inclusive list also names
refusal and injected-protocol checks; it does not pretend every check asserts
successful four-leg value agreement. Mixed non-finite-intermediate cases retain
their documented three-leg/Core-prefix limitation. `SourceDifferentialTest` and
`SourceDiagnosticTest` are aggregate import modules, also among the 92 roots,
not additional direct comparison sites. Exact calls and guard commands are
retained as external provenance; [Appendix B](#b-differential-tests) embeds the
complete per-module code-reference table.

Production-only differential, f32-oracle, bool/tropical-cast, Portfolio and law
tests remain in default Tests. That surviving coverage is not a substitute for
the removed independent Semantics oracle; the merge/full gates retain both.
Neither audit's strictness, independent value loops, test coverage multiplicity,
nor named test-module ABI was reduced.

### B.6. Recommendation, risks, and implementation slices

**GO for the decided quarantine, conditional on both fast/full gates continuing
to include both libraries.** This is justified primarily by a correct ownership
boundary (C1–C3), not by claiming an unbiased 72% build-time share. The operational
timings are useful but cache-qualified; the fully project-cold LeanNCD component
fell by 23.697 s in this once-only measurement. Do not promise that merge builds
get the default-build saving: the fast gate deliberately keeps all Semantics
work and its oracle coverage.

| Slice | Size / process | Contents | Required gates |
|---|---|---|---|
| Path-preserving Semantics quarantine | **M, Direct** | One cohesive change: root/library/test membership and both gate lists; generic coverage ownership; related AGENTS/ledger prose. Use the retained 7-file prototype patch as evidence, not an already-landed change. Do not split out the gates into a later slice. | unchanged-default/92-glob partition and dependency closure; full gate and actual fast gate; strict audit pair; golden EMPTY with drivers; live/source pins unchanged; existing 11 law mutants with the A4-L1 build-exit qualification and restored control; whole-branch review before any real merge |

No separate new L capability is required for quarantine. D2 translation
validation remains an unstarted, separately scoped design question, not part of
this quarantine.

Risks and boundaries:

- Plain default builds intentionally stop running the 92 Semantics modules.
  Users who bypass the merge hook lose that independent oracle/audit protection.
  Document named targets prominently; never silently drop them from fast mode.
- Source/test namespaces remain split across the two specification libraries;
  a name collision can appear only in the tests build. Both gate modes retain it.
- Indexed experiments import Semantics test/audit modules, not just source
  modules. Full mode must retain both specification libraries.
- The raw-source test's 10 existing sorry tokens and the audit's private-name
  limitation remain visible; quarantine must not be described as proving the
  compiler correct or removing the gaps.
- Preserve test paths/names and history artifacts. Assessment section 10
  protects the independent oracle, proofs and intentionally duplicated coverage;
  no source/test removal or consolidation is recommended.
- **Parked side issue, not required for this goal (one small Direct change):**
  `mutation-impact.py` currently adds a wildcard's namespace-root module for `.+`
  rather than `.*`, opposite Lean 4.37's Glob semantics. Coverage is correct;
  the impact tool is advisory, no live manifest names the new Semantics library,
  and neither gate can be skipped on its advice. This pre-existing selector
  issue was measured and not fixed or turned into a new lint here.

### B.7. External provenance

The requested inventories and key timing, gate and error outputs are embedded
in the appendices below. No separate repository data file is required.

Complete wrapper logs, JSON inventories, deletion manifests, package/source
hashes and the prototype patch are retained outside the repository at:

```text
/Users/williammacready/.copilot/session-state/4cca035a-d369-49ef-a137-c4090925297c/files/h2-probes-B/
```

Notable provenance files are `timings-summary.json`, `phase2-prototype.patch`,
`phase2-full-build.log`, `phase2-fast-build.log`, `phase2-golden.log`,
`phase2-live-manifests.log`, `phase2-laws.log`, `inventory.json` and
`mutation-references.json`. These are external provenance paths, not relative
publication links. All conclusions and requested lists travel with this report.

### B.A. Exhaustive pinned inventory

Pinned base: `0851f199d85469089c2b69ead2e6dc0bb092b936`.

#### All 60 modules under LeanNCD/Semantics/

<a id="b-module-inventory"></a>

| Module | Lines |
|---|---:|
| `LeanNCD.Semantics.Collection` | 76 |
| `LeanNCD.Semantics.Completeness` | 184 |
| `LeanNCD.Semantics.ExecutableSelection` | 120 |
| `LeanNCD.Semantics.ExecutableState` | 119 |
| `LeanNCD.Semantics.Expr` | 32 |
| `LeanNCD.Semantics.Interpret` | 68 |
| `LeanNCD.Semantics.Invariants` | 195 |
| `LeanNCD.Semantics.Machine` | 89 |
| `LeanNCD.Semantics.Measure` | 144 |
| `LeanNCD.Semantics.Models` | 96 |
| `LeanNCD.Semantics.Plan.Batch` | 192 |
| `LeanNCD.Semantics.Plan.Correctness` | 225 |
| `LeanNCD.Semantics.Plan.Faults` | 328 |
| `LeanNCD.Semantics.Plan.Fusion` | 290 |
| `LeanNCD.Semantics.Plan.FusionCorrectness` | 213 |
| `LeanNCD.Semantics.Plan.Memory` | 419 |
| `LeanNCD.Semantics.Plan.Run` | 223 |
| `LeanNCD.Semantics.Plan.ScanHistory.Allocation` | 67 |
| `LeanNCD.Semantics.Plan.ScanHistory.Core` | 195 |
| `LeanNCD.Semantics.Plan.ScanHistory.Correctness` | 168 |
| `LeanNCD.Semantics.Plan.ScanHistory.Coverage` | 287 |
| `LeanNCD.Semantics.Plan.ScanHistory.Evaluation` | 118 |
| `LeanNCD.Semantics.Plan.ScanHistory.Model` | 283 |
| `LeanNCD.Semantics.Plan.ScanHistory.Operator` | 37 |
| `LeanNCD.Semantics.Plan.ScanHistory.Plan` | 87 |
| `LeanNCD.Semantics.Plan.ScanHistory.Prefix` | 342 |
| `LeanNCD.Semantics.Plan.ScanHistory.Recurrence` | 35 |
| `LeanNCD.Semantics.Plan.ScanHistory.Schedule` | 140 |
| `LeanNCD.Semantics.Plan.ScanHistory.Validity` | 210 |
| `LeanNCD.Semantics.Plan.ScanHistory` | 1 |
| `LeanNCD.Semantics.Plan.Simulation` | 891 |
| `LeanNCD.Semantics.Plan.Step` | 226 |
| `LeanNCD.Semantics.Plan.Syntax` | 322 |
| `LeanNCD.Semantics.Plan.Validity` | 584 |
| `LeanNCD.Semantics.Plan` | 12 |
| `LeanNCD.Semantics.Program` | 96 |
| `LeanNCD.Semantics.Progress` | 182 |
| `LeanNCD.Semantics.Ranks` | 52 |
| `LeanNCD.Semantics.RationalReference` | 29 |
| `LeanNCD.Semantics.Readiness` | 93 |
| `LeanNCD.Semantics.ReferenceExecutor` | 187 |
| `LeanNCD.Semantics.Soundness` | 112 |
| `LeanNCD.Semantics.Source.Adapter` | 654 |
| `LeanNCD.Semantics.Source.Admission` | 952 |
| `LeanNCD.Semantics.Source.Carrier` | 133 |
| `LeanNCD.Semantics.Source.Context` | 530 |
| `LeanNCD.Semantics.Source.Correspondence` | 130 |
| `LeanNCD.Semantics.Source.Fiber` | 295 |
| `LeanNCD.Semantics.Source.Lowering` | 96 |
| `LeanNCD.Semantics.Source.Permutation` | 265 |
| `LeanNCD.Semantics.Source.Program` | 132 |
| `LeanNCD.Semantics.Source.ProgramCorrespondence` | 286 |
| `LeanNCD.Semantics.Source.Provenance` | 198 |
| `LeanNCD.Semantics.Source.RawCorrespondence` | 699 |
| `LeanNCD.Semantics.Source.RawSemanticConnection` | 307 |
| `LeanNCD.Semantics.Source.Schedule` | 253 |
| `LeanNCD.Semantics.Source.Statement` | 154 |
| `LeanNCD.Semantics.Source` | 14 |
| `LeanNCD.Semantics.Tactics` | 24 |
| `LeanNCD.Semantics.Types` | 108 |

Separate facade: `LeanNCD.Semantics`, 8 lines.

#### All external importer files and exact imported modules

<a id="b-external-importers"></a>

Paths relative to probe root. Includes imports of source and test modules. Facade and root are labelled separately from independent production consumers.

| Importer file | Imported modules |
|---|---|
| `leanncd/LeanNCD/Semantics.lean` | `LeanNCD.Semantics.Readiness`, `LeanNCD.Semantics.Completeness`, `LeanNCD.Semantics.Models`, `LeanNCD.Semantics.Soundness`, `LeanNCD.Semantics.Progress`, `LeanNCD.Semantics.RationalReference`, `LeanNCD.Semantics.Source`, `LeanNCD.Semantics.Plan` |
| `leanncd/LeanNCD.lean` | `LeanNCD.Semantics` |
| `leanncd/experiments/indexed_execution/IndexedAffineScanAccessAgreement.lean` | `LeanNCD.Semantics.RationalReference`, `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedAffineScanCompilerExamples.lean` | `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedAffineScanConstruction.lean` | `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedAffineScanRank.lean` | `LeanNCD.Semantics.Ranks` |
| `leanncd/experiments/indexed_execution/IndexedAffineScanRead.lean` | `LeanNCD.Semantics.Source.Context`, `LeanNCD.Semantics.Interpret` |
| `leanncd/experiments/indexed_execution/IndexedComponentCompositionAssemblyAudit.lean` | `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedComponentCompositionRanks.lean` | `LeanNCD.Semantics.Ranks` |
| `leanncd/experiments/indexed_execution/IndexedComponentModelCycleFixtures.lean` | `LeanNCD.Semantics.Completeness` |
| `leanncd/experiments/indexed_execution/IndexedComponentModelGeometryFixtures.lean` | `LeanNCD.Semantics.Models` |
| `leanncd/experiments/indexed_execution/IndexedComponentModelInputs.lean` | `LeanNCD.Semantics.Models` |
| `leanncd/experiments/indexed_execution/IndexedComponentModelLocalFixtures.lean` | `LeanNCD.Semantics.Models` |
| `leanncd/experiments/indexed_execution/IndexedComponentModelTest.lean` | `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedComponentModelTransport.lean` | `LeanNCD.Semantics.Models` |
| `leanncd/experiments/indexed_execution/IndexedComponentRankedExecutionRankTest.lean` | `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedComponentTransport.lean` | `LeanNCD.Semantics.RationalReference`, `LeanNCD.Semantics.Readiness` |
| `leanncd/experiments/indexed_execution/IndexedComponentTransportProbe.lean` | `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedComponentTransportTest.lean` | `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedCompositionParityTest.lean` | `Semantics.ExecutableReferenceTest`, `LeanNCD.Semantics.Plan.ScanHistory.Core` |
| `leanncd/experiments/indexed_execution/IndexedCompositionProofAudit.lean` | `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedEffectSequencingTest.lean` | `Semantics.ExecutableReferenceTest`, `LeanNCD.Semantics.Plan.ScanHistory.Core` |
| `leanncd/experiments/indexed_execution/IndexedExecutionPrototype.lean` | `LeanNCD.Semantics.RationalReference` |
| `leanncd/experiments/indexed_execution/IndexedExecutionPrototypeTest.lean` | `Semantics.ExecutableReferenceTest`, `Semantics.ExpressionTest` |
| `leanncd/experiments/indexed_execution/IndexedOpenComposition.lean` | `LeanNCD.Semantics.RationalReference` |
| `leanncd/experiments/indexed_execution/IndexedOperationalAssociativityAudit.lean` | `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedRankedOperationalAudit.lean` | `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedRankedWitnessNamespaceAudit.lean` | `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedSourceObservationParity.lean` | `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedSourceObservationProbeTest.lean` | `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedSourceTest.lean` | `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedWitnessCoherenceTest.lean` | `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedWitnessCompositionTest.lean` | `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedWitnessInterface.lean` | `LeanNCD.Semantics.Models` |
| `leanncd/experiments/indexed_execution/IndexedWitnessObservationParity.lean` | `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedWitnessObservationProbeTest.lean` | `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedWitnessPartialTest.lean` | `Semantics.AxiomAudit` |
| `leanncd/experiments/indexed_execution/IndexedWitnessTest.lean` | `Semantics.AxiomAudit` |
| `leanncd/test/Semantics/AxiomAudit.lean` | `LeanNCD.Semantics` |
| `leanncd/test/Semantics/AxiomAuditTests.lean` | `Semantics.AxiomAudit`, `Semantics.ContractTest`, `Semantics.ExecutableReferenceTest`, `Semantics.NativeTest`, `Semantics.PlanCorrectnessTest`, `Semantics.PlanFaultsTest`, `Semantics.PlanFusionCorrectnessTest`, `Semantics.PlanRetireTest`, `Semantics.PlanReuseStorageTest`, `Semantics.PlanReuseTest`, `Semantics.PlanReuseWrapperTest`, `Semantics.PlanRunTest`, `Semantics.PlanScanHistoryOracleTest`, `Semantics.PlanScanHistoryTest`, `Semantics.PlanSimulationTest`, `Semantics.PlanValidityTest`, `Semantics.RankedMachineTest`, `Semantics.ReferenceMachineTest`, `Semantics.SourceBindingBoundaryTest`, `Semantics.SourceBindingUIDTest`, `Semantics.SourceCorrespondenceTransportTest`, `Semantics.SourceProgramIdentityTest`, `Semantics.SourceProgramOutcomesTest`, `Semantics.SourceRawCorrespondenceTest` |
| `leanncd/test/Semantics/CollectionModelTest.lean` | `Semantics.ExpressionTest`, `LeanNCD.Semantics.Models` |
| `leanncd/test/Semantics/ContractTest.lean` | `Semantics.ExpressionTest`, `Semantics.NativeTest` |
| `leanncd/test/Semantics/ExecutableReferenceTest.lean` | `LeanNCD.Semantics.RationalReference` |
| `leanncd/test/Semantics/ExpressionTest.lean` | `LeanNCD.Semantics` |
| `leanncd/test/Semantics/Harness/Diagnostics.lean` | `Semantics.Harness.Observation` |
| `leanncd/test/Semantics/Harness/Differential.lean` | `Semantics.Harness.NativeLegs` |
| `leanncd/test/Semantics/Harness/NativeLegs.lean` | `Semantics.Harness.NumericalProfile` |
| `leanncd/test/Semantics/Harness/NumericalProfile.lean` | `Semantics.Harness.Diagnostics` |
| `leanncd/test/Semantics/Harness/Observation.lean` | `LeanNCD.Semantics.Source.Schedule`, `LeanNCD.Semantics.Source.Provenance`, `LeanNCD.Semantics.Source.ProgramCorrespondence`, `Semantics.Harness.Oracle` |
| `leanncd/test/Semantics/Harness/Oracle.lean` | `LeanNCD.Semantics.Source.Admission`, `LeanNCD.Semantics.Source.Carrier` |
| `leanncd/test/Semantics/Harness/OracleMixedDifferential.lean` | `Semantics.Harness.SortedDifferential`, `Semantics.Harness.OracleSortRules`, `Semantics.Harness.OracleMixedFixtures`, `Semantics.Harness.OracleMixedEval` |
| `leanncd/test/Semantics/Harness/OracleMixedEval.lean` | `Semantics.Harness.SortedDifferential`, `Semantics.Harness.OracleSortRules` |
| `leanncd/test/Semantics/Harness/OracleMixedFixtures.lean` | `Semantics.Harness.SortedDifferential` |
| `leanncd/test/Semantics/Harness/SortedDifferential.lean` | `Semantics.Harness.Differential` |
| `leanncd/test/Semantics/NativeTest.lean` | `LeanNCD.Semantics` |
| `leanncd/test/Semantics/OracleMixedEvalTest.lean` | `Semantics.Harness.SortedDifferential`, `Semantics.Harness.OracleSortRules`, `Semantics.Harness.OracleMixedFixtures`, `Semantics.Harness.OracleMixedEval` |
| `leanncd/test/Semantics/OracleMixedRefusalTest.lean` | `Semantics.Harness.OracleMixedDifferential` |
| `leanncd/test/Semantics/OracleMixedValueTest.lean` | `Semantics.Harness.OracleMixedDifferential` |
| `leanncd/test/Semantics/OracleSortRulesTest.lean` | `Semantics.Harness.OracleSortRules` |
| `leanncd/test/Semantics/PlanBatchTest.lean` | `Semantics.PlanFixtures` |
| `leanncd/test/Semantics/PlanCorrectnessTest.lean` | `Semantics.PlanRunTest` |
| `leanncd/test/Semantics/PlanFaultsTest.lean` | `Semantics.PlanFusionCorrectnessTest` |
| `leanncd/test/Semantics/PlanFixtures.lean` | `LeanNCD.Semantics.Plan`, `Semantics.ExecutableReferenceTest` |
| `leanncd/test/Semantics/PlanFusionCheckerTest.lean` | `Semantics.PlanFusionCorrectnessTest` |
| `leanncd/test/Semantics/PlanFusionCorrectnessTest.lean` | `Semantics.PlanCorrectnessTest`, `Semantics.PlanFusionTest` |
| `leanncd/test/Semantics/PlanFusionTest.lean` | `Semantics.PlanStepTest` |
| `leanncd/test/Semantics/PlanMemoryTest.lean` | `Semantics.PlanFixtures` |
| `leanncd/test/Semantics/PlanMultiSortTest.lean` | `LeanNCD.Semantics.Plan`, `Semantics.ExecutableReferenceTest` |
| `leanncd/test/Semantics/PlanRetireTest.lean` | `Semantics.PlanFaultsTest` |
| `leanncd/test/Semantics/PlanReuseStorageTest.lean` | `Semantics.PlanRetireTest`, `Semantics.PlanMultiSortTest` |
| `leanncd/test/Semantics/PlanReuseTest.lean` | `Semantics.PlanRetireTest` |
| `leanncd/test/Semantics/PlanReuseWrapperTest.lean` | `Semantics.PlanReuseTest` |
| `leanncd/test/Semantics/PlanRunTest.lean` | `Semantics.PlanValidityTest` |
| `leanncd/test/Semantics/PlanScanHistoryOracleTest.lean` | `LeanNCD.Semantics.Plan.ScanHistory.Recurrence`, `Semantics.ExecutableReferenceTest` |
| `leanncd/test/Semantics/PlanScanHistoryTest.lean` | `Semantics.PlanScanHistoryOracleTest`, `Semantics.AxiomAudit` |
| `leanncd/test/Semantics/PlanSimulationTest.lean` | `Semantics.PlanStepTest` |
| `leanncd/test/Semantics/PlanStepTest.lean` | `Semantics.PlanFixtures` |
| `leanncd/test/Semantics/PlanValidityTest.lean` | `Semantics.PlanSimulationTest` |
| `leanncd/test/Semantics/RankedMachineTest.lean` | `Semantics.ReferenceMachineTest`, `LeanNCD.Semantics.Progress` |
| `leanncd/test/Semantics/ReferenceMachineTest.lean` | `Semantics.CollectionModelTest`, `LeanNCD.Semantics.Soundness` |
| `leanncd/test/Semantics/SourceAdmissionAcceptanceTest.lean` | `Semantics.SourceAdmissionFixtures` |
| `leanncd/test/Semantics/SourceAdmissionAffineTest.lean` | `LeanNCD.Semantics.Source.Admission` |
| `leanncd/test/Semantics/SourceAdmissionDeclarationsTest.lean` | `Semantics.SourceAdmissionFixtures`, `LeanNCD.Semantics.RationalReference` |
| `leanncd/test/Semantics/SourceAdmissionDomainsTest.lean` | `Semantics.SourceAdmissionFixtures` |
| `leanncd/test/Semantics/SourceAdmissionFixtures.lean` | `LeanNCD.Semantics.Source.Admission`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceAdmissionInputsTest.lean` | `Semantics.SourceAdmissionFixtures` |
| `leanncd/test/Semantics/SourceAdmissionRefusalsTest.lean` | `Semantics.SourceAdmissionFixtures` |
| `leanncd/test/Semantics/SourceAdmissionRolesTest.lean` | `Semantics.SourceAdmissionFixtures` |
| `leanncd/test/Semantics/SourceAdmissionSupportTest.lean` | `Semantics.SourceAdmissionFixtures` |
| `leanncd/test/Semantics/SourceAdmissionTest.lean` | `Semantics.SourceAdmissionDomainsTest`, `Semantics.SourceAdmissionSupportTest`, `Semantics.SourceAdmissionDeclarationsTest`, `Semantics.SourceAdmissionRolesTest`, `Semantics.SourceAdmissionInputsTest`, `Semantics.SourceAdmissionRefusalsTest`, `Semantics.SourceAdmissionAcceptanceTest`, `Semantics.SourceRawCorrespondenceTest` |
| `leanncd/test/Semantics/SourceAffineDestinationTest.lean` | `Semantics.SourceCorrespondenceFixtures`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceBindingBoundaryTest.lean` | `LeanNCD.Semantics.Source` |
| `leanncd/test/Semantics/SourceBindingRenameTest.lean` | `LeanNCD.Semantics.Source` |
| `leanncd/test/Semantics/SourceBindingTest.lean` | `Semantics.SourceBindingUIDTest`, `Semantics.SourceBindingRenameTest`, `Semantics.SourceBindingBoundaryTest` |
| `leanncd/test/Semantics/SourceBindingUIDTest.lean` | `LeanNCD.Semantics.Source` |
| `leanncd/test/Semantics/SourceCorrespondenceBoundaryTest.lean` | `Semantics.SourceCorrespondenceFixtures`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceCorrespondenceCollectionTest.lean` | `Semantics.SourceCorrespondenceFixtures`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceCorrespondenceFixtures.lean` | `LeanNCD.Semantics.Source.ProgramCorrespondence`, `Semantics.SourceProgramFixtures` |
| `leanncd/test/Semantics/SourceCorrespondenceTest.lean` | `Semantics.SourceCorrespondenceBoundaryTest`, `Semantics.SourceCorrespondenceCollectionTest`, `Semantics.SourceCorrespondenceTransportTest` |
| `leanncd/test/Semantics/SourceCorrespondenceTransportTest.lean` | `Semantics.SourceCorrespondenceFixtures`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceDiagnosticAdmissionTest.lean` | `Semantics.SourceDiagnosticFixtures`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceDiagnosticComparisonTest.lean` | `Semantics.SourceDiagnosticFixtures`, `LeanNCD.Semantics.Source.Permutation`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceDiagnosticExecutionTest.lean` | `Semantics.SourceDiagnosticFixtures`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceDiagnosticFixtures.lean` | `Semantics.Harness.Differential`, `Semantics.SourceProgramFixtures`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceDiagnosticNativeTest.lean` | `Semantics.SourceDiagnosticFixtures`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceDiagnosticPayloadTest.lean` | `Semantics.SourceDiagnosticFixtures`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceDiagnosticTest.lean` | `Semantics.SourceDiagnosticPayloadTest`, `Semantics.SourceDiagnosticExecutionTest`, `Semantics.SourceDiagnosticComparisonTest`, `Semantics.SourceDiagnosticAdmissionTest`, `Semantics.SourceDiagnosticNativeTest` |
| `leanncd/test/Semantics/SourceDifferentialAlgebraTest.lean` | `Semantics.SourceDifferentialFixtures`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceDifferentialCorpusTest.lean` | `Semantics.SourceDifferentialFixtures`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceDifferentialFixtures.lean` | `Semantics.Harness.Differential`, `LeanNCD.Semantics.Source.Permutation`, `Semantics.SourceProgramFixtures`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceDifferentialGeometryTest.lean` | `Semantics.SourceDifferentialFixtures`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceDifferentialIdentityTest.lean` | `Semantics.SourceDifferentialFixtures`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceDifferentialNumericalTest.lean` | `Semantics.SourceDifferentialFixtures`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceDifferentialPolicyTest.lean` | `Semantics.SourceDifferentialFixtures`, `Semantics.SourceDiagnosticFixtures`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceDifferentialScatterTest.lean` | `Semantics.SourceDifferentialFixtures`, `Semantics.SourceDiagnosticFixtures` |
| `leanncd/test/Semantics/SourceDifferentialTest.lean` | `Semantics.SourceDifferentialAlgebraTest`, `Semantics.SourceDifferentialGeometryTest`, `Semantics.SourceDifferentialIdentityTest`, `Semantics.SourceDifferentialNumericalTest`, `Semantics.SourceDifferentialPolicyTest`, `Semantics.SourceDifferentialCorpusTest` |
| `leanncd/test/Semantics/SourceOracleAffineTest.lean` | `Semantics.SourceProgramFixtures`, `Semantics.Harness.Observation` |
| `leanncd/test/Semantics/SourceOracleCarrierTest.lean` | `Semantics.SourceProgramFixtures`, `Semantics.Harness.Observation` |
| `leanncd/test/Semantics/SourceOracleTest.lean` | `Semantics.Harness.Oracle`, `Semantics.SourceAdmissionFixtures` |
| `leanncd/test/Semantics/SourceProgramCollectionTest.lean` | `Semantics.SourceProgramFixtures`, `LeanNCD.Semantics.Source.Provenance` |
| `leanncd/test/Semantics/SourceProgramFixtures.lean` | `LeanNCD.Semantics.Source.Schedule`, `Semantics.Harness.Oracle`, `Semantics.SourceAdmissionFixtures` |
| `leanncd/test/Semantics/SourceProgramGeometryTest.lean` | `Semantics.SourceProgramFixtures`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceProgramIdentityTest.lean` | `LeanNCD.Semantics.Source.Permutation`, `Semantics.SourceProgramFixtures`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceProgramOutcomesTest.lean` | `Semantics.SourceProgramFixtures`, `Semantics.SourceSnapshotBuilder` |
| `leanncd/test/Semantics/SourceProgramTest.lean` | `Semantics.SourceProgramIdentityTest`, `Semantics.SourceProgramCollectionTest`, `Semantics.SourceProgramGeometryTest`, `Semantics.SourceProgramOutcomesTest` |
| `leanncd/test/Semantics/SourceRawCorrespondenceTest.lean` | `LeanNCD.Semantics.Source.RawCorrespondence`, `LeanNCD.Semantics.Source.RawSemanticConnection`, `Semantics.SourceAdmissionFixtures`, `Semantics.SourceProgramFixtures` |
| `leanncd/test/Semantics/SourceSnapshotBuilder.lean` | `LeanNCD.Semantics.Source.Adapter` |
| `leanncd/test/Semantics/SourceSortedAuditTest.lean` | `LeanNCD.Semantics.Source.Admission` |
| `leanncd/test/Semantics/SourceSortedDifferentialTest.lean` | `Semantics.Harness.SortedDifferential` |
| `papers/semantics/component_composition_artifacts/foundation_audit.lean` | `Semantics.AxiomAudit` |
| `papers/semantics/component_model_gluing_artifacts/donors_audit.lean` | `Semantics.AxiomAudit` |
| `papers/semantics/component_model_gluing_artifacts/inputs_audit.lean` | `Semantics.AxiomAudit` |
| `papers/semantics/component_model_gluing_artifacts/local_audit.lean` | `Semantics.AxiomAudit` |
| `papers/semantics/component_model_gluing_artifacts/prototype_audit.lean` | `Semantics.AxiomAudit` |
| `papers/semantics/component_model_gluing_artifacts/transport_audit.lean` | `Semantics.AxiomAudit` |
| `papers/semantics/component_model_gluing_artifacts/witnesses_audit.lean` | `Semantics.AxiomAudit` |

#### All 92 Semantics globs originally in default Tests

<a id="b-default-loss"></a>

No glob outside test/Semantics imports Semantics.

```text
Semantics.ExpressionTest
Semantics.NativeTest
Semantics.ContractTest
Semantics.CollectionModelTest
Semantics.ReferenceMachineTest
Semantics.RankedMachineTest
Semantics.ExecutableReferenceTest
Semantics.PlanFixtures
Semantics.PlanBatchTest
Semantics.PlanMemoryTest
Semantics.PlanStepTest
Semantics.PlanSimulationTest
Semantics.PlanValidityTest
Semantics.PlanRunTest
Semantics.PlanCorrectnessTest
Semantics.PlanFusionTest
Semantics.PlanFusionCorrectnessTest
Semantics.PlanFusionCheckerTest
Semantics.PlanMultiSortTest
Semantics.PlanFaultsTest
Semantics.PlanRetireTest
Semantics.PlanReuseTest
Semantics.PlanReuseStorageTest
Semantics.PlanReuseWrapperTest
Semantics.PlanScanHistoryOracleTest
Semantics.PlanScanHistoryTest
Semantics.SourceBindingUIDTest
Semantics.SourceBindingRenameTest
Semantics.SourceBindingBoundaryTest
Semantics.SourceBindingTest
Semantics.SourceSnapshotBuilder
Semantics.SourceAdmissionFixtures
Semantics.SourceAdmissionDomainsTest
Semantics.SourceAdmissionSupportTest
Semantics.SourceAdmissionDeclarationsTest
Semantics.SourceAdmissionRolesTest
Semantics.SourceAdmissionInputsTest
Semantics.SourceAdmissionRefusalsTest
Semantics.SourceAdmissionTest
Semantics.SourceRawCorrespondenceTest
Semantics.AxiomAudit
Semantics.AxiomAuditTests
Semantics.SourceAdmissionAcceptanceTest
Semantics.SourceAdmissionAffineTest
Semantics.Harness.Oracle
Semantics.Harness.Observation
Semantics.Harness.Diagnostics
Semantics.Harness.NumericalProfile
Semantics.Harness.NativeLegs
Semantics.Harness.Differential
Semantics.Harness.SortedDifferential
Semantics.SourceOracleTest
Semantics.SourceOracleAffineTest
Semantics.SourceOracleCarrierTest
Semantics.SourceSortedDifferentialTest
Semantics.SourceSortedAuditTest
Semantics.Harness.OracleSortRules
Semantics.OracleSortRulesTest
Semantics.Harness.OracleMixedFixtures
Semantics.Harness.OracleMixedDifferential
Semantics.OracleMixedRefusalTest
Semantics.Harness.OracleMixedEval
Semantics.OracleMixedEvalTest
Semantics.OracleMixedValueTest
Semantics.SourceProgramFixtures
Semantics.SourceProgramOutcomesTest
Semantics.SourceProgramIdentityTest
Semantics.SourceProgramCollectionTest
Semantics.SourceProgramGeometryTest
Semantics.SourceProgramTest
Semantics.SourceCorrespondenceFixtures
Semantics.SourceCorrespondenceBoundaryTest
Semantics.SourceCorrespondenceCollectionTest
Semantics.SourceCorrespondenceTransportTest
Semantics.SourceCorrespondenceTest
Semantics.SourceAffineDestinationTest
Semantics.SourceDiagnosticFixtures
Semantics.SourceDiagnosticPayloadTest
Semantics.SourceDiagnosticExecutionTest
Semantics.SourceDiagnosticComparisonTest
Semantics.SourceDiagnosticAdmissionTest
Semantics.SourceDiagnosticNativeTest
Semantics.SourceDiagnosticTest
Semantics.SourceDifferentialFixtures
Semantics.SourceDifferentialAlgebraTest
Semantics.SourceDifferentialGeometryTest
Semantics.SourceDifferentialIdentityTest
Semantics.SourceDifferentialNumericalTest
Semantics.SourceDifferentialPolicyTest
Semantics.SourceDifferentialScatterTest
Semantics.SourceDifferentialCorpusTest
Semantics.SourceDifferentialTest
```

#### All outgoing dependencies outside Semantics

<a id="b-outgoing-dependencies"></a>

| File | Imported module |
|---|---|
| `leanncd/LeanNCD/Semantics/Collection.lean` | `Mathlib.Algebra.BigOperators.Group.Finset.Basic` |
| `leanncd/LeanNCD/Semantics/Collection.lean` | `Mathlib.Algebra.BigOperators.Group.Finset.Piecewise` |
| `leanncd/LeanNCD/Semantics/Collection.lean` | `Mathlib.Data.Fintype.BigOperators` |
| `leanncd/LeanNCD/Semantics/Completeness.lean` | `Mathlib.Algebra.BigOperators.Fin` |
| `leanncd/LeanNCD/Semantics/Source/Adapter.lean` | `LeanNCD.DSL.Pipeline.Structural` |
| `leanncd/LeanNCD/Semantics/Source/Carrier.lean` | `LeanNCD.DSL.Ast` |
| `leanncd/LeanNCD/Semantics/Source/Carrier.lean` | `Mathlib.Algebra.Tropical.Basic` |
| `leanncd/LeanNCD/Semantics/Source/Carrier.lean` | `Mathlib.Algebra.Order.Monoid.OrderDual` |
| `leanncd/LeanNCD/Semantics/Source/Carrier.lean` | `Mathlib.Algebra.Order.Ring.Rat` |
| `leanncd/LeanNCD/Semantics/Source/Context.lean` | `Mathlib.Data.List.NodupEquivFin` |
| `leanncd/LeanNCD/Semantics/Source/Context.lean` | `Mathlib.Data.List.Dedup` |
| `leanncd/LeanNCD/Semantics/Source/Lowering.lean` | `Mathlib.Data.List.FinRange` |
| `leanncd/LeanNCD/Semantics/Source/Lowering.lean` | `Mathlib.Algebra.BigOperators.Fin` |
| `leanncd/LeanNCD/Semantics/Source/Provenance.lean` | `Mathlib.Data.List.Sigma` |
| `leanncd/LeanNCD/Semantics/Source/Schedule.lean` | `Mathlib.Data.List.Nodup` |
| `leanncd/LeanNCD/Semantics/Source/Schedule.lean` | `Mathlib.Data.List.ProdSigma` |
| `leanncd/LeanNCD/Semantics/Tactics.lean` | `Mathlib.Tactic.FinCases` |
| `leanncd/LeanNCD/Semantics/Tactics.lean` | `Mathlib.Tactic.IntervalCases` |
| `leanncd/LeanNCD/Semantics/Tactics.lean` | `Mathlib.Tactic.SimpRw` |
| `leanncd/LeanNCD/Semantics/Tactics.lean` | `Mathlib.Tactic.GCongr` |
| `leanncd/LeanNCD/Semantics/Tactics.lean` | `Mathlib.Tactic.NormNum` |
| `leanncd/LeanNCD/Semantics/Tactics.lean` | `Mathlib.Tactic.Bound` |
| `leanncd/LeanNCD/Semantics/Tactics.lean` | `Mathlib.Tactic.Tauto` |
| `leanncd/LeanNCD/Semantics/Tactics.lean` | `Mathlib.Tactic.Use` |
| `leanncd/LeanNCD/Semantics/Tactics.lean` | `Mathlib.Tactic.Set` |
| `leanncd/LeanNCD/Semantics/Tactics.lean` | `Mathlib.Tactic.Choose` |
| `leanncd/LeanNCD/Semantics/Tactics.lean` | `Mathlib.Tactic.Lift` |
| `leanncd/LeanNCD/Semantics/Tactics.lean` | `Mathlib.Tactic.Monotonicity` |
| `leanncd/LeanNCD/Semantics/Tactics.lean` | `Mathlib.Tactic.Module` |
| `leanncd/LeanNCD/Semantics/Tactics.lean` | `Mathlib.Tactic.Ring` |
| `leanncd/LeanNCD/Semantics/Tactics.lean` | `Mathlib.Tactic.Linarith` |
| `leanncd/LeanNCD/Semantics/Tactics.lean` | `Aesop` |
| `leanncd/LeanNCD/Semantics/Types.lean` | `LeanNCD.Exec.Uid` |
| `leanncd/LeanNCD/Semantics/Types.lean` | `Mathlib.Logic.Equiv.Fin.Basic` |
| `leanncd/LeanNCD/Semantics/Types.lean` | `Mathlib.Data.Fin.Tuple.Basic` |

#### Registry-based LIVE classification

<a id="b-mutation-registry"></a>

26 entries; zero name Semantics:

```text
papers/guarded_causality_mutations_post.json
papers/step_mask_mutations_post.json
papers/ref_align_mutations.json
papers/f32c_mutations.json
papers/f32c_mutations_post.json
papers/explicit_empty_base_mutations_post.json
papers/explicit_empty_base_mutations_python.json
papers/f32_jax_mutations_post.json
papers/jax_iverson_lift_mutations_post.json
papers/jax_iverson_lift_mutations_python.json
papers/jax_step_mask_mutations_post.json
papers/jax_step_mask_mutations_python.json
papers/min_plus_jax_mutations_post.json
papers/min_plus_jax_mutations_python.json
papers/boolean_dest_jax_mutations.json
papers/boolean_dest_jax_mutations_python.json
papers/tropical_scatter_mutations.json
papers/semantics/jax_boolean_reach_mutations_post.json
papers/semantics/jax_maxplus_mutations_post.json
papers/semantics/jax_maxplus_grad_mutations_python.json
papers/semantics/jax_nonlin_mutations_post.json
papers/semantics/jax_nonlin_mutations_python.json
papers/semantics/jax_scan_mutations_post.json
papers/semantics/jax_scan_mutations_python.json
papers/semantics/jax_scatter_mutations_post.json
papers/a4_laws_mutations_post.json
```

#### All 42 historical mutation-shaped artifacts naming Semantics

<a id="b-historical-artifacts"></a>

Registry absence establishes HISTORY; filenames do not. This includes frozen stage/evidence arrays, not a claim that every artifact is a runnable manifest.

| Artifact | Entries | Matching string fields |
|---|---:|---:|
| `papers/additive_collection_slice1_mutations_post.json` | 31 | 5 |
| `papers/additive_s2a_mutations_post.json` | 32 | 64 |
| `papers/additive_s2b_mutations_post.json` | 22 | 47 |
| `papers/additive_s3b_mutations_post.json` | 49 | 12 |
| `papers/oracle_sorts_mutations_post.json` | 22 | 65 |
| `papers/semantics/additive_b5_mutations_post.json` | 16 | 9 |
| `papers/semantics/additive_b5b_mutations_post.json` | 13 | 6 |
| `papers/semantics/additive_b5c_mutations_post.json` | 11 | 7 |
| `papers/semantics/additive_s2a_artifacts/p2b_mutations_draft.json` | 9 | 18 |
| `papers/semantics/additive_s2a_artifacts/p2c_mutations_draft.json` | 11 | 22 |
| `papers/semantics/additive_s2a_artifacts/p2d_mutations_draft.json` | 2 | 4 |
| `papers/semantics/additive_s2a_artifacts/p3_mutations_draft.json` | 6 | 12 |
| `papers/semantics/additive_s2a_artifacts/p4a1_mutations_draft.json` | 2 | 4 |
| `papers/semantics/additive_s2a_artifacts/p4a2_mutations_draft.json` | 2 | 4 |
| `papers/semantics/additive_scatter_geometry_a_mutations_post.json` | 31 | 12 |
| `papers/semantics/additive_scatter_geometry_b_mutations_post.json` | 18 | 6 |
| `papers/semantics/categorical_witness_semantics_mutations_post.json` | 10 | 2 |
| `papers/semantics/collection_model_mutations_post.json` | 12 | 36 |
| `papers/semantics/computable_reference_executor_mutations_post.json` | 16 | 58 |
| `papers/semantics/computable_reference_executor_smoke_mutations_post.json` | 3 | 6 |
| `papers/semantics/coordinate_ranks_finite_measure_mutations_post.json` | 6 | 17 |
| `papers/semantics/expression_readiness_mutations_post.json` | 27 | 84 |
| `papers/semantics/plan_layer_d7_mutations_post.json` | 9 | 49 |
| `papers/semantics/plan_layer_mutations_post.json` | 20 | 107 |
| `papers/semantics/plan_layer_slice2_mutations_post.json` | 15 | 81 |
| `papers/semantics/plan_layer_slice3_mutations_post.json` | 10 | 53 |
| `papers/semantics/plan_layer_slice4_mutations_post.json` | 10 | 40 |
| `papers/semantics/plan_layer_slice5_mutations_post.json` | 32 | 145 |
| `papers/semantics/raw_source_admission_artifacts/endpoint_mutations_candidates.json` | 5 | 15 |
| `papers/semantics/raw_source_admission_artifacts/stage-1-existing.json` | 5 | 15 |
| `papers/semantics/raw_source_admission_artifacts/stage-1-post.json` | 2 | 2 |
| `papers/semantics/raw_source_admission_artifacts/stage-2-existing.json` | 6 | 18 |
| `papers/semantics/raw_source_admission_artifacts/stage-2-post.json` | 1 | 3 |
| `papers/semantics/raw_source_admission_artifacts/stage-4-post.json` | 3 | 9 |
| `papers/semantics/raw_source_admission_artifacts/structural_mutations_candidates.json` | 8 | 24 |
| `papers/semantics/raw_source_admission_mutations.json` | 11 | 33 |
| `papers/semantics/raw_source_admission_mutations_post.json` | 6 | 14 |
| `papers/semantics/reference_machine_fixture_mutations_post.json` | 12 | 36 |
| `papers/semantics/reference_machine_mutations_post.json` | 12 | 24 |
| `papers/semantics/source_correspondence_artifacts/evidence.json` | 6 | 115 |
| `papers/semantics/source_correspondence_artifacts/mutations.json` | 6 | 12 |
| `papers/semantics/source_correspondence_mutations_post.json` | 39 | 85 |

### B.B. Direct comparison test reference table

<a id="b-differential-tests"></a>

These thirteen test modules reference compareSource, compareSortedSource, or compareMixedSource in code. Some assertions pin refusals or injected protocol errors rather than positive value agreement. The two umbrella modules SourceDifferentialTest and SourceDiagnosticTest import their suites but add no comparison reference of their own.

Counts below are lexical code references/commands after the existing comment-and-string stripper, not counts of fixture cases or successful parity assertions.

| Module | Comparison-driver references | Guard/eval commands |
|---|---:|---:|
| `Semantics.OracleMixedRefusalTest` | 2 | 23 |
| `Semantics.OracleMixedValueTest` | 3 | 173 |
| `Semantics.SourceDiagnosticAdmissionTest` | 8 | 4 |
| `Semantics.SourceDiagnosticComparisonTest` | 2 | 3 |
| `Semantics.SourceDiagnosticNativeTest` | 2 | 3 |
| `Semantics.SourceDifferentialAlgebraTest` | 8 | 7 |
| `Semantics.SourceDifferentialCorpusTest` | 1 | 7 |
| `Semantics.SourceDifferentialGeometryTest` | 5 | 3 |
| `Semantics.SourceDifferentialIdentityTest` | 7 | 3 |
| `Semantics.SourceDifferentialNumericalTest` | 5 | 6 |
| `Semantics.SourceDifferentialPolicyTest` | 5 | 4 |
| `Semantics.SourceDifferentialScatterTest` | 8 | 73 |
| `Semantics.SourceSortedDifferentialTest` | 5 | 79 |

All 92 former default Semantics globs, not just these thirteen, move to
SemanticsSpecTests and are absent from the plain default gate. Both fast and
full gates retain them. Original matching lines, definitions and guard commands
are retained in the external provenance file `phase2-default-differential-loss.json`.

### B.C. Timing and gate output excerpts

<a id="b-raw-output"></a>

The following values and final output lines come from the four original
once-only timing records and their combined stdout/stderr logs. No timing was
rerun during report preparation.

```text
baseline-LeanNCD
seconds: 52.938860333990306
exit: 0
Build completed successfully (18679 jobs).

baseline-Tests
seconds: 72.15051508275792
exit: 0
Build completed successfully (19136 jobs).

stripped-LeanNCD
seconds: 29.242305541876704
exit: 0
Build completed successfully (18557 jobs).

stripped-Tests
seconds: 5.313031500205398
exit: 0
Build completed successfully (18826 jobs).
```

The test caches were not fully cold: both deletions retained 398 other-namespace
oleans, and no `Tests*` artifact root existed. These excerpts are successful
command outputs, not evidence that the measured total is an unbiased cold-test
Semantics share.

The following are exact final status excerpts from the separate verification
commands; each label identifies a different command, not one combined output:

```text
Full gate:
ALL GREEN

Restored fast gate:
ALL GREEN

Golden:
golden check: EMPTY DIFF (3907 hashes)

Live/source pins:
live manifests: 26 listed, 26 green, 0 failing; 62 history manifests not examined

Law runner, exceptional mutated-library build status:
A4-L1: KILLED (LeanNCD build exit 1)
```

The last line is the observed known pre-existing A4-L1 qualification, not an
unmutated build failure. The runner reports the build exit but does not print
that build's underlying compiler diagnostic. All eleven law outcomes are
quoted in [B4's gate outputs](#b-gate-outputs); the restored unmutated fast gate
was subsequently ALL GREEN.

## C. Option UID probe

**Result: partial bounded probe, library blocked; implementation not landed.**
Read-only inventory preceded the prototype. The prototype used the disposable worktree
`/Users/williammacready/code/python/pyncd.worktrees/h2-probe-option-uid`,
branch `probe/h2-option-uid`, pinned to
`0851f199d85469089c2b69ead2e6dc0bb092b936`.

### Question, method and measured results

Question: how far does changing only `AxisSpec.uid : UID` to `Option UID`
spread, and can local repairs expose that ripple without replacing the sentinel
by an invented default, panic, or unproved assignment assumption?

Preparation used `prepare-worktree.sh` with `--base` that exact
hash, from the new probe's root. The script reported 8,805 Mathlib oleans
copied, 8,785 sources, 100% completeness, 546 project oleans, zero stale
ileans rewritten, and a clean branch/origin repair check. It also automatically
copied the primary's settings.local.json and marked it skip-worktree, as its
normal preparation step; no settings were independently edited or committed.
No project cache or package artifacts were deleted. No extra baseline build
was run: the first wrapper build was the requested AxisSpec-only L1.

Both build commands were exactly the wrapper form, invoked with cwd at the
probe root:

```text
bash /Users/williammacready/code/python/pyncd.worktrees/h2-probe-option-uid/leanncd/scripts/lake-build.sh /Users/williammacready/code/python/pyncd.worktrees/h2-probe-option-uid/leanncd LeanNCD
```

They ran sequentially, with no source edit during a build. No timings are
claimed; this experiment measures type errors, not build-time share.

| Round | Changes before this build | Exit | Diagnostics by file | Total | Unique file/line/column |
|---|---|---:|---|---:|---:|
| L1 | ONLY AxisSpec.uid's field type | 1 | LeanNCD/DSL/Ast.lean: 17 | 17 | 15 |
| L2 | Four Option-valued selector repairs in Ast | 1 | LeanNCD/DSL/Ast.lean: 12 | 12 | 10 |
| L3 | NOT RUN: no further safe minimal local repair | — | not measured | — | — |
| T1–T3 | BLOCKED: no green library imports | — | not measured | — | — |

Error counting is mechanical: count log lines matching
`^error: ([^\n:]+\.lean):\d+:\d+:` once per header, retaining duplicates.
Do not count continuation text, replayed warnings or `error: build failed`.
Distinct file/line/column triples are reported separately. In particular,
LHSSlot.axisUids' combined free/freeNorm/iterNext arm emits three diagnostic
headers at the SAME source location; this is not three syntactic unwrap
sites. L1 additionally emitted a kernel metavariable diagnostic for axisUID?.
There were no unlocated infrastructure failures; the unlocated terminal
`error: build failed` is just Lake's summary.

Raw count JSON (saved from the actual wrapper invocations):

```json
{"round":"L1","exit":1,"errors":{"LeanNCD/DSL/Ast.lean":17},"error_total":17,"package_oleans_before":9255}
{"round":"L2","exit":1,"errors":{"LeanNCD/DSL/Ast.lean":12},"error_total":12}
```

L2's minimal repairs: axisUID? changes `map` to `bind`; freeUID?'s two
branches and normUID?'s one branch return the contained Option instead of
adding another `some`. No scalar UID is invented or extracted. These are
prototype repairs only: absent-axis behavior in callers was NOT validated.
Final source delta: **one file, five added/five removed lines** (the field
line plus four selector lines). L1 patch is one added/one removed line.

L2's remaining diagnostics are exactly:

```text
error: LeanNCD/DSL/Ast.lean:61:29: Application type mismatch: The argument
error: LeanNCD/DSL/Ast.lean:63:29: Application type mismatch: The argument
error: LeanNCD/DSL/Ast.lean:64:29: Application type mismatch: The argument
error: LeanNCD/DSL/Ast.lean:65:50: Application type mismatch: The argument
error: LeanNCD/DSL/Ast.lean:445:25: Application type mismatch: The argument
error: LeanNCD/DSL/Ast.lean:446:25: Application type mismatch: The argument
error: LeanNCD/DSL/Ast.lean:447:27: Application type mismatch: The argument
error: LeanNCD/DSL/Ast.lean:448:29: Application type mismatch: The argument
error: LeanNCD/DSL/Ast.lean:662:44: Application type mismatch: The argument
error: LeanNCD/DSL/Ast.lean:662:44: Application type mismatch: The argument
error: LeanNCD/DSL/Ast.lean:662:44: Application type mismatch: The argument
error: LeanNCD/DSL/Ast.lean:663:20: Application type mismatch: The argument
```

Each has an actual `Option UID` where the existing API expects a scalar UID:
four projections in idxAffineForm, four in LHSSlot.view, two syntactic
projections in LHSSlot.axisUids. These pure functions accept arbitrary public
ASTs, so none can be assumed assigned from the function's present signature.
Repairing all ten without panic/default requires real evidence or result/API
propagation, not another local spelling fix. A third-round repair would require
changing the error/evidence interfaces beyond the minimal-repair probe.
L3 was therefore not consumed by an identical rebuild,
a fake proof, a getD 0, or a panic workaround. These two failures are fully
explained, not the “two unexplained failures” stop condition.

**Introduced unwraps: 0. Introduced defaults/panics/safety axioms/proofs: 0.**
Observed immediate unresolved extraction sites: 10 in Ast. Static broader
inventory: 66 value-producing sites + 16 liftable comparison boundaries,
five already-optional selectors, versus six genuine Elab unassigned writes
in five producer functions; see the full type-classified inventory below.
The 17 → 12 diagnostics must NOT be advertised as the complete downstream
ripple: Ast never produced a new olean, so downstream files and proofs were
not reached. Tests, nondefault test libraries and JAX were not built.

Golden: **NOT RUN**, since LeanNCD + Tests never became green. No recapture.
Representation-only intent does not establish empty golden: raw AST
Repr/ToExpr shape changes, and changing UID mint order would additionally
move identity-bearing observations. Both shared Option and the UID-free
alternative must preserve assignment numbering and first-failure order and
be judged by golden once actually runnable.

Evidence directory (all complete logs/patches retained independently of the
probe checkout):
`/Users/williammacready/.copilot/session-state/4cca035a-d369-49ef-a137-c4090925297c/files/h2-probes-C-evidence/`.
Files: prepare.log; L1.log (27,743 characters); L2.log (27,007 characters);
L1-errors.txt/L2-errors.txt (untruncated error tails); L1-counts.json and
L2-counts.json; L1-initial.patch and L2-final.patch; final-numstat.txt;
probe-final-status.txt; verification.json; package-oleans-before.json;
package-oleans-verification.json; evidence-index.json (byte lengths/SHA256).
Cleanup verification is in cleanup.json; the documentation-only check outputs
are hygiene.log and coverage.log. The evidence bundle contains **18 files**:
17 indexed payload files plus evidence-index.json, including two patches,
two complete wrapper logs and two untruncated error extracts. With this
report, there are **19 retained files** in the deliverable.
The final patch passed `git apply --reverse --check` against the prototype.
9,255 package oleans before/after have identical path/size/mtime metadata:
**0 added, 0 removed, 0 changed**. Build output contains no package compilation.
This is metadata verification plus the build logs, not a byte-hash census of
all packages.

Cleanup: after verifying all 14 original evidence-file hashes and the report,
removed only the probe worktree with `git worktree remove --force` and deleted only
`probe/h2-option-uid` with `git branch -D`. The deletion command reported
`Deleted branch probe/h2-option-uid (was 0851f199d).`
The probe path is absent and its branch ref no longer exists; final
checks are retained in cleanup.json. No docs-branch source changes, staging,
commits, pushes, merge, new script/lint/mutant, or handoff edits were performed.

### Documentation-only validation

These existing checks were run on the docs branch, without rebuilding the
prototype or changing library source:

```text
python3 -I /Users/williammacready/code/python/pyncd.worktrees/h2-probes/leanncd/scripts/check-hygiene.py /Users/williammacready/code/python/pyncd.worktrees/h2-probes/leanncd
hygiene OK: 122 baselined hits in 44 (rule, file) pairs, none new
exit 0

python3 -I /Users/williammacready/code/python/pyncd.worktrees/h2-probes/leanncd/scripts/check-build-coverage.py /Users/williammacready/code/python/pyncd.worktrees/h2-probes/leanncd
553 tracked .lean files: 416 named by a lib, 117 imported only, 8 run by check-lean-drivers.sh, 12 allow-listed, 0 unexplained
  lib LeanNCD                      default  1 files
  lib Tests                        default  215 files
  lib CategoricalSpec              gated    22 files
  lib CategoricalSpecTests         gated    24 files
  lib JaxEmit                      gated    8 files
  lib IndexedExecutionExperiment   gated    146 files
exit 0
```

These results describe the current docs checkout. The report remains a
separate draft, so they do not certify a later integrated documentation diff.
No full build, golden, live-manifest, law-mutant or sorry-ledger gate was
rerun for this report-only validation.

### Recommendation and implementation gates

The owner's Option decision stands. **No-go for an unqualified mechanical
field-only migration; proceed with explicit post-assignment absence handling.**
This bounded probe is partial evidence, not a green prototype or a reason
to silently switch to UID-free Elab. The alternative's exact measured
obligations and design-dependent bounds are below.

Budget the eventual implementation as dependency-coupled **M work packages**
(not separately mergeable red branches, and not an implementation plan):

1. **M — assignment/boundary contract and pure APIs.** Establish genuine
   assigned evidence or explicit failure propagation for idxAffineForm,
   LHSSlot.view/axisUids and AxisSpec.mapUID; retain name-memo coverage and
   fresh numbering. Gates: traversal equivalence/collection proofs, raw
   mismatch/zero/starting-counter fixtures, nearest legal `some 0` input
   versus unassigned input. No fabricated proof or global coercion.
2. **M — front-end and routing integration.** Apply Option to Elab and the
   structural/collect/lowering/state-scatter owners; adapt the RouteSpec
   UID-boundary lemmas and raw/assigned fixture construction. Gates:
   DSL.{IterDecl,ParseProgram}, Pipeline.Structural/Traverse/Collect/
   RouteWeave/RouteFragmentDiagnostic and the nondefault RouteFragmentCorpus
   tests, with preserved error-order pins.
3. **M — reference/checked evaluators and fixture builders.** Handle the
   identified Contract/Gather/Scan/Plan.Compile boundaries and the synthetic
   scatterPlacementSlot producer. Migrate the fixture list by role, not
   zero-spelling: 40 raw/parse zero literals versus 57 concrete downstream
   test zeros; preserve JAX's concrete UID 0. Gates: existing plan/reference
   differential corpora, scan/scatter/shape/precision boundary tests and
   the two affected JAX producer modules/drivers.
4. **M — semantic seam, proofs, integrated validation.** Adapt sourceAxis/
   checkAxes/readIndices/outputIndices/outputForms and the RawAxisFields
   mapped contract; preserve the 31 direct library theorem references and
   recheck downstream raw certificates rather than deleting them.
   Gates: SourceRawCorrespondence, SourceAdmissionAcceptance, traversal
   theorem tests, AxiomAudit/AxiomAuditTests, the Semantics differential
   harness and StMatSeamTest in its proper nondefault target.

Each package needs focused green targets before claiming its own gate. If
the field flip keeps later packages dependent, integrate the whole set
before any merge; the observed red probe is not independently landable.
Final integration gates: LeanNCD + Tests + all affected nondefault/JAX
targets, `full-build.sh`, golden check (no recapture), current live anchors
and law mutants, hygiene/coverage/sorry ledger as applicable. These are
recommendations for implementation, **not gates run by this probe**.
The 71 confirmed constructor-file lower bound plus five extra typed-consumer
files is substantial enough to budget fixture work separately.

### Static inventory: snapshot, scope and design constraints

The owner's decision remains **Option UID on the shared AxisSpec; no sentinel**.
The UID-free alternative below is a cost comparison, not a recommendation to
override that decision.

Read source in `/Users/williammacready/code/python/pyncd.worktrees/h2-probes`.
Observed commands and stdout:

```text
/usr/bin/git -C /Users/williammacready/code/python/pyncd.worktrees/h2-probes rev-parse HEAD
0851f199d85469089c2b69ead2e6dc0bb092b936
/usr/bin/git -C /Users/williammacready/code/python/pyncd.worktrees/h2-probes status --short --branch
## cleanup/h2-probes
```

All paths below are relative to `leanncd/` unless stated. All source anchors in
raw inventories refer only to that immutable snapshot. Census definitions
follow the explicit-scope, per-use and per-file method of wildcard_arm_audit.md.
Rules bearing directly on C: A4 (retain the proofs/traversals), B3/B4
(no sentinel/default/panic substitution), C3 (state any new representation's
role), E4 (measure, don't infer from `.uid` counts); E2 is the later golden gate.
Section 10 explicitly protects `traverseAxes` and `assignUIDs` proofs. DSL
pitfall checked: base-axis recovery is by position, not UID zero. The relevant
contracts are in the DSL, Semantics and Eval/Plan AGENTS nodes.

### C1. Exact zero-spelling census, plus the positional spelling it misses

Reproducer required by the brief (run on the pinned tree, not the primary):

```text
rg -n 'uid := 0' <root>/leanncd/LeanNCD <root>/leanncd/test <root>/leanncd/jax_emit <root>/leanncd/experiments --glob '*.lean'
```

Raw per-file outputs, normalized to paths relative to leanncd (each match is
one occurrence and one line):

```text
LeanNCD/DSL/Elab.lean                                      6  55 74 76 81 111 116
test/DSL/IterDeclTest.lean                                 3  6 10 11
test/DSL/ParseProgramTest.lean                             3  31 203 210
test/DSL/Pipeline/RouteFragmentDiagnosticTest.lean          1  75
test/DSL/Pipeline/RouteWeaveTest.lean                       1  415
test/DSL/Pipeline/StructuralTest.lean                      9  7 24 53 727 740 784 826 842 858
test/Eval/Plan/B5NativeTest.lean                           7  54 211 213 214 394 396 398
test/Semantics/SourceRawCorrespondenceTest.lean            1  573
jax_emit/EvalPlanCodegenTest.lean                          1  1221
```

Thus **32 occurrences / 9 files**: library 6/1, tests 25/7, JAX 1/1,
experiments 0/0. A comment/string-stripped scan gives exactly the same census.
Do NOT call these 32 semantic unassigned sites:

* Elab: six unassigned writes in FIVE functions: `elabTLAxisSpec` (one),
  `elabTLAxisDeclItem` (two arms), `elabTLIterDeclItem`, `idxAxis`, `scanAxis`.
* Tests: **24 AxisSpec literals** in six files, plus **one UData remap**:
  `distinctZero` uses `mapUID (fun u => { u with uid := 0 })`.
* Of those 24 AxisSpec literals, **21 are raw-input/parse fixtures**;
  THREE in StructuralTest are already-resolved `checkReadRanks` fixtures
  (the direct ResolvedProgram cases at 826/842/858). Those three zeros are
  concrete identities, not missing identities.
* The JAX zero is concrete: `b5ScatterScheduled` bypasses assignUIDs and its
  explicitSizes map has UID 0. It must become `some 0`, NOT `none`.

The exact grep misses positional constructors. Additional measured pattern:
`⟨[^⟨⟩\n,]+,\s*0\s*,\s*\.(?:nat|real)\s*⟩`.
Count occurrences, not merely matching lines:

```text
test/DSL/AstTest.lean                         lines 3  occ 3
test/Eval/Plan/B5cSingleBoxTest.lean           lines 1  occ 1
test/Eval/Plan/CompileTest.lean                lines 36 occ 40
test/Eval/Plan/ContractTest.lean               lines 13 occ 13
test/Eval/Plan/SignatureTest.lean              lines 1  occ 1
test/Semantics/SourceAdmissionAcceptanceTest.lean lines 2 occ 2
test/Semantics/SourceRawCorrespondenceTest.lean   lines 10 occ 13
POSITIONAL_ZERO test 73 files 7
POSITIONAL_ZERO LeanNCD 0 files 0
POSITIONAL_ZERO jax_emit 0 files 0
POSITIONAL_ZERO experiments 0 files 0
```

The 73 split into **19 raw/parse** (AstTest 3, B5cSingleBox 1,
SourceAdmissionAcceptance 2, SourceRawCorrespondence 13) and **54 concrete
zero identities in direct downstream fixtures** (CompileTest 40, ContractTest
13, SignatureTest 1). The constructors in CompileTest feed hand-built schedules;
the ContractTest cases feed capability classifiers; SignatureTest reads
declarations at the signature boundary. No blanket zero-to-none replacement.

Combined CLOSED lexical zero-axis census: **104 AxisSpec zero literals/writes**:
6 library + 97 tests + 1 JAX; 13 distinct test files. Of the 97 test literals,
40 are raw/parse and 57 are concrete downstream zeros. The separate UData remap
makes 105 zero-spelling occurrences if included; it is not a 105th AxisSpec
literal. This census deliberately excludes helper calls such as `ax "i" 0`,
implicit defaults, and arbitrary computed zeros: it is not a claim about all
runtime zero values. Exact `uid := 0` alone is the brief's reproducible 32.

### All structures declaring a field named uid in the four trees

Measured after removing comments and string contents; associate each field
declaration with its enclosing structure, including `private structure`.
**13 structures**: five library, seven tests, one experiment.

| Structure | Owner file | Field meaning; Option ripple? |
|---|---|---|
| `LeanNCD.AxisSpec` | LeanNCD/DSL/Ast.lean | `uid : UID`; the actual shared raw/assigned sentinel carrier. YES. |
| `LeanNCD.UData` | LeanNCD/Exec/Uid.lean | `uid : UID`; fresh scalar UID plus optional display name. UID 0 is a valid first fresh result. NOT an unassigned carrier. |
| `LeanNCD.Semantics.Axis` | LeanNCD/Semantics/Types.lean | `uid : UID` plus extent; checked semantic axis. No sentinel. |
| `LeanNCD.Semantics.Declarations` | same | `uid : Tensor → UID`, injective tensor identity; not an axis field. |
| `LeanNCD.Semantics.Source.IdentityEmbedding` | LeanNCD/Semantics/Source/Admission.lean | `uid : ∀ u, (map.map u).val = u.val`, a PROOF of key preservation, not data. |
| `ContributionView` | test/Semantics/SourceProgramCollectionTest.lean | Nat observation identity, not AxisSpec. |
| `PublicationView` | same | Nat observation identity. |
| `TensorObservation` | test/Semantics/SourceProgramFixtures.lean | Nat tensor identity. |
| `InputView` | test/Semantics/SourceProgramGeometryTest.lean | Nat observation identity. |
| `AddressView` | same | Nat observation identity. |
| `BodyView` | same | Nat observation identity. |
| `AddressView` | test/Semantics/SourceProgramOutcomesTest.lean | Different local structure; Nat observation identity. |
| `IndexedWitness.WholeInterface` | experiments/indexed_execution/IndexedWitnessInterface.lean | `Tensor → UID`, injective port identity, not AxisSpec. |

`Source.Ref.uid` is a FUNCTION, not another field-bearing structure.
Do not change UID's Nat abbreviation, UData, semantic Axis, Declarations,
IdentityEmbedding.uid, or experiment tensor UIDs merely because their names
match. The experiment tree contains no AxisSpec mention or zero literal in
the measured forms; its UID assignments are tensor-interface functions.
`test/Exec/UidTest.twoFresh` explicitly pins freshUData's `(0,1)` output.

### Assignment/traversal owners and exact proof inventory

`freshUData @ Exec/Uid` returns the old counter and increments it.
`freshNonZero @ DSL/Pipeline/Structural` calls freshUData and skips the first 0.
Its code references are the definition, assignUIDMemo's loop, the
assignUIDMemo_covers proof's case split, assignUIDs_eq_inline, and lowerConstSlots.
There is **NO theorem proving freshNonZero's nonzeroness** in the four trees:
the property is executable code plus fixtures, not a theorem to delete.

Assignment seam in Structural:
`specsNonlin`, `specsStmt`, `TLProgram.axisSpecs`, `TLProgram.axisNames`,
`Stmt.uids`, `assignUIDMemo`, `sourceUIDRelabel`, `assignUIDs`.
`assignUIDs` ALWAYS reassigns every occurrence by source NAME after memo
construction, ignoring the incoming identity. `LabeledProgram` carries the
same Decl/Stmt types and only a comment about nonzero UIDs, not a proof field.
`lowerConstSlots` is an additional assigned-axis producer, using freshNonZero.
Changing allocation from skipping zero to allowing zero would change pinned
UIDs, final counters, generated names and possibly golden. That is NOT part
of a field-representation-only probe.

`TraverseAxes.lean`: **13 traversal definitions**:
`IdxExpr.traverseAxes`, `PredArith.traverseAxes`, `BoolExpr.traverseAxes`,
`Factor.traverseAxes`, `ProdTerm.traverseAxes`, `SumExpr.traverseAxes`,
`Nonlin.traverseAxes`, `RHSExpr.traverseAxesWithMask`,
`RHSExpr.traverseAxesNoMask`, `LHSSlot.traverseAxes`, `Stmt.traverseAxes`,
`Decl.traverseAxes`, `TLProgram.traverseAxes`. No theorems in that file.
`Traverse.lean` has **13 mapUID definitions**: AxisSpec plus those 12 node
families (RHS has one mapUID, not two).
The UData-to-AxisSpec bridge in AxisSpec.mapUID is the key raw/assigned tension:
its input `a.uid` currently has to fit the scalar UID in UData.

Exact DIRECT named-theorem census: remove nested Lean comments and strings,
split at top-level declaration starts (including examples), then select
`theorem`/`lemma` declarations whose own code contains one of
`assignUIDs|freshNonZero|traverseAxes|assignUIDMemo|sourceUIDRelabel`.
Comments attached to the following definition must NOT enter the previous
theorem's body. Raw measured output:

```text
LeanNCD/DSL/Pipeline/Structural.lean 6
  assignUIDMemo_covers
  AxisSpec.mapUID_sourceUIDRelabel
  AxisSpec.mapUID_sourceUIDRelabel_same_name
  assignUIDs_eq_inline
  assignUIDs_mapUID_covered
  assignUIDs_mapUID
LeanNCD/DSL/Traverse.lean 5
  traverseAxes_list_id
  traverseAxes_list_collect
  ProdTerm.mapUID_factors
  RHSExpr.mapUID_terms
  TLProgram.mapUID_lists
LeanNCD/Semantics/Source/Adapter.lean 2
  resolveSource_mapUID_covered
  resolveSource_mapUID
LeanNCD/Semantics/Source/RawCorrespondence.lean 18
  rawAxis_fields
  decl_covered
  stmt_covered
  supported_unmap
  supported_covered
  rawDeclaredSlots_fields
  rawPinned_fields
  rawTensorSelection_fields
  readSlot_unmap
  outputSlot_unmap
  rawReadSlots_fields
  rawOutputSlots_fields
  rawFactor_fields
  rawTerm_fields
  nonlin_unmap_identity
  rawStatement_fields
  admitRawSource_fields
  RawAxisFields.metadata
test/DSL/TraverseAxesEquiv.lean 14
  IdxExpr.mapUID_eq_ref
  PredArith.mapUID_eq_ref
  BoolExpr.mapUID_eq_ref
  Nonlin.mapUID_eq_ref
  Factor.mapUID_eq_ref
  ProdTerm.mapUID_eq_ref
  SumExpr.mapUID_eq_ref
  RHSExpr.mapUID_eq_ref
  LHSSlot.mapUID_eq_ref
  Decl.mapUID_eq_ref
  Stmt.mapUID_eq_ref
  TLProgram.mapUID_eq_ref
  termAxisUIDs_eq_ref
  readAxisUIDs_eq_ref
test/DSL/TraverseAxesSpike.lean 12
  traverseAxes_const_eq_specsIdx
  traverseAxes_const_eq_specsPred
  traverseAxes_const_eq_specsBool
  traverseAxes_const_eq_specsFactor
  traverseAxes_const_eq_specsProdTerm
  traverseAxes_const_eq_specsSumExpr
  traverseAxes_const_eq_specsNonlin
  traverseAxes_const_eq_specsRHS
  traverseAxes_const_eq_specsLHS
  traverseAxes_const_eq_specsStmt
  traverseAxes_const_eq_specsDecl
  traverseAxes_const_eq_specsProgram
test/Semantics/SourceRawCorrespondenceTest.lean 2
  inconsistentUIDs_start_zero
  inconsistentUIDs_start_seven
DIRECT_PROOF_TOTAL 59
```

That is **31 library theorems in four files**, and **28 test theorems in
three files**. This direct-reference count is not a forecast of 59 broken
proofs; the expanded related/recheck inventories below deliberately differ.

Additional semantic-sentinel tests: `sentinel_success`, `sentinel_raw_fields`
in SourceRawCorrespondenceTest; `RawSentinelNames` is a Bool guard, not a
theorem. `ResolverMetadataFidelity` pins differing incoming UIDs/kinds and
the distinctZero remap. StructuralTest's first `run_cmd` asserts no emitted
UID is zero and exactly three identities; it is not a named theorem.
`test/Semantics/AxiomAuditTests` audits both assignUIDs_mapUID and
assignUIDs_mapUID_covered by name.

Related proof owners outside the 59 direct-string census:
`AxisSpec.mapUID_metadata @ Traverse`;
`TLProgram.mem_axisNames_iff`, `TLProgram.axisSpec_name_mem @ Structural`;
`mapUID_axis_metadata @ RawCorrespondence`; and
`idxAxisUIDs_eq_ref`, `predAxisUIDs_eq_ref`, `boolAxisUIDs_eq_ref @ TraverseAxesEquiv`.
The latter file has 17 named theorems total, not only the 14 directly
mentioning the selected strings. Generic `forIn_insert_coverage @ Structural`
uses no nonzero hypothesis and remains relevant to memo coverage.

Semantics dependency chain (UID consumers only; not a quarantine investigation):

* `resolveSource @ Source/Adapter` runs actual `assignUIDs >>= resolveDecls`
  from counter 0. Its two mapUID theorems consume assignUIDs_mapUID_covered.
* Adapter converts AxisSpec to semantic Axis in `checkAxes` and `sourceAxis`.
  Proof/predicate sites: `PinnedAxisDeclaration`, `AxisDeclarations.pinned`,
  `sourceAxis_declared`, `DeclaredAxisSlots`, `DeclaredAxisSlots.pinned`,
  `checkAxes_declarations`, `checkTable_declarations`.
* `Source/Admission` turns AST slots into scalar UID indices in `readIndices`,
  `outputIndices`, `outputForms`; `BareReadSlots`/`BareOutputSlots` state the
  concrete-UID tie. Downstream fields proofs include `readIndices_fields`,
  `outputIndices_fields`, `astRead_fields`, `admitAstTerm_fields`,
  `admitOutput_fields`, `admitOutput_identity`, `admitOutput_bare`,
  `admitOutput_forms`, `admitOutput_formsSpec`, `admitStatement_fields`,
  `admitSource_fields`, `admitAffineOutput_formsSpec`.
* `Source/RawCorrespondence`: `RawAxisFields.mapped` currently equates a
  remapped raw AxisSpec with `{a with uid := uid}`. That and rawAxis_fields,
  rawPinned_fields, RawAxisFields.metadata require representation-level
  adaptation. Covered/name-memo correctness MUST be retained, not replaced
  by an unchecked assumption. RawCorrespondence carries declarations and
  statements equal to raw mapUID, so changing raw vs assigned TYPES affects
  its contract, not just numeric fixture spelling.
* RawCorrespondence has 44 named theorems total (not 44 proved edits):
  mapUID_axis_metadata, rawAxis_fields, decl_covered, stmt_covered,
  forall2_with_mem, zipIdx_member, selection_unmap, selection_imp_mem,
  supported_unmap, supported_covered, rawDeclaredSlots_fields, rawPinned_fields,
  rawTensorSelection_fields, readSlot_unmap, outputSlot_unmap,
  rawReadSlots_fields, rawOutputSlots_fields, rawFactor_fields,
  rawFactors_checked, rawTerm_fields, nonlin_unmap_identity,
  rawStatement_fields, admitSource_adapted, admitRawSource_fields,
  RawCorrespondence.tensor, RawCorrespondence.pinned, RawAxisFields.metadata,
  RawAxisFields.same_name, RawDeclaredAxisSlots.slot, forall2_indexed,
  RawCorrespondence.statement, RawTermFields.factor_count, RawTermFields.factor,
  RawStatementFields.term, RawStatementFields.term_count,
  RawCheckedFactorFields.slots, RawStatementFields.output_slots,
  RawStatementFields.output_bare, RawReadSlots.slot, RawOutputSlots.slot,
  RawCorrespondence.read, RawCorrespondence.output, TermFields.factor_count,
  StatementFields.term_count.
* `Source/RawSemanticConnection` imports RawCorrespondence. Recheck its
  14 raw-facing named theorems: RawReadSlots.coordinate,
  RawOutputSlots.coordinate, RawCorrespondence.certifiedStatement,
  CertifiedRawStatement.term, CertifiedRawTerm.read_projection,
  CertifiedRawStatement.output_projection, CertifiedRawTerm.semantics,
  CertifiedRawStatement.semantics, RawCorrespondence.certifiedSource,
  admitRawSource_certified, CertifiedRawSource.collect,
  CertifiedRawSource.models, admitRawSource_reached,
  admitRawSource_reached_denotation. Its two additional generic Slots
  theorems are not raw-axis projections. These are downstream recheck targets,
  not observed compile failures.

### C3. Reproducible, type-classified downstream premeasurement

Unit: a syntactic `.uid` projection occurrence in comment/string-free library
code, including qualified projection functions such as `AxisSpec.uid`.
Multiple occurrences on one line count separately. NOT a count of errors,
runtime evaluations, consumers reached dynamically, or files guaranteed to
need edits. First obtain the 292 projections, then classify by the receiver's
actual type and the surrounding expected UID API. UData, semantic Axis/Ref,
Declarations and IdentityEmbedding proof projections are excluded from
AxisSpec impact. This is intentionally not raw `.uid` grep output.

Raw classification totals (columns are disjoint; sum checked by Python):

```text
file                         hard optional compatible proof bridge guard other total
DSL/Ast                       10    4        0        0     0     0     0    14
DSL/Pipeline/Collect            3    0        1        0     0     0     0     4
DSL/Pipeline/Lowering           1    0        8       12     0     0     0    21
DSL/Pipeline/RouteSpec          0    0        2       20     0     0     0    22
DSL/Pipeline/StateScatter       0    1        2        0     0     0     0     3
DSL/Pipeline/Structural        11    0        0        2     0     0     3    16
DSL/Traverse                   0    0        0        0     1     0     1     2
Eval/Contract                  5    0        0        0     0     0     0     5
Eval/Gather                    4    0        0        0     0     0     0     4
Eval/Plan/Compile             19    0        0        0     0     5     0    24
Eval/Scan                     20    0        4        0     0     0     0    24
Semantics/Plan/Syntax          0    0        0        0     0     0     3     3
Semantics/Source/Adapter        6    0        0        9     0     0    10    25
Semantics/Source/Admission      3    0        0        2     0     0    48    53
Semantics/Source/Context        0    0        0        0     0     0    31    31
Semantics/Source/Fiber          0    0        0        0     0     0    33    33
Semantics/Source/RawCorrespondence 0  0        0        3     0     0     3     6
Semantics/Source/RawSemanticConnection 0 0     0        0     0     0     2     2
TOTAL                         82    5       17       48     1     5   134   292
```

`hard` means a downstream UID boundary exposed to Option, not that every
occurrence MUST call get!: **66 value-producing/key/diagnostic/projection
sites**, plus **16 comparisons/membership uses that can instead lift the UID
side into Option**. Counts by file:

| File | Value-producing | Liftable boundary comparison |
|---|---:|---:|
| DSL/Ast | 10 | 0 |
| DSL/Pipeline/Collect | 0 | 3 |
| DSL/Pipeline/Lowering | 1 | 0 |
| DSL/Pipeline/Structural | 7 | 4 |
| Eval/Contract | 5 | 0 |
| Eval/Gather | 4 | 0 |
| Eval/Scan | 15 | 5 |
| Eval/Plan/Compile | 17 | 2 |
| Semantics/Source/Adapter | 4 | 2 |
| Semantics/Source/Admission | 3 | 0 |
| **Total** | **66** | **16** |

The 66 are source sites where retaining today's scalar UID result/API needs
extraction or an explicit failure/result-type change. A shared unwrap helper
would not mean 66 helper definitions. getD 0 recreates the old sentinel;
get! introduces panic dependence; filtering out none silently loses axes.
None of these is established as an acceptable implementation by this inventory.

Exact `hard` occurrence anchors for reproducing the manual type classification
(line numbers refer only to the pinned source; duplicate line 150 has two reads):

```text
DSL/Ast: 61 63 64 65 445 446 447 448 662 663
DSL/Pipeline/Collect: 164 165 194
DSL/Pipeline/Lowering: 211
DSL/Pipeline/Structural: 69 239 240 290 299 610 666 705 827 891 894
Eval/Contract: 15 20 25 40 51
Eval/Gather: 9 11 12 13
Eval/Scan: 14 33 49 90 99 101 150 150 286 290 292 293 323 333 339 340 421 433 435 453
Eval/Plan/Compile: 344 345 383 813 820 823 827 849 851 852 870 885 910 911 962 972 1029 1104 1216
Semantics/Source/Adapter: 278 279 281 282 326 327
Semantics/Source/Admission: 484 493 807
```

The 16 liftable sites are Collect's three; Structural 299/610/827/894;
Scan 33/90/150's filter/290/339; Compile 383/1029; Adapter 278/326.
Function inventory for the 82:

* Ast: idxAffineForm (4), LHSSlot.view (4), LHSSlot.axisUids (2).
* Structural: Stmt.uids (1), declaredAxisSizes (2), iterDeclUids (1),
  reclassifyLHSSlot (1), scanStatesOver (1), scanDependence (1),
  Stmt.iterAxisUids (1), ScanAnalysis.checkComponent (1), checkMasks (2).
* Collect: boxedSingleGroups (2), collectorShapeObligations (1).
* Lowering: ScanStmt.elaborateReindexings (1).
* Contract: idxAxisUIDs, predAxisUIDs, boolAxisUIDs, termAxisUIDs,
  readAxisUIDs (one each). Gather: evalIdx (4).
* Scan: iterSlotPositions (1), scanScatterSourceAxes (1 boundary plus two
  Option-compatible equality reads), scratchImageLimit (1),
  evalStmtSliceSeeded (1), scanStateShapeOrFail (2), writeScanStmtSlice (2),
  checkScratchScatters (4), checkScanStructure (4 boundaries plus two
  compatible reads), evalScan (4).
* Compile: freeUidOrFail (2), scanPlacementRows (1), analyzeScan (13),
  emitChain (1), emitBase (1), emitStep (1).
* Adapter: checkAxes (4), sourceAxis (2). Admission: readIndices (1),
  outputIndices (1), outputForms (1).

The five `optional` selectors are Ast's axisUID? (one), freeUID? (two),
normUID? (one), plus StateScatter.iterKey (one): they can flatten/forward an
Option rather than unwrap, but absence semantics must be consciously chosen.
The 17 compatible runtime reads are Collect.writerGroupBasis (1),
Lowering (8), RouteSpec.dstep (2), StateScatter.isTermWriter (2),
Scan (4). The 48 proof projections are NOT 48 required unwraps:
many equality/Nodup arguments are polymorphic; RouteSpec's two fixedAxesP
lemmas explicitly take List UID and are a six-projection proof boundary.
The five `guard` reads are the embedded pinCheckU/pinCheckV guard in Compile.

Legitimate pre-assignment surface: **six writes in five Elab producers**, the
**one assignUIDs input boundary**, and the **one AxisSpec.mapUID/UData bridge**
which must support arbitrary raw input today. There are ZERO library tests
of AxisSpec.uid against zero; freshNonZero's one zero comparison is on UData,
not AxisSpec. The downstream value sites (66) and total UID-boundary exposures
(82) dominate six Elab writes; these are explicitly different units, not an
assertion that six writes create only six runtime axes. The 40 raw/parse test
zero literals above independently exercise the unassigned/input domain.

**Result:** shared Option pushes absence handling into the post-assignment
pipeline, even though its intended invariant is that all those identities
are assigned. It does NOT turn unrelated semantic/tensor UIDs into Options.

### Actual source/fixture/proof impact; UID-free alternative not chosen

Shared Option's direct library seed set is **16 files**, not all 25 raw grep
files and not the entire Semantics tower:

```text
LeanNCD/DSL/Ast.lean
LeanNCD/DSL/Elab.lean
LeanNCD/DSL/Traverse.lean
LeanNCD/DSL/Pipeline/Structural.lean
LeanNCD/DSL/Pipeline/Collect.lean
LeanNCD/DSL/Pipeline/Lowering.lean
LeanNCD/DSL/Pipeline/RouteSpec.lean
LeanNCD/DSL/Pipeline/StateScatter.lean
LeanNCD/Eval/Contract.lean
LeanNCD/Eval/Gather.lean
LeanNCD/Eval/Scan.lean
LeanNCD/Eval/Plan/Compile.lean
LeanNCD/Eval/Plan/Check.lean
LeanNCD/Semantics/Source/Adapter.lean
LeanNCD/Semantics/Source/Admission.lean
LeanNCD/Semantics/Source/RawCorrespondence.lean
```

Four library files actually CONSTRUCT assigned AxisSpecs beyond Elab:
Traverse.AxisSpec.mapUID, Structural.lowerConstSlots, Check.scatterPlacementSlot's
synthetic coefficient axes, and Compile.pinCheckU/pinCheckV.
Structural/RawCorrespondence also contain AxisSpec-valued proof equalities.
TraverseAxes itself has no uid projection and need not change its traversal
definitions solely because AxisSpec.uid changes; its clients/proofs rebuild.
Types.LabeledProgram's comment needs an accurate assigned invariant later.

The following **71 confirmed explicit AxisSpec-producing test/helper files**
need local constructor changes under shared Option, without new coercion
shims. This is an exact enumerated lower bound, NOT a claim no other inferred
producer can exist. Measurement: union of lines containing a constructor
`⟨…, .nat/.real⟩`, record `{… uid := …}`, and `{ name, uid, kind }`;
inspect receiver types; exclude NativeTest/SourceBindingRenameTest/
SourceCorrespondenceTransportTest's non-AxisSpec UID fields. False-positive
UData/proof lines inside the files do not affect file inclusion, as each
listed file also has a confirmed AxisSpec constructor.

```text
test/Bridge/StMatSeamTest.lean
test/Common/Axes.lean
test/DSL/AstTest.lean
test/DSL/ComplexElementTypeTest.lean
test/DSL/IterDeclTest.lean
test/DSL/MaxReduceTest.lean
test/DSL/ParseProgramTest.lean
test/DSL/Pipeline/CollectTest.lean
test/DSL/Pipeline/LoweringTest.lean
test/DSL/Pipeline/RouteFragmentCorpusTest.lean
test/DSL/Pipeline/RouteFragmentDiagnosticTest.lean
test/DSL/Pipeline/RouteWeaveTest.lean
test/DSL/Pipeline/StructuralTest.lean
test/DSL/Pipeline/TraverseTest.lean
test/DSL/SlotViewTest.lean
test/DSL/TraverseAxesEquiv.lean
test/Eval/ContractTest.lean
test/Eval/EvalExamplesTest.lean
test/Eval/ExplicitF64Test.lean
test/Eval/GatherTest.lean
test/Eval/NonlinTest.lean
test/Eval/Plan/AdapterTest.lean
test/Eval/Plan/B5BoundaryTest.lean
test/Eval/Plan/B5NativeTest.lean
test/Eval/Plan/B5cSingleBoxTest.lean
test/Eval/Plan/CollectPlanTest.lean
test/Eval/Plan/CompileTest.lean
test/Eval/Plan/ContractTest.lean
test/Eval/Plan/DefaultF32Test.lean
test/Eval/Plan/DifferentialTest.lean
test/Eval/Plan/DualityTest.lean
test/Eval/Plan/NonlinCompileTest.lean
test/Eval/Plan/ScanCompileTest.lean
test/Eval/Plan/ScanContractTest.lean
test/Eval/Plan/ScanDense32Test.lean
test/Eval/Plan/ScatterCheckTest.lean
test/Eval/Plan/ScatterDenseTest.lean
test/Eval/Plan/ScatterGeometryTest.lean
test/Eval/Plan/ScatterSurfaceTest.lean
test/Eval/Plan/SignatureTest.lean
test/Eval/Portfolio/ScatterNonlinRejectTest.lean
test/Eval/PropertyOracle/Gen.lean
test/Eval/PropertyOracle/ScanGen.lean
test/Eval/PropertyOracle/ScanOracle.lean
test/Eval/PropertyOracle/ScanUnroll.lean
test/Eval/PropertyOracle/Transforms.lean
test/Eval/PropertyOracleTest.lean
test/Eval/ScanTest.lean
test/Laws/Syntax.lean
test/Semantics/Harness/Differential.lean
test/Semantics/Harness/OracleMixedFixtures.lean
test/Semantics/OracleSortRulesTest.lean
test/Semantics/SourceAdmissionAcceptanceTest.lean
test/Semantics/SourceAdmissionAffineTest.lean
test/Semantics/SourceAdmissionDeclarationsTest.lean
test/Semantics/SourceAdmissionFixtures.lean
test/Semantics/SourceAdmissionRolesTest.lean
test/Semantics/SourceAffineDestinationTest.lean
test/Semantics/SourceCorrespondenceCollectionTest.lean
test/Semantics/SourceDiagnosticAdmissionTest.lean
test/Semantics/SourceDiagnosticComparisonTest.lean
test/Semantics/SourceDifferentialAlgebraTest.lean
test/Semantics/SourceDifferentialCorpusTest.lean
test/Semantics/SourceDifferentialFixtures.lean
test/Semantics/SourceDifferentialIdentityTest.lean
test/Semantics/SourceDifferentialScatterTest.lean
test/Semantics/SourceOracleAffineTest.lean
test/Semantics/SourceOracleCarrierTest.lean
test/Semantics/SourceRawCorrespondenceTest.lean
test/Semantics/SourceSortedAuditTest.lean
test/Semantics/SourceSortedDifferentialTest.lean
```

Direct target registration of the 71 producer files was also measured from
lakefile.toml with Python tomllib, matching each test path's dotted module
against the test libraries' explicit `globs`:

```text
test/Bridge/StMatSeamTest.lean CategoricalSpecTests
test/DSL/Pipeline/RouteFragmentCorpusTest.lean CategoricalSpecTests
DIRECT_REGISTRATION_SPLIT {'CategoricalSpecTests': 2, 'Tests': 69}
```

The bounded Tests probe therefore does not measure those two nondefault
fixture files. They remain part of the four-tree source-impact inventory.

Five additional confirmed typed-consumer files without a local AxisSpec
producer: `test/Eval/AffineShapeSolverTest` (UID-keyed size lookups),
`test/Eval/PropertyOracle/Neutral` (List UID projection helpers),
`test/Semantics/Harness/OracleSortRules` (independent UID-affine coefficients),
`test/Semantics/OracleMixedRefusalTest` (extBox's UID=9),
`test/Semantics/SourceDiagnosticNativeTest` (semantic UID list vs fixture
AxisSpec.uid). Thus **at least 76 test/helper source files** under a
no-coercion shared Option change, not merely the seven exact-zero test files.
NativeLegs.checkIdentity's same-type equality tests may remain source-identical.
JAX has **two confirmed producer files**: EvalPlanAffineSmoke32.ax4 and
EvalPlanCodegenTest.b5ScatterScheduled. They are outside the Tests target.
Experiments have no measured AxisSpec producer.

The alternative is a UID-free Elab spec converted by assignUIDs into the
UID-bearing AxisSpec. It CANNOT be implemented just by deleting one field
from a private Elab record and leaving the surrounding AST unchanged:
raw axes occur through **13 types** in Ast:
AxisSpec, Decl, IdxExpr, PredArith, BoolExpr, Nonlin, Factor, ProdTerm,
SumExpr, RHSExpr, LHSSlot, Stmt, TLProgram.
A parameterized family (raw UID-free leaf vs assigned leaf, with assigned
aliases retaining today's APIs), or a distinct raw family and explicit
conversion, is needed. The 13 existing traversals are endomorphic
`AxisSpec → f AxisSpec`; a raw→assigned conversion cannot simply reuse that
signature without generalization. IterSlot is an additional assigned helper
holding AxisSpec, not another raw AST family to duplicate.

Concrete comparison, separating measured obligations from design-dependent
counts:

| Cost unit | Shared Option | UID-free raw/assigned split |
|---|---|---|
| Six Elab leaf writes / five functions | none instead of 0 | omit UID entirely |
| Existing post-assignment runtime UID exposures | 82 sites (66 value, 16 liftable) need policy/adaptation | 0 of these need absence handling if assigned aliases retain UID |
| Existing optional-selector sites | 5 need nesting/absence semantics considered | assigned selectors retain their types |
| Assignment + raw remap seam | one shared-type bridge cannot pack none into UData | conversion raw→assigned; existing assigned mapUID remains scalar |
| Raw AST family | no new family | 13 affected family types; 13 traversal signatures to generalize/re-express |
| Confirmed explicit test/helper producers | 71 files, plus 5 typed-consumer files | assigned-only constructors avoid wrapping; raw constructors/helpers must migrate to raw types |
| Exact zero-test obligations | 40 raw/parse literals, 57 already-concrete zeros; separate UData remap | 40 raw/parse literals lose UID; 57 concrete downstream zeros remain scalar |
| Definite raw-zero fixture files | edits in 10 named files below | same 10 need raw fixture conversion |
| JAX hand-built assigned producers | 2 files wrap identities | these assigned constructions stay unchanged |
| Raw assignment/correspondence proofs | preserve mapUID/memo tie with Option | statements must become heterogeneous conversion ties, not same-type mapUID equalities |

The **10 definite raw-zero fixture files** (union, not 6+4 overlapping blindly):
AstTest, IterDeclTest, ParseProgramTest,
DSL/Pipeline/{RouteFragmentDiagnosticTest,RouteWeaveTest,StructuralTest},
Eval/Plan/{B5NativeTest,B5cSingleBoxTest},
Semantics/{SourceAdmissionAcceptanceTest,SourceRawCorrespondenceTest}.
TraverseAxesEquiv and TraverseAxesSpike additionally cover the generalized
traversal/remap interfaces; Common/Axes' numeric helper cannot be the ONLY
raw builder because that would reintroduce a UID in raw data.

A measured conservative scope bound for discovering raw-facing helpers:
**38 of the 71 explicit-producer files also spell TLProgram**. That is a
reproducible candidate set, NOT 38 proved alternative edits: some occurrences
are method annotations or comments and some literals only build assigned
schedules. Conversely, helpers without a TLProgram annotation (Common/Axes,
ExplicitF64's declaration/statement rewriting, NativeLegs' identity check)
can need specialization. The following actually observed raw-side helpers
cannot be omitted from an alternative-cost estimate:
`elabTLNamedShape`, `elabTLLinearItem`, `AffineAcc`, `collectIdxTerms`,
the elabTL* expression/declaration/statement/program builders,
`TLProgram.axisSpecs/axisNames`, assignUIDMemo/assignUIDs,
`TLProgram.toChecked/toFinalized/toScan/compileToScheduled/compile`,
`resolveSource/resolutionOrigin`, `admitRawSource`,
`admitRawIdentifiedSource`, RawCorrespondence and its certificate consumers;
test-side `explicitF64Decls/TLProgram.explicitF64`,
PropertyOracle.{Gen,ScanGen,Transforms}, and NativeLegs.programAxes/checkIdentity.

Concrete library file allocation for that alternate strategy:
**six core producer/conversion/interface owner files**
DSL/{Ast,Elab,TraverseAxes,Traverse,Pipeline/Structural,Compile};
**five semantic raw-entry/proof interface files**
Semantics/Source/{Adapter,Admission,Provenance,RawCorrespondence,RawSemanticConnection}.
Those are **11 identified owner files**, not a compiler-proven upper bound.
Compared with shared Option's 16 direct seed files, the split avoids downstream
UID extraction but adds a new raw representation/conversion and proof API
work. Eval/Entry, Eval/Eval and Bridge/Agreement must at least be rechecked
as raw program callers; whether they need source edits depends on retained
aliases. Neither design's exact final file count can honestly be measured
without choosing/prototyping that design. The UID-free alternative was not
prototyped.

### First-edit locator and bounded-stop judgment

The initial patch matched this unique Ast declaration:

```text
structure AxisSpec where
  name : String
  uid  : UID
  kind : AxisKind
```

Only that field changed to `uid : Option UID` before L1. UID, UData,
semantic Axis and tests were unchanged. The preserved initial patch is the
reproducible first-edit artifact.

The bound was up to three library builds and, only with green imports, up to
three Tests builds. Two library builds were consumed. The third was not
consumed because repairing the remaining pure UID APIs requires changing
error/evidence interfaces beyond minimal local repair. This is a **partial
probe, not a three-round success**. Tests and golden stayed blocked, and no
additional dependency build or UID-free prototype was used to bypass that
stop. No cold-project removal was needed for type-ripple measurement.

The resource stop was about 60 turns / 250,000 context tokens. Token totals
and peak context are unavailable in the available transcript format; no
measured token-budget claim is made. The actual stopping judgment was the
API/evidence boundary, not a green build or an exhausted third round.
No getD classification or Semantics quarantine investigation was performed.
