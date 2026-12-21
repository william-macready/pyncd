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
