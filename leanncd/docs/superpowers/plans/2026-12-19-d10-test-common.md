# D10: `test/Common/` (corrected scope)

Row: `docs/refactor_program.md` D10. Source: `architecture_review/09-tests-build.md` P2 (shared scaffolding), P3 (layout).
Path: FULL (Stage D), one slice, test-only; no production code, no soundness surface.

## Premises measured (2026-12-19)

| D10 premise | Measured | Decision |
|---|---|---|
| `test/Common/` removes repeated fixture helpers | Identical definitions: `ax (nm) (u)` x8 (`ContractTest`, `AffineShapeSolverTest`, `ScatterTest`, `ShapeTest`, `WaveBRegressionTest`, `NonlinTest`, `ScanTest`, `MaxReduceTest`), `tensorOf` x7, `negInf` x3, `pinf` x3, `isOk`/`errOf` pairs x5 (each fixed to one error type) | DO: three small modules `Common.Axes`, `Common.Tensors`, `Common.Except` in namespace `TestCommon` (opened per file; a namespace keeps transitive importers free of name clashes) |
| `snap` unified to one | five variants with different signatures (`kExtent` or not, `Stmt` or `List Stmt`) in `Semantics/` | PARK: unifying changes call sites in 5 files for no removed duplication |
| Sub-libraries `TestsCore/TestsPlan/TestsSemantics/TestsEmit` | `TestsEmit` already exists as the `JaxEmit` lib. 18 cross-group test imports (`Eval.ExplicitF64` is imported by 12 Plan modules, `LawsTest` imports four Plan modules). Acceptance "`TestsSemantics` is a no-op after a `DSL` change" is false: `LeanNCD.Semantics.Source.Adapter` and `.Carrier` import `LeanNCD.DSL`. Nothing in the gate (`full-build.sh` builds every lib) benefits | PARK |
| Scan-test contract matrix | contract-to-file indexes already exist in `LeanNCD/Eval/Plan/AGENTS.md` and `docs/test_portfolio.md`; consolidation would move lines pinned by 26 live manifests with no measured duplication to remove | PARK |
| Anchors shift ("re-run WHOLE manifests") | none of the 13 edited test files is named in any `expect` of the 26 live manifests (scratch `d10_anchors.py`) | re-run only the manifests whose targets include an edited module, plus `check-live-manifests.py` |

## Tasks

1. Add `Common/{Axes,Tensors,Except}.lean`; register the three modules in the `Tests` globs.
2. Replace each local copy with `import Common.X` and `open TestCommon` (`open TestCommon (pinf)` where only one name is used). `ScatterCheckTest`'s `assignErrOf`/`assignIsOk` were the generic pair at a second type and go too.
3. Gates: `lake build Tests`; `full-build.sh`; `golden.sh check` empty (3907); `laws-mutants.py` 11/11; `check-live-manifests.py`; AGENTS node for `test/` conventions.

## Guard

Test-only change: the behaviour guarded is "the same assertions still run". Hand check: flip one `#guard` in an edited file (`ScatterCheckTest`, generic `errOf` path) and see the build fail.
