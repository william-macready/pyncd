<!-- Durable copy of the 2026-12-16 fence spike log (branch worktree-spike-fence-sortalgebra). Referenced from refactor_program.md A5 and C1. -->
# Spike: ownership fence on `SortAlgebra` (THROWAWAY branch `worktree-spike-fence-sortalgebra`)

Question: can types and visibility force "one decision, one owner" (assessment section 1, pattern 1) for the
semiring, without a wholesale indexed-IR rewrite? Not for merge as-is; findings feed the refactor program (C1).

## Pattern that worked (plain, non-`module` files)

`LeanNCD/DSL/SortAlgebra.lean` (new leaf, imported by `Ast.lean`):
private tag inductive; `structure SortAlgebra where private mk :: private tag`; the four sorts are
`@[irreducible] def`s (not constructors); one elimination `SortAlgebra.ops : SortAlgebra -> Ops`, an
`Ops` record with NO field defaults (`display`, `isTropical`, `stateAgg`, `zero : ZeroKind`).
`isTropical`/`stateAgg` stay as `abbrev` projections so call sites are unchanged.

| Probe from outside the owner file | Result |
|---|---|
| `s.tag`, `⟨t⟩`, `Semiring.mk`, `{ s with }`, naming the tag type | refused (private) |
| `match s with \| .maxPlus => ..` | refused ONLY because the constants are `@[irreducible]`; without it, it COMPILED AND RAN (leak) |
| `cases s` in a proof | allowed (harmless: yields a hidden tag, cannot produce code) |
| `rfl` / `decide` / `simp [ops]` about the constants from another file | refused (irreducible); state laws in the owner or use `#guard` |
| new `Ops` field no sort fills | compile error `Fields missing` (mutant, killed) |
| new tag with no `ops` arm | compile error `Missing cases` (mutant, killed) |
| rogue consumer re-deciding by `match` (imports real `Ast`) | refused (mutant, killed) |

## Real-tree measurements

- Edits: `Ast.lean` -28 lines (inductive, `isTropical`, `stateAgg`, `AggOp`/`algebra` moved to the leaf),
  `Compile.lean` init table (4 lines) now `(…).ops.zero`, one test oracle, 1 new file. 3 existing files touched.
- `lake build LeanNCD` 8618 jobs green first try (7m45s; dominated by Ast being the DSL root).
  `Tests` 8852 jobs green after ONE fix: `test/Semantics/OracleSortRules.lean:53`, an independent oracle that
  `match`ed on `SortAlgebra`; it now compares with `==` against the constants (the fence working).
- `golden.sh check --no-drivers`: EMPTY DIFF over 3897 hashes.
- NOT run: the 10 JAX driver hashes (change cannot reach them), a golden-sensitivity mutant on the table
  (would cost a ~8 min rebuild: the leaf sits below `Ast`).

## Findings that change the plan

1. **The `module` keyword is not needed and not cheap.** It hides definition bodies (`rfl`/`decide`/`simp`) only from
   consumers that are themselves `module` files, and a `module` file may import only `module` files. The whole tree is
   non-module, so `module` would buy nothing until the import chain is converted. Private fields + `private mk` +
   `@[irreducible]` give the same fence today. Revisit `module` only for a leaf that already has module-only imports.
2. **Types do not fence `==` against a constant.** `x != .real`, `k == .bool` re-decide by comparison and compile.
   Outside tests, `.real/.bool/.maxPlus/.minPlus` comparisons remain at `Ast.lean` (writerVotes), `Collect.lean:158,201`,
   `ScheduledValidation.lean:212` (about 4 sites). A lint/ratchet (constants outside owner + tests) is the second half of
   the fence. Same for branching on `ops.display` (stringly escape).
3. **Layering shows up immediately.** `Ops` is below the plan layer, so it cannot say `StateInit`; the spike added a
   neutral `ZeroKind` with the same three constructors as `RawStep.StateInit`. Better: move `StateInit` down and delete
   the copy (a C1 item). Also `algebraStateInit` (`Plan/Scan.lean:330`) re-derives the same fact from `ContractionAlgebra`;
   the spike did not touch it, so the semiring is still decided there too (1 of 4 tables collapsed).
4. **Cost of an owner at the root.** Any edit to the owner (new sort or new `Ops` field) rebuilds everything above `Ast`:
   about 8 min library plus the test suite. Acceptable for rare changes; one more reason to keep the owner tiny and stable.
5. Tests need a sanctioned way to name sorts; the constants plus `BEq` are it. `SortAlgebra.all` supports exhaustive law tests.

## Not part of the spike (parked, Rule 14)

Env audits (dead constructors, layer command), ratchets, rule-with-witness lists, `Nonlin` registry: designed in the
conversation, untested here.

## Drill: "add a fifth sort" (pre-registered 2026-12-15, before any measurement)

Sort added: `maxTimes` (max-times: `stateAgg = max`, zero = `zero`, not tropical). Scope: declare the sort so every
decision table answers for it. No surface syntax, no kernels. Two arms: BASELINE (`main` 65fd7bff, worktree
`drill-baseline`) and FENCED (this branch). Measured: (1) compiler-FORCED edits (errors a developer must fix), (2)
SILENT sites (compile unchanged but would answer wrongly or fall to a default), found by inventory and classified by
which encoding they key on.

Predictions (written first): baseline forced = about 4 match sites in 3 files (Ast x2, Compile, one test oracle);
fenced forced = 1 file (the owner). The review's "~10 sites in 5 files" will NOT shrink to "owner + one mapping per
layer": silent sites keyed on sibling encodings (`AggOp`, `ContractionAlgebra`, `StorageKind`, `JaxRenderProfile`)
are untouched by the fence. Falsifier: if the silent inventory outside the owner is <= 2 sites, the fence alone is
nearly sufficient.

## Build-time probes (2026-12-15, while the drill's control worktree synced)

Data from the two real-tree build logs (after the `SortAlgebra` edit; 12 cores) and small probes:

| Observation | Number |
|---|---|
| Library modules actually rebuilt after the root edit | 66 modules, 1,531 s summed module time (7m45s wall) |
| Test modules rebuilt | ~130 modules, 14,263 s summed (31 min wall, 12 cores) = ~90% of rebuild CPU |
| Slowest test modules | ScanTest 400 s, CollectPlanTest 367 s, ScatterSurfaceTest 364 s, AdapterTest 354 s; all `#guard`/`run_cmd` (evaluation at elaboration time) |
| Process start, warm | `import Lean` 3.5 s; `import Mathlib.Control.Traversable.Instances` 4.5 s; `import Mathlib` 13.4 s |
| Who pulls full Mathlib into DSL/Eval | only `Base/SizeExpr.lean` (`import Mathlib`, comment says it backs `deriving`; P-8: compiles with `import Lean`); `TraverseAxes` already imports a narrow Mathlib file |
| `precompileModules` / `leanOptions` in `lakefile.toml` | not set |
| Body-only edit of a non-exposed def in a `module` owner | a `module` consumer is NOT rebuilt (`SpikeFence.Consumer3`); non-`module` consumers (`Consumer`, `Consumer2`) ARE rebuilt, whether or not the owner is a `module` |

Correction to the fence findings: the `module` system gives no extra FENCE strength in this tree, but it does give
interface-level rebuild cutoff to `module` consumers. Since tests are the cost, only a converted test tree would benefit.

### Drill results (2026-12-15)

| | BASELINE (`main` + 1 ctor) | FENCED (spike + 1 tag/arm/constant) |
|---|---|---|
| Compiler-forced edits | 4 sites in 3 files: `Ast.lean:148,155`, `Compile.lean:1389`, `OracleSortRules.lean:52` | 0 outside the owner |
| Files edited | 3 (+ the added ctor in `Ast`) | 1 (`SortAlgebra.lean`, +4/-2 lines) |
| Compile rounds to green | 4 (Ast, Compile, rest of lib, test oracle; errors surface layer by layer) | 1 (`LeanNCD` + oracle, 8620 jobs, 8m08s) |
| Prediction | 4 sites / 3 files | 1 file | both CONFIRMED |

Silent-site inventory (production, compiles unchanged, identical in both arms; found by grep in the baseline tree):
- A. Comparisons against a sort constant: `Ast.lean:622` (`!= .real`), `Collect.lean:158,201` (`!= .bool`),
  `ScheduledValidation.lean:212` (`k == .bool`): 4 sites.
- B/C. Tables keyed on `AggOp` / `ContractionAlgebra` / `TropicalDir`: `AggOp.algebra` (`Ast:143`), `combineFor`
  (`Contract:200`, and `:225`), `algebraForAgg`/`algebraForAggF32` (`Compile:713,722`), the `tropical` flag
  (`Compile:783`), `Lowering:473` (`maxreduce`/`minreduce`), `algebraStateInit` (`Plan/Scan:330`),
  `TropicalDir.algebra`/`initValue`/`all` and `JaxRenderProfile.admitsTropical` (`Executable:257-312`): about 10 sites.
Falsifier (silent sites outside the owner <= 2): NOT met (about 14). The fence alone is not sufficient.

What the drill actually shows:
1. The fence removes the SHALLOW forced work (4 edits, 3 files, 4 compile rounds -> 1 file, 1 round) but forces NONE of
   the deep work. In BOTH arms the new sort compiled while being unreachable: nothing maps an annotation to it, and no
   `ContractionAlgebra` exists for it. A fence that makes adding a sort easy to do INCOMPLETELY is a regression in
   safety unless the deep decision is also an `Ops` field.
2. The real owner of the semiring is the chain annotation (`AggOp`) -> sort -> `ContractionAlgebra` -> `StateInit`/JAX
   direction, not `SortAlgebra`. A sort sharing a reduce op (`max`) with another (max-times vs max-plus) cannot even be
   selected: `AggOp.algebra` is a 1:1 map from annotation to sort.
3. Consequence for C1: `Ops` must carry the contraction description (factor op, reduce op, identities) as a neutral
   record, so `algebraForAgg*`, `algebraForDest`, `combineFor`, `algebraStateInit` and `TropicalDir` become derivations
   of `ops`, and adding a sort forces filling the contraction field. Then `AggOp` is only a parsing detail (annotation
   -> sort). The comparison sites (A) still need the lint.

## Probe 3: revised C1 prototype (2026-12-16): `Ops` owns the contraction; plan and reference tables derive from it

Change (commit after `eff57f6f`): `Ops` gains a neutral `Contraction` (factor/reduce op + identities) and a `DestClass`;
`isTropical` is derived from it. One plan-layer mapping (`ContractionAlgebra.ofSort`, `sort?`, `forDtype`, in `Types.lean`)
and one reference-layer mapping (`Combine.ofContraction`, in `Contract.lean`). Deleted as hand-written tables: the 7
`admittedAlgebra*` constants (+ `tropicalAlgebra`, `tropicalAlgebraF32`), 3 admitted lists, the bodies of
`algebraForAgg`/`algebraForAggF32`, the `algebraStateInit` op-pair match, `Combine.tropical`, and the 4 `Combine.*` bodies
and `combineFor`'s arms; two `AggOp` matches (`tropical` flag, `boolReadCast`) became `agg.algebra.isTropical`.
Diff vs the fence-only commit: 8 files (6 production, 1 new test, lakefile), +271/-78 lines.

| Gate | Result |
|---|---|
| Full `LeanNCD` + `Tests` build | green, 8854 jobs (21m53s, cold) |
| `golden.sh check --no-drivers` | EMPTY DIFF, 3897 hashes |
| Old-table equivalence (`test/Laws/ContractionOwnerTest.lean`, literals copied from `main`) | 7 constants, 3 lists, `algebraFor*`, `algebraForDest`, `algebraStateInit` on all 16 op pairs, 4 `Combine`s and `combineFor`/`boolReadCast` bit-exact on a value grid: all hold |
| Mutants of the owner table | M1 (maxPlus `reduceId`) KILLED, M2 (bool `destClass`) KILLED |
| Live mutation manifests (`check-live-manifests.py`) | 26/26 green (no anchor on deleted text) |

Fifth-sort drill on this arm (sort `maxTimes`: mul/max, zero `0_K`): `LeanNCD` + `OracleSortRules` build with ZERO production
edits outside the owner (8m, one round). The only failures are six pinning `#guard`s in the equivalence test (the three
admitted lists, `admittedAlgebrasFor*`, and the two `SortAlgebra.all` fact lists): the new sort is AUTO-ADMITTED to the
checker's tables (`(mul, max)` over f64/f32) and the pins force a human to look. The round-trip, admission-by-class and
`AggOp.algebra` laws held for the new sort. Not run: JAX gate (by inspection a sort with no `TropicalDir` is refused as
`unsupportedAlgebra`, loud not silent).

Silent sites outside the owner (inventory, grep): comparisons against a sort constant 4 (`Ast:596`, `Collect:158,201`,
`ScheduledValidation:212`; lint class); JAX `TropicalDir` 3 tables (parked); `Lowering:473` routing labels (D1
quarantine); `checkAggOp` (all-admit over `AggOp`, not sort-keyed). Excluding the lint class and the parked JAX tables the
count is 2 (pre-registered pass threshold: at most 2).

Verdict against the pre-registered criteria: PASS (golden empty, tests green, new sort forces the contraction field via the
no-defaults record, silent sites <= 2 after the stated exclusions, 8 files <= the ~8 limit).

Caveats the prototype does not resolve:
1. **Auto-admission is a soundness-relevant behaviour.** A new sort's algebra reaches the checker's admitted lists with no
   review beyond the pinning test; the pins are now the review gate and must be kept literal.
2. Duplicate enums remain: `ContractOp` mirrors `ScalarBinOp`, `ZeroKind` mirrors `StateInit`.
3. The checker's admitted lists and the compiler's selection now come from one table: independence of the checker is of
   plan CONTENT, not of the table (allowed: share the function, not the call; assessment section 10).
4. The four comparison sites need the lint; JAX `TropicalDir` and the routing labels are untouched.
5. Re-anchor pass for `expect` line numbers in live manifests is still owed on a real landing.
