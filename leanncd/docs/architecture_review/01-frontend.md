# Section 1: Front end (syntax, elaboration, AST, binding, structural validation, collection)

> **Evidence appendix to [`../lean_architecture_assessment.md`](../lean_architecture_assessment.md).** Reviewed against commit `097db840` (14 Dec 2026); file:line references are valid at that commit only and will drift. Nothing here was built or run; `[verified]` = read in code, `[suspected]` = inference. Produced by an independent reviewer under the shared brief in [`00-method.md`](00-method.md).


Code state: `097db840`. Files: `LeanNCD/DSL/{Syntax,Elab,Ast,Traverse,TraverseAxes,Target,Compile}.lean`,
`LeanNCD/DSL/Pipeline/{Types,Structural,Collect,ScheduledValidation}.lean`, `LeanNCD/DSL/AGENTS.md`,
plus `LeanNCD/Exec/Uid.lean` (where `CompileError` and `FreshM` live). All paths are relative to `leanncd/`.

## 1. Map

| Module | Lines | What matters |
|---|---:|---|
| `Syntax.lean` | 242 | 26 `declare_syntax_cat`s; closed keyword categories (`tl_pointwise_kw`, `tl_axiswise_kw`, `tl_unary_kw`, `tl_elem_type (behavior := symbol)`) |
| `Elab.lean` | 342 | `Syntax → MetaM` value elaborators; `tlprog!{}` embeds a `TLProgram` via `ToExpr`. Every `AxisSpec` is emitted with `uid := 0`; use sites get `kind := .real`, scan-base slots get axis name `""` with `.nat` |
| `Ast.lean` | 663 | Lines 1-198 are the AST (`Decl` with 7 constructors, `IdxExpr` 5, `Factor` 3, `Nonlin`, `LHSSlot` 5, `Stmt` 3, `TLProgram`). Lines 200-663 hold shared policy: `buildDeclEnv`, storage-kind rules, slot classifiers (`slotsBecomeScatter`, `producerSlots`, `toReadIdx`, `collectable`, `outExtent`), and sort voting (`isSortNeutral`, `writerVotes`, `writerSort?`, `scanStateStmts`) |
| `TraverseAxes.lean` | 125 | `X.traverseAxes [Applicative f] (g : AxisSpec → f AxisSpec)` for 9 node types, plus `RHSExpr.traverseAxes{With,No}Mask`; `ConstL` is the collecting applicative |
| `Traverse.lean` | 99 | `mapUID` = the `Id` instantiation at every node, plus 3 list lemmas |
| `Target.lean` | 158 | The routed-DAG ABI (`StMatP`, `BrBaseP`, `BrOp`, `Wire`, `ThreadedComposed`) |
| `Compile.lean` | 59 | `TLProgram.compile` (a `do` chain) and `compileToScheduled` (a `>=>` chain), both spelling out the same 11-stage prefix; `tl!{}` |
| `Pipeline/Types.lean` | 70 | `ScanStmt` (`plain` / positional `scan name axes base recur isAffine` / `scanPre`) and five program records: `Labeled`, `Resolved`, `Lowered`, `Scan`, `Scheduled`, which repeat `decls/env/extNames` |
| `Pipeline/Structural.lean` | 1447 | Lines 23-568: axis collectors plus fusion/UID-equality proofs (545 lines, 38% of the file). 570-710: `assignUIDs` and its proofs. 711-1180: `resolveDecls`, `reclassifyIterSlots`, `checkReadRanks(In)`, `checkDtypes`, `checkScatterNonlin`, `lowerArith`. 1182-1445: `finalizeScans` (a single 190-line def) |
| `Pipeline/Collect.lean` | 294 | `desugarMultiWriters`: `T#k` renaming plus one collector per writer group; B5/B5c box rules |
| `Pipeline/ScheduledValidation.lean` | 263 | `ScanStmt.writes/outputs/reads`, topological sort and readiness, storage-kind scan, `scheduleAlgebras`, `checkSortCasts`, `validateScheduled → CheckedScheduledProgram` (private constructor) |

**Stage chain** (`Compile.lean:26-49`). Transformers are marked T, validators V, and stages owned by another reviewer are in [brackets]:
`assignUIDs` T (names → UIDs) → `resolveDecls` T (builds `env`/`extNames`; can reject) → `reclassifyIterSlots` T+V
(`.affine (.shift a 1)` → `.iterNext`, else `scanAxisNotIter`) → `checkReadRanks` V → `checkDtypes` V →
`checkScatterNonlin` V → [`desugarStateScatter` T, `ResolvedProgram → ResolvedProgram`, sets `scanSeeds`] →
`lowerArith` T (assign→scatter, constant slots → fresh synthetic axes plus decls) → `finalizeScans` T+V (grouping,
role classification and nine kinds of throws) → [`propagateStepMasks` T, pure] → `schedule` T+V (in `Lowering.lean`) → `route`.
`validateScheduled` is a second entry point that takes a raw `ScheduledProgram` (hand-built or from `compileToScheduled`). It re-runs
the per-statement validators, adds sort, topology and collection checks, and is the only producer of
`CheckedScheduledProgram`, which is what `Eval` consumes.

**Interface to section 2.** `desugarStateScatter` reads and writes `ResolvedProgram` and communicates with `finalizeScans`
only through `ResolvedProgram.scanSeeds → LoweredProgram.scanSeeds` (`Types.lean:33,40`). `ScanProgram` drops the field.
It reuses `scanDependence` (`Structural.lean:1231`). `MaskPropagation` maps `ScanProgram → ScanProgram`. `RouteFragments` hosts
copies of `ScanStmt` accessors that `Collect` uses (F5). `Lowering.schedule`/`route` consume `ScanProgram`/`ScheduledProgram`.

## 2. What is wrong or costly

**F1. Axis metadata (`AxisKind`) is stored per occurrence and never unified. Its only reader checks placeholders, so
`iterAxisNotNat`/`normAxisNotReal` cannot fire from surface syntax.** [verified code path; surface fixture not run]

> **A0 outcome (P-2, 2026-12-14):** confirmed. `axis m : ℕ`, `axis m : ℝ = 3` and no declaration give byte-identical plans; the two readers fire only for hand-built specs, so `AxisKind` is dead for surface programs. See `../lean_architecture_assessment.md` (section 9, "A0 results") and `12-a0-probe-report-frontend.md`.

- The elaborator gives every use-site axis `kind := .real` (`Elab.lean:54,110`) and every base slot `.nat` (`:115`).
  Declarations carry the declared kind (`:73-80`).
- `assignUIDs` rewrites only `uid`, and the proof `AxisSpec.mapUID_metadata` (`Traverse.lean:11-13`) shows `kind` is
  preserved. The only per-occurrence kind write is `reclassifyLHSSlot` forcing `.nat` (`Structural.lean:807`).
- The only readers of `AxisSpec.kind` in the whole repo are `Structural.lean:968,970` (checked by grep over
  `LeanNCD` and `experiments`). Those readers see an `.iterAt` that is always `.nat`, an `.iterNext` forced to `.nat`, and a `.freeNorm` that is always `.real`.
- Consequence: `axis m : ℕ` followed by `S[i, m.] := softmax(...)` is not rejected. Every test of the two errors
  hand-builds a wrong-kinded `AxisSpec` (`test/DSL/Pipeline/StructuralTest.lean:876,897`; `test/Eval/Plan/CompileTest.lean:2527-2540`).
- The general point: identity is unified (by name, into a UID) but metadata is not. It travels on every occurrence and can disagree
  between occurrences of one UID. `Semantics/Source/Adapter.lean:44` has a constructor `axisKind (uid) (actual : AxisKind)`
  that nothing produces.

**F2. Identity is set up with sentinels and then re-derived.** [verified]
> **A0 outcome (P-4, 2026-12-14):** confirmed, harm limited. Two orphan bases do share one placeholder UID and one scan node, but both backends refuse the program (`noAdvancingAxis "Z"`); the cost is a diagnostic naming only the first tensor. See `../lean_architecture_assessment.md` (section 9, "A0 results") and `11-a0-probe-report-scan.md`.

- `uid := 0` means "unassigned" (`freshNonZero`, `Structural.lean:576-578`, spends a mint to avoid 0).
- The scan-base axis is named `""` (`Elab.lean:289`). Every base slot in the program therefore gets the same UID for `""`, and
  `finalizeScans` re-derives the real axis by slot position from a same-named step (`adoptBaseIterAxes`, `:1201-1222,1260-1267`).
- Two orphan bases with no matching step would share the `""` UID and so be coupled into one component
  (`comps` are built by shared UID, `:1286-1292`) [suspected; no fixture found].
- Scan-axis identity is re-derived through `iterInfo`: 23 uses in `Structural.lean`, 20 of them inside `finalizeScans`.

**F3. Two identity disciplines.** [verified]
- Axes use UIDs, minted per distinct name with one program-global scope (`assignUIDMemo`, `:581-586`), plus anonymous
  mints in `lowerConstSlots` (`:1148-1159`, display name `#const<uid>`).
- Tensors are `String`s with reserved-character conventions: `T#k` (`Collect.lean:43`), parsed back by splitting on `#`
  (`collectorOwner`, `:49-52`), plus scratch and fragment names generated elsewhere. Freshness of those names is checked after the fact
  (`reservedNameCollision`, `Collect.lean:261-264`).
- `DeclEnv` is a `HashMap String Decl` rebuilt by `buildDeclEnv` at 11 call sites across 15 files.

**F4. About 460 lines of collector-equality proofs have no production consumer, and they are the only reason for the one cross-layer
import.** [verified]
- The block is `Structural.lean:83-341` (nine `*AxisUidFusion` lemmas, 259 lines) plus `:369-568` (six `specsX_map_uid_eq` and
  `Stmt.uids_eq`, about 200 lines).
- Consumers: `Stmt.uids_eq` appears only in `test/DSL/TraverseAxesSpike.lean`. The file says of the six
  `map_uid_eq` lemmas that they "have no current consumer" (`:382-389`, which also says "DO NOT retire"). `Stmt.uids` is used only by
  `StructuralTest`. Of the nine private `specs*` collectors, only `specsNonlin` is used in production (`:1436`).
- Yet `import LeanNCD.Eval.Contract` (`:15`) exists "solely" for these lemmas (`:7-14`, AGENTS.md line 37). That import is why
  `buildDeclEnv` had to move into `Ast.lean` (`Ast.lean:261-265`).
- Mathematically, all nine fusion lemmas are one fact: `traverse` with `Const` is natural in a monoid homomorphism.

**F5. Duplicated accessors, kept apart by a supposed import necessity that is false.** [verified]
- `routeWrites/routeOutputs/routeReads` (`RouteFragments.lean:108-126`) match `ScanStmt.writes/outputs/reads`
  (`ScheduledValidation.lean:7-23`) body for body. The header says they are "local by necessity" (`RouteFragments.lean:15-17`), but both modules
  import `Pipeline/Types.lean`, where `ScanStmt` is defined.
- Tensor-name and axes projections of `Decl` exist four or five times: `declaredTensorName?` (`RouteFragments:102`),
  `Decl.tensorAxes?` (`Collect:108`), private `Decl.axisCount` (`Structural:832`), private `tensorName`
  (`Semantics/Source/Adapter.lean:89`), and `Decl.name` (`Ast:204`, which returns the axis name for axis declarations).

**F6. `Decl` flattens the product (role × element type) into five constructors.** [verified]
- `tensor`, `typedTensor`, `predicate`, `linear` and `typedLinear` are re-enumerated everywhere. `.typedLinear` has 27 match arms in 11 files.
- `.tensor` is semantically `.typedTensor .f32` in both classification functions (`storageConstraintOfDecl`,
  `Ast.lean:308-319`; `dtypeOfDecl`, `Eval/Plan/Signature.lean:62-74`).
- Both functions carry four "UNREACHABLE" complex arms.
- `Semantics/Source/Adapter` already models a declaration as the record `TensorEntry {name, elementType, role, axes}`.

**F7. `Stmt.assign` and `Stmt.scatter` have identical payloads, and the constructor is a cached classification that readers
recompute.** [verified]
- The elaborator only emits `.assign` (`Elab.lean:315`). `lowerArith` converts to `.scatter` when `slotsBecomeScatter`.
- Code still has to check both: `stmtLhsRank` ignores the constructor and calls `slotsBecomeScatter` (`Structural:846-851`).
  `checkScatterNonlin` needs two arms (`:1096-1106`). `WriterGroup.needsB5`/`checkWriterGroup` test both
  (`Collect:102-106,198-206`).
- Repo-wide there are 21 `assign | scatter` or-patterns and 56 separate `| .scatter` arms. There are two sources of truth for whether a statement
  is a scatter.

**F8. `recurMorphism`/`scanPre` is dead weight that every traversal still has to handle.** [verified]
- `checkDtypes` always rejects it (`Structural:1065-1075`). `CompileError.unsupportedRecurMorphism` says it "has NO semantics
  anywhere" (`Exec/Uid.lean:62-69`).
- It still accounts for 74 `recurMorphism` and 58 `scanPre` mentions across `LeanNCD` and `experiments`, plus `BrOp.scanPre`,
  `Lowering.lean:490`'s empty-step check, and 105 mentions in 22 test files.

**F9. `finalizeScans` is the hotspot.** [verified]
- It is one 190-line def (`Structural:1256-1445`) that does five things:
  - base-axis adoption;
  - a dependency fixpoint (`scanDependence`);
  - union-find over UID sets;
  - role classification through six local closures (`isBase/isState/isInter/isPost/stepScanAxes/interOwner`) that each re-derive
    from `dep`/`comps` (5 `comps.find?/any`, 7 `dep.getD`);
  - nine `throw` sites with a fixed, test-pinned precedence.
- The roles are computed and then thrown away. `ScanStmt.scan` keeps only `base` and `recur`, and `Eval/Plan/Compile.lean:324,957`
  re-derives the state names as `base.map lhsName`.
- The last eight commits to `Structural.lean` (2026-11-22 to 12-12) were all mask, causality and per-step fixes in or around this function.
  One of them adds an error to `shapeMismatch` with a prose payload (`:1334`).
- The fixpoints use `List.range (n+1)` with `eraseDups` on lists. That is cubic in the worst case [suspected; irrelevant at fixture sizes].

**F10. Validation is split across two boundaries with different coverage, and there is a dead validator.** [verified]
- The source chain runs read ranks, dtypes (axis kinds, predicate, tropical) and scatter-nonlin. `validateScheduled` re-runs
  read ranks and dtypes and adds `scheduleAlgebras`, `checkSortCasts`, topology and collection (`ScheduledValidation:243-261`).
- `compile`/`compileToScheduled` never run the sort rules (AGENTS.md line 58), so a program can be "compiled" without being "valid".
- `checkDtypes` (`Structural:1050-1076`) re-implements `checkScheduledDtypes` (`:1043-1048`) by hand, with three
  `match … | .error e => throw e` re-throws.
- `checkPredicateOutputs` (`:1035`) has zero callers, but comments at `Eval/Eval.lean:89`, `Eval/Plan/Compile.lean:1557` and
  `test/Eval/Plan/CompileTest.lean:1949,2101,2196` describe it as the live traversal.

**F11. Fields are cached in some places and treated as authoritative in others; stage invariants live in prose.** [verified]
- Five records repeat `decls/env/extNames` (`Types.lean`).
- The prose invariant `LoweredProgram.stmts -- no const/affine IdxExprs in reads` (`Types:37`) is false: affine reads are left in
  place by design (`Structural:1110-1114`).
- `ResolvedProgram` is both the input and output type of six consecutive stages, so its type does not say which checks have run.
- `ScheduledProgram.env/extNames/explicitSizes` are re-derived and explicitly distrusted by `validateScheduled` and by Eval
  (`Eval/Plan/Compile.lean:448-455`, `Eval/Eval.lean:65,96`). They are trusted by `route`:
  `buildExtIndex sp.extNames` and `nExternal := …extNames.card` (`Lowering.lean:541,604`).
- That gives two notions of "external names": a cached, unordered `Finset` and the re-derived, ordered `orderedExternalNames` list.

**F12. The error type is stringly and lives below the AST.** [verified]
- `CompileError` has 36 constructors, and 34 of them carry only `String`s. It sits in `Exec/Uid.lean`, which "cannot import the AST"
  (`:121-123`), so the element type is passed as its spelling.
- `shapeMismatch` is a catch-all for internal invariant failures with prose payloads (`Structural:1334`,
  `RouteFragments:482-488`, `Lowering:490,612`, `Target:31`).
- Three constructors have no producer: `overlappingScatter` and `scatterInScan` (documented as kept on purpose) and `linearWeightAmbiguous`
  (undocumented; no reference anywhere outside its declaration).
- `scheduleStorageKind` returns `Except String` (`ScheduledValidation:113`).
- Validators are typed `ResolvedProgram → FreshM ResolvedProgram` and return their input unchanged without using the
  counter. The `Except → FreshM` lift is written out by hand six times.
- Error precedence is pinned by tests (162 constructor references in `test/` for ten common constructors), so any
  reordering means test churn.

**F13. The stage prefix is written out twice.** [verified]
- `compile` (`Compile.lean:26-38`) and `compileToScheduled` (`:46-49`) list the same 11 stages. `Bridge/Agreement.lean:41-42` proves
  `compile = compileToScheduled >>= route` by `simp`.
- `propagateStepMasks` has to be wrapped as `fun sp => pure (…)`.
- The `assignUIDs >>= resolveDecls` "resolution" prefix is reused correctly by `Semantics/Source/Adapter.lean:108`.

**F14. `Ast.lean` has become a home for shared policy because it is the lowest module everything imports.** [verified] About 465 of its 663 lines are not AST. Four doc comments spend 5-10 lines
each explaining why a definition lives there and not somewhere else (`:248-270`, `:420-423`, `:439-446`, `:457-466`).

**F15. `IdxExpr` has five constructors for one affine form, and two front-end checks depend on which constructor is used.**

> **A0 outcome (P-3, 2026-12-14):** confirmed, narrower than stated. `Z[o, 2*t - t + 1]` passes the front end but the checked plan refuses it for a state read. For an external read `U[o, 2*t - t + 1]` nothing refuses it and plan and reference agree; the merged form `U[o, t+1]` is refused by the front end, so the policy is inconsistent, not the value wrong. See `../lean_architecture_assessment.md` (section 9, "A0 results") and `11-a0-probe-report-scan.md`.

- [verified] `reclassifyLHSSlot` matches only `.affine (.shift a 1)`; `1*l+1` is not reclassified, as documented at `:788-793`.
- [suspected] `readsIterAhead` matches only `.shift a n` (`:1196-1199`). A read such as `Z[j, 2*t - t + 1]` elaborates to
  `.affine 1 [(2,t),(-1,t)]` because terms are not merged, so it escapes the front-end causality check. The checked plan's
  `stateReadNotCausal` (`Eval/Plan/Compile.lean:1481`) may still catch it; I did not verify.
- The normaliser `idxAffineForm` (`Ast:59`) already exists.

**F16. `Collect` re-derives the same indexes repeatedly and carries results in parallel lists.** [verified]
- "Writer positions of `nm`" is recomputed by scanning the whole schedule in `scanWriterConflict?` (`:84`), `writerGroups` (`:94-95`),
  `boxedSingleGroups` (`:153-154`) and `scheduleAlgebras` (`ScheduledValidation:168,188`).
- `writerGroupBasis` runs twice per group (`:212` and `:257`). `validateScheduled` discovers the groups twice (`collectDefinitions` and
  `collectorShapeObligations`, `:252-253`).
- Per-group results are kept in two parallel lists (`agreed`, `bases`) and re-joined with `groups.zip (agreed.zip bases)` plus a `find?` per statement (`:253-269`).

**F17. A tensor's sort is re-derived in at least four places.** [verified]
- `writerVotes`/`writerSort?`/`scanStateStmts` (`Ast`), `scheduleAlgebras` (`ScheduledValidation`), the `withAgg`
  rewrites (`Collect:274-277`), and `scanStateAlgebra` called again in `Eval/Plan/Compile.lean:1389`.
- The `algebras` map is "read by tests/validation only" (AGENTS.md line 28).

**Answers to the brief's direct questions**
- **Where identity, scope and metadata are set up.** Binding (name → UID) happens in `assignUIDs`. Scan-axis identity is re-derived in
  `finalizeScans` (adoption and components). Synthetic axes are minted in `lowerConstSlots`. Kind is never established (F1). Sort is re-derived 4+ times (F17).
  `env`/`extNames`/sizes are re-derived by every boundary (F11).
- **How many traversals.** There is one generic axis traversal (`traverseAxes`, 9 node types, 2 RHS variants), with three
  instantiations: remap, `AxisSpec` collection, and UID collection. It is used by `Eval.Contract`, `Eval/Scan`, `Eval/Plan/Compile` and
  `Semantics/Source/{RawCorrespondence,NativeLegs}`.
- Next to it are about 12 hand-written walks:
  - tensor-name reads: `Factor.read?`/`readFactors`;
  - three term/factor loops: `checkPredicateOutput`, `checkSortCasts`, `isSortNeutral`;
  - three slot rewrites, each rebuilding `Stmt` by hand: `reclassifyIterSlots`, `lowerArith`/`lowerConstSlots`, `adoptBaseIterAxes`;
  - five slot inspections: `checkStmtAxisKinds`, `stmtLhsRank`, `iterInfo`, `readsIterAhead`, `Stmt.withAgg`.
- Repo-wide, 20 manual `t.factors` walks sit in DSL, Eval and jax_bridge.
- **Validator vs transformer.** See the stage chain in Section 1. The three pure validators are mistyped as transformers (F12).

## 3. Category-theoretic and functional restructuring

**3.1 The AST is a polynomial functor in its axis leaf. `traverseAxes` is `Traversable.traverse`.**
- Each node is a functor in `AxisSpec`. `X.traverseAxes` is the traversal, `mapUID` is `Functor.map`, `specs*` is `Foldable.toList`, and
  the nine fusion lemmas of F4 are the naturality law of `traverse` (with `Const`, a monoid homomorphism commutes with the
  run).
- In code: `IdxExprF (α : Type)`, …, `StmtF α`, with `abbrev Stmt := StmtF AxisSpec` so downstream code is unchanged.
  `deriving Traversable, LawfulTraversable` would replace `TraverseAxes.lean`, the 13 `mapUID` instantiations and the
  fusion lemmas with library laws.
- Skeptical cost:
  - Mathlib's derive handler supports nesting such as `List α`. I did not verify nesting through `List (Int × α)`.
  - The `NoMask` asymmetry (`readAxisUIDs` skips the mask) cannot be a functor law; it stays as a separate body-only fold.
  - `ToExpr`/`DecidableEq` deriving on parameterised types and the 1,217 `tlprog!` uses would need checking.
- **Verdict.** It does not pay for itself just to delete the fusion lemmas: deleting them (P1-1) gets the same result for size S.
  It pays only together with 3.2.

**3.2 Binding as a typed stage ("parse, don't validate").**
- `assignUIDs : TLProgramF Name → FreshM (TLProgramF BoundAxis)` is `traverse` of a binder in
  `ReaderT (Name → BoundAxis) FreshM`. `BoundAxis = {uid, name, kind}` takes `kind` from the declaration.
- That deletes the `uid := 0` sentinel and `freshNonZero`'s second mint. It turns F1 from a placeholder check into either a real check or a deleted one.
- The `""` base placeholder becomes a distinct pre-binding constructor, `baseSlot (n : Int)` with no axis. It is resolved in one
  adoption step that returns `BoundAxis`, which makes F2's orphan case a typed "unresolved" error.
- This deletes code. It also moves the invariant "every AxisSpec after `assignUIDs` is bound and carries its declared kind" from the
  comment at `Types:24` into the type.
- Cost: hand-built post-binding ASTs (149 `uid :=` literals in tests) are unaffected if `BoundAxis` stays `AxisSpec`. Size L.

**3.3 The pipeline is Kleisli composition in `FreshM = EStateM CompileError Nat`. Validators are Kleisli identities.**
- A validator `c : A → Except E Unit` lifts as `guardK c : A → FreshM A`. One combinator removes the six hand-written
  re-throws and the three identity-returning phase bodies.
- `compile := compileToScheduled >=> route` makes F13's equation hold by `rfl`.
- An indexed family `Program (s : Stage)` with stage-dependent fields is the "obvious" refinement. It does NOT pay:
  there are 238 hand-built `Resolved/Lowered/Scan/ScheduledProgram` literals in `test/`, and the stage records differ only in
  two optional fields (`scanSeeds`, `explicitSizes`). The refinement that matters already exists at the right place:
  `CheckedScheduledProgram` with its private `mk`.
- Recommendation: make that the single validity notion. "Compiled" should mean checked (P2-9), and the raw `ScheduledProgram` should carry no
  cached authority fields that some consumers trust and others distrust (F11).

**3.4 `finalizeScans` is analysis, then a sum-typed classification, then checks, then assembly.**
- Its pieces are:
  - `scanDependence` is the Kleene least fixpoint of a monotone operator on `Name → Set UID`;
  - `comps` is the quotient by the equivalence closure of "shares a UID";
  - `fedIn` is a second least fixpoint;
  - the role is a function `Stmt → Role` with `Role = base c | state c | inter c | post | plain` (`c` is a component).
- Restructure it as:
  - `analyzeScans : List Stmt → ScanAnalysis`, holding `{dep, comps, roleOf}` as pure data that can be tested;
  - `scanChecks : List (ScanAnalysis → Except E Unit)`, with the nine throws in today's precedence order as an explicit list;
  - `assemble`, which stores the role in the node: `ScanNode {name, axes, base, steps : List (StepRole × Stmt), isAffine}`, replacing positional `scan`.
- This deletes the six re-deriving closures and Eval's re-derivation of state names. It turns "state names are the base names" into data.
- A shared `lfpList` helper serves `scanDependence` and `fedIn` (and `StateScatter` via `scanDependence`).
- Do NOT bring in Mathlib order-theoretic fixpoints (`OrderHom.lfp`). They require monotonicity proofs that nothing consumes.

**3.5 Declarations as a product, not a flattened sum.**
- `Decl = tensor (TensorDecl) | axis AxisSpec (Option Nat) | iter AxisSpec Nat`, where
  `TensorDecl {name, axes, role : plain | predicate | linear (bias : Bool), elem : TensorElementType := .f32}`.
- That collapses five constructors to one and makes `declaredTensorName?`, `tensorAxes?`, `axisCount`, `cloneAs` and the Adapter's
  `tensorName` into field accesses. The F6 equivalence `.tensor = .typedTensor .f32` then holds by construction.
- Cost: `Lean.ToExpr` fixtures, `Semantics/Source/RawCorrespondence.lean` case splits, and test literals. Size M-L.

**3.6 Things that would NOT pay for themselves**
- **A monoid for sort votes.** `writerVotes` has a two-tier rule: non-neutral writers vote, otherwise non-`sum` annotations vote. A lexicographic monoid would replace about 10 lines and hide the rule.
- **Optics (lenses or traversals) over statements.** A `Stmt.slotsM` traversal would remove three hand-rebuilt `match` blocks (`reclassifyIterSlots`,
  `adoptBaseIterAxes`, `lowerArith`), but merging assign and scatter (P3-11) removes them more simply.
- **Canonicalising `IdxExpr` to one constructor.** `Eval/Gather`, `Lowering:191-245` and `Semantics/Source/Admission:790` all
  match on constructors. Normalise only at the two constructor-sensitive front-end checks (P2-10).

## 4. Concrete improvements

Every item is meant to preserve behaviour unless it says otherwise. "Acceptance" gives a measurable outcome in the repository.

### P1

1. **Delete the unconsumed collector-proof block and the `Eval.Contract` import.**
   - Size S. Risk low.
   - Delete `Structural.lean:83-341,374-568` (keep `specsNonlin` and `axisSpecs`/`axisNames`). Move `Stmt.uids_eq` into
     `test/DSL/TraverseAxesSpike.lean` or drop it. Remove `:7-21`.
   - Acceptance: `Structural.lean` shrinks by about 420 lines; `grep -n "import LeanNCD.Eval" LeanNCD/DSL` is empty; all tests are green.
   - The file's own "DO NOT retire" note needs an owner decision (§6).
2. **One home for the `ScanStmt` and `Decl` accessors.**
   - Size S. Risk low.
   - Move `ScanStmt.writes/outputs/reads/publications/sourceStmts` into `Pipeline/Types.lean` and delete
     `routeWrites/routeOutputs/routeReads`.
   - Add `Decl.tensorName?`/`Decl.tensorAxes?` to `Ast` and delete `declaredTensorName?`, `Decl.axisCount` and Adapter's
     `tensorName`.
   - Acceptance: 3 + 4 duplicate defs become 0 duplicates; routed output is byte-identical (`RouteWeaveTest`).
3. **Make the prefix shared and lift validators once.**
   - Size S. Risk low.
   - Define `compile := compileToScheduled >=> route`. Add `liftExcept`/`guardK` and use it at the six re-throw sites.
     `checkDtypes` becomes `checkScheduledDtypes env (stmts.map .plain)` followed by the `recurMorphism` rejection.
   - Keep the precedence of the axis-kind, predicate and tropical checks within each statement exactly as it is.
   - Acceptance: one stage list; `Agreement.lean`'s `hcr` holds by `rfl`; the `| .error e => throw e` count in `Structural` goes from 5 to 0.
4. **Remove dead code.**
   - Size S. Risk low.
   - Delete `checkPredicateOutputs` and fix the five stale citations.
   - Delete `CompileError.linearWeightAmbiguous`, unless serialized diagnostics need it; check `Bridge` first.
   - Delete the `LinearProgram` alias once its 4 regression-only uses are renamed.
5. **Decide what `AxisKind` means (F1), starting with a fixture.**
   - Size S to start. Risk: semantic.
   - Write a surface fixture with `axis m : ℕ` and `S[i, m.] := softmax(X[i, m])`.
   - If kinds are meant to matter, resolve `kind` from declarations in `assignUIDs`. The relabel already has the memo; extend it to
     carry the declared kind. Then `normAxisNotReal` becomes reachable.
   - If kinds are not meant to matter, delete the two checks and errors and make the hand-built tests stop pinning them.
   - Acceptance: either the fixture is rejected, or `AxisKind` has no unreachable validator.

### P2

6. **Restructure `finalizeScans` as analysis, checks and assembly (3.4), with roles stored in the scan node.**
   - Size M. Risk medium: nine pinned error precedences, and 30 positional `.scan` matches in about 10 files.
   - Introduce `ScanNode` as a structure first, keeping a `ScanStmt.scan` pattern-compatible accessor.
   - Acceptance: the main def is ≤ 60 lines; the role closures go from 6 to 1 `roleOf`; `Eval/Plan/Compile.lean:324,957` read the
     stored roles; `StructuralTest`/`StateScatterTest`/`ScanCompileTest` are unchanged.
7. **Compute the `Collect` index once.**
   - Size M. Risk low.
   - Build `writerIndex : HashMap String (List Nat)` once and a `WriterGroup` record `{name, writers, needsB5, basis, sort}`
     instead of `groups.zip (agreed.zip bases)`. Have `validateScheduled` compute the groups once and pass them to `collectorShapeObligations`.
   - Acceptance: per-name writer scans go from 5 to 1; `writerGroupBasis` runs once per group; collection is byte-identical (the scatter
     manifest's 6/6 mutants still killed).
8. **Make `Decl` a record (3.5).**
   - Size M-L. Risk medium: `ToExpr`, Semantics proofs, tests.
   - Acceptance: `.typedLinear` arms go from 27 to 0; the complex "UNREACHABLE" arms go from 8 to 4 or fewer (the complex rejection stays in `buildDeclEnv`).
9. **One validity notion.**
   - Size M. Risk medium.
   - Either `compileToScheduled` ends in `validateScheduled` and returns the checked program, or its doc says "raw".
   - Make `route` derive external order from `orderedExternalNames` rather than the cached `Finset`. Warning: this may renumber
     external wires; `Bridge/Agreement` and `RouteSpec`'s `buildExtIndex` lemmas then need re-checking.
   - Acceptance: no consumer reads `ScheduledProgram.extNames` or `.env`, so the fields can be deleted.
10. **Front-end checks should test the affine form, not the constructor.**
    - Size S. Risk: a behaviour change.
    - `readsIterAhead` uses `idxAffineForm` (net coefficient on `u` and the bias). Verify the F15 hole first with a fixture.
    - `reclassifyLHSSlot` doing the same would make `1*l+1` a recurrence. That is an owner decision.

### P3

11. **Merge `Stmt.assign` and `Stmt.scatter` into a single record** with the scatter flag derived from `slotsBecomeScatter` (or a phase-stamped field).
    - Size L. Risk high: `RouteSpec` proofs, `Eval/Scatter`, 76 discriminating sites.
    - Acceptance: 56 `| .scatter` arms go to 0.
12. **Remove `recurMorphism`/`scanPre`** if the owner confirms they will not be supported.
    - Size L: `RouteSpec`, `Bridge/AcsetCodec`, 22 test files.
    - Acceptance: grep count goes from 132 to 0.
13. **Typed binding stage (3.1 + 3.2).** Size L. Do this only after P1-5 has decided what kinds mean.
14. **Move `CompileError` above `Ast`** so payloads can be typed (`TensorElementType`, `UID`), and add an `internal (where msg)` constructor
    for the six invariant-failure uses of `shapeMismatch`.
    - Size M. Risk: tests pin payloads.

### Leave alone (load-bearing)

- **`traverseAxes` itself.** It is the canonical axis traversal, and `Semantics/Source/RawCorrespondence.lean` proofs unfold it directly.
- **The `assignUIDs` proofs** (`forIn_insert_coverage`, `assignUIDMemo_covers`, `assignUIDs_mapUID_covered`, `_eq_inline`). `Semantics/Source/Adapter` and `RawCorrespondence` consume them.
- **`CheckedScheduledProgram`'s private constructor**, and `validateScheduled` re-deriving from `decls`. That is correct for a public
  raw boundary. The fix is to remove the cached fields, not to trust them.
- **The closed keyword categories, `(behavior := symbol)` and the `atomic("(" "where")` factoring.** These make grammatical
  facts out of things that would otherwise be elaboration checks.
- **The single definitions of `slotsBecomeScatter`, `producerSlots`, `toReadIdx` and `freeUID?`'s coverage of `.freeNorm`.** These are past
  silent-miscompile fixes with cross-call-site tests. They could move to a `Pipeline/Slots.lean` above `Ast`, but they must not be split up.
- **`isSortNeutral` and `writerVotes`.** They carry semantics, are pinned by the oracle-sort mutants, and look more arbitrary than they are.
- **Error precedence orders.** Any merge of validators must keep them as an explicit, ordered list.

## 5. Docs drift

| Location | Problem | Action |
|---|---|---|
| `Ast.lean:21-22` | says `Decl.tensor` "remains the binary64 declaration"; it is binary32 (`:315`) | update |
| `Elab.lean:107-108` | says "`uid` is assigned in … `resolveDecls`; `kind` is resolved there too"; in fact `assignUIDs` assigns uids and kind is never resolved (F1) | update |
| `Elab.lean:4-13`; `Syntax.lean:6-8` | "lower layers 1-2.5" (the file covers all layers); "23 categories" (there are 26); "elaborators … added in later tasks" | update |
| `Elab.lean:264-267` | base axis "recovered … during E2's lowering. REPORTED simplification" | point to `finalizeScans`/`adoptBaseIterAxes` |
| `Types.lean:37` | "no const/affine IdxExprs in reads" is false (`Structural:1110-1114`) | delete |
| `Types.lean:48-59` | `LinearProgram` history | archive with P1-4 |
| `Structural.lean:1021` | names `groupScans` | change to `finalizeScans` |
| `Structural.lean:7-21,374-389` | the E1 migration narrative and "DO NOT retire" | delete with P1-1 |
| `Structural.lean:25` | says "Axis identity … is name-based" | clarify that this describes source binding, not identity after binding (contradicts the root CLAUDE.md invariant as written) |
| `Eval/Eval.lean:89`, `Eval/Plan/Compile.lean:1556-1557`, `test/Eval/Plan/CompileTest.lean:1949,2101,2196` | cite the dead `checkPredicateOutputs` | update |
| `RouteFragments.lean:15-17` | "local by necessity" is false | delete with P1-2 |
| `Compile.lean:10` | "chains the eight §12.4 pipeline phases"; there are 12 stages | update |
| AGENTS.md line 34 (import structure) | the direction `Syntax→Elab→Ast` is wrong (Elab imports Ast; Ast imports Target); the `ScheduledValidation→Collect→RouteFragments`, `StateScatter` and `MaskPropagation` edges are missing; `Compile` also imports `MaskPropagation`/`StateScatter` | update |
| AGENTS.md line 65 (Pipeline Order) | omits `propagateStepMasks` | update |
| AGENTS.md lines 26, 54, 58, 61, 106-107 | single bullets of 300-900 words recording slice history (precedence lists, fixture names, record sections) | move to `papers/semantics/*_record.md`; keep 3-5 line contracts |
| AGENTS.md line 37 | the cross-layer import rationale is accurate, but it rests on lemmas with no consumer | update after P1-1 |
| `Exec/Uid.lean:62-146` | multi-paragraph histories inside constructor comments | keep one line each; move history to docs |

## 6. Open questions and unverified claims

- **Kinds (F1).** Are axis kinds meant to be semantic (ℕ vs ℝ), or vestigial? This decides between resolving and deleting. **Decided 2026-12-14 (`../refactor_program.md` section 3): D3 and probe P-2: not semantic, delete.**
- **Collector proofs (F4).** May the owner retire the "forward infrastructure" `map_uid_eq`/fusion lemmas? Which planned E1 consumer were they for (`papers/restructure_suggestions.md`)?
- **`recurMorphism`.** Is there any plan to support it? If not, P3-12 removes 132 mentions. **Decided 2026-12-14 (`../refactor_program.md` section 3): D4: remove.**
- **`.tensor` vs `.typedTensor .f32`.** Are these distinguished anywhere I did not grep (Python export, ACSet, printing)? Not verified.
- **`linear`.** Does `linear` (and its `bias` flag) differ semantically from `tensor` anywhere in the front end? Not checked.
- **Unverified claims:**
  - the orphan-base coupling through the shared `""` UID (F2) **[A0 probe P-4: confirmed, harm limited to a diagnostic]**;
  - the look-ahead escape through unmerged affine terms (F15) **[A0 probe P-3: confirmed for external reads; the plan refuses it for state reads]**;
  - Mathlib's derive handler supporting `List (Int × α)` (3.1) (not probed);
  - the effect of `route` using ordered external names on wire numbering (P2-9).
- **Not fully read:**
  - `Structural.lean:140-296` and `:386-466`: proof bodies, structure checked only;
  - the internals of `Lowering.lean` (only `schedule` and `route` heads);
  - `StateScatter`, `MaskPropagation`, `RouteSpec`;
  - `Eval` consumers (grepped, not read).
