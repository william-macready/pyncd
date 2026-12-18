# Section 5 review: Lean numerical interpreters (reference Eval, checked-plan Dense, f32, Executable)

> **Evidence appendix to [`../lean_architecture_assessment.md`](../lean_architecture_assessment.md).** Reviewed against commit `097db840` (14 Dec 2026); file:line references are valid at that commit only and will drift. Nothing here was built or run; `[verified]` = read in code, `[suspected]` = inference. Produced by an independent reviewer under the shared brief in [`00-method.md`](00-method.md).


Code state `097db840`. Paths are relative to `leanncd/`. Read-only review; nothing was built or run.

## 1. Map

**What is actually here: two interpreters, not four.**

| # | Interpreter | Files | Folds over | Carrier | Keyed by |
|---|---|---|---|---|---|
| 1 | Reference evaluator ("legacy", the oracle) | `LeanNCD/Eval/{Eval,Contract,Gather,Scatter,Scan,SizeInfer}.lean` | `ScheduledProgram` / source `Stmt` | `Float` only; f32 refused permanently (`rejectUnsupportedStorage`) | names + `HashMap UID Int` coordinate maps |
| 2 | Checked-plan Dense worker | `Plan/{Dense,EvalPlan,Block,Scan,Nonlin}.lean` (runner halves) | `RawEvalPlan` via private-constructor evidence | binary64 instance | positional slots, `List Int` coordinates |
| 2' | "f32 Dense" | `Plan/Dense32.lean` (+ `...32` twins inside the files above) | same | `Float32` instance | same |
| (3) | `Executable.lean` | 1069 lines | `CheckedEvalPlan` | not an interpreter | It is a JAX support gate and evidence validator (`JaxKernel`, `JaxExecutable`, `TropicalDir`, `JaxRenderProfile`). Its only consumers are `experiments/jax_bridge/EvalPlanCodegen.lean`, `test/.../ExecutableTest.lean`, `ScanJaxGateTest.lean` and one spike. |

So "reference vs Plan Dense vs f32 Dense32 vs Executable" collapses to: one oracle, one plan worker instantiated at two carriers, and one JAX policy file. `Dense32.lean` is not a second interpreter. The scalar traversal (`denseValueAtWith ops`, `Dense.lean:~240`) is shared by both carriers. What is duplicated is the graph, block, scan and nonlinearity dispatch above it (section 2.1). Beyond this section's scope there are further folds: the JAX emitter `EvalPlanCodegen.lean` (3099 lines, a fold to Python text), the Lean semantics tower (`Semantics/Interpret.lean`, which has its own `ScalarOps`), and test oracles (`ScanUnroll.independentRun`, `Scatter32OracleTest`, `ScanDense32Test oracle32`).

Sizes in scope: `Eval/` {Eval 190, Tensor 93, Gather 107, Scatter 88, Nonlin 287, Entry 21, Report 54}; `Plan/` {Dense 456, Dense32 70, Adapter 263, Adapter32 70, Block 376, Nonlin 294, Executable 1069}; `Exec/Uid.lean` 159. I also read `Contract.lean` (296), parts of `Error.lean`, `EvalPlan.lean`, `Check.lean`, and the runner end of `Plan/Scan.lean`. Comment lines outnumber code lines in several files (rough non-blank count): `Plan/Error` 2.5x, `Adapter32` 2.0x, `Adapter` 1.9x, `Executable` 1.8x (644 comment vs 363 code), `Dense` 1.5x, `Eval.lean` 1.4x.

**Call structure.** `TLProgram.eval` (`Entry`) -> `evalScheduled` (`Eval.lean`) -> `evalPlain` / `evalScan` / `evalScatter` -> `evalAssignSeeded` -> `gatherCast`. On the plan side, `prepareEvalPlan` (Compile) -> `runPreparedDenseOf` (`Adapter`) -> `runDensePlan`/`runDensePlan32` -> per-step `runDenseAssignAt` / `runDenseScatterAt` / `runDenseScan` / `runDensePointwise` / `runDenseAxiswiseAt`. `runDenseScan` calls `runDenseBlock`, which calls back into the per-step workers.

**What the two sides share, and what they duplicate on purpose.**
- Shared (verified):
  - the tensor shell `DenseTensorOf α`;
  - `UnaryOp.applyChecked`/`applyChecked32` and `maxNaN`/`minNaN` (+32), all in `Eval/Error.lean`;
  - all nonlinearity math: `Plan/Nonlin.lean` calls `PointwiseFn.apply(32)` / `AxiswiseFn.applyCore(32)` from `Eval/Nonlin.lean`;
  - `EvalReportOf`.
- Duplicated on purpose (an independent oracle):
  - gather semantics: out-of-bounds pad, unary applied after pad except in tropical statements, bool<->tropical cast (`Gather.gatherCast` vs `Dense.gatherFactorWith`);
  - affine/predicate evaluators (`evalIdx/evalPred/evalBool` vs `evalPos*` in `Coordinates.lean`);
  - fold order, the scatter loop, and the scan loop.
- Consequence worth stating: the differential gates (3832 + 17 cases) cannot discriminate errors in nonlinearity math, unary math or NaN-propagating min/max, because both sides call the same code. Those are pinned only by hand-written fixtures (`NonlinTest`, `Nonlin32Test`).

## 2. What is wrong or costly

### 2.1 Carrier abstraction has been invented five times, each slice not reading the last [verified]
The f32 work arrived as a sequence of slices, and each chose a different way to be generic over the scalar:

| Date | Where | Mechanism |
|---|---|---|
| 2026-09-17 | `Dense.lean:49` | `private structure ScalarKernelOps α` (decodeConst, zero, isTrue, binOp, applyUnary) |
| 2026-09-23 | `Adapter.lean` | `class StorageCarrier α` (only `kind`). Added after a review found guardless cores; its doc says "one guard line per body, not per public entry" |
| 2026-09-24 | `Eval/Nonlin.lean:14` | `private structure NonlinScalarOps α` (19 fields) |
| 2026-09-30 | `Plan/Block.lean:320` | `runDenseBlockWith` takes four worker functions as parameters |
| 2026-09-30 | `Plan/Scan.lean:~930` | `runDenseScanWith (zero negInf posInf : α) (runBlock : …)`, three constants passed positionally |

`Dense.lean`'s doc explicitly says the seam is "private data passed to a worker, not a global typeclass". `Adapter.lean` took the opposite design later and for a better reason (the guard lives in the core, so wrappers cannot drift). These are two conflicting patterns in one subsystem. By the repo's own Rule 7, the later and better-tested one (typeclass tied to the element type) should win.

Concrete duplication:
- `runDensePlan` (`EvalPlan.lean:320-352`) and `runDensePlan32` (`Dense32.lean:40-72`) are the same 33 lines. `diff` shows only the carrier type, the guard constant, the placeholder dtype default and the per-step callee names differ.
- 19 public per-carrier twins, most 1-4 lines plus a guard: `runDenseAssignAt/32`, `runDenseAssign/32`, `runDenseScatterAt/32`, `runDenseScatter/32`, `runDensePointwise/32`, `runDenseAxiswiseAt/32`, `runDenseAxiswise/32`, `runDenseBlock/32`, `runDenseScan/32`, `runDensePlan/32`, `pack/32`, `unpack/32`, `runPreparedDense/32`, `checkAssign/F32`, `checkScatter/F32`, `checkScanPlan/F32`, `checkPointwise/F32`, `checkAxiswise/F32`, `checkPlanBlock/F32`.
- The checker side already has private kind-parametric cores (`checkAssignCore kind`, `checkScatterCore`, `checkScanCore`, `checkPlanBlockCore`, `checkNonlinIOCore`), but they are private. So callers re-dispatch by hand: `match storageKind with | .float64 => checkX | .float32 => checkXF32` appears 11 times (`EvalPlan.lean` 5, `Block.lean` 4, `Executable.lean:407,463`) plus `Scan.lean:759` (`checkBlock := match kind …`). Each of the 11 repeats a 5-line match around two functions that differ only in a constant already passed to the core.
- `storageKind == .float…` guards: 17 sites in production (Adapter 3, Block 2, Dense 4, Dense32 1, EvalPlan 1, Nonlin 4, Scan 2). They are required (fixtures pin guard order). But ~6 of them exist only because each public door is its own core.

### 2.2 The scalar layer is twinned by hand at a lower level too [verified]
- `Eval/Error.lean` holds numeric semantics in a diagnostics file: `UnaryOp.applyChecked` + `applyChecked32` (6-arm match each), `maxNaN/minNaN` + `maxNaN32/minNaN32`.
- `NonlinScalarOps` and `ScalarKernelOps` overlap (zero, add, mul, max/min, exp-family) but are not related. `NonlinScalarOps.max` is Lean's `max` (non-NaN-propagating; `relu(NaN) = +0` relies on it, `Nonlin.lean:61-66`). `ScalarKernelOps.binOp .max` is `maxNaN`. Two different `max`es live in two records with the same field name. Any unification must keep both. This is the biggest trap in the collapse (section 3).
- f32 literals are repeated: `0xff800000`/`0x7f800000` appear in `Check.lean:121,124`, `Scan.lean:1002`, `Dense.lean`, `Types.lean` (docs), and `0x3f800000` in `Error.lean`, `Dense.lean`, `Check.lean`, `Nonlin.lean`. The Python runtime also hand-copies `_F32_CONST_BITS`. Each copy is an independent chance to mistype a bit pattern.
- Error types are twinned for the same reason: `PositionalInputError.unaryDomain (valueBits : UInt64)` and `unaryDomain32 (valueBits : UInt32)` (`Plan/Error.lean:151,159`).

### 2.3 The semiring is encoded six ways and the (semiring x carrier) product is enumerated by hand [verified]
1. `SortAlgebra | real | bool | maxPlus | minPlus` (`DSL/Ast.lean:139`), the source of truth.
2. `Combine` (4 Float fields, `Contract.lean:154`) with 4 instances, selected by `combineFor decls nm agg` (`Contract.lean:200`). `combineFor` does NOT go through `SortAlgebra`: it re-derives from `AggOp` plus `isPredicateDest`. The scan path goes `SortAlgebra -> .stateAgg -> AggOp -> combineFor`, a round trip that throws the sort away and rediscovers it from declarations (`Eval/Scan.lean:454-455`).
3. `ContractionAlgebra` + `ScalarConst` + `ScalarBinOp` (`Plan/Types.lean:98`), carrier-tagged data inside raw plans.
4. `StateInit {zero, negInf, posInf}` (`RawStep.lean`), `algebraStateInit` (`Plan/Scan.lean:330`, recognises a tropical algebra by matching its two ops), and `runDenseScanWith`'s three constants.
5. `TropicalDir {max, min}` plus `jaxRealCarrier` (`Executable.lean:240-285`).
6. `Semantics.ScalarOps K {zero one add mul}` (`Semantics/Types.lean:50`, other reviewer).

Hand-enumerated cells: `Check.lean:99-140` defines `admittedAlgebra`, `…Max`, `…Min`, `…F32`, `…F32Max`, `…F32Min`, `…Bool`, `tropicalAlgebraF32`, `admittedAlgebras`, `admittedAlgebrasF32`, `admittedAlgebrasFor`, `admittedAlgebrasForF32`. On top of those: `algebraForAgg`, `algebraForAggF32`, `algebraForDest` (`Compile.lean:713-752`), `TropicalDir.algebra` (4 arms), `jaxRealCarrier` (2 arms). There are 4 sorts and 2 carriers, but 7 constants and about 5 tables spread over 3 files.

Latent disagreement: `combineFor` checks `agg` first (`.max` wins even for a predicate destination); `Stmt.algebra` (`Ast.lean:568`) and `algebraForDest .bool _` check the predicate first. Both are correct for validated programs because `checkPredicateOutputs` forbids predicate+non-sum agg, and `evalScheduled` re-runs it. But the direct entries `evalAssignDtyped`/`evalScatter` do not, so the oracle and the plan compiler can disagree on a malformed statement.

Implicit encoding of "is this statement tropical": the reference decides it by value, `if zero == 0.0 then …` (`Gather.lean:98`), whereas the plan uses `alg.factorOp == .add` (`Dense.lean`, `gatherFactorWith`). Two different proxies for the same predicate.

### 2.4 Adding a nonlinearity touches 8 production files, only one of which is the documented one [verified by grep of `gelu`/`leakyrelu`/`l2normalize`]
Pointwise `PointwiseFn.foo`:
1. `DSL/Ast.lean:104` (inductive)
2. `DSL/Ast.lean:125` (`toBrOp` arm)
3. `DSL/Target.lean:~68` (`BrOp` constructor)
4. `DSL/Target.lean:~86` (`BrOp` to-string)
5. `DSL/Syntax.lean:~193` (keyword)
6. `DSL/Elab.lean:~184` (elaboration arm)
7. `Bridge/AcsetCodec.lean:81` and `:105` (hand-numbered encode and decode, 15 arms each; the wire-format index)
8. `Eval/Nonlin.lean:68-72` (`pointwiseWith` arm; constants in BOTH `floatNonlinOps` and `float32NonlinOps`)

Outside the core library: `experiments/jax_bridge/EvalPlanCodegen.lean:715-720` (name table, wildcard-free), `evalplan_affine_runtime.py:416-452` (formula, f32/f64 constants), plus fixtures in `NonlinTest`, `Nonlin32Test` and the Python smoke.

The Lean plan layer is genuinely function-agnostic: `Plan/Nonlin.lean`, `Compile`, `Block`, `Scan`, `EvalPlan`, `Dense32` name no `PointwiseFn`/`AxiswiseFn` constructor (verified: zero matches). The core arm is a single place, which is good. `Eval/AGENTS.md`'s "Add a new nonlinearity" row lists only items 1 and 8 and omits 2-7 and the JAX side.

Unchecked obligations for a new `AxiswiseFn` live only in prose:
- masked entries must be exactly 0 (`MaskPropagation.lean:11-14` relies on it);
- the function must be shape-preserving (`Plan/Scan.lean:~849` warns that a reducing axiswise fn silently breaks scan writes).
Neither is a test over an enumerable list, because `PointwiseFn`/`AxiswiseFn` have no `.all` list (unlike `TropicalDir.all` + `mem_all`).

### 2.5 Smaller findings
- **Dead public API** [verified]: `sigmoidT`, `tanhT`, `geluT`, `leakyReluT` (`Eval/Nonlin.lean:112-129`) have zero callers in `LeanNCD/`, `test/`, `experiments/`. `reluT`, `softmaxT`, `normalizeT`, `l2normalizeT` are used only by `test/Eval/NonlinTest.lean` (4 uses). All eight pre-date the `pointwiseWith`/`applyCore` entry points.
- **Duplicated sizing prelude** [verified]: `Eval.lean:149-156` and `Compile.lean:1643-1651` contain the same 8-line statement flattening (`boxedScratchNames` -> `sizingView` for `.plain`, scatter-to-assign for scan bodies, `.scanPre -> []`). The reference and plan front halves otherwise share `validateScheduled`, so this is the one seam they copy by hand. Followed by different callers of `inferAxisSizes`/`inferAxisSizesFromSignature`, then `checkCollectorShapes`. (Resolved by C4: both entries call the shared `sizeSchedule`.)
- **Tensor-vs-signature validation copied 6x** [verified]: `shape == sig.shape && data.size == ∏shape` with `storageMismatch` at `Dense.lean:204`, `EvalPlan.lean:339`, `Dense32.lean:56`, `Block.lean:344`, `Nonlin.lean:195`, `Adapter.lean:131`. The product `foldl (· * ·) 1` appears 12 times in `LeanNCD/`, although `DenseTensor.sizeOf` exists (in the Float-only namespace).
- **Two row-major implementations** [verified]: `DenseTensor.allCoords` (`Tensor.lean:73`, `partial def`, `List Nat`) vs `Plan.allCoords` (`Coordinates.lean`, structural, `List Int`); and `DenseTensor.flatIdx` (strides + zip fold) vs `Plan.flatIndex` (Horner). They are extensionally equal but nothing says so. The `partial` is unnecessary (the plan version proves a structural definition works).
- **Two step sums, with the same four kinds** [verified]: `PlanStep` (5 ctors) vs `BlockStep` (4: assign, scatter, pointwise, axiswise). `CheckedPlanStepEvidence` vs `CheckedBlockStepEvidence` likewise. The `sourceCheck` bodies are re-written: `EvalPlan.lean:214-232` vs `Block.lean:245-270`, and inside `Block.lean` the `.assign` and `.scatter` arms are byte-identical loops. `| .axiswise` is matched at about 30 sites across `LeanNCD/` and `experiments/` (EvalPlan 7, Compile 7, Block 4, RawStep 4, Scan 2, plus Codegen 4, …). `RawStep.lean` calls the separation deliberate.
- **Speculative generality** [suspected low cost]: `ScalarKernelOps.binOp` and `applyUnary` return `Except` "for a future complex carrier"; both instances are always `.ok`/total (`Dense.lean:61-73`, 99-121). Small, and it only costs a `do` block. I would not touch it unless the carrier class is introduced.
- **`Exec/Uid.lean`** is mis-filed [verified]: 159 lines, of which about 130 are `CompileError` (36 constructors, 28 carrying a bare `String`, ~60 lines of inline prose comments). `UID`, `UData`, `FreshM`, `freshUData` are the small part. Six files import it; `Semantics/Types.lean` imports it only for `UID` (it uses none of `CompileError`/`FreshM`/`UData`), so the semantics tower depends on the whole compile-error enum. Two constructors (`overlappingScatter`, `scatterInScan`) are producer-less; AGENTS says keep them. `UID := Nat` is an `abbrev`, so "axis identity by UID" is convention, not type [suspected: no measured confusion bug].
- **Reference evaluator performance smell** [suspected, irrelevant to correctness]: `boolReadCast` does a linear scan of `decls` (`isPredicateDest`) inside a closure called for every gathered value.

## 3. Category-theoretic and functional restructuring

### 3.1 What the structure really is
- **The plan language is a small initial algebra.** `PlanStep = Local(assign | scatter | pointwise | axiswise) + Scan(Block)` and a block is a list of `Local` steps. So there is one level of nesting, no scan-in-scan. Every consumer is a fold: checker (`checkPlan`, `checkPlanBlock`), runner (`runDensePlan`, `runDenseBlock`), slot accessors (`PlanStep.sourceSlots`), the JAX support gate, the emitter. Compile is the unfold from source.
- **A runner is a Kleisli composite.** Each checked step is a morphism `Store -> Except PositionalInputError Store`; a plan is `foldlM` of them. The `for` loops in `runDensePlan`, `runDenseBlockWith` and `runDenseScanWith` are exactly this.
- **Evidence is already parse-don't-validate.** Private-constructor `Checked*` types make the checker the only way to produce runner input. That is the right shape and should not be disturbed.
- **Carriers are models of one theory.** `Float` and `Float32` are two models of the same scalar signature (add, mul, min/max, exp-family, constants). The rounding map `Float -> Float32` is not a homomorphism for any of these operations, which is exactly why "never widen then narrow" is a hard rule and why a stored `storageKind` guard exists. A carrier class is the tagless-final interface to that theory; the guard is the runtime reflection of "which model".
- **The semiring is a sort in a theory plus an interpretation per carrier.** `SortAlgebra` is the syntax (4 elements). `Combine` (reference) and `ContractionAlgebra` (plan data) are two semantic representations. The map plan->semantic (`decode`) is the interpretation. "Mirrors the reference Combine" currently appears as a comment about ten times; as a law it would be a commuting square.
- **Reference and Plan Dense are folds over different initial algebras** (source `Stmt` vs `EvalPlan`) linked by `Compile`. The differential test is the naturality square. Sharing a traversal would erase the square, so it must not be shared.

### 3.2 Proposals, each tied to what it deletes or what it turns into a law

**A. One `Carrier α` class, extending the existing `StorageCarrier` (the P1).**
```lean
-- design sketch, not compiled
class Carrier (α : Type) where
  kind        : StorageKind                       -- replaces StorageCarrier
  const       : ConstSpec → α                      -- zero one half three negInf posInf geluScale geluCubic leakSlope
                                                   -- (f32: ofBits; NEVER OfScientific, avoids double rounding)
  add mul div neg sub : α → α → α  (or [Add α] …) -- native ops
  maxNaN minNaN : α → α → α                        -- tropical / Boolean ⊕ (NaN-propagating)
  maxLE         : α → α → α                        -- relu, softmax row max (NOT NaN-propagating)
  exp tanh sqrt pow log sin cos : α → α
  isTrue : α → Bool
  decodeConst : ScalarConst → Except PositionalInputError α   -- cross-tag refusal stays
  decodeInit  : StateInit → α                      -- replaces (zero negInf posInf) triples
```
`NonlinScalarOps` and `ScalarKernelOps` become derived views of it (or disappear); `runDensePlanOf`, `runDenseBlockOf`, `runDenseScanOf`, `runDenseAssignAtOf`, `runDenseScatterAtOf`, `runDensePointwiseOf`, `runDenseAxiswiseAtOf` take `[Carrier α]`, each with its guard `unless c.storageKind == Carrier.kind α` as its first statement (the Adapter pattern). Every `…32` becomes a one-line alias `:= runXOf (α := Float32)`. Public API and test names are unchanged, but the old names are deliberately kept as aliases, not deleted, so mutation manifests and fixtures survive. Expose `checkXCore` publicly as `checkX (kind) …` and make `checkXF32 := checkX .float32`; this alone removes the 11 `match storageKind` dispatches.

*What it deletes:* `runDensePlan32` body (33 lines), 4 function parameters of `runDenseBlockWith`, the triple of `runDenseScanWith`, 11 dispatch matches, ~2 private records (~50 lines incl. instances), the f32 bit patterns reduce to one list. *Invariants moved to type:* "this door cannot be called with a store of a different carrier than its evidence's kind" now follows from `α` plus one guard line per core, the same argument the Adapter fix wave made. *What must be preserved:* see 3.4.

**B. One `SortAlgebra.toAlgebra : StorageKind -> ContractionAlgebra` and `SortAlgebra.combine : Combine` (P1/P2).** Four sorts x two carriers gives one `match` with 8 cells (bool shared). `admittedAlgebra*` (7 defs), `algebraForAgg`, `algebraForAggF32`, `algebraForDest`, `TropicalDir.algebra`, `jaxRealCarrier` become one-liners over it (or are kept as `abbrev`s for test source compatibility). `combineFor decls nm agg` becomes `(sortOf decls nm agg).combine` with `sortOf` shared with `Stmt.algebra` (settles the predicate-vs-agg priority once). `StateInit` becomes `SortAlgebra.stateInit`; `algebraStateInit` stops pattern-matching op pairs. New law checks it enables (cheap `#guard`s):
- `∀ s k, toAlgebra s k ∈ admittedAlgebrasFor (dtype k s)`;
- `∀ s, decode (toAlgebra s .float64) = combine s` on identities and on a small sample grid including NaN, ±0 and ±∞.
That turns the "mirrors the reference" comments into a failing test when one side moves. Independence cost: the identities (0_K = -inf, etc.) become single-sourced. That is acceptable: they are the specification, not an implementation to cross-check; the folds and loops stay independently implemented.

**C. Merge the two step sums (P2, larger).** `LocalStep = assign | scatter | pointwise | axiswise`; `PlanStep = local LocalStep | scan RawScanPlan`; `BlockStep := LocalStep`. One `CheckedLocalStep` evidence, one `checkLocalStep kind sigs ctxRank`, one `runLocalStep`. Deletes the second evidence sum, the duplicated `sourceCheck` bodies (roughly 40 lines), and cuts the 5-way matches in `EvalPlan` and `Block` to the two meaningful ones (local vs scan). Touches `Compile.lean` (7 sites) and `EvalPlanCodegen.lean` (4 sites), so it is a cross-owner change; coordinate with the backend-IR and scan reviewers before doing it.

**D. Enumerable nonlinearities with laws (P2, small).** `PointwiseFn.all`/`AxiswiseFn.all` with `mem_all` guards (the `TropicalDir` pattern). Laws as `#guard`/property tests over the list:
- shape preserved;
- masked entries exactly 0 for every `AxiswiseFn` (this is what `MaskPropagation` assumes);
- f32 result within a stated tolerance of f64 (`Nonlin32Test` currently picks cases by hand).
Replace the 15-arm hand-numbered `brOpIdx`/`brOpOfIdx?` pair in `AcsetCodec` by a table derived from one list, or at least a round-trip law over `BrOp.all`.

**E. Where a categorical framing would NOT pay, with reasons.**
- A generic catamorphism/"plan algebra" record that all consumers instantiate. The runner loops are 8 lines; checkers, runners and emitters thread different state (availability array, store, Python text), and `checkStepGraph` already is the shared fold for checkers. A record of per-kind handlers would only relocate the 5-arm match.
- Indexing evidence by carrier (`CheckedEvalPlan (k : StorageKind)`) so guards become compile-time. In principle it deletes about 11 runtime guards and their fixtures, but `checkPlan` derives the kind at runtime from a signature table (existential packaging through `prepareEvalPlan`/`PreparedPlan`/JAX), and the owner's fixtures deliberately pin guard order for hand-built mismatches. L effort, low marginal benefit once A is done. Reconsider only if guards keep multiplying.
- Making the reference evaluator generic in `α`. It would hand over a free f32 oracle but contradicts the documented decision that the reference is binary64 and that binary32 fixtures must be bit-pinned independently (see open question 1).
- Free monad / `Type`-indexed plan GADT, `UID` newtype refactors: no measured defect they would remove in this section.

### 3.3 Fold sharing versus proof and mutation structure
- Proofs: there are almost none here. The only in-tree theorems in `Dense.lean` are two `example`s about `foldScalars` (`rfl`, `foldl_append`), which survive any refactor that keeps `foldScalars`. No formal tie from `Semantics/` to `Dense` exists (`NativeLegs.lean` runs both and compares). A fold expressed as `foldlM` over steps would make a future simulation proof easier than the current `for … store := store.set!` loops, but nothing needs it now.
- Mutation tests: 820 recorded mutants across `papers/**/*_mutations*.json`, anchored on literal `old -> new` text of source. 36 of them target `Plan/{Dense,Dense32,Block,Nonlin,EvalPlan,Adapter*}.lean` (6 are "storage-kind guard deleted"), 17 in `Dense.lean`, 29 in `Executable.lean`, 33 in `Compile.lean`. A refactor that moves a guard changes the anchor text and requires re-baselining those manifests. So: keep one guard per core, at the same position (first statement), and keep the old names as thin aliases; the number of guard mutants falls (one per core, not per twin) and the survivors become more meaningful. Do the refactor in the `grep`-able order checker-dispatch first (no runtime change), runners second.

### 3.4 Independent precision doors that must be preserved
1. Native `Float32` arithmetic at every primitive; no widen/narrow (the documented `[16777216, 1, -16777216]` discriminator).
2. f32 constants as exact bit patterns (including gelu scale/cubic and leaky slope); an `OfScientific Float32` literal can double-round.
3. The two distinct `max`es (`maxNaN` for ⊕, Lean `max` for relu/softmax row max). They must be separate fields.
4. `ScalarConst` carrier tags and `constMatchesDtype`/`decodeConst` refusal (or its replacement by a carrier-neutral const spec, which makes the cross-tag state unrepresentable; see P3).
5. `.bool` is a tag over the graph's real carrier, decoding to that carrier's exact 1/0, and Boolean runtime values are NOT coerced to 0/1.
6. Storage-kind guard is the FIRST statement at every public door; adapter named entries order (`checkPreparedBindings` before guard) is the documented exception.
7. Reference refuses f32 at every entry.
8. Separate `unaryDomain` (UInt64 payload) and `unaryDomain32` (UInt32 payload): fixture-pinned payload types; do not merge without the owner's say-so.

## 4. Concrete improvements (prioritised)

| # | Change | Size | Risk | Behaviour-preserving how | Acceptance (measurable) |
|---|---|---|---|---|---|
| P1-1 | Publish `checkXCore` as kind-parametric `checkX (kind)`; make `checkXF32` one-liners; replace the 11 `match storageKind` dispatches | S-M | low | Pure renaming plus delegation; `checkXF32 := checkX .float32` is definitionally the current body | `grep -c "=> check.*F32" ` over `Plan/*.lean` and `Executable.lean` goes from 11 to 0; `lake build` of `Tests` and all existing fixtures unchanged |
| P1-2 | `Carrier α` class (section 3.2 A); `runXOf` cores; `…32` become aliases; delete `runDensePlan32` body and `runDenseBlockWith`/`runDenseScanWith` parameter tuples | M | medium (guard text moves; re-baseline ~6 guard mutants) | Byte-identical results: the f32 instance is the existing `float32Ops`+`float32NonlinOps` fields; run the existing 3832/17 differential gates, all `*32` fixtures, f32 JAX smokes, and the f32/Float guard-order fixtures | `private structure .*Ops` count 2 -> 0 (or 1 internal view); hand-written `…32` function bodies 19 -> ≤6 one-line aliases; `runDensePlan32` body 33 lines -> 1; production `storageKind ==` guard sites 17 -> ~11 |
| P1-3 | `SortAlgebra.toAlgebra`/`combine` (3.2 B); delete hand tables or re-express them; share `sortOf` between `combineFor` and `Stmt.algebra`; add the two law `#guard`s | S-M | low-medium (tests construct algebras; keep the old names as `abbrev`s) | Law guards compare new and old values for all 8 cells before deleting the old defs; the differential and `*Mutations` for `admittedAlgebra*` still apply | Hand-enumerated algebra cells (7 consts + 5 tables over 3 files) -> one 8-cell function; predicate-vs-agg priority defined once; new law `#guard`s pass |
| P2-1 | Extract the sizing prelude (`Eval.lean:149-156` / `Compile.lean:1643-1651`) into `CollectorShape.lean` as `sizingStatements checked` | S | low | Move code, both callers call it; error behaviour untouched | the 8-line flatten appears once; `Eval.lean` and `Compile.lean` build |
| P2-2 | Tensor-vs-signature validation helper `DenseTensorOf.checkAgainst slot sig : Except PositionalInputError Unit` | S | low | Same constructors, same order | 6 copies -> 1; `grep "storageMismatch"` in `Plan/*.lean` outside `Error.lean` goes 6 -> 1 |
| P2-3 | Delete dead `sigmoidT`/`tanhT`/`geluT`/`leakyReluT`; keep the four used by `NonlinTest` or migrate that test to `PointwiseFn.apply`; add `PointwiseFn.all`/`AxiswiseFn.all` + law tests (3.2 D) | S | low | No production caller | -4 definitions, the mutation `reluT` fixture still passes; law tests fail if a new `AxiswiseFn` leaves masked entries nonzero or changes shape |
| P2-4 | Merge `BlockStep` into `PlanStep` as `LocalStep` (3.2 C) | M-L | medium; cross-owner | Compile and Codegen adapt mechanically; checker order is preserved by `checkStepGraph` | second evidence sum deleted; Block `sourceCheck` (~25 lines) merged with EvalPlan's; 5-way `| .axiswise` match sites cut from ~30 to ~18 |
| P2-5 | Update the "add a nonlinearity" checklist in `Eval/AGENTS.md` to the real list (section 2.4) and add the JAX side | S | none | docs | checklist lists the 8 Lean files + 2 JAX files |
| P3-1 | Split `Exec/Uid.lean`: `UID`/`UData`/`FreshM` stay; `CompileError` -> `DSL/CompileError.lean`; `Semantics/Types.lean` imports only UID | S | low (6 importers) | Pure file move + imports | `Semantics.Types` no longer transitively imports `CompileError`; renamed file builds |
| P3-2 | `Float`-class operator syntax for nonlinearity formulas (`[Add α] [Mul α] …` + a small `Floating α` for exp/tanh) so `gelu` reads `half*x*(1+tanh(c1*(x+c2*x^3)))` instead of 8 nested `o.mul` | S-M | low-medium (association must stay identical; `NonlinTest` pins bits) | same operator tree | formulas readable; `Nonlin*Test` bit-identical |
| P3-3 | Carrier-neutral `ConstSpec` in `ContractionAlgebra` (drop `ScalarConst`, `constMatchesDtype`, the F32 algebra tables, `decodeConst` mismatch arms) | L | high (plan IR, 66 production + 54 test uses, JAX emitter reads constants) | Only after P1-3 | cross-tag algebra becomes unrepresentable. Owner decision needed |
| P3-4 | Unify `DenseTensor.allCoords`/`flatIdx` with `Plan.allCoords`/`flatIndex` or add an equality `#guard` sweep; make `allCoords` structural | S | low | extensional equality check first | one pair of definitions or one law test |
| P3-5 | Consider moving `Executable.lean` (+ `JaxRenderProfile`, `TropicalDir`) next to `EvalPlanCodegen` | M-L | medium (Tests default target imports it) | module move | `LeanNCD/Eval/Plan/` has no JAX-policy vocabulary |

Suggested order: P1-1, P1-3, P1-2 (they share a carrier/sort vocabulary), then P2-1/P2-2/P2-3/P2-5 as filler, P2-4 only if the scan reviewer's plan also changes `PlanStep`.

### Leave alone (looks redundant, is load-bearing)
- Reference evaluator's own gather/affine/predicate/fold/scatter/scan code. It is a deliberately independent oracle; sharing it with `Dense` would collapse the differential gate. Do not replace `evalIdx/evalPred/evalBool` with the positional evaluators or vice versa.
- The `…32` public names, guard-first order, `ScalarConst` tags, bit-pattern constants, the two `max`es, `.bool` as tag, `unaryDomain32` payload type: fixture- and mutant-pinned (section 3.4).
- `checkStepGraph`/`WiringNode`: already the right shared fold for checkers.
- Compatibility shims in `Tensor.lean` (`DenseTensor.mk/.shape/.data`) and `Report.lean` (`EvalReport.mk/.env/.warnings`): pinned by `TensorTest` fixture 15 and `AdapterTest` fixture 11; cost is about 6 tiny defs.
- Producer-less `CompileError`/`PlanError` constructors (`overlappingScatter`, `scatterInScan`, `dtypeMismatch`): the AGENTS pitfall says keep.
- Private-constructor `Checked*` evidence and the "no raw-plan-plus-ops public entry" rule. `Carrier` must not add an unchecked door: keep `denseValueAtWith` private.
- `foldScalars` + its two `example`s: the only theorems in this area.

## 5. Docs drift

- `Eval/Plan/AGENTS.md`, `RawStep.lean` row: says `BlockStep` is `.assign/.pointwise/.axiswise`; code also has `.scatter` (`RawStep.lean:89`). Update.
- `Eval/AGENTS.md`, "Add a new nonlinearity" entry: incomplete (section 2.4). It also names `reluT … l2normalizeT` as live instantiations; four have no callers. Update, then delete the dead ones.
- `Plan/Dense.lean:346-352` (the "dense scatter worker (S-A Task 4)" header): "A scatter step is still unreachable from source syntax; that is Task 5." Stale: top-level scatter is reachable from source (`lowerArith`, `Plan/AGENTS.md` itself says so). Delete the sentence.
- `Plan/Dense.lean:451-454` (history of where `runDensePlan` "used to live (C3)"), `Tensor.lean:5-9` ("Before 4h this file also defined `abbrev EvalError := String`"), `Report.lean` ("Moved here verbatim from Eval.lean (C4)"), `Eval/Plan/Dense.lean:34-45` and `Adapter.lean` multiple "(final-review fix wave)"/"Task 4" attributions: changelog-as-documentation. Move to the slice records in `papers/` and keep one line of rationale. 5 of 16 files I counted have >= 8 slice/task markers (`Plan/Error` 27, `Executable` 21, `Dense` 19, `Adapter` 10, `EvalPlan` 8).
- `Eval.lean:evalScheduled` docstring (about 60 lines, comment/code 1.4): reads as a history of bugs ("this boundary used to EXECUTE them"). Replace with the contract (validation order table: `validateScheduled` -> f32 refusal -> B3 -> sizing -> shapes -> execution) and move the narrative to the reference-alignment record. `Compile.lean`'s Step 0 comments repeat the same story.
- `Plan/Dense.lean` header: "private data passed to a worker, not a global typeclass". Contradicts `Adapter.lean`'s `StorageCarrier` class (later, section 2.1). Reconcile when P1-2 lands.
- `Plan/Dense.lean` claims "Independent of the legacy evaluator by construction": true for gather/contract/scan, false for nonlinearity math, unary math and NaN min/max (shared, section 1). Say so; it affects how much weight the differential gates carry for nonlinearities.
- `Executable.lean` module doc has a 15-line "NOTE (Thread 5 Task 5, Step 6 grep gate …)" about which identifiers the architecture paper names. Process residue; delete.
- `Eval/AGENTS.md` Import structure paragraph: accurate as far as I checked (`Entry` joins `Eval` + `DSL.Compile`; `Eval.lean` does not import the compiler).

## 6. Open questions and unverified claims

**Questions for the owner**
1. Is the reference evaluator's permanent f32 refusal meant to forbid a generic `Eval α` instantiated at `Float32` as an *additional* f32 oracle, or only to forbid narrowing binary64 results? (A generic reference would give a free independent f32 check; I did not propose it because the docs call the refusal permanent.)
2. Is `Executable.lean` (1069 lines, JAX policy, no production consumer) meant to live in the core library, or is that location historical (it is still built by plain `lake build` only because a test imports it)?
3. Appetite for P3-3 (carrier-neutral constants in the plan IR)? It removes a class of "wrong-precision algebra" states by construction but changes raw plans, 54 test uses and the JAX emitter.
4. Are the per-door guard-order fixtures meant as specification or as defense-in-depth for hand-built evidence? That decides whether kind-indexed evidence (3.2 E) is ever worth reconsidering.
5. Are `sigmoidT`/`tanhT`/`geluT`/`leakyReluT` referenced from anywhere outside the Lean tree (Python bridge, notebooks)? I only grepped `*.lean` under `LeanNCD/`, `test/`, `experiments/`, `spikes/`.

**Not verified / not covered**
- I did not read `Eval/Scan.lean`, `Plan/Scan.lean` (beyond the runner and one checker excerpt), `Compile.lean`, `Check.lean` beyond the algebra tables and dispatch, `Signature.lean`, `Prepared.lean`, `EvalPlanCodegen.lean`, any test body, or any Python. Claims about those are from grep counts and doc comments, tagged accordingly.
- The "about 30 sites" for 5-way step matches is a grep count of `| .axiswise` lines; it includes non-plan matches (DSL pipeline files) and is an upper bound for plan-IR sites (about 20 in `Eval/Plan/` + Codegen).
- The 11 dispatch matches and 17 guards are line counts from grep and manual reading of the cited lines, not an AST count.
- I did not build, so I have no evidence on the compile-time effect of a typeclass-based `Carrier`; Lean 4.30 instance resolution on `Float`/`Float32` should be cheap, but typeclass-heavy `Except` code can slow elaboration of `Dense.lean`. Check with `lean_profile_proof`-style timing on a prototype before committing to P1-2.
- Mutation-manifest counts come from parsing `papers/**/*.json` for `file` keys; manifests I could not parse (non-dict shapes) were skipped, so the 820 is a lower bound.
