# Section 3: specialization, shape/size inference, the EvalPlan IR and its checker (scans excluded)

> **Evidence appendix to [`../lean_architecture_assessment.md`](../lean_architecture_assessment.md).** Reviewed against commit `097db840` (14 Dec 2026); file:line references are valid at that commit only and will drift. Nothing here was built or run; `[verified]` = read in code, `[suspected]` = inference. Produced by an independent reviewer under the shared brief in [`00-method.md`](00-method.md).


Code state: `097db840`. All counts come from grep/wc/awk over the worktree. `[verified]` means I read the code. `[suspected]` means inference.
Scan internals (`Plan/Scan.lean`, `Eval/Scan.lean`, `compileScan` at Compile.lean:922-1511) belong to another reviewer. I describe them here only at their interface.

---

## 1. Map

**Sizing (reference side, shared by both backends)**
- `Eval/SizeSolve.lean` (347 lines). A pure RREF-over-ℚ solver over `SizeConstraint`.
- `Eval/SizeInfer.lean` (193 lines). `inferAxisSizesCore seed shapeOf stmts` runs the fixpoint over read positions plus scatter-output shapes. It has two adapters: `inferAxisSizes` (env of tensors) and `Plan/Signature.inferAxisSizesFromSignature` (signature table; as of C4 the plan compiler uses `InputSignature.shapeOf` through the shared `sizeSchedule`, and the wrapper lives only in the experiments' certificate Support module).
- `Eval/CollectorShape.lean` (42 lines). `checkCollectorShapes`, `sizingView` and `boxedScratchNames`. Both entry points use them.
- `Eval/Slots.lean` (34 lines) holds `normAxisUidOf` and `outputShape`.
- `Eval/Shape.lean` (44 lines) is an umbrella re-export with 2 importers.
- `Eval/Contract.lean` (296 lines) is the reference contraction plus semiring selection (`Combine`, `combineFor`, `boolReadCast`). It also holds the axis-UID helpers the compiler imports (`termAxisUIDs`).
- `Eval/Error.lean` (518 lines): `ShapeError`, `SolveDiagnostic`, `EvalError` (48 constructors), `EvalWarning`, and their renderers. It also holds scalar semantics: `UnaryOp.applyChecked`/`applyChecked32` and `maxNaN`…`minNaN32` (lines 230-277).

**Positional IR (data)**
- `Plan/Types.lean` (105 lines): `ScalarDType`, `TensorSignature`, `InputSignature`, `ScalarConst`, `ScalarBinOp` and `ContractionAlgebra`. The algebra is an open record of 2 ops plus 2 constants.
- `Plan/Kernel.lean` (189 lines): `AffineMap`, `ReadPlan` (with 3 flags: `unary`, `boolToTropical`, `realToBool`), `PosAffine`/`PosPredArith`/`PosBoolExpr`, `FactorPlan`, `TermPlan` (iteration basis plus 3 position arrays), `AssignPlan` and `ScatterPlan`.
- `Plan/RawStep.lean` (176 lines): `BlockStep` (4 constructors), `RawPlanBlock`, `RawScanPlan` and `PlanStep` (5 constructors, which is BlockStep plus scan).
- `Plan/Graph.lean` (24 lines): `RawEvalPlan {tensorSigs, inputSlots, steps}`.

**Checker and evidence**
- `Plan/Check.lean` (515 lines):
  - algebra tables (3 f64, 3 f32, 1 bool);
  - `deriveStorageKind`;
  - `checkAssignCore kind`, exposed as `checkAssign`/`checkAssignF32`;
  - the scatter extent/range rules (`scatterDestExtent`, `scatterRangeViolation`);
  - `checkScatterCore kind`.
- `Plan/Block.lean` (376 lines): the shared wiring loop `checkStepGraph`/`WiringNode`, plus `checkPlanBlock`.
- `Plan/EvalPlan.lean` (382 lines): `checkPlan`, `CheckedEvalPlan`, `runDensePlan`, `PlanStepError` and `PlanCompileCause`/`PlanCompileFailure`.
- `Plan/Prepared.lean` (245 lines): the name sidecar (`RequiredBindings` with a `Perm` proof, `PlanBindings`, `PreparedPlan`, `checkPreparedBindings`).
- `Plan/Error.lean` (561 lines): 13 inductives. Constructor counts are `PlanError` 29, `CapabilityError` 14, `ScanCompileError` 27, `PositionalInputError` 14, and 9 smaller families.
- `Plan/Coordinates.lean` (84 lines): row-major primitives and the positional predicate evaluator.

**Compiler**: `Plan/Compile.lean` (1,909 lines). Function inventory:
- Preflight (lines 46-365): `checkDecl`, `checkLHSSlot`, `checkScatterLHSSlot`, `checkScanScatterLHSSlot`*, `checkNonlinScatter`, `checkFactor`, `checkNonlinTopLevel`, `checkNonlinScanBlock`*, `checkAggOp`, `checkStmt`, `checkScanLHSSlot`*, `checkScanBlockStmt`*, `checkScanStmt`*, `capabilityPreflight`.
- Error lifting (lines 369-399): `liftCapability`/`liftShape`/`liftPlanError`/`liftBindings`/`liftNonlin`/`scanErr`.
- State pins: `checkPlainStatePins`, plus `checkScanBlockStatePins`*.
- Destructuring and placement helpers: `orderedExtNames`, `freeUidOrFail`, `assignPartsOrFail`, `scanPartsOrFail`*, `scanOutputUids`*, `scanPlacementUids`*, `scanPlacementRows`*, `scanOutputRowExtent`*, `scatterPlacementOrFail`, `scatterRangeOrFail`, `firstDuplicateUID`, `resolveSizeOrFail`, `substitutePins` (plus an in-file `#guard`).
- Predicate lowering: `lowerPredArithPos`/`lowerBoolExprPos`/`lowerFactorPredicate`/`lowerMaskPredicate`.
- Algebra selection: `algebraForAgg`/`algebraForAggF32`/`algebraForDest`.
- Statement lowering: `residualizeAssignment`, `resolveNonlinAxis`, `retainedAxisPos`.
- Scans: `CompiledScan`* and `compileScan`* (590 lines).
- Driver: `prepareEvalPlan` (1513-1907, **one 395-line `do` block**).

`*` marks scan-specific code.

**Who calls whom.** `prepareEvalPlan` runs these steps:
- Step 0: `validateScheduled` (DSL).
- Step 0b: `scheduleStorageKind`.
- Step A: `capabilityPreflight`.
- Step B: a signature loop.
- Step C: `inferAxisSizesFromSignature`, then `checkCollectorShapes` (now one call, `sizeSchedule`, shared with the reference; C4).
- Step D: emission per `ScanStmt`, via `residualizeAssignment`, `compileScan` and the scatter helpers.
- Step E: `checkPlan`, which re-runs every local checker plus `checkStepGraph`.
- Step F: `checkBindings`, building a `PreparedPlan`.

`Adapter`/`Adapter32` then call `checkPreparedBindings` and `runDensePlan`/`runDensePlan32`. The JAX bridge (`Executable.lean`, `EvalPlanCodegen.lean`) consumes `CheckedEvalPlan` and **re-runs `checkAssign`**.

---

## 2. What is wrong or costly

### F1. The algebra (semiring) is recognised from its representation instead of being carried as a tag. Selection lives in 4 places and recognition in 3. [verified]

The DSL already has the right tag: `SortAlgebra | real | bool | maxPlus | minPlus` (DSL/Ast.lean:139), with `Stmt.algebra` (Ast.lean:568). The IR throws it away and stores `ContractionAlgebra`, an open record of which only 7 values are admitted (Check.lean:37-139). Consumers then recover the tag by pattern-matching ops.

Selection, from statement to algebra:
- `Stmt.algebra`: predicate wins, then `agg`.
- `algebraForAgg`, `algebraForAggF32` and `algebraForDest` (Compile.lean:713-752).
- The reference `combineFor` (Contract.lean:200), where **agg wins over predicate**. This is a different priority order. It agrees only because `checkPredicateOutput` forces `agg = .sum` on predicate destinations.
- `residualizeAssignment` recomputes `tropical` from `agg` alone (Compile.lean:783).

Recognition, from algebra back to sort:
- `algebraStateInit` matches `(factorOp, reduceOp)` (Scan.lean:330).
- `checkAssignCore` tests `factorOp == .add && (reduceOp == .max || …)` (Check.lean:328).
- `TropicalDir.ofAlgebra?`/`ofAlgebraFor?` look the record up in a table (Executable.lean:279-287). `TropicalDir` is a second, partial copy of `SortAlgebra`.

Both carriers carry parallel tables: `admittedAlgebras` and `admittedAlgebrasF32`, `admittedAlgebrasFor` and `admittedAlgebrasForF32`, and `tropicalAlgebra` and `tropicalAlgebraF32`. On top of this, `checkAssignCore` spends 3 clauses (`algebraNotAdmitted` and 2× `constDtypeMismatch`) checking that the record is one of the 7 legal values.

**Why it hurts.** Adding a semiring touches about 10 sites across 5 files, and none of them is compile-guided except `TropicalDir`.

### F2. `residualizeAssignment` computes an algebra that every caller then overwrites. [verified]

It returns `algebra := algebraForAgg agg` (Compile.lean:839). All 5 callers (lines 1167, 1292, 1325, 1735, 1792) then override it with `{ plan with algebra := algebraForDest destDtype rhs.agg }`, at 7 sites (1182, 1295, 1334, 1741, 1812, 1829, 1847).

The docstring of `algebraForDest` (lines 738-743) justifies the override: it keeps the scan call sites "byte-for-byte unchanged (Task 4.4 scope)". Every scan site now overrides too, so that reason has expired. The function already takes `destIsBool`, and `dtypeOfDecl (declEnv[nm]?)` is evaluated 13 times in the file.

`residualizeAssignment` also has **14 positional parameters**:

```
sizes warnings stmtName contextUids contextShape outputUids pins resolveSource isBoolSlot destIsBool destSlot outputShape agg terms
```

Two closures are re-written at every call site: `resolveSource` (4 near-identical bodies) and `fun s => (sigsNow[s]?).any (·.dtype == .bool)` (5 copies).

### F3. The "statement to steps" emission is written three times, and the scatter emission twice. [verified]

The `.identity | .pointwise | .axiswise` emission (allocate the preactivation slot, maybe allocate a result slot, push `.assign`, push the nonlinear step, lower the mask) appears at:
- the top level: Compile.lean:1799-1856;
- the scan base: 1187-1211;
- the scan step: 1339-1373.

Top-level scatter emission (1700-1752) and scan-scratch scatter emission (around 1265-1308) are a near-copy. Each copy carries its own accumulator names: `tensorSigsAcc`/`stepsAcc`/`slotOf`, versus `baseSigs`/`baseSteps`/`baseLocalOf`, versus `stepSigs`/`stepSteps`/`scratchSlotOf` plus `stepAssignPlans` and `stepMaskOf`.

The step-block copy also maintains `stepMaskOf` and `stepAssignPlans`. These are **parallel arrays** beside `stepSteps`: one entry per step, but pushed by hand in each arm (lines 1305-1307 and 1342/1350/1372). A forgotten push would silently misalign causality guards with their steps. That is the scan reviewer's territory, but the duplication is caused by the missing shared emitter here.

### F4. `prepareEvalPlan` is one 395-line imperative block. Warnings are threaded by hand 75 times. [verified]

Step D mutates 7 accumulators: `slotOf`, `tensorSigsAcc`, `inputSlotsAcc`, `requiredInputsAcc`, `stepsAcc`, `materializedAcc` and `stateSlotInfo`. `inputSlotsAcc` and `requiredInputsAcc` are built "in lockstep" (line 1895), which is a parallel-array pair. Step F then re-validates them with `checkBindings` (line 1898).

`warnings` is fixed after Step C (line 1651) and empty before it. Even so, 75 sites mention it (`liftX warnings`, `scanErr warnings`, `warnings := []`, `, warnings }`), and 6 helper functions exist only to inject it (lines 369-399). Everything after Step C could return `Except PlanCompileCause`, wrapped once with `mapError ({cause := ·, warnings})`.

The default signature literal `{ shape := #[], dtype := .f64 }` (or `.f32`) appears 12 times as a "totality formality" default, with **inconsistent** dtypes (lines 1677/1733/1788 use `.f64`, 1874/1510 use `.f32`). The file has 14 "unreachable"/"totality formality" comments and 90 `getD` calls.

### F5. Preflight validates and returns `Unit`, so Step D re-destructures with fallible helpers. [verified]

`capabilityPreflight` returns `Except CapabilityError Unit`. Step D then re-matches the same constructors through `freeUidOrFail`, `assignPartsOrFail` and `scanPartsOrFail`, which throw the same `CapabilityError` constructors for cases the docstrings call unreachable (lines 466-507), plus a `.scanPre` arm that is unreachable (1879-1881).

Four preflight functions are total no-ops kept for "uniformity": `checkFactor`, `checkNonlinTopLevel`, `checkNonlinScanBlock` and `checkAggOp` (lines 188-227) all return `pure ()` on every arm. With their docstrings, that is about 55 lines of history.

This is the textbook parse-don't-validate miss. The preflight should return the admitted shape, for example `PlainAssign {nm, outputUids, rhs}`, so emission cannot fail on it.

### F6. Retained producer-less error constructors rest on a serialization claim that is false. [verified]

At least 9 constructors have no producer:
- `CapabilityError`: 6 of its 14 (`scanNode`, `maskOrPredicate`, `unaryFactor`, `unsupportedAgg`, `booleanOutput`, `dynamicShape`; grep over LeanNCD/experiments outside Error.lean finds 0 throw sites);
- `NonlinCompileError.maskedAxiswiseNotSupported`;
- `PlanStepError.f32UnsupportedStep`;
- `PlanError.unaryNotAdmittedForDtype`, which also has 0 test mentions.

The stated reason is that "a serialized Wave C rejection may still carry it" (Compile.lean:43, 181, 315). **There is no serializer.** There is no `ToJson`/`FromJson` anywhere under `LeanNCD/Eval` or `experiments`, and `RawEvalPlan` has no codec. Graph.lean:6 says "accepted from a compiler or codec", but only the compiler and tests construct one.

Plan/AGENTS.md:124 elevates the practice to a rule ("Don't delete producer-less constructors"). Nobody pays the price this rule assumes; everyone pays for the dead arms in every exhaustive match and renderer.

### F7. Eleven copies of the same error renderer, caused by 4 missing `deriving Repr`. [verified]

> **Erratum (2026-12-16, assessment P-13).** The premise does not hold. Derived `Repr` prints the full constructor path, which equals no copy's text, and the copies render `.shape` through the curated `ToString ShapeError`, so `deriving Repr` would change every copy. The grep has 13 hits, not 11: `golden/GoldenCapture.lean` and an uncompiled spike were added, and `OracleSortRules:367` and `B5NativeTest:266` are not renderers. Eight copies print one text. The fix is one exported `PlanCompileCause.render`, not `deriving Repr` (see P1-1 below and refactor program B2a).

`PlanCompileCause` cannot derive `Repr`, because `ShapeError`, `SolveDiagnostic`, `UnsizedAxisSite` and `EvalWarning` derive only `DecidableEq` (Eval/Error.lean:47-60, 115-143, 177-179). EvalPlan.lean:352-380 spends 2 docstrings explaining this.

The workaround is a hand-written `PlanCompileCause → String` renderer, which I count in **11 files**: `Semantics/Source/Differential.lean:349`, `experiments/jax_bridge/EvalPlanCodegen.lean:524`, and 9 test files (`CompileTest`, `ScanCompileTest`, `DefaultF32Test`, `ScanDense32Test`, `Adapter32Test`, `AdapterTest`, `DifferentialTest`, `B5NativeTest`, `test/Semantics/OracleSortRules`).

Separately, the two error trees have opposite philosophies. Eval-side errors have exactly one hand-written renderer each, and the module docs say tests depend on their output byte for byte. Plan-side errors have no renderer at all: consumers `repr` them.

### F8. The error taxonomy uses three locator conventions, and one wrapper constructor is misnamed. [verified]

- `CapabilityError`: all 14 constructors carry `(context : String)`, built as `s!"{stmtName}: iterAt {a.name}"`, so the locator is stringly typed.
- `ScanCompileError`/`NonlinCompileError` carry structured locators: scan, state, `isBase`, stmtIndex, term, factor.
- `PlanError` mixes local errors (termIndex, factorIndex), graph errors (nodeIndex) and a **recursive** `nodeError (nodeIndex) (cause : PlanError)`, which admits meaningless `nodeError (nodeError …)`.
- `PlanStepError.assign` wraps every `PlanError`, including scatter and wiring failures of scan steps. A 30-line docstring (EvalPlan.lean:101-130) explains that the name "names the error's shape, not the step's kind". 40 sites use `.assign (.…)`.

Error definitions are spread across 6 modules: `Plan/Error.lean`, `Plan/Nonlin.lean` (`NonlinPlanError`), `Block.lean` (`BlockError`), `Scan.lean` (`ScanPlanError`), `EvalPlan.lean` (`PlanStepError`, `PlanCompileCause`) and `Eval/Error.lean`. Their placement is forced by the import chain (F12), not by design.

**Error order is observable and tested.** Every checker is first-failure `Except`. `test/Eval/Plan` has 101 error-equality assertions, and the AGENTS file says "fixtures pin guard ORDER". EvalPlan.lean:219-223 records a shipped regression from reordering. Order is therefore part of the contract, which constrains any restructuring (see the leave-alone list in section 4).

### F9. The checked evidence does not capture what it was checked against, so consumers re-validate. [verified]

`CheckedAssignPlan` holds `{raw, storageKind}` (Check.lean:28), and so do `CheckedScatterPlan`, `CheckedPointwisePlan` and `CheckedAxiswisePlan`. **None stores the signature table it was checked against.** `CheckedScanPlan` does (`sigs`, Scan.lean:450), and its worker compares tables for equality. The design is inconsistent across step kinds.

As a result, the JAX gate re-runs `checkAssign`/`checkAssignF32` under a caller-supplied table (Executable.lean:404-411; EvalPlanCodegen.lean:1071, 1260, 1276). Its docs describe this as the table being "the semantic authority". The evidence therefore certifies "valid against some table". Downstream, it buys only the storage kind and structural well-formedness (affine widths, partition). Those are real, and the dense workers do rely on them.

### F10. The prepared-plan boundary re-derives what the compiler knew. [verified]

- `PreparedPlan` has a **public** constructor (Prepared.lean:126), and tests build one by struct update. Every `pack`/`unpack`/`materializedSignatures` therefore calls `checkPreparedBindings` again.
- That function re-derives the plan's publication sequence with `rawPublicationSlots` (Prepared.lean:171-185). This is a **syntactic one-step lookahead**: an `.assign` immediately followed by a `.pointwise`/`.axiswise` that reads it is treated as internal. Step D already knew exactly which slots it published (`materializedAcc`). The lookahead is sound for compiler output only because Step D always emits the pair adjacently. The docstring concedes the point: "raw IR records no compiler-provenance".
- `RequiredBindings.aligned` proves a `Perm` against its *own* `inputSlots` copy, not against `plan.raw.inputSlots` (Prepared.lean:31-45 says so). The proof certifies a field that duplicates another field.

### F11. The assign-then-nonlinearity pair is an unencoded composite. [verified]

The IR expresses one source statement with a nonlinearity as two steps with an internal slot. That one convention ripples into 4 places:
- `rawPublicationSlots` (F10);
- `BlockError.nonlinearSourceNotLocalAssignment`, plus its 4-guard causality argument (Block.lean:166-193);
- two signature slots per nonlinear statement;
- the triplicated emission (F3).

The pair is always emitted together and never split. Whether to fuse it is a design question (section 6).

### F12. The import graph is a single tower. The IR's data types sit above its workers, and the compiler imports the reference interpreter. [verified]

The chain is `Kernel → Plan/Nonlin → RawStep → Graph → Check → Dense → Block → Scan → EvalPlan → Prepared → Compile → Adapter`.
- `RawStep.lean`, which is pure IR data, imports `Plan/Nonlin.lean`. That module holds the raw types plus `NonlinPlanError`, the checkers, the evidence and **the dense workers** (`runDensePointwise` …, lines 240-294), and it imports the reference `Eval.Nonlin`. Any consumer of the raw IR types, such as a codec or the JAX emitter, transitively links the dense nonlinear workers.
- Two organisation schemes coexist:
  - **by phase**: `Kernel` (data), `Check` (checker), `Dense` (worker) for assign and scatter;
  - **by kind**: `Nonlin.lean` and `Scan.lean` each bundle their own errors, checker, evidence and worker.

  This is a Rule 7 conflict that nobody has resolved. It is also why `PlanCompileCause` has to live in `EvalPlan.lean`.
- `Compile.lean` imports `Eval.Contract` (and through it `Gather`), `Eval.Scatter` and `Eval.Scan`. Those are reference-evaluator modules, imported for `termAxisUIDs`, `scatterSourceAxes` and `scanScatterSourceAxes` (Compile.lean:7-12). Plan/AGENTS.md:4 says the backend is "Independent of the legacy Gather/Contract/Scan evaluator". At the module level it is not. Sharing source-axis definitions is deliberate and good, but they belong in a module that does not evaluate anything.

### F13. The specialization prologue is duplicated between the two entry points. [verified]

The "sizing view" flattening is textually identical at `Eval.lean:150-156` and `Compile.lean:1644-1650`:

```
.plain s => [sizingView padded s]; .scan … => (base ++ recur).map (scatter→assign)
```

So is the B3 "input names a defined tensor" scan (Eval.lean:144 and Compile.lean:1619-1622). Both entries also run `validateScheduled`, the f32/storage question, `inferAxisSizes*`, then `checkCollectorShapes`, in the same order. This is one stage, "size a validated schedule", written twice.

### F14. Two copies of the carrier at graph level. [verified]

- `runDensePlan32` (Dense32.lean:40-68) is a line-for-line copy of `runDensePlan` (EvalPlan.lean:320-350), with `32` suffixes. This contradicts the contract "One formula, two carriers" (Plan/AGENTS.md:39).
- `checkPlan` repeats `match storageKind with | .float64 => checkX | .float32 => checkXF32` 5 times (EvalPlan.lean:266-306).
- There are 6 public checker pairs (`checkAssign`, `checkScatter`, `checkPointwise`, `checkAxiswise`, `checkPlanBlock` and `checkScanPlan`, each with an F32 twin), all wrappers over private `kind`-parameterised cores.
- There are 20 runtime `storageKindMismatch` throws, with 60 test mentions.

### F15. Small items. [verified]

- **Ill-typed `dtypeOfDecl`** (Signature.lean:62-74). It maps complex declarations to a `.bool` "placeholder" and `.axis`/`.iter` to `.f64`. A total function over `Option Decl` returns junk for non-tensor inputs.
- **Test code in a production file.** An in-file `#guard` with fake `AxisSpec`s (uid 9001/9002) sits in Compile.lean:632-643.
- **Hand-rolled sorted inserts.** Five insertion-sort helpers (`insertStringSortedUnique`, `insertCoeffSorted`, `insertUIDSorted`, `insertConstraintSorted`, `insertWarningSortedUnique`) live in SizeSolve/SizeInfer. `List.mergeSort` plus dedup would do.
- **`normalizeCoeffs` is misplaced.** It is affine-normal-form logic, used by Compile.lean:514/520 and Eval/Scan.lean (3 sites), yet it lives in `SizeSolve`. That module's header claims "`SizeInfer.lean` is the sole caller".
- **Scalar semantics in an error module.** `Eval/Error.lean` hosts `applyChecked`, `applyChecked32` and the 4 NaN-propagating min/max functions.
- **Silent zero in `Slots.outputShape`.** It maps an `.affine` slot or an unsized axis to `0` (Slots.lean:29-32), against the house "fail loud" rule.

### F16. Comment mass is mostly slice history. [verified]

Comment-line share by file: Compile 46%, Check 60%, EvalPlan 57%, Prepared 63%, Plan/Error 71%, Signature 70%.

Compile.lean has 82 history references (`Task n`, `Thread n`, `Wave X`, `F32-x`, `S-A`, `S3b`, `§`). Many docstrings narrate how a rule changed rather than stating it. For example, `checkStmt` (lines 229-239) explains its divergence from a frozen test classifier, and `checkFactor` (175-187) explains two removed rejection producers.

The file has 104 commits and grew from 74 lines (Aug) to 1,121 (31 Aug), 1,614 (12 Sep), 1,769 (7 Oct) and 1,908 (9 Dec). History belongs in the slice records; the code should state invariants.

### Answers to the four specific questions

**How many IRs, and what is the real stage structure?** There are two real representations:
1. The named `ScheduledProgram`, with axis identity by UID.
2. The positional `RawEvalPlan`.

Around them sit:
- two derived views: the sizing view (`List Stmt`) and `CompiledScan`;
- one side table: sizes (`HashMap UID Nat`);
- three evidence wrappers: `CheckedEvalPlan`, `PreparedPlan` and `CheckedPreparedBindings`.

The actual stages are:
1. `validate` (0, 0b, A, B), which is four first-failure gates;
2. `size` (C plus collector shapes), shared in spirit with the reference but duplicated in code;
3. `lower` (D), which interleaves slot allocation, name scoping, residualization, chain expansion, placement, scan compilation and source-facing validation (pinned state reads, scatter range);
4. `recheck` (E), which re-derives everything D built;
5. `bind` (F), which re-checks arrays D built in lockstep;
6. at use time, `checkPreparedBindings` re-derives D's publication decisions.

**Does the checker share analysis with the compiler or duplicate it?** It shares *rule functions*, and that is good: `scatterDestExtent`, `scatterRangeViolation`, `LHSSlot.outExtent` and `readFactorsIndexed`. It shares no *results*. Step E recomputes every obligation from scratch, which is intended as a compiler-bug net. The genuine re-derivations of known facts are:
- publication slots (F10);
- the algebra tag (F1);
- the binding permutation (F10);
- the JAX gate's re-check (F9).

**Is raw versus checked a good parse-don't-validate boundary?** It is half of one.
- **Good:** private constructors, and workers that accept only evidence.
- **Weak:**
  - evidence lacks its context (F9);
  - the storage kind is a runtime field guarded at 20 doors instead of an index (F14);
  - `CheckedEvalPlan` keeps `raw.steps` and `checkedNodes` as parallel arrays;
  - `PreparedPlan` is public (F10);
  - nothing ever supplies a raw plan except the compiler and tests, so the "untrusted codec" scenario the boundary is designed for does not exist.

  The weakest point is at the *front*: the preflight returns `Unit` (F5).

---

## 3. Category-theoretic and functional restructuring

I propose each structure below only together with what it deletes.

**(a) Semiring as data, with the algebra record as its denotation.**
- What it really is: a functor-like map `⟦-⟧ : SortAlgebra × StorageKind → ContractionAlgebra`. `SortAlgebra` is a finite set of semiring *names*. The record is its interpretation in a carrier.
- Sketch: `AssignPlan.sort : SortAlgebra` replaces the stored `algebra`, and `def ContractionAlgebra.of : SortAlgebra → StorageKind → ContractionAlgebra` is a 4×2 table with no wildcard. The reference side gets `Combine.of : SortAlgebra → Combine`, so that `combineFor decls nm agg = Combine.of (Stmt.algebra env stmt)`. This also fixes the priority divergence in F1.
- Deletes:
  - `algebraForAgg`, `algebraForAggF32`, `algebraForDest`, `admittedAlgebras(F32)`, `admittedAlgebrasFor(F32)`, `tropicalAlgebra(F32)`, `algebraStateInit` and `TropicalDir.ofAlgebra?`/`ofAlgebraFor?`;
  - the 3 admission clauses in `checkAssignCore`, with `algebraNotAdmitted` and `constDtypeMismatch`;
  - 7 override sites.
- Moves into the type: "the algebra is one of the legal 7".
- Adds a law check: `#guard ∀ s k, ContractionAlgebra.of s k` has constants matching `k` (finite, decidable).
- A light variant if the IR must keep the record: one recogniser `ContractionAlgebra.sort? : StorageKind → ContractionAlgebra → Option SortAlgebra`, used by the 4 recognition sites.

**(b) Steps as a coproduct, not two parallel sums.**
- What it really is: `PlanStep ≅ BlockStep + RawScanPlan`. Today it is a second 5-constructor sum, with its own `sourceSlots`/`destinationSlots`/`kind`, its own evidence sum (`CheckedPlanStepEvidence` against `CheckedBlockStepEvidence`) and its own dispatch in `checkPlan`/`runDensePlan`/`runDensePlan32`.
- Sketch: `inductive PlanStep | local (s : BlockStep) | scan (s : RawScanPlan)`. This is the free extension of local steps by one scan node; `RawStep.lean:79-80` already explains why scans don't nest.
- Deletes: about 4 duplicated accessor arms per function (around 30 lines) and one evidence sum. Local-step dispatch is written once and reused by `checkPlanBlock` and `checkPlan`.
- Cost: every `match` on `PlanStep` in tests and codegen. EvalPlanCodegen.lean alone has 15 `raw.steps`/`checkedNodes` uses.

**(c) The lowering monad.**
- What Step D really is: a state monad over a slot allocator and a scoped name environment, `StateT Builder (Except PlanCompileCause)` with `Builder := {sigs, steps, slotOf, published}`. `warnings` is a constant, so it belongs at the boundary (one `mapError`), not in a Writer.
- What it unifies: the three emission sites (F3) become one `emitStmt (scope : Scope) : Stmt → LowerM TensorSlot`. `Scope` holds the context UIDs and extents, the pins, the read resolver (outer, base-local, or captures-then-scratch) and whether the statement may scatter.
- Deletes: about 120 lines of triplicated chain emission, the 6 lift helpers, the 75 warning-threading sites, the 12 default-signature literals and the `inputSlotsAcc`/`requiredInputsAcc` lockstep pair (the binding *is* the slot).
- Constraint: this is the scan reviewer's code too, so the interface must expose `emitStmt` to `compileScan`.

**(d) Refinement types at both ends (parse, don't validate).**
- *Front*: preflight returns `AdmittedStmt` (plain assign with its output UID list, scatter, scan), so F5's `*OrFail` helpers and unreachable arms disappear.
- *Back*: evidence records its context.
  - Option one: store `sigs` in every `Checked*` record, as `CheckedScanPlan` already does, so the JAX gate compares tables (one `==`) instead of re-running the checker.
  - Option two: drop table-polymorphism and have JAX consume only `CheckedEvalPlan`, whose table is in `raw`.
- *Prepared*: make `PreparedPlan`'s constructor private. Have Step D record `publishedSlots` (it already has `materializedAcc`), and have `checkPreparedBindings` compare against that instead of `rawPublicationSlots`.

**(e) Indexing by storage kind.** `CheckedEvalPlan (k : StorageKind)`, with `checkPlan : RawEvalPlan → Except _ (Σ k, CheckedEvalPlan k)`.
- What it would turn into types: 20 runtime guards and their ordering fixtures.
- **Probably does not pay now**, with exactly two carriers. Indexing propagates through `CheckedPlanBlock`, `CheckedScanPlan`, adapters and JAX. The 60 test mentions that pin guard *order* would become type errors, and those tests would have to be rewritten or deleted. Revisit when a third carrier is planned.

**(f) A leaf-parametric predicate functor.**
- What it really is: `PosBoolExpr`/`PosPredArith` is `BoolExpr`/`PredArith` with the leaf `IdxExpr` replaced by `PosAffine`. So `lowerBoolExprPos` is `map`, `affineWidths` is a fold, and `evalPosBool` is an algebra.
- `BoolExprF (α)` would delete 2 inductives (8 constructors) and 4 recursive functions, about 60 lines.
- **Does not pay now.** `BoolExpr` is a DSL type with many users (`traverseAxes`, `ToExpr`, the elaborator), and the saving is small.

**(g) Structured locators.** A located error type is a pair of a locator path and a cause, `Located (path : List Loc) (cause : C)`, where `Loc ::= node n | term t | factor f | block base/step | stmt i`. This would remove the recursive `nodeError`, the `assign` misnomer, and the `ti fi = 0 0` placeholders (EvalPlan.lean:258).
- **Moderate payoff, high churn**: it touches 101 test assertions. Do it only together with (b).

**(h) Fully dependent, slot-safe IR** (slots as `Fin sigs.size`, a `Perm` proof against the plan's own inputs).
- **Does not pay.** Positional arrays are read by about 3,000 lines of JAX codegen and 30.5k lines of plan tests, and checking is cheap.
- The formal `Semantics/Plan` tower already has its own typed plan with `checkPlan_sound` (Semantics/Plan/Validity.lean:267). The leverage is to relate the two, not to make the executable IR dependent (see the open questions).

---

## 4. Concrete improvements

### P1: cheap, low risk, clear payoff

1. **Derive `Repr` on `ShapeError`, `SolveDiagnostic`, `UnsizedAxisSite` and `EvalWarning`, then on `PlanCompileCause`/`PlanCompileFailure`. Delete the 11 hand renderers.**
   - **Superseded (erratum, P-13):** add one exported `PlanCompileCause.render` and point 8 copies at it; do not derive `Repr` (it changes the text).
   - Size: S. Risk: very low; `Repr` does not change `ToString`.
   - Acceptance: `grep -rn '| \.invalidPlan [a-z]* *=>'` gives 0 hits, down from 11.

2. **Have `residualizeAssignment` select the algebra itself.** Pass `destDtype` instead of `destIsBool`, and delete the 7 `{… with algebra := algebraForDest …}` overrides. Introduce a `StmtBasis` record `{contextUids, contextShape, outputUids, pins}` and a `ReadEnv` record `{resolve, isBool}`.
   - Size: S. Risk: low; output is byte-identical, so the compiled-plan fixtures and the 104/95 JAX fixture runs are the gate.
   - Acceptance: 14 parameters become 8 or fewer; 0 `algebra := algebraForDest` sites remain.

3. **Make warnings a boundary concern.** Steps D-F return `Except PlanCompileCause` and are wrapped once.
   - Size: S-M. Risk: low; the warnings value is identical.
   - Acceptance: the 6 lift/`scanErr` helpers are deleted, and the 75 `warnings` mentions in Compile.lean drop below 10.

4. **Extract `sizeSchedule`** (sizing view, B3 defined-name check, `inferAxisSizesCore`, `checkCollectorShapes`), parameterised by `shapeOf : String → Option (List Nat)`. Use it from both `evalScheduled` and `prepareEvalPlan`.
   - Size: S. Risk: low. Error order must stay as it is; both paths already run these checks in the same order.
   - Acceptance: one definition of the flattening instead of 2.

5. **Delete the 4 no-op preflight checks**: `checkFactor`, `checkNonlinTopLevel`, `checkNonlinScanBlock` and `checkAggOp`.
   - Size: S. Risk: none behaviourally.
   - Acceptance: about 55 lines removed, and `checkStmt` keeps its order.

6. **Docs pass** (section 5): fix the false statements and move narrative to the records.
   - Size: S.
   - Acceptance: every item in section 5 is closed.

### P2: medium size, real simplification

7. **Make `SortAlgebra` the IR's algebra tag** (section 3a, full or light variant).
   - Size: M. Risk: medium, because JAX emission keys on records (`tropicalAlgebraTag`, `_TROPICAL`) and mutation manifests may target table rows.
   - How to stay behaviour-preserving: keep `ContractionAlgebra` as a derived view (`AssignPlan.algebra := .of sort kind`) during migration, so workers are untouched.
   - Acceptance:
     - one `SortAlgebra → StorageKind → ContractionAlgebra` table;
     - 0 matches on `factorOp`/`reduceOp` shapes outside the dense fold;
     - `TropicalDir` replaced by `SortAlgebra`;
     - `combineFor` defined via `Stmt.algebra`.

8. **Write one shared `emitStmt` in a `LowerM` state monad** (section 3c), coordinated with the scan reviewer.
   - Size: M-L. Risk: medium. Slot numbering must be byte-identical, because the compiled-plan structural fixtures pin slot indices, and AGENTS.md notes that EvalPlanCodegen edits shift manifest lines.
   - Acceptance: the chain emission exists once instead of 3 times, scatter emission once instead of 2, and `stepMaskOf`/`stepAssignPlans` are folded into one per-step record.

9. **Preflight returns `AdmittedStmt`** (section 3d front).
   - Size: M. Risk: low-medium. The first-failure order must stay identical; capability errors are still raised in the same pass.
   - Acceptance: `freeUidOrFail`, `assignPartsOrFail` and `scanPartsOrFail` deleted, and the `.scanPre` arm in Step D deleted.

10. **Close the prepared-plan boundary.** Make the `PreparedPlan` constructor private, record `publishedSlots` at Step D, and delete `rawPublicationSlots`'s lookahead.
    - Size: S-M. Risk: medium, because AdapterTest builds `PreparedPlan` values by struct update for authority-substitution checks. Those tests need a test-only constructor or must be dropped.
    - Acceptance: no syntactic publication inference remains.

11. **Store the signature table in every `Checked*` record**, or restrict JAX to plan-level evidence. Replace the re-run checks with an equality test.
    - Size: M. Risk: medium; the JAX support tests pin the `invalidSignatureContext` behaviour.
    - Acceptance: 0 `checkAssign` calls in Executable.lean and EvalPlanCodegen.lean outside `checkPlan`.

12. **Delete the producer-less constructors** (F6), or, if the owner wants a compatibility story, first write down what serialized artefact it protects.
    - Size: S. Risk: low; it removes about 9 constructors and their test pins.
    - Acceptance: every error constructor has at least 1 producer, or a doc line naming the external consumer.

13. **Split the import tower by phase.** Data types (`RawPointwisePlan`, `RawAxiswisePlan`, `RawScanPlan`) go in data modules, all plan error types in `Plan/Error.lean`, and the shared source-axis helpers (`termAxisUIDs`, `scatterSourceAxes`, `scanScatterSourceAxes`, `normalizeCoeffs`) in a non-evaluating `DSL/Axes`-style module.
    - Size: M. Risk: low semantically, but there is real rebuild churn (a Mathlib-heavy build), so plan it as one slice.
    - Acceptance: `Compile.lean` imports no `Eval.{Contract,Scatter,Scan,Gather}`, and `RawStep.lean` imports no worker.

### P3: only with a driving feature

14. `PlanStep := local BlockStep | scan RawScanPlan` (3b), together with the `Located` errors (3g). Size L. Do it when the next step kind is added.
15. A `StorageKind` index on evidence (3e). Size L. Do it when a third carrier is planned.
16. The leaf-parametric predicate functor (3f). Size M. Probably never.
17. Generate `runDensePlan32` with `runDensePlan` from one `runDensePlanWith ops` (F14). Size S. This is in the workers reviewer's area; I flag it only.

### Leave alone

- **`checkStepGraph`/`WiringNode`** (Block.lean:97-144). This is real reuse between the outer graph and the blocks, with a fixed per-node order.
- **Private-constructor evidence, and workers that accept only evidence.** This is the good half of the boundary. Strengthen it; don't remove it.
- **Step E's full re-check of compiler output.** It is the compiler-bug net, and `invalidPlan` is how compiler bugs surface. Keep it, but stop *adding* source-facing duplicates of it.
- **"One rule, two reporters" for scatter range and extent.** `scatterRangeViolation` and `scatterDestExtent` are shared between the user-facing `ShapeError.scatterImageOutOfRange` and the checker's `PlanError.scatterWriteOutOfRange`. That is the correct pattern; extend it, don't collapse it.
- **First-failure error order.** It is observable and pinned (101 assertions, AGENTS rule "fixtures pin guard ORDER"). Every refactor above must preserve it. Run the error fixtures unfiltered after each step.
- **`SizeSolve` RREF floor-then-verify.** It is isolated and pure, and its diagnostics are user-facing. Only the sort helpers are cosmetic.
- **`TermPlan` as one ordered `factors` array, and `readFactorsIndexed`.** This is already the fix for an earlier parallel-array defect.
- **Separate coordinate primitives** (`Plan/Coordinates.allCoords` against `Tensor.allCoords`). If differential independence between the checked backend and the reference is valued, this small duplication is cheap insurance.
- **`TropicalDir.mem_all`-style completeness theorems.** Keep the pattern even if `TropicalDir` itself is folded into `SortAlgebra`.

---

## 5. Docs drift

| Location | Statement | Action |
|---|---|---|
| Plan/AGENTS.md:4 | "Independent of the legacy `Gather`/`Contract`/`Scan` evaluator" | **Wrong**: Compile.lean imports `Eval.Contract`, `Eval.Scatter` and `Eval.Scan`, and `Plan/Nonlin.lean` imports `Eval.Nonlin`. Update to "shares source-axis definitions; differentially tested". |
| Plan/AGENTS.md:38 | "A checker reuses the local checkers' obligations instead of re-deriving them" | Half-true. The JAX gate re-runs `checkAssign` (Executable.lean:404), and `checkPreparedBindings` re-derives publication. Add both. |
| Plan/AGENTS.md:27 | the Compile row lists `compileScan` and the deleted Step 0c | `compileScan` is private, and the deleted-step note is history. Rewrite as the step list 0/0b/A-F. |
| Plan/AGENTS.md:124 | "Don't delete producer-less constructors" | The rationale (serialized rejections) has no consumer. Decide (P2-12), then update or delete. |
| Plan/AGENTS.md:49-106 | about 60-line JAX bullet | Belongs in the `experiments/jax_bridge` node. Move it. |
| Graph.lean:6 | "accepted from a compiler or codec" | No codec exists. Delete "or codec". |
| Check.lean:352-356 | `checkAssignF32` differs in "the inline-unary rejection" | **Wrong**: the core docstring (lines 239-243) says there is no per-carrier unary policy. Delete the phrase. |
| RawStep.lean:105 | `BlockStep.destinationSlots`: "All three kinds" | There are four. Fix. |
| RawStep.lean:92-98 | `BlockStep.sourceSlots` "has no call site today" | True. Delete the function (no callers) or keep it and drop the narrative. |
| Kernel.lean:83-88 | `readOrDefault`: "every factor a source program compiles to is a `.read` today" | **Wrong**: Iverson factors are lowered (Compile.lean:816-824). Fix. The function has 25 uses, all test-only; consider moving it to a test helper. |
| Signature.lean:179-182 | "`ScheduledProgram.explicitSizes` is passed unchanged as seed by `prepareEvalPlan` (a later slice)" | **Wrong**: it passes `checked.explicitSizes`, re-derived (Compile.lean:1548). Fix. |
| SizeSolve.lean:12 | "`SizeInfer.lean` is the sole caller" | **Wrong**: Compile.lean:514/520 and Eval/Scan.lean (3 sites) call `normalizeCoeffs`. Fix, and move the function (P2-13). |
| EvalPlan.lean:4-17, Compile.lean:14-31, Check.lean:4-15, Types.lean:3-10 | module docs titled "Wave C C2/C3/C4", "Wave F F3 Task 4 relocates…" | History. Replace with a 3-line ownership statement; the history is in `papers/`. |
| Compile.lean:43-44, 181-182, 314-317 | "a serialized rejection may still carry it" | Unsupported (F6). Delete. |
| Compile.lean:738-743 (`algebraForDest`) | override kept so that "scan base/step call sites stay byte-for-byte unchanged" | Expired: all scan sites override now. Delete it together with P1-2. |
| Compile.lean:229-239, 175-187, 217-223 | divergence-from-frozen-C0-classifier narratives | Delete. Point to `ContractTest.lean` if the frozen classifier is still wanted. |
| Eval/AGENTS.md:26 | `Error.lean` holds "Every typed diagnostic … and their sole renderers" | It also holds scalar semantics (`applyChecked*`, `maxNaN`…). Move that code or document it. |
| Types.lean:15-25, 56-73 | long `ScalarDType`/`ScalarConst` admission narratives | Duplicates the Check.lean docs. Keep one copy. |

---

## 6. Open questions and claims I could not verify

**Questions for the owner**

1. **Is the assign-then-nonlinearity split pair load-bearing beyond history?** The split is designed in `papers/nonlinearity_split_pair_direct_lowering.md`. A fused `assign (post : Option Nonlin)` node would delete `rawPublicationSlots`' lookahead, one guard of the 4-guard causality argument, and half the slots. Does JAX or the causality proof need the intermediate slot to be observable?
2. **Should evidence be table-relative?** The JAX gate treats the caller's table as "the semantic authority" and re-checks. Is there a real use for checking an assignment against a table other than its plan's? If not, P2-11 can simply remove table-polymorphism.
3. **What do producer-less constructors protect?** Is there any external consumer (Python, a stored artefact) that pattern-matches Lean error constructors? I found none.
4. **Mutation manifests.** Do the mutation manifests (`papers/*mutations*.json`) target specific function names or line ranges in Compile.lean or Check.lean, for example the algebra tables or `residualizeAssignment`? If so, P1-2 and P2-7 need a manifest update in the same slice.
5. **The formal `Semantics/Plan` IR** (typed, with `checkPlan_sound`) and `Eval/Plan` are unrelated apart from the differential harness. Is a refinement link between them a goal? If so, P2-7 (the `SortAlgebra` tag) and the fused node in question 1 would make that link much smaller.

**Claims I could not verify**

- I did not read `compileScan` (Compile.lean:922-1511) beyond its emission arms (1150-1219, 1305-1385) and its Phase 5/6 tail. The `stepMaskOf` parallel-array risk is inferred from the push sites only. [suspected]
- I did not read `Executable.lean` beyond lines 245-295 and 395-415, nor `Dense.lean`, nor `Block.lean`'s `checkPlanBlockCore` body.
- The grep counts of producer-less constructors may include docstring mentions in the `test` column. The "producer = 0" results come from a grep that excluded `Error.lean` and comment lines, so a docstring backtick mention could inflate a non-zero count but not hide a real producer.
- "Error order is pinned" rests on the 101 error-equality assertions plus the AGENTS rule. I did not check which assertions would change under each refactor.
- The growth figures sample every 20th commit, so intermediate peaks may be missed.
