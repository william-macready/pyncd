# Section 8: Lean-written JAX lowering and rendering

> **Evidence appendix to [`../lean_architecture_assessment.md`](../lean_architecture_assessment.md).** Reviewed against commit `097db840` (14 Dec 2026); file:line references are valid at that commit only and will drift. Nothing here was built or run; `[verified]` = read in code, `[suspected]` = inference. Produced by an independent reviewer under the shared brief in [`00-method.md`](00-method.md).


Code state: `097db840`. Paths are relative to `leanncd/` unless they start with `../`.

## 1. Map

**Library target.** `lakefile.toml:138-141`: `JaxExperiment` (not a default target), `srcDir = "experiments/jax_bridge"`, `globs = ["EvalPlanCodegen", "ScanAffineEmitTest", "ScanIversonRefusalTest", "ScanEmptyBaseTest"]`. The eight `EvalPlan*Smoke*.lean` / `EvalPlanAffineCorpus.lean` drivers are `lake env lean --run` scripts outside every target. Only `check-lean-drivers.sh` runs them, and it does so at run time.

**`experiments/jax_bridge/EvalPlanCodegen.lean` (3099 lines).** It splits into two blocks:

| Lines | Content | Notes |
|---|---|---|
| 45-218 | §1 diagnostics and gates: `JaxCodegenError` (31 constructors), `LoweringMode`, `modeAdmitsStorage`, `requireModeStorage`, `codegenErrorOfSupport`, `requireJaxSupport`, `requireNoIverson` | the gates delegate to production `checkJax*Support` (`LeanNCD/Eval/Plan/Executable.lean`) |
| 220-262 | §2 Python literal printers: `pyStrLit`, `pyShapeTuple`, `py{UInt64,Nat,Int,Bool}ListLit`, `pyTensorEntry` | the only layer that is pure rendering |
| 264-532 | §3-5 `einsumOnly`: `rowProjectionTarget`, `lowerFactor`, `lowerTerm`, `TermLowering`, `NodeLowering`, `lowerAssign`, `lowerPlan`, `render{TermLine,NodeLines,ShapeCheckLine,SlotInitLines,OutputLines}`, `generateForward`, `renderInputConstants`, `renderExpectedOutputConstants`, `renderCompileCause` | the only path with a typed intermediate (`NodeLowering`) |
| 534-1083 | §6 `affineReference`: table builders (`buildFactorTable`, `iversonIncludeTable`, `buildScatterPlacement`, `buildAxiswiseInclude`, `buildScanWriteIndex`), name tables (`unaryOpName`, `tropicalAlgebraTag`, `tropicalSemantics`, `stateInitMarker`, `pointwiseFnName`, `axiswiseFnName`), string renderers (`renderAffine{Factor,Term,Fields,Node}`, `renderScatter{Record,Node}`, `render{Pointwise,Axiswise}Node`, `renderScan{BlockNodes,Block,Capture,Writes,Node}`, `renderAffineNodesArray`, `renderAffinePlan{Positional,Named}`, `renderAffineAssign`), and `buildAssignFixture` (fixture/IO) | tables are computed and concatenated in the same functions |
| 1085-1103 | §7 `generateNamed` (mode dispatch) | |
| 1105-1228 | §8 candidate/evidence routing: `loweringToAffineTableCandidate`, `loweringToEinsumCandidate`, `lowerCheckPlanToCandidate` | produces production `Executable` candidate types and renders nothing |
| 1230-3098 | §9-11 embedded tests: 152 `def`s, 21 `private def`s, 107 `#guard`, 4 `#eval` | public names in `namespace JaxBridge` |

The generator proper (lines 1-1229) has about **613 code lines, 535 comment/doc lines and 81 blank lines** (awk count). The "3k-line generator" is about 600 lines of logic, about 550 lines of slice-history prose, and about 1870 lines of tests. It has 67 commits since 2026-08-10, and it grew 362 → 1076 → 1524 → 2172 → 2814 → 3086 lines, one slice at a time.

**Call graph (affineReference).** `generateNamed` → `renderAffinePlanNamed` → `renderAffineNodesArray` (a 5-way match on `CheckedPlanStepEvidence`):
- `.assign` → `renderAffineNode` → [gate `requireJaxSupport … .booleanReach`] → `renderAffineFields` → `renderAffineTerm` → `renderAffineFactor` → `buildFactorTable`, plus `iversonIncludeTable` for Iverson factors.
- `.scatter` → `renderScatterNode` → [gate] → `renderScatterRecord` → `buildScatterPlacement` + `renderAffineFields`.
- `.pointwise` → `renderPointwiseNode`, with no gate.
- `.axiswise` → `renderAxiswiseNode` → `buildAxiswiseInclude`.
- `.scan` → `renderScanNode` → [gate `checkJaxScanSupport`] → `renderScanBlock` → `renderScanBlockNodes` (a 4-way match; the assign and scatter arms do not re-gate) and `renderScanWrites` → `buildScanWriteIndex`.

**Production side it leans on.** `LeanNCD/Eval/Plan/Executable.lean` (1069 lines, not re-exported by `import LeanNCD`, per `LeanNCD/Eval/Plan/AGENTS.md:11`) contains:
- `JaxSupportError` (8 constructors)
- `TropicalDir`
- `JaxRenderProfile`
- `jaxAssignSupported`
- `checkJax{Assign,Scatter,Scan}Support`
- the candidate types
- `validateAffineTable` / `validateEinsum`
- mirrors of codegen helpers: `recomputeAffineFactorTable`, `rowProjectionPosition`, `einsumTermRenderable`, `einsumLabelLimit`

**Drivers and tests (skimmed for structure only).**
- `EvalPlanNonlinSmoke.lean` (4795 lines, 539 defs, 195 `TLProgram` occurrences) is a model zoo: transformers, U-Nets, RNNs, CTC, GNN, MoE. It writes `FIXTURES = [...]` modules.
- `EvalPlanMaxPlusSmoke` (932), `EvalPlanScatterSmoke` (408), `EvalPlanAffineSmoke{,32}` (245/325), `EvalPlanLogicSmoke` (213), `EvalPlanSmoke` (92), `EvalPlanAffineCorpus` (159) and `ScalingProbe` (34) are the remaining drivers.
- `Scan{AffineEmit,EmptyBase,IversonRefusal}Test.lean` are `#guard` modules (21/49/42 guards) inside the lib.

## 2. What is wrong or costly

### F1. No target-data stage on the main path: lowering, layout and printing are fused [verified]
The question was whether the stages (checked plan → target data → layout decisions → Python text) are kept separate. They are separate only for `einsumOnly` (`lowerAssign` builds a `NodeLowering`, then `renderNodeLines` prints it; lines 311-428). For `affineReference`, which is the path every fixture after August uses, each `render*` function computes the table, decides which keys to include, and concatenates the string in one expression. Examples:
- `renderAffineFactor` (608-620) calls `buildFactorTable` and then `++`s the keys.
- `renderScanNode` (961-988) computes `stateShapes`, `stepCtxs`, the write tables and `nonZeroInit` while it is building the string.

Measured costs:
- About 188 `++` in lines 1-1229, with about 50 distinct record keys written as escaped literals (for example `\"dest\": ` appears 3 times, `\"kind\": ` 5 times, `\"num_slots\"`/`\"input_slots\"`/`\"nodes\"` 3 times each).
- **19 of the 27 `render*` functions return `Except JaxCodegenError`**, because table construction can fail inside them (`renderAffineTerm` throws through `iversonIncludeTable`; `renderScanWrites` throws `invalidSignatureContext`). Failure is threaded through printing.
- Tests can only observe bytes. The embedded tests and `ScanAffineEmitTest` pin output with `splitOn`/substring counts (36 such pins in the generator's tests and 28 across the three Scan test modules). For example, lines 2571-2576 pin `(t.splitOn "\"dest_flat_index\": [0, 2]").length == 2`. A test that wants to know "the factor's mask is X" has to search text for it.

### F2. Layout and semantic decisions are made while printing, via ad-hoc optional keys [verified]
> **A0 outcome (P-11, 2026-12-14):** `experiments/jax_bridge/evalplan_affine_runtime.py` reads plan records by dict key; its only order-dependent code is a first-match lookup over fixed tables, so key order is not significant to the runtime (byte-identity remains the stricter refactor gate). See `../lean_architecture_assessment.md` (section 9, "A0 results") and `12-a0-probe-report-frontend.md`.

Eight sites add a key only when some condition holds, so that older fixtures stay byte-identical:

| Site | Condition | Keys |
|---|---|---|
| 611-613 | `f.unary` is `some` | `unary` |
| 617-619 | `tropical` | `tag`, `bool_to_tropical`, `real_to_bool` |
| 620 | `boolean` | `tag`, `real_to_bool` |
| 655-659 | algebra class | `algebra`, `semantics` |
| 695/851/860 | `extra` / `ctxField` | `context_pos` |
| 778-780 | include table present | `include` |
| 781-782 | rank > 0 | `mask_context_rank` |
| 981-983 | `nonZeroInit` | `state_init` + `semantics` |

Key order varies by variant in ways nothing records except the code:
- An assignment record has **no** `"kind"` key, while scatter, pointwise, axiswise and scan records start with `"kind"`.
- `context_pos` comes right after `algebra/semantics` for a step-block assign (856), but after `dest_flat_index` for a step-block scatter (700, through `extra`).
- `state_init`/`semantics` sit between `state_shapes` and `step_count`.

Anyone writing a second printer, or the Python runtime author, has to reverse-engineer these from `++` chains. The `renderScanNode` docstring (889-960) is the stated source of truth, and it has already drifted (see §5).

### F3. Algebra classification is boolean-blind and computed twice [verified]
- `renderAffineFields` (646-647) derives `tropical := TropicalDir.ofAlgebra? a.algebra` and `boolean := a.algebra == admittedAlgebraBool`. It passes them down as **two `Bool`s** (`tropical.isSome boolean`, line 650) to `renderAffineTerm` and `renderAffineFactor`.
- The impossible state `(true, true)` is representable, and `if tropical … else if boolean` (617-620) silently resolves it by precedence.
- The production gate computes the same classification again: `jaxAssignSupported` in `Executable.lean:368-374` derives `tropical`, `boolean` and `boolSourceOk`. The gate returns `Unit`, so the classification it established is thrown away and the emitter recomputes it by `ContractionAlgebra` equality against named constants.
- The plan carries no semiring tag. The DSL knows `.sum/.max/.min` (`LeanNCD/DSL/Ast.lean:144`), lowers them to algebra records, and every backend recovers the tag by equality matching. This last point is cross-section; I am flagging it, not tracing it.

### F4. The same geometry is implemented in up to three places, and production mirrors experimental code [verified]
The composition `applyAffine → inBoundsPerDim → flatIndex` is written out at:
- `Dense.lean:157` (gather) and `Dense.lean:415` (scatter)
- `Executable.lean:527` (`recomputeAffineFactorTable`)
- `EvalPlanCodegen.lean:554`, `687` and `819`

`Scan.lean:889-898` (`commitWrite`) does the same composition without the bounds test.

Two definitions are copies:
- `recomputeAffineFactorTable` (`Executable.lean:520-531`) is token-for-token `buildFactorTable` (`EvalPlanCodegen.lean:548-558`). Its docstring says it was "duplicated here, not imported, because `experiments/jax_bridge` depends on `LeanNCD`, not the reverse".
- `rowProjectionPosition` (`Executable.lean:590-594`) is `rowProjectionTarget` (279-283) verbatim.

`einsumTermRenderable` (`Executable.lean:666ff`) mirrors `lowerTerm`'s preconditions, and `einsumLabelLimit = 26` mirrors `labelTable`, held together by `#guard labelTable.size == einsumLabelLimit` (line 275).

Root cause: the pure, target-neutral geometry lives in the experimental module, so production validators cannot import it. Everything that mirrors it exists only because of that dependency direction.

### F5. Two disjoint lowerings of the same assignment: evidence without artifact, artifact without evidence [verified]
- `lowerCheckPlanToCandidate` (1200-1228) produces a validated `JaxExecutableCandidate` with `ExecutionEvidence`, but refuses every scatter, scan, pointwise and axiswise step (`unsupportedStep`, line 1225) and **is never rendered**. No function takes a candidate or a `JaxExecutable` to text.
- `renderAffinePlanNamed` renders everything, carries no evidence, and uses a different profile: `.booleanReach` plus `allowUnary`, against the candidate path's `.realOnly`.
- Drivers call the evidence door only to assert it refuses (`EvalPlanNonlinSmoke.lean` `checkAndRender`, `EvalPlanScatterSmoke.lean:37-47`), or to check a label and then render separately (`EvalPlanAffineSmoke32.lean:105-111`).
- `loweringToEinsumCandidate` is "real and available, just not yet wired" (doc 1149-1151). Its only callers are tests.

So `AffineTableReadCandidate` (production) is already a typed target-data record for assignments, but the renderer does not use it. Its tables are built from the same `buildFactorTable` and then discarded.

### F6. Re-deriving what Check already established [verified]
- **Plan-level gate re-runs.** Every plan-level gate re-runs `checkAssign`/`checkScatter` under `c.raw.tensorSigs` (`checkJaxAssignSupportCtx`, `Executable.lean:404-410`). That is the very table `checkPlan` already checked each node against (`EvalPlan.lean:266-270`), so at plan level the re-run is redundant by construction. It is load-bearing only for the standalone entries (`renderAffineAssign`, `lowerAssign`, the candidate conversions).
- **Backstops.** Five `JaxCodegenError` constructors are backstops that the docstrings call unreachable for checked input: `scatterPlacementOutOfRange` (84-87), `axiswiseIncludeRefused` (88-93), `axiswiseContextMask` (94-99, "reachable only on a hand-built plan"), `iversonPredicateFailed` (107-112) and `scanWriteOutOfRange` (140-144). `renderScanWrites` and `renderScanNode` also throw `.invalidSignatureContext … (.slotOutOfRange …)` (881-883, 969) for slots the scan checker guarantees. They exist because the emitter recomputes geometry independently of the checker.
- **Redundant argument.** `renderScanBlock` takes both `block : RawPlanBlock` and `ev : CheckedPlanBlock` (863-864), although `ev.raw` is that same block. Two sources of truth are passed in parallel.
- **Error vocabulary mixes four concerns.** The 31 constructors combine einsum structure (7), policy mirrored 1:1 from `JaxSupportError` (8, `codegenErrorOfSupport` 186-194), fixture/IO validation (`missingFixtureInput`, `fixtureShapeMismatch`, `fixtureStorageMismatch`, belonging to drivers), and the backstops.

### F7. Step-kind dispatch is enumerated four times in the generator, five with production [verified]
There are 5-way matches on `CheckedPlanStepEvidence` in:
- `lowerPlan` (408-412)
- `renderAffineNodesArray` (1005-1010)
- `lowerCheckPlanToCandidate` (1213-1225)

There is a 4-way match on block evidence in `renderScanBlockNodes` (853-860), and `checkJaxScanSupport` (`Executable.lean:495-501`) adds one more. Each repeats the node-index locator bookkeeping.

Gating is uneven between the outer level and scan blocks:
- An outer assign goes through `renderAffineNode`, which gates it.
- A scan-block assign calls `renderAffineFields` directly and trusts that `checkJaxScanSupport` ran earlier.
- `renderScanBlockNodes` is **public** (843) while its outer siblings are `private` "so no caller can skip the gate". Its only external callers are tests (`ScanAffineEmitTest.lean:94,97`). Test convenience has punched a gate-free public door.

`checkPreparedBindings` is matched with the same three lines four times (473-475, 510-512, 1034-1036, 1207-1209). `requireModeStorage` is called 9 times, including twice on the same path: `generateNamed` (1100) and then `generateForward` (472) or `renderAffinePlanNamed` (1033). This is deliberate (see §4, leave-alone list).

### F8. Constructor enumerations that produce text [verified]
- **Nonlinearity names.** `unaryOpName` (581), `pointwiseFnName` (714) and `axiswiseFnName` (719) each enumerate their constructors once in Lean, with no wildcard. That is fine. The mirror is the Python dispatch table, guarded only by fixtures.
- **Semiring and algebra.** These are enumerated in `tropicalAlgebraTag`, `tropicalSemantics`, `stateInitMarker`, the boolean literal at 659, the 2-Bool flags at 617-620, and `nonZeroInit` at 978. In `Executable.lean` they appear in `jaxRealCarrier`, `TropicalDir.{algebra,initValue,ofAlgebra?,ofAlgebraFor?}`, `JaxRenderProfile.{admitsTropical,admitsBoolean,admitsStateInit}` and `jaxAssignSupported`. That is about 13 sites for one concept: semiring {real, max, min, bool}.
- **`JaxRenderProfile.maxPlus`.** No renderer or driver uses it. Only `test/Eval/Plan/ExecutableTest.lean` (5 uses) and `CompileTest` do. Every render path passes `.booleanReach`, and every evidence/einsum path passes `.realOnly`.
- **Factor kind.** `| .iverson` arms appear 5 times in lines 1-1229 (217, 328, 631, 1134, 1174).

### F9. Tests and fixtures embedded in the production generator; drivers depend on them [verified]
- **Size.** Lines 1230-3098 hold 107 `#guard`s and 173 defs in `namespace JaxBridge`. Every importer sees these names.
- **Drivers import test fixtures.** Seven test fixtures are used by drivers: `idSigs`, `idAssign`, `idIversonAssign` and `scalarRead` (`EvalPlanMaxPlusSmoke`), `f32PadSigs` and `f32PadAssign` (`EvalPlanAffineSmoke32`), and `b5ScatterScheduled` (`EvalPlanScatterSmoke`). Production drivers therefore depend on test data defined in the generator.
- **Mutation manifests are bound to this file's line numbers and text.** 11 manifests under `../papers` hold **48 mutants whose `file` is `EvalPlanCodegen.lean`**, plus **47 `expect` strings pinned to `EvalPlanCodegen.lean:<line>`** (my count over `papers/**/*.json`). Because tests sit *below* the code, any renderer edit shifts every expected test line.
- **Some manifest anchors are already stale.** About 5 manifest `old` strings no longer match current text, for example `unless a.plan.terms[ti].contextPos == #[0] do` and the `.ok (some ((DenseTensor.allCoords …` axiswise form.

### F10. Driver-side duplication caused by "a `main` file cannot be imported" [verified]
- `pyTensorEntry32` has 3 copies (`EvalPlanAffineSmoke32.lean:39`, `EvalPlanNonlinSmoke.lean:36`, `EvalPlanScatterSmoke.lean:29`). Two docstrings say "Parked: factor … into `EvalPlanCodegen`".
- `scheduled`/`prepared` are copied in 2 drivers.
- The named-fixture body is copied in 4 drivers as `fixture64`/`fixture32` or `buildNamedFixture{,32}`. Each runs compile → signature → prepare → render → Dense run → bindings loop → `{"name", "kind": "named", "plan", "inputs", "expected"}`. Nonlin/Scatter `fixture32` repeat their `fixture64` body with only the runner and payload printer swapped.
- `renderCompileCause` is defined publicly in the generator (524) and privately 4 more times in default `test/` modules (`CompileTest.lean:1736`, `DefaultF32Test.lean:42`, `Adapter32Test.lean:40`, `AdapterTest.lean:84`), plus `renderCompileCause43` in `DifferentialTest.lean:2105`. `PlanCompileCause` derives no `Repr`.

### F11. Boundary leaks into production privates [verified]
- `open private axiswiseIncluded from LeanNCD.Eval.Plan.Nonlin` (722). The experiment reaches into a production private to build stacked step-mask tables.
- Seven helpers on the Python side of the contract live in `Executable.lean` but are named and documented in terms of the experimental emitter: `einsumLabelLimit`, `einsumStorageAdmitted`, `jaxScanSingleAxis`, `TropicalDir`, `JaxRenderProfile`, and the `checkJax*` gates. Production therefore depends conceptually on the experiment.

## 3. Category-theoretic / functional restructuring

**What the generator is.** It is a composite of three arrows, and only the first can fail:

```
lower  : CheckedEvalPlan ⟶ Except Err PlanData        -- Kleisli arrow; all refusals and backstops
encode : PlanData        ⟶ PyLit                       -- total, structural
print  : PyLit           ⟶ String                      -- total; a catamorphism over PyLit
```

Today the three are fused into one Kleisli arrow, `CheckedEvalPlan → Except Err String` (F1). Splitting them moves every `Except` out of the 19 failing `render*` functions. `encode` and `print` become total, and that totality is a checkable property, not a convention.

**PyLit is the free target, and the printer is its unique fold.**
```
inductive PyLit | int (Int) | bool (Bool) | str (String)
                | list (Array PyLit) | tuple (Array PyLit) | dict (Array (String × PyLit))
def PyLit.print : PyLit → String      -- "{\"k\": v, …}", "[a, b]", "(a,)", "True"
```
What it deletes:
- the six `py*ListLit`/`pyShapeTuple` helpers, which collapse into one fold with one `", "`/`": "` convention
- the hand-escaped key literals (about 50 keys) and about 188 `++`

The law is `print` byte-equivalence: the existing literal helpers become `#guard` equations (`pyNatListLit xs = (PyLit.list (xs.map .int)).print`) during migration and are deleted afterwards. Do **not** generalise further (no generic `Encodable` class or derive handler). There is one consumer format. A derive handler would hide the per-variant key order that F2 shows is load-bearing.

**PlanData is the initial algebra of the plan tree, and lowering is a catamorphism.** A plan is a block of nodes, and a scan node holds two blocks: a rose tree with captures and writes as edge data. Today there are four hand-written traversals (F7). With typed records, one fold over `CheckedPlanStepEvidence` / `CheckedBlockStepEvidence` with per-constructor handlers (an F-algebra record `{assign, scatter, pointwise, axiswise, scan}`) gives the affine renderer, the einsum lowering and the candidate router as three algebras. Be skeptical here. Lean `match` arms are already short, so the saving is mostly the node-index bookkeeping and having the gate in one place. **It pays only after PlanData exists**. Before that it would be abstraction for its own sake.

**Parse, don't validate: gates should return their classification.** `checkJaxAssignSupport` returns `Unit` (F3). A refinement-returning gate removes both the second classification and the impossible 2-Bool state:
```
inductive SemiringTag | real | tropical (d : TropicalDir) | boolean
inductive ReadTag     | plain | tropical (boolToTropical : Bool) | boolean
structure SupportedAssign where
  checked  : CheckedAssignPlan
  semiring : SemiringTag
  readTags : Array (Array (Option ReadTag))     -- per term/factor; none for Iverson
```
The gate is the only constructor, and the record builder consumes it. Concrete deletions:
- `renderAffineFields` lines 646-647
- the `tropical`/`boolean` parameters of `renderAffineTerm`/`renderAffineFactor`
- the precedence trick at 617-620

`tropicalAlgebraTag`, `tropicalSemantics` and the line-659 literal become one wildcard-free `SemiringTag.recordKeys`.

**Optional keys are a versioned schema with defaults.** Model each conditional key (F2) as an `Option` field that prints nothing when `none`. The byte-identity invariant becomes a law: "a record whose new fields are all `none` prints exactly the pre-feature bytes". Today that invariant is a convention re-argued in docstrings at each slice ("byte-identical to the pre-slice text", lines 773, 912).

**Target-data record design (sketch, not compiled).** Field order equals emitted key order:
```
structure FactorRec where   -- read factor
  sourceSlot : Nat; safeIndex : Array Nat; mask : Array Bool
  unary : Option UnaryOp; readTag : Option ReadTag          -- prints tag/bool_to_tropical/real_to_bool
inductive FactorData | read (r : FactorRec) | iverson (include : Array Nat)
structure TermRec   where iterationShape outputPos reductionPos : Array Nat; factors : Array FactorData
structure AssignRec where dest : Nat; outputShape : Array Nat; terms : Array TermRec
                          semiring : SemiringTag            -- real prints no keys
structure StepCtx   where contextPos : Array Nat            -- only #[0] today
inductive NodeRec
  | assign    (a : AssignRec) (ctx : Option StepCtx)                     -- NO "kind" key
  | scatter   (a : AssignRec) (destShape destFlatIndex : Array Nat) (ctx : Option StepCtx)  -- ctx printed LAST
  | pointwise (src dest : Nat) (shape : Array Nat) (fn : PointwiseFn)
  | axiswise  (src dest : Nat) (shape : Array Nat) (axisPos : Nat) (fn : AxiswiseFn)
              (include : Option (Array Nat)) (maskContextRank : Option Nat)
  | scan      (s : ScanRec)
structure BlockRec  where numSlots : Nat; inputSlots : Array Nat; nodes : Array NodeRec
structure ScanRec   where dests : Array Nat; stateShapes : Array (Array Nat)
                          stateInit : Option (Array StateInit)            -- prints state_init + semantics
                          stepCount : Nat; base : BlockRec; baseCaptures : Array BlockCapture
                          baseWrites : Array WriteRec; step : BlockRec; stepCaptures; stepWrites
structure PlanRec   where block : BlockRec; bindings : Option (Array SlotBinding × Array SlotBinding)
```
`PlanRec` and a scan's `BlockRec` share their header (`num_slots`, `input_slots`, `nodes`), which is emitted three times today (866-868, 1024-1026, 1039-1043). The quirks in F2 (assign has no `"kind"`, scatter's `context_pos` comes last) are encoded once, in `NodeRec.encode`, and nowhere else.

**What does not pay.**
- Dependent types or proof-carrying evidence to delete the five backstops (F6). `CheckedScatterPlan` and the other evidence types are `private mk` wrappers with no proofs. Adding bounds proofs would reach deep into `Check.lean` for 5 unreachable error arms. Keep the backstops in the `lower` arrow.
- Optics or profunctors for record access. Nothing is updated in place.
- Traced/Elgot structure for scans on the Lean emitter side. The emitter only *serializes* the feedback structure, and the runtime implements the trace. The CT content of scans belongs to the semantics and checker sections, not to this printer.
- A `Backend` type class. There is one backend, and the "second backend" (below) needs a different runtime, not a different Lean emitter.

**Second backend: what is reused versus copied.** `affineReference` data is target-neutral: Lean computes every address, and the runtime only gathers, masks and folds. A PyTorch or NumPy runtime could consume the identical `FIXTURES` data today, reusing the whole Lean side. Only `einsumOnly` (`jnp.einsum` text) and the names (`Jax*`) are JAX-specific.

A backend that needs a *different encoding* (an MLIR or C emitter, a binary table format, a JSON consumer) would today have to copy:
- all 15 affine `render*` functions, because tables and text are fused
- the gating order
- the optional-key logic

With `PlanRec` it writes only a new `encode` (or skips PyLit). The support policy (`JaxRenderProfile`) is really a *runtime capability set* ({tropical, boolean, unary, context}). Naming it that way (for example `TableRuntimeCaps`) would let a second runtime declare its own set without forking `jaxAssignSupported`.

## 4. Concrete improvements

Behaviour-preservation harness for all of these (do it first; size S):
- Make `check-lean-drivers.sh` keep its outputs (it currently `mktemp`s and deletes them).
- Record a `sha256` of each generated module for the 8 drivers.
- After every step, require byte equality plus green `lake build JaxExperiment`.

The mutation manifests compare `old` text and `expect` lines, so every move needs a scripted manifest path/line rewrite (48 mutants, 47 expect lines). That rewrite should be a mechanical commit of its own.

**P1-a. Move embedded tests and driver-shared fixtures out of the generator.** (S-M, low risk)
- Lines 1230-3098 go to `EvalPlanCodegenTest.lean`, added to `JaxExperiment` globs.
- The 7 driver-used fixtures go to a small `JaxFixtures.lean`.
- `renderScanBlockNodes` becomes `private` again, and `ScanAffineEmitTest` pins through `renderScanNode`, or through `PlanRec` once P1-c lands.

Why first: it shrinks the generator to about 1230 lines, and renderer edits stop shifting the 47 manifest `expect` lines. Acceptance:
- generator has 0 `#guard` except the label drift guard
- 0 driver imports of test names
- all 8 driver outputs byte-identical
- manifests re-pointed with 0 UNMATCHED among currently-matched entries

**P1-b. Promote target-neutral geometry to production and delete the mirrors.** (M, low-medium risk)
- New `LeanNCD/Eval/Plan/Tables.lean`, or an extension of `Coordinates.lean`, holding `buildFactorTable`, `rowProjectionTarget`, `buildScatterPlacement`, `buildScanWriteIndex`, `iversonIncludeTable` and the stacked-include builder. Each takes a plain error callback or returns `Option`/`Except Unit` with the locator added by the caller.
- `Executable.lean` imports them.
- Optionally share the per-coordinate `affineOffset? : shape → map → coord → Option Nat` with `Dense.gatherFactorWith` and the scatter worker, but only if it is byte- and perf-neutral there.

Deletes `recomputeAffineFactorTable`, `rowProjectionPosition`, the `einsumLabelLimit` mirror plus its `#guard`, and the `open private axiswiseIncluded` (by making a stacked variant public in `Nonlin`). Acceptance:
- 0 functions documented as "duplicated here, not imported"
- the `applyAffine/inBoundsPerDim/flatIndex` composition defined once in production for tables
- `ExecutableTest` and the 107+ guards green

Caveat: some mutants target `buildScatterPlacement`/`buildScanWriteIndex` text (lines 685-689, 819-828), so their `file` fields move.

**P1-c. Introduce `PyLit` and `PlanRec`; split `lower` (fallible) from `encode`/`print` (total).** (L, medium risk; do it bottom-up)
1. Add `PyLit` and its printer, plus `#guard` equations against the six `py*` helpers.
2. Factor and term records: `renderAffineFactor` = `print ∘ encode ∘ lowerFactor`. Diff the outputs.
3. Assign fields, now with `SemiringTag` (needs P2-a, or a local classifier first).
4. Scatter, pointwise and axiswise.
5. Scan records, writes and captures.
6. Plan headers, positional and named.

Each step keeps the old function name as a thin wrapper, so mutants anchored on call-site lines survive. Acceptance:
- 0 `Except` in any `encode`/`print` signature, against 19 failing `render*` today
- one place that writes each record key (about 50 keys, each written once)
- `ScanAffineEmitTest` and the embedded scan/scatter pins rewritten from `splitOn` counts to `PlanRec` equalities
- byte-identical driver outputs

**P2-a. Gate returns a refinement.** (M, medium risk: touches production `Executable.lean` and its fixture-pinned error order.)
`checkJaxAssignSupport` returns `SupportedAssign` (semiring tag, read tags), while declared error order and locators stay unchanged. Acceptance:
- `TropicalDir.ofAlgebra?` and `== admittedAlgebraBool` no longer appear in the emitter
- the 2-Bool flags are gone
- all `ExecutableTest` located-error pins are unchanged

**P2-b. Decide the fate of the evidence path (F5).** (M; owner decision.) Either:
- (i) render *from* `JaxExecutable`/candidates, so the emitted artifact carries its evidence (assign-only today), or
- (ii) declare the candidate path a validator experiment, stop calling it from drivers except one dedicated test, and drop `loweringToEinsumCandidate` (test-only).

**Done 2026-12-27 (the einsum half of (ii)):** `loweringToEinsumCandidate`, the einsum kernel candidate and `validateEinsum` (with `einsumTermRenderable`, `expectedEinsumOperandRow`, `einsumTermLabelExtentsAgree`) are deleted; `einsumOnly` stays as an emitter mode and shares the verdict functions (`einsumTermCoverage`, `einsumTermLabelExtents`, `einsumStorageAdmitted`, `einsumLabelLimit`). The affine-table candidate path is unchanged. The review text above describes the tree as it was when written.

Acceptance: one lowering of an assignment's tables, against two today.

**P2-c. Module split** (pure moves after P1; M, low risk). In `experiments/jax_bridge/Codegen/`:

| Module | Contents | Approx. code lines |
|---|---|---|
| `Error.lean` | `JaxCodegenError`, storage/support gates | 100 |
| `PyLit.lean` | `PyLit` and its printer | 60 |
| `Einsum.lean` | §3-5 | 200 |
| `Affine.lean` | `lower` to `PlanRec`, record encoders | 300 |
| `Candidate.lean` | §8 | 70 |
| `FixtureKit.lean` | `pyTensorEntry{,32}`, `buildAssignFixture`, a single `namedFixture (runner) (payload)` replacing the 4×2 driver copies, `scheduled`/`prepared` | |

Fixture-validation errors (`missingFixtureInput`, `fixtureShapeMismatch`, `fixtureStorageMismatch`) move to `FixtureKit`'s own error type. Add `instance : ToString PlanCompileCause` (or `Repr`) in production `EvalPlan.lean` and delete 6 copies of `renderCompileCause`. Acceptance:
- no driver defines `pyTensorEntry32`, `scheduled`, `prepared` or a named-fixture body
- `renderCompileCause` is defined 0 times outside production

**P3-a. One fold over step evidence** (S once P1-c exists). `lowerPlan`, `renderAffineNodesArray`, `lowerCheckPlanToCandidate` and the block lowering share a traversal with per-kind handlers. The gate applies uniformly at outer and block level, so scan-block assigns stop calling a gate-free renderer. Acceptance: 1 traversal against 4.

**P3-b. Drop plan-level checker re-runs.** Plan-level entries call the policy on the already-checked evidence. Keep the re-run only at the standalone entries. Low value (a perf and clarity gain only); do it only if P2-a already reshapes the gate.

**P3-c. Rename `JaxRenderProfile` to a capability set; delete or test-scope `.maxPlus`,** which no emitter or driver uses.

**Leave alone (load-bearing):**
- **Emitted bytes, key order and optional-key omission.** Python fixtures, the runtime's validators and the mutation manifests depend on them. Every refactor above is byte-preserving by design.
- **Wildcard-free name tables and matches.** `unaryOpName`, `pointwiseFnName`, `axiswiseFnName`, `stateInitMarker`, the tropical tags and `modeAdmitsStorage` make a new constructor a compile error.
- **Located-error order and the 1:1 `codegenErrorOfSupport` map.** Fixtures pin the exact constructor and locator, for example `labelExtentMismatch` firing only after `lowerTerm`'s refusals (370-376).
- **`inBoundsPerDim` before `flatIndex`.** This prevents aliasing (proposal §8.3), and mutants target it.
- **The five backstop errors.** They are cheap, and they are what keeps hand-built plans from emitting clamped indices. Move them into `lower`; do not remove them.
- **The redundant `requireModeStorage` at `generateNamed`.** It is deliberately stated for the "door-guard sweep" (1097-1099) and is mutation-pinned (lines 171, 173, 382, 1164 are mutant targets). Collapse it only together with that sweep.
- **The `#guard labelTable.size == einsumLabelLimit` guard.** Keep it until P1-b removes the mirror.

## 5. Docs drift

| File / location | Problem | Action |
|---|---|---|
| `lakefile.toml:134-137` | Says the lib "Builds ONLY the reusable code generator `EvalPlanCodegen`" and lists drivers `EvalPlanSmoke`, `EvalPlanAffineSmoke`, `BridgeSmoke`. Globs now include 3 Scan test modules, and there are 8 drivers | update |
| `experiments/jax_bridge/README.md:158` | "`JaxExperiment` globs only `EvalPlanCodegen`" | update |
| `check-lean-drivers.sh` header | Same "globs only `EvalPlanCodegen`" claim | update |
| `README.md:3-12` | "six isolated experiment runners"; describes `EvalPlanSmoke.lean` as "the narrow experimental Lean code generator", but the generator moved to `EvalPlanCodegen` in August | update |
| `README.md:452` | Scan scope "real zero-initialised or max-plus negative-infinity-initialised states"; min-plus `pos_inf` is admitted (correct at :466) | update |
| `README.md` §§ Scan … Zero-step (448-811) | About 360 lines of per-fixture slice records (seeds, headroom ratios, mutant counts) that duplicate `papers/semantics/jax_scan_record.md` sections | archive to the records; keep a fixture index table |
| `EvalPlanCodegen.lean:77-82` (`unsupportedStep` comment) | "a `.scatter`, `.pointwise`, `.axiswise`, or `.scan` node … has no affine/einsum lowering here". `affineReference` renders all four; `unsupportedStep` is now only the einsum and evidence refusal | update |
| `EvalPlanCodegen.lean:900-905` (`renderScanNode` record grammar, the declared "source of truth") | `NODE` lists only assign/pointwise/axiswise. Missing: the scratch **scatter** record in blocks (`renderScanBlockNodes` 860) and its trailing `context_pos` | update (or replace by the `PlanRec` type, P1-c) |
| `EvalPlanCodegen.lean:4-34` header | Accurate but slice-narrative ("Wave C", "Task 2", plan path). Every docstring carries slice tags (48 "Task/Slice/Thread/Wave/re-review" mentions) | trim to a contract; move history to records |
| `EvalPlanCodegen.lean:1105-1112, 1149-1151, 1180-1198` | Long "Ruling (Thread 5 Task 5, conflict N)" narratives, including "There were zero existing callers … (verified by grep)" | delete the history; keep the one-line contract |
| `EvalPlanNonlinSmoke.lean:33-34`, `EvalPlanScatterSmoke.lean:26-27` | "Parked: factor the drivers' copies into `EvalPlanCodegen`" | resolve via P2-c |
| `../papers/jax_evalplan_architecture.md` §5.3 (814-881) | Lowering table says `affineReference` = "Every checked Wave C affine read". No mention of scatter, scan, pointwise/axiswise, unary, tropical, Boolean, Iverson or f32 (0 hits for `scatter`, `booleanReach`, `max_plus`, `iverson`) | update the table, or point to the codegen contract |
| `../papers/jax_evalplan_architecture.md:1408` | "What remains: `EvalPlanCodegen.lean` still rejects a `.scan` step"; false since `renderScanNode` | update |
| `../papers/jax_evalplan_architecture.md` §5.3 runtime prose (851-864) | Describes only the binary64 assign fold; f32 is appended as an afterthought | update when §5.3 is rewritten |
| `LeanNCD/Eval/Plan/Executable.lean:13-23` header | "No lowering logic lives here", yet it holds `recomputeAffineFactorTable`, a verbatim lowering copy | update after P1-b |

## 6. Open questions and unverified claims

**Open questions for the owner**
1. Is the evidence path (`lowerCheckPlanToCandidate` → `JaxExecutable`) intended to become the *production* emission route (P2-b(i)), or is it a finished validator experiment? Its value today is an evidence label that never reaches an artifact. **Decided 2026-12-14 (`../refactor_program.md` section 3): D6: JAX emission is production but gated.**
2. Should `affineReference` data be treated as a backend-neutral "static plan data" format (and the `Jax` prefix dropped from the gates and tables), given that a PyTorch runtime could consume it unchanged?
3. Can the mutation manifests be migrated by script (file path and line rewrite), or are the historical `*_post.json` files frozen evidence that must keep pointing at the old locations? This decides whether P1-a and P1-b need a migration commit or an archive note. **Decided 2026-12-14 (`../refactor_program.md` section 3): D8: triage; live manifests re-anchor, the rest move to `history/`.**
4. Should the 1870 lines of generator tests run in a default-build target? Today they run only under `lake build JaxExperiment`, so a production change that breaks a codegen guard is caught only when someone builds the experiment. **Decided 2026-12-14 (`../refactor_program.md` section 3): D6: gated, not in the default build; `full-build.sh` covers it.**
5. Is einsum mode still wanted beyond `EvalPlanSmoke`? It is about 200 lines plus its own validators (`validateEinsum`, `einsumTermRenderable`) for one driver.

**Not verified**
- I did not run any build or driver. The byte-identity claims about the proposed design rely on reading the `++` chains, not on a diff.
- Exact Python consumer tolerance for key order: I assumed the runtime and fixtures need exact bytes because the manifests compare output. I did not read `evalplan_affine_runtime.py` to see whether it parses dicts (and is therefore order-insensitive) or compares text. **[A0 probe P-11: the runtime reads records by dict key, so key order is not significant.]**
- The count of stale manifest anchors (about 5) comes from substring matching on the first line of `old`. Multi-line anchors may be miscounted.
- Whether sharing the per-coordinate offset helper with `Dense.gatherFactorWith` is performance-neutral.
- Smoke drivers were skimmed for structure only. `EvalPlanMaxPlusSmoke`, `EvalPlanLogicSmoke` and `EvalPlanAffineCorpus` internals were not read beyond helper names. The three `Scan*Test` modules were read only for their imports, guard counts and `renderScanBlockNodes` usage.
