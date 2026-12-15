# Section 4 — Scans (state, history, scratch, causality)

> **Evidence appendix to [`../lean_architecture_assessment.md`](../lean_architecture_assessment.md).** Reviewed against commit `097db840` (14 Dec 2026); file:line references are valid at that commit only and will drift. Nothing here was built or run; `[verified]` = read in code, `[suspected]` = inference. Produced by an independent reviewer under the shared brief in [`00-method.md`](00-method.md).


Code state `097db840`. Read in full: `Eval/Plan/Scan.lean`, `Eval/Scan.lean`, `compileScan` and the scan helpers in `Eval/Plan/Compile.lean` (lines 260–640, 872–1511, 1640–1907), `Eval/Plan/RawStep.lean`, `DSL/Pipeline/StateScatter.lean`, `DSL/Pipeline/MaskPropagation.lean`, `finalizeScans` in `Structural.lean` (1182–1410), the scan gate in `Executable.lean` (200–500), the scan AGENTS rows, and the relevant parts of `wave_f_scanplan_proposal.md` (§7.4) and `guarded_causality_record.md`. The other files were sampled with grep only (see §6).

---

## 1. Map

| Module | Lines | Role in scans |
|---|---|---|
| `DSL/Pipeline/Types.lean` | `ScanStmt.scan : String → List AxisSpec → List Stmt → List Stmt → Bool` | the source scan node: 5 positional fields, matched positionally at 24 sites in `LeanNCD/` and built at about 196 sites in `test/` |
| `DSL/Pipeline/StateScatter.lean` | 265 | `desugarStateScatter`: rewrites a group of state writers into scratch scatters plus one commit, and emits `scanSeeds` markers |
| `DSL/Pipeline/Structural.lean` `finalizeScans` | ~165 | groups iter statements into components; classifies state, intermediate and post-scan statements; syntactic causality (`readsIterAhead`) |
| `DSL/Pipeline/MaskPropagation.lean` | 86 | `propagateStepMasks`: copies a producer's mask into its consumer as an Iverson factor. Clean. |
| `Eval/Scan.lean` (reference) | 509 (281 code) | `checkScanStructure` (structural refusals) and `evalScan` (in-place n-D loop) |
| `Eval/Plan/RawStep.lean` | 176 | IR: `StateSlot`, `CaptureSource`, `StateWriteMap` (an `AffineMap`), `BlockStep`, `RawPlanBlock`, `RawScanPlan`, 4 single-valued policy enums |
| `Eval/Plan/Scan.lean` | 1005 (495 code, 441 doc) | write-row recognizers (`WriteRowKind`, `classifyWriteRow`, `base/stepWriteRowsOk`, `writesCollide`, …), causality and guards (`causalAdvancingRowIn`, `guardCertifiesRow`, `termCausalityGuards`, `soleConsumerMask`), `ScanPlanError` (41 constructors), `checkScanCore`, `runDenseScanWith` |
| `Eval/Plan/Compile.lean` `compileScan` | **590 lines, one function** (451 code), 9 arguments, 26 `let mut`, 79 `getD`, 32 `throw (scanErr warnings …)`, max nesting 10 levels | source scan to `RawScanPlan`, in 7 "Phases" |
| `Eval/Plan/Executable.lean` | `checkJaxScanSupport` (~25 lines), `TropicalDir` | JAX render gate |
| `experiments/jax_bridge/EvalPlanCodegen.lean` | `renderScanNode`, `buildScanWriteIndex` | the third executor of `applyAffine w.map (ctx ++ oc)` (not reviewed in depth) |

Call graph: `finalizeScans` → `propagateStepMasks` → `schedule` → `prepareEvalPlan` (Step D `.scan` arm, Compile:1857) → `compileScan` → `checkScanBlockStatePins` → (Step E) `checkPlan` → `checkScanPlan` = `checkScanCore .float64` → `CheckedScanPlan` → `runDenseScan`/`runDenseScan32` = `runDenseScanWith` and `checkJaxScanSupport`/`renderScanNode`. In parallel, `evalScheduled` → `checkPlainStateReads` → `evalScan` → `checkScanStructure`. `desugarStateScatter` runs before `lowerArith`.

### 1.1 Scan concept inventory: how each concept is represented

| Concept | Representation | Typed? |
|---|---|---|
| Context axes / history extents | `List AxisSpec` (source), `historyExtents : Array Nat` (IR). `stepExtents = map (·-1)` is recomputed in 3 places (Compile:941, Scan.lean:709, stored again in `CheckedScanPlan.stepExtents`) | partly |
| Persistent state (which names) | **convention, decided 5 ways**: writer with an `isRecur` slot (`finalizeScans`:1324, `MaskPropagation`:68, `StateScatter.isStateRecurOf`), "a base destination name" (`compileScan`:957–961, `evalScan`:451) | no |
| State facts (shape, advancing dims, dtype, init) | IR: `StateSlot` record. Compile: **4 parallel arrays** `stateNames/stateAdvDims/stateShapes/stateDtypes` plus a `stateInitOf si` closure, all indexed by `si` | IR yes, compiler no |
| Step-local scratch | convention "recurrence statement whose name is not a state". Compile keeps `scratchOf`, `scratchSlotOf` and the test `isScatter && !stateNames.contains nm` (Compile:999, 1266). The same test appears in `checkScanStmt`:325 and in the reference (Scan.lean:292, 487) | no |
| Seed/base write | `.iterAt a lit` slot to `StateWriteMap` with an `AffineMap` (context width 0) | geometry re-recognized |
| Carry/step write | `.iterNext` slot to `StateWriteMap`. "Advancing" is recognized by the arithmetic convention `c == 1 && bias == 1` (Scan.lean:49) | re-recognized |
| Placement row kind | `WriteRowKind` (pinned/free/advancing/strided), **derived back from `AffineMap`** in compile Phase 2, compile Phase 5 and the checker. The reference has its own private copy `BaseDim` (Eval/Scan.lean:170) | yes, but parsed 3 times |
| Advancing dims ↔ context position | `advancingDims[i]` is driven by context position `i`. This is positional and stated only in a comment (RawStep:41) | no |
| Captures | `CaptureSource = external slot \| state idx`, a sum type (good). Block input order vs capture order: the compiler relies on `inputSlot == i` (`capturedState.getD f.sourceSlot`, Compile:1474); the runtime looks it up (Scan.lean:956) | mixed |
| Read classes | in-step state read = `.state` capture + a row predicate; external = `.external`; pinned post-scan read = plain read + `statePinOutOfRange` via `stateSlotInfo : HashMap TensorSlot (String × Array Nat)`; later-scan block read = `checkScanBlockStatePins`. There is **no read-class type**: the class is whichever check happens to run | no |
| Shifted / window read | no representation: an `AffineMap` row with bias ≤ 0, judged by `maxSlotOffset` | no |
| Guards | Iverson factors (typed `TermPlan.factors`), masks (`RawAxiswisePlan.mask` + `maskContextRank : Nat`, where 0 means "not step-aware"). The mask-to-term association is derived **twice** (compile `stepMaskOf`, checker `soleConsumerMask`) | partly |
| State sort / init | `StateInit` enum. Its mapping from the sort is written **4 times** (F6) | table drift |
| Group rewrite / scratch commit | source desugar only (StateScatter). Its marker `scanSeeds : List (String × List UID)` is threaded by hand through `ResolvedProgram → LoweredProgram` | n/a |
| Writer kinds | `BlockStep = assign \| pointwise \| axiswise \| scatter` (typed). The "assign then optional nonlin step" emission is written 3 times (F3) | yes |
| Policies | 4 single-constructor enums (`MaterializationPolicy`, `ScanIterationOrder`, `ScanBoundaryPolicy`, `ScanSnapshotPolicy`) | yes (inert) |

**Positional coordination counted in `compileScan`** [verified]: 4 parallel state arrays; `baseCapNames`/`baseSigs` prefix; `stepCapNames`/`stepSigs` prefix/`capturedState`; `stepAssignPlans`/`stepMaskOf`, kept aligned by `ri` through **4 separate push sites** (Compile:1307, 1342, 1350, 1372); `baseWrites`/`baseWriteRows`; `stepOutputs`/`stepWrites`; 5 destructurings of the 4-tuple `(nm, slots, rhs, isScatter)`; the 3-tuple `placements : Array (Bool × Nat × List LHSSlot)`. There is also one cross-function positional contract: `states[si].destSlot = outerSigs.size + si`, which the caller must reproduce by pushing `stateSigs` in order (Compile:881–885, 1870–1878).

---

## 2. What is wrong (or costly)

**F1. `compileScan` is a 590-line procedure that interleaves four concerns** [verified]. Phases 0–2 classify and refuse (context axes, state/scratch pairing, per-state geometry). Phases 3–4 emit (slot allocation, `residualizeAssignment`, nonlin tails, write maps). Phase 5 *re-validates the emitted IR* with the checker's own predicates, only to get source locators (Compile:1394–1481). Phase 6 assembles. Analysis results pass to emission through the parallel arrays above, not through a value. No phase can be tested on its own (`compileScan` is `private`). Every new scan feature (scratch scatter at 1266–1309, step-aware masks at 1357–1372, guarded causality at 1465–1481) has been added as another branch of this one function.

**F2. The same refusal is stated in up to four places with different implementations** [verified unless noted]:

| Rule | DSL | Reference `Eval/Scan.lean` | `compileScan` | Checker `Plan/Scan.lean` |
|---|---|---|---|---|
| duplicate state result / scratch producer | — | `checkRecurProducers` | Phase 1 (1010–1035) | `multipleStepWritesForState` |
| base write at boundary | — | `baseTouchesBoundary` (slot-based; **passes when the axis is missing**, :199) | `baseWriteTouchesBoundary` on rows | inside `baseWriteRowsOk` |
| base writes overlap | — | `BaseDim`/`baseDimsSeparate` (a private copy of `WriteRowKind` + `writesCollide`) | `writesCollide` (1437–1449) | `writesCollide` (621–627) |
| state extent consistency | — | `checkStatePlacements` + `scanStateShape` | **inline copy of `scanStateShape`** (1097–1114) + `scanOutputRowExtent` loops ×2 | `outputRowExtentsAgree` |
| source-free affine slot | `hasSourceFreeSlot` (excludes `.constant`) | `affineWithoutSource` | inline `affineWithoutSource` (1072–1074) | `classifyWriteRow` → `none` |
| repeated axis | `placementUids`/`hasRepeatedAxis` (comment: "the plan's `scanPlacementUids` computes the same list") | admitted | `scanPlacementUids` + `firstDuplicateUID` | — |
| base reads a state | — | `checkBaseReads` | Phase 3 (1134–1136) | (`stateCaptureInBaseBlock`) |
| pinned out-of-range state read | — | `pinnedReadOutOfRange` ("keeps its own copy", :383) | `checkPlainStatePins` → `statePinOutOfRange` | — |
| causality | `readsIterAhead` (syntactic, `shift a n>0`) | **none** | Phase 5 loop (1465–1481) | `checkScanCore` loop (778–796) |
| mask guard for a term | — | — | `stepMaskOf[ri]` | `soleConsumerMask` |

As a result, 8 error constructors are mirrored by name between `EvalError` (`Eval/Error.lean`) and `ScanCompileError` (`Plan/Error.lean`): `duplicateStateResult`, `duplicateScratchProducer`, `baseWriteNotAtBoundary`, `baseWritesOverlap`, `inconsistentStateExtent`, `stateReadInBaseBlock`, `scanWriteRowNotAdmitted`, `plainStatePinOutOfRange`. The git log shows the cost directly. Of the last 40 commits touching scan files, at least six are "make the reference refuse what the plan refuses" (or the reverse) pairs: `bfb85f39`/`49051c83`, `f726bb4c`, `1f6a2f75`, `f64613a4`/`03006e35`, `e8946655` (whose message is literally "reference and plans refuse consistently").

**F3. Emission code is triplicated** [verified]. The `match rhs.nonlin with | .identity | .pointwise pf | .axiswise fn m` block that allocates `preSlot`/`resSlot` and pushes `.assign` plus a nonlin step appears at Compile:1187–1211 (base), 1339–1373 (step) and 1815–1856 (top level). The `resolveSource` closure appears 5 times (1164, 1286, 1317, 1731, 1779) and `residualizeAssignment` is called 5 times with 12 positional arguments each. The step-block copy differs only in the mask basis (`outputUids ++ ctxUids`) and in pushing to `stepMaskOf`.

**F4. Write geometry is round-tripped through `AffineMap` and re-recognized** [verified]. The compiler builds rows from LHS slots (`scanPlacementRows`, :523), classifies them back with `classifyWriteRow` (Phase 2, :1070), classifies them again with `writeRowKinds` (Phase 5, :1404, :1456), and the checker classifies them a third time (`checkWrites`, :602). The IR type `StateWriteMap.map : AffineMap` can express states no scan admits. The cost of that freedom is written into the docstrings: `stepWriteRowsOk`'s doc (Scan.lean:86–108) records "the fourth instance of one gap shape across F3/F4 … a geometry predicate that says which rows MUST be a given kind without saying which rows MAY NOT be"; `pinnedLiteralsInRange` (134–152) and `commitWrite` (829–888, 60 lines of prose over a 9-line body) record the sibling holes. The defect family exists because a free-form `AffineMap` is *validated* instead of a placement being *parsed* into a type that cannot express the bad cases.

**F5. The "exhaustive match tripwire" is the only thing between `WriteRowKind` and silent exemption, and its documented count is already wrong** [verified]. The doc (Scan.lean:13–17, Plan/AGENTS.md:43) says "Nine such sites … one in `Compile.lean`". `Compile.lean` has two: the base-write pin loop (1423–1436) **and** `scanOutputRowExtent` (539–544). The latter also duplicates `outputRowExtentsAgree`'s strided arm verbatim (`(Array.range outputShape.size).map (fun q => if q == p then scale else 0)`, Scan.lean:130 vs Compile:542). A convention that needs a hand-maintained site count drifts.

**F6. The sort → `StateInit` (`0_K`) table is written four times** [verified]: `algebraStateInit : ContractionAlgebra → StateInit` (Scan.lean:330), `stateInitOf` via `scanStateAlgebra : SortAlgebra` (Compile:1388–1392), `TropicalDir.initValue` (Executable:264), and the reference's `(stateCombine nm).unit0` (Eval/Scan.lean:462). `checkStateInitTie` exists to catch disagreement between the first two. A new sort, for example a log-semiring, must touch all four.

**F7. Phase 5 is a second copy of the checker kept for locators, and it diverges in how it derives the mask** [verified]. The compiler pairs a term with its recurrence's own axiswise mask (`stepMaskOf.getD ri`). The checker uses `soleConsumerMask`, which requires exactly one reader, not a block output, not a write source. The comment at Compile:1257–1260 argues that the two coincide "by construction". That makes it a two-site invariant held up by prose. The compiler's causality loop also indexes captures positionally (`capturedState.getD f.sourceSlot`, :1474), while the checker looks them up (:778–780).

**F8. Reference and plan differ in snapshot semantics, and only the plan checks causality** [verified code; consequence suspected]. The plan fixes `ScanSnapshotPolicy.immutablePreStep` (each step reads `oldStates`, Scan.lean:969–975). The reference updates in place within a step: `work := updated; stepEnv := stepEnv.insert nm updated` (Eval/Scan.lean:488–491), so a later recurrence statement in the same step sees the new slot `t+1`. The two agree exactly when every state read is causal. The plan enforces that; the reference enforces only `readsIterAhead` (a positive `shift`). Plan/AGENTS.md itself lists `S[j,l+1] := S[j,2*l]` as "still accepted by the reference". So reference-vs-plan agreement on scans rests on an unstated theorem: snapshot policy is irrelevant on causal programs.

> **A0 outcome (P-1, 2026-12-14):** mechanism confirmed, no observable divergence. On 47 admitted scan fixtures (4 multi-axis) the plan equals the reference bit for bit, snapshot equals in-place and iteration order is irrelevant. Hand-built non-causal programs (including `S[j,l+1] := S[j,2*l]`) are accepted by the reference, order or snapshot dependent in some cases, and refused by the plan every time. The plan checker is conservative: it also refuses a 2-D read that is legal in both iteration orders. See `../lean_architecture_assessment.md` (section 9, "A0 results") and `11-a0-probe-report-scan.md`.


**F9. "Which names are states" has five definitions** (§1.1) [verified]. They coincide on programs that pass `finalizeScans`'s checks (every recurrence state has a base case, `missingBaseCase`), but a hand-built `ScheduledProgram` reaches `compileScan` and the reference directly. `compileScan`'s doc (:898–906) spends 9 lines explaining why it does not trust the DSL's classification.

**F10. `warnings` is threaded through 32 throw sites only to decorate errors** [verified]. `scanErr warnings (…)` appears 32 times, plus 6 `liftShape/liftNonlin/liftCapability warnings` calls. `compileScan` never adds a warning. Returning a local error sum and lifting once at Compile:1859 deletes all of them.

**F11. Sentinel defaults hide invariants and disagree with each other** [verified]. `compileScan` has 79 `getD`, almost all on indices valid by construction, and 8 copies of the literal `{ shape := #[], dtype := .f64 }` (Plan/Scan.lean has another 8). The state dtype default is `.f32` (Compile:1253, 1510, 1874) while every signature default is `.f64`. The defaults are unreachable, but they are noise a reader must audit. A total `StateInfo` array (or `Fin`-indexed access) removes them.

**F12. Causality is a property of lowered rows, so the DSL cannot share it, and the DSL's own check is a different, weaker rule** [verified]. `readsIterAhead` (Structural:1196) rejects only `.shift a n` with `n > 0`. The real certificate (extent-aware row plus guarded Farkas branch) lives in `Plan/Scan.lean`. `StateScatter.rewriteGroup` has to replicate `readsIterAhead` (:198) so that a look-ahead writer keeps its `causalityViolation` after rewriting. This is three causality notions at three layers. The layering is defensible (the DSL has no extents), but no document says which notion is authoritative. The plan's is, per the proposal §7.4.

**F13. The guarded-causality kernel is the best code in the section and should be protected, not restructured** [verified]. `guardLeafRows`/`guardCertifies`/`guardCertifiesRow`/`maxSlotOffset` (Scan.lean:207–293) are small, total and pure. Each has a precise docstring, and the rule that `or` must be certified on both sides is soundness-critical (guarded_causality_record "Parked" row). Its known incompleteness (`[s = 0]` sink leaf) is recorded. No change is recommended beyond exporting it as one function both callers use (P1-c).

**F14. Dead or redundant parameters and docs on the scan path** [verified]. `checkCaptures` takes both `numStates` and `states` (always `states.size`, :764–765). `BlockStep.sourceSlots` is documented "no call site today" (RawStep:97), but `soleConsumerMask` calls it (Scan.lean:359). `Slots.outputShape` has no production caller left (only `test/Eval/AffineShapeSolverTest.lean`), yet the comment at Slots.lean:9 and Eval/AGENTS.md:95 say `evalScan` uses it. *(Mention only; Rule 3.)*

---

## 3. What the scan is mathematically, and what that buys

**Semantics.** Let `P = ∏ᵢ [0, Nᵢ)` be the history box with the product order, and `D = ∏ᵢ [0, Nᵢ−1)` the step domain. A state is a complete history `H : P × B → K`, with `B` the non-advancing box and `K` the state's semiring. The scan denotes the unique `H` with

```
H = 0_K  ◁ base-faces  ◁  { (q+1) ↦ F(q, H|≤q, X) : q ∈ D }
```

Here `◁` is overlay of disjoint images, and `F` is the step block applied to external inputs `X` and to the history *restricted to the down-set of q*. "Causal" means exactly that `F(q, –)` factors through that restriction. In categorical terms `H` is a global section of a presheaf on `P`. For one axis, `P = ω` and this is course-of-values recursion, i.e. a **histomorphism** over ℕ. A causal `F` is a guarded (contractive) map in the presheaf topos on `P` (the topos of trees when k = 1), so the fixpoint exists, is unique, and **any linear extension of `P` computes it**. The IR already has the shape of a **guarded trace**: `CaptureSource.state` is the feedback wire, `.external` is the input wire, and the step block is `Ext ⊗ Hist → Hist`.

What this framing does buy:

1. **It explains the IR is already right.** `RawScanPlan` = (base morphism, step morphism, feedback wiring, placements) is the trace presentation. I do **not** recommend a trace/Elgot combinator library or a rebuild of `RawScanPlan`: it would delete nothing. The ugliness is in `compileScan`'s orchestration and in duplicated refusals, not in the IR's shape.
2. **It turns F8 into a law check.** Uniqueness of the fixpoint means that for every program the checker admits, (a) the immutable-snapshot run equals the in-place run, and (b) for multi-axis scans, iterating axis-0-fastest equals iterating last-axis-fastest. These are cheap differential properties over the existing fixture corpus (`DifferentialTest.scanParityCheck`, `ScanUnroll`). They test the **soundness of the causality checker** independently of any hand-written oracle: a non-causal program wrongly admitted would show order dependence. Today agreement between reference and plan is asserted fixture by fixture.
3. **Placements are monos with disjoint images.** A write is an injective affine map from (context × output box) into the state box. Base writes form a coproduct cover of the boundary. `WriteRowKind` is the normal form of the monos the scan admits: each state dimension depends on at most one source coordinate with positive slope. The usable consequence is plain *parse, don't validate*: store the normal form, not an `AffineMap`, in the checked evidence (P2-a). The categorical name adds nothing beyond that; do not introduce a `Box` category.
4. **Sorts carry their zero.** Init is `0_K` of the state's semiring. The design consequence is that `SortAlgebra` (DSL) owns `zeroK : StateInit`, and every other table is a projection of it (P1-e). This needs no more theory than "a semiring has a zero".
5. **The causality certificate is linear arithmetic, not category theory.** It is a one-multiplier Farkas certificate for `guard ⇒ slot ≤ t` over a box. Presenting it as anything else would be decoration. Keep it as is (F13).

**Where categorical framing would NOT pay:** a functor between the reference AST and the plan IR (they live in different layers on purpose); an indexed family for block-local slot tables (the `TensorSlot` index arithmetic is not the problem); optics for the `stateSlotInfo` lookups. None of these deletes code.

**The smaller design (sketch, not Lean):**

```
-- source level, DSL-importable (shared by reference + compileScan + StateScatter)
inductive SlotPlacement            -- one LHS slot, classified ONCE
  | pinned (lit : Int) | free (ax : AxisSpec) | strided (ax : AxisSpec) (scale : Pos) (off : Nat)
  | advancing (ctxPos : Nat) | multiAxis | sourceFree | repeated   -- the last three are refusal or desugar triggers

structure StateInfo where
  name : String; sort : SortAlgebra; dtype : ScalarDType
  shape : Array Nat; advDims : Array Nat          -- advDims[i] ↔ context position i
  bases : Array (StmtIdx × Array SlotPlacement); result : StmtIdx × Array SlotPlacement
  init : StateInit := sort.zeroK

structure ScanAnalysis where       -- = compileScan Phases 0–2, pure
  ctx : Array (AxisSpec × Nat)     -- axis, history extent
  states : Array StateInfo
  scratch : Array (String × StmtIdx × ScratchKind)   -- assign | scatter
def analyzeScan : ScanNode → Sizes → DeclEnv → Except ScanStructureError ScanAnalysis

-- IR level: the checker parses and the evidence stores the parse
inductive OutRow  | free (p : Nat) | strided (p : Nat) (scale : Pos) (off : Nat)
inductive BaseRow | pinned (lit : Nat) | out (r : OutRow)
structure CheckedWrite where state : Fin n; output : Slot; rows : ...   -- step writes: advancing rows implicit
```

`compileScan` then becomes `analyzeScan` followed by `emitBase`, `emitStep` (both reusing one `emitWriter` for the nonlin tail) and `assemble`. Causality runs **once**, in a shared `stepCausalityViolation`, with locator translation.

---

## 4. Concrete improvements

Each item names its acceptance criterion. **Byte-identity oracle for every step:** before starting, capture `repr` of every `RawScanPlan` and every `ScanCompileError`/`EvalError` produced by `ScanCompileTest`, `ScanTest`, `DifferentialTest` and the JAX manifest fixtures, plus the emitted JAX text. Each step must leave that capture unchanged, apart from intended locator-free refactors. The owner already favours byte-identical outputs over runner reruns (memory: build-time feedback).

### P1 (do first; small, mechanical, behaviour-preserving)

- **P1-a. Error plumbing** (S, risk low). `compileScan` returns `Except ScanFailure CompiledScan` (`scan | shape | nonlin | capability`), and the caller lifts once with `warnings`. *Accept:* 0 `scanErr warnings` in `compileScan` (from 32).
- **P1-b. `StateInfo` record + `ScanStmtParts` structure** (S, low). This replaces the 4 parallel state arrays, the `stateInitOf` closure, and the 4-tuple destructurings. *Accept:* `stateNames/stateAdvDims/stateShapes/stateDtypes` gone; `getD si .f32` gone; RawScanPlan repr identical.
- **P1-c. One causality loop and one mask derivation** (S–M, low). Extract `stepCausalityViolation (raw : RawScanPlan) : Option (si × ai × ti × fi)` from `checkScanCore`:778–796. `compileScan` calls it on its own emitted plan and maps `ai → ri` by counting `.assign`/`.scatter` steps before `ai`. Each recurrence statement emits exactly one, so the order (ri, ti, fi) is preserved. *Accept:* `stepMaskOf` and its 4 push sites deleted; one causality loop (from 2); guarded-causality mutants (GC*) still killed after re-anchoring.
- **P1-d. One extent rule** (S, low). Replace compile Phase 2's inline `dimShape` (1097–1114) with the reference's `scanStateShape`, mapping `EvalError.shape e ↦ e`. Add `firstExtentMismatch : … → Option (dim, expected, actual)`, have `outputRowExtentsAgree := (firstExtentMismatch …).isNone`, and delete `scanOutputRowExtent` and the two duplicate 9-line loops. *Accept:* `Compile.lean` has one `WriteRowKind` match site; the tripwire doc count is then correct again.
- **P1-e. Sort owns its zero** (S, low). Add `SortAlgebra.zeroK : SortAlgebra → StateInit` in `DSL/Ast.lean`. `stateInitOf` becomes `(scanStateAlgebra …).zeroK`; `algebraStateInit` becomes "sort of algebra, then `zeroK`"; `TropicalDir.initValue` is defined through it. *Accept:* the `negInf/posInf` mapping is written once in `LeanNCD/` (from 3, plus the reference's `unit0`).
- **P1-f. One `emitWriter`** (M, low–medium). A shared helper for the `.identity/.pointwise/.axiswise` tail, parameterized by the mask basis and returning `(steps, resultSlot, mask?)`. *Accept:* 3 copies become 1 (base, step and top level, if the section-3 reviewer agrees about the top-level copy); slot numbering identical.
- **P1-g. Docs drift fixes** in §5 (S).

### P2 (structural; needs owner decisions in §6)

- **P2-a. Checker parses, evidence stores the parse** (M, medium). Without changing `RawScanPlan`, `checkWrites` returns typed `CheckedWrite`s (`BaseRow`/`OutRow`, with implicit advancing rows for step writes) inside `CheckedScanPlan`. `commitWrite` and `buildScanWriteIndex` take `CheckedWrite.toAffine`, so output is byte-identical. Compile Phase 5's base-write checks call the same parser and translate its error. *Accept:* `writeRowKinds` called from one place; `base/stepWriteRowsOk` reduced to the cover/order clause; the "MUST vs MAY NOT" docstrings (≈70 lines) replaced by the type.
- **P2-b. `analyzeScan`** (M, medium). Phases 0–2 become a pure function returning `ScanAnalysis`, and `compileScan` becomes analysis + emit. *Accept:* `compileScan` under 250 lines; `analyzeScan` directly unit-testable; no `ScanCompileError` thrown in emission code except shape lifts.
- **P2-c. One source-level slot classifier** (M, medium). `SlotPlacement` (§3) goes in a DSL-level module and is used by `StateScatter` (`needsStateScratch`, `hasSourceFreeSlot`, `hasRepeatedAxis`, `placementUids`), the reference (`BaseDim`, `affineWithoutSource`) and compile (`scanPlacementUids`, inline `affineWithoutSource`). *Accept:* 3 source-free implementations become 1 and 2 repeated-axis implementations become 1; `BaseDim` deleted. **Caveat:** StateScatter's version deliberately excludes the `.constant` class, and the reference's does not. Pin that difference with a test before merging (§6 Q3).
- **P2-d. Law checks for causality soundness** (S–M, none). Add differential properties: snapshot vs in-place, and axis order permutation for multi-axis scans, over the admitted corpus (§3.2). *Accept:* a property test that fails if a non-causal program is admitted.

### P3 (only if the owner wants the reference to share structure)

- **P3-a. Shared `ScanStructureError`** (M–L, medium–high). The 8 mirrored constructors become one family used by `EvalError.scan` and `ScanCompileError`, and the reference's `checkScanStructure` calls `analyzeScan`. This **changes error precedence**: the reference's order differs from compile's (its own doc, Eval/Scan.lean:308–330, notes the marker-check difference), and its accept set is larger (diagonal state rows; boundary rule passing on a missing axis). It is not byte-preserving, and the owner must choose (Q1).
- **P3-b. `ScanStmt.scan` as a record** (`ScanNode`) (M, low risk, wide diff: 24 LeanNCD + ~196 test sites). Use a pattern abbreviation or smart constructor to keep test churn mechanical. Worth doing only together with P2-b.
- **P3-c. Typed placements in `RawScanPlan` itself** (L, high). Not recommended now: hand-built malformed-geometry fixtures in `ScanTest.lean` (3,319 lines) and mutation manifests would become unrepresentable rather than refused. P2-a gets most of the benefit.

### Staged refactor sequence (each stage leaves the byte-identity capture unchanged)

1. Capture the golden corpus (RawScanPlan repr, error values, JAX text).
2. P1-a, P1-b. Pure re-plumbing; repr identical.
3. P1-d, P1-e. Same values computed by shared functions; repr identical; WriteRowKind site count and doc updated together.
4. P1-c. Error values identical (verify the `ai → ri` mapping on `stepBlockNonlinBetweenAssignsG`-style fixtures); re-anchor the GC* mutants.
5. P1-f. Slot numbering identical (repr identical).
6. P2-b (`analyzeScan`) and then P2-a (parse in checker). Error values identical; re-anchor `ref_align`/`f32c`/`guarded_causality` manifests.
7. P2-c, then P2-d.
8. P3 only after the owner decides Q1.

Mutation manifests anchor on exact source text (`"old": "  row.getD ctxPos 0 == 0 && …"`), and 24 manifest entries reference `Plan/Scan.lean`/`compileScan`. Every stage above orphans some anchors. Budget a re-anchor pass per stage, or declare the pre-refactor manifests archival.

### Leave alone / do not change

- **`CheckedScanPlan` evidence discipline** (`private mk`, stored `sigs`, `storageKind`, signature tie, `storeArityMismatch`). This is the trust boundary.
- **The checker re-checking compiler output** (Step E). It is the safety net that makes compile-side bugs `invalidPlan`. P1-c shares the *function*, not the *call*.
- **The no-wildcard discipline on `WriteRowKind`.** Keep it until P2-a replaces it with a type.
- **`guardCertifies`' both-sides `or`, and the guard kernel generally** (F13).
- **Desugar-before-core** (`desugarStateScatter`, `propagateStepMasks`). This is the right pattern: features land as denotation-preserving source rewrites, and the unchanged checker re-verifies the result. Only its duplicated predicates should move (P2-c).
- **`mixedRadixRank/Unrank` independent of `allCoords`.** This is deliberate (proposal §9.3).
- **Producer-less constructors** (`captureDtypeNotAdmitted`). Closed-family discipline, documented.
- **The reference's value-level independence** (in-place loop, own `Combine`). It is the oracle. Only its *structural refusals* are candidates for sharing, and only by owner decision.
- **Single-valued policy enums.** They are cheap and mark the extension points.

---

## 5. Docs drift

| Where | Problem | Action |
|---|---|---|
| `Eval/AGENTS.md:95` ("Scan state is allocated with `Slots.outputShape` — there is no `stateShape`; don't reintroduce one") and `Eval/Slots.lean:9–10` | False: `evalScan` uses `scanStateShape` (Eval/Scan.lean:97, 461, 501); `Slots.outputShape` has no production caller | update both |
| `Eval/Plan/AGENTS.md:90` ("multi-axis scans and positive-infinity initialization remain refused") | `JaxRenderProfile.admitsStateInit` admits `.posInf` under the `maxPlus` profile (Executable:321–324; min-plus JAX landed) | update |
| `Plan/Scan.lean:13–17`, `Plan/AGENTS.md:43` ("Nine sites … one in `Compile.lean`") | `Compile.lean` has two (`scanOutputRowExtent` too) | update the count, or delete the site (P1-d) |
| `Plan/AGENTS.md:29` (`BlockStep` (`.assign`/`.pointwise`/`.axiswise`)) | missing `.scatter` | update |
| `RawStep.lean:97` ("no call site today"), `:105` ("All three kinds") | `soleConsumerMask` calls `sourceSlots`; there are four kinds | update (already a parked item in guarded_causality_record) |
| `Plan/Scan.lean:1` ("part 1 of several in this plan") | plan-authoring residue | delete |
| `Plan/Scan.lean:442–446` (`CheckedScanPlan`: certificate is the loop "over `stateReadCausalIn`"), `:650–656` | it is `stateReadCausalGuarded` | update |
| `Compile.lean:1170–1172` ("classification happens later, once … checked in Phase 1 above") | self-contradictory (Phase 1 already ran) | fix wording |
| History narration: `stepWriteRowsOk` doc (Scan.lean:90–108), `pinnedLiteralsInRange` (139–143), `commitWrite` (838–888), `checkCaptures` (473–505), `evalScan` (Eval/Scan.lean:437–446, the 2026-07-30 repro / `RJ6`) | bug archaeology a newcomer does not need; ≈200 lines in total | move to the slice records; keep a one-line invariant plus a record pointer |
| `ScanCompileError.plainStatePinOutOfRange` / `EvalError` twin | the name "predates the block case" (also raised for later-scan block reads) | rename is a closed-family change; note it in the error doc (already done) or rename during P3-a |
| `papers/wave_f_scanplan_proposal.md` (2,251 lines; 34 `§` references from Scan/Compile) | describes the pre-guard, pre-strided, pre-scratch design; §7.4's recognizer ("coefficient `0` for every other … position") is superseded by `causalAdvancingRowIn` + guards | mark as historical design; add a 10-line "what changed since" header pointing to the guarded-causality and state-scatter records |

---

## 6. Open questions for the owner, and unverified claims

**Questions**
1. **Reference independence scope.** Must the reference evaluator's *structural refusals* stay independently implemented (as an oracle), or only its *value semantics*? This decides P3-a and whether P2-c may touch `Eval/Scan.lean`. **Decided 2026-12-14 (`../refactor_program.md` section 3): D5: values stay independent; no shared refusal family (A0 probe P-1 found no divergence).**
2. **Reference snapshot semantics (F8).** Should the reference adopt the immutable pre-step snapshot (one line: read from a frozen `work`) so that agreement no longer depends on causality? Or should it gain the plan's causality check so that `S[j,l+1] := S[j,2*l]` is refused on both paths? **[A0 probe P-1: the reference accepts it and the plan refuses it; on admitted programs the two agree exactly, so no change is needed now.]**
3. **Source-free slot on `.constant`.** `StateScatter.hasSourceFreeSlot` excludes `scatterAffineClass = .constant`; the reference's `affineWithoutSource` does not. Is a `[=n]` slot guaranteed rewritten by `lowerArith` before the reference sees it? (Not verified.)
4. **Mutation manifests.** Should they be re-anchored per refactor stage (cost per stage) or frozen as archival evidence? **Decided 2026-12-14 (`../refactor_program.md` section 3): D8: triage; scan, state-scatter, CTC and JAX manifests stay live.**
5. **`ScanStmt.scan` record (P3-b).** Is the ~196-site test churn acceptable if done with a pattern abbreviation?

**Not verified / not read**
- The JAX emitter's scan code (`renderScanNode`, `renderScanWrites`, ~150 lines) was read only around `buildScanWriteIndex`. Whether it re-classifies writes beyond `applyAffine` is not checked.
- `Block.lean`'s four-guard argument (`nonlinearSourceNotLocalAssignment` etc.) was read only through `checkScanCore`'s docstring.
- `Prepared.lean`/`Check.lean` scan paths were grepped only (they hold no scan logic beyond `destSlot` collection and `dtypeAdmitted`).
- `finalizeScans` was read for classification and causality; its component/union-find logic was not audited.
- F8's observable divergence is inferred from the code; no program demonstrating it was run (builds were forbidden). **[A0 probe P-1 ran 47 admitted fixtures and hand-built non-causal programs: no divergence on admitted programs; the plan refuses every non-causal one.]**
- The equality claims behind P1-c (`stepMaskOf` ≡ `soleConsumerMask`) and P1-d (inline `dimShape` ≡ `scanStateShape`) are from reading. Confirm them with the byte-identity capture before deleting either copy.
