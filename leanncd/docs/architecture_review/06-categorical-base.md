# Section 6: Categorical foundations and the realization bridge

> **Evidence appendix to [`../lean_architecture_assessment.md`](../lean_architecture_assessment.md).** Reviewed against commit `097db840` (14 Dec 2026); file:line references are valid at that commit only and will drift. Nothing here was built or run; `[verified]` = read in code, `[suspected]` = inference. Produced by an independent reviewer under the shared brief in [`00-method.md`](00-method.md).


Scope: `LeanNCD/{Base,Core,Algebra,Grothendieck,Instances,Mixins,Props,Seam,Acset,Bridge}`, their AGENTS.md files, `realize.md`, `SORRY_INVENTORY.md`, `LeanNCD.lean` header. Code state `097db840`. Note: the brief lists `Bridge/{Graded,Weave}.lean`. Those files do not exist. The real files are `Core/Graded.lean` and `Core/Weave.lean`, and both are covered here.

**Bottom line.** The categorical layer is a specification sketch that the running system never consults. In practice it is three things:

- **A free symmetric monoidal category `Br` on uninterpreted generators.** It is sorry-free apart from one lemma. It is reached only from the routed `ThreadedComposed`, which nothing executes.
- **About 830 lines of graded/actegory/algebra classes.** Five classes have no instance at all. The one instance that exists has every data and law field except `sh` set to `sorry`.
- **A `ThreadedComposed` to acset codec (1,625 lines) with a real round-trip proof.** That proof is what the "§8 DSL/CSV agreement" theorem actually rests on.

No functor runs from any of these categories to values. The numerical pipeline (`compileToScheduled` → Eval/Plan → JAX) is a parallel track that shares nothing with `Base/St` or `Base/Br` except `SizeExpr`.

---

## 1. Map

| Dir | Files (lines) | Key declarations | Non-test consumers outside its own dir |
|---|---|---|---|
| Base | ColoredPROP 102, Numeric 12, SizeExpr 29, St 385, Br 444, BrWiring 90 | `SmallCategory`, `ColoredPROP`, `Elemental`; `StMat` (Coeff = `MvPolynomial String ℤ`); `Hom`/`Rel`/`BrMorph` (free strict SMC + per-wire copy/discard); `brCancelPoint` (sorry); `wiringBy` | SizeExpr: DSL/Ast, DSL/Target, Acset. St/Br/BrWiring: **Bridge only** (+ Instances, Algebra/Target) |
| Seam | Adapter 159 | `ColoredPROP` → Mathlib `Category`/`MonoidalCategory`/`SymmetricCategory` (fully proved) | Core/Graded, Algebra/Target |
| Core | Graded 134, Weave 34 | `DGradedColoredPROP` (act, δ, δ0, υ, α + laws, `broadcast_gen`), `ev_p_naturality`; `Weave`, `weave_unique` (sorry) | Mixins, Props, Grothendieck, Algebra, Instances (all inside the tower) |
| Mixins | Temporal 58, Stubs 21 | `TemporalGraded`, `RouteStructure`, `SymmetryGraded` | Props/Generic only (Stubs: none) |
| Grothendieck | Split 48 | `structuralCongruence := True`, `CSharp` | **none** (one `#check` in a test) |
| Algebra | Target 118, Algebra 124, Construct 31 | `TargetActegory`, `Algebra`, `ParaAlgebra`, `semiring_choice_split` | **none** |
| Props | Generic 73 | `lift_functorial`, `weave_subsingleton`, `scan_batches`, `scan_catamorphism` | **none** |
| Instances | StBr 26 | `instDGradedStBr` (10 of 11 fields `sorry`) | Algebra/Construct (import only) |
| Acset | SBrInstance 73, Csv 150, Io 136 | Python-mirroring schema; `readSBr`/`writeSBr` | Bridge (schema only); Csv/Io: **tests only** |
| Bridge | Realize 255, SBr 22, Agreement 466, AcsetCodec 1625 | `realize : (tc) → tc.WellFormed → Σ dom cod, BrMorph dom cod`; `compile_wellFormed`; `from/toThreadedComposed` + round trip; `realizeSBr`; `realize_fromThreadedComposed_agree` | Semantics/TensorLogicSemanticCoreSpike (nondefault lib); test/DSL/Pipeline/RouteFragmentCorpusTest |

Call flow, verified by grep over `^import` and identifier uses:

```
TLProgram.compile = compileToScheduled >>= route   (DSL/Compile.lean:26-38)
   └─ ThreadedComposed ──► Bridge.realize ──► BrMorph            (no consumer)
                        └► AcsetCodec.fromThreadedComposed ─► SBrInstance ─(never written to CSV in any non-test code)
TLProgram.compileToScheduled ──► Eval / Eval.Plan / JAX codegen    (the real pipeline; never touches Base/St, Base/Br, Bridge)
```

`grep -rnwE "StMat|StObj|BrObj|BrMorph|ArrayType|Elemental"` over `LeanNCD/{Eval,DSL,Semantics,Exec}` and `experiments/` finds only doc comments. The one code hit is `TensorLogicSemanticCoreSpike`, a nondefault lib. `route`, `routeCore`, `TLProgram.compile` and `tl!{` have no code consumer in Eval, Semantics or the JAX codegen. Every grep hit there is in prose.

---

## 2. What is wrong (or costly)

### F1. No functor connects the categorical layer to execution. `realize` targets syntax, not semantics. [verified]
- `BrBase.op : String` (`Base/Br.lean:28`). `realizeBrBaseP` sets `op := b.op.toString` (`Bridge/Realize.lean:54`). `Br` is therefore the free SMC on string-labelled boxes, and two morphisms are equal only through `Rel`'s structural laws.
- No `Algebra`/`TargetActegory` instance exists anywhere (6 classes with zero instances; see F3). `Algebra/Target.lean:70-78` records that a faithful `Mat ℝ` actegory is impossible with symbolic sizes.
- The routed artifact is lossy relative to what executes:
  - Scans are collapsed into a single `.scan`/`.scanAffine` box, so their bodies are lost (`DSL/Compile.lean:40-43` says so).
  - `Lowering.lean:464-476` maps every non-nonlinear statement to `.contract`/`.maxreduce`/`.minreduce`/`.scatter`. `UnaryOp` (log/exp/sin/cos/sqrt/recip, `Ast.lean:161`), the sort (`SortAlgebra.bool`, `Ast.lean:139`), Iverson predicates and masks never reach `BrOp` (`Target.lean:54-69`).
  - `weaveToArrayType` hardcodes `dtype := .reals` (`Realize.lean:41-42`), so Boolean tensors realize as reals.
  - The consequence (inferred from that op-selection code, not run): `Y[i] = exp(X[i])` and `Y[i] = X[i]` realize to the same `BrMorph`.
- **Why it hurts.** Docs present `realize` as the program's meaning. `realize.md:376-380` says agreement "is what earns 'the math describes the program'". It is a structural shadow that drifts further from the executable language with every slice. Since August, none of Boolean sorts, tropical scatter, state scatter, CTC or mask propagation touched `BrOp`, and nothing noticed, because nothing consumes it.

### F2. "§8 agreement" is a corollary of the codec round trip. `realize` plays no part in it. [verified]
- The whole proof of `realize_fromThreadedComposed_agree` (`Agreement.lean:447-454`) is `rw [toThreadedComposed_fromThreadedComposed, dif_pos h]`. It holds verbatim for any function in place of `realize`.
- `realizeSBr` (`SBr.lean:17-20`) is "decode, then call `realize`", with a classical `if` that falls back to `⟨[], [], idm []⟩` on malformed input.
- The substantive results here are two:
  - `toThreadedComposed ∘ fromThreadedComposed = id` (AcsetCodec, about 1,250 proof lines).
  - `compile_wellFormed` (`Agreement.lean:417`): every compiled routed DAG is type-consistent. This is a genuine compiler invariant about `route`.
- `agree_dom`/`agree_cod` are `congr_arg` projections of the same equation.

### F3. Most of the tower is uninstantiated, or instantiated by `sorry` data. [verified]
- **Zero instances anywhere** (grep of `instance|def|example … : Class` over LeanNCD, test, spikes and experiments): `TemporalGraded`, `RouteStructure`, `SymmetryGraded`, `TargetActegory`, `Algebra`, `ParaAlgebra`.
- **One instance of `DGradedColoredPROP`.** `instDGradedStBr` (`Instances/StBr.lean:13-24`) has `act := sorry`, which is the *functor itself*, plus 9 law/iso fields as `sorry`. Theorems that "specialize to `Br` through it" are statements about a `sorry` functor.
- **Props/Generic, theorem by theorem:**
  - `scan_batches` is the class field `lift_fold_dist` renamed.
  - `scan_catamorphism` is `restrict_id` plus `comp_id`.
  - `weave_subsingleton` re-exports the sorry `weave_unique`.
  - Only `lift_functorial` and `ev_p_naturality` (Graded) are proved generic lemmas, and they are consumed by nothing.
- **`Grothendieck/Split.lean:17-18`** sets `structuralCongruence C := fun _ _ _ _ => True`. `CSharp` is the quotient by the total relation, i.e. a thin category in which all parallel morphisms are equal. It type-checks and is actively misleading. Its only use is `#check @Cˢʰᵃʳᵖ` (`test/Grothendieck/SplitTest.lean:8`).
- **`Algebra/Construct.lean:27`**: `semiring_choice_split : ((1:ℝ)+1 ≠ 1) ∧ ((true || true) = true)`. It imports `Instances.StBr` for nothing.
- **Tests for these dirs**: 50 `#check`/`#print axioms` lines against 16 `example`/`#guard`/`theorem`. They mostly prove "it elaborates".
- **Activity**: no commits since July (Core 2026-07-03, Instances 2026-06-14, Seam 2026-06-21, Algebra/Props/Mixins 2026-07-10/11). Grothendieck's last commit (2026-11-24) *deleted* content.

### F4. Tiny directories, and the actegory laws are written twice. [verified]
- 8 directories hold 1,888 non-Bridge lines. Mixins (79), Grothendieck (48), Props (73), Instances (26), Seam (159) and Core (168) are each one or two files.
- `TargetActegory` (`Algebra/Target.lean:14-65`) restates `DGradedColoredPROP`'s actegory data and laws field-for-field (`δ_V`/`δ0_V`/`υ_V`/`α_V`/`act_unit_assoc_V`/`υ_nat_V`/`dist_coh_V` against `Core/Graded.lean:29-86`). The comments themselves say "Mirrors …". The only reason is that one is phrased over `ColoredPROP` and the other over Mathlib `MonoidalCategory`, even though the Seam already gives every `ColoredPROP` a Mathlib `MonoidalCategory`.
- The pinned Mathlib has `CategoryTheory.MonoidalRightAction` (`Mathlib/CategoryTheory/Monoidal/Action/Basic.lean:433`), which is the actegory structure both classes hand-roll.
- `SmallCategory` (`ColoredPROP.lean:7-14`) re-implements `Category`. The Adapter then translates back, and `smallComp_eq` and the `have hg : f ≫ g = SmallCategory.comp f g` blocks (`Adapter.lean:134-135, 152-153`) exist only to shuttle between the two.

### F5. The codec boundary validates syntax, then silently invents data. [verified]
- **CSV layer (`Acset/Csv.lean`, `Io.lean`).** Field arity and Nat/Int/UID parse errors are reported. But:
  - `decodeAxisType` maps any unknown tag to `.rawAxis` (`Csv.lean:41-44`).
  - `decodeReqBool` maps anything except `"true"` to `false`. `decodeBoolOpt` maps any non-empty, non-`"true"` value to `some false` (`Csv.lean:96-105`).
  - The header row is dropped unchecked (`Io.lean:93`).
  - Commas are never unquoted (`parseTable`, `Csv.lean:28-31`).
  - No foreign-key or contiguity check exists.
  - `readSBr ∘ writeSBr` is `#guard`ed on 3 instances (`test/Acset/IoTest.lean:72,76`); there is no theorem.
- **Codec decode (`AcsetCodec.lean:263-355`).** `toThreadedComposed` is total by design and has 15 default sites in 94 lines:
  - `lookupSize` gives `.lit 0`, and `decodeWeaveAt` turns a missing position into `.tiled`.
  - A `.tiled` degree slot becomes `default`, and matrix entries fall back to `getD 0`.
  - A missing `EquationRow` gives `"" ⇒ 0 ⇒ .contract` (`brOpOfIdx`, `:116`). A missing wire becomes `.external 0`.
  - Steps are indexed by `List.range s.equations.length` rather than by the actual `equationIdx` values (`:347-348`), so non-contiguous indices decode silently to wrong steps.
  - `realizeSBr` then maps anything not `WellFormed` to the empty identity.
- **Two incompatible conventions share one type.** `Acset.SBrInstance` is both the Python-faithful schema (`readSBr`/`writeSBr`, byte-checked against Python fixtures in `test/Acset/FixtureTest.lean`) and the "synthetic" Lean codec encoding:
  - the op index is carried as a unary numeral in `lhsName`;
  - wires are unary `Nat.pair` codes in `wireLabel`;
  - `.natAxis` is a tiled sentinel, and `.normAxis` is used as a name slot.

  The Bridge AGENTS.md admits it is "NOT byte-faithful". Nothing stops a Python-read instance from reaching `toThreadedComposed`, where every op becomes `.contract`. The §8 claim that "the DSL route and the CSV route agree" therefore never touches a CSV produced by Python, or a CSV at all: `writeSBr`/`readSBr` have no caller outside tests.

### F6. Parallel arrays in the presentation types, paid for in `getD`s and `WellShaped`. [verified]
- `ThreadedComposed = {steps : List BrBaseP, routing : List (List Wire), nExternal}` (`DSL/Target.lean:114-118`). `BrBaseP = {inputWeaves, outputWeaves, reindexings : List …}` (`:93-99`).
- Port `j` of step `i` is spread across `routing[i][j]`, `steps[i].inputWeaves[j]` and `steps[i].reindexings[j]`. `WellShaped` (`AcsetCodec.lean:556-570`) exists to assert that these lists line up.
- Measured `getD` counts: AcsetCodec 199, Agreement 60, RouteSpec 40, Realize 34, Target 8, for **341** in total. `steps.getD`/`routing.getD` alone appear 94 times.

### F7. Layering. [verified unless marked]
- **(a)** `Base/SizeExpr.lean:1` does `import Mathlib`, with a comment claiming it "backs the deriving clause". Core Lean 4.30 ships `Lean/Elab/Deriving/ToExpr.lean`, `DecEq`, `Repr` and `Inhabited`, so the claim is false [verified that the handlers exist; not verified by building]. Because `DSL/Ast` and `DSL/Target` import `SizeExpr`, the whole executable track transitively imports all of Mathlib. By contrast, `Semantics/*` carefully imports targeted Mathlib modules.
- **(b)** `AcsetCodec` imports `Bridge.Realize`, which pulls in `Base.Br`, `St`, `MvPolynomial` and Mathlib, only so that its round-trip theorem can take `tc.WellFormed`. The proof uses only `h.1` (`wellFormedDom`) and `h.2.2.2` (reads in the pool) (`AcsetCodec.lean:1546-1590`). Neither mentions `ArrayType`; the type-matching conjunct goes unused.
- **(c)** The presentation type leaks back into the source AST. `Stmt.recurMorphism : String → AxisSpec → ThreadedComposed → Stmt` (`DSL/Ast.lean:191`) is why `DSL/Ast` imports `DSL/Target`. It has no surface syntax, and every evaluator rejects it (`Eval.lean:48`, `Eval/Scan.lean:426`, `Eval.lean:183`). Yet `recurMorphism|scanPre` appears **125 times across 20 files**, including Eval/Plan/Compile (15), Structural (27) and Semantics/Source (5).
- **(d)** `compile_eq_physical_route` (`Agreement.lean:31-76`) unfolds the entire `compile` do-chain. Any new pipeline pass can therefore break a Bridge proof; `939e668d` (mask propagation) had to add `pure_bind` to its simp set.
- **(e)** Inside `namespace LeanNCD`, the name `Algebra` (`Algebra/Algebra.lean:11`) shadows Mathlib's `Algebra R A`.

### F8. Three representations of an axis, two of them now identical. [verified]
- `Axis = {name : Option String, size : SizeExpr}` (`St.lean:9-11`) and `AxisP = {name : Option String, size : SizeExpr}` (`Target.lean:36-39`) are the same record, and `realizeAxis` is the field-copy (`Realize.lean:10-11`). The same holds for `WeaveSlot`/`WeaveSlotP` and `WeaveShape`/`WeaveShapeP`.
- `LeanNCD.lean`'s "three parallel type families … CANNOT be merged" was true before `SizeExpr` replaced `Numeric`. It is now false for axes and weaves. It is still true for `StMat` (dependent, `MvPolynomial` entries) against `StMatP`, and for `BrMorph` against `ThreadedComposed`.
- There are three integer-affine-map types: `StMat`, `StMatP` (`List (List Int)`) and `Eval.Plan.AffineMap` (`Array (Array Int)`, `Kernel.lean:26`). No executable code composes affine maps, so `St`'s category structure (composition, the identity laws) has no executable counterpart.

### F9. Sorry census vs. the docs. [verified]
- There are 14 real `sorry`s:
  - StBr: 10;
  - St: `swap_hexagon_fwd`/`swap_hexagon_rev` (2, `St.lean:269-270`);
  - `brCancelPoint` (1, `Br.lean:307`);
  - `weave_unique` (1, `Weave.lean:32`).
- None is load-bearing for any executable or Bridge result:
  - `brCancelPoint` feeds only `def brElemental` (`Br.lean:432`), a def with zero uses that is not even an instance.
  - The St hexagons feed only the generic `instSymmetricOfColoredPROP` at `St`, which nothing uses.
- `realize`, `AcsetCodec` and `Agreement` are sorry-free.

---

## 3. Category-theoretic reading and restructuring

**What the structure really is.**
1. **`Br` is the free symmetric monoidal category with a non-natural commutative comonoid on each wire.** This is the gs-monoidal / copy-discard (CD) shape, generated by a signature Σ of `BrBase` boxes. `realize` is the unique (up to `Rel`) interpretation of a topologically ordered port graph into the free CD category. It is the standard "DAG ⇒ string diagram" construction, and it is correct and well executed. Its value is **typing**: `compile_wellFormed` certifies that `route` emits a well-typed string diagram.
2. **A semantics would be a CD functor `⟦-⟧ : Br_Σ → V`**, fixed by an interpretation of Σ, i.e. what each box computes. Freeness means you only have to give the generators. That is exactly the piece that is missing: Σ is `String`-labelled and drops sorts, unaries and scan bodies (F1). The executable interpreters (`Eval`, `Eval.Plan`) *are* that semantics, but they consume a different syntax (`ScheduledProgram`), not `Br`.
3. **The grading (`DGradedColoredPROP`) is a right action of `St` on `Br` with a shape map.** Mathlib's `MonoidalRightAction` is that actegory. `broadcast_gen` and `Weave` assert that every box factors through a lift, i.e. that boxes are cartesian over the shape fibration. It is a sound idea, but in the executable language it is the einsum degree/weave structure that `BrBaseP` already carries as plain data (`degree`, `inputWeaves`, `reindexings`).
4. **The structure/data split** is not represented formally (Dat was deleted; `CSharp` is a stub quotient). Operationally it lives in `Eval/SizeInfer` + `Eval/SizeSolve` (540 lines). Given a structural program, meaning symbolic `SizeExpr` axes and affine index maps, and the boundary shapes, they solve integer-affine constraints for every axis, including internal axes no boundary sees. That is precisely a section of the span-shaped fibre over a structural morphism. The honest formal content would be **soundness of `solveSizeConstraints`** (a returned sizing satisfies every constraint of the program) together with **uniqueness**, if it holds. That is a fibre-of-a-span statement about real code, with no Grothendieck construction needed.
5. **The semiring choice of §7.5** is real in the executable track: `SortAlgebra` (`Ast.lean:139`), `ContractionAlgebra` (`Eval/Plan/Types.lean:98`), `StorageCarrier` (`Eval/Plan/Adapter.lean:53`), `ScalarOps`/`Carrier` (`Semantics`). The `Algebra`/`TargetActegory` classes are not connected to any of them. In that sense the "algebra functor" exists as the evaluator parameterized by a semiring record, and the categorical class adds nothing on top.

**What would pay for itself.**
- **Laws as metamorphic tests on the executable evaluator.** This is where the category theory is actually load-bearing for correctness. `test/Eval/PropertyOracle` already tests three of them without naming them:
  - `programPermutations` checks symmetry/interchange: independent statements commute.
  - `materializeSplit` checks composition through an intermediate.
  - `ScanUnroll` checks the catamorphism law: a scan equals its unrolling.

  Missing laws that are cheap and target the scan/state-scatter area the owner worries about:
  - **Batch-lift law (Prop 8.8, `lift_fold_dist`)**: adding a fresh batch axis to every tensor of a scan program must equal evaluating each batch slice independently. This is the vmap law, and it would exercise scan state, state scatter, masks and CTC across a batch.
  - **Scan split law (Prop 8.7, iterate/restrict)**: running N steps equals running k steps, then N−k steps seeded with the final state of the first run.
  - **Discard law (counit)**: appending a dead statement does not change outputs.
  - **Tensor law**: the disjoint union of two programs evaluates to the pair of their results.
  - **Copy law**: the evaluator is deterministic, so duplicating a producer and reading each copy once equals reading one producer twice. `Br` deliberately does not assume this law; the evaluator does satisfy it, and testing it pins the property.

  Each law deletes nothing, but it turns a paper proposition (currently a trivial theorem over an uninstantiated class) into a check that can fail.
- **Parse, don't validate, at the codec.** Use `decode : SBrInstance → Except DecodeError ThreadedComposed` (or `Except DecodeError {tc // tc.WellShaped ∧ tc.wellFormedDom}`) and delete the `realizeSBr` identity fallback. The round-trip theorem becomes `decode (encode tc) = .ok tc`. The code at `AcsetCodec.lean:110-115` already estimates the cost as "restate 5 theorems plus `realizeSBr`".
- **Per-port records instead of parallel lists** (if the Bridge is kept). Sketch:

  ```
  structure PortP where wire : Wire; weave : WeaveShapeP; reindex : StMatP   -- with dims as Fin-indexed, or validated smart ctor
  structure StepP where op : BrOp; degree : StObjP; inputs : List PortP; outputs : List WeaveShapeP
  structure ThreadedComposed where steps : List StepP; nExternal : Nat
  ```

  This makes `WellShaped` conjuncts 1–2 unrepresentable. It removes the `steps.getD i`/`routing.getD i` pairing, which accounts for most of the 94 such sites. But it is a large proof refactor across AcsetCodec, Agreement and RouteSpec. Worth it only if the Bridge has a future.

**Where a categorical framing would NOT pay:**
- Instantiating `DGradedColoredPROP StObj BrObj` for real (the `act` lift on a free quotient), or `TargetActegory` with symbolic sizes. The repo already documents the obstruction (`Target.lean:70-78`), and nothing would consume the result.
- Finishing `brCancelPoint` (needs a cospan/gs-monoidal normal-form model) or the St hexagons. Both are purely internal coherence work. No executable claim depends on them.
- A Grothendieck/fibration formalization of sizes. The concrete content is solver soundness (point 4 above).
- Folding `ColoredPROP` into Mathlib classes *for its own sake*. That is worth doing only if the tower is kept active (P2-c below).

---

## 4. Concrete improvements

### P1

**P1-a. Quarantine the uninstantiated tower out of the default library.** (S, low risk)
- Move `Core/*`, `Mixins/*`, `Grothendieck/Split`, `Algebra/*`, `Props/Generic` and `Instances/StBr`, with their 9 test modules, into a nondefault `lean_lib` (e.g. `CategoricalSpec`). This is the same pattern as `SemanticCoreSpike`.
- Keep `Base/{ColoredPROP,St,Br,BrWiring,Numeric}` and `Seam` wherever the Bridge lives.
- This is behaviour-preserving: no production or Bridge module imports the moved files (verified import graph, §1).
- *Acceptance:*
  - The default `LeanNCD` target contains 3 real `sorry`s (St ×2, `brCancelPoint`) instead of 14.
  - `grep -rn "^import LeanNCD.\(Core\|Mixins\|Grothendieck\|Algebra\|Props\|Instances\)" LeanNCD` is empty.
  - `LeanNCD.lean` drops 9 imports.
- *Do first:* delete `Grothendieck/Split.lean`'s `CSharp` (a quotient by `True`) and `Algebra/Construct.lean` (a trivial fact that imports a sorry instance). Alternatively mark both as explicit placeholders in that lib. They are misleading rather than merely unfinished.

**P1-b. Tell the truth about the semantic link in docs.** (S, no code risk)
- Restate `realize` as "type-correctness certificate for `route`: every compiled routed DAG is a well-typed CD string diagram over a `String`-labelled signature".
- Restate "agreement" as "codec round trip".
- Record that `BrOp` erases unary ops, sorts, masks and scan bodies.
- See §5 for the file list. *Acceptance:* no doc claims `realize`/Agreement relates to execution.

**P1-c. Add executable law tests in `test/Eval/PropertyOracle`.** (M, low risk, tests only)
- Add the batch-lift (vmap), scan-split, discard and disjoint-tensor laws (§3). Reuse the `Gen`/`ScanGen` generators and the `Compare` tolerance machinery.
- *Acceptance:*
  - At least 4 new named law properties run on the existing scan corpus.
  - Each comes with a mutation kill, following the repo's mutant-manifest practice. For example, perturbing the state-scatter commit index must fail the batch-lift law.

### P2

**P2-a. Make the codec decode partial and type-separate the two encodings.** (M, medium risk: restates the round trip and `realizeSBr`)
- `toThreadedComposed : SBrInstance → Except DecodeError ThreadedComposed` checks:
  - op tag in range (use `brOpOfIdx?`);
  - `equationIdx` contiguity;
  - every referenced UID present in `axisSizes`;
  - the slot/position contiguity that the encoder guarantees.

  Delete the `.external 0`, `.lit 0` and `.contract` defaults and the `realizeSBr` identity fallback.
- Wrap the synthetic encoding in its own type, e.g. `structure CodecTables where raw : Acset.SBrInstance`, so a Python-read instance cannot be decoded by accident.
- *Acceptance:* `grep -c "getD\|default" ` over the decode section (`AcsetCodec.lean:263-355`) drops from 15 to ≤ 3 (index lookups after validation). Round-trip theorem restated as `decode (encode tc) = .ok tc`.
- Also tighten the CSV field decoders:
  - unknown `AxisType` → error;
  - booleans other than `"true"`/`"false"` → error;
  - header row checked against the expected column list.

**P2-b. Decouple the codec from the math tower.** (S, low risk)
- Replace `tc.WellFormed` in `toThreadedComposed_fromThreadedComposed` with the two conjuncts it actually uses (`wellFormedDom = true ∧ reads ⊆ poolAt`). Move `poolAt` and `outputSlots`, which are pure `List Wire` bookkeeping, from `Realize.lean` to `DSL/Target.lean` or a small `Bridge/Routing.lean`.
- *Acceptance:* `AcsetCodec.lean` imports neither `Bridge.Realize` nor any `Base.Br`/`Base.St`, and does not import Mathlib beyond `Nat.Pairing`.

**P2-c. Drop `import Mathlib` from `Base/SizeExpr.lean`.** (S, medium risk: modules may rely on transitive Mathlib)

> **A0 outcome (P-8, 2026-12-14):** partly settled. `Base/SizeExpr.lean` compiles standalone with `import Lean` in place of `import Mathlib`; whether the DSL modules that reach Mathlib only through it still build was not tested. See `../lean_architecture_assessment.md` (section 9, "A0 results") and `12-a0-probe-report-frontend.md`.

- The deriving handlers are in core. Expect a few downstream modules to need targeted Mathlib imports, as `Semantics/*` already does.
- *Acceptance:* `DSL/Ast`, `DSL/Target` and `Exec/*` no longer transitively import `Mathlib`. Measure with `lake exe graph` or by build time of `LeanNCD.DSL.Ast` from a clean `.lake/build` for that module.

**P2-d. Merge `Axis`/`AxisP` and `WeaveSlot`/`WeaveSlotP`.** (S, low risk)
- Move the computable records to a `Base/Shape.lean`, with one definition deriving `DecidableEq, Repr, ToExpr`. Use it from both `St`/`Br` and `DSL/Target`.
- Delete `realizeAxis`, `realizeStObj`, `realizeWeaveSlot`, `realizeWeaveShape` and `realizeWeaveShape_targetAxes` (`Agreement.lean:91`).
- *Acceptance:* 4 realize defs plus 1 lemma deleted, and `Realize.lean`/`Agreement.lean` still sorry-free.

**P2-e. If the tower stays active, rebase it on Mathlib.** (M, low risk, only if not quarantined)
- Use `MonoidalRightAction` for both `DGradedColoredPROP`'s action and `TargetActegory`. This deletes about 50 lines of duplicated actegory laws.
- Rename `LeanNCD.Algebra` (e.g. `GradedAlgebraFunctor`) to stop shadowing Mathlib's `Algebra`.

### P3

**P3-a. Per-port records in `ThreadedComposed`/`BrBaseP`** (§3). (L, high proof churn)
- Only do this if the owner wants the routed artifact and Bridge long-term.
- *Acceptance:* `WellShaped` reduced to matrix-dimension facts only; `steps.getD`/`routing.getD` count 94 → ~0.

**P3-b. Decide the fate of `Stmt.recurMorphism`/`scanPre`.** (M)
- It drags `ThreadedComposed` into the source AST and costs 125 match-arm mentions across 20 files for a feature every evaluator rejects. Options:
  - delete it;
  - move it to a route-only side channel.
- Acceptance: `DSL/Ast` does not import `DSL/Target`.

**P3-c. Make `BrOp` (or `BrBase.op`) faithful** if `realize` is ever to carry meaning. (M)
- Include the sort, an optional `UnaryOp`, a mask flag and the scan body. Change `BrBase.op : String` to `BrOp`.
- Pair this with a stated `⟦-⟧` on generators and a differential test `eval ≈ ⟦realize⟧` on the corpus.
- This is the only route by which the categorical layer earns a semantic role. It is large and should be a deliberate decision, not drift.

**P3-d. Generate the sorry census.** (S)
- Replace `SORRY_INVENTORY.md`'s milestone narrative with a script-generated table: `grep -rnw sorry` plus `#print axioms` over the default target.

### Leave alone
- **`Br`'s `Hom`/`Rel` quotient, the cast/`HEq` lemmas (`brHEq_mk_cast`, `StMat.hext`) and the non-natural `copyW`/`delW`.** This is correct, sorry-free, idiomatic free-CD-category work. The non-naturality is semantically essential (Fox); do not "simplify" it to a cartesian structure.
- **`compile_wellFormed` and the `wf_*` conjuncts.** They form the only formal statement about `route`'s output, and `topo_bound` has already caught a real bug (`897d515`). Keep them while `route` exists.
- **AcsetCodec's unary-numeral and `Nat.pair` encodings, `from_field_filter`, and `brOpOfIdx?` as the single table with `#guard`s and `cases <;> rfl`.** These are deliberate proof-engineering choices, each with a documented reason.
- **`Acset/Io` and the byte-for-byte Python fixture test (`test/Acset/FixtureTest.lean`).** This is the one genuine interop check.
- **`Elemental` as an opt-in mixin.** It is what keeps `instance Br` sorry-free.

---

## 5. Docs drift

| File | Statement | Reality | Action |
|---|---|---|---|
| `Seam/Adapter.lean:42-52` | the 3 naturality squares "remain deferred as `-- SIGNATURE` `sorry`s" | proved via `natOfHEq` (`:78-89`); file has no `sorry` | update docstring |
| `Seam/Adapter.lean:97-104` | braiding naturality and hexagons "remain `-- SIGNATURE` `sorry`s" | proved (`:113-156`) | update |
| `Base/Br.lean:263-270` | `brCancelPoint` is "needed here only because `elemental` is a mandatory `ColoredPROP` field (demoting it … would retire this)"; "ONLY consumer is `weave_unique`" | already demoted (`ColoredPROP.lean:93`); sole consumer is the unused `def brElemental` | update |
| `Base/ColoredPROP.lean:89-91`, `Base/AGENTS.md:28,59` | "executable … tensor-slice extraction uses `St` elementality" | no executable module references `St` or `Elemental` | delete claim |
| `Base/AGENTS.md:21` | import order `Numeric → ColoredPROP → St → Br → SizeExpr` | `St` imports `SizeExpr` | fix |
| `Base/AGENTS.md:32` | `Br` used by `Core/Weave.lean` | Weave does not import `Br` | fix |
| `LeanNCD.lean` header | `Numeric = MvPolynomial String ℕ` for sizes; Bridge realize/agreement bodies listed as sorry; `[body deferred]`, `[extraction deferred]`; "compile (8 phases)"; "three families CANNOT be merged" | sizes are `SizeExpr`; Bridge sorry-free; `compile` chains 12 steps; Axis = AxisP | rewrite header (one paragraph per track, no milestone history) |
| `Bridge/AGENTS.md:5,22` | "only `LeanNCD.lean` imports Bridge" | also `Semantics/TensorLogicSemanticCoreSpike` and `test/DSL/Pipeline/RouteFragmentCorpusTest` | fix |
| `Bridge/AGENTS.md:33` | agreement is "top-level correctness claim of the whole bridge" | it is the codec round trip (F2) | reword |
| `realize.md:38, 342, 402` | "`realize` contains a `sorry`"; "Agreement.lean (still `sorry`)"; conjuncts "currently `sorry`" | all closed | archive or rewrite §1/§6/§7 |
| `realize.md:52` | `BrBase.op : BrOp` | `op : String` (`Br.lean:28`) | fix |
| `realize.md:376-380`, `§8` | agreement "earns 'the math describes the program'"; `WellFormed` "does not currently hold" | agreement is codec-only; `compile_wellFormed` is proved | rewrite as historical or delete |
| `SORRY_INVENTORY.md:22, ~117, Milestone H` | "`Br`'s laws remain stubbed"; "St is fully sorry-free again"; live `instAlgebraBrMatR` | `Br` proved; St has 2 hexagon sorries; Mat instances deleted (`eb09a6d`) | replace with generated census (P3-d); archive narrative |
| `Grothendieck/Split.lean:6-22` | `CSharp` is "the structural index PROP" | quotient by `True`; thin | delete or label "placeholder, wrong by construction" |
| `Acset/SBrInstance.lean` (`SBrInstance` doc) | "a point of the span-shaped size data `Dat₁(m)`" | no `Dat` exists in Lean; the codec's use of this type is not Python-faithful | soften to "flat relational encoding" |
| `Base/SizeExpr.lean:1` | Mathlib "backs the deriving clause" | core handlers suffice (unverified by build) | fix with P2-c |
| `../papers/codebase.md` | — | covers the Python package only; no leanncd content | nothing to update; do not cite it as Lean docs |

---

## 6. Open questions and unverified claims

**Questions for the owner**

1. **Is the routed `ThreadedComposed` → `Br` path a product goal or a historical milestone?** If it is not a goal, P1-a can extend to moving `route`, `RouteSpec` and Bridge into the nondefault lib. That is about 1,500 DSL lines (RouteSpec 874 plus the `route`/`buildStep` part of Lowering) plus 2,368 Bridge lines, and the codec would stop constraining pipeline edits (F7-d). If it is a goal, P3-c (a faithful `BrOp` plus `⟦-⟧`) is the work that makes it mean something. **Decided 2026-12-14 (`../refactor_program.md` section 3): D1: historical; quarantine in B6.**
2. **Is there any consumer, current or planned, of Lean-written acset CSV for Python?** None exists today. If none is planned, the synthetic codec (1,625 lines) exists only to prove its own round trip. **[Answered: D1 (ACSet is historical) and E11 (2026-12-20): no consumer, so decode stays total and P2-a is not done; reopen if a consumer appears.]**
3. **Should the categorical propositions (8.7 scan-as-catamorphism, 8.8 batch-lift) be re-homed as executable law tests (P1-c)** in place of the class-level restatements?
4. **`recurMorphism`: keep or delete?** (P3-b) **Decided 2026-12-14 (`../refactor_program.md` section 3): D4: remove.**

**Claims not verified**
- That removing `import Mathlib` from `SizeExpr` compiles without other changes. I did not build; builds were prohibited. Only the existence of core deriving handlers was checked. **[A0 probe P-8: `SizeExpr.lean` compiles with `import Lean` alone; downstream DSL modules not rebuilt (B6).]**
- That `route`/`RouteSpec` are used by nothing executable beyond `RouteFragments`' shared helpers. I verified that `route`/`routeCore`/`compile` have no Eval/Semantics/codegen consumer. I did not check whether `Collect.lean` (which imports `RouteFragments`) needs anything route-only.
- The "same `BrMorph` for `exp(X)` and `X`" example is inferred from the op-selection code (`Lowering.lean:464-476`) and `BrOp`'s constructors. It was not executed.
- That Mathlib's `MonoidalRightAction` laws match `DGradedColoredPROP`'s conventions: `α` composes the grading as `Q ⊗ P`, and `D` is used through `Dᵒᵖ`. Adapting may need an opposite or reversed action.

**Not read in detail.** AcsetCodec proof bodies (lines 368–1600, skimmed by outline only, as instructed); `St.lean` proofs (lines 40–360); `BrWiring` bodies; `spikes/BrNF.lean`.
