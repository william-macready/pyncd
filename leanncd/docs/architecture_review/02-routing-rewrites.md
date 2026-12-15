# Section 2: scheduling, routing (the categorical presentation) and source rewrites

> **Evidence appendix to [`../lean_architecture_assessment.md`](../lean_architecture_assessment.md).** Reviewed against commit `097db840` (14 Dec 2026); file:line references are valid at that commit only and will drift. Nothing here was built or run; `[verified]` = read in code, `[suspected]` = inference. Produced by an independent reviewer under the shared brief in [`00-method.md`](00-method.md).


Code state: `097db840`. All paths are relative to `leanncd/`. Tags: [verified] means I read the code or measured it; [suspected] means inference.

## 1. Map

| Module | Lines | What matters |
|---|---:|---|
| `DSL/Compile.lean` | 59 | `TLProgram.compile` (a do-chain of 11 phases plus `route`) and `compileToScheduled` (the same 11 phases as a `>=>` chain), plus the `tl!` macro. There is no `DSL.lean` and no `DSL/Pipeline.lean`: this file is the pipeline entry. |
| `Pipeline/Types.lean` | 70 | `ScanStmt = plain | scan name axes base recur isAffine | scanPre`; `ResolvedProgram`, `LoweredProgram`, `ScanProgram`, `ScheduledProgram` (each repeats `decls/stmts/env/extNames`); `LinearProgram` alias (deprecated). |
| `Pipeline/StateScatter.lean` | 265 (77 of them module doc) | `desugarStateScatter : ResolvedProgram → FreshM ResolvedProgram`, `rewriteGroup` (Option-monad, 5 `guard`s), `Stmt.needsStateScratch`, private slot predicates. |
| `Pipeline/MaskPropagation.lean` | 86 | `propagateStepMasks : ScanProgram → ScanProgram` (pure). |
| `Pipeline/Lowering.lean` | 616 | Regression-only `splitStmt/splitScan/splitNonlins` (l.11-92); `schedule` (l.129); routing: `ScanStmt.stepDegAxesMulti`, `slotWeave`, `elaborateReindexings`, `toBrBaseP`, `buildStep`, `routableInOrder`, `routeCore`, `route` (l.594). Four drift-guard theorems (l.114-122, 334). |
| `Pipeline/RouteFragments.lean` | 491 (90 of them module doc) | `routeWrites/Outputs/Reads/InputReads` (copies), `routeName` (proved fresh), `fragmentClass` (the 10-class table), `physicalizeOne`, `physicalizeRaw`, `PhysicalRouteProgram` (private constructor, 10 proof fields), `physicalizeForRoute`. |
| `Pipeline/RouteSpec.lean` | 874 | Track A structural lemmas about `routeCore`/`buildStep`: lengths, per-index `getD`, weave/fixed-axes, reindexing well-formedness, `buildNameToStep_lt`, `buildExtIndex_injective/_lt_card`. No semantic statement. |
| `DSL/Target.lean` | 158 | `StMatP`, `AxisP`, `WeaveSlotP`, `BrOp` (15 tags), `BrBaseP`, `Wire`, `ThreadedComposed`, `wellFormedDom`. |

**Pipeline order** (`Compile.lean:26-38`): `assignUIDs → resolveDecls → reclassifyIterSlots → checkReadRanks → checkDtypes → checkScatterNonlin → desugarStateScatter → lowerArith → finalizeScans → propagateStepMasks → schedule → route`, where `route = desugarMultiWriters → B5 refusal → physicalizeForRoute → routeCore → wellFormedDom`.

**Who consumes what** [verified]:
- `compileToScheduled` produces the LOGICAL `ScheduledProgram`. Every executable path (`validateScheduled`, then `prepareEvalPlan` or `evalScheduled`) starts from it.
- `route`'s `ThreadedComposed` is consumed only by `Bridge/{Realize,AcsetCodec,Agreement}`, by tests, and by the `tl!` macro. No file in `Eval/` or `experiments/jax_bridge/` evaluates it. `ScanEmptyBaseTest.lean:343` says so explicitly.
- **Base usage.** Pipeline imports nothing from `Base/{Br,BrWiring,St,ColoredPROP}`. The only Base import in `DSL/` is `Base.SizeExpr` (`Ast.lean:1`, `Target.lean:2`). The tie to `Br` is made entirely downstream, in `Bridge/Realize.lean` (`realize tc wf : Σ dom cod, BrMorph dom cod`) and `Bridge/Agreement.lean` (`compile_wellFormed`). The Pipeline-to-Base interface therefore consists of `Target.lean`'s presentation types and nothing else.

## 2. What is wrong (or costly)

### F1. Routing is a shape-only skeleton, and the erased information is substantial [verified]
`toBrBaseP` (`Lowering.lean:450-477`) keeps an op tag, the degree axes, the input and output weaves, and one read `StMatP` per input read factor. It erases the following, each with evidence:

1. **Term structure.** `inputReadFactors` (l.324-330) flattens every term's reads into one input list, so `A + B` is routed as a product `.contract`. The multi-writer collector is also routed as `.contract` (AGENTS l.61 acknowledges both).
2. **Non-read factors.** `Factor.read?` (`Ast.lean:544-547`) maps `.unaryFn op nm es` to a plain read, dropping `op`. It maps `.iverson` to `none`, dropping it. So `exp(X)·Y·[s ≤ t]` routes as `X·Y`.
3. **Axiswise masks.** `| .axiswise fn _ => fn.toBrOp` (l.469) discards the mask. The `BrOp` doc comments still say "softmax (with optional mask)" (`Target.lean:59-60,69`), but `BrBaseP` has no field that could hold one.
4. **The normalised axis.** `AxisP`/`WeaveSlotP` have no norm marker, so which axis softmax runs over is lost (`.freeNorm` and `.free` both become `fixed`).
5. **Sorts.** Boolean statements route as `.contract`. A tropical scatter routes as `.scatter`, with no aggregation. Scans route as `.scan`/`.scanAffine`, with neither the state's sort nor its initial value (`∅`). This is also recorded in AGENTS l.107.
6. **Scatter placement.** `Stmt.lhsAxes` uses `axisSpec?`, which is `none` for `.affine` (`Ast.lean:369-374`). So a scatter's output weave omits its placed dimensions and no write `StMatP` exists.
7. **Scan bodies.** One step per scan. Self-reads are filtered out (l.329). Per-step intermediates, base/recur roles and the iteration shift all disappear.
8. **Sizes and element types.** Every axis is `SizeExpr.var name`. External read axes are invented as `X_0, X_1…` (l.460). `explicitSizes` is not used. Element type is erased, which is exactly why `physicalizeForRoute` must `rejectComplexDecls` (`RouteFragments.lean:459`).
9. **Outputs.** `ThreadedComposed` has no codomain list. Which steps are program outputs is implicit.

**Does anything downstream recover this?** Nothing recovers the semantic payload, because nothing downstream evaluates the routed term. The Bridge proofs need the source schedule alongside the term: `wf_typeMatch` (`Agreement.lean:260`) is stated over `sp` and `tc` together, and `compile_wellFormed` is a well-typedness certificate for the wiring, nothing more. Two places recover erased information by decoding strings. `collectorOwner` (`Collect.lean:49`) parses `T#k` back to `T` for diagnostics (`Eval.lean:139`, `Plan/Compile.lean:1588`). Display-only `#const<uid>` axis names exist (`Structural.lean:1155`).

**Why it hurts.** `TLProgram.compile` and `tl!` are the public API, and the Portfolio harness uses them as the acceptance oracle (`test/Eval/Portfolio/Harness.lean:49-53`). Yet `route` accepts and refuses a different set of programs from the executable path:
- It refuses B5 groups that the native backends admit (`routeUnsupportedMultiWriter`, l.598-599).
- It refuses `inconsistentScanAxes`/`emptyScanOutputs`, which are route-only.
- It does NOT run `scanStateAlgebraMismatch`/`sortCastUnsupported` (AGENTS l.58).

So "compiles" is neither necessary nor sufficient for "evaluates". About 2,000 lines serve this skeleton: RouteSpec 874, RouteFragments 491, Lowering's routing half (about 450), and `Bridge/Agreement` 466.

### F2. Two lowerings of `ScheduledProgram` that share one helper [verified]
`route` (to `ThreadedComposed`) and `Eval/Plan/Compile` (to `EvalPlan`) are independent lowerings of the same logical schedule, with no theorem or test relating them. Plan computes its own basis, contraction, nonlinear axis (`resolveNonlinAxis`, with no producer/consumer split) and scan placement rows.

The only shared code is `idxToRow` (`Lowering.lean:255`). That is the sole `Lowering` declaration referenced in `Eval/` (measured by grepping every `def`/`theorem` name). Yet it forces `Eval/Plan/Compile.lean:10` to import all of `Pipeline.Lowering`, which is the cross-layer exception AGENTS l.38 documents. `idxToRow` depends only on `idxDensify`/`idxAffineForm`, which already live in `Ast.lean:59,69`.

So there is no hidden *second semantic* lowering. There is a second, *shape-only* one, which looks like the compiler back end but is not on any execution path.

### F3. Accessor duplication justified by an import cycle that a file move would remove [verified]
- **The copies.** `ScanStmt.writes/outputs/reads` live in `ScheduledValidation.lean:7-23`. `RouteFragments.lean:108-135` re-implements them as `routeWrites/routeOutputs/routeReads/routeInputReads`. `Lowering.lean:114-122,334` pins the two sets together with 4 drift theorems plus a doc block (l.101-112).
- **The justification.** "`RouteFragments` imports only `Pipeline/Types`" (`RouteFragments.lean:15-17`, AGENTS l.34).
- **The false necessity.** The originals depend only on `Stmt.lhsName` (`Ast.lean:331`) and `Stmt.readNames` (`Structural.lean:720`, a one-liner `readFactors.map (·.1)`). Both can sit in `Ast`/`Types`. Declaring the four accessors in `Types.lean` deletes the copies, the theorems and the doc block.
- **More near-copies.** `MaskPropagation.scanStmtWriters` (l.32) is a fifth copy, without `eraseDups`, so it counts a base and a recur writer twice (intended, but undocumented as a difference). `ScanStmt.stepStmts` (`Lowering.lean:314`) is the `base ++ recur` view. That concatenation is spelled inline 24 times across 9 files (`Lowering` 2, `MaskPropagation` 2, `RouteFragments` 1, `ScheduledValidation` 3, `Structural` 4, `Ast` 1, `Eval/Eval` 3, `Eval/Plan/Compile` 5, `Eval/Scan` 3).
- **Positional matches.** `ScanStmt.scan` is a 5-ary positional constructor with 74 positional matches repo-wide, tests included.

### F4. `PhysicalRouteProgram` carries 10 proof fields that nobody reads, built from runtime re-checks [verified]
- **Zero readers.** `RouteFragments.lean:432-448` has `sourceInventory`, `exactPhysicalization`, four `*Preserved` fields, `fragmentCount`, `layoutChecked`, `exitsChecked` and `freshNames`. Grep finds 0 uses of any of them outside the file. `Agreement.lean`'s header says so explicitly: "no fragment evidence … is threaded into `wf_typeMatch`, `wf_singleOutput`, or `wf_topo`". Only tests read `.fragments` and `.sourceNames`.
- **Runtime checks of proved facts.** Three of the fields are established by *runtime* Bool checks with `shapeMismatch` throws (l.465-489). Those throws are unreachable if the checks are theorems. Freshness already has its proof pieces (`routeName_not_mem`, `routeName_injective`, l.176-188) but is re-checked at runtime by `routeNamesFresh`.
- **Assessment.** This is "proof-carrying" in form only.

### F5. The phase list is written six times, and three copies have drifted [verified]
- **Production copies.** `compile` (do-chain) and `compileToScheduled` (Kleisli chain) list the same 11 phases twice (`Compile.lean:26-49`). The docstring asserts `compile = compileToScheduled >>= route`, but the code does not define it that way.
- **Test copies.** `test/DSL/Pipeline/StructuralTest.lean:373`, `RouteWeaveTest.lean:43` and `MaskPropagationTest.lean:19` each hand-copy the prefix "up to `finalizeScans`", and all three **omit `desugarStateScatter`**. `StateScatterTest.lean:29` includes it.
- **Consequence.** Tests that claim to exercise "the pipeline before scheduling" silently diverge from production on any program with two recurrence writers to one state.
- **Monad mismatch.** Of the 12 production phases, only `assignUIDs` and `lowerArith` (via `lowerConstSlots`) mint UIDs. `desugarStateScatter`, `schedule`, `route` and the three `check*` validators are `FreshM` without using it. The validators return their input unchanged (for example `checkScatterNonlin … return rp`), so they are validations typed as transformations.

### F6. `desugarStateScatter` runs at the wrong IR level, and a marker side-channel plus two guards compensate [verified]
- **The marker.** The rewrite runs on `ResolvedProgram`, before scan membership exists as structure (`finalizeScans` creates it). A scratch whose RHS reads nothing scan-dependent would be hoisted out of the scan. So the rewrite emits a *marker*, `scanSeeds`:
  - it is a field on `ResolvedProgram` (`Types.lean:33`) and `LoweredProgram` (`Types.lean:40`);
  - `lowerArith` copies it (`Structural.lean:1180`);
  - it is an extra parameter to `scanDependence` (`Structural.lean:1231`), consumed by `finalizeScans` (l.1282);
  - the rewrite computes `scanDependence` a second time itself (`StateScatter.lean:222`) to decide `joinsScan`.
- **The look-ahead guard.** It exists because `finalizeScans` checks causality only on recurrences, and the rewritten writer becomes a per-step intermediate (`StateScatter.lean:196-198`).
- **The contradiction.** The module doc says the output is "the pair a user could have written by hand" (l.11). The marker is precisely the part a user *cannot* write, which shows the rewrite targets the wrong level. `MaskPropagation`, by contrast, runs on `ScanProgram` and needs no marker.
- **History.** The guards accreted as review follow-ups: 16 commits to this file between 2026-12-10 and 12-14 (`git log`). They include "cross-scan marker, look-ahead causality" and "source-free guard".

### F7. The rewrites' refusal channel is "leave as written and let a later phase or backend fail" [verified]
> **A0 outcome (P-5, 2026-12-14):** the two net-coefficient normalisers (`idxDensify`, `SizeSolve.normalizeCoeffs`) were compared on 18,124 index expressions and agree on coefficients, bias and classification; only axis list order differs (first-seen vs sorted by uid, 6,160 cases). See `../lean_architecture_assessment.md` (section 9, "A0 results") and `12-a0-probe-report-frontend.md`.

- **How the refusal works.** `rewriteGroup` returns `none` on any failed `guard`, and the caller does `| none => pure ()` (l.257). Correctness of that `none` depends on *backend* refusals. The source-free guard (l.193-195) exists so that "both [backends] keep `duplicateStateResult`". The rewrite therefore encodes knowledge of what `Eval/Scan.lean` and `Eval/Plan/Compile.lean` refuse.
- **The same predicate in three places:**
  - `StateScatter.hasSourceFreeSlot` (l.104), via `placementUids` and `idxDensify`;
  - `Eval/Scan.lean:225 affineWithoutSource`, via `SizeSolve.normalizeCoeffs`;
  - inline in `Eval/Plan/Compile.lean:1072`, via `scanOutputUids`.
- **Placement UIDs: two definitions.** `StateScatter.placementUids` (l.86), whose doc says "The plan's `scanPlacementUids` computes the same list", and `Plan/Compile.lean:516`. They normalise net coefficients with *different* functions (`idxDensify` and `SizeSolve.normalizeCoeffs`) [suspected divergence on edge cases, not tested].
- **Ad-hoc slot classifiers.** There are 31 LHSSlot classifier/projection `def`s across 10 files, for example `isIterNext` (StateScatter:132), `slotsCarryIterSlot` (RouteFragments:227), `LHSSlot.isScanSlot` (Structural:1133) and `freeSlotIdx?` (MaskPropagation:38, which overlaps `LHSSlot.toReadIdx`).

### F8. Phases communicate through cached fields, string conventions and repeated analysis [verified]
- **Cached and distrusted.** `ScheduledProgram.env` and `.explicitSizes` are computed by `schedule` (l.140). `validateScheduled` rebuilds `env` from `decls` and re-derives sizes (`Eval.lean:96`, `Signature.lean:88`: "a cached `sched.env` is a pipeline product, not the schedule's authority"). Production reads `checked.explicitSizes`, never `sched.explicitSizes`. Only the test oracle (`ScanOracle.lean:110,147,166`) and the unused `explicitSizesPreserved` read the cached field.
- **Topology, three times.** There are two predicates: `eligible`-based `topoSort`/`isTopoOrdered` (all-writers readiness, `ScheduledValidation.lean:44-72`) and `routableInOrder` (last-writer `nameToStep`, `Lowering.lean:517`). They run in `schedule` (twice: sort plus recheck), in `validateScheduled`, and in `routeCore`. Their differences take 11 lines of `route`'s docstring (l.555-565) to explain.
- **Re-analysis.** `scanDependence` runs twice (F6). `writerGroups` runs inside `desugarMultiWriters` and again in `route` (l.598). `buildDeclEnv`, read ranks and dtypes are checked in Structural and again in `validateScheduled`.
- **Four private-name schemes:**
  - `%nl{uid}` (regression-only `splitStmt`);
  - `####…` (`routeName`, proved fresh);
  - `T#k` (`collectorName`; freshness by convention, decoded by `collectorOwner`);
  - `<state>__scatter[n]` plus `_`-suffixing (`freshName`, fuel-bounded, unproved).

  Only one has a proof. Scratch names have no owner map, so a diagnostic raised on a scratch probably names `Z__scatter` rather than `Z` [suspected, not tested].

> **A0 outcome (P-6, 2026-12-14):** confirmed in the front end, the plan and the reference: diagnostics name `Z__scatter` / `G__scatter`. Existing `#guard`s pin those strings (`StateScatterTest.lean:536-537`, `ScatterSurfaceTest.lean:303-306`), so renaming is a behaviour change. See `../lean_architecture_assessment.md` (section 9, "A0 results") and `11-a0-probe-report-scan.md`.

- **Phase-order invariants live in comments.** Examples: "`.freeNorm` degradation is safe only by phase order" (AGENTS l.98, 116); `hasSourceFreeSlot` excludes `.constant` because it runs before `lowerConstSlots`.

### F9. Dead or regression-only code in production modules [verified]
- `splitStmt/splitScan/splitNonlins` (`Lowering.lean:11-92`, about 80 lines) and the `LinearProgram` alias have 0 production callers. They are used by `LoweringTest` (which tests the dead code itself) and by the "old leg" of `RouteWeaveTest`, for a migration that has long since landed.
- `readPosAxis` (`Lowering.lean:242`) has 0 uses.
- `elaborateAffineReindexings` (l.529) is used only by `RouteSpec.routeCore_reindexings_eq`. Its doc says "`route` is unchanged for now (consuming it is M4)" (l.373), but `toBrBaseP` already consumes `sc.elaborateReindexings` (l.463).

### F10. The RouteFragments and Ast docs are mostly a bug-hunt history [verified]
`RouteFragments.lean:51-94` (the "third door", the "fourth door, found 2026-08-27") and `Ast.lean:389-393` ("⚠️ Fixed 2026-08-27") tell the history of how each guard was found. A newcomer needs the 10-class table and the one-direction caveat of `physicalizeOne_length_eq_fragmentWidth`, which are already stated in AGENTS l.78-96.

## 3. Category-theoretic and functional restructuring

**What routing really is.**
- **Source.** `ScheduledProgram` is a nominal, topologically ordered *let-program*: each statement binds a name, reads names, and a name may be read many times or never.
- **Target.** `ThreadedComposed` is the *locally nameless* presentation of the same DAG. `Wire.internal j slot` is a de Bruijn-style positional reference, and fan-out is implicit, because the same `Wire` can appear in several `routing[i]`.
- **`route` itself** is therefore (a) the standard nominal-to-positional translation, composed with (b) a forgetful map `U` that replaces each statement by a *shape generator* (`BrBaseP`: op tag plus weaves plus read reindexings).
- **Where the category is.** The categorical object is only reached after `realize`: `realize ∘ route : Programs ⇀ Br`. `ThreadedComposed` has no composition operator, and its codomain is implicit, so `route` is not literally a functor at this layer. Because a wire can be consumed several times, the target must be at least gs-monoidal (copy/discard), not a bare SMC. Whether `Base/Br` interprets reuse that way is a question for the Base reviewer.
- **Honest conclusion.** `route` is a forgetful projection to a *shape* category, and `compile_wellFormed` is its typing certificate. Any framing that calls it "the compiled program" overclaims (F1).

**Laws that could be tested as properties** (cheap, corpus-driven):
- **L1, α-invariance.** Bijectively renaming non-external tensor names (avoiding the private schemes) leaves `compile p` unchanged. Renaming externals in a way that preserves first-seen order also leaves it unchanged.
- **L2, erasure factorisation.** `route sp = route (U₀ sp)`, where `U₀` drops masks, Iverson factors, unary op names, term grouping and sort annotations. This pins exactly what F1 says is erased. If someone later adds a payload, the law breaks visibly, which is what we want. The alternative is a silent half-semantic skeleton.
- **L3, interchange.** For two topological orders of the same dataflow DAG, the routed terms are equal up to a step permutation. This needs a canonical-DAG comparison, medium cost.
- **L4, the identity `compile = compileToScheduled >=> route`.** Make it definitional (P1-a).
- **L5, rewrite laws.** `desugarStateScatter` and `propagateStepMasks` are idempotent. Both are the identity on programs outside their precondition. Both preserve reference semantics (`eval (rw p) = eval p`), which can be checked with the existing `PropertyOracle` generator. Today each is pinned only by fixtures.

**`ScanStmt` as a functor in `Stmt`.** Read `ScanStmt` as `F Stmt`, where `F α = plain α | scan meta (List α) (List α) | scanPre …`. That gives `ScanStmt.stmts` (= `stepStmts`), `ScanStmt.mapStmts`/`traverseStmts`, and `foldMap`-derived `writes/reads`.
- **What it deletes:** the 24 inline `base ++ recur` sites, `scanStmtWriters`, and the hand-written recursion in `propagateStepMasks` (l.82-84) and `splitScan`.
- **What it adds:** a named record for the scan payload (`{ name, axes, base, recur, isAffine }`), which turns the 74 positional matches into field access.
- **Verdict:** this pays for itself.

**Rewrites as one pattern?** Both rewrites are "partial local rewrite, lifted to total by the identity" (a strategy-combinator `try`). Their foci differ: a *state-writer group* versus a *product term*. A generic `Rewrite`/strategy framework over two instances would add more than it deletes. **Not worth it.**

What *is* worth it is a shared contract, stated in each module and checked by the L5 laws:
- a named Bool precondition (`StateScatter.applies`, `MaskPropagation.matches`);
- the identity off that precondition;
- idempotence.

The real unifying move is placement: **rewrites about scan structure run on `ScanProgram`, where scan membership is a constructor**. `MaskPropagation` already does. `StateScatter` should too, which removes the marker side-channel (F6).

**"Parse, don't validate".** `CheckedScheduledProgram` (`ScheduledValidation.lean:223`, `private mk`) is the right refinement type, but `route` consumes the unrefined `ScheduledProgram`. That is why `physicalizeForRoute` re-checks complex declarations, nonlinear scatter (two doors) and iteration slots on plain nodes. Having `route` consume the checked type would turn those runtime guards into impossibilities. However, AGENTS documents hand-built schedules handed to `route` as a deliberately supported surface (RouteWeaveTest fixtures 13-16), so this is a policy decision for the owner (Q2), not a free win.

**Where categorical framing does NOT pay:**
- encoding `ThreadedComposed` as a dependent free-PROP term (the dependency was deliberately dropped, per `Target.lean:89-92`, and `Bridge` re-establishes it);
- a monad-transformer stack for the phases (the useful fix is to drop `FreshM` where unused, not to add structure);
- a generic optic over `LHSSlot` (a single normal-form *view* function suffices, P2-c).

## 4. Concrete improvements

### P1
**P1-a. One phase list.** [S, low risk]
- Define named prefixes in `Compile.lean`: `toResolved` (through `desugarStateScatter`), `toScan` (through `propagateStepMasks`) and `compileToScheduled`. Set `compile := compileToScheduled >=> route`.
- Replace the four test copies with these prefixes. This fixes the three that omit `desugarStateScatter` (F5).
- `Agreement.compile_eq_physical_route`'s first conjunct becomes definitional. Its proof may need a re-unfold; I have not verified this.
- **Accept when:** `rg -c "checkScatterNonlin >=>"` returns 1 (in `Compile.lean`); no test spells the chain; `lake build` is green and all Pipeline tests pass unchanged.

**P1-b. Accessors in `Types.lean`.** [S, low]
- Move `Stmt.readNames` to `Ast` and `ScanStmt.writes/outputs/reads/stmts`, plus the name projection of `inputReadFactors`, to `Types.lean`.
- Delete `routeWrites/routeOutputs/routeReads/routeInputReads`, the four `*_eq` theorems, the drift-guard doc block and `scanStmtWriters`. `MaskPropagation`'s writer count must keep its multiplicity (use `stmts.map lhsName`).
- **Accept when:** there are 0 `def route(Writes|Outputs|Reads|InputReads)`; 0 drift theorems; RouteSpec and Agreement build unchanged. The ~20 RouteSpec proofs are stated over `sc.outputs`/`sc.inputReadFactors`, whose names do not change.

**P1-c. `idxToRow` into `Ast.lean`.** [S, low]
- Put it next to `idxDensify`, together with `idxToRow_fst_length`.
- Drop `import LeanNCD.DSL.Pipeline.Lowering` from `Eval/Plan/Compile.lean`, and remove the AGENTS l.38 exception.
- **Accept when:** `Eval/` has 0 imports of `Pipeline.Lowering`.

### P2
**P2-a. Move `desugarStateScatter` after `finalizeScans`.** [M, medium risk]
- Operate on a `.scan` node's `recur` list, where the group is just `recur.filter (·.lhsName == nm)`.
- Emit the scratch as `.scatter` directly, using `lowerConstSlots` (finalizeScans is already `FreshM`).
- This deletes `scanSeeds` (2 fields plus plumbing at 3 sites), `scanDependence`'s `seeds` parameter, `joinsScan` and the second `scanDependence` call, the look-ahead guard (causality is already checked on the unrewritten recurrence), and about 12 lines of module doc and AGENTS l.106's marker paragraph.
- **Behaviour change to decide first (Q3):** the cross-scan scratch (`Z[2p+k, t+1] := S[p,2]·U[p,t]`), currently refused as spanning two components, would probably become accepted.
- **Accept when:** `rg scanSeeds` returns 0; the record's state-scatter fixtures (`StateScatterTest`, `CtcExampleTest`, `ScatterSurfaceTest`, the JAX views) produce byte-identical plans.

**P2-b. Make `PhysicalRouteProgram` honest.** [S-M, low]
- Either prove `fragmentLayoutOk`, `fragmentExitsOk` and `routeNamesFresh` about `physicalizeRaw` and remove the three runtime throws (l.481-489), or delete the 10 unread proof fields and keep `fragments`/`sourceNames` as plain data for tests.
- Keep `private mk`.
- **Accept when:** 0 unreachable `shapeMismatch` throws in `physicalizeForRoute`; every remaining proof field has at least one reader, or there are no proof fields.

**P2-c. One LHS-slot normal form.** [M, low-medium; crosses into the Eval owner's files]
- Add `LHSSlot.view : LHSSlot → SlotView` (`free u (norm : Bool) | iter u (at n | next) | row bias (nonzero coeffs) | const n`) in `Ast.lean`, with *one* net-coefficient normaliser.
- Derive from it `placementUids`, `hasRepeatedAxis`, `hasSourceFreeSlot`/`affineWithoutSource`, `slotsCarryIterSlot`, `isIterNext` and `isScanSlot`.
- **Accept when:** 3 copies of the source-free predicate become 1; 2 placement-UID functions become 1; a unit test pins `idxDensify`-based and `normalizeCoeffs`-based normalisation as equal on the slot grammar before one of them is deleted.

**P2-d. Move regression-only code out of production.** [S, low]
- Move `splitStmt/splitScan/splitNonlins` and `LinearProgram` into `test/DSL/Pipeline/` (or delete them together with the `RouteWeaveTest` old leg and the `LoweringTest` split cases, if the owner agrees the migration is closed).
- Delete `readPosAxis`.
- **Accept when:** 0 regression-only defs remain in `LeanNCD/DSL/Pipeline/Lowering.lean`.

**P2-e. Validators as validators.** [S, low]
- Give `checkReadRanks/checkDtypes/checkScatterNonlin` the type `ResolvedProgram → Except CompileError Unit`, lifted once in the chain.
- Make `desugarStateScatter`, `schedule` and `route` non-`FreshM` (or `Except`) where they mint nothing.
- **Accept when:** the `FreshM` phases are exactly the minting ones (assignUIDs, lowerArith, finalizeScans if P2-a lands).

**P2-f. Property laws L1, L2 and L5.** [S-M, none]
- Add them over the existing compile corpus and the `PropertyOracle` generator.
- **Accept when:** each law has a test that fails under a seeded mutant: L2 fails if `toBrBaseP` starts reading the mask; L5 fails if `rewriteGroup` stops being idempotent.

### P3
**P3-a. Decide the role of `route` (Q1/Q2).**
- **Option A [M]:** make `compile` run `validateScheduled` before `route`, and route the `CheckedScheduledProgram`. Then "compiles" implies "validates", and the defensive class-6, iteration-slot and complex guards become unreachable by type. This contradicts the hand-built-schedule surface.
- **Option B [L]:** give `BrBaseP` the erased payloads (mask, aggregation/sort, write `StMatP`, term structure). Only worth it if the routed term is to become evaluable or exported to diagrams faithfully.
- Without a decision, at minimum document that `ThreadedComposed` is a shape skeleton (P1-level doc fix), and stop using `assertCompileError` as an acceptance oracle for semantic refusals.

**P3-b. Nonlinear split directly in `routeCore`.** Emit two `BrBaseP` positionally, which needs no names, and delete `routeName`, inventory and fragments (about 250 lines). Not recommended now: it breaks `routeCore_steps_length` and the 1:1 `mapM` structure that RouteSpec and Agreement rest on, and the §2.4 design chose name-based physicalisation precisely to leave those proofs untouched.

**P3-c. One owner map for private names.** Replace `collectorOwner`'s string parsing with an explicit `privateOwner : HashMap String String` produced by collection and by the state-scatter rewrite, so scratch diagnostics name the user's tensor.

### Leave alone (load-bearing despite looks)
- `routeCore` as a 1:1 `mapM buildStep`, and the RouteSpec lemmas: `Bridge/Agreement` depends on the per-index form.
- `outputAxesConsistent`/`inconsistentScanAxes`: what makes `slotWeave`'s canonical order sound, and it feeds `wf_typeMatch`.
- `fragmentClass` with no catch-all, plus `physicalizeOne_length_eq_fragmentWidth` and fixtures 13-16: a deliberate two-sided mutation guard (one side by proof, one by fixture).
- `routeName`'s `####` scheme: the only proved-fresh scheme. Keep it, and if anything copy its idea.
- `private mk` on `PhysicalRouteProgram` and `CheckedScheduledProgram`: keep the smart constructor even if the fields shrink.
- `MaskPropagation`'s narrowness (single writer, identical index tuple, no unary on state, identity-sum consumer): the value-neutrality argument needs every condition. Do not generalise it.
- `rewriteGroup`'s whole-or-nothing rule and the commit in the state's sort via the shared `writerSort?`: this is real semantics and already reuses the Collect vote.
- `schedule`'s `isTopoOrdered` recheck: `topoSort` silently falls back to source order.
- `rejectComplexDecls` in `physicalizeForRoute`: needed while hand-built schedules reach `route`.

## 5. Docs drift

| Where | Statement | Truth / action |
|---|---|---|
| `DSL/AGENTS.md` l.4, `Compile.lean:10,19` | "8-phase compile pipeline", "the eight §12.4 pipeline phases" | There are 12 phases. **Update.** |
| AGENTS l.29 vs `Lowering.lean:2,94,149` vs AGENTS l.65 | AGENTS: schedule = Phase 6, route = 7-8. Lowering: schedule = Phase 7, route = Phase 8, "former Phase 6 splitNonlins" | Inconsistent numbering, and StateScatter/MaskPropagation are unnumbered. **Drop the phase numbers** and use names. |
| AGENTS l.65 (Pipeline Order) | Lists every phase but omits `propagateStepMasks` | **Update** (l.27 documents it, l.65 does not). Its `desugarStateScatter` summary also omits the source-free, look-ahead, rank and iteration-slot guards that l.106 lists. Keep one description. |
| AGENTS l.34 (Import structure) | "`Compile` imports `Structural`, `Lowering`, `Elab`"; cycle "forces" duplicates | Compile also imports `MaskPropagation` and `StateScatter`, and `ScheduledValidation` imports `Collect`, which imports `RouteFragments`. The duplication is not forced (F3). **Update.** |
| AGENTS l.38 | Plan/Compile imports Lowering for `idxToRow` | True today; remove after P1-c. |
| `Target.lean:59,60,69` | "softmax (with optional mask)" | No mask is carried (F1.3). **Fix the comment**, and state in `BrBaseP`'s doc that the term is shape-only. |
| `Lowering.lean:159-166` | "For each step's representative stmt … degree = (LHS ++ contracted)"; "sizes aren't load-bearing in E2a" | The degree is `stepDegAxesMulti` over all step statements; `repStmt` only picks the op. The milestone text is historical. **Update.** |
| `Lowering.lean:369-373` | "`route` is unchanged for now (consuming it is M4)" | `toBrBaseP` consumes `elaborateReindexings` (l.463). **Delete the sentence.** |
| `RouteFragments.lean:51-94`, `Ast.lean:389-393` | Door-by-door bug history, dated | **Archive** to the record or the paper and keep the 10-class table reference. |
| `StateScatter.lean:11` | "the pair a user could have written by hand" | False for the marked (externally driven) case. **Qualify it**, or make it true via P2-a. |
| `Types.lean:48-59` | `LinearProgram` "retained only so … splitNonlins callers keep reading naturally" | Used only by `LoweringTest`. **Delete it** with P2-d. |
| AGENTS l.29 | "`splitNonlins`/`splitStmt` survive only as a regression comparator" | They are also tested directly (`LoweringTest` AGG/FREENORM). **Update or delete** with P2-d. |

## 6. Open questions and unverified claims

**Questions for the owner**
- **Q1.** Is `ThreadedComposed` still a product goal (for example faithful diagram/acset export to pyncd/tsncd), or only a well-typedness certificate for the categorical story? The answer decides P3-a A versus B, and whether P2-f's L2 law should pin erasure or a future payload. **Decided 2026-12-14 (`../refactor_program.md` section 3): D1: historical, a well-typedness certificate; quarantine. A0 probe P-7 also confirmed `route` drops the sum/product and unary/bare distinctions.**
- **Q2.** Should `tl!`/`compile` accept exactly what `validateScheduled` accepts? Today the two diverge both ways (B5 groups, the sort-cast rules), and Portfolio's `assertCompileError` uses `compile` as its oracle. Is the hand-built-`ScheduledProgram`-to-`route` surface still wanted?
- **Q3.** With P2-a, the cross-scan scratch (`… := S[p,2]·U[p,t]`) probably becomes accepted, where today it is refused loudly. Is that a desired widening, or should it stay an explicit refusal? **Still open (D12, Stage E).**
- **Q4.** Should the pipeline itself raise `duplicateStateResult` for a group it leaves whole, instead of relying on both backends to refuse it? That would remove the rewrite's dependence on backend refusal rules (F7).

**Claims I could not verify**
- That `idxDensify`-based and `SizeSolve.normalizeCoeffs`-based net coefficients agree on every surface slot (F7). **[A0 probe P-5: they agree on all 18,124 expressions tried; only axis list order differs.]**
- That diagnostics on a state-scatter scratch name `Z__scatter` (F8). **[A0 probe P-6: confirmed in the front end, the plan and the reference; the strings are pinned by existing tests.]**
- That `Agreement.compile_eq_physical_route` survives P1-a without proof edits.
- That `Base/Br` interprets wire fan-out soundly (gs-monoidal). This belongs to the Base reviewer.

**Not read:**
- RouteSpec proof bodies (outline only);
- `Collect.lean` and `Structural.lean` outside l.1140-1300 (owned by the other reviewer);
- `Bridge/Realize.lean`, `Bridge/AcsetCodec.lean`;
- `Base/{Br,BrWiring,St,ColoredPROP}.lean`: the Pipeline does not import them, so this section has no direct interface with them.
