# a1 findings: explicit empty base case (dispatch a-part-1)

Worktree: /Users/williammacready/code/python/pyncd/.claude/worktrees/explicit-empty-base (base HEAD 5f1d1e25)
Probe file: leanncd/experiments/jax_bridge/EmptyBaseProbe1.lean (untracked). Inputs xInputs: H0=[1], D0=[0], W=[[2,3,4]].
H has axes (j, t=3), D likewise. "ref" = evalScheduled; "plan64" = runPreparedDense. They agreed on every accepted row.

## A. Repro on unmodified main (OBSERVED)
emptyA = body := [] with agg kept; emptyB = body := [], agg := .sum.  prep = prepareEvalPlan verdict, iv = rendersIverson.

| program | spelling | prep | iv | ref H | ref D |
|---|---|---|---|---|---|
| realOverReal | explicit | ACCEPT | T | [1,2,3] | [0,1,3] |
| realOverReal | emptyA | ACCEPT | T | [0,2,3] | [0,0,2] |
| realOverReal | emptyB | ACCEPT | T | [0,2,3] | [0,0,2] |
| maxOverMax | explicit | ACCEPT | T | [1,2,3] | [0,1,2] |
| maxOverMax | emptyA | ACCEPT | T | [-inf,2,3] | [0,-inf,2] |
| maxOverMax | emptyB | ACCEPT | T | [0,2,3] | [0,0,2] |
| maxOverMin | explicit | REFUSE sourceInvariant sortCastUnsupported "D" "H" | F | (ref eval err) | |
| maxOverMin | emptyA | REFUSE same | F | (ref eval err) | |
| maxOverMin | emptyB | ACCEPT | T | [0,2,3] | [0,0,2] |
| maxOverReal | explicit | ACCEPT | T | [1,2,3] | [0,1,2] |
| maxOverReal | emptyA | ACCEPT | T | [0,2,3] | [0,0,2] |
| maxOverReal | emptyB | ACCEPT | T | [0,2,3] | [0,0,2] |
| realOverMax | explicit | REFUSE scan stateReadNotCausal "H" "H" 1 0 0 | F | [1,2,3] | [0,NaN,3] |
| realOverMax | emptyA | REFUSE scan stateReadNotCausal "H" "H" 1 0 0 | F | [-inf,2,3] | [0,NaN,-inf] |
| realOverMax | emptyB | ACCEPT (!!) | T | [0,2,3] | [0,0,2] |

Hypothesis CONFIRMED: an empty-terms base with default `sum` is the only non-neutral voter, flips the state to real
(H slot 0 = 0.0, not -inf), and turns the refused realOverMax / maxOverMin into ACCEPTED programs.
emptyA (annotation kept) is already correct on main: maxOverMax H=[-inf,2,3] (matches the owner's audit), and
realOverMax/maxOverMin refuse exactly like explicit. So the ONLY defect is the default-`sum` annotation case, which is
exactly what a marker elaborated with the default agg hits. (maxOverReal/emptyA: H=[0,2,3] since the state is real.)
Note realOverMax ref evaluator on emptyA gives D=[0,NaN,-inf]: NaN in the reference too (the refusal is justified).

## B. Consumer audit of `SumExpr.terms = []` (read from source + the OBSERVED rows of section A)
(i) handled / (ii) rejected / (iii) vacuous-or-wrong
- Eval/Contract.lean:120-137 (reference assign): `acc := unit0`, `for t in terms` -> (i) handled; value = `unit0` of the stmt's agg algebra
  (observed H slot 0 = -inf under max, 0 under sum). Eval/Scatter.lean:71-78: `val := c.unit0` then fold -> (i) handled (not run by value).
- DSL/Pipeline/ScheduledValidation.lean:207 `checkSortCasts`: inner loop vacuous -> (i). No cast is checked for an empty statement
  (right: it reads nothing). The cast check of OTHER statements still fires (maxOverMin/emptyA still refused sortCastUnsupported "D" "H").
- DSL/Pipeline/MaskPropagation.lean:74 `terms.map propagateTerm` over [] = []; it only rewrites `recur` statements anyway -> (i).
- Eval/Plan/Compile.lean: `checkScanBlockStmt` (:289) loops vacuous -> (i). `compileAssign`-style lowering (:798) over [] gives
  `AssignPlan{terms := #[], algebra := algebraForAgg agg}` -> (i): observed ACCEPT, plan64 == reference on every accepted row.
  `scanPartsOrFail` just destructures `.assign nm slots rhs`; no terms check. Check.lean:281, Block.lean:241, Scan.lean:786,
  Dense.lean:196/247 are plain loops over the terms array: observed to run. Executable.lean:729 (`terms.size == 1` kernel
  fast path) is a guard that is simply false. (iii) none observed on the Lean eval/plan path.
- Semantics/Source/Admission.lean:660-678 and ~885-898 (`admitStatement`): `rhs.body.terms.zipIdx.mapM` over [] -> admits a statement with
  zero terms (i); semantics = empty sum = 0 (Statement.lean:121 `(terms.map ..).sum`). It requires agg = .sum and nonlin = identity
  (`.unsupported .nonSum/.nonIdentity`), which the marker (default agg) satisfies. This tree is the FORMAL-SEMANTICS
  admission, NOT on the production path: `LeanNCD/DSL/Compile` and `Eval/Entry` do not import it; importers are LeanNCD.lean (root),
  LeanNCD/Semantics/**, test/Semantics/*, experiments/indexed_execution/*. Real only: no sort question there.
- DSL/Pipeline/Lowering.lean:197 `emptyStmt` is ALREADY a sentinel of exactly this shape (`.assign "" [] {terms := [], .identity}`,
  used as `getD` default at :343/:452). Unrelated name "" so no interaction, but note the shape is not new in the AST.
- DSL/Pipeline/Structural.lean:480/488/558 axis collection: LHS slots + `terms.flatMap termAxisUIDs` -> empty contributes nothing, LHS axes remain.
- Collect.lean (multi-writer): only `ws.head?`/`isSortNeutral` use; no terms walk. Task D(4) exercises a programmatic top-level empty writer.
- Ast.lean:552 `readsOf` (flatMap over terms) -> []; Ast.lean:587 `isSortNeutral` -> the ONLY semantic gap (section A/D).
- Non-Lean consumers: python TensorDSL.py has its OWN `SumExpr` class (unrelated, python-side DSL); the python files that mention leanncd
  (papers/*, leanncd/scripts/*.py) run Lean/consume emitted JSON, none parses the Lean AST. display/, acset/ do not touch it.
- Repr/ToExpr: `SumExpr`/`RHSExpr` derive `DecidableEq, Repr, Lean.ToExpr`; `[]` is an ordinary value. There is no TLProgram -> source
  pretty-printer in LeanNCD/DSL (rg found none), so nothing to teach `∅`.

## C. Marker syntax prototype (branch proto-empty-base, commit 1 `proto(dsl): ∅ marker syntax + elaboration`)
Change: Syntax.lean `syntax "∅" : tl_rhs` (4th alternative after line 212); Elab.lean `elabTLRHS` arm
`| `(tl_rhs| ∅) => return { body := { terms := [] }, nonlin := .identity }` (default agg = .sum).
`∅` as a token: no collision (it is a core term-level token; a separate syntax category is fine); `tlprog!{ ... H[j, 0] := ∅ ... }`
parses and elaborates. Pins (#guard in EmptyBaseProbe2.lean, pass): marker stmt elaborates to exactly `{ body := ⟨[]⟩, nonlin := .identity }`
for both a scan base and a top-level stmt. Incremental build `JaxExperiment` after the edit: ~1 min (Syntax 4.6s, Elab 14s).
Probe file EmptyBaseProbe2.lean, inputs W=[[2,3,4]], X=[1,2]; H has j=1,t=3. NO restriction code added (measuring what happens today):

| probe | verdict (before the sort-neutrality edit) |
|---|---|
| control: recurrence with NO base | COMPILE ERROR `missingBaseCase "H"` (unchanged) |
| `useReal`: `H[j,0] := ∅; H[j,t+1] := H[j,t] + W[j,t]` | ACCEPT, ref == plan64: H=[0,2,5] |
| `useMax`: same with `maxreduce(H[j,t] + W[j,t])` | COMPILE ERROR `scanStateAlgebraMismatch "H"` (base votes real [default sum, non-neutral] vs recurrence votes max) |
| `useMin`: same with `minreduce` | COMPILE ERROR `scanStateAlgebraMismatch "H"` |
| `H[j,t+1] := ∅` as the recurrence (base `H[j,0] := H0[j]`) | ACCEPT, silently: H=[1,0,0] (zero recurrence) |
| `H[j,0] := ∅; H[j,t+1] := ∅` only | prepare REFUSE `shape` (no read gives j a size; ref evaluator also errors) |
| top-level `Y[i] := ∅` alone (Y read by nothing) | compiles; prepare REFUSE `shape` (Y(i) unsized) |
| top-level `Y[i] := ∅; Z[i] := Y[i] + X[i]` | ACCEPT: Y=[0,0] Z=[1,2] (Y sized from the read) |
| top-level `Y[i] := ∅; Z[i] := maxreduce(Y[i] + X[i])` | ACCEPT: Y=[0,0] Z=[1,2] (Y is a real writer: 0, not -inf) |
| output tensor `Y[j,0] := ∅` with NO Y recurrence, Y not read | REFUSE capability `noAdvancingAxis "Y"` |
| control: `Y[j,0] := W[j,0]` with NO Y recurrence | REFUSE capability `noAdvancingAxis "Y"` (identical: a marker adds no new failure mode) |
| output state `Y[j,0] := ∅; Y[j,t+1] := W[j,t]`, Y not read by H | ACCEPT, ref == plan64: Y=[0,2,3] |

DECISION INPUT on restriction. Without validation the marker is accepted on a recurrence statement (silent zero state, H=[1,0,0]) and
on a top-level non-scan statement (an empty writer; harmless but meaningless, only fails later at `shape` if unsized). The marker's
documented meaning is "this scan STATE starts empty", so the clean rule is: legal only on a statement whose LHS has an `iterAt` slot
(a scan base). `Stmt.iterInfo` / `isBase` in Structural.lean ~1314 already classify those. The two accepted-but-meaningless cases are not
unsound (they are literally the 0_K of the destination sort) but are surprising; recommend the plan add a small structural check
(new `CompileError`) rather than leave it. Not prototyped (outside the two requested commits; ~1 dispatch if wanted).

## D. Sort-neutrality edit (commit 2 `proto(dsl): empty sum is sort-neutral`, 1ef1ac75)
Edit: Ast.lean `Stmt.isSortNeutral`, ONE added arm `| [] => true` before `| [t] =>` in `match r.body.terms with` (other arms untouched).
Probe: EmptyBaseProbe3.lean (marker spelling in tlprog! source). After-edit outputs (ref == plan64 on every ACCEPT row):

Donors, marker base `H[j,0] := ∅` (agg default sum), recurrence copied from the donors. Compare with section A:
| donor | explicit (A) | emptyB on main (A) | marker AFTER edit |
|---|---|---|---|
| realOverReal | ACCEPT [1,2,3] | ACCEPT H=[0,2,3] | ACCEPT H=[0,2,3] D=[0,0,2] |
| maxOverMax | ACCEPT [1,2,3] | ACCEPT H=[0,2,3] (WRONG, real) | ACCEPT H=[-inf,2,3] D=[0,-inf,2] |
| maxOverMin | REFUSE sortCastUnsupported "D" "H" | ACCEPT (WRONG) | REFUSE sortCastUnsupported "D" "H" |
| maxOverReal | ACCEPT | ACCEPT H=[0,2,3] | ACCEPT H=[0,2,3] D=[0,0,2] |
| realOverMax | REFUSE scan stateReadNotCausal "H" "H" 1 0 0 | ACCEPT (WRONG) | REFUSE scan stateReadNotCausal "H" "H" 1 0 0 (ref evaluator: H=[-inf,2,3] D=[0,NaN,-inf]) |
So the edit makes the marker's verdict equal the explicit base's verdict in all five donors, and its value equal emptyA (kept agg) = correct 0_K.

(1) all-neutral state (marker base + copy recurrence `H[j,t+1] := [maxreduce|minreduce](W[j,t])`; W=[2,3,4]):
 sum: H=[0,2,3]; maxreduce: H=[-inf,2,3]; minreduce: H=[+inf,2,3]. All ACCEPT. The annotation on the NEUTRAL recurrence picks the sort
 (writerVotes: all neutral -> vote by non-`sum` annotations), as for any all-neutral state.
(2) non-neutral recurrence `H[j,t+1] := [agg](W[j,t]·H[j,t] + W[j,t])`: sum H=[0,2,9]; maxreduce H=[-inf,2,5]; minreduce H=[+inf,2,3]. All ACCEPT.
 (hand check of the max one: max(2+(-inf), 2)=2, max(3+2,3)=5.) Before the edit these were scanStateAlgebraMismatch (probe2 useMax/useMin: base real vs recurrence tropical).
 Probe2 `H[j,0]:=∅; H[j,t+1]:=maxreduce(H[j,t]+W[j,t])` now ACCEPT H=[-inf,2,3]; minreduce ACCEPT H=[inf,2,2]; real sum unchanged H=[0,2,5].
(3) conflict: marker base + second NON-neutral min base `minreduce(H0[j]+D0[j])` + `maxreduce(H[j,t]+W[j,t])` recurrence:
 REFUSE `scanStateAlgebraMismatch "H"` (same cause as the no-marker control c3ctl, which has min base + max recurrence). Conflict detection is
 preserved: the marker abstains but the two non-neutral voters still disagree.
(4) top-level writer groups, AFTER edit (programmatic and source): `Y[i] := ∅` + `Y[i] := maxreduce(X2[i,j]·B[j])` -> ACCEPT Y=[22,24] (== max-only control);
 with minreduce -> Y=[11,13]; with plain sum -> Y=[50,110]; `∅ + maxreduce(X[i])` -> Y=[1,2]; programmatic empty with agg:=.max or agg:=.min
 (annotation ignored, as for any neutral writer) + max writer -> Y=[22,24] both. BEFORE-edit values for these: see "D-before" below.
 Existing SOURCE programs cannot contain empty terms (`tl_sum_expr` >= 1 `tl_prod_term`, a term >= 1 factor) so none of them can change
 verdict; only programmatic ASTs and the new marker can reach `terms = []`. (Verified by the grammar; and the whole JaxExperiment lib incl.
 ScanIversonRefusalTest still builds, i.e. its #guards hold.)

### Test pin broken by the edit (SURPRISE, real finding)
`lake build +Eval.PropertyOracle.ScanOracle` FAILS after commit 2: test/Eval/PropertyOracle/ScanOracle.lean:265
`(nbStmt [.free nbJ, .iterAt nbT 0] [], false)` pins an empty-terms statement as NOT neutral (both `oracleNeutral` and `isSortNeutral`), and the
guard at :278 `neutralShapes.all ...` therefore fails. Comment at :237-238 says "...or no factor at all is not" (neutral). The plan must:
 - flip :265 to `true` (and update the comment, keep :264 `[[]]` = one term with zero factors, still false),
 - extend the independent oracle `oracleNeutral` (test/Eval/PropertyOracle/Neutral.lean:31-46: `factorCounts == [1] && ...`) to accept `terms = []`
   (e.g. `(factorCounts == [1] || factorCounts == [])`; with `[]` readFactors is also [] so the other conjuncts stay true).
 +DSL.AstTest and +DSL.ParseProgramTest still build. Full `lake build` (Tests lib) NOT run by me: other tests that mention neutrality
 (test/Eval/Plan/ScanCompileTest.lean ~2659, CompileTest.lean ~2746) were not rebuilt; plan must run the full build.
 Also test/Eval/PropertyOracle/ScanOracle.lean:193 builds an empty-terms leaf (`corruptedT1`) on a state leaf: that guard was not reported failing.

### D-before (marker on main + commit 1 only; same probe3, raw: scratchpad/probe3_before.txt; after: probe3_after.txt)
| row | before edit | after edit |
|---|---|---|
| maxOverMaxM H | ACCEPT H=[0,2,3] (silently REAL) | ACCEPT H=[-inf,2,3] |
| maxOverMinM | ACCEPT (should refuse) | REFUSE sortCastUnsupported "D" "H" |
| realOverMaxM | ACCEPT (should refuse; certificate bypassed) | REFUSE stateReadNotCausal "H" "H" 1 0 0 |
| n1Max / n1Min (all-neutral, marker base) | H=[0,2,3] both (annotation LOST: slot 0 is 0, not -inf/+inf) | [-inf,2,3] / [inf,2,3] |
| n2Max / n2Min | REFUSE scanStateAlgebraMismatch "H" | ACCEPT [-inf,2,5] / [inf,2,3] |
| n2Sum, n1Sum, realOverRealM, maxOverRealM | same | same |
| c3 conflict | REFUSE scanStateAlgebraMismatch | REFUSE scanStateAlgebraMismatch (unchanged) |
| top-level `∅` + maxreduce(contraction) (t4max) | REFUSE multiWriterAlgebra "Y" | ACCEPT Y=[22,24] |
| t4min | REFUSE multiWriterAlgebra "Y" | ACCEPT Y=[11,13] |
| t4real / t4ctl / t4neutral | ACCEPT same values | same |
| progEmpty(agg=min) + max writer | REFUSE multiWriterAlgebra | ACCEPT Y=[22,24] |
Note the only top-level verdicts that change are the ones involving an empty-terms writer next to a TROPICAL non-neutral writer: error -> accepted,
value = the tropical result (the empty writer contributes 0_K, the identity of the group's ⊕). Pure-source programs are unaffected.

Existing tests that already pin "empty sum = 0_K of the statement's algebra": test/Eval/ContractTest.lean:265-267 (`emptySumRhs`: max -inf, min +inf, real 0),
and the independent unrolling oracle test/Eval/PropertyOracle/ScanUnroll.lean:781-783 builds its zero leaves as EXACTLY an empty-terms identity stmt with
`agg := localStateAgg` — i.e. the oracle already models "state starts empty" with `terms = []`. Useful for the plan's test strategy and for the
"semantics = 0_K of the state's sort" claim.

## E. Certificate control (guarded causality), explicit vs marker (OBSERVED; explicit from section A, marker from D)
| program | explicit base | marker base (after edit) | same? |
|---|---|---|---|
| realOverReal | ACCEPT, rendersIverson | ACCEPT, rendersIverson; H=[0,2,3] | yes |
| maxOverMax (max reader of max history) | ACCEPT, rendersIverson | ACCEPT, rendersIverson; H=[-inf,2,3] | yes |
| maxOverReal | ACCEPT, rendersIverson | ACCEPT, rendersIverson | yes |
| maxOverMin | REFUSE sourceInvariant sortCastUnsupported "D" "H" | same | yes |
| realOverMax | REFUSE scan stateReadNotCausal "H" "H" 1 0 0 | same exact cause (state 1, stmt 0, term 0 coordinates identical) | yes |
No verdict difference. The marker state's init is the writing algebra's 0_K (`algebraStateInit`): observed H slot 0 = -inf for the max state,
and the real reader of it is refused exactly as with an explicit base. Before commit 2 realOverMax/maxOverMin were ACCEPTED (finding A), so commit 2 is
REQUIRED for the certificate to stay sound with the marker (not a nicety).
Reference-evaluator corroboration: realOverMax (marker) ref gives D=[0,NaN,-inf]: the NaN the guard exists to prevent is real.
Not reached: min-plus history read by a min-plus reader / Boolean state with the marker (no probe written).

## F. Summary

### What must change in production (all prototyped on proto-empty-base)
1. LeanNCD/DSL/Syntax.lean: `syntax "∅" : tl_rhs` (after the 3 existing alternatives, ~line 213).  [commit 709a4d9c]
2. LeanNCD/DSL/Elab.lean `elabTLRHS`: arm `| `(tl_rhs| ∅) => return { body := { terms := [] }, nonlin := .identity }`.  [709a4d9c]
3. LeanNCD/DSL/Ast.lean `Stmt.isSortNeutral`: arm `| [] => true` (+ docstring line ~581-586 should say "or no term at all (the explicit empty marker)").  [1ef1ac75]
4. TESTS the plan must touch (found by +Eval.PropertyOracle.ScanOracle failing): test/Eval/PropertyOracle/ScanOracle.lean:265 (flip false->true, fix comment :237-238)
   and test/Eval/PropertyOracle/Neutral.lean:45 (`oracleNeutral`: `factorCounts == [1]` must also accept `[]`).
5. Not prototyped, recommended: a structural check that `∅` (empty-terms identity stmt) is only legal on a scan-BASE statement (LHS has an `iterAt`
   slot): today it is silently accepted on a recurrence (`H[j,t+1] := ∅` gives H=[1,0,0], a zero recurrence) and at top level (empty writer).
   Needs a new `CompileError` constructor (LeanNCD/Exec/Uid.lean:20 area) + a throw near Structural.lean:1337 or in `classifyScan`. Plan decision.
6. Docs: DSL/AGENTS.md (grammar + neutrality rule), and whatever lists the `tl_rhs` alternatives/spec (papers/ semantics records) — plan's intent-layer task.

### What needed NO change (observed working end to end, ref == plan64)
- `missingBaseCase` still fires for an omitted base (Structural.lean:1337 untouched; control H without base -> COMPILE ERROR missingBaseCase "H").
- Structural classification of the marker as a base (`isBase`, Structural 1314), axis collection, `scanStateStmts` adoption of the state's agg
  (`withAgg ... stateAgg` rewrites the neutral empty stmt), reference evaluator (Contract.lean unit0), plan lowering (`AssignPlan.terms = #[]`),
  checkPlan/causality certificate, JAX `renderScanNode` accepted (rendersIverson true in all accepted rows), `checkSortCasts`, MaskPropagation, Collect.
- Python side, Repr/ToExpr, pretty-printer (none exists), Semantics/Source/Admission (not on the production path; admits zero terms anyway).

### Questions NOT settled (for part 2 or the plan)
- JAX EXECUTION of an empty base (only `renderScanNode` success was checked, not the emitted code's values; how the emitter renders `terms = #[]`
  base block, and f32 init -inf/+inf bits).
- Min-plus history read by min-plus reader and Boolean (predicate) states with the marker; Boolean state: is `∅` = false and is the sort vote right
  (`predicate` destination votes bool regardless; not probed).
- Coupled scans (two states, marker on one), multi-axis scans (`H[a, b, 0, 0] := ∅` / partial iterAt), zero-step scans (`iter t = 1`).
- Marker with a mask-propagation producer state (kv_* fixtures); marker inside `propagateStepMasks` consumers (base statements are never rewritten, believed fine).
- Sizing: an axis only sized by the dropped base read (e.g. `H0` removed) — `H[j,0] := ∅; H[j,t+1] := ∅` alone is a `shape` refusal (unsized j); with a read of W it is fine. Not a defect, but a user can hit it.
- Restriction question (item 5) and what error text; whether a top-level `Y[i] := ∅` should be rejected (today: compiles, `shape` refusal if unsized, ACCEPT if read; with a tropical co-writer commit 2 changes error->accept).
- Full `lake build` (Tests lib) was NOT run; only +DSL.AstTest, +DSL.ParseProgramTest (pass) and +Eval.PropertyOracle.ScanOracle (fails, see item 4). Other neutrality tests
  (test/Eval/Plan/ScanCompileTest.lean ~2659, CompileTest.lean ~2746, test/Semantics/OracleSortRules*.lean, SourceSortedDifferentialTest) not rebuilt.

### Worktree state
Branch proto-empty-base: 709a4d9c (syntax+elab), 1ef1ac75 (neutral). Untracked probes: leanncd/experiments/jax_bridge/EmptyBaseProbe{1,2,3}.lean. Oleans rebuilt for HEAD (JaxExperiment).
