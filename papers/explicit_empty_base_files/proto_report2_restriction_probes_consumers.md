# a2 findings (dispatch a-part-2)

## A. Restriction in the elaborator (commit 3 b7e63abb `proto(dsl): marker only on scan base statements`)
Edit: Elab.lean `elabTLStmt` (do-block): after elaborating LHS and RHS, `if r.body.terms.isEmpty && !lhs.any (.iterAt ..)` then
`throwErrorAt rhs "`∅` is only allowed on a scan base statement (an LHS with a numeric slot, e.g. `H[j, 0] := ∅`)"`. No new CompileError.
Used `terms.isEmpty` (the marker is the only syntax that yields empty terms).
Pin style: parse errors cannot be pinned (RejectTest.lean comment) BUT this is an ELAB error (throwErrorAt in term elab), so
`/-- error: ... -/ #guard_msgs (error) in private def x : TLProgram := tlprog!{...}` works (OBSERVED, test/DSL/EmptyMarkerTest.lean,
new file, added to lakefile Tests glob after DSL.IterDeclTest; `lake-build +DSL.EmptyMarkerTest` green, 11s).
Pins: (i) `Y[i] := ∅` REJECTED w/ message; (ii) `H[j, t +1] := ∅` REJECTED w/ message.
(iii) ACCEPTED neighbours (all with #guard on stmts): `H[j, 0] := ∅` (numeric slot last, + marker RHS checked == empty-terms identity);
`K[0, k] := ∅` (numeric slot first); `H[0] := ∅` (only slot); two-iter `S[0, c, j] := ∅` (numeric slot plus a free iter-axis slot c).
Bypass: a programmatic AST (empty terms, no iterAt) still bypasses: the check lives only in elabTLStmt (yes; probe helper `emptyBase`/`progEmpty`
in EmptyBaseProbe2/3 builds such statements and they compile). Also `H[j, t+1] := ∅` in a HAND-built AST remains an accepted zero recurrence.

## B. Oracle pins (commit 4 `proto(test): oracle pins follow empty-sum neutrality`)
Edits: ScanOracle.lean:265 `(nbStmt [..] [], false)` -> `true`; comment ~237 now "a term with no factor is not (but NO term at all, the `∅` marker, is neutral)".
Neutral.lean `oracleNeutral`: `factorCounts == [1] && readFactors.length == 1 && ...` -> `(factorCounts == [] || (factorCounts == [1] && readFactors.length == 1)) && nonlin identity && contracted.isEmpty && !collidingSlot`
(nonlin stays required, matching isSortNeutral which checks identity before the term match) + docstring words.
Result with arm present: `+Eval.PropertyOracle.ScanOracle` green.
MUTATION: removed `| [] => true` from Ast.lean isSortNeutral, built +Eval.PropertyOracle.ScanOracle (rebuilds the whole DSL chain, ~3 min): FAILS verbatim
  `error: test/Eval/PropertyOracle/ScanOracle.lean:278:0: Expression neutralShapes.all fun x => match x with | (s, expected) => oracleNeutral s == expected && s.isSortNeutral == expected did not evaluate to `true``
Restored (git diff of Ast.lean vs HEAD is empty). NOT done: Ast.lean docstring (`Stmt.isSortNeutral` ~581) still doesn't mention "no term at all" -- editing it
forces a rebuild of everything downstream (Ast is the root), so left for the plan's source commit.

## C. Full build (default targets LeanNCD + Tests) at HEAD = commits 1-4 (+ restored Ast arm)
`lake-build.sh <leanncd>` no target, 8846 jobs, ELAPSED 1198 s (~20 min; everything downstream of Ast/Elab rebuilt).
Result: "Build completed successfully (8846 jobs)", exit 0. NO failures beyond the two ScanOracle/Neutral pins already repaired in commit 4.
So the only pins encoding "empty terms is not neutral" are ScanOracle.lean:265 and (indirectly via oracleNeutral) its own agreement guards at :231/:278;
test/Semantics/OracleSortRules(.lean/Test) use oracleNeutral too (now accepts []) and all stay green. Not covered by default targets: JaxExperiment lib (built separately).

## D. Probes (EmptyBaseProbe4.lean; raw: probe4_out.txt). "explicit" = base written with the identity of the sort (sum: Z0=[0]; max: maxreduce(N0=-inf); min: H0=+inf; Boolean: all-false predicate Z0). prep = prepareEvalPlan verdict; ref/plan64 agree in EVERY row.
| # | probe | marker == explicit? | verdict / values |
|1| min-plus history (marker H base, minreduce recurrence), min reader | SAME | ACCEPT both; H=[inf,2,3] D=[0,inf,2]; iv=false for BOTH (min-plus not in JAX render profile; not a marker effect) |
|2a| Boolean `Reach[i,j,0] := ∅`, donor recurrence, Edge chain | SAME | ACCEPT, plan64==ref, Reach all 0 (false), Closed all 0; iv=false (no Iverson factor) |
|2b| Boolean, seeded recurrence `[i = j] + Reach[i,k,h]·Edge[k,j]` | SAME | ACCEPT, iv=TRUE, Reach/Closed identical to the false-predicate explicit base |
|3a| coupled sum, marker H / explicit G(H0=1) | SAME (vs explicit Z0 for H) | ACCEPT H=[0,2,5] G=[1,1,3] |
|3a2| coupled sum, explicit H (H0=1) / marker G | = hand calc | ACCEPT H=[1,3,6] G=[0,1,4] |
|3b| coupled sum, both markers | SAME | ACCEPT H=[0,2,5] G=[0,0,2] |
|3c/3d/3e| coupled max, marker on H / G / both | SAME x3 | ACCEPT H=[-inf,2,3] G=[-inf,-inf,2] |
|4a| two iter axes (r,c=3), `G[r,0] := ∅`, sum | SAME | ACCEPT G all 0 |
|4b| same, maxreduce | SAME | ACCEPT G all -inf |
|4c| two bases G[r,0] explicit + G[0,c] marker | not expressible usefully | BOTH marker and explicit REFUSE scan baseWritesOverlap "G" "G" 0 1 (the two bases overlap at (0,0)); not a marker effect |
|5a/5b| iter 1 / iter 2, sum | SAME | ACCEPT H=[0] / [0,2] |
|5c/5d| iter 1 / iter 2, max | SAME | ACCEPT H=[-inf] / [-inf,2] |
|6a| output Y base `Y[j,0] := ∅`, Y[j,t+1]:=W[j,t], H independent, real | SAME | ACCEPT Y=[0,2,3] H=[1,3,6] |
|6b| same, `maxreduce(W[j,t])` | SAME | ACCEPT Y=[-inf,2,3] |
Initial harness slip: the first run of 2a/2b used `ofDenseInputs` (no predicate decls) -> inputSignature refusal for both; fixed with `ofDenseInputsForDecls s.decls`.

## E. Sort-vote consumers of `[] => true` (terms = [] only reachable via the marker (base-only after commit 3) or a programmatic AST)
| site | what an empty-terms writer does | class | pinned by a test? |
|Ast.lean `Stmt.ownAlgebra?` | none (abstains) unless dest is a predicate (then `.bool`) | REQUIRED (new arm is the point) | ScanOracle neutralShapes :265 (isSortNeutral == true) |
|Ast.lean `writerVotes` | abstains beside non-neutral voters; all-neutral state: votes by non-`sum` annotation | REQUIRED | observed only (probes): n1Max etc; no pin yet |
|Ast.lean `writerSort?`/`scanStateSorts`/`scanStateAlgebra` | state sort = the other writers' sort; marker-only conflict preserved (c3) | REQUIRED | observed; scanStateAlgebraMismatch pins unaffected (full build green) |
|Ast.lean `scanStateStmts` (used by Eval/Scan.lean:382, Plan/Compile.lean:963) | rewrites the marker's annotation to the state's `stateAgg` | REQUIRED | OBSERVED (probe5): real state -> sum; max state -> max; min -> min; all-neutral copy recurrence maxreduce -> max. No pin |
|ScheduledValidation `scheduleAlgebras` :179/:185 | scan: `writerSort?` -> state's algebraOf entry; mismatch -> scanStateAlgebraMismatch; top-level multi-writer: tropical agreed sort gets an entry | REQUIRED; before commit 2 the marker's default `sum` made real-vs-tropical a MISMATCH | observed |
|ScheduledValidation `checkSortCasts` :207 | empty stmt reads nothing, no cast checked | neutral (no effect) | observed (maxOverMin still refused via D) |
|Collect.lean `checkWriterGroup` :208 / `desugarMultiWriters` :274-277 | programmatic empty top-level writer abstains; renamed `Y#k` stmt's agg := group's agreed sort | REQUIRED for programmatic ASTs; unreachable from source (marker is rejected at top level, commit 3) | OBSERVED (probe5): empty(sum)+max writer -> Y#1 agg=max; empty(agg=max) same. Earlier a1: error -> accept change (multiWriterAlgebra -> ACCEPT) for programmatic. No pin |
|Eval/Scan.lean :377-408 `combineFor` | uses state's stateAgg for init/combine | REQUIRED | observed values (slot0 -inf/+inf/0) |
|Plan/Compile.lean :963, :1353 | `scanStateStmts` then `scanStateAlgebra` for StateSlot.initValue | REQUIRED | observed (plan64==ref) |
|test-side `oracleNeutral`, ScanUnroll :730 (first non-neutral = localStateAgg), OracleSortRules.lean:204 | now agree with production on [] | REQUIRED | corpus + neutralShapes guards (commit 4); no corpus entry has terms=[] except the hand shape |
SILENTLY IGNORED: none found among sort-vote sites; the one silently-ignored thing is the empty writer's OWN annotation (agg of a programmatic `agg := .max` empty stmt is overwritten by the state/group sort), identical to any neutral writer.
NOT pinned anywhere (plan should add): the marker verdict flips of A (maxOverMax value -inf, maxOverMin/realOverMax refusals), all-neutral annotation pick, and scanStateStmts rewrite of the marker.
