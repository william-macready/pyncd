import Eval.Plan.BoolCastTest

/-!
# Boolean-DESTINATION scatter: the checked plan against the reference (Slice B1)

A scatter into a `predicate` destination runs the Boolean `(∧, ∃)` algebra: a collision ORs, an
unwritten cell is `0`, and a source cell reads true iff it is nonzero. The reference `evalScatter`
(`combineFor`, `Combine.bool`) and the checked plan (`algebraForDest`) agree on every fixture below, in
the reference, the binary64 plan and the binary32 plan. Until B1, `capabilityPreflight` refused every
such scatter (`CapabilityError.predicateScatterDest`) because that agreement had not been verified.

Reuse: the three-way runner is `BoolCastTest.agree`/`assertAgree` (reference, binary64 plan, binary32
plan, each against one hand-computed value); only the programs and values are new. A program whose
tensors are all `predicate`s derives binary64 storage and so cannot run in the binary32 plan, so every
fixture whose sources are predicates carries one unrelated `f32` statement `Z[m] := W[m]` (input `W`).

Every expected vector is chosen so the REAL sum-product reading gives a different answer: collisions
would give `2`, a bool-to-real read would keep `0.25` and `-2`, and a missing OR would drop a cell.
-/

namespace LeanNCD.Eval.Plan.BoolDestScatterTest
open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan LeanNCD.Eval.Plan.BoolCastTest Std

/-- The unrelated `f32` statement's input; present so the schedule is binary32 (see the module docstring). -/
def wIn : Ins := [("W", [2], [1, 2])]

/-- COLLISION: `j` is a source axis the slot omits, so every `j` writes the same cell and the cells
OR. `E = [[1,1],[0,0],[0,1]]`: cell 0 gets true twice (a real sum would be `2`), cell 2 gets false
twice, cell 4 gets one true; the odd cells are unwritten and stay `0`. -/
def collide : TLProgram := tlprog!{
  predicate E(i, j)
  predicate Out(i)
  Out[2*i] := E[i, j]
  Z[m] := W[m] }

/-- A REAL source: a bool destination reads it as `stored != 0` (`-2` and `NaN` are true, `0.25` too),
the same coercion a plain assign applies (`BoolCastTest` (j)). Two terms OR. A clamp (`max 0 (min 1 v)`)
would read `-2` as false and keep `0.25`; here `-2` is the only true cell. -/
def realSrc : TLProgram := tlprog!{
  predicate Out(i)
  Out[2*i] := E[i] + E[i] }

/-- The diagonal write `Out[i, i]` (a `.scatter` with repeated free slots): the unwritten off-diagonal
cells are `0`. -/
def diag : TLProgram := tlprog!{
  predicate E(i)
  predicate Out(i, j)
  Out[i, i] := E[i]
  Z[m] := W[m] }

/-- AND inside a term, OR across the collision: `Out[2*i] := ∃j. E[i,j] ∧ X[j]`. -/
def andOr : TLProgram := tlprog!{
  predicate E(i, j)
  predicate X(j)
  predicate Out(i)
  Out[2*i] := E[i, j] · X[j]
  Z[m] := W[m] }

/-- Two terms over predicate sources: OR across terms. -/
def twoTerms : TLProgram := tlprog!{
  predicate E(i)
  predicate F(i)
  predicate Out(i)
  Out[2*i] := E[i] + F[i]
  Z[m] := W[m] }

run_cmd do
  assertAgree "collision ORs" collide
    (("E", [3, 2], [1, 1, 0, 0, 0, 1]) :: wIn) "Out" [1, 0, 0, 0, 1, 0]
  assertAgree "real source reads stored != 0" realSrc
    [("E", [3], [0.25, -2, 0.0 / 0.0])] "Out" [1, 0, 1, 0, 1, 0]
  assertAgree "real source -2 alone is true" realSrc
    [("E", [3], [-2, 0, 0])] "Out" [1, 0, 0, 0, 0, 0]
  assertAgree "diagonal, off-diagonal unwritten" diag
    (("E", [2], [1, 1]) :: wIn) "Out" [1, 0, 0, 1]
  assertAgree "AND within a term, OR across the collision" andOr
    (("E", [3, 2], [1, 1, 0, 1, 1, 0]) :: ("X", [2], [1, 0]) :: wIn) "Out" [1, 0, 0, 0, 1, 0]
  assertAgree "two terms OR" twoTerms
    (("E", [3], [1, 0, 0]) :: ("F", [3], [0, 0, 1]) :: wIn) "Out" [1, 0, 0, 0, 1, 0]

/-- REAL sources with a collision and a real product: a source cell reads true iff it is nonzero, and
the products' truth is `a·b != 0`. A unary-function read or a division into a predicate destination is
NOT among them: it would store that function's value (`exp(-1) = 0.3679`, `E / D = 0.5`) in a 0/1
tensor, so the source compiler refuses it with `CompileError.predicateNonBoolean` (below), for a scatter
exactly as for a plain assign. -/
def realColl : TLProgram := tlprog!{
  predicate Out(i)
  Out[2*i] := E[i, j] }
def mulRead : TLProgram := tlprog!{
  predicate Out(i)
  Out[2*i] := E[i] · D[i] }

run_cmd do
  assertAgree "real collision ORs nonzero reads" realColl
    [("E", [3, 2], [0, 0, 0, 0.25, 4, -4])] "Out" [0, 0, 1, 0, 1, 0]
  assertAgree "real product" mulRead
    [("E", [3], [0.5, 0, 1]), ("D", [3], [0.5, 2, 0])] "Out" [1, 0, 0, 0, 0, 0]

/-- NON-BOOLEAN factors into a predicate destination are refused by the source compiler: `exp`, `sqrt`
and a division (`recip`), in a scatter, a plain assign and a scan body (base and step). One rule
(`checkPredicateOutput`) covers all of them because it runs over every statement. -/
def expScatter : TLProgram := tlprog!{
  predicate Out(i)
  Out[2*i] := exp(E[i]) }
def sqrtScatter : TLProgram := tlprog!{
  predicate Out(i)
  Out[2*i] := sqrt(E[i]) }
def divScatter : TLProgram := tlprog!{
  predicate Out(i)
  Out[2*i] := E[i] / D[i] }
def expPlain : TLProgram := tlprog!{
  predicate Out(i)
  Out[i] := exp(E[i]) }
def divPlain : TLProgram := tlprog!{
  predicate Out(i)
  Out[i] := E[i] · F[i] / D[i] }
def logScanBase : TLProgram := tlprog!{
  iter t = 3
  predicate S(j, t)
  S[j, 0] := log(X[j])
  S[j, t + 1] := S[j, t] }
def cosScanStep : TLProgram := tlprog!{
  iter t = 3
  predicate S(j, t)
  predicate B(j)
  S[j, 0] := B[j]
  S[j, t + 1] := cos(Y[j]) · S[j, t] }
#guard rejectsNonBoolean expScatter "Out" "exp(E)"
#guard rejectsNonBoolean sqrtScatter "Out" "sqrt(E)"
#guard rejectsNonBoolean divScatter "Out" "/ D"
#guard rejectsNonBoolean expPlain "Out" "exp(E)"
#guard rejectsNonBoolean divPlain "Out" "/ D"
#guard rejectsNonBoolean logScanBase "S" "log(X)"
#guard rejectsNonBoolean cosScanStep "S" "cos(Y)"

/-- A tropical aggregation into a predicate destination never reaches the scatter plan: the source
compiler rejects it (`predicateAgg`), for a scatter exactly as for a plain assign. This is what keeps the
reference's tropical `combineFor` arm (it picks `Combine.bool` for `.sum` only) from ever disagreeing
with the checked plan's Boolean algebra on a predicate destination. -/
def tropicalIntoPredicate : TLProgram := tlprog!{
  predicate E(i, j)
  predicate Out(i)
  Out[2*i] := maxreduce(E[i, j]) }
#guard (match tropicalIntoPredicate.compileToScheduled.run 0 with
  | .error e _ => s!"{repr e}" == "LeanNCD.CompileError.predicateAgg \"Out\""
  | .ok _ _ => false)

end LeanNCD.Eval.Plan.BoolDestScatterTest
