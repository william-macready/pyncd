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

/-- `assertAgree` with a 1e-6 tolerance: the binary32 plan rounds `exp(-1)`; every other cell is exact. -/
def assertClose (label : String) (p : TLProgram) (xs : Ins) (nm : String) (expected : List Float) :
    Lean.Elab.Command.CommandElabM Unit :=
  match agreeWith (fun a b => (a - b).abs < 1e-6) label p xs nm expected with
  | .ok () => pure ()
  | .error e => throwError e

/-- REAL sources with a collision, a unary read, a division and a real product. The reference and both
plans agree on all of them, including the cells that hold a value other than `0`/`1`: a Boolean destination
read through a unary function or a division stores that function's value for a write, not a clamped truth
value (`exp(-1)` stays `0.367879`, `E / D` stays `0.5`), in the reference and in both plans alike. The
fixtures pin that agreement; they do not endorse the values. -/
def realColl : TLProgram := tlprog!{
  predicate Out(i)
  Out[2*i] := E[i, j] }
def expRead : TLProgram := tlprog!{
  predicate Out(i)
  Out[2*i] := exp(E[i]) }
def sqrtRead : TLProgram := tlprog!{
  predicate Out(i)
  Out[2*i] := sqrt(E[i]) }
def divRead : TLProgram := tlprog!{
  predicate Out(i)
  Out[2*i] := E[i] / D[i] }
def mulRead : TLProgram := tlprog!{
  predicate Out(i)
  Out[2*i] := E[i] · D[i] }

run_cmd do
  assertClose "real collision ORs nonzero reads" realColl
    [("E", [3, 2], [0, 0, 0, 0.25, 4, -4])] "Out" [0, 0, 1, 0, 1, 0]
  assertClose "unary exp: exp 0 = 1 is a true write" expRead
    [("E", [3], [0, 2, -1])] "Out" [1, 0, 1, 0, 0.36787944117144233, 0]
  assertClose "unary sqrt" sqrtRead
    [("E", [3], [0, 4, 1])] "Out" [0, 0, 1, 0, 1, 0]
  assertClose "division keeps its value" divRead
    [("E", [3], [4, 0, 1]), ("D", [3], [2, 2, 0.5])] "Out" [0.5, 0, 0, 0, 1, 0]
  assertClose "real product" mulRead
    [("E", [3], [0.5, 0, 1]), ("D", [3], [0.5, 2, 0])] "Out" [1, 0, 0, 0, 0, 0]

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
