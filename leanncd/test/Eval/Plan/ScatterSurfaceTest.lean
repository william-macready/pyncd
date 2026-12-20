import Eval.Plan.B5NativeTest

/-!
# Scatter geometry slice B (surface): multi-axis `Y[a + b]` and constant `S[=3]` through `tlprog!`

The parse/elab pins live in `DSL/ParseProgramTest.lean`; this module runs SURFACE-written programs
end to end (reference evaluator, checked binary64 plan, checked binary32 plan) and compares them with
the hand-built forms of `ScatterGeometryTest`. It imports only `B5NativeTest` so a mutant in an older
test module cannot mask a fixture here.

Inputs: `A[a] = [1,2,3,4]`, `B[b] = [1,10,100]`, as in `ScatterGeometryTest`.
-/

namespace LeanNCD.Eval.Plan.ScatterSurfaceTest
open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan LeanNCD.Eval.Plan.B5NativeTest Std

private def a : AxisSpec := ⟨"a", 90, .nat⟩
private def b : AxisSpec := ⟨"b", 91, .nat⟩
private def k : AxisSpec := ⟨"k", 92, .nat⟩

def convIn64 : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "A" ⟨[4], #[1, 2, 3, 4]⟩ |>.insert "B" ⟨[3], #[1, 10, 100]⟩
def convIn32 : NamedDenseEnv32 :=
  ({} : NamedDenseEnv32).insert "A" ⟨[4], #[1, 2, 3, 4]⟩ |>.insert "B" ⟨[3], #[1, 10, 100]⟩

/-- Shape and cells of `S` in the three legs (bits, so `-0`/NaN cannot hide a difference). -/
def cells (p : TLProgram) (i := convIn64) (j := convIn32) :=
  ((ref64 p i).bind fun e => e["S"]?.map fun t => (t.shape, t.data.map Float.toBits),
   (run64 p i).bind fun e => e["S"]?.map fun t => (t.shape, t.data.map Float.toBits),
   (run32 p j).bind fun e => e["S"]?.map fun t => (t.shape, t.data.map Float32.toBits))

/-- Why compilation (or the capability preflight) refuses `p`; `none` if it is accepted. -/
def compErr (p : TLProgram) : Option String :=
  match p.compileToScheduled.run 0 with
  | .ok s _ => match capabilityPreflight s with
      | .error e => some s!"preflight {repr e}"
      | .ok _ => none
  | .error e _ => some s!"compile {repr e}"

/-- Donor: `ScatterGeometryTest.convOf sumSlot`, hand-built (UIDs 90/91/92). -/
def convProg : TLProgram :=
  { decls := [.axis a (some 4), .axis b (some 3), .axis k none,
      .typedTensor .f32 "A" [a], .typedTensor .f32 "B" [b], .typedTensor .f32 "S" [k]]
    stmts := [.scatter "S" [.affine (.affine 0 [(1, a), (1, b)])]
      { body := { terms := [{ factors := [.read "A" [.axis a], .read "B" [.axis b]] }] }
        nonlin := .identity, agg := .sum }] }

-- U4: the SURFACE `Y[a + b]` equals the programmatic `conv` in shape and cells in all three legs, and
-- is the polynomial product (reach 0..5, extent 6). A surface arm that dropped a term or read it as
-- `.shift` would change the cells.
def convSurf : TLProgram := tlprog!{
  axis a : ℕ = 4, b : ℕ = 3, k : ℕ
  tensor f32 A(a), B(b), S(k)
  S[a + b] := A[a] · B[b]
}
#guard cells convSurf == cells convProg
#guard agree convSurf convIn64 convIn32 #[1, 12, 123, 234, 340, 400] #[1, 12, 123, 234, 340, 400]
#guard (cells convSurf).1.map (·.1) == some [6]

-- U4 (bias and coefficient together): `2*a + b + 1` has extent 10 (cells below, observed); a dropped
-- bias shifts every cell by one, a dropped coefficient collapses the stride.
def biasSurf : TLProgram := tlprog!{
  axis a : ℕ = 4, b : ℕ = 3, k : ℕ
  tensor f32 A(a), B(b), S(k)
  S[2*a + b + 1] := A[a] · B[b]
}
#guard agree biasSurf convIn64 convIn32 #[0, 1, 10, 102, 20, 203, 30, 304, 40, 400]
  #[0, 1, 10, 102, 20, 203, 30, 304, 40, 400]
#guard (cells biasSurf).1.map (·.1) == some [10]

-- U4 (constant-writer group): the surface spelling of the engine fixture F1 (two `S[=3]` writers plus a
-- bare writer into a pinned declaration `k = 8`). Collisions SUM: cell 3 is 10 + 10 + 4 = 24. An
-- overwrite reading gives 4 or 10; reading `=3` as the lone numeral `3` is a scan base and is refused.
def f1Surf : TLProgram := tlprog!{
  axis a : ℕ = 4, k : ℕ = 8
  tensor f32 A(a), S(k)
  S[=3] := A[a]
  S[=3] := A[a]
  S[a] := A[a]
}
#guard compErr f1Surf == none
#guard agree f1Surf convIn64 convIn32 #[1, 2, 3, 24, 0, 0, 0, 0] #[1, 2, 3, 24, 0, 0, 0, 0]
#guard (cells f1Surf).1.map (·.1) == some [8]

-- U3 (end to end): a lone `=5` writer into the pinned declaration writes the sum of `A` at cell 5.
def constPinSurf : TLProgram := tlprog!{
  axis a : ℕ = 4, k : ℕ = 8
  tensor f32 A(a), S(k)
  S[=5] := A[a]
}
#guard agree constPinSurf convIn64 convIn32 #[0, 0, 0, 0, 0, 10, 0, 0] #[0, 0, 0, 0, 0, 10, 0, 0]
-- ... and `S[3]` (no `=`) is the scan base case: refused, there is no advancing step.
def constLoneSurf : TLProgram := tlprog!{
  axis a : ℕ = 4, k : ℕ = 8
  tensor f32 A(a), S(k)
  S[3] := A[a]
}
#guard compErr constLoneSurf == some "preflight LeanNCD.Eval.Plan.CapabilityError.noAdvancingAxis \"S\""

-- U5 (observed, documented behaviour; no new validation).
-- A repeated axis `a + a` is ACCEPTED and behaves as `2*a`: extent 8 (stride-2 rule, as `Out[2*i]`),
-- `b` summed into each cell: A[a] * (1+10+100).
def aaSurf : TLProgram := tlprog!{
  axis a : ℕ = 4, b : ℕ = 3, k : ℕ
  tensor f32 A(a), B(b), S(k)
  S[a + a] := A[a] · B[b]
}
#guard compErr aaSurf == none
#guard agree aaSurf convIn64 convIn32 #[111, 0, 222, 0, 333, 0, 444, 0] #[111, 0, 222, 0, 333, 0, 444, 0]
-- A zero coefficient `0*a + b` is ACCEPTED: `a` no longer places the write, so it is a collision axis
-- summed into cell b (10 * B[b]); extent 3. (The single-axis `Out[0*i]` is rejected as out of range; the
-- multi-axis form is not, because `b` still places the write.)
def zcSurf : TLProgram := tlprog!{
  axis a : ℕ = 4, b : ℕ = 3, k : ℕ
  tensor f32 A(a), B(b), S(k)
  S[0*a + b] := A[a] · B[b]
}
#guard compErr zcSurf == none
#guard agree zcSurf convIn64 convIn32 #[10, 100, 1000] #[10, 100, 1000]
-- An axis left UNSIZED in its declaration (`a`, `b` without `= n`) is sized from the inputs: the same
-- cells as `convSurf`.
def unsizedSurf : TLProgram := tlprog!{
  axis a : ℕ, b : ℕ, k : ℕ
  tensor f32 A(a), B(b), S(k)
  S[a + b] := A[a] · B[b]
}
#guard cells unsizedSurf == cells convProg
-- An EMPTY axis (`b = 0`, input `B = []`) is accepted: shape `[4]`, all cells 0 in all three legs.
def emptySurf : TLProgram := tlprog!{
  axis a : ℕ = 4, b : ℕ = 0, k : ℕ
  tensor f32 A(a), B(b), S(k)
  S[a + b] := A[a] · B[b]
}
def emptyIn64 : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "A" ⟨[4], #[1, 2, 3, 4]⟩ |>.insert "B" ⟨[0], #[]⟩
def emptyIn32 : NamedDenseEnv32 :=
  ({} : NamedDenseEnv32).insert "A" ⟨[4], #[1, 2, 3, 4]⟩ |>.insert "B" ⟨[0], #[]⟩
#guard agree emptySurf emptyIn64 emptyIn32 #[0, 0, 0, 0] #[0, 0, 0, 0]
#guard (cells emptySurf emptyIn64 emptyIn32).1.map (·.1) == some [4]

-- U6: a `[=n]` slot or a multi-axis slot inside a SCAN statement fails loudly when built from the
-- surface (the existing programmatic pins are in `CompileTest`; these exercise `lowerArith` too).
-- Linear bodies, so the nonlinear-scatter refusal does not mask the slot refusal. Baseline accepted.
def scanBase : TLProgram := tlprog!{
  iter l = 3
  tensor f32 G(j, l), X(j), W(j, k)
  G[j, 0] := X[j]
  G[j, l +1] := G[j, l] · W[j, k]
}
#guard compErr scanBase == none
-- F3-b stage 1: a scan statement may carry a surface constant slot `[=n]`, lowered to a unit-axis
-- placement (extent n + 1) exactly as at top level. Inputs: `X(j) = [1,2,3]`, `W(j,k) = 1..6` (3x2).
def scanIn64 : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "X" ⟨[3], #[1, 2, 3]⟩ |>.insert "W" ⟨[3, 2], #[1, 2, 3, 4, 5, 6]⟩
def scanIn32 : NamedDenseEnv32 :=
  ({} : NamedDenseEnv32).insert "X" ⟨[3], #[1, 2, 3]⟩ |>.insert "W" ⟨[3, 2], #[1, 2, 3, 4, 5, 6]⟩
/-- Like `cells` but for the tensor named `nm` (the scan state), under the scan inputs. -/
def cellsOf (nm : String) (p : TLProgram) (i := scanIn64) (j := scanIn32) :=
  ((ref64 p i).bind fun e => e[nm]?.map fun t => (t.shape, t.data.map Float.toBits),
   (run64 p i).bind fun e => e[nm]?.map fun t => (t.shape, t.data.map Float.toBits),
   (run32 p j).bind fun e => e[nm]?.map fun t => (t.shape, t.data.map Float32.toBits))
/-- The state `nm` has shape `sh` and bit-equal cells `x` in the reference, the binary64 plan and (as
    `Float32`) the binary32 plan. -/
def agreeOf (nm : String) (p : TLProgram) (sh : List Nat) (x : Array Float) (y : Array Float32)
    (i := scanIn64) (j := scanIn32) : Bool :=
  cellsOf nm p i j == (some (sh, x.map Float.toBits), some (sh, x.map Float.toBits),
                       some (sh, y.map Float32.toBits))

/-- Why the reference evaluator refuses `p`; `none` if it runs. -/
def refErr (p : TLProgram) (i := scanIn64) : Option String :=
  (scheduled (as64 p)).bind fun s => match evalScheduled s i with
    | .error e => some (toString e)
    | .ok _ => none
/-- The cause when preparing the checked binary64 plan for `p` refuses it; `some none` if it prepares,
    `none` if the program does not even schedule. -/
def planErr64 (p : TLProgram) (i := scanIn64) : Option (Option PlanCompileCause) :=
  (scheduled (as64 p)).map fun s => match prepareEvalPlan s (InputSignature.ofDenseInputs i) with
    | .error e => some e.cause
    | .ok _ => none
/-- `planErr64` for the binary32 plan (`none` also if the input signature is refused). -/
def planErr32 (p : TLProgram) (i := scanIn32) : Option (Option PlanCompileCause) :=
  (scheduled p).bind fun s => (InputSignature.ofDenseInputs32ForDecls s.decls i).toOption.map fun sig =>
    match prepareEvalPlan s sig with
    | .error e => some e.cause
    | .ok _ => none
def scanConstStep : TLProgram := tlprog!{
  iter l = 3
  tensor f32 G(j, l), X(j), W(j, k)
  G[j, 0] := X[j]
  G[=2, l +1] := G[j, l] · W[j, k]
}
#guard compErr scanConstStep == none
-- Observed (shape [3,3], rows j, cols l): the base writes column 0 = X; the step writes ONLY row 2,
-- cell (2, l+1) = sum_{j,k} G[j,l]·W[j,k]: 1·3 + 2·7 + 3·11 = 50, then 50·11 = 550 (rows 0, 1 keep their
-- base value and are never written again). A write to row `j` instead of row 2 changes the cells.
#guard agreeOf "G" scanConstStep [3, 3] #[1, 0, 0, 2, 0, 0, 3, 50, 550] #[1, 0, 0, 2, 0, 0, 3, 50, 550]
-- A constant `=1` in the base against a free `j` in the step is a typed refusal: the constant's extent is
-- `n + 1 = 2`, the free `j` is 3 wide. The refusal is at evaluation / plan preparation, not at compile.
def scanConstBase : TLProgram := tlprog!{
  iter l = 3
  tensor f32 G(j, l), X(j), W(j, k)
  G[=1, 0] := X[j]
  G[j, l +1] := G[j, l] · W[j, k]
}
#guard compErr scanConstBase == none
#guard refErr scanConstBase ==
  some "evalScan G: state G dimension 0 is 2 wide in its first placement but 3 wide in a later one"
#guard planErr64 scanConstBase == some (some (.scan (.inconsistentStateExtent "G" "G" 0 2 3)))
#guard planErr32 scanConstBase == some (some (.scan (.inconsistentStateExtent "G" "G" 0 2 3)))
-- Accept-neighbour: the SAME constant `=2` in base and step (extent 3 = the free `j`). Only row 2 is ever
-- written: base 1+2+3 = 6, then 6·11 = 66, then 66·11 = 726; rows 0, 1 are exactly 0.
def scanConstBoth : TLProgram := tlprog!{
  iter l = 3
  tensor f32 G(j, l), X(j), W(j, k)
  G[=2, 0] := X[j]
  G[=2, l +1] := G[j, l] · W[j, k]
}
#guard compErr scanConstBoth == none
#guard agreeOf "G" scanConstBoth [3, 3] #[0, 0, 0, 0, 0, 0, 6, 66, 726] #[0, 0, 0, 0, 0, 0, 6, 66, 726]
-- Tropical state (`maxreduce`, ⊗ = +, unit -inf): every cell never written is -inf, not 0; row 2 is
-- max X = 3, then max_{j,k} (G[j,l] + W[j,k]) = 3 + 6 = 9, then 9 + 6 = 15. A sum-of-products reading gives
-- 0 for the unwritten rows and 6, 66, 726 style values on row 2.
def scanConstTrop : TLProgram := tlprog!{
  iter l = 3
  tensor f32 G(j, l), X(j), W(j, k)
  G[=2, 0] := maxreduce(X[j])
  G[=2, l +1] := maxreduce(G[j, l] · W[j, k])
}
#guard compErr scanConstTrop == none
#guard agreeOf "G" scanConstTrop [3, 3]
  #[-(1/0), -(1/0), -(1/0), -(1/0), -(1/0), -(1/0), 3, 9, 15]
  #[-(1/0), -(1/0), -(1/0), -(1/0), -(1/0), -(1/0), 3, 9, 15]
-- Scan axis FIRST (`G(l, j)`, constant in the second slot): shape [3,3] with rows l, cols j; column 2 holds
-- 6, 66, 726 (the same recurrence as `scanConstBoth`, transposed); columns 0 and 1 are 0.
def scanConstFirst : TLProgram := tlprog!{
  iter l = 3
  tensor f32 G(l, j), X(j), W(j, k)
  G[0, =2] := X[j]
  G[l +1, =2] := G[l, j] · W[j, k]
}
#guard compErr scanConstFirst == none
#guard agreeOf "G" scanConstFirst [3, 3] #[0, 0, 6, 0, 0, 66, 0, 0, 726] #[0, 0, 6, 0, 0, 66, 0, 0, 726]
-- A constant PAST the reach of the free `j` (`=5`, `j` is 3 wide): extent 6, shape [6,3]. Only row 5
-- is written (the base 6 at l = 0; the step reads rows 0..2, which are 0, so it writes 0 afterwards);
-- rows 0..4 are exactly 0 (real sort 0), they are not -inf, NaN or uninitialised.
def scanConstFar : TLProgram := tlprog!{
  iter l = 3
  tensor f32 G(j, l), X(j), W(j, k)
  G[=5, 0] := X[j]
  G[=5, l +1] := G[j, l] · W[j, k]
}
#guard compErr scanConstFar == none
#guard agreeOf "G" scanConstFar [6, 3] #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0]
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0]
def scanTwoConst : TLProgram := tlprog!{
  iter l = 3
  tensor f32 G(p, q, l), X(j), V(p, q)
  G[=1, =2, 0] := X[j]
  G[=1, =2, l +1] := G[p, q, l] · V[p, q]
}
def twoIn64 : NamedDenseEnv := scanIn64.insert "V" ⟨[2, 3], #[1, 2, 3, 4, 5, 6]⟩
def twoIn32 : NamedDenseEnv32 := scanIn32.insert "V" ⟨[2, 3], #[1, 2, 3, 4, 5, 6]⟩
-- TWO constants in one scan statement: accepted; shape [2,3,3], only cell (1, 2, l) is written:
-- base 6, then 6·V[1,2] = 36, then 36·6 = 216.
#guard compErr scanTwoConst == none
#guard agreeOf "G" scanTwoConst [2, 3, 3] (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 36, 216])
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 36, 216]) twoIn64 twoIn32
def scanCoupled : TLProgram := tlprog!{
  iter l = 3
  tensor f32 G(j, l), H(j, l), X(j), W(j, k)
  G[j, 0] := X[j]
  H[=2, 0] := X[j]
  G[j, l +1] := G[j, l] · W[j, k]
  H[=2, l +1] := G[j, l] · W[j, k]
}
-- COUPLED scan, one state with a constant: `G` is free-`j`, `H` writes row 2 and reads `G`. `G`
-- is the base X scaled by the row sums 3, 7, 11 per step; `H[2, l+1] = sum_j G[j,l]·rowsum_j` =
-- 50 then 470 (= 3·3 + 14·7 + 33·11); `H` rows 0, 1 are 0.
#guard compErr scanCoupled == none
#guard agreeOf "G" scanCoupled [3, 3] #[1, 3, 9, 2, 14, 98, 3, 33, 363] #[1, 3, 9, 2, 14, 98, 3, 33, 363]
#guard agreeOf "H" scanCoupled [3, 3] #[0, 0, 0, 0, 0, 0, 6, 50, 470] #[0, 0, 0, 0, 0, 0, 6, 50, 470]
-- Scatter into the scan STATE (`desugarStateScatter`): the multi-axis row `G[j + k, l +1]` used to be refused
-- (`multiAxisScatterLhs`); the pipeline now rewrites it to a scratch scatter plus a plain commit. A scan scratch scatter
-- must stay within the DECLARED extent of its destination (`scratchImageLimit`): here the image has 4 rows but `G` is
-- 3 wide, so BOTH the reference (`scatterWriteOutOfRange`, rendered `evalScatter ...`) and the checked plans
-- (`scatterImageOutOfRange`, dimension 0, image [0, 3], extent 3) refuse it, as the top-level twin does (`axis size
-- conflict`). The hand-written two-statement twin is refused identically. Before this check the 4th row was silently
-- DROPPED on every backend (the earlier KNOWN LIMIT of this fixture).
def scanMultiStep : TLProgram := tlprog!{
  iter l = 3
  tensor f32 G(j, l), X(j), W(j, k)
  G[j, 0] := X[j]
  G[j + k, l +1] := G[j, l] · W[j, k]
}
def scanMultiStepTwin : TLProgram := tlprog!{
  iter l = 3
  tensor f32 G(j, l), S(j), X(j), W(j, k)
  G[j, 0] := X[j]
  S[j + k] := G[j, l] · W[j, k]
  G[j, l +1] := S[j]
}
#guard compErr scanMultiStep == none
-- C8b: all three layers name the user's `G`, not the generated scratch `G__scatter` the write was placed through.
#guard refErr scanMultiStep ==
  some "evalScatter G: write to output coord [3] (from source coord [2, 1]) is outside the destination extent"
#guard planErr64 scanMultiStep == some (some (.shape (.scatterImageOutOfRange "G" 0 0 3 3)))
#guard planErr32 scanMultiStep == some (some (.shape (.scatterImageOutOfRange "G" 0 0 3 3)))
#guard refErr scanMultiStepTwin ==
  some "evalScatter S: write to output coord [3] (from source coord [2, 1]) is outside the destination extent"
#guard planErr64 scanMultiStepTwin == some (some (.shape (.scatterImageOutOfRange "S" 0 0 3 3)))
-- The accept-neighbours of C8b: the rename follows the program's record of what it GENERATED (`scratchOwners`), not the
-- spelling `<state>__scatter`. (1) A tensor the user wrote under that name is reported under it, there being no entry for it.
def scanMultiStepUserScratch : TLProgram := tlprog!{
  iter l = 3
  tensor f32 G(j, l), G__scatter(j), X(j), W(j, k)
  G[j, 0] := X[j]
  G__scatter[j + k] := G[j, l] · W[j, k]
  G[j, l +1] := G__scatter[j]
}
#guard refErr scanMultiStepUserScratch ==
  some "evalScatter G__scatter: write to output coord [3] (from source coord [2, 1]) is outside the destination extent"
#guard planErr64 scanMultiStepUserScratch == some (some (.shape (.scatterImageOutOfRange "G__scatter" 0 0 3 3)))
-- (2) With such a user tensor present the generated scratch is `G__scatter_`; it is reported as `G`, and the user's own
-- `G__scatter` is not what the diagnostic names.
def scanMultiStepClash : TLProgram := tlprog!{
  iter l = 3
  tensor f32 G(j, l), G__scatter(j), X(j), W(j, k)
  G__scatter[j] := X[j]
  G[j, 0] := G__scatter[j]
  G[j + k, l +1] := G[j, l] · W[j, k]
}
#guard refErr scanMultiStepClash ==
  some "evalScatter G: write to output coord [3] (from source coord [2, 1]) is outside the destination extent"
#guard planErr64 scanMultiStepClash == some (some (.shape (.scatterImageOutOfRange "G" 0 0 3 3)))
-- The accept-neighbour: an image NARROWER than the declaration stays legal (`m` has extent 1, so `G[m + k]` covers rows 0 and 1 of
-- the 3-row `G`; row 2 keeps the identity 0). By hand (X = [1, 2, 3], V = [[2, 3]]): step 1 = [2, 3, 0], step 2 = [4, 6, 0].
def scanMultiNarrow : TLProgram := tlprog!{
  iter l = 3
  tensor f32 G(j, l), X(j), V(m, k)
  G[j, 0] := X[j]
  G[m + k, l +1] := G[m, l] · V[m, k]
}
def narrowIn64 : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "X" ⟨[3], #[1, 2, 3]⟩ |>.insert "V" ⟨[1, 2], #[2, 3]⟩
def narrowIn32 : NamedDenseEnv32 :=
  ({} : NamedDenseEnv32).insert "X" ⟨[3], #[1, 2, 3]⟩ |>.insert "V" ⟨[1, 2], #[2, 3]⟩
#guard compErr scanMultiNarrow == none
#guard agreeOf "G" scanMultiNarrow [3, 3] #[1, 2, 4, 2, 3, 6, 3, 0, 0] #[1, 2, 4, 2, 3, 6, 3, 0, 0] narrowIn64 narrowIn32
-- KNOWN LIMIT (F3-b stage 1 review R1, parked): a scan state's published extent comes from its slots, not
-- from a pinned declaration of the axis. `j` is declared 3 wide, yet `=1` publishes `G` with 2 rows; the
-- top-level twin `S(j=3)`, `S[=5]` is refused (`writerExtentExceedsBox`), a strided scan slot `G[2*j, ..]`
-- behaves the same way (pre-existing, scan-wide). All three legs agree. If a pinned declaration is ever
-- enforced for scan states, this fixture must flip to a typed refusal deliberately.
def scanConstPinned : TLProgram := tlprog!{
  axis j : ℕ = 3
  iter l = 3
  tensor f32 G(j, l), X(j), W(j, k)
  G[=1, 0] := X[j]
  G[=1, l +1] := G[j, l] · W[j, k]
}
#guard compErr scanConstPinned == none
#guard agreeOf "G" scanConstPinned [2, 3] #[0, 0, 0, 6, 42, 294] #[0, 0, 0, 6, 42, 294]
-- Review R3: a PREDICATE scan state with a constant slot. It was refused at the predicate-scatter-destination
-- capability tier; with that tier lifted, the reference, the binary64 plan and the binary32 plan all run it and
-- agree cell for cell: `X` is real and nonzero, so the pinned row `j = 2` reads true (1) and every other row,
-- never written, is 0 (the Boolean identity, not the real sum's 6/42/294 of `scanConstPinned`).
def scanConstPred : TLProgram := tlprog!{
  iter l = 3
  predicate G(j, l)
  tensor f32 X(j), W(j, k)
  G[=2, 0] := X[j]
  G[=2, l +1] := G[j, l] · W[j, k]
}
#guard compErr scanConstPred == none
#guard refErr scanConstPred == none
#guard planErr64 scanConstPred == some none
#guard planErr32 scanConstPred == some none
#guard agreeOf "G" scanConstPred [3, 3] #[0, 0, 0, 0, 0, 0, 1, 1, 1] #[0, 0, 0, 0, 0, 0, 1, 1, 1]

-- R1/R2 (D5 pinned observation; review finding L1-1). Donor: the surface fixture `f1Surf` above (same
-- pinned-declaration constant writers), with a rank-2 destination `S(k, b)` where EVERY declared axis is
-- pinned and the row writer carries an IDENTITY slot `b` over its own declared axis. The D5 exclusion fires
-- whenever any declared axis occurs among the writer's own source axes, identity slot included, so the
-- lone writer is NOT boxed and keeps the derived shape [4, 3]; two such writers publish the declared
-- [8, 3]. R1 vs R2 differing is the documented consequence of that exclusion (the writer count changes
-- the shape when a writer has an identity slot over a declared axis), not a bug; if D5 is ever narrowed,
-- R1 must move to [8, 3] deliberately. Cells are OBSERVED (rows of 3, row-major); B = [1, 10, 100], so a
-- transposed or shifted reading differs.
def r1Surf : TLProgram := tlprog!{
  axis k : ℕ = 8, b : ℕ = 3
  tensor f32 B(b), S(k, b)
  S[=3, b] := B[b]
}
#guard compErr r1Surf == none
#guard (cells r1Surf).1.map (·.1) == some [4, 3]
#guard (cells r1Surf).2.1.map (·.1) == some [4, 3]
#guard (cells r1Surf).2.2.map (·.1) == some [4, 3]
#guard agree r1Surf convIn64 convIn32 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 100]
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 100]

-- R2: two row writers (`=3` and `=5`) into the same pinned declaration: declared shape [8, 3], row 3 holds
-- B and row 5 holds B again (cells observed). Compare R1: same declaration, shape [4, 3] vs [8, 3].
def r2Surf : TLProgram := tlprog!{
  axis k : ℕ = 8, b : ℕ = 3
  tensor f32 B(b), S(k, b)
  S[=3, b] := B[b]
  S[=5, b] := B[b]
}
#guard compErr r2Surf == none
#guard (cells r2Surf).1.map (·.1) == some [8, 3]
#guard (cells r2Surf).2.1.map (·.1) == some [8, 3]
#guard (cells r2Surf).2.2.map (·.1) == some [8, 3]
#guard agree r2Surf convIn64 convIn32
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 100, 0, 0, 0, 1, 10, 100, 0, 0, 0, 0, 0, 0]
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 100, 0, 0, 0, 1, 10, 100, 0, 0, 0, 0, 0, 0]

-- Boolean-destination scatter INSIDE a scan body (B2 review; `scanConstPred` above is the constant-slot case).
-- Both shapes collide over `k` (`W` is 3 x 2, `k` is in no slot), so each cell ORs its writes. The reference,
-- the binary64 plan and the binary32 plan agree cell for cell: the strided base/step `G[2*j, ..]` (shape
-- [6, 3], only the even rows are ever written) and a free base with a pinned-constant step `G[=2, l +1]`
-- (row 2 true from step 1, rows 0 and 1 keep their base value). A strided base against a free step is the
-- same typed refusal as for a real state (`state G dimension 0 is 6 wide in its first placement but 3 wide
-- in a later one`), by the reference and by both plans.
def predScanStrided : TLProgram := tlprog!{
  iter l = 3
  predicate G(j, l)
  tensor f32 X(j), W(j, k)
  G[2*j, 0] := X[j]
  G[2*j, l +1] := G[j, l] · W[j, k]
}
#guard compErr predScanStrided == none
#guard agreeOf "G" predScanStrided [6, 3] #[1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]
  #[1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]
def predScanConstStep : TLProgram := tlprog!{
  iter l = 3
  predicate G(j, l)
  tensor f32 X(j), W(j, k)
  G[j, 0] := X[j]
  G[=2, l +1] := G[j, l] · W[j, k]
}
#guard compErr predScanConstStep == none
#guard agreeOf "G" predScanConstStep [3, 3] #[1, 0, 0, 1, 0, 0, 1, 1, 1] #[1, 0, 0, 1, 0, 0, 1, 1, 1]
def predScanStridedBase : TLProgram := tlprog!{
  iter l = 3
  predicate G(j, l)
  tensor f32 X(j), W(j, k)
  G[2*j, 0] := X[j]
  G[j, l +1] := G[j, l] · W[j, k]
}
#guard (refErr predScanStridedBase).isSome
#guard (planErr64 predScanStridedBase).any (·.isSome)
#guard (planErr32 predScanStridedBase).any (·.isSome)

-- `desugarStateScatter` rewrites a state scatter whose right-hand side reads NO scan-dependent name too, and places its scratch in
-- the scan body (it runs after `finalizeScans`). `extOnly` reads only the external `U[p, t]`: a scratch left outside the scan
-- would be hoisted and `t` contracted (a silent wrong value: `Z[., 1]` = 10 + 20 + 30 instead of 10). Pinned by hand below, after `extIn64`.
def extOnly : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis p : ℕ = 2
  axis k : ℕ = 2
  tensor f32 Z(o, t), X(o), U(p, t)
  Z[o, 0] := X[o]
  Z[2 * p + k, t +1] := U[p, t]
}
-- The accept-neighbour: the same statement also reads the state, so the scratch is per-step and `t` is bound by the scan.
-- By hand (X = [1, 2, 3, 4], U = [[10, 20, 30], [100, 200, 300]]): `Z[2p + k, t + 1] = U[p, t] · Z[2p, t]`, so
-- step 1 = [10, 10, 300, 300], step 2 = [200, 200, 60000, 60000].
def extState : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis p : ℕ = 2
  axis k : ℕ = 2
  tensor f32 Z(o, t), X(o), U(p, t)
  Z[o, 0] := X[o]
  Z[2 * p + k, t +1] := U[p, t] · Z[2 * p, t]
}
def extIn64 : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "X" ⟨[4], #[1, 2, 3, 4]⟩ |>.insert "U" ⟨[2, 3], #[10, 20, 30, 100, 200, 300]⟩
def extIn32 : NamedDenseEnv32 :=
  ({} : NamedDenseEnv32).insert "X" ⟨[4], #[1, 2, 3, 4]⟩ |>.insert "U" ⟨[2, 3], #[10, 20, 30, 100, 200, 300]⟩
#guard compErr extState == none
#guard agreeOf "Z" extState [4, 3] #[1, 10, 200, 2, 10, 200, 3, 300, 60000, 4, 300, 60000]
  #[1, 10, 200, 2, 10, 200, 3, 300, 60000, 4, 300, 60000] extIn64 extIn32
-- `extOnly` by hand: step t writes Z[2p + k, t + 1] = U[p, t], so step 1 = [10, 10, 100, 100] and step 2 = [20, 20, 200, 200]
-- (the hoisted, `t`-contracted value would be `[60, 60, 600, 600]` in every later step).
#guard compErr extOnly == none
#guard agreeOf "Z" extOnly [4, 3] #[1, 10, 20, 2, 10, 20, 3, 100, 200, 4, 100, 200]
  #[1, 10, 20, 2, 10, 20, 3, 100, 200, 4, 100, 200] extIn64 extIn32

/-! ### Scatter into a scan STATE in the max-plus, min-plus and Boolean sorts (slice 1b)

`Z[3 * p + k, t +1] := maxreduce(Wt[k, f] · E[p, f])` (o = 6, p = 2, k = 2): the placement covers the cells
0, 1, 3, 4 and never the cells 2 (an INTERIOR hole) or 5 (the TAIL, past the scratch image `3 * 1 + 1 + 1 = 5`).
Every uncovered cell holds the sort's `0_K` (`-inf` for max-plus, `+inf` for min-plus, `0` for Boolean), tail
included. The expected cells come from an independent plain-Python model of the recurrence (not from the
evaluators), so these pins can fail when ALL legs agree on a wrong answer: the tail cell 5 of a max-plus state
read `0` while the reference and both plans agreed, because the scratch was allocated at its derived extent 5
and the commit's out-of-range read pads a plain `0`. -/

def tsNegInf : Float := -1.0 / 0.0
def tsPosInf : Float := 1.0 / 0.0
def tsIn64 : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "X" ⟨[6], #[0.5, -1, 2, 0, 1, -2]⟩
    |>.insert "W" ⟨[2, 2], #[1, 0.25, -0.5, 2]⟩ |>.insert "Wt" ⟨[2, 2], #[0.5, 1.5, -1, 0.75]⟩
def tsIn32 : NamedDenseEnv32 :=
  ({} : NamedDenseEnv32).insert "X" ⟨[6], #[0.5, -1, 2, 0, 1, -2]⟩
    |>.insert "W" ⟨[2, 2], #[1, 0.25, -0.5, 2]⟩ |>.insert "Wt" ⟨[2, 2], #[0.5, 1.5, -1, 0.75]⟩

def tropState : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 6
  axis p : ℕ = 2
  axis k : ℕ = 2
  tensor f32 X(o), W(f, k), Wt(k, f)
  tensor f32 Z(o, t), E(p, f)
  Z[o, 0] := X[o]
  E[p, f] := maxreduce(W[f, k] · Z[3 * p + k, t])
  Z[3 * p + k, t +1] := maxreduce(Wt[k, f] · E[p, f])
}
-- Donor: `tropState`, `maxreduce` -> `minreduce` throughout.
def tropStateMin : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 6
  axis p : ℕ = 2
  axis k : ℕ = 2
  tensor f32 X(o), W(f, k), Wt(k, f)
  tensor f32 Z(o, t), E(p, f)
  Z[o, 0] := X[o]
  E[p, f] := minreduce(W[f, k] · Z[3 * p + k, t])
  Z[3 * p + k, t +1] := minreduce(Wt[k, f] · E[p, f])
}
-- Donor: `tropState` over predicates (AND inside a term, OR across the contraction); `Closed` is the one
-- `f32` tensor that makes the schedule binary32 (an all-predicate program derives binary64 storage).
def boolState : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 6
  axis p : ℕ = 2
  axis k : ℕ = 2
  predicate X(o), W(f, k), Wt(k, f)
  predicate Z(o, t), E(p, f)
  tensor f32 Closed(o)
  Z[o, 0] := X[o]
  E[p, f] := W[f, k] · Z[3 * p + k, t]
  Z[3 * p + k, t +1] := Wt[k, f] · E[p, f]
  Closed[o] := Z[o, 2]
}
-- Donor: `tropState`, with a NON-neutral sum base `Y[o, f] · X[o]` under the max recurrence: the base votes
-- the real sort and the recurrence max-plus, so the state's sort is in conflict. Left unrewritten, the
-- program keeps `scanStateAlgebraMismatch` (a rewrite would feed a real scratch into a max-plus state).
def tropStateMixed : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 6
  axis p : ℕ = 2
  axis k : ℕ = 2
  tensor f32 X(o), W(f, k), Wt(k, f), Y(o, f)
  tensor f32 Z(o, t), E(p, f)
  Z[o, 0] := Y[o, f] · X[o]
  E[p, f] := maxreduce(W[f, k] · Z[3 * p + k, t])
  Z[3 * p + k, t +1] := maxreduce(Wt[k, f] · E[p, f])
}

#guard compErr tropState == none
#guard compErr tropStateMin == none
#guard compErr boolState == none
-- rows are `o`, columns `t`: cell 2 (interior) and cell 5 (tail) are `-inf` after step 0.
def tropMaxCells : Array Float :=
  #[0.5, 2.5, 5.25, -1, 1.75, 4.5, 2, tsNegInf, tsNegInf, 0, 4.5, 7.25, 1, 3.75, 6.5, -2, tsNegInf, tsNegInf]
def tropMinCells : Array Float :=
  #[0.5, -0.25, -1, -1, -1.75, -2.5, 2, tsPosInf, tsPosInf, 0, 1, 0.75, 1, 0, -0.75, -2, tsPosInf, tsPosInf]
#guard agreeOf "Z" tropState [6, 3] tropMaxCells (tropMaxCells.map Float.toFloat32) tsIn64 tsIn32
#guard agreeOf "Z" tropStateMin [6, 3] tropMinCells (tropMinCells.map Float.toFloat32) tsIn64 tsIn32

def bsIn64 : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "X" ⟨[6], #[1, 0, 0, 1, 0, 1]⟩
    |>.insert "W" ⟨[2, 2], #[1, 0, 0, 1]⟩ |>.insert "Wt" ⟨[2, 2], #[1, 0, 1, 1]⟩
def bsIn32 : NamedDenseEnv32 :=
  ({} : NamedDenseEnv32).insert "X" ⟨[6], #[1, 0, 0, 1, 0, 1]⟩
    |>.insert "W" ⟨[2, 2], #[1, 0, 0, 1]⟩ |>.insert "Wt" ⟨[2, 2], #[1, 0, 1, 1]⟩
def boolCells : Array Float := #[1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0]
/-- Binary64 plan over the decl-aware signature (a `predicate` input is `bool`; `run64` signs every input `f64`). -/
def runDecl64 (p : TLProgram) (i : NamedDenseEnv) : Option NamedDenseEnv :=
  (scheduled (as64 p)).bind fun s =>
    (InputSignature.ofDenseInputsForDecls s.decls i).toOption.bind fun sig =>
      (prepareEvalPlan s sig).toOption.bind fun pp => (runPreparedDense pp i).toOption.map (·.env)
#guard ((ref64 boolState bsIn64).bind fun e => e["Z"]?.map fun t => (t.shape, t.data.map Float.toBits),
        (runDecl64 boolState bsIn64).bind fun e => e["Z"]?.map fun t => (t.shape, t.data.map Float.toBits),
        (run32 boolState bsIn32).bind fun e => e["Z"]?.map fun t => (t.shape, t.data.map Float32.toBits)) ==
  (some ([6, 3], boolCells.map Float.toBits), some ([6, 3], boolCells.map Float.toBits),
   some ([6, 3], (boolCells.map Float.toFloat32).map Float32.toBits))

-- Donor: `boolState`, `p` widened to 3: the image `3 * p + k` reaches cell 7 of the declared extent-6 predicate state. A
-- `predicate` scratch is held to its declared extent like a `tensor` one (`scratchImageLimit`): refused on the reference
-- and on the checked plan, not silently truncated by the readers of the declared extent.
def boolStateWide : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 6
  axis p : ℕ = 3
  axis k : ℕ = 2
  predicate X(o), W(f, k), Wt(k, f)
  predicate Z(o, t), E(p, f)
  tensor f32 Closed(o)
  Z[o, 0] := X[o]
  E[p, f] := W[f, k] · Z[3 * p + k, t]
  Z[3 * p + k, t +1] := Wt[k, f] · E[p, f]
  Closed[o] := Z[o, 2]
}
def planErrDecl64 (p : TLProgram) (i : NamedDenseEnv) : Bool :=
  match (scheduled (as64 p)) with
  | none => false
  | some s => match (InputSignature.ofDenseInputsForDecls s.decls i).toOption with
    | none => false
    | some sig => (prepareEvalPlan s sig).isOk == false
#guard (refErr boolStateWide bsIn64).isSome
#guard planErrDecl64 boolStateWide bsIn64
-- the accept neighbour `boolState` prepares and runs (pinned above)
#guard !planErrDecl64 boolState bsIn64

def tsMixedIn64 : NamedDenseEnv :=
  tsIn64.insert "Y" ⟨[6, 2], #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]⟩
-- the statement is left as written, so the capability preflight still refuses its multi-axis state row ...
#guard (compErr tropStateMixed).any (fun m => (m.splitOn "multiAxisScatterLhs").length > 1)
-- ... and the reference reports the sort conflict, so the rewrite did not turn it into an accepted program.
#guard (refErr tropStateMixed tsMixedIn64).any (fun m => (m.splitOn "scanStateAlgebraMismatch").length > 1)

/-! ### Several recurrence writers to ONE scan state (slice 2)

The writers' contributions fold in the state's own sort exactly as top-level collection does (sum / max / min),
through one scratch per non-term writer and ONE commit. EVERY leg (reference, plan64, plan32) agrees on a wrong
merge (a `max` read as a sum, a tail cell padded `0` instead of `-inf`), so each pin below is computed BY HAND from
the recurrence, with the overlap cells chosen so that sum, max and min differ. -/

def gsIn64 (xs : Array Float) (extra : List (String × List Nat × Array Float)) : NamedDenseEnv :=
  extra.foldl (fun e (n, sh, d) => e.insert n ⟨sh, d⟩) (({} : NamedDenseEnv).insert "X" ⟨[xs.size], xs⟩)
def gsIn32 (xs : Array Float) (extra : List (String × List Nat × Array Float)) : NamedDenseEnv32 :=
  extra.foldl (fun e (n, sh, d) => e.insert n ⟨sh, d.map Float.toFloat32⟩)
    (({} : NamedDenseEnv32).insert "X" ⟨[xs.size], xs.map Float.toFloat32⟩)

-- (1) SUM, three writers: a multi-axis scatter `Z[p + k]`, a strided single-axis scatter `Z[2q]` (the commit reads its
-- cell 3 PAST the image 0..2, which holds 0) and a carry term. `A[p, k] = [[1, 10], [2, 20], [3, 30]]`, `B = [100, 1000]`,
-- `Z0 = [1, 2, 3, 4]`. Step 1, `Z[o] = S1[o] + S2[o] + Z0[o]` with S1 = [1, 14, 49, 90] (cells 1 and 2 are overlaps:
-- 10 + 4 = 14, 40 + 9 = 49), S2 = [200, 0, 4000, 0]: Z1 = [202, 16, 4052, 94]. Step 2: S1 = [202, 2052, 12476, 121560],
-- S2 = [1600, 0, 94000, 0]: Z2 = [2004, 2068, 110528, 121654].
def grpSum : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  tensor f32 Z(o, t), X(o), A(p, k), B(q)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := A[p, k] · Z[p, t]
  Z[2 * q, t +1] := B[q] · Z[2 * q + 1, t]
  Z[o, t +1] := Z[o, t]
}
def grpSumX : Array Float := #[1, 2, 3, 4]
def grpSumExtra : List (String × List Nat × Array Float) :=
  [("A", [3, 2], #[1, 10, 2, 20, 3, 30]), ("B", [2], #[100, 1000])]
def grpSumCells : Array Float :=
  #[1, 202, 2004, 2, 16, 2068, 3, 4052, 110528, 4, 94, 121654]
#guard compErr grpSum == none
#guard agreeOf "Z" grpSum [4, 3] grpSumCells (grpSumCells.map Float.toFloat32)
  (gsIn64 grpSumX grpSumExtra) (gsIn32 grpSumX grpSumExtra)

-- (2) MAX-PLUS, two writers, no carry: `Z[p + k] = max(A[p, k] + Z[p])` and `Z[2q + 1] = max(B[q] + Z[q])`. `A = [[0.5, 1], [2, 0.25]]`,
-- `B = [10, 20]`, `Z0 = [0, 1, 2, 3, 4]`. The writers overlap at cell 1 (max(3, 10) = 10 at step 1, max(12, 10.5) = 12 at step 2: a sum
-- would give 13 and 22.5, a min 3 and 10.5) and cell 4 is covered by NEITHER (the tail past both images): `-inf`, not `0`, and
-- its base value 4 is overwritten by the state's `0_K` at step 1. Z1 = [0.5, 10, 1.25, 21, -inf], Z2 = [1, 12, 10.25, 30, -inf].
def grpMax : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  tensor f32 Z(o, t), X(o), A(p, k), B(q)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := maxreduce(A[p, k] · Z[p, t])
  Z[2 * q + 1, t +1] := maxreduce(B[q] · Z[q, t])
}
def grpTropX : Array Float := #[0, 1, 2, 3, 4]
def grpTropExtra : List (String × List Nat × Array Float) :=
  [("A", [2, 2], #[0.5, 1, 2, 0.25]), ("B", [2], #[10, 20])]
def grpMaxCells : Array Float :=
  #[0, 0.5, 1, 1, 10, 12, 2, 1.25, 10.25, 3, 21, 30, 4, tsNegInf, tsNegInf]
#guard compErr grpMax == none
#guard agreeOf "Z" grpMax [5, 3] grpMaxCells (grpMaxCells.map Float.toFloat32)
  (gsIn64 grpTropX grpTropExtra) (gsIn32 grpTropX grpTropExtra)

-- (2b) a sort-NEUTRAL writer (`Z[2q + 1] := Z[q]`: one read factor, default `sum` annotation) through its scratch in a max-plus group: the
-- scratch must carry the STATE's sort (`max`), or its uncovered cells would pad `0` (real) instead of `-inf`. `q` is pinned to 2 so the
-- writer is bounded. `A`, `Z0` as in (2). Step 1: W1 = [0.5, 3, 1.25], copy = cells 1, 3 take Z0[0] = 0, Z0[1] = 1: Z1 = [0.5, 3, 1.25, 1, -inf].
-- Step 2: W1 = [1, 5, 3.25], copy = Z1[0] = 0.5 (cell 1), Z1[1] = 3 (cell 3): Z2 = [1, 5, 3.25, 3, -inf]. Cell 4 is `-inf`, not 0.
def grpMaxNeutral : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  axis q : ℕ = 2
  tensor f32 Z(o, t), X(o), A(p, k)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := maxreduce(A[p, k] · Z[p, t])
  Z[2 * q + 1, t +1] := Z[q, t]
}
def grpMaxNeutralCells : Array Float :=
  #[0, 0.5, 1, 1, 3, 5, 2, 1.25, 3.25, 3, 1, 3, 4, tsNegInf, tsNegInf]
#guard compErr grpMaxNeutral == none
#guard agreeOf "Z" grpMaxNeutral [5, 3] grpMaxNeutralCells (grpMaxNeutralCells.map Float.toFloat32)
  (gsIn64 grpTropX [("A", [2, 2], #[0.5, 1, 2, 0.25])]) (gsIn32 grpTropX [("A", [2, 2], #[0.5, 1, 2, 0.25])])

-- (2c) a sort-NEUTRAL base with an annotation of ANOTHER sort (`Z[o, 0] := minreduce(X[o])`, a plain copy) under a ONE-writer max-plus state: the base abstains
-- from the vote, so the state is max-plus. After the rewrite the commit is a single scratch read, hence neutral too, and both writers of `Z` are neutral: the
-- neutral base must adopt the group's `max`, or the fallback vote sees `min` against `max` and raises `scanStateAlgebraMismatch`. `A`, `Z0` as in (2).
-- Step 1: [0.5, 3, 1.25, -inf, -inf]; step 2: [1, 5, 3.25, -inf, -inf] (cells 3 and 4 are never covered).
def grpMaxMinBase : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  tensor f32 Z(o, t), X(o), A(p, k)
  Z[o, 0] := minreduce(X[o])
  Z[p + k, t +1] := maxreduce(A[p, k] · Z[p, t])
}
def grpMaxMinBaseCells : Array Float :=
  #[0, 0.5, 1, 1, 3, 5, 2, 1.25, 3.25, 3, tsNegInf, tsNegInf, 4, tsNegInf, tsNegInf]
#guard compErr grpMaxMinBase == none
#guard agreeOf "Z" grpMaxMinBase [5, 3] grpMaxMinBaseCells (grpMaxMinBaseCells.map Float.toFloat32)
  (gsIn64 grpTropX [("A", [2, 2], #[0.5, 1, 2, 0.25])]) (gsIn32 grpTropX [("A", [2, 2], #[0.5, 1, 2, 0.25])])

-- (2d) max-plus group with a CARRY term, listed FIRST (the commit's slots come from the first writer): `Z[o] = max(.., Z[o])`. `A`, `B`, `Z0` as in
-- (2). Step 1: the images give [0.5, 10, 1.25, 21, -inf] and the carry Z0 = [0, 1, 2, 3, 4]: Z1 = [0.5, 10, 2, 21, 4]. Step 2: the images give
-- [1, 12, 10.25, 30, -inf] (cell 1: max(12, 10.5)) and the carry Z1: Z2 = [1, 12, 10.25, 30, 4]. A carry not folded by max would change cell 4 (a 4 survives only through the carry) or cell 2 (2, not 1.25).
def grpMaxCarry : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  tensor f32 Z(o, t), X(o), A(p, k), B(q)
  Z[o, 0] := X[o]
  Z[o, t +1] := Z[o, t]
  Z[p + k, t +1] := maxreduce(A[p, k] · Z[p, t])
  Z[2 * q + 1, t +1] := maxreduce(B[q] · Z[q, t])
}
def grpMaxCarryCells : Array Float :=
  #[0, 0.5, 1, 1, 10, 12, 2, 2, 10.25, 3, 21, 30, 4, 4, 4]
#guard compErr grpMaxCarry == none
#guard agreeOf "Z" grpMaxCarry [5, 3] grpMaxCarryCells (grpMaxCarryCells.map Float.toFloat32)
  (gsIn64 grpTropX grpTropExtra) (gsIn32 grpTropX grpTropExtra)

-- (2e) TWO states in one scan, each with its own group (the rewrite's bookkeeping across groups): `Z` is a scatter plus a carry, `Y` a scatter plus an
-- EXTERNAL term. `A = [[1, 10], [2, 20]]`, `Z0 = [1, 2, 3]`, `Y0 = [1, 1, 1]`, `U[o, t] = 100 * 10^o * (t + 1)`. Z: step 1 = S + Z0 with S = [1, 14, 40]: [2, 16, 43];
-- step 2 with S = [2, 52, 320]: [4, 68, 363]. Y: step 1 S = [1, 12, 20], + U[., 0] = [100, 1000, 10000]: [101, 1012, 10020]; step 2 S = [101, 3034, 20240],
-- + U[., 1] = [200, 2000, 20000]: [301, 5034, 40240].
def grpTwoStates : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f32 Z(o, t), Y(o, t), X(o), V(o), A(p, k), U(o, t)
  Z[o, 0] := X[o]
  Y[o, 0] := V[o]
  Z[p + k, t +1] := A[p, k] · Z[p, t]
  Y[p + k, t +1] := A[p, k] · Y[p, t]
  Z[o, t +1] := Z[o, t]
  Y[o, t +1] := U[o, t]
}
def grpTwoX : Array Float := #[1, 2, 3]
def grpTwoExtra : List (String × List Nat × Array Float) :=
  [("V", [3], #[1, 1, 1]), ("A", [2, 2], #[1, 10, 2, 20]),
   ("U", [3, 3], #[100, 200, 300, 1000, 2000, 3000, 10000, 20000, 30000])]
def grpTwoZ : Array Float := #[1, 2, 4, 2, 16, 68, 3, 43, 363]
def grpTwoY : Array Float := #[1, 101, 301, 1, 1012, 5034, 1, 10020, 40240]
#guard compErr grpTwoStates == none
#guard agreeOf "Z" grpTwoStates [3, 3] grpTwoZ (grpTwoZ.map Float.toFloat32)
  (gsIn64 grpTwoX grpTwoExtra) (gsIn32 grpTwoX grpTwoExtra)
#guard agreeOf "Y" grpTwoStates [3, 3] grpTwoY (grpTwoY.map Float.toFloat32)
  (gsIn64 grpTwoX grpTwoExtra) (gsIn32 grpTwoX grpTwoExtra)

-- (2f) BOOLEAN group (AND inside a term, OR across the fold): `Z[p + k] = OR_{p+k=o} A[p, k] AND Z[p]` and `Z[2q + 1] = B[q] AND Z[q]`, o = 5,
-- `A = [[1, 0], [1, 1]]`, `B = [1, 0]`, `Z0 = [1, 0, 1, 0, 0]`. Step 1: W1 = [1, 0, 0], W2 = cell 1: 1, cell 3: 0, so Z1 = [1, 1, 0, 0, 0] (the OVERLAP at cell 1
-- is 0 OR 1 = 1: an AND of the writers would give 0). Step 2: W1 = [1, 1, 1], W2 = cell 1: 1, cell 3: 0: Z2 = [1, 1, 1, 0, 0] (cells 3 and 4 never covered: false).
-- `Closed` is the one `f32` tensor that makes the schedule binary32, as in `boolState`.
def boolGroup : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  predicate X(o), A(p, k), B(q)
  predicate Z(o, t)
  tensor f32 Closed(o)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := A[p, k] · Z[p, t]
  Z[2 * q + 1, t +1] := B[q] · Z[q, t]
  Closed[o] := Z[o, 2]
}
def bgIn64 : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "X" ⟨[5], #[1, 0, 1, 0, 0]⟩
    |>.insert "A" ⟨[2, 2], #[1, 0, 1, 1]⟩ |>.insert "B" ⟨[2], #[1, 0]⟩
def bgIn32 : NamedDenseEnv32 :=
  ({} : NamedDenseEnv32).insert "X" ⟨[5], #[1, 0, 1, 0, 0]⟩
    |>.insert "A" ⟨[2, 2], #[1, 0, 1, 1]⟩ |>.insert "B" ⟨[2], #[1, 0]⟩
def bgCells : Array Float := #[1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0]
#guard compErr boolGroup == none
#guard ((ref64 boolGroup bgIn64).bind fun e => e["Z"]?.map fun t => (t.shape, t.data.map Float.toBits),
        (runDecl64 boolGroup bgIn64).bind fun e => e["Z"]?.map fun t => (t.shape, t.data.map Float.toBits),
        (run32 boolGroup bgIn32).bind fun e => e["Z"]?.map fun t => (t.shape, t.data.map Float32.toBits)) ==
  (some ([5, 3], bgCells.map Float.toBits), some ([5, 3], bgCells.map Float.toBits),
   some ([5, 3], (bgCells.map Float.toFloat32).map Float32.toBits))

-- (3) MIN-PLUS, the same program with `minreduce`: step 1 the overlap cell 1 is min(1, 10) = 1, step 2 min(1.5, 10.5) = 1.5;
-- the uncovered cell 4 is `+inf`. Z1 = [0.5, 1, 1.25, 21, +inf], Z2 = [1, 1.5, 1.25, 21, +inf].
def grpMin : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  tensor f32 Z(o, t), X(o), A(p, k), B(q)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := minreduce(A[p, k] · Z[p, t])
  Z[2 * q + 1, t +1] := minreduce(B[q] · Z[q, t])
}
def grpMinCells : Array Float :=
  #[0, 0.5, 1, 1, 1, 1.5, 2, 1.25, 1.25, 3, 21, 21, 4, tsPosInf, tsPosInf]
#guard compErr grpMin == none
#guard agreeOf "Z" grpMin [5, 3] grpMinCells (grpMinCells.map Float.toFloat32)
  (gsIn64 grpTropX grpTropExtra) (gsIn32 grpTropX grpTropExtra)

-- (4) TERMS: a multi-axis scatter, an EXTERNAL-only identity-row writer `U[o, t]` and a contraction `Y[o, g] · Z[g, t]`, the
-- last two merged as commit terms (only the scatter gets a scratch). `A = [[1, 10], [2, 20]]`, `Y = [[1, 1, 0], [0, 2, 0], [1, 0, 3]]`,
-- `U[o, t] = 100 * 10^o * (t + 1)`, `Z0 = [1, 2, 3]`. Step 1: S = [1, 14, 40], Y·Z0 = [3, 4, 10], U = [100, 1000, 10000]: Z1 = [104, 1018, 10050].
-- Step 2: S = [104, 3076, 20360], Y·Z1 = [1122, 2036, 30254], U = [200, 2000, 20000]: Z2 = [1426, 7112, 70614].
def grpTerms : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f32 Z(o, t), X(o), A(p, k), Y(o, g), U(o, t)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := A[p, k] · Z[p, t]
  Z[o, t +1] := U[o, t]
  Z[o, t +1] := Y[o, g] · Z[g, t]
}
def grpTermsX : Array Float := #[1, 2, 3]
def grpTermsExtra : List (String × List Nat × Array Float) :=
  [("A", [2, 2], #[1, 10, 2, 20]), ("Y", [3, 3], #[1, 1, 0, 0, 2, 0, 1, 0, 3]),
   ("U", [3, 3], #[100, 200, 300, 1000, 2000, 3000, 10000, 20000, 30000])]
def grpTermsCells : Array Float := #[1, 104, 1426, 2, 1018, 7112, 3, 10050, 70614]
#guard compErr grpTerms == none
#guard agreeOf "Z" grpTerms [3, 3] grpTermsCells (grpTermsCells.map Float.toFloat32)
  (gsIn64 grpTermsX grpTermsExtra) (gsIn32 grpTermsX grpTermsExtra)

-- (5) a NONLINEAR identity-row writer goes through a plain scratch, never a commit term (the nonlinearity must not wrap the
-- scatter): `relu(Y·Z)` is applied to the contraction alone. `Y = [[1, -1, 0], [0, -2, 0], [1, 0, 3]]`, `Z0 = [1, 2, 3]`.
-- Step 1: S = [1, 14, 40], relu(Y·Z0) = relu([-1, -4, 10]) = [0, 0, 10]: Z1 = [1, 14, 50] (relu over the whole commit would give
-- [0, 10, 50]). Step 2: S = [1, 38, 280], relu(Y·Z1) = relu([-13, -28, 151]) = [0, 0, 151]: Z2 = [1, 38, 431].
def grpNonlin : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f32 Z(o, t), X(o), A(p, k), Y(o, g)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := A[p, k] · Z[p, t]
  Z[o, t +1] := relu(Y[o, g] · Z[g, t])
}
def grpNonlinExtra : List (String × List Nat × Array Float) :=
  [("A", [2, 2], #[1, 10, 2, 20]), ("Y", [3, 3], #[1, -1, 0, 0, -2, 0, 1, 0, 3])]
def grpNonlinCells : Array Float := #[1, 1, 1, 2, 14, 38, 3, 50, 431]
#guard compErr grpNonlin == none
#guard agreeOf "Z" grpNonlin [3, 3] grpNonlinCells (grpNonlinCells.map Float.toFloat32)
  (gsIn64 grpTermsX grpNonlinExtra) (gsIn32 grpTermsX grpNonlinExtra)

-- (6) the refusals stay refusals. A mixed-sort group (max-plus scatter + SUM contraction) is not rewritten: the reference reports the
-- sort conflict and the preflight the surviving multi-axis state row.
def grpMixed : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f32 Z(o, t), X(o), A(p, k), Y(o, g)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := maxreduce(A[p, k] · Z[p, t])
  Z[o, t +1] := Y[o, g] · Z[g, t]
}
#guard (compErr grpMixed).any (fun m => (m.splitOn "multiAxisScatterLhs").length > 1)
#guard (refErr grpMixed (gsIn64 grpTermsX grpNonlinExtra)).any
  (fun m => (m.splitOn "scanStateAlgebraMismatch").length > 1)
-- An EXTERNAL-only scatter writer in a group: its scratch stays in the scan body, so the group is rewritten whole.
-- `A = [[1, 10], [2, 20]]`, `X = [1, 2, 3, 4]`, `V[p, k, t] = (2p + k + 1) * 100 * (t + 1)`. Step 1: A-scatter = [1, 14, 40, 0],
-- V-scatter (cells p + k) = [100, 500, 400, 0]: Z1 = [101, 514, 440, 0]. Step 2: A-scatter = [101, 2038, 10280, 0],
-- V-scatter = [200, 1000, 800, 0]: Z2 = [301, 3038, 11080, 0].
def grpExtScatter : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  tensor f32 Z(o, t), X(o), A(p, k), V(p, k, t)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := A[p, k] · Z[p, t]
  Z[p + k, t +1] := V[p, k, t]
}
def grpExtExtra : List (String × List Nat × Array Float) :=
  [("A", [2, 2], #[1, 10, 2, 20]),
   ("V", [2, 2, 3], #[100, 200, 300, 200, 400, 600, 300, 600, 900, 400, 800, 1200])]
def grpExtCells : Array Float := #[1, 101, 301, 2, 514, 3038, 3, 440, 11080, 4, 0, 0]
#guard compErr grpExtScatter == none
#guard agreeOf "Z" grpExtScatter [4, 3] grpExtCells (grpExtCells.map Float.toFloat32)
  (gsIn64 #[1, 2, 3, 4] grpExtExtra) (gsIn32 #[1, 2, 3, 4] grpExtExtra)
-- A NONLINEAR external-only identity-row writer beside a scatter writer: `relu` wraps `U` alone, never the commit. `A = [[1, -10], [2, -20]]`,
-- `X = [1, 2, 3]`, `U[o, t]` rows `[5, -5, 7]`, `[-6, 6, -1]`, `[0, 2, -3]`. Step 1: scatter = [1, -6, -40], relu(U[., 0]) = [5, 0, 0]:
-- Z1 = [6, -6, -40]. Step 2: scatter = [6, -72, 120], relu(U[., 1]) = [0, 6, 2]: Z2 = [6, -66, 122] (relu over the whole commit would clamp them).
def grpExtNonlin : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f32 Z(o, t), X(o), A(p, k), U(o, t)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := A[p, k] · Z[p, t]
  Z[o, t +1] := relu(U[o, t])
}
def grpExtNonlinExtra : List (String × List Nat × Array Float) :=
  [("A", [2, 2], #[1, -10, 2, -20]), ("U", [3, 3], #[5, -5, 7, -6, 6, -1, 0, 2, -3])]
def grpExtNonlinCells : Array Float := #[1, 6, 6, 2, -6, -66, 3, -40, 122]
#guard compErr grpExtNonlin == none
#guard agreeOf "Z" grpExtNonlin [3, 3] grpExtNonlinCells (grpExtNonlinCells.map Float.toFloat32)
  (gsIn64 #[1, 2, 3] grpExtNonlinExtra) (gsIn32 #[1, 2, 3] grpExtNonlinExtra)

/-! ### Scatter into a scan state, slice 3: the repeated-axis state row

`Z[2*j, j, t +1] := V[j] · Z[2*j, j, t]` names the axis `j` in two slots, a diagonal placement. The reference has always
admitted it; the plan refused it (`duplicateAxisInLhs` on the state row) although a SCRATCH scatter admits the diagonal.
`desugarStateScatter` now rewrites it onto a scratch scatter plus a commit, like a multi-axis row. Every expected cell is computed
BY HAND (all legs agree on a wrong merge or hoist): the cells off the diagonal image are the sort's `0_K` from step 1 on. -/

/-- `Z(o = 4, d = 2, t)`, `X[o, d] = 2o + d + 1`, `V = [10, 100]`: only `(0, 0)` and `(2, 1)` are written. Step 1 =
`10 * X[0,0]` = 10 and `100 * X[2,1]` = 600, step 2 = 100 and 60000; everything else is 0 from step 1 on. -/
def diagStrided : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis d : ℕ = 2
  tensor f32 Z(o, d, t), X(o, d), V(j)
  Z[o, d, 0] := X[o, d]
  Z[2 * j, j, t +1] := V[j] · Z[2 * j, j, t]
}
def diagStridedExtra : List (String × List Nat × Array Float) :=
  [("X", [4, 2], #[1, 2, 3, 4, 5, 6, 7, 8]), ("V", [2], #[10, 100])]
def diagStridedCells : Array Float :=
  #[1, 10, 100, 2, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0, 0, 6, 600, 60000, 7, 0, 0, 8, 0, 0]
#guard compErr diagStrided == none
#guard agreeOf "Z" diagStrided [4, 2, 3] diagStridedCells (diagStridedCells.map Float.toFloat32)
  (gsIn64 #[] diagStridedExtra) (gsIn32 #[] diagStridedExtra)

/-- The plain diagonal `Z[j, j, t +1]` on `Z(o = 2, d = 2, t)`, `X = [[1, 2], [3, 4]]`, `V = [10, 100]`: step 1 diagonal
= [10, 400], step 2 = [100, 40000]. -/
def diagPlain : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  axis d : ℕ = 2
  tensor f32 Z(o, d, t), X(o, d), V(j)
  Z[o, d, 0] := X[o, d]
  Z[j, j, t +1] := V[j] · Z[j, j, t]
}
def diagPlainExtra : List (String × List Nat × Array Float) :=
  [("X", [2, 2], #[1, 2, 3, 4]), ("V", [2], #[10, 100])]
def diagPlainCells : Array Float := #[1, 10, 100, 2, 0, 0, 3, 0, 0, 4, 400, 40000]
#guard compErr diagPlain == none
#guard agreeOf "Z" diagPlain [2, 2, 3] diagPlainCells (diagPlainCells.map Float.toFloat32)
  (gsIn64 #[] diagPlainExtra) (gsIn32 #[] diagPlainExtra)

/-- The same diagonal driven only by an EXTERNAL `U[j, t]` (`extOnly`'s case, on a repeated-axis row): `U = [[10, 20, 30],
[100, 200, 300]]`, step 1 diagonal = [10, 100], step 2 = [20, 200]. -/
def diagExt : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  axis d : ℕ = 2
  tensor f32 Z(o, d, t), X(o, d), U(j, t)
  Z[o, d, 0] := X[o, d]
  Z[j, j, t +1] := U[j, t]
}
def diagExtExtra : List (String × List Nat × Array Float) :=
  [("X", [2, 2], #[1, 2, 3, 4]), ("U", [2, 3], #[10, 20, 30, 100, 200, 300])]
def diagExtCells : Array Float := #[1, 10, 20, 2, 0, 0, 3, 0, 0, 4, 100, 200]
#guard compErr diagExt == none
#guard agreeOf "Z" diagExt [2, 2, 3] diagExtCells (diagExtCells.map Float.toFloat32)
  (gsIn64 #[] diagExtExtra) (gsIn32 #[] diagExtExtra)

/-- A repeated-axis writer in a GROUP, beside an identity-row carry (a commit TERM): `Z1 = diag(V · Z0) + Z0`, so step 1 =
[[11, 2], [3, 404]], step 2 = [[121, 2], [3, 40804]]. -/
def diagGroup : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  axis d : ℕ = 2
  tensor f32 Z(o, d, t), X(o, d), V(j)
  Z[o, d, 0] := X[o, d]
  Z[j, j, t +1] := V[j] · Z[j, j, t]
  Z[o, d, t +1] := Z[o, d, t]
}
def diagGroupCells : Array Float := #[1, 11, 121, 2, 2, 2, 3, 3, 3, 4, 404, 40804]
#guard compErr diagGroup == none
#guard agreeOf "Z" diagGroup [2, 2, 3] diagGroupCells (diagGroupCells.map Float.toFloat32)
  (gsIn64 #[] diagPlainExtra) (gsIn32 #[] diagPlainExtra)

/-- Max-plus and min-plus: the off-diagonal cells are `-inf` / `+inf` from step 1 on (the sort's `0_K`), the diagonal adds `V`:
`X = [[1, 2], [3, 4]]`, `V = [10, 100]`; step 1 diagonal = [11, 104], step 2 = [21, 204]. -/
def diagMax : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  axis d : ℕ = 2
  tensor f32 Z(o, d, t), X(o, d), V(j)
  Z[o, d, 0] := X[o, d]
  Z[j, j, t +1] := maxreduce(V[j] · Z[j, j, t])
}
def diagMaxCells : Array Float :=
  #[1, 11, 21, 2, tsNegInf, tsNegInf, 3, tsNegInf, tsNegInf, 4, 104, 204]
#guard compErr diagMax == none
#guard agreeOf "Z" diagMax [2, 2, 3] diagMaxCells (diagMaxCells.map Float.toFloat32)
  (gsIn64 #[] diagPlainExtra) (gsIn32 #[] diagPlainExtra)
def diagMin : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  axis d : ℕ = 2
  tensor f32 Z(o, d, t), X(o, d), V(j)
  Z[o, d, 0] := X[o, d]
  Z[j, j, t +1] := minreduce(V[j] · Z[j, j, t])
}
def diagMinCells : Array Float :=
  #[1, 11, 21, 2, tsPosInf, tsPosInf, 3, tsPosInf, tsPosInf, 4, 104, 204]
#guard compErr diagMin == none
#guard agreeOf "Z" diagMin [2, 2, 3] diagMinCells (diagMinCells.map Float.toFloat32)
  (gsIn64 #[] diagPlainExtra) (gsIn32 #[] diagPlainExtra)

-- A repeated-axis BASE row stays refused (the base is not rewritten; the plan's `duplicateAxisInLhs` on a base block). Out of scope.
def diagBase : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  axis d : ℕ = 2
  tensor f32 Z(o, d, t), X(o, d), V(j)
  Z[j, j, 0] := V[j]
  Z[o, d, t +1] := Z[o, d, t]
}
#guard (planErr64 diagBase (gsIn64 #[] diagPlainExtra)).any (·.isSome)
#guard (planErr32 diagBase (gsIn32 #[] diagPlainExtra)).any (·.isSome)


-- A zero coefficient names no axis: `Z[0 * j + k, j, t +1]` places `k` and `j`, so it is not a diagonal and is NOT rewritten (see
-- `StateScatterTest`, `zeroCoeff`); it is `Z'[o, d] = V[d, o] · Z[o, d]`. By hand (`X = [[1, 2], [3, 4]]`, `V[j, k] = [[10, 20], [30, 40]]`):
-- step 1 = [[10, 60], [60, 160]], step 2 = [[100, 1800], [1200, 6400]].
def zeroCoeffRow : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  axis d : ℕ = 2
  tensor f32 Z(o, d, t), X(o, d), V(j, k)
  Z[o, d, 0] := X[o, d]
  Z[0 * j + k, j, t +1] := V[j, k] · Z[k, j, t]
}
def zeroCoeffExtra : List (String × List Nat × Array Float) :=
  [("X", [2, 2], #[1, 2, 3, 4]), ("V", [2, 2], #[10, 20, 30, 40])]
def zeroCoeffCells : Array Float := #[1, 10, 100, 2, 60, 1800, 3, 60, 1200, 4, 160, 6400]
#guard compErr zeroCoeffRow == none
#guard agreeOf "Z" zeroCoeffRow [2, 2, 3] zeroCoeffCells (zeroCoeffCells.map Float.toFloat32)
  (gsIn64 #[] zeroCoeffExtra) (gsIn32 #[] zeroCoeffExtra)

/-! ### Several SINGLE-axis recurrence writers to one scan state (the group trigger)

A carry plus shifted rows (`Z[1 * q + 1, t +1]`), or a nonlinear writer beside a strided one, was refused (`duplicateStateResult`) before
the group trigger covered it. Every leg shares the one pipeline, so each pin is computed independently, by a plain numpy model of the
recurrence (not the pipeline). Cells are `[o, t]` row-major. -/

-- (G1) SUM, CTC-style: a carry `E[o, t] · Z[o, t]` and two shifted rows (shift 1 over `q < 4`, shift 2 over `r < 3`), o = 5.
-- `Z0 = [1, 2, 3, 4, 5]`, `E[o, t]` as below, `M1 = [1, 10, 100, 1000]`, `M2 = [2, 20, 200]`. Step 1: carry = E[., 0] Z0 = [1, 4, 3, 12, 5];
-- shift 1 adds M1[q] E[q+1, 0] Z0[q] at cell q+1 = [2, 20, 900, 4000] (cells 1..4); shift 2 adds M2[r] E[r+2, 0] Z0[r] at cell r+2 = [2, 120, 600]
-- (cells 2..4): Z1 = [1, 6, 25, 1032, 4605]. Z2 = [2, 7, 87, 3652, 2083210] likewise. A dropped `U` writer changes every cell except row o2 (`U` is zero there) and t = 0; a doubled carry changes every t >= 1 cell.
def shiftSum : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  tensor f32 Z(o, t), X(o), E(o, t), M1(q), M2(r)
  Z[o, 0] := X[o]
  Z[o, t +1] := E[o, t] · Z[o, t]
  Z[1 * q + 1, t +1] := M1[q] · E[1 * q + 1, t] · Z[q, t]
  Z[1 * r + 2, t +1] := M2[r] · E[1 * r + 2, t] · Z[r, t]
}
def shiftSumExtra : List (String × List Nat × Array Float) :=
  [("E", [5, 3], #[1, 2, 1, 2, 1, 1, 1, 1, 2, 3, 1, 1, 1, 2, 1]),
   ("M1", [4], #[1, 10, 100, 1000]), ("M2", [3], #[2, 20, 200])]
def shiftSumCells : Array Float := #[1, 1, 2, 2, 6, 7, 3, 25, 87, 4, 1032, 3652, 5, 4605, 2083210]
#guard compErr shiftSum == none
#guard agreeOf "Z" shiftSum [5, 3] shiftSumCells (shiftSumCells.map Float.toFloat32)
  (gsIn64 #[1, 2, 3, 4, 5] shiftSumExtra) (gsIn32 #[1, 2, 3, 4, 5] shiftSumExtra)

-- (G2) MAX-PLUS / MIN-PLUS, two shifted rows and NO carry, o = 6: `Z[q + 1] = max(M1[q] + Z[q])` (cells 1..3) and `Z[r + 3] = max(M2[r] + Z[r])` (cells
-- 3..5). `Z0 = [0, 1, 2, 3, 4, 5]`, `M1 = [0.5, 2, 0.25]`, `M2 = [10, 20, 5]`. Cell 0 is covered by NEITHER writer (`-inf` / `+inf`, the sort's `0_K`, from
-- step 1 on, not the base value) and cell 3 is an overlap (step 1: max(2.25, 10) = 10, min = 2.25; a sum would give 12.25).
-- Z1 = [-inf, 0.5, 3, 10, 21, 7] (min: cell 3 = 2.25), Z2 = [-inf, -inf, 2.5, 3.25, 20.5, 8] (min: cell 3 = 3.25, the first two cells `+inf`).
def shiftTrop2Max : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 6
  tensor f32 Z(o, t), X(o), M1(q), M2(r)
  Z[o, 0] := X[o]
  Z[1 * q + 1, t +1] := maxreduce(M1[q] · Z[q, t])
  Z[1 * r + 3, t +1] := maxreduce(M2[r] · Z[r, t])
}
def shiftTrop2Min : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 6
  tensor f32 Z(o, t), X(o), M1(q), M2(r)
  Z[o, 0] := X[o]
  Z[1 * q + 1, t +1] := minreduce(M1[q] · Z[q, t])
  Z[1 * r + 3, t +1] := minreduce(M2[r] · Z[r, t])
}
def shiftTrop2X : Array Float := #[0, 1, 2, 3, 4, 5]
def shiftTrop2Extra : List (String × List Nat × Array Float) :=
  [("M1", [3], #[0.5, 2, 0.25]), ("M2", [3], #[10, 20, 5])]
def shiftTrop2MaxCells : Array Float :=
  #[0, tsNegInf, tsNegInf, 1, 0.5, tsNegInf, 2, 3, 2.5, 3, 10, 3.25, 4, 21, 20.5, 5, 7, 8]
def shiftTrop2MinCells : Array Float :=
  #[0, tsPosInf, tsPosInf, 1, 0.5, tsPosInf, 2, 3, 2.5, 3, 2.25, 3.25, 4, 21, 20.5, 5, 7, 8]
#guard compErr shiftTrop2Max == none
#guard agreeOf "Z" shiftTrop2Max [6, 3] shiftTrop2MaxCells (shiftTrop2MaxCells.map Float.toFloat32)
  (gsIn64 shiftTrop2X shiftTrop2Extra) (gsIn32 shiftTrop2X shiftTrop2Extra)
#guard compErr shiftTrop2Min == none
#guard agreeOf "Z" shiftTrop2Min [6, 3] shiftTrop2MinCells (shiftTrop2MinCells.map Float.toFloat32)
  (gsIn64 shiftTrop2X shiftTrop2Extra) (gsIn32 shiftTrop2X shiftTrop2Extra)

-- (G3) a NONLINEAR identity-row writer beside a strided one: `Z[o] = relu(Y[o, g] Z[g]) + B[q] Z[q]` placed at `2q + 1`. The relu wraps the
-- contraction only, not the scatter. `Z0 = [1, 2, 3, 4, 5]`, `B = [10, 100]`. Step 1: `Y Z0 = [-1, -4, 3, 3, 5]`, relu = [0, 0, 3, 3, 5], scatter adds
-- 10 * Z0[0] at cell 1 and 100 * Z0[1] at cell 3: Z1 = [0, 10, 3, 203, 5] (a missing relu would leave -1, -4). Step 2: `Y Z1 = [-10, 4, 3, 203, 5]`,
-- relu = [0, 4, 3, 203, 5], scatter adds 10 * Z1[0] = 0 and 100 * Z1[1] = 1000: Z2 = [0, 4, 3, 1203, 5].
-- Z[o, t]: o0 = [1, 0, 0], o1 = [2, 10, 4], o2 = [3, 3, 3], o3 = [4, 203, 1203], o4 = [5, 5, 5].
def shiftNonlin : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  tensor f32 Z(o, t), X(o), Y(o, g), B(q)
  Z[o, 0] := X[o]
  Z[o, t +1] := relu(Y[o, g] · Z[g, t])
  Z[2 * q + 1, t +1] := B[q] · Z[q, t]
}
def shiftNonlinExtra : List (String × List Nat × Array Float) :=
  [("Y", [5, 5], #[1, -1, 0, 0, 0, 0, 1, -2, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 1]),
   ("B", [2], #[10, 100])]
def shiftNonlinCells : Array Float := #[1, 0, 0, 2, 10, 4, 3, 3, 3, 4, 203, 1203, 5, 5, 5]
#guard compErr shiftNonlin == none
#guard agreeOf "Z" shiftNonlin [5, 3] shiftNonlinCells (shiftNonlinCells.map Float.toFloat32)
  (gsIn64 #[1, 2, 3, 4, 5] shiftNonlinExtra) (gsIn32 #[1, 2, 3, 4, 5] shiftNonlinExtra)

-- (G4) an EXTERNAL-only shifted writer beside a carry: `Z[q + 1] := U[q, t]` reads no state (it sits in the scan body,
-- so `t` is bound per step, not contracted). o = 4, `Z0 = [1, 2, 3, 4]`, `E[o, t]` as below, `U[q, t] = 100 * 10^q * (t + 1)`. Step 1 =
-- carry E[., 0] Z0 = [1, 2, 6, 4] + U[., 0] at cells 1..3 ([100, 1000, 10000]) = Z1 = [1, 102, 1006, 10004] (a hoisted `t`-contracted U would give 602 at
-- cell 1). Step 2 likewise. Z[o, t] cells o0 = [1, 1, 2], o1 = [2, 102, 302],
-- o2 = [3, 1006, 3006], o3 = [4, 10004, 30004].
def shiftExt : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  tensor f32 Z(o, t), X(o), E(o, t), U(q, t)
  Z[o, 0] := X[o]
  Z[o, t +1] := E[o, t] · Z[o, t]
  Z[1 * q + 1, t +1] := U[q, t]
}
def shiftExtExtra : List (String × List Nat × Array Float) :=
  [("E", [4, 3], #[1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1]),
   ("U", [3, 3], #[100, 200, 300, 1000, 2000, 3000, 10000, 20000, 30000])]
def shiftExtCells : Array Float := #[1, 1, 2, 2, 102, 302, 3, 1006, 3006, 4, 10004, 30004]
#guard compErr shiftExt == none
#guard agreeOf "Z" shiftExt [4, 3] shiftExtCells (shiftExtCells.map Float.toFloat32)
  (gsIn64 #[1, 2, 3, 4] shiftExtExtra) (gsIn32 #[1, 2, 3, 4] shiftExtExtra)

-- (G5) a sort-NEUTRAL shifted writer beside a max-plus carry: `Z[2q + 1] := Z[q]` (a bare read) must carry the state's `max` in its scratch, or its
-- uncovered cells would pad `0` and beat the NEGATIVE carry values (`E` is below zero). o = 5, `q = 2`, `Z0 = [0, 1, 2, 3, 4]`, `E = -5` except
-- `E[2, .] = -4`, `E[4, .] = -9`. Cell o: carry `E + Z` maxed with the copy at cells 1, 3. Z[o, t]: o0 = [0, -5, -10], o1 = [1, 0, -5],
-- o2 = [2, -2, -6], o3 = [3, 1, 0], o4 = [4, -5, -14].
def shiftNeutral : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  axis q : ℕ = 2
  tensor f32 Z(o, t), X(o), E(o, t)
  Z[o, 0] := X[o]
  Z[o, t +1] := maxreduce(E[o, t] · Z[o, t])
  Z[2 * q + 1, t +1] := Z[q, t]
}
def shiftNeutralExtra : List (String × List Nat × Array Float) :=
  [("E", [5, 3], #[-5, -5, -5, -5, -5, -5, -4, -4, -4, -5, -5, -5, -9, -9, -9])]
def shiftNeutralCells : Array Float := #[0, -5, -10, 1, 0, -5, 2, -2, -6, 3, 1, 0, 4, -5, -14]
#guard compErr shiftNeutral == none
#guard agreeOf "Z" shiftNeutral [5, 3] shiftNeutralCells (shiftNeutralCells.map Float.toFloat32)
  (gsIn64 #[0, 1, 2, 3, 4] shiftNeutralExtra) (gsIn32 #[0, 1, 2, 3, 4] shiftNeutralExtra)

-- (G6) BOOLEAN: carry `E AND Z`, OR a shifted row `M1[q] AND Z[q]` at cell q + 1. `Z0 = [1, 0, 1, 0, 0]`, `E[o, t]` as below, `M1 = [1, 0, 1, 1]`.
-- Step 1: carry E[., 0] AND Z0 = [1, 0, 0, 0, 0] OR shift cells 1 (1) and 3 (1): Z1 = [1, 1, 0, 1, 0]. Step 2: carry E[., 1] AND Z1 = [0, 1, 0, 1, 0]
-- OR shift (M1[0] Z1[0] at cell 1, M1[2] Z1[2] = 0 at cell 3, M1[3] Z1[3] = 1 at cell 4): Z2 = [0, 1, 0, 1, 1]. Z[o, t]: o0 = [1, 1, 0],
-- o1 = [0, 1, 1], o2 = [1, 0, 0], o3 = [0, 1, 1], o4 = [0, 0, 1].
def shiftBool : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  predicate X(o), E(o, t), M1(q)
  predicate Z(o, t)
  tensor f32 Closed(o)
  Z[o, 0] := X[o]
  Z[o, t +1] := E[o, t] · Z[o, t]
  Z[1 * q + 1, t +1] := M1[q] · Z[q, t]
  Closed[o] := Z[o, 2]
}
def sbIn64 : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "X" ⟨[5], #[1, 0, 1, 0, 0]⟩
    |>.insert "E" ⟨[5, 3], #[1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]⟩ |>.insert "M1" ⟨[4], #[1, 0, 1, 1]⟩
def sbIn32 : NamedDenseEnv32 :=
  ({} : NamedDenseEnv32).insert "X" ⟨[5], #[1, 0, 1, 0, 0]⟩
    |>.insert "E" ⟨[5, 3], #[1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]⟩ |>.insert "M1" ⟨[4], #[1, 0, 1, 1]⟩
def sbCells : Array Float := #[1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1]
#guard compErr shiftBool == none
#guard ((ref64 shiftBool sbIn64).bind fun e => e["Z"]?.map fun t => (t.shape, t.data.map Float.toBits),
        (runDecl64 shiftBool sbIn64).bind fun e => e["Z"]?.map fun t => (t.shape, t.data.map Float.toBits),
        (run32 shiftBool sbIn32).bind fun e => e["Z"]?.map fun t => (t.shape, t.data.map Float32.toBits)) ==
  (some ([5, 3], sbCells.map Float.toBits), some ([5, 3], sbCells.map Float.toBits),
   some ([5, 3], (sbCells.map Float.toFloat32).map Float32.toBits))

-- The neighbour that must NOT move: a LONE shifted row stays native (no group, no scratch). `Z0 = [1, 2, 3, 4]`, `M1 = [10, 20, 30]`: Z1 = [0, 10, 40, 90],
-- Z2 = [0, 0, 200, 1200] (cell 0 is never written: the sum's `0`).
def shiftOne : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  tensor f32 Z(o, t), X(o), M1(q)
  Z[o, 0] := X[o]
  Z[1 * q + 1, t +1] := M1[q] · Z[q, t]
}
def shiftOneCells : Array Float := #[1, 0, 0, 2, 10, 0, 3, 40, 200, 4, 90, 1200]
#guard compErr shiftOne == none
#guard agreeOf "Z" shiftOne [4, 3] shiftOneCells (shiftOneCells.map Float.toFloat32)
  (gsIn64 #[1, 2, 3, 4] [("M1", [3], #[10, 20, 30])]) (gsIn32 #[1, 2, 3, 4] [("M1", [3], #[10, 20, 30])])

-- Two identity-row TERM writers (no shifted, strided or nonlinear one): both backends refuse a state with two recurrence writers
-- (`duplicateStateResult`), and top-level collection sums them, so the group is rewritten to ONE commit reading the writers' terms
-- (no scratch). Pins are computed BY HAND from the recurrence (all legs share one pipeline).
-- (T1) SUM: a carry and an external read. `Z0 = [1, 2, 3, 4]`, `U[o, t]` (o x t, row-major) = [10, 20, 30 | 1, 2, 3 | 0, 0, 0 | 100, 200, 300].
-- Z1 = Z0 + U[., 0] = [11, 3, 3, 104], Z2 = Z1 + U[., 1] = [31, 5, 3, 304]. A dropped `U` writer changes every cell except row o2 (`U` is zero there) and t = 0; a doubled carry changes every t >= 1 cell.
def shiftTermsOnly : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  tensor f32 Z(o, t), X(o), U(o, t)
  Z[o, 0] := X[o]
  Z[o, t +1] := Z[o, t]
  Z[o, t +1] := U[o, t]
}
def shiftTermsExtra : List (String × List Nat × Array Float) :=
  [("U", [4, 3], #[10, 20, 30, 1, 2, 3, 0, 0, 0, 100, 200, 300])]
def shiftTermsCells : Array Float := #[1, 11, 31, 2, 3, 5, 3, 3, 3, 4, 104, 304]
#guard compErr shiftTermsOnly == none
#guard agreeOf "Z" shiftTermsOnly [4, 3] shiftTermsCells (shiftTermsCells.map Float.toFloat32)
  (gsIn64 #[1, 2, 3, 4] shiftTermsExtra) (gsIn32 #[1, 2, 3, 4] shiftTermsExtra)

-- (T2) MAX-PLUS / MIN-PLUS: `Z[o] = max(M1[o] + Z[o], U[o])` (`min` likewise). `Z0 = [0, 1, 2, 3]`, `M1 = [1, 0, -5, 10]`,
-- `U[o, t]` = [5, -1, 0 | 0, 9, 0 | 7, 7, 0 | -100, 2, 0]. max: Z1 = [max(1, 5), max(1, 0), max(-3, 7), max(13, -100)] = [5, 1, 7, 13],
-- Z2 = [max(6, -1), max(1, 9), max(2, 7), max(23, 2)] = [6, 9, 7, 23]. min: Z1 = [1, 0, -3, -100], Z2 = [-1, 0, -8, -90]. A SUM-sort merge (`·` multiplies there) would give step 1 = [5, 0, -3, -70], so cells o1-o3 separate max and min from sum.
def shiftTermsMax : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  tensor f32 Z(o, t), X(o), M1(o), U(o, t)
  Z[o, 0] := X[o]
  Z[o, t +1] := maxreduce(M1[o] · Z[o, t])
  Z[o, t +1] := maxreduce(U[o, t])
}
def shiftTermsMin : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  tensor f32 Z(o, t), X(o), M1(o), U(o, t)
  Z[o, 0] := X[o]
  Z[o, t +1] := minreduce(M1[o] · Z[o, t])
  Z[o, t +1] := minreduce(U[o, t])
}
def shiftTermsTropExtra : List (String × List Nat × Array Float) :=
  [("M1", [4], #[1, 0, -5, 10]), ("U", [4, 3], #[5, -1, 0, 0, 9, 0, 7, 7, 0, -100, 2, 0])]
def shiftTermsMaxCells : Array Float := #[0, 5, 6, 1, 1, 9, 2, 7, 7, 3, 13, 23]
def shiftTermsMinCells : Array Float := #[0, 1, -1, 1, 0, 0, 2, -3, -8, 3, -100, -90]
#guard compErr shiftTermsMax == none
#guard agreeOf "Z" shiftTermsMax [4, 3] shiftTermsMaxCells (shiftTermsMaxCells.map Float.toFloat32)
  (gsIn64 #[0, 1, 2, 3] shiftTermsTropExtra) (gsIn32 #[0, 1, 2, 3] shiftTermsTropExtra)
#guard compErr shiftTermsMin == none
#guard agreeOf "Z" shiftTermsMin [4, 3] shiftTermsMinCells (shiftTermsMinCells.map Float.toFloat32)
  (gsIn64 #[0, 1, 2, 3] shiftTermsTropExtra) (gsIn32 #[0, 1, 2, 3] shiftTermsTropExtra)

-- (T3) a CONTRACTION beside an external read (terms with different contraction axes merge into one commit): `Z[o] = Y[o, g] Z[g] + U[o]`.
-- `Z0 = [1, 2, 3]`, `Y = [1, 0, 0 | 0, 2, 0 | 1, 1, 1]`, `U[o, t]` = [10, 20, 30 | 0, 0, 0 | 1, 1, 1]. Z1 = [1, 4, 6] + [10, 0, 1] = [11, 4, 7],
-- Z2 = [11, 8, 22] + [20, 0, 1] = [31, 8, 23].
def shiftTermsContract : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f32 Z(o, t), X(o), Y(o, g), U(o, t)
  Z[o, 0] := X[o]
  Z[o, t +1] := Y[o, g] · Z[g, t]
  Z[o, t +1] := U[o, t]
}
def shiftTermsContractExtra : List (String × List Nat × Array Float) :=
  [("Y", [3, 3], #[1, 0, 0, 0, 2, 0, 1, 1, 1]), ("U", [3, 3], #[10, 20, 30, 0, 0, 0, 1, 1, 1])]
def shiftTermsContractCells : Array Float := #[1, 11, 31, 2, 4, 8, 3, 7, 23]
#guard compErr shiftTermsContract == none
#guard agreeOf "Z" shiftTermsContract [3, 3] shiftTermsContractCells (shiftTermsContractCells.map Float.toFloat32)
  (gsIn64 #[1, 2, 3] shiftTermsContractExtra) (gsIn32 #[1, 2, 3] shiftTermsContractExtra)

-- (T4) a sort-NEUTRAL carry beside a `maxreduce` external takes the state's sort (max): `Z[o] = max(Z[o], U[o])`. `Z0 = [0, 1, 2, 3]`, `U` as in (T2).
-- Z1 = [max(0, 5), max(1, 0), max(2, 7), max(3, -100)] = [5, 1, 7, 3], Z2 = [max(5, -1), max(1, 9), max(7, 7), max(3, 2)] = [5, 9, 7, 3]. A sum would give [5, 1, 9, -97] at step 1.
def shiftTermsNeutral : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  tensor f32 Z(o, t), X(o), U(o, t)
  Z[o, 0] := X[o]
  Z[o, t +1] := Z[o, t]
  Z[o, t +1] := maxreduce(U[o, t])
}
def shiftTermsNeutralExtra : List (String × List Nat × Array Float) :=
  [("U", [4, 3], #[5, -1, 0, 0, 9, 0, 7, 7, 0, -100, 2, 0])]
def shiftTermsNeutralCells : Array Float := #[0, 5, 5, 1, 1, 9, 2, 7, 7, 3, 3, 3]
#guard compErr shiftTermsNeutral == none
#guard agreeOf "Z" shiftTermsNeutral [4, 3] shiftTermsNeutralCells (shiftTermsNeutralCells.map Float.toFloat32)
  (gsIn64 #[0, 1, 2, 3] shiftTermsNeutralExtra) (gsIn32 #[0, 1, 2, 3] shiftTermsNeutralExtra)

/-! ### A source-free row in a group: refused consistently (`rewriteGroup` leaves the group as written)

`Z[0 * j, t +1]` is an `.affine` slot that names no source axis. Alone, the reference (`names no source axis`) and the plans
(`scanWriteRowNotAdmitted`) both refuse it. Beside a carry, the group trigger used to rewrite it to a scratch whose slot the plans
ACCEPTED (values equal to the constant row `Z[=0, t +1]`) while the reference still refused: a reference/plan disagreement. The group is now
left as written, so all three legs refuse it with `duplicateStateResult`, as before the trigger. The constant row `Z[=0, t +1]` is NOT
source-free (a different slot) and keeps merging. Z(o = 3, t = 3), `V = [5, 7]` (sum 12), `X = [1, 2, 3]`. -/

private def isDupResult : Option (Option PlanCompileCause) → Bool
  | some (some (.scan (.duplicateStateResult ..))) => true
  | _ => false

private def isRowNotAdmitted : Option (Option PlanCompileCause) → Bool
  | some (some (.scan (.scanWriteRowNotAdmitted ..))) => true
  | _ => false

def sfExtra : List (String × List Nat × Array Float) := [("V", [2], #[5, 7])]
def sfX : Array Float := #[1, 2, 3]

def srcFreeZero : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f32 Z(o, t), X(o), V(j)
  Z[o, 0] := X[o]
  Z[o, t +1] := Z[o, t]
  Z[0 * j, t +1] := V[j]
}
#guard (refErr srcFreeZero (gsIn64 sfX sfExtra)).any (·.startsWith "evalScan Z: recurrence statements 0 and 1 both produce")
#guard isDupResult (planErr64 srcFreeZero (gsIn64 sfX sfExtra))
#guard isDupResult (planErr32 srcFreeZero (gsIn32 sfX sfExtra))

-- The source-free writer FIRST, with a bias (`0 * j + 2`): the same refusal on every leg.
def srcFreeBias : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f32 Z(o, t), X(o), V(j)
  Z[o, 0] := X[o]
  Z[0 * j + 2, t +1] := V[j]
  Z[o, t +1] := Z[o, t]
}
#guard (refErr srcFreeBias (gsIn64 sfX sfExtra)).any (·.startsWith "evalScan Z: recurrence statements 0 and 1 both produce")
#guard isDupResult (planErr64 srcFreeBias (gsIn64 sfX sfExtra))
#guard isDupResult (planErr32 srcFreeBias (gsIn32 sfX sfExtra))

-- Several axes, every coefficient zero (`0 * j + 0 * k`), the second writer: the same refusal.
def srcFreeTwo : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f32 Z(o, t), X(o), V(j, k)
  Z[o, 0] := X[o]
  Z[o, t +1] := Z[o, t]
  Z[0 * j + 0 * k, t +1] := V[j, k]
}
def sfTwoExtra : List (String × List Nat × Array Float) := [("V", [2, 2], #[1, 2, 3, 4])]
#guard (refErr srcFreeTwo (gsIn64 sfX sfTwoExtra)).any (·.startsWith "evalScan Z: recurrence statements 0 and 1 both produce")
#guard isDupResult (planErr64 srcFreeTwo (gsIn64 sfX sfTwoExtra))
#guard isDupResult (planErr32 srcFreeTwo (gsIn32 sfX sfTwoExtra))

-- The twin that must NOT move: the CONSTANT row `Z[=0, t +1]` beside a carry merges and runs, equal on all three legs.
-- Cell 0 = 1, 1 + 12 = 13, 13 + 12 = 25 (carry plus the sum of `V`); rows 1 and 2 only carry: [1, 13, 25 | 2, 2, 2 | 3, 3, 3].
def constRowGroup : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f32 Z(o, t), X(o), V(j)
  Z[o, 0] := X[o]
  Z[o, t +1] := Z[o, t]
  Z[=0, t +1] := V[j]
}
def constRowGroupCells : Array Float := #[1, 13, 25, 2, 2, 2, 3, 3, 3]
#guard compErr constRowGroup == none
#guard agreeOf "Z" constRowGroup [3, 3] constRowGroupCells (constRowGroupCells.map Float.toFloat32)
  (gsIn64 sfX sfExtra) (gsIn32 sfX sfExtra)

-- A source-free slot in a row that ALSO needs a scratch (the multi-axis `p + k`): left as written, so every leg refuses it (the reference as a
-- source-free row; the plans refuse it too, pinned only as `isSome` since their cause here is not the group's `duplicateStateResult`).
def srcFreeBeside : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis d : ℕ = 2
  tensor f32 Z(o, d, t), X(o, d), A(p, k), V(j)
  Z[o, d, 0] := X[o, d]
  Z[p + k, 0 * j, t +1] := A[p, k] · V[j]
}
def sfBesideExtra : List (String × List Nat × Array Float) :=
  [("A", [2, 2], #[1, 2, 3, 4]), ("V", [2], #[5, 7]), ("X", [4, 2], #[1, 2, 3, 4, 5, 6, 7, 8])]
#guard (refErr srcFreeBeside (gsIn64 #[] sfBesideExtra)).any (fun m => (m.splitOn "names no source axis").length > 1)
#guard (planErr64 srcFreeBeside (gsIn64 #[] sfBesideExtra)).any (·.isSome)
#guard (planErr32 srcFreeBeside (gsIn32 #[] sfBesideExtra)).any (·.isSome)

-- A LONE source-free writer was already refused by both backends (no group): pinned so the guard is not credited with it.
def srcFreeLone : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f32 Z(o, t), X(o), V(j)
  Z[o, 0] := X[o]
  Z[0 * j, t +1] := V[j] · Z[j, t]
}
#guard (refErr srcFreeLone (gsIn64 sfX sfExtra)).any (fun m => (m.splitOn "names no source axis").length > 1)
#guard isRowNotAdmitted (planErr64 srcFreeLone (gsIn64 sfX sfExtra))
#guard isRowNotAdmitted (planErr32 srcFreeLone (gsIn32 sfX sfExtra))

/-! ### C9: no diagnostic names a generated scratch

C8b renamed the two diagnostics a state-scatter scratch raises most directly. A sweep of faulty scratch-bearing programs found
more that still showed `Z__scatter`: every scan-level error (the scan node is labelled by its first body statement, the scratch),
`unsizedAxis` (the scratch's own output axis), and the marker refusals. Every name field of every diagnostic now goes through
`renameScratch` (the whole failure is renamed once, at `evalScheduled` and `prepareEvalPlan`; the node's label is kept). The
sweep below is the contract: each program is refused by at least one backend, and no front-end, reference or plan diagnostic of it
quotes a name ending `__scatter`. -/

def sweepIn64 : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "X" ⟨[4], #[1, 2, 3, 4]⟩ |>.insert "W" ⟨[2, 2], #[1, 2, 3, 4]⟩
    |>.insert "U" ⟨[2], #[1, 2]⟩ |>.insert "Y" ⟨[4, 2], #[1, 2, 3, 4, 5, 6, 7, 8]⟩
/-- `sweepIn64` for the programs that read `X` and `Y` at two indices. -/
def sweepIn64Rank2 : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "X" ⟨[4, 2], #[1, 2, 3, 4, 5, 6, 7, 8]⟩
    |>.insert "Y" ⟨[4, 2], #[1, 2, 3, 4, 5, 6, 7, 8]⟩
def mentionsScratch (s : String) : Bool := (s.splitOn "__scatter").length > 1
def mentionsInputRank (s : String) : Bool := (s.splitOn "the supplied tensor has rank").length > 1
/-- Every diagnostic of `p` (front end, reference, checked binary64 plan) as one text. -/
def sweepText (p : TLProgram) (i : NamedDenseEnv := sweepIn64) : String :=
  s!"{compErr p} | {refErr p i} | {(planErr64 p i).map (·.map PlanCompileCause.render)}"
/-- `p` is refused somewhere, nothing it reports names a scratch, and the refusal is the program's fault, not a
    wrongly-ranked input (which would end the run before the diagnostic under test and pass vacuously). -/
def sweepClean (p : TLProgram) (i : NamedDenseEnv := sweepIn64) : Bool :=
  ((compErr p).isSome || (refErr p i).isSome || (planErr64 p i).any (·.isSome)) &&
  !mentionsScratch (sweepText p i) && !mentionsInputRank (sweepText p i)

def sweepBase : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis p : ℕ = 2
  axis k : ℕ = 2
  tensor f64 Z(o, t), X(o), W(p, k), U(p)
  Z[o, 0] := X[o]
  Z[2 * p + k, t +1] := W[p, k] · U[p]
}
-- the fault-free program is accepted by every backend: the sweep's faults are the only reason below
#guard compErr sweepBase == none && refErr sweepBase sweepIn64 == none && planErr64 sweepBase sweepIn64 == some none

-- scan-level refusals: the scan node is labelled by the scratch heading its body, and every such diagnostic quotes the label
def sweepBaseOff : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis p : ℕ = 2
  axis k : ℕ = 2
  tensor f64 Z(o, t), X(o), W(p, k), U(p)
  Z[o, 1] := X[o]
  Z[2 * p + k, t +1] := W[p, k] · U[p]
}
def sweepBaseOverlap : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis p : ℕ = 2
  axis k : ℕ = 2
  tensor f64 Z(o, t), X(o), W(p, k), U(p)
  Z[o, 0] := X[o]
  Z[o, 0] := X[o]
  Z[2 * p + k, t +1] := W[p, k] · U[p]
}
def sweepBaseReads : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis p : ℕ = 2
  axis k : ℕ = 2
  tensor f64 Z(o, t), X(o), W(p, k), U(p)
  Z[o, 0] := Z[o, 1]
  Z[2 * p + k, t +1] := W[p, k] · U[p]
}
def sweepExtent : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis p : ℕ = 2
  axis k : ℕ = 2
  tensor f64 Z(o, t), X(o), W(p, k), U(p)
  Z[2 * o, 0] := X[o]
  Z[2 * p + k, t +1] := W[p, k] · U[p]
}
-- sizing: the scratch's own output axis `q` is read nowhere (the second writer's scratch is `Z__scatter2`)
def sweepUnsized : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis p : ℕ = 2
  axis k : ℕ = 2
  tensor f64 Z(o, t), X(o), W(p, k), U(p)
  Z[o, 0] := X[o]
  Z[2 * p + q, t +1] := W[p, k] · U[p]
}
def sweepUnsized2 : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis p : ℕ = 2
  axis k : ℕ = 2
  tensor f64 Z(o, t), X(o), W(p, k), U(p)
  Z[o, 0] := X[o]
  Z[2 * p + k, t +1] := W[p, k] · U[p]
  Z[3 * p + q, t +1] := W[p, k] · U[p]
}
-- reduction markers: a nonlinear writer beside a carry gets a scratch that keeps both marked slots
def sweepMarks : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis c : ℕ = 2
  tensor f64 Z(o, c, t), X(o, c), Y(o, c)
  Z[o, c, 0] := X[o, c]
  Z[o., c., t +1] := softmax(Y[o, c])
  Z[o, c, t +1] := Z[o, c, t]
}
-- the scatter image out of range (C8b), still clean
def sweepImage : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis p : ℕ = 3
  axis k : ℕ = 2
  tensor f64 Z(o, t), X(o), W(p, k), U(p)
  Z[o, 0] := X[o]
  Z[2 * p + k, t +1] := W[p, k] · U[p]
}
#guard sweepClean sweepBaseOff
#guard sweepClean sweepBaseOverlap
#guard sweepClean sweepBaseReads
#guard sweepClean sweepExtent
#guard sweepClean sweepUnsized
#guard sweepClean sweepUnsized2
#guard sweepClean sweepMarks sweepIn64Rank2
#guard sweepClean sweepImage
-- the typed values, as the user sees them: the state `Z`, never `Z__scatter`
#guard planErr64 sweepBaseOff sweepIn64 == some (some (.scan (.baseWriteNotAtBoundary "Z" "Z" 0)))
#guard planErr64 sweepBaseOverlap sweepIn64 == some (some (.scan (.baseWritesOverlap "Z" "Z" 0 1)))
#guard planErr64 sweepBaseReads sweepIn64 == some (some (.scan (.stateReadInBaseBlock "Z" 0 "Z")))
#guard planErr64 sweepMarks sweepIn64Rank2 == some (some (.nonlin (.multipleMarkedReductionAxes "Z" 0 1)))
#guard refErr sweepBaseOff sweepIn64 ==
  some "evalScan Z: base statement 0 for state Z writes no scan boundary (no scan-axis slot is pinned at index 0)"
#guard refErr sweepMarks sweepIn64Rank2 ==
  some "Z: LHS slots 0 and 1 are both marked (·) as reduction axes; an axiswise statement marks exactly one"
#guard (planErr64 sweepUnsized sweepIn64).any (·.any fun c => (c.render.splitOn "evalAssign Z: output axis").length > 1)
#guard (planErr64 sweepUnsized2 sweepIn64).any (·.any fun c => (c.render.splitOn "evalAssign Z: output axis").length > 1)
-- accept-neighbour: the same refusals for a state the USER named `Z__scatter` (no scratch generated, so no entry) keep that name
def sweepUserNamed : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  tensor f64 Z__scatter(o, t), X(o)
  Z__scatter[o, 0] := Z__scatter[o, 1]
  Z__scatter[o, t +1] := Z__scatter[o, t]
}
#guard refErr sweepUserNamed sweepIn64 ==
  some "evalScan Z__scatter: base statement 0 reads scan state Z__scatter"
#guard planErr64 sweepUserNamed sweepIn64 == some (some (.scan (.stateReadInBaseBlock "Z__scatter" 0 "Z__scatter")))
-- a warning's read label, and the solver's source labels, are free text quoting the tensor: renamed token by token
#guard (EvalWarning.paddedAccess "Z__scatter[o]" 3 3).renameScratch (fun s => if s == "Z__scatter" then "Z" else s) ==
  EvalWarning.paddedAccess "Z[o]" 3 3
#guard (ShapeError.solveFailure { kind := .inconsistent, detail? := some "Z__scatter[o] > 3", sourceRefs := ["Z__scatter[o]"] }).renameScratch
    (fun s => if s == "Z__scatter" then "Z" else s) ==
  ShapeError.solveFailure { kind := .inconsistent, detail? := some "Z[o] > 3", sourceRefs := ["Z[o]"] }
-- `renameIdents` works on whole tokens: `G__scatter_` is not `G__scatter` followed by `_`
#guard renameIdents (fun s => if s == "G__scatter" then "G" else s) "G__scatter[x], G__scatter_[y] G__scatter#1" ==
  "G[x], G__scatter_[y] G__scatter#1"
-- the token alphabet is the DSL's: a primed or Greek state's scratch (`h'__scatter`, `Δ__scatter`) is one token, and a quoted
-- name (`'Z__scatter'`) is renamed although its closing quote joins the token
#guard renameIdents (fun s => if s == "h'__scatter" then "h'" else if s == "Δ__scatter" then "Δ" else if s == "Z__scatter" then "Z" else s)
    "h'__scatter[o] Δ__scatter[o] 'Z__scatter' " == "h'[o] Δ[o] 'Z' "

-- a warning on a SUCCESSFUL plan is renamed too, not only a failure (`prepareEvalPlan` wraps both arms). `X` plays the scratch:
-- the schedule says it belongs to `Q`; `X` is undersized (needs index 8, has 6), which warns on its read.
def warnProg : TLProgram := tlprog!{
  axis i : ℕ = 4
  axis j : ℕ = 3
  axis m : ℕ = 6
  tensor f64 Y(i, j), X(m)
  Y[i, j] := X[2 * i + j]
}
def warnIn : NamedDenseEnv := ({} : NamedDenseEnv).insert "X" ⟨[6], #[1, 2, 3, 4, 5, 6]⟩
def warnSources (own : List (String × String)) : Option (List String × List String) :=
  (scheduled (as64 warnProg)).bind fun s =>
    let s := { s with scratchOwners := own }
    let src (ws : List EvalWarning) := ws.map fun | .paddedAccess n _ _ => n
    match prepareEvalPlan s (InputSignature.ofDenseInputs warnIn), evalScheduled s warnIn with
    | .ok pp, .ok r => some (src pp.warnings, src r.warnings)
    | _, _ => none
#guard (warnSources []).map (fun (a, b) => !a.isEmpty && a == b) == some true
#guard (warnSources [("X", "Q")]).map (fun (a, b) => !a.isEmpty && a == b && a.all (·.startsWith "Q[")) == some true

/-! ### C10: the state-read rule is per advancing dimension, and an input's rank is checked once -/

-- `S(j, t)` advances on its second dimension; `t` scaled in its FIRST dimension is an ordinary read, which the front end,
-- the reference and the checked plan all admit
def nonAdvScaled : TLProgram := tlprog!{
  iter t = 3
  axis j : ℕ = 4
  tensor f64 S(j, t), X(j)
  S[j, 0] := X[j]
  S[j, t +1] := S[j, t] + S[2 * t, t]
}
def rankIn1 : NamedDenseEnv := ({} : NamedDenseEnv).insert "X" ⟨[4], #[1, 2, 3, 4]⟩
#guard compErr nonAdvScaled == none && refErr nonAdvScaled rankIn1 == none && planErr64 nonAdvScaled rankIn1 == some none

-- a supplied tensor whose rank is not its read's index count: both backends refuse it with the same typed `ShapeError`
-- (the reference used to evaluate the short read, the plan reached `invalidPlan ... affineRankMismatch`), in a plain
-- statement and in a scan's base block alike; the right rank is accepted
def rankPlain : TLProgram := tlprog!{
  axis o : ℕ = 4
  axis c : ℕ = 2
  tensor f64 Z(o, c), X(o, c)
  Z[o, c] := X[o, c]
}
def rankScan : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis c : ℕ = 2
  tensor f64 Z(o, c, t), X(o, c)
  Z[o, c, 0] := X[o, c]
  Z[o, c, t +1] := Z[o, c, t]
}
def rankIn2 : NamedDenseEnv := ({} : NamedDenseEnv).insert "X" ⟨[4, 2], #[1, 2, 3, 4, 5, 6, 7, 8]⟩
def rankIn3 : NamedDenseEnv := ({} : NamedDenseEnv).insert "X" ⟨[4, 2, 1], #[1, 2, 3, 4, 5, 6, 7, 8]⟩
#guard [rankPlain, rankScan].all fun p =>
  refErr p rankIn1 == some (toString (EvalError.shape (.inputRankMismatch "X" 2 1))) &&
  planErr64 p rankIn1 == some (some (.shape (.inputRankMismatch "X" 2 1))) &&
  refErr p rankIn3 == some (toString (EvalError.shape (.inputRankMismatch "X" 2 3))) &&
  planErr64 p rankIn3 == some (some (.shape (.inputRankMismatch "X" 2 3))) &&
  refErr p rankIn2 == none && planErr64 p rankIn2 == some none

-- D12: a state scatter whose scratch reads only ANOTHER scan's finished state (`S`, a scan over `u`) and the external `U[p, t]`: the
-- scratch lands in `Z`'s scan body, so `t` is bound per step (this was refused, as spanning two scan components, before D12).
-- By hand (A = [1, 2], so `S[p, 2] = A[p]`; X, U as `extIn64`): `Z[2p + k, t + 1] = A[p] · U[p, t]`, so step 1 = [10, 10, 200, 200]
-- and step 2 = [20, 20, 400, 400].
def crossScanValues : TLProgram := tlprog!{
  iter u = 3
  iter t = 3
  axis o : ℕ = 4
  axis p : ℕ = 2
  axis k : ℕ = 2
  tensor f32 S(p, u), A(p), Z(o, t), X(o), U(p, t)
  S[p, 0] := A[p]
  S[p, u +1] := S[p, u]
  Z[o, 0] := X[o]
  Z[2 * p + k, t +1] := S[p, 2] · U[p, t]
}
#guard compErr crossScanValues == none
#guard agreeOf "Z" crossScanValues [4, 3] #[1, 10, 20, 2, 10, 20, 3, 200, 400, 4, 200, 400]
  #[1, 10, 20, 2, 10, 20, 3, 200, 400, 4, 200, 400] (extIn64.insert "A" ⟨[2], #[1, 2]⟩) (extIn32.insert "A" ⟨[2], #[1, 2]⟩)

end LeanNCD.Eval.Plan.ScatterSurfaceTest
