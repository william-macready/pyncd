import LeanNCD.DSL.Pipeline.MaskPropagation
import LeanNCD.DSL.Compile

/-! Structural tests for `propagateStepMasks` (step-mask propagation).

Each fixture is a real `tlprog!` program through the production phases. The positive cases pin the
rewrite itself: a scan consumer of a masked softmax whose term reads a history state gets the producer's
mask appended as its single `Factor.iverson` (whole, so a windowed mask is propagated unsplit). The
negative cases pin the identity-elsewhere property by comparing the statement list after the pass to the
statement list before it (the pass applied to the pre-pass `ScanProgram`), so a no-op is asserted, not
assumed. Values and the checker's verdicts are pinned at the Eval level in
`experiments/jax_bridge/ScanIversonRefusalTest.lean`. -/

namespace LeanNCD.MaskPropagationTest
open LeanNCD

/-- Everything through `finalizeScans`: the program the pass receives. -/
private def toLogicalScan : TLProgram → FreshM ScanProgram :=
  assignUIDs >=> resolveDecls >=> reclassifyIterSlots >=> checkReadRanks >=> checkDtypes >=>
    checkScatterNonlin >=> lowerArith >=> finalizeScans

private def prePass (p : TLProgram) : Option ScanProgram :=
  match (toLogicalScan p).run 0 with
  | .ok sp _ => some sp
  | .error _ _ => none

/-- The production schedule (the pass runs inside `compileToScheduled`). -/
private def scheduled (p : TLProgram) : Option ScheduledProgram :=
  match p.compileToScheduled.run 0 with
  | .ok sp _ => some sp
  | .error _ _ => none

/-- Every statement of a program, scan bodies (base then recurrence) flattened in place. -/
private def stmtsOf (stmts : List ScanStmt) : List Stmt :=
  stmts.flatMap fun
    | .plain s => [s]
    | .scan _ _ b r _ => b ++ r
    | .scanPre .. => []

private def hasScan (stmts : List ScanStmt) : Bool :=
  stmts.any fun | .scan .. => true | _ => false

private def termsOf (stmts : List Stmt) (n : String) : Option (List (List Factor)) :=
  (stmts.find? (·.lhsName == n)).map fun
    | .assign _ _ r => r.body.terms.map (·.factors)
    | _ => []

private def maskOf (stmts : List Stmt) (n : String) : Option BoolExpr :=
  (stmts.find? (·.lhsName == n)).bind fun
    | .assign _ _ r => match r.nonlin with | .axiswise _ m => m | _ => none
    | _ => none

private def ivCount (fs : List Factor) : Nat :=
  (fs.filter fun | .iverson _ => true | _ => false).length

/-- Per-term Iverson-factor counts of the consumer `Yo` in the production schedule. -/
private def ivCounts (p : TLProgram) : Option (List Nat) :=
  (scheduled p).bind fun sp => (termsOf (stmtsOf sp.stmts) "Yo").map (·.map ivCount)

/-- The consumer `Yo`'s single term was `t` before the pass (no Iverson factor) and is exactly
`t ++ [iverson (producer mask of Pa)]` in the production schedule: appended once, at the end, whole. -/
private def appendsProducerMask (p : TLProgram) : Bool :=
  match prePass p, scheduled p with
  | some pre, some post =>
    match termsOf (stmtsOf pre.stmts) "Yo", maskOf (stmtsOf post.stmts) "Pa" with
    | some [t], some m =>
        hasScan post.stmts && ivCount t == 0 &&
          termsOf (stmtsOf post.stmts) "Yo" == some [t ++ [Factor.iverson m]]
    | _, _ => false
  | _, _ => false

/-- The pass is the identity on this program (statement lists equal before and after, scan present or
not as stated) and the production schedule's consumer `c` carries the pre-pass terms. -/
private def untouched (p : TLProgram) (c : String) (scan : Bool) : Bool :=
  match prePass p, scheduled p with
  | some pre, some post =>
    hasScan pre.stmts == scan &&
      stmtsOf (propagateStepMasks pre).stmts == stmtsOf pre.stmts &&
      termsOf (stmtsOf post.stmts) c == termsOf (stmtsOf pre.stmts) c
  | _, _ => false

-- Donor: `kvNatGuarded` / `kvNatUnguarded` (`experiments/jax_bridge/ScanIversonRefusalTest.lean`).
/-- Natural softmax KV cache whose value read carries the user's own `[s ≤ t]` guard. -/
def kvGuarded : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · [s ≤ t] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
/-- The same program without the consumer guard: the short spelling the pass completes. -/
def kvUnguarded : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
/-- A windowed mask: the whole conjunction is propagated. -/
def kvWindowed : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t ∧ t - s < 3)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}

-- (a) the unguarded consumer ends with exactly one Iverson factor: the producer's mask.
#guard appendsProducerMask kvUnguarded
#guard ivCounts kvUnguarded == some [1]
-- (b) the user's explicit guard is respected: nothing is appended, still one Iverson factor.
#guard untouched kvGuarded "Yo" true
#guard ivCounts kvGuarded == some [1]
-- (c) the windowed mask is propagated whole.
#guard appendsProducerMask kvWindowed
#guard (match (scheduled kvWindowed).bind (fun sp => maskOf (stmtsOf sp.stmts) "Pa") with
  | some (.and _ _) => true
  | _ => false)

-- (d) no rewrite. The softmax has no `where`: there is no mask to propagate.
def kvNoWhere : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
/-- The consumer reads the masked tensor at a different index tuple (`Pa[r]`, not `Pa[s]`). -/
def kvOtherTuple : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  axis r : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[r] · Vh[v, r]
  Y[v, t +1]  := Yo[v]
}
/-- The consumer term reads no scan state (`Wm` is an input): nothing for the checker to certify. -/
def kvNoStateRead : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wm(v, s), K0(k), Y0(v)
  tensor f64 Kh(k, t), Y(v, t), Kn(t, k), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Wm[v, s]
  Y[v, t +1]  := Yo[v]
}
/-- The state read is under a unary function. -/
def kvUnaryState : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · exp(Vh[v, s])
  Y[v, t +1]  := Yo[v]
}
/-- The producer has two writers, so its mask is not a fact about "the" `Pa`. -/
def kvTwoWriters : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Pa[s.]      := softmax(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
/-- No scan at all: the whole-sequence attention shape (donor: `EvalPlanNonlinSmoke`'s `transformerProg`). -/
def wholeSequence : TLProgram := tlprog!{
  tensor f64 Q(q, k), K(s, k), V(s, k), S(q, s), AttnOut(q, k)
  S[q, s.]      := softmax(where s ≤ q)(Q[q, k] · K[s, k])
  AttnOut[q, k] := S[q, s] · V[s, k]
}

#guard untouched kvNoWhere "Yo" true
#guard untouched kvOtherTuple "Yo" true
#guard untouched kvNoStateRead "Yo" true
#guard untouched kvUnaryState "Yo" true
#guard untouched kvTwoWriters "Yo" true
#guard untouched wholeSequence "AttnOut" false

end LeanNCD.MaskPropagationTest
