import Laws.Syntax
import Eval.Plan.DifferentialTest
import Eval.Plan.CtcExampleTest
import Eval.Plan.ScanJaxGateTest
import Eval.PropertyOracle.ScanGen
import DSL.Pipeline.MaskPropagationTest
import DSL.Pipeline.StateScatterTest

/-!
# Law tests (refactor program, Stage A4)

Metamorphic laws that guard what Stages B-D are about to move. Each is checked over a corpus and FAILS THE
BUILD with a counterexample; each is proven able to fail by a seeded mutant (`papers/a4_laws_mutations_post.json`).

| Law | Statement | Guards |
|---|---|---|
| L1 α-invariance | renaming every tensor name leaves `compile` (and every value) unchanged | the name-keyed maps in the front end, `route`, collection |
| L2 idempotence | `desugarStateScatter` and `propagateStepMasks` applied twice = applied once; the first is the identity off its precondition | the two source rewrites (C-stage rewrites of them) |
| L3 axis order | permuting a scan's iteration axes leaves every admitted program's results unchanged | the checked plan's iteration order and causality admission |
| L4 admission | a non-causal state read is refused by the plan | the causality checker |
| L5 batch lift | a leading batch axis commutes with evaluation (vmap law) | position-dependent code in scan state geometry and scatter commit |
| L6 scan split | independent states in one scan evolve as in separate scans | per-state bookkeeping in `compileScan` |

The single-statement scan-unroll law and the plan-versus-reference differential already exist
(`PropertyOracle/ScanOracle.lean`, `Eval/Plan/DifferentialTest.lean`) and are not repeated here.
-/
namespace LeanNCD.Laws
open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan Std Lean Elab Command

/-! ## Corpus -/

abbrev ValueCase := String × TLProgram × HashMap String DenseTensor

open LeanNCD.Eval.Plan.CtcExampleTest LeanNCD.Eval.Plan.ScatterSurfaceTest LeanNCD.Eval.Plan.B5NativeTest in
def surfaceCases : List ValueCase :=
  [ ("ctcShiftSum", ctcShiftSum, gsIn64 ctcShiftSumMainX ctcShiftSumMainExtra)
  , ("ctcKSum", ctcKSum, gsIn64 ctcKSumMainX ctcKSumMainExtra)
  , ("ctcShiftMax", ctcShiftMax, gsIn64 ctcShiftMaxMainX ctcShiftMaxMainExtra)
  , ("ctcKMax", ctcKMax, gsIn64 ctcKMaxMainX ctcKMaxMainExtra)
  , ("ctcShiftBool", ctcShiftBool, gsIn64 ctcShiftBoolMainX ctcShiftBoolMainExtra)
  , ("ctcKBool", ctcKBool, gsIn64 ctcKBoolMainX ctcKBoolMainExtra)
  , ("reachProg", ScanJaxGateTest.reachProg,
      HashMap.ofList [("Edge", ⟨[6, 6], (Array.range 36).map fun k =>
        if k / 6 + 1 == k % 6 then 1.0 else 0.0⟩)]) ]

def valueCorpus : List ValueCase :=
  (PropertyOracle.enumScanCases.zipIdx.map fun (c, i) => (s!"enumScanCase/{i}", c.prog, c.inputs))
  ++ DifferentialTest.scanScatterPrograms.map (fun (n, p, i, _) => (s!"scanScatter/{n}", p, i))
  ++ surfaceCases

open LeanNCD.MaskPropagationTest LeanNCD.StateScatterTest in
def rewriteCorpus : List (String × TLProgram) :=
  [ ("kvGuarded", kvGuarded), ("kvUnguarded", kvUnguarded), ("kvWindowed", kvWindowed)
  , ("kvNoWhere", kvNoWhere), ("kvOtherTuple", kvOtherTuple), ("kvNoStateRead", kvNoStateRead)
  , ("kvUnaryState", kvUnaryState), ("kvTwoWriters", kvTwoWriters), ("wholeSequence", wholeSequence)
  , ("upState", upState), ("stridedState", stridedState), ("upStateMax", upStateMax)
  , ("upStateBool", upStateBool), ("upStateMixed", upStateMixed), ("upStateClash", upStateClash)
  , ("extOnly", extOnly), ("groupCarry", groupCarry), ("groupMax", groupMax), ("groupMin", groupMin)
  , ("groupNonlin", groupNonlin), ("groupTerms", groupTerms), ("groupMixed", groupMixed)
  , ("groupExtScatter", groupExtScatter), ("groupExtNonlin", groupExtNonlin)
  , ("groupNoTrigger", groupNoTrigger), ("loneTerm", loneTerm), ("groupTermsMax", groupTermsMax)
  , ("groupTermsMixed", groupTermsMixed), ("groupBool", groupBool), ("groupSwapped", groupSwapped)
  , ("groupOtherAxis", groupOtherAxis), ("diagState", diagState), ("diagStrided", diagStrided)
  , ("diagExt", diagExt), ("diagGroup", diagGroup), ("crossScan", crossScan), ("aheadDiag", aheadDiag)
  , ("aheadMulti", aheadMulti), ("aheadState", aheadState), ("handAheadExt", handAheadExt)
  , ("handAheadState", handAheadState), ("handNow", handNow), ("handPost", handPost)
  , ("zeroCoeff", zeroCoeff), ("shiftGroup", shiftGroup), ("shiftGroupMax", shiftGroupMax)
  , ("shiftGroupMin", shiftGroupMin), ("shiftGroupBool", shiftGroupBool), ("shiftNonlin", shiftNonlin)
  , ("shiftExt", shiftExt), ("shiftNeutral", shiftNeutral), ("shiftMixed", shiftMixed)
  , ("shiftAhead", shiftAhead), ("srcFreeZero", srcFreeZero), ("srcFreeBias", srcFreeBias)
  , ("srcFreeTwo", srcFreeTwo), ("srcFreeFirst", srcFreeFirst), ("srcFreeMulti", srcFreeMulti)
  , ("srcFreeBeside", srcFreeBeside), ("srcFreePartial", srcFreePartial)
  , ("constRowGroup", constRowGroup) ]
  ++ valueCorpus.map (fun (n, p, _) => (n, p))

/-- Report a law: throw with every counterexample, and refuse a vacuous corpus. -/
def requireLaw (law : String) (minChecked : Nat) (checked : Nat) (bad : List String) : CommandElabM Unit := do
  unless bad.isEmpty do
    throwError s!"LAW {law} VIOLATED on {bad.length} case(s):\n{String.intercalate "\n" (bad.take 60)}"
  logInfo s!"law {law}: {checked} case(s) checked"
  unless checked ≥ minChecked do
    throwError s!"LAW {law} is vacuous: it checked {checked} case(s), expected at least {minChecked}"

/-! ## L1: α-invariance -/

def prefixed (n : String) : String := "q_" ++ n

/-- The routed morphism names its external ports after the tensors (`X0_0`, ...), so `compile` COMMUTES with
    renaming rather than being unchanged: undoing the prefix on the renamed program's output gives the original. -/
def reprStr {α} [Repr α] (a : α) : String := (repr a).pretty 1000000

/-- `compile` is invariant under renaming; a program that fails to compile must still fail after renaming. -/
def alphaCompile (p : TLProgram) : Option Bool :=
  match p.compile.run 0, (renameTensors prefixed p).compile.run 0 with
  | .ok a _, .ok b _ => some (reprStr a == (reprStr b).replace "q_" "")
  | .error _ _, .error _ _ => none
  | _, _ => some false

def alphaValues (c : ValueCase) : Option Bool :=
  let (_, p, inp) := c
  match TLProgram.eval p.explicitF64 inp, TLProgram.eval (renameTensors prefixed p).explicitF64 (renameEnv prefixed inp) with
  | .ok a, .ok b => some (a.env.toList.all fun (k, t) => match b.env[prefixed k]? with
      | some u => bitEq t u | none => false)
  | .error _, .error _ => none
  | _, _ => some false

run_cmd do
  let src := rewriteCorpus.filterMap fun (n, p) => (alphaCompile p).map (n, ·)
  requireLaw "L1 alpha-compile" 40 src.length (src.filterMap fun (n, ok) => if ok then none else some n)
  let val := valueCorpus.filterMap fun c => (alphaValues c).map (c.1, ·)
  requireLaw "L1 alpha-values" 20 val.length (val.filterMap fun (n, ok) => if ok then none else some n)

/-! ## L2: idempotence of the two source rewrites -/

def scanStmtEq : ScanStmt → ScanStmt → Bool
  | .plain a, .plain b => a == b
  | .scan n ax b r f, .scan n' ax' b' r' f' => n == n' && ax == ax' && b == b' && r == r' && f == f'
  | _, _ => false

/-- The same decls, scratch owners and statements: every node field (name, axes, base/recur split, `isAffine`) included. -/
def sameStmts (a b : ScanProgram) : Bool :=
  a.decls == b.decls && a.scratchOwners == b.scratchOwners && a.stmts.length == b.stmts.length &&
    (a.stmts.zip b.stmts).all fun (x, y) => scanStmtEq x y

def desugarIdempotent (p : TLProgram) : Option Bool :=
  match ((do let d1 ← p.toFinalized; let d2 ← desugarStateScatter d1
             pure (d1, d2)) : FreshM (ScanProgram × ScanProgram)).run 0 with
  | .ok (d1, d2) _ => some (d1.decls == d2.decls && sameStmts d1 d2)
  | .error _ _ => none

/-- A statement can trigger the rewrite only if it is a `scatter` or writes through an affine LHS slot. -/
def mayScatter : Stmt → Bool
  | .scatter .. => true
  | .assign _ slots _ => slots.any (fun | .affine _ => true | _ => false)

/-- Off its precondition (no scatter, no affine LHS slot anywhere) `desugarStateScatter` changes nothing. -/
def desugarIdentityOff (p : TLProgram) : Option Bool :=
  if p.stmts.any mayScatter then none else
  match ((do let b ← (p.toChecked >>= lowerArith >>= finalizeScans); let d ← desugarStateScatter b; pure (b, d)) :
      FreshM (ScanProgram × ScanProgram)).run 0 with
  | .ok (b, d) _ => some (b.decls == d.decls && sameStmts b d)
  | .error _ _ => none


def masksIdempotent (p : TLProgram) : Option Bool :=
  match p.toFinalized.run 0 with
  | .ok sp _ =>
    let a := propagateStepMasks sp
    let b := propagateStepMasks a
    some (a.stmts.length == b.stmts.length && (a.stmts.zip b.stmts).all fun (x, y) => scanStmtEq x y)
  | .error _ _ => none

run_cmd do
  let ds := rewriteCorpus.filterMap fun (n, p) => (desugarIdempotent p).map (n, ·)
  requireLaw "L2 desugarStateScatter idempotent" 40 ds.length (ds.filterMap fun (n, ok) => if ok then none else some n)
  let id := rewriteCorpus.filterMap fun (n, p) => (desugarIdentityOff p).map (n, ·)
  requireLaw "L2 desugarStateScatter identity off precondition" 10 id.length (id.filterMap fun (n, ok) => if ok then none else some n)
  let ms := rewriteCorpus.filterMap fun (n, p) => (masksIdempotent p).map (n, ·)
  requireLaw "L2 propagateStepMasks idempotent" 40 ms.length (ms.filterMap fun (n, ok) => if ok then none else some n)


/-! ## Non-causal programs (verbatim from the A0 probes P-1 and P-3) -/

namespace NonCausal
/-- Plan/AGENTS: "still accepted by the reference": `S[j,l+1] := S[j,2*l]`. -/
def c1 : TLProgram := tlprog!{
  iter l = 4
  axis j : ℕ = 2
  tensor f64 S(j, l), X(j)
  S[j, 0] := X[j]
  S[j, l +1] := S[j, 2*l]
}
/-- Same-step read of a state written earlier in the step, through `2*l`. -/
def c2 : TLProgram := tlprog!{
  iter l = 4
  axis j : ℕ = 2
  tensor f64 A(j, l), B(j, l), X(j)
  A[j, 0] := X[j]
  B[j, 0] := X[j]
  A[j, l +1] := A[j, l] + X[j]
  B[j, l +1] := A[j, 2*l]
}
/-- Same, through the F15 unmerged look-ahead `2*l - l + 1` (= l+1). -/
def c3 : TLProgram := tlprog!{
  iter l = 4
  axis j : ℕ = 2
  tensor f64 A(j, l), B(j, l), X(j)
  A[j, 0] := X[j]
  B[j, 0] := X[j]
  A[j, l +1] := A[j, l] + X[j]
  B[j, l +1] := A[j, 2*l - l + 1]
}
/-- 2-D, NON-causal: cell (r+1,c+1) reads (r+2, c), written by step (r+1, c-1): computed before step
    (r,c) only if axis r iterates fastest. -/
def c4 : TLProgram := tlprog!{
  iter r = 4
  iter c = 4
  axis j : ℕ = 1
  tensor f64 G(j, r, c), X(j)
  G[j, 0, 0] := X[j]
  G[j, r +1, c +1] := G[j, r, c] + G[j, 2*r - r + 2, c] + X[j]
}
/-- 2-D, causal but read through an unmerged form: (r+1, c) is written by step (r, c-1). -/
def c5 : TLProgram := tlprog!{
  iter r = 4
  iter c = 4
  axis j : ℕ = 1
  tensor f64 G(j, r, c), X(j)
  G[j, 0, 0] := X[j]
  G[j, r +1, c +1] := G[j, r, c] + G[j, 2*r - r + 1, c] + X[j]
}
/-- 2-D, the mirror of c4 on the other axis: reads (r, c+2), written by step (r-1, c+1). -/
def c6 : TLProgram := tlprog!{
  iter r = 4
  iter c = 4
  axis j : ℕ = 1
  tensor f64 G(j, r, c), X(j)
  G[j, 0, 0] := X[j]
  G[j, r +1, c +1] := G[j, r, c] + G[j, r, 2*c - c + 2] + X[j]
}

def X2 : DenseTensor := ⟨[2], #[1.0, 10.0]⟩
def X1 : DenseTensor := ⟨[1], #[1.0]⟩

-- (a) STATE look-ahead, unmerged form.
def stateAheadUnmerged : TLProgram := tlprog!{
  iter t = 4
  axis o : ℕ = 2
  tensor f64 Z(o, t), X(o)
  Z[o, 0] := X[o]
  Z[o, t +1] := Z[o, 2*t - t + 1]
}
-- (a') control: the same read written as a shift.
def stateAheadShift : TLProgram := tlprog!{
  iter t = 4
  axis o : ℕ = 2
  tensor f64 Z(o, t), X(o)
  Z[o, 0] := X[o]
  Z[o, t +1] := Z[o, t + 1]
}
-- (b) EXTERNAL look-ahead, unmerged form.
def extAheadUnmerged : TLProgram := tlprog!{
  iter t = 4
  axis o : ℕ = 2
  tensor f64 Z(o, t), X(o), U(o, t)
  Z[o, 0] := X[o]
  Z[o, t +1] := Z[o, t] + U[o, 2*t - t + 1]
}
-- (b') control: shift form.
def extAheadShift : TLProgram := tlprog!{
  iter t = 4
  axis o : ℕ = 2
  tensor f64 Z(o, t), X(o), U(o, t)
  Z[o, 0] := X[o]
  Z[o, t +1] := Z[o, t] + U[o, t + 1]
}
-- (c) two-statement coupled state look-ahead, unmerged: B reads A's slot t+1 written earlier in the step.
def coupledAheadUnmerged : TLProgram := tlprog!{
  iter t = 4
  axis o : ℕ = 2
  tensor f64 A(o, t), B(o, t), X(o)
  A[o, 0] := X[o]
  B[o, 0] := X[o]
  A[o, t +1] := A[o, t] + X[o]
  B[o, t +1] := A[o, 2*t - t + 1]
}


def Xp : DenseTensor := ⟨[2], #[1.0, 10.0]⟩

/- Every look-ahead program here is refused by the FRONT END: the unmerged `l + n` spelling (`c3`, `c4`, `c6`,
   `stateAheadUnmerged`, `coupledAheadUnmerged`) since C8a (`readsIterAhead` works on the net coefficients), and the
   scaled read of a scan state (`c1`, `c2`: `S[j, 2*l]`) since C9 (a state read needs coefficient exactly 1).
   `handAheadCases` below rebuilds all of them at the scheduled level so the PLAN's checker stays exercised. -/

/-- The twins of the unmerged look-ahead programs: the same program with the non-causal read replaced by a read of the
    placeholder external `W` at the current step, so the front end admits it (`handAheadCases` retargets the read). -/
def c3Twin : TLProgram := tlprog!{
  iter l = 4
  axis j : ℕ = 2
  tensor f64 A(j, l), B(j, l), W(j, l), X(j)
  A[j, 0] := X[j]
  B[j, 0] := X[j]
  A[j, l +1] := A[j, l] + X[j]
  B[j, l +1] := W[j, l]
}
def c4Twin : TLProgram := tlprog!{
  iter r = 4
  iter c = 4
  axis j : ℕ = 1
  tensor f64 G(j, r, c), W(j, r, c), X(j)
  G[j, 0, 0] := X[j]
  G[j, r +1, c +1] := G[j, r, c] + W[j, r, c] + X[j]
}
def stateTwin : TLProgram := tlprog!{
  iter t = 4
  axis o : ℕ = 2
  tensor f64 Z(o, t), W(o, t), X(o)
  Z[o, 0] := X[o]
  Z[o, t +1] := W[o, t]
}
def coupledTwin : TLProgram := tlprog!{
  iter t = 4
  axis o : ℕ = 2
  tensor f64 A(o, t), B(o, t), W(o, t), X(o)
  A[o, 0] := X[o]
  B[o, 0] := X[o]
  A[o, t +1] := A[o, t] + X[o]
  B[o, t +1] := W[o, t]
}
end NonCausal

/-! ## Plan and reference helpers -/

/-- `none` when the checked plan refuses; otherwise the plan's output environment. -/
def planRun (sched : ScheduledProgram) (inputs : HashMap String DenseTensor) :
    Option (HashMap String DenseTensor) :=
  -- declaration-aware signature where it exists: an external PREDICATE input is rejected under the all-`f64` one
  -- (DifferentialTest `declAware`); a schedule whose decls it cannot type keeps the all-`f64` signature
  let sig := match InputSignature.ofDenseInputsForDecls sched.decls inputs with
    | .ok sg => sg
    | .error _ => InputSignature.ofDenseInputs inputs
  match prepareEvalPlan sched sig with
  | .error _ => none
  | .ok pp => match runPreparedDense pp inputs with
      | .ok r => some r.env
      | .error _ => none

def refRun (sched : ScheduledProgram) (inputs : HashMap String DenseTensor) :
    Option (HashMap String DenseTensor) :=
  (evalScheduled sched inputs).toOption.map (·.env)

def envBitEq (a b : HashMap String DenseTensor) : Bool :=
  a.size == b.size && a.toList.all fun (k, t) => match b[k]? with | some u => bitEq t u | none => false

def schedOf (p : TLProgram) : Option ScheduledProgram :=
  match p.explicitF64.compileToScheduled.run 0 with | .ok s _ => some s | .error _ _ => none

/-! ## L4: a non-causal state read is refused by the plan -/

def refusedSched (sched : ScheduledProgram) (inp : HashMap String DenseTensor) : Bool :=
  match prepareEvalPlan sched (InputSignature.ofDenseInputs inp) with
  | .error f => (match f.cause with | .scan (.stateReadNotCausal ..) => true | _ => false)
  | .ok _ => false

/-- C8a: the front end refuses a look-ahead written as unmerged affine terms, so the plan-level cases are built by hand:
    compile `twin` (which reads the placeholder `marker` at the current step), then retarget every read of `marker` to
    `target` at the marker read's own indices with the one at position `pos` (an iteration axis) replaced by the
    unmerged `axis + n`. -/
def handAhead (twin : TLProgram) (marker target : String) (pos : Nat) (n : Int) (scaled : Bool := false) :
    Option ScheduledProgram :=
  (schedOf twin).map fun sched =>
    let bump (xs : List IdxExpr) : List IdxExpr :=
      match xs[pos]? with
      | some (.axis a) => xs.set pos (.affine n (if scaled then [(2, a)] else [(2, a), (-1, a)]))
      | _ => xs
    let fac : Factor → Factor := fun
      | .read nm xs => if nm == marker then .read target (bump xs) else .read nm xs
      | f => f
    let stmt : Stmt → Stmt := fun
      | .assign n ls rhs =>
          .assign n ls { rhs with body := { terms := rhs.body.terms.map fun t => { factors := t.factors.map fac } } }
      | s => s
    { sched with stmts := sched.stmts.map fun
        | .plain s => .plain (stmt s)
        | .scan nm ax b r a => .scan nm ax (b.map stmt) (r.map stmt) a }

/-- The seven look-aheads the front end used to admit (A0 probes P-1, P-3; unmerged affine terms, and C1/C2's scaled
    `2*l` that C9 refuses). Each must still compile through the twin and be refused by the plan. -/
def handAheadCases : List (String × ScheduledProgram × HashMap String DenseTensor) :=
  ([ ("C1 S[j,l+1] := S[j,2*l]", NonCausal.stateTwin, "Z", 1, 0, true, NonCausal.Xp)
   , ("C2 B reads A[j,2*l] written earlier in the step", NonCausal.coupledTwin, "A", 1, 0, true, NonCausal.Xp)
   , ("C3 B reads A[j,2*l-l+1]", NonCausal.c3Twin, "A", 1, 1, false, NonCausal.X2)
   , ("C4 2-D G[r+2,c]", NonCausal.c4Twin, "G", 1, 2, false, NonCausal.X1)
   , ("C6 2-D G[r,c+2]", NonCausal.c4Twin, "G", 2, 2, false, NonCausal.X1)
   , ("P3a Z[o,2*t-t+1]", NonCausal.stateTwin, "Z", 1, 1, false, NonCausal.Xp)
   , ("P3c coupled A[o,2*t-t+1]", NonCausal.coupledTwin, "A", 1, 1, false, NonCausal.Xp) ]
   : List (String × TLProgram × String × Nat × Int × Bool × DenseTensor)).filterMap
    fun (name, twin, target, pos, n, scaled, x) =>
      (handAhead twin "W" target pos n scaled).map (name, ·, HashMap.ofList [("X", x)])

run_cmd do
  let h := handAheadCases.map fun (n, s, i) => (n, refusedSched s i)
  requireLaw "L4 admission (non-causal state reads are refused)" 7 h.length
    (h.filterMap fun (n, ok) => if ok then none else some n)

-- C8a: the unmerged spelling of those look-aheads is a `causalityViolation` in the FRONT END, as the merged one always was
-- (A0 probe P-3). `c5` (a causal 2-D read) is refused too: the check is conservative on the net form, like its merged twin.
def refusedAhead (p : TLProgram) : Bool :=
  match p.explicitF64.compileToScheduled.run 0 with
  | .error (.causalityViolation _) _ => true
  | _ => false

#guard [NonCausal.c1, NonCausal.c2, NonCausal.c3, NonCausal.c4, NonCausal.c5, NonCausal.c6,
        NonCausal.stateAheadUnmerged, NonCausal.coupledAheadUnmerged, NonCausal.extAheadUnmerged,
        NonCausal.stateAheadShift, NonCausal.extAheadShift].all refusedAhead
-- the twins are admitted by the front end
#guard [NonCausal.c3Twin, NonCausal.c4Twin, NonCausal.stateTwin,
        NonCausal.coupledTwin].all fun p => !(refusedAhead p)

/-! ## L3: permuting a scan's iteration axes leaves admitted results unchanged -/

def permuteAxes (sched : ScheduledProgram) : ScheduledProgram :=
  { sched with stmts := sched.stmts.map fun
      | .scan nm axes base recur aff => .scan nm axes.reverse base recur aff
      | s => s }

def maxAxes (sched : ScheduledProgram) : Nat :=
  sched.stmts.foldl (fun m s => match s with | .scan _ ax .. => max m ax.length | _ => m) 0

open LeanNCD.Eval.Plan.ScanCompileTest in
def handScheds : List (String × ScheduledProgram × HashMap String DenseTensor) :=
  [ ("coupled", coupledSched, coupledInputs), ("contract", contractSched, contractInputs)
  , ("deepHistory", deepHistorySched, deepHistoryInputs), ("axisPos", axisPosSched, axisPosInputs)
  , ("multiBase", multiBaseSched, multiBaseInputs), ("twoScans", twoScanSched, twoScanInputs)
  , ("coupledScan", coupledScan, coupledScanInputs)
  , ("interleavedAxiswise", interleavedAxiswise, interleavedAxiswiseInputs)
  , ("scratchToScratchToState", scratchToScratchToState, scratchToScratchToStateInputs) ]

/-- 2-D, admitted, UNEQUAL extents: the diagonal recurrence makes every cell depend on the step before it on BOTH axes,
    so any iteration order that is lexicographic in the (permuted) axes gives the same values, and a wrong direction on
    any one axis does not (the extents differ, so swapping the axes cannot hide it). -/
def diag35 : TLProgram := tlprog!{
  iter r = 3
  iter c = 5
  axis j : ℕ = 2
  tensor f64 G(j, r, c), X(j)
  G[j, 0, 0] := X[j]
  G[j, r +1, c +1] := G[j, r, c] + G[j, r, c] · X[j] + X[j]
}
/-- Same shape with the contraction replaced by a window read (offset -1 on `c`). -/
def diag35w : TLProgram := tlprog!{
  iter r = 3
  iter c = 5
  axis j : ℕ = 2
  tensor f64 G(j, r, c), X(j)
  G[j, 0, 0] := X[j]
  G[j, r +1, c +1] := G[j, r, c] + G[j, r, c - 1] + X[j]
}

/-- A max-plus 2-D scan (contraction over `j2`), unequal extents. -/
def diagMax : TLProgram := tlprog!{
  iter r = 3
  iter c = 4
  axis j : ℕ = 2
  axis j2 : ℕ = 2
  tensor f64 G(j, r, c), X(j), W(j2, j)
  G[j, 0, 0] := X[j]
  G[j, r +1, c +1] := maxreduce(G[j2, r, c] · W[j2, j])
}
/-- A min-plus 2-D scan, other extents. -/
def diagMin : TLProgram := tlprog!{
  iter r = 2
  iter c = 5
  axis j : ℕ = 2
  axis j2 : ℕ = 2
  tensor f64 G(j, r, c), X(j), W(j2, j)
  G[j, 0, 0] := X[j]
  G[j, r +1, c +1] := minreduce(G[j2, r, c] · W[j2, j])
}
/-- A Boolean (predicate) 2-D reachability scan. -/
def diagBool : TLProgram := tlprog!{
  iter r = 3
  iter c = 4
  axis j : ℕ = 2
  axis j2 : ℕ = 2
  predicate G(j, r, c), X(j), W(j2, j)
  G[j, 0, 0] := X[j]
  G[j, r +1, c +1] := W[j2, j] · G[j2, r, c]
}
/-- THREE iteration axes, three extents. -/
def diag3 : TLProgram := tlprog!{
  iter r = 2
  iter c = 3
  iter d = 4
  axis j : ℕ = 2
  tensor f64 G(j, r, c, d), X(j), A(j)
  G[j, 0, 0, 0] := X[j]
  G[j, r +1, c +1, d +1] := G[j, r, c, d] · A[j] + X[j]
}
/-- Two states of a 2-D scan, the second reading the first. -/
def diagTwo : TLProgram := tlprog!{
  iter r = 3
  iter c = 4
  axis j : ℕ = 2
  tensor f64 G(j, r, c), H(j, r, c), X(j), A(j)
  G[j, 0, 0] := X[j]
  H[j, 0, 0] := A[j]
  G[j, r +1, c +1] := G[j, r, c] + X[j]
  H[j, r +1, c +1] := H[j, r, c] · G[j, r, c]
}
/-- Reads one step back on `r` (a window along the first axis). -/
def diagWinR : TLProgram := tlprog!{
  iter r = 4
  iter c = 3
  axis j : ℕ = 2
  tensor f64 G(j, r, c), X(j)
  G[j, 0, 0] := X[j]
  G[j, r +1, c +1] := G[j, r, c] + G[j, r - 1, c] + X[j]
}
/-- Reads one step back on both axes. -/
def diagWinRC : TLProgram := tlprog!{
  iter r = 4
  iter c = 3
  axis j : ℕ = 2
  tensor f64 G(j, r, c), X(j)
  G[j, 0, 0] := X[j]
  G[j, r +1, c +1] := G[j, r, c] + G[j, r - 1, c - 1] · X[j]
}

def orderExtra : List (String × TLProgram × HashMap String DenseTensor) :=
  let x2 : DenseTensor := ⟨[2], #[1.0, 2.0]⟩
  let w22 : DenseTensor := ⟨[2, 2], #[0.5, -2.0, 1.0, 4.0]⟩
  let x01 : DenseTensor := ⟨[2], #[1.0, 0.0]⟩
  let w01 : DenseTensor := ⟨[2, 2], #[1.0, 0.0, 1.0, 1.0]⟩
  [ ("diag35", diag35, HashMap.ofList [("X", x2)])
  , ("diag35w", diag35w, HashMap.ofList [("X", x2)])
  , ("diagMax", diagMax, HashMap.ofList [("X", x2), ("W", w22)])
  , ("diagMin", diagMin, HashMap.ofList [("X", x2), ("W", w22)])
  , ("diagBool", diagBool, HashMap.ofList [("X", x01), ("W", w01)])
  , ("diag3", diag3, HashMap.ofList [("X", x2), ("A", ⟨[2], #[2.0, -1.5]⟩)])
  , ("diagTwo", diagTwo, HashMap.ofList [("X", x2), ("A", ⟨[2], #[2.0, -1.5]⟩)])
  , ("diagWinR", diagWinR, HashMap.ofList [("X", x2)])
  , ("diagWinRC", diagWinRC, HashMap.ofList [("X", x2)]) ]

def orderCorpus : List (String × ScheduledProgram × HashMap String DenseTensor) :=
  (handScheds.map fun (n, s, i) => (n, ScanCompileTest.explicitF64Sched s, i))
  ++ (valueCorpus.filterMap fun (n, p, i) => (schedOf p).map (n, ·, i))
  ++ (orderExtra.filterMap fun (n, p, i) => (schedOf p).map (n, ·, i))

-- The programs of `orderExtra` are meant to be ADMITTED; one the plan refuses would silently drop out of L3.
run_cmd do
  let dropped := orderExtra.filterMap fun (n, p, i) =>
    match schedOf p with
    | some sch => match planRun sch i with | some _ => none | none => some s!"{n}: the plan refuses or fails"
    | none => some s!"{n}: does not compile"
  requireLaw "L3 extra programs are admitted" 5 orderExtra.length dropped

/-- `some true`: admitted and invariant; `some false`: admitted and NOT invariant; `none`: not a
    multi-axis program or refused by the plan. -/
def axisOrderInvariant (c : String × ScheduledProgram × HashMap String DenseTensor) : Option Bool :=
  let (_, s, i) := c
  if maxAxes s < 2 then none else
  match planRun s i with
  | none => none
  | some r0 =>
    let s' := permuteAxes s
    let planOk := match planRun s' i with | some r1 => envBitEq r0 r1 | none => false
    let refOk := match refRun s i, refRun s' i with
      | some a, some b => envBitEq a b | _, _ => false
    some (planOk && refOk)

run_cmd do
  let r := orderCorpus.filterMap fun c => (axisOrderInvariant c).map (c.1, ·)
  requireLaw "L3 axis order (admitted multi-axis scans)" 13 r.length (r.filterMap fun (n, ok) => if ok then none else some n)


/-! ## L5: batch lift (a leading batch axis commutes with evaluation) -/

def batchedInputs (inp : HashMap String DenseTensor) : HashMap String DenseTensor × HashMap String DenseTensor :=
  let rev := inp.fold (fun m k t => m.insert k (reversed t)) {}
  (rev, inp.fold (fun m k t => m.insert k (stack [t, rev.getD k t])) {})

/-- `none`: not liftable, or the single program does not evaluate. `some false`: batch `b` of the lifted
    run differs from the run on batch `b`'s inputs, or the lifted program fails to evaluate. -/
def batchLiftCommutes (c : ValueCase) : Option Bool :=
  let (_, p, inp) := c
  let pe := p.explicitF64
  match batchLift 2 pe with
  | none => none
  | some lp =>
    let (inp1, stacked) := batchedInputs inp
    match TLProgram.eval pe inp, TLProgram.eval pe inp1 with
    | .ok r0, .ok r1 =>
      match TLProgram.eval lp stacked with
      | .error _ => some false
      | .ok rb => some (r0.env.toList.all fun (k, t0) =>
          inp.contains k ||
          match r1.env[k]?, rb.env[k]? with
          | some t1, some tb => bitEq (unstack 0 tb) t0 && bitEq (unstack 1 tb) t1
          | _, _ => false)
    | _, _ => none

run_cmd do
  let r := valueCorpus.filterMap fun c => (batchLiftCommutes c).map (c.1, ·)
  requireLaw "L5 batch lift" 10 r.length (r.filterMap fun (n, ok) => if ok then none else some n)

/-! ## L6: independent states in one scan evolve as in separate scans -/

def splitBoth : TLProgram := tlprog!{
  iter l = 4
  axis j : ℕ = 2
  tensor f64 S(j, l), U(j, l), X(j), Y(j), A(j), B(j)
  S[j, 0] := X[j]
  S[j, l +1] := S[j, l] · A[j]
  U[j, 0] := Y[j]
  U[j, l +1] := relu(U[j, l] · B[j])
}
def splitS : TLProgram := tlprog!{
  iter l = 4
  axis j : ℕ = 2
  tensor f64 S(j, l), X(j), A(j)
  S[j, 0] := X[j]
  S[j, l +1] := S[j, l] · A[j]
}
def splitU : TLProgram := tlprog!{
  iter l = 4
  axis j : ℕ = 2
  tensor f64 U(j, l), Y(j), B(j)
  U[j, 0] := Y[j]
  U[j, l +1] := relu(U[j, l] · B[j])
}
def splitIn : HashMap String DenseTensor :=
  HashMap.ofList [("X", ⟨[2], #[1.0, 2.0]⟩), ("Y", ⟨[2], #[-1.0, 3.0]⟩),
                  ("A", ⟨[2], #[2.0, -1.5]⟩), ("B", ⟨[2], #[-2.0, 0.5]⟩)]

/-- One split case: run the combined program and each part on the same inputs; every part's state must
    be bit-identical to the same state in the combined run. -/
def splitCheck (label : String) (combined : TLProgram) (parts : List (String × TLProgram))
    (inp : HashMap String DenseTensor) : List String :=
  match schedOf combined, parts.mapM (fun (_, p) => schedOf p) with
  | some b, some ps =>
    match planRun b inp, ps.mapM (planRun · inp) with
    | some rb, some rs =>
      (parts.zip rs).filterMap fun ((nm, _), r) =>
        if (rb[nm]?.map fun t => (r[nm]?.map (bitEq t)).getD false).getD false then none
        else some s!"{label}: {nm} differs when it shares the scan"
    | _, _ => [s!"{label}: the plan refused or failed to run a split program"]
  | _, _ => [s!"{label}: a split program does not compile"]

/-- Mixed algebras: a real state and a max-plus state in one scan, each evolving as in its own scan. -/
def mixBoth : TLProgram := tlprog!{
  iter l = 4
  axis j : ℕ = 2
  axis k : ℕ = 2
  tensor f64 S(j, l), M(k, l), X(j), Y(j), A(j), W(j, k)
  S[j, 0] := X[j]
  S[j, l +1] := S[j, l] · A[j]
  M[k, 0] := Y[k]
  M[k, l +1] := maxreduce(M[j, l] · W[j, k])
}
def mixS : TLProgram := tlprog!{
  iter l = 4
  axis j : ℕ = 2
  tensor f64 S(j, l), X(j), A(j)
  S[j, 0] := X[j]
  S[j, l +1] := S[j, l] · A[j]
}
def mixM : TLProgram := tlprog!{
  iter l = 4
  axis j : ℕ = 2
  axis k : ℕ = 2
  tensor f64 M(k, l), Y(j), W(j, k)
  M[k, 0] := Y[k]
  M[k, l +1] := maxreduce(M[j, l] · W[j, k])
}
def mixIn : HashMap String DenseTensor :=
  HashMap.ofList [("X", ⟨[2], #[1.0, 2.0]⟩), ("Y", ⟨[2], #[-1.0, 3.0]⟩), ("A", ⟨[2], #[2.0, -1.5]⟩),
                  ("W", ⟨[2, 2], #[0.5, -2.0, 1.0, 4.0]⟩)]

/-! Three states of three sorts and three DIFFERENT extents in one scan (real a=2, max-plus b=3, min-plus c=4), in the
    order S,M,N and again in the order N,M,S: every per-state field (init value, extent, destination slot) differs between
    states, so a position-indexed lookup that returns another state's entry changes a value. -/
def tripBoth : TLProgram := tlprog!{
  iter l = 4
  axis a : ℕ = 2
  axis b : ℕ = 3
  axis b2 : ℕ = 3
  axis c : ℕ = 4
  axis c2 : ℕ = 4
  tensor f64 S(a, l), M(b, l), N(c, l), X(a), Y(b), Z0(c), A(a), W(b2, b), V(c2, c)
  S[a, 0] := X[a]
  S[a, l +1] := S[a, l] · A[a]
  M[b, 0] := Y[b]
  M[b, l +1] := maxreduce(M[b2, l] · W[b2, b])
  N[c, 0] := Z0[c]
  N[c, l +1] := minreduce(N[c2, l] · V[c2, c])
}
def tripRev : TLProgram := tlprog!{
  iter l = 4
  axis a : ℕ = 2
  axis b : ℕ = 3
  axis b2 : ℕ = 3
  axis c : ℕ = 4
  axis c2 : ℕ = 4
  tensor f64 S(a, l), M(b, l), N(c, l), X(a), Y(b), Z0(c), A(a), W(b2, b), V(c2, c)
  N[c, 0] := Z0[c]
  N[c, l +1] := minreduce(N[c2, l] · V[c2, c])
  M[b, 0] := Y[b]
  M[b, l +1] := maxreduce(M[b2, l] · W[b2, b])
  S[a, 0] := X[a]
  S[a, l +1] := S[a, l] · A[a]
}
def tripS : TLProgram := tlprog!{
  iter l = 4
  axis a : ℕ = 2
  tensor f64 S(a, l), X(a), A(a)
  S[a, 0] := X[a]
  S[a, l +1] := S[a, l] · A[a]
}
def tripM : TLProgram := tlprog!{
  iter l = 4
  axis b : ℕ = 3
  axis b2 : ℕ = 3
  tensor f64 M(b, l), Y(b), W(b2, b)
  M[b, 0] := Y[b]
  M[b, l +1] := maxreduce(M[b2, l] · W[b2, b])
}
def tripN : TLProgram := tlprog!{
  iter l = 4
  axis c : ℕ = 4
  axis c2 : ℕ = 4
  tensor f64 N(c, l), Z0(c), V(c2, c)
  N[c, 0] := Z0[c]
  N[c, l +1] := minreduce(N[c2, l] · V[c2, c])
}
def tripIn : HashMap String DenseTensor :=
  HashMap.ofList [("X", ⟨[2], #[1.0, 2.0]⟩), ("A", ⟨[2], #[2.0, -1.5]⟩), ("Y", ⟨[3], #[-1.0, 3.0, 0.5]⟩),
                  ("W", ⟨[3, 3], #[0.5, -2.0, 1.0, 4.0, 0.0, -1.0, 2.0, 1.5, -0.5]⟩),
                  ("Z0", ⟨[4], #[2.0, -1.0, 0.0, 5.0]⟩),
                  ("V", ⟨[4, 4], #[1.0, 2.0, -1.0, 0.5, 3.0, 0.0, 1.0, -2.0, 0.5, 1.5, 2.5, -0.5, 1.0, -1.0, 0.0, 2.0]⟩)]

/-- The iteration axis at DIFFERENT positions in two states of one scan: `S(a, l)` has it last, `U(l, a)` first. -/
def posBoth : TLProgram := tlprog!{
  iter l = 4
  axis a : ℕ = 2
  tensor f64 S(a, l), U(l, a), X(a), Y(a), A(a), B(a)
  S[a, 0] := X[a]
  S[a, l +1] := S[a, l] · A[a]
  U[0, a] := Y[a]
  U[l +1, a] := relu(U[l, a] · B[a])
}
def posS : TLProgram := tlprog!{
  iter l = 4
  axis a : ℕ = 2
  tensor f64 S(a, l), X(a), A(a)
  S[a, 0] := X[a]
  S[a, l +1] := S[a, l] · A[a]
}
def posU : TLProgram := tlprog!{
  iter l = 4
  axis a : ℕ = 2
  tensor f64 U(l, a), Y(a), B(a)
  U[0, a] := Y[a]
  U[l +1, a] := relu(U[l, a] · B[a])
}
def posIn : HashMap String DenseTensor :=
  HashMap.ofList [("X", ⟨[2], #[1.0, 2.0]⟩), ("Y", ⟨[2], #[-1.0, 3.0]⟩),
                  ("A", ⟨[2], #[2.0, -1.5]⟩), ("B", ⟨[2], #[-2.0, 0.5]⟩)]

/-- A state written through a scatter (`Z[2*p + k, t+1]`, rewritten to a scratch plus a commit by `desugarStateScatter`)
    next to a plain recurrence in the same scan. -/
def scatBoth : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis p : ℕ = 2
  axis k : ℕ = 2
  axis j : ℕ = 2
  tensor f64 Z(o, t), E(p, f), S(j, t), X(o), Wf(f), Wt(k, f), Y(j), A(j)
  Z[o, 0] := X[o]
  E[p, f] := relu(Wf[f] · Z[2 * p, t])
  Z[2 * p + k, t +1] := Wt[k, f] · E[p, f]
  S[j, 0] := Y[j]
  S[j, t +1] := S[j, t] · A[j]
}
def scatZ : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis p : ℕ = 2
  axis k : ℕ = 2
  tensor f64 Z(o, t), E(p, f), X(o), Wf(f), Wt(k, f)
  Z[o, 0] := X[o]
  E[p, f] := relu(Wf[f] · Z[2 * p, t])
  Z[2 * p + k, t +1] := Wt[k, f] · E[p, f]
}
def scatS : TLProgram := tlprog!{
  iter t = 3
  axis j : ℕ = 2
  tensor f64 S(j, t), Y(j), A(j)
  S[j, 0] := Y[j]
  S[j, t +1] := S[j, t] · A[j]
}
def scatIn : HashMap String DenseTensor :=
  HashMap.ofList [("X", ⟨[4], #[1.0, 2.0, -1.0, 0.5]⟩), ("Wf", ⟨[3], #[1.0, -0.5, 2.0]⟩),
                  ("Wt", ⟨[2, 3], #[0.5, 1.0, -1.0, 2.0, 0.0, 1.5]⟩),
                  ("Y", ⟨[2], #[-1.0, 3.0]⟩), ("A", ⟨[2], #[2.0, -1.5]⟩)]

def splitLaw : List String :=
  splitCheck "real/real" splitBoth [("S", splitS), ("U", splitU)] splitIn
  ++ splitCheck "real/max-plus" mixBoth [("S", mixS), ("M", mixM)] mixIn
  ++ splitCheck "three sorts, three extents" tripBoth [("S", tripS), ("M", tripM), ("N", tripN)] tripIn
  ++ splitCheck "three sorts, reversed order" tripRev [("S", tripS), ("M", tripM), ("N", tripN)] tripIn
  ++ splitCheck "iteration axis at different positions" posBoth [("S", posS), ("U", posU)] posIn
  ++ splitCheck "scatter state beside a plain state" scatBoth [("Z", scatZ), ("S", scatS)] scatIn

run_cmd requireLaw "L6 scan split" 6 6 splitLaw

end LeanNCD.Laws
