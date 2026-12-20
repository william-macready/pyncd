import Eval.Plan.DifferentialTest
import Eval.Plan.CtcExampleTest
import Eval.Plan.ScanJaxGateTest
import Eval.PropertyOracle.Gen
import Eval.PropertyOracle.ScanGen

/-! Golden capture (refactor program, Stage A2). Prints, for a fixed corpus of programs, everything a
behaviour-preserving refactor must leave byte-identical:

* `compile`: the `compileToScheduled` outcome (a compile error's `repr`, or OK);
* `plan64` / `plan32`: `prepareEvalPlan`'s outcome for the binary64 and (default) binary32 signature: the `repr` of the
  `RawEvalPlan` (which embeds every `RawScanPlan`) with the preparation warnings, or the rendered refusal;
* `ref` / `run64`: the reference evaluator's and the Dense plan runner's output tensors, BIT-EXACT
  (shape + `Float.toBits` in hex) or the rendered error.

Run by `golden/golden.sh`; never edited to make a diff disappear: a changed line is a behaviour change. -/

namespace Golden
open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan Std

def renderCause : PlanCompileCause → String
  | .inputSignature c => s!"inputSignature: {repr c}"
  | .capability c     => s!"capability: {repr c}"
  | .shape c          => s!"shape: {c}"
  | .scan c           => s!"scan: {repr c}"
  | .invalidPlan c    => s!"invalidPlan: {repr c}"
  | .bindings c       => s!"bindings: {repr c}"
  | .preparedBindings c => s!"preparedBindings: {repr c}"
  | .nonlin c         => s!"nonlin: {repr c}"
  | .sourceInvariant c => s!"sourceInvariant: {repr c}"

def hex (x : Float) : String := String.mk (Nat.toDigits 16 x.toBits.toNat)

def showEnv (env : HashMap String DenseTensor) : String :=
  let items := env.toList.toArray.qsort (fun a b => a.1 < b.1)
  String.intercalate "; " (items.toList.map fun (k, t) => s!"{k}={t.shape}:{String.intercalate "," (t.data.toList.map hex)}")

def sigOf (dtype : ScalarDType) (inputs : HashMap String DenseTensor) : InputSignature :=
  { tensors := inputs.toList.foldl
      (fun acc (nm, t) => acc.insert nm { shape := t.shape.toArray, dtype := dtype }) {} }

def warns (ws : List EvalWarning) : String := s!"{ws.length} warnings {ws.map toString}"

def planLine (sched : ScheduledProgram) (sig : InputSignature) : String :=
  match prepareEvalPlan sched sig with
  | .error f => s!"REFUSED {renderCause f.cause} | {warns f.warnings}"
  | .ok pp => s!"RAW {repr pp.plan.raw} | {warns pp.warnings}"

def runLines (sched : ScheduledProgram) (inputs : HashMap String DenseTensor) : List String :=
  let ref := match evalScheduled sched inputs with
    | .ok r => s!"ref: {showEnv r.env} | {warns r.warnings}"
    | .error e => s!"ref: ERROR {e}"
  let run := match prepareEvalPlan sched (sigOf .f64 inputs) with
    | .error _ => "run64: (plan refused)"
    | .ok pp => match runPreparedDense pp inputs with
        | .ok r => s!"run64: {showEnv r.env} | {warns r.warnings}"
        | .error e => s!"run64: ERROR {repr e.cause} | {warns e.warnings}"
  [ref, run]

/-- One entry from an already-scheduled program (the f32 line is only meaningful for programs whose
    declarations are not explicitly f64, so it is a plain signature-dtype probe, not a run). -/
def entryOfSched (name : String) (sched : ScheduledProgram) (inputs : HashMap String DenseTensor) : String :=
  String.intercalate "\n" ([s!"### {name}", s!"plan64: {planLine sched (sigOf .f64 inputs)}",
    s!"plan32: {planLine sched (sigOf .f32 inputs)}"] ++ runLines sched inputs)

/-- One entry from a surface program: compile the explicit-f64 form (as the tests do) and the default form. -/
def entryOfProg (name : String) (p : TLProgram) (inputs : HashMap String DenseTensor) : String :=
  let head := s!"### {name}"
  let dflt := match p.compileToScheduled.run 0 with
    | .error e _ => s!"plan32-default: COMPILE ERROR {repr e}"
    | .ok s _ => s!"plan32-default: {planLine s (sigOf .f32 inputs)}"
  match p.explicitF64.compileToScheduled.run 0 with
  | .error e _ => s!"{head}\ncompile: ERROR {repr e}\n{dflt}"
  | .ok s _ =>
    String.intercalate "\n" ([head, "compile: OK", s!"plan64: {planLine s (sigOf .f64 inputs)}", dflt]
      ++ runLines s inputs)

open LeanNCD.Eval.Plan.ScanCompileTest in
def diffScanFixtures : List (String × ScheduledProgram × HashMap String DenseTensor) :=
  [ ("A/selfRecur", selfRecurSched, selfRecurInputs)
  , ("B/coupled", coupledSched, coupledInputs)
  , ("C/scratch", scratchSched, scratchInputs)
  , ("D-E/contract", contractSched, contractInputs)
  , ("F/deepHistory", deepHistorySched, deepHistoryInputs)
  , ("G/extentOne", extentOneSched, deepHistoryInputs)
  , ("H/axisPos", axisPosSched, axisPosInputs)
  , ("I-J/multiBase", multiBaseSched, multiBaseInputs)
  , ("K-L/twoScans", twoScanSched, twoScanInputs)
  , ("M/scanWarnings", AdapterTest.scanWarnSched, AdapterTest.scanWarnInputs)
  , ("group1/leadingPointwiseScratch", leadingPointwiseScratch, leadingPointwiseScratchInputs)
  , ("group2/interleavedAxiswise", interleavedAxiswise, interleavedAxiswiseInputs)
  , ("group3/persistentNonlinRecur", persistentNonlinRecur, persistentNonlinRecurInputs)
  , ("group4/nonlinearBase", nonlinearBase, nonlinearBaseInputs)
  , ("group5/scratchToScratchToState", scratchToScratchToState, scratchToScratchToStateInputs)
  , ("group6/coupledScan", coupledScan, coupledScanInputs) ]

open LeanNCD.Eval.Plan.CtcExampleTest LeanNCD.Eval.Plan.ScatterSurfaceTest LeanNCD.Eval.Plan.B5NativeTest in
def surfaceFixtures : List (String × TLProgram × HashMap String DenseTensor) :=
  [ ("ctcShiftSum", ctcShiftSum, gsIn64 ctcShiftSumMainX ctcShiftSumMainExtra)
  , ("ctcKSum", ctcKSum, gsIn64 ctcKSumMainX ctcKSumMainExtra)
  , ("ctcShiftMax", ctcShiftMax, gsIn64 ctcShiftMaxMainX ctcShiftMaxMainExtra)
  , ("ctcKMax", ctcKMax, gsIn64 ctcKMaxMainX ctcKMaxMainExtra)
  , ("ctcShiftBool", ctcShiftBool, gsIn64 ctcShiftBoolMainX ctcShiftBoolMainExtra)
  , ("ctcKBool", ctcKBool, gsIn64 ctcKBoolMainX ctcKBoolMainExtra)
  , ("reachProg", ScanJaxGateTest.reachProg,
      HashMap.ofList [("Edge", ⟨[6, 6], (Array.range 36).map fun k =>
        if k / 6 + 1 == k % 6 then 1.0 else 0.0⟩)]) ]


/-! ## Pins: the A0 probe programs (refusals, look-ahead escapes, orphan bases, state-scatter diagnostics).
Their CURRENT behaviour is the baseline, including the known holes (assessment section 9); a deliberate change
(program item C8) re-captures them in the same commit as the fix. -/

namespace PinP1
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

def constructed : List (String × TLProgram × HashMap String DenseTensor) :=
  [ ("C1 S[j,l+1] := S[j,2*l]", c1, HashMap.ofList [("X", X2)])
  , ("C2 B[j,l+1] := A[j,2*l] (A written earlier in step)", c2, HashMap.ofList [("X", X2)])
  , ("C3 B[j,l+1] := A[j,2*l-l+1]", c3, HashMap.ofList [("X", X2)])
  , ("C4 2-D non-causal G[r+2,c] (unmerged)", c4, HashMap.ofList [("X", X1)])
  , ("C5 2-D causal G[r+1,c] (unmerged)", c5, HashMap.ofList [("X", X1)])
  , ("C6 2-D non-causal G[r,c+2] (unmerged)", c6, HashMap.ofList [("X", X1)]) ]


def entries : List String := constructed.map fun (n, p, i) => entryOfProg s!"pin/P1/{n}" p i
end PinP1

namespace PinP3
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

def X : DenseTensor := ⟨[2], #[1.0, 10.0]⟩
def U : DenseTensor := ⟨[2, 4], #[1.0, 2.0, 3.0, 4.0, 10.0, 20.0, 30.0, 40.0]⟩


def entries : List String :=
  [ entryOfProg "pin/P3/stateAheadUnmerged" stateAheadUnmerged (HashMap.ofList [("X", X)])
  , entryOfProg "pin/P3/stateAheadShift" stateAheadShift (HashMap.ofList [("X", X)])
  , entryOfProg "pin/P3/extAheadUnmerged" extAheadUnmerged (HashMap.ofList [("X", X), ("U", U)])
  , entryOfProg "pin/P3/extAheadShift" extAheadShift (HashMap.ofList [("X", X), ("U", U)])
  , entryOfProg "pin/P3/coupledAheadUnmerged" coupledAheadUnmerged (HashMap.ofList [("X", X)]) ]
end PinP3

namespace PinP4
def twoOrphans : TLProgram := tlprog!{
  axis o : ℕ = 2
  tensor f64 Z(o, n), W(o, m), X(o), Y(o)
  Z[o, 0] := X[o]
  W[o, 0] := Y[o]
}
-- (ii) one orphan base
def oneOrphan : TLProgram := tlprog!{
  axis o : ℕ = 2
  tensor f64 Z(o, n), X(o)
  Z[o, 0] := X[o]
}
-- (iii) two orphan bases beside a genuine scan
def orphansBesideScan : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  tensor f64 S(o, t), Z(o, n), W(o, m), X(o), Y(o)
  S[o, 0] := X[o]
  S[o, t +1] := S[o, t]
  Z[o, 0] := X[o]
  W[o, 0] := Y[o]
}
-- (iv) orphan bases with explicit iter extents declared for their second dims
def twoOrphansSized : TLProgram := tlprog!{
  iter n = 3
  iter m = 2
  axis o : ℕ = 2
  tensor f64 Z(o, n), W(o, m), X(o), Y(o)
  Z[o, 0] := X[o]
  W[o, 0] := Y[o]
}

def X : DenseTensor := ⟨[2], #[1.0, 2.0]⟩
def Y : DenseTensor := ⟨[2], #[10.0, 20.0]⟩


def entries : List String :=
  [ entryOfProg "pin/P4/twoOrphans" twoOrphans (HashMap.ofList [("X", X), ("Y", Y)])
  , entryOfProg "pin/P4/oneOrphan" oneOrphan (HashMap.ofList [("X", X)])
  , entryOfProg "pin/P4/orphansBesideScan" orphansBesideScan (HashMap.ofList [("X", X), ("Y", Y)])
  , entryOfProg "pin/P4/twoOrphansSized" twoOrphansSized (HashMap.ofList [("X", X), ("Y", Y)]) ]
end PinP4

namespace PinP6
/-- verbatim from StateScatterTest.crossScan -/
def crossScan : TLProgram := tlprog!{
  iter u = 3
  iter t = 3
  axis o : ℕ = 4
  axis p : ℕ = 2
  axis k : ℕ = 2
  tensor f64 S(p, u), A(p), Z(o, t), X(o), U(p, t)
  S[p, 0] := A[p]
  S[p, u +1] := S[p, u]
  Z[o, 0] := X[o]
  Z[2 * p + k, t +1] := S[p, 2] · U[p, t]
}
/-- ScatterSurfaceTest.scanMultiStep, retagged f64: the state-scatter image has 4 rows, G is 3 wide. -/
def scanMultiStep : TLProgram := tlprog!{
  iter l = 3
  tensor f64 G(j, l), X(j), W(j, k)
  G[j, 0] := X[j]
  G[j + k, l +1] := G[j, l] · W[j, k]
}
/-- The hand-written two-statement twin (user names the scratch `S`) for comparison. -/
def scanMultiStepTwin : TLProgram := tlprog!{
  iter l = 3
  tensor f64 G(j, l), S(j), X(j), W(j, k)
  G[j, 0] := X[j]
  S[j + k] := G[j, l] · W[j, k]
  G[j, l +1] := S[j]
}

def A : DenseTensor := ⟨[2], #[1.0, 2.0]⟩
def X4 : DenseTensor := ⟨[4], #[1.0, 2.0, 3.0, 4.0]⟩
def U : DenseTensor := ⟨[2, 3], #[1.0, 1.0, 1.0, 1.0, 1.0, 1.0]⟩
def X3 : DenseTensor := ⟨[3], #[1.0, 2.0, 3.0]⟩
def W : DenseTensor := ⟨[3, 2], #[1.0, 1.0, 1.0, 1.0, 1.0, 1.0]⟩


def entries : List String :=
  [ entryOfProg "pin/P6/crossScan" crossScan (HashMap.ofList [("A", A), ("X", X4), ("U", U)])
  , entryOfProg "pin/P6/scanMultiStep" scanMultiStep (HashMap.ofList [("X", X3), ("W", W)])
  , entryOfProg "pin/P6/scanMultiStepTwin" scanMultiStepTwin (HashMap.ofList [("X", X3), ("W", W)]) ]
end PinP6

def entries : List String :=
  diffScanFixtures.map (fun (n, s0, i) => entryOfSched n (ScanCompileTest.explicitF64Sched s0) i)
  ++ surfaceFixtures.map (fun (n, p, i) => entryOfProg s!"surface/{n}" p i)
  ++ PropertyOracle.enumScanCases.zipIdx.map (fun (c, i) => entryOfProg s!"enumScanCase/{i}" c.prog c.inputs)
  ++ DifferentialTest.scanScatterPrograms.map (fun (n, p, i, _) => entryOfProg s!"scanScatter/{n}" p i)
  ++ PinP1.entries ++ PinP3.entries ++ PinP4.entries ++ PinP6.entries
  ++ PropertyOracle.enumPrograms.zipIdx.map (fun ((p, i), k) => entryOfProg s!"enumProgram/{k}" p i)

end Golden

def main : IO Unit := do
  for e in Golden.entries do IO.println e
