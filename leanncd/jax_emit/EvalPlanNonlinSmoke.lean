import LeanNCD.Eval.Entry
import LeanNCD.DSL.Compile
import LeanNCD.Eval.Plan.Adapter32
import EvalPlanCodegen
import Eval.Plan.ScanCompileTest

/-!
# JAX pointwise/axiswise smoke — driver (JAX pointwise slice, tolerance-compared)

Emits static plan DATA (`renderAffinePlanNamed`) for source programs whose prepared plan CONTAINS
`.pointwise`/`.axiswise` steps, plus the Lean reference worker's own result (`runPreparedDense` /
`runPreparedDense32`) as raw bit payloads, for `evalplan_nonlin_smoke.py` to compare against the
committed runtime (`evalplan_affine_runtime.py`) WITHIN A TOLERANCE (the libm-vs-XLA `exp`/`tanh`/
`pow`/`sqrt` difference). Two outputs: argv[0] the binary64 module, argv[1] the binary32 module.
Like the other drivers it lives outside every Lake target; run via `lake env lean --run`
(`run-evalplan-nonlin.sh`).

Every fixture asserts, before any Python is written, that its prepared plan really has at least the
expected number of pointwise/axiswise steps (a program that silently compiled to plain assignments
would test nothing), that `einsumOnly` and the evidence door (`lowerCheckPlanToCandidate`) still
refuse it (a convolution's strided or dilated read is refused by `einsumOnly` with `nonProjectionRow`, a biased
one with `nonzeroAffineBias`), and that `affineReference` renders it. A fixture with an inline unary read (`unaryOk`)
is the one place those two doors refuse with `unaryFactor` (binary64) instead of `unsupportedStep`:
they keep refusing unary reads; only `affineReference` admits one.
The diagonal-SSM fixtures, like the scan survey, are explicitly marked `linear_ok`: they test a linear
scan and its convolution interpretation without adding an artificial nonlinearity.
-/

namespace JaxBridge.NonlinSmoke

open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan Std
open JaxBridge

/-- Local copy of `EvalPlanScatterSmoke`'s binary32 payload renderer (a `main` file cannot be
    imported). Parked: factor the drivers' copies into `EvalPlanCodegen`. -/
def pyTensorEntry32 (t : DenseTensor32) : String :=
  "{\"shape\": " ++ pyShapeTuple t.shape.toArray ++ ", \"dtype\": \"float32\", \"bits\": [" ++
  String.intercalate ", " (t.data.toList.map fun x => toString x.toBits) ++ "]}"

/-- The prepared plan's steps with every `.scan` step replaced by its base-block then step-block steps
    (blocks hold ordinary steps), so a scan's nonlinearities and unary reads are counted like any
    other fixture's. A plan without a scan is returned unchanged. The scan itself is counted by
    `countScans`. -/
def flatSteps (p : PreparedPlan) : Array PlanStep :=
  let asPlan : BlockStep → PlanStep
    | .assign a => .local (.assign a) | .pointwise q => .local (.pointwise q)
    | .axiswise a => .local (.axiswise a) | .scatter s => .local (.scatter s)
  p.plan.raw.steps.foldl (fun acc st => match st with
    | .scan sc => acc ++ sc.baseBlock.steps.map asPlan ++ sc.stepBlock.steps.map asPlan
    | _ => acc.push st) #[]

/-- Number of `.scan` steps of the prepared plan (top level). -/
def countScans (p : PreparedPlan) : Nat :=
  p.plan.raw.steps.foldl (fun n st => match st with | .scan _ => n + 1 | _ => n) 0

def countSteps (p : PreparedPlan) : Nat × Nat :=
  (flatSteps p).foldl (fun (pw, aw) st => match st with
    | .local (.pointwise _) => (pw + 1, aw) | .local (.axiswise _) => (pw, aw + 1) | _ => (pw, aw)) (0, 0)

/-- Exact step-kind counts `(assign, pointwise, axiswise)`; any other step kind is counted nowhere,
    so a plan with a scatter or scan step fails an exact pin. -/
def countKinds (p : PreparedPlan) : Nat × Nat × Nat :=
  (flatSteps p).foldl (fun (a, pw, aw) st => match st with
    | .local (.assign _) => (a + 1, pw, aw) | .local (.pointwise _) => (a, pw + 1, aw)
    | .local (.axiswise _) => (a, pw, aw + 1) | _ => (a, pw, aw)) (0, 0, 0)

/-- Number of `.scatter` steps inside the step blocks of the plan's scans (a scratch scatter in a scan step). -/
def countScanScatters (p : PreparedPlan) : Nat :=
  p.plan.raw.steps.foldl (fun n st => match st with
    | .scan sc => sc.stepBlock.steps.foldl (fun n s => match s with | .scatter _ => n + 1 | _ => n) n
    | _ => n) 0

/-- Number of inline unary reads in one assignment's terms. -/
def unaryReads (a : AssignPlan) : Nat :=
  a.terms.foldl (fun n t => t.factors.foldl (fun n f => match f with
    | .read r => if r.unary.isSome then n + 1 else n
    | .iverson _ => n) n) 0

/-- Number of inline unary reads in the prepared plan's assignment steps and in the compute half of
    its scatter steps (the runtime applies a scatter's compute half with the assignment machinery). -/
def countUnary (p : PreparedPlan) : Nat :=
  (flatSteps p).foldl (fun n st => match st with
    | .local (.assign a) => n + unaryReads a
    | .local (.scatter s) => n + unaryReads s.compute
    | _ => n) 0

/-- The assertions every fixture shares; returns the rendered plan data. `exact`, when given, pins
    the total step count and the `(assign, pointwise, axiswise)` counts exactly, so a silent change
    to how a program compiles is loud. For a scan fixture those counts are over the steps INSIDE the
    scan's base and step blocks (`flatSteps`), and `scans` pins the number of scan steps (default 0:
    a fixture that unexpectedly compiles to a scan fails). `scanScatters` pins the number of scatter
    steps inside scan step blocks (default 0); `exact` counts them on top of its three kinds. -/
def checkAndRender (name : String) (p : PreparedPlan) (minPw minAw : Nat)
    (exact : Option (Nat × Nat × Nat) := none) (unaryOk : Bool := false) (scans : Nat := 0)
    (scanScatters : Nat := 0) : IO String := do
  unless countScans p == scans do
    throw (IO.userError s!"{name}: expected {scans} scan step(s), prepared plan has {countScans p}")
  unless countScanScatters p == scanScatters do
    throw (IO.userError s!"{name}: expected {scanScatters} scatter step(s) in scan step blocks, prepared plan has {countScanScatters p}")
  let (pw, aw) := countSteps p
  unless pw ≥ minPw && aw ≥ minAw do
    throw (IO.userError s!"{name}: expected >= {minPw} pointwise and >= {minAw} axiswise steps, prepared plan has {pw} and {aw}")
  if let some (ea, epw, eaw) := exact then
    let (a, pw', aw') := countKinds p
    unless (a, pw', aw') == (ea, epw, eaw) && (flatSteps p).size == ea + epw + eaw + scanScatters do
      throw (IO.userError s!"{name}: expected {ea} assign / {epw} pointwise / {eaw} axiswise ({ea + epw + eaw} steps), prepared plan has {a} / {pw'} / {aw'} ({(flatSteps p).size} steps)")
  match generateNamed .einsumOnly p with
  | .error (.unsupportedStep _) | .error (.unsupportedStorageKind _) => pure ()
  | .error (.nonProjectionRow ..) | .error (.nonzeroAffineBias ..) => pure ()
  | .error (.unaryFactor _ _ _) => unless unaryOk do throw (IO.userError s!"{name}: einsumOnly refused with unaryFactor on a fixture without a unary read")
  | other => throw (IO.userError s!"{name}: einsumOnly did not refuse: {repr other.toOption}")
  match lowerCheckPlanToCandidate p with
  | .error (.unsupportedStep _) | .error (.unsupportedStorageKind _) => pure ()
  | .error (.unaryFactor _ _ _) => unless unaryOk do throw (IO.userError s!"{name}: the evidence door refused with unaryFactor on a fixture without a unary read")
  | _ => throw (IO.userError s!"{name}: the evidence door did not refuse")
  match renderAffinePlanNamed p with
  | .ok s => pure s
  | .error e => throw (IO.userError s!"{name} affineReference render failed: {repr e}")

def scheduled (name : String) (prog : TLProgram) : IO ScheduledProgram :=
  match prog.compileToScheduled.run 0 with
  | .ok s _ => pure s
  | .error e _ => throw (IO.userError s!"{name} compile failed: {repr e}")

def prepared (name : String) (sched : ScheduledProgram) (sig : InputSignature) : IO PreparedPlan :=
  match prepareEvalPlan sched sig with
  | .ok p => pure p
  | .error f => throw (IO.userError s!"{name} prepare failed: {LeanNCD.Eval.Plan.PlanCompileCause.render f.cause}")

def header (name : String) (p : PreparedPlan) (planData : String) : String :=
  let (pw, aw) := countSteps p
  "{\"name\": " ++ pyStrLit name ++ ", \"kind\": \"named\", \"n_pointwise\": " ++ toString pw ++
    ", \"n_axiswise\": " ++ toString aw ++ ", \"n_unary\": " ++ toString (countUnary p) ++
    ", \"plan\": " ++ planData

/-- The body of one binary64 named fixture, over an already scheduled program (shared by `fixture64` and
    the scan survey's `surveyFixture64`). -/
def fixtureOfSched64 (name : String) (sched : ScheduledProgram) (inputs : HashMap String DenseTensor)
    (minPw : Nat) (minAw : Nat) (exact : Option (Nat × Nat × Nat))
    (unaryOk : Bool) (scans : Nat) (scanScatters : Nat := 0) : IO String := do
  let p ← prepared name sched (InputSignature.ofDenseInputs inputs)
  let planData ← checkAndRender name p minPw minAw exact unaryOk scans scanScatters
  let report ← match runPreparedDense p inputs with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{name} Dense run failed: {repr e.cause}")
  let mut ins : Array String := #[]
  for b in p.bindings.requiredInputs.bindings do
    let t ← match inputs[b.name]? with
      | some t => pure t
      | none => throw (IO.userError s!"{name}: missing input {b.name}")
    ins := ins.push (pyStrLit b.name ++ ": " ++ pyTensorEntry t)
  let mut outs : Array String := #[]
  for b in p.bindings.materializedNames do
    let t ← match report.env[b.name]? with
      | some t => pure t
      | none => throw (IO.userError s!"{name}: materialized {b.name} absent")
    outs := outs.push (pyStrLit b.name ++ ": " ++ pyTensorEntry t)
  pure (header name p planData ++ ", \"inputs\": {" ++ String.intercalate ", " ins.toList ++
    "}, \"expected\": {" ++ String.intercalate ", " outs.toList ++ "}}")

/-- One binary64 named fixture. -/
def fixture64 (name : String) (prog : TLProgram) (inputs : HashMap String DenseTensor)
    (minPw : Nat := 0) (minAw : Nat := 0) (exact : Option (Nat × Nat × Nat) := none)
    (unaryOk : Bool := false) (scans : Nat := 0) (scanScatters : Nat := 0) : IO String := do
  fixtureOfSched64 name (← scheduled name prog) inputs minPw minAw exact unaryOk scans scanScatters

/-- The binary32 sibling, over `runPreparedDense32`; also pins that the plan is binary32. -/
def fixture32 (name : String) (prog : TLProgram) (inputs : NamedDenseEnv32)
    (minPw : Nat := 0) (minAw : Nat := 0) (exact : Option (Nat × Nat × Nat) := none)
    (unaryOk : Bool := false) (scans : Nat := 0) (scanScatters : Nat := 0) : IO String := do
  let sched ← scheduled name prog
  let sig ← match InputSignature.ofDenseInputs32ForDecls sched.decls inputs with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"{name} binary32 signature failed: {repr e}")
  let p ← prepared name sched sig
  unless p.plan.storageKind == .float32 do throw (IO.userError s!"{name} is not a binary32 plan")
  let planData ← checkAndRender name p minPw minAw exact unaryOk scans scanScatters
  let report ← match runPreparedDense32 p inputs with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{name} binary32 Dense run failed: {repr e.cause}")
  let mut ins : Array String := #[]
  for b in p.bindings.requiredInputs.bindings do
    let t ← match inputs[b.name]? with
      | some t => pure t
      | none => throw (IO.userError s!"{name}: missing input {b.name}")
    ins := ins.push (pyStrLit b.name ++ ": " ++ pyTensorEntry32 t)
  let mut outs : Array String := #[]
  for b in p.bindings.materializedNames do
    let t ← match report.env[b.name]? with
      | some t => pure t
      | none => throw (IO.userError s!"{name}: materialized {b.name} absent")
    outs := outs.push (pyStrLit b.name ++ ": " ++ pyTensorEntry32 t)
  pure (header name p planData ++ ", \"inputs\": {" ++ String.intercalate ", " ins.toList ++
    "}, \"expected\": {" ++ String.intercalate ", " outs.toList ++ "}}")

def t64 (shape : List Nat) (data : Array Float) : DenseTensor := ⟨shape, data⟩
def t32 (shape : List Nat) (data : Array Float) : DenseTensor32 :=
  ⟨shape, data.map Float.toFloat32⟩
def env64 (xs : List (String × DenseTensor)) : HashMap String DenseTensor := HashMap.ofList xs
def env32 (xs : List (String × DenseTensor32)) : NamedDenseEnv32 := HashMap.ofList xs

/-! ## Programs (binary64; the binary32 siblings differ only in the `f32` tag) -/

-- All five pointwise functions over one input (negative, zero, signed zero, positive).
def pwProg : TLProgram := tlprog!{
  axis i : ℕ = 7
  tensor f64 X(i), R(i), S(i), Th(i), G(i), L(i)
  R[i] := relu(X[i])
  S[i] := sigmoid(X[i])
  Th[i] := tanh(X[i])
  G[i] := gelu(X[i])
  L[i] := leakyrelu(X[i])
}
-- The three axiswise functions along the last axis of a `[2, 4]` tensor.
def awProg : TLProgram := tlprog!{
  axis q : ℕ = 2
  axis s : ℕ = 4
  tensor f64 A(q, s), Sm(q, s), Nm(q, s), L2(q, s)
  Sm[q, s.] := softmax(A[q, s])
  Nm[q, s.] := normalize(A[q, s])
  L2[q, s.] := l2normalize(A[q, s])
}
-- Causal mask `s ≤ q` (donor: `test/Eval/EvalExamplesTest.lean` example 2): softmax, normalize, L2.
def causalProg : TLProgram := tlprog!{
  axis q : ℕ = 3
  axis s : ℕ = 3
  tensor f64 X(q, s), Sm(q, s), Nm(q, s), L2(q, s)
  Sm[q, s.] := softmax(where s ≤ q)(X[q, s])
  Nm[q, s.] := normalize(where s ≤ q)(X[q, s])
  L2[q, s.] := l2normalize(where s ≤ q)(X[q, s])
}
-- Strict mask `s < q`: row q=0 has NO unmasked entry (all zeros, not uniform).
def allMaskedProg : TLProgram := tlprog!{
  axis q : ℕ = 3
  axis s : ℕ = 3
  tensor f64 X(q, s), Sm(q, s), Nm(q, s)
  Sm[q, s.] := softmax(where s < q)(X[q, s])
  Nm[q, s.] := normalize(where s < q)(X[q, s])
}
-- Softmax over the FIRST axis (`q.`), a non-last axis, of a `[3, 2]` tensor.
def firstAxisProg : TLProgram := tlprog!{
  axis q : ℕ = 3
  axis s : ℕ = 2
  tensor f64 A(q, s), Y(q, s)
  Y[q., s] := softmax(A[q, s])
}
-- Rank 3: softmax over the last axis and over the MIDDLE axis.
def rank3Prog : TLProgram := tlprog!{
  axis b : ℕ = 2
  axis q : ℕ = 2
  axis s : ℕ = 3
  tensor f64 A(b, q, s), Last(b, q, s), Mid(b, q, s)
  Last[b, q, s.] := softmax(A[b, q, s])
  Mid[b, q., s] := softmax(A[b, q, s])
}
-- assign -> pointwise (donor: example 10) and assign -> axiswise (donor: example 12 unmasked).
def chainProg : TLProgram := tlprog!{
  axis i : ℕ = 2
  axis k : ℕ = 2
  axis q : ℕ = 2
  axis s : ℕ = 2
  axis d : ℕ = 2
  tensor f64 W(i, k), X(k), Y(i), Q(q, d), K(s, d), A(q, s)
  Y[i] := relu(W[i, k] · X[k])
  A[q, s.] := softmax(Q[q, d] · K[s, d])
}
-- Reduction ORDER: one row whose left-to-right sum differs from every other order. `[1e16, 1, -1e16, 1]`:
-- the forward fold gives 1 (so the row is `x / 1`), the reversed fold and the pairwise tree give 0
-- (so the row would be all zeros).
def orderProg : TLProgram := tlprog!{
  axis s : ℕ = 4
  tensor f64 A(s), Nm(s)
  Nm[s.] := normalize(A[s])
}
-- The repo's one-layer transformer (donor: `test/Eval/EvalExamplesTest.lean` example 12, nine
-- equations verbatim), explicit binary64. Sizes SEQ=3 (q, s), D=4 (m), H=2 (h), K=2 (k), DFF=4 (d).
-- Plan: 10 assignments, 3 axiswise (causal softmax, two normalize), 1 pointwise (relu).
-- Every tensor is declared `f64` by hand (what `TLProgram.explicitF64` would add): that helper lives
-- in the test library, which this driver's run script does not build.
def transformerProg : TLProgram := tlprog!{
  tensor f64 X(q, m), W_Q(h, k, m), W_K(h, k, m), W_V(h, k, m), W_O(m, h, k), W_in(d, m), W_out(m, d)
  tensor f64 Q(q, h, k), K(s, h, k), V(s, h, k), AttnOut(q, h, k), Attn(q, m), F(q, d), Y(q, m)
  Q[q, h, k]       := W_Q[h, k, m] · X[q, m]
  K[s, h, k]       := W_K[h, k, m] · X[s, m]
  V[s, h, k]       := W_V[h, k, m] · X[s, m]
  tensor f64 S(h, q, s)
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, h, k])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[m, h, k] · AttnOut[q, h, k]
  tensor f64 A(q, m)
  A[q, m.]         := normalize(Attn[q, m] + X[q, m])
  F[q, d]          := relu(W_in[d, m] · A[q, m])
  Y[q, m]          := W_out[m, d] · F[q, d]
  tensor f64 H(q, m)
  H[q, m.]         := normalize(Y[q, m] + A[q, m])
}

def pwProg32 : TLProgram := tlprog!{
  axis i : ℕ = 7
  tensor f32 X(i), R(i), S(i), Th(i), G(i), L(i)
  R[i] := relu(X[i])
  S[i] := sigmoid(X[i])
  Th[i] := tanh(X[i])
  G[i] := gelu(X[i])
  L[i] := leakyrelu(X[i])
}
def awProg32 : TLProgram := tlprog!{
  axis q : ℕ = 2
  axis s : ℕ = 4
  tensor f32 A(q, s), Sm(q, s), Nm(q, s), L2(q, s)
  Sm[q, s.] := softmax(A[q, s])
  Nm[q, s.] := normalize(A[q, s])
  L2[q, s.] := l2normalize(A[q, s])
}
def causalProg32 : TLProgram := tlprog!{
  axis q : ℕ = 3
  axis s : ℕ = 3
  tensor f32 X(q, s), Sm(q, s), Nm(q, s), L2(q, s)
  Sm[q, s.] := softmax(where s ≤ q)(X[q, s])
  Nm[q, s.] := normalize(where s ≤ q)(X[q, s])
  L2[q, s.] := l2normalize(where s ≤ q)(X[q, s])
}
def allMaskedProg32 : TLProgram := tlprog!{
  axis q : ℕ = 3
  axis s : ℕ = 3
  tensor f32 X(q, s), Sm(q, s), Nm(q, s)
  Sm[q, s.] := softmax(where s < q)(X[q, s])
  Nm[q, s.] := normalize(where s < q)(X[q, s])
}
def firstAxisProg32 : TLProgram := tlprog!{
  axis q : ℕ = 3
  axis s : ℕ = 2
  tensor f32 A(q, s), Y(q, s)
  Y[q., s] := softmax(A[q, s])
}
def rank3Prog32 : TLProgram := tlprog!{
  axis b : ℕ = 2
  axis q : ℕ = 2
  axis s : ℕ = 3
  tensor f32 A(b, q, s), Last(b, q, s), Mid(b, q, s)
  Last[b, q, s.] := softmax(A[b, q, s])
  Mid[b, q., s] := softmax(A[b, q, s])
}
def chainProg32 : TLProgram := tlprog!{
  axis i : ℕ = 2
  axis k : ℕ = 2
  axis q : ℕ = 2
  axis s : ℕ = 2
  axis d : ℕ = 2
  tensor f32 W(i, k), X(k), Y(i), Q(q, d), K(s, d), A(q, s)
  Y[i] := relu(W[i, k] · X[k])
  A[q, s.] := softmax(Q[q, d] · K[s, d])
}
def orderProg32 : TLProgram := tlprog!{
  axis s : ℕ = 4
  tensor f32 A(s), Nm(s)
  Nm[s.] := normalize(A[s])
}
-- The same transformer under the default-f32 reading: only the two declarations that pin an
-- axiswise output's axis order remain, untyped (a plain tensor is binary32); no `explicitF64`.
def transformerProg32 : TLProgram := tlprog!{
  Q[q, h, k]       := W_Q[h, k, m] · X[q, m]
  K[s, h, k]       := W_K[h, k, m] · X[s, m]
  V[s, h, k]       := W_V[h, k, m] · X[s, m]
  tensor S(h, q, s)
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, h, k])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[m, h, k] · AttnOut[q, h, k]
  tensor A(q, m)
  A[q, m.]         := normalize(Attn[q, m] + X[q, m])
  F[q, d]          := relu(W_in[d, m] · A[q, m])
  Y[q, m]          := W_out[m, d] · F[q, d]
  tensor H(q, m)
  H[q, m.]         := normalize(Y[q, m] + A[q, m])
}

-- The same layer with a REAL RMSNorm, `z / sqrt(mean(z^2) + eps)`, in place of the `normalize` stand-in
-- (a sum-normalisation). Each norm is the `unaryLnProg` chain: `Ss` = mean of squares (`Inv` = 1/m per
-- lane), `Ve = Ss + Eps` (eps > 0, so sqrt's argument is >= eps: Lean-ok), `Sd = sqrt(Ve)`, then
-- `z / Sd` (recip, a unary read of the intermediate `Sd`, times the plain `z`). The only axiswise step
-- left is the causal softmax; the only pointwise step is relu. Every tensor is declared `f64` by hand.
def transformerRmsProg : TLProgram := tlprog!{
  tensor f64 X(q, m), W_Q(h, k, m), W_K(h, k, m), W_V(h, k, m), W_O(m, h, k), W_in(d, m), W_out(m, d)
  tensor f64 Inv(m), Eps(q)
  tensor f64 Q(q, h, k), K(s, h, k), V(s, h, k), AttnOut(q, h, k), Attn(q, m), F(q, d), Y(q, m)
  tensor f64 Z1(q, m), Ss1(q), Ve1(q), Sd1(q), Z2(q, m), Ss2(q), Ve2(q), Sd2(q)
  Q[q, h, k]       := W_Q[h, k, m] · X[q, m]
  K[s, h, k]       := W_K[h, k, m] · X[s, m]
  V[s, h, k]       := W_V[h, k, m] · X[s, m]
  tensor f64 S(h, q, s)
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, h, k])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[m, h, k] · AttnOut[q, h, k]
  Z1[q, m]         := Attn[q, m] + X[q, m]
  Ss1[q]           := Z1[q, m] · Z1[q, m] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  tensor f64 A(q, m)
  A[q, m]          := Z1[q, m] / Sd1[q]
  F[q, d]          := relu(W_in[d, m] · A[q, m])
  Y[q, m]          := W_out[m, d] · F[q, d]
  Z2[q, m]         := Y[q, m] + A[q, m]
  Ss2[q]           := Z2[q, m] · Z2[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  tensor f64 H(q, m)
  H[q, m]          := Z2[q, m] / Sd2[q]
}
def transformerRmsProg32 : TLProgram := tlprog!{
  Q[q, h, k]       := W_Q[h, k, m] · X[q, m]
  K[s, h, k]       := W_K[h, k, m] · X[s, m]
  V[s, h, k]       := W_V[h, k, m] · X[s, m]
  tensor S(h, q, s)
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, h, k])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[m, h, k] · AttnOut[q, h, k]
  Z1[q, m]         := Attn[q, m] + X[q, m]
  Ss1[q]           := Z1[q, m] · Z1[q, m] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  tensor A(q, m)
  A[q, m]          := Z1[q, m] / Sd1[q]
  F[q, d]          := relu(W_in[d, m] · A[q, m])
  Y[q, m]          := W_out[m, d] · F[q, d]
  Z2[q, m]         := Y[q, m] + A[q, m]
  Ss2[q]           := Z2[q, m] · Z2[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  tensor H(q, m)
  H[q, m]          := Z2[q, m] / Sd2[q]
}

-- relu alone, so a NaN input leaves the output finite (Lean's `relu NaN = +0`: `max 0 x` is `x` only
-- when `0 ≤ x`); the other four functions would return NaN and are covered by `pw`/`pw32`.
def reluNanProg : TLProgram := tlprog!{
  axis i : ℕ = 4
  tensor f64 X(i), R(i)
  R[i] := relu(X[i])
}
def reluNanProg32 : TLProgram := tlprog!{
  axis i : ℕ = 4
  tensor f32 X(i), R(i)
  R[i] := relu(X[i])
}

-- One inline unary read whose last output lane reads out of bounds: `A[i + 1]` at `i = 2` is
-- `A[3]`, zero-padded, and Dense applies `exp` AFTER the pad, so that lane is `exp 0 = 1` (a runtime
-- that applied `exp` before the pad, or dropped it, would give 0 or the raw padded value there).
-- Every lane is a Lean-ok input (`exp` is total).
def unaryExpProg : TLProgram := tlprog!{
  axis i : ℕ = 3
  tensor f64 A(i), E(i)
  E[i] := exp(A[i + 1])
}
def unaryExpProg32 : TLProgram := tlprog!{
  axis i : ℕ = 3
  tensor f32 A(i), E(i)
  E[i] := exp(A[i + 1])
}

-- The five remaining unary ops, one output each (`recip` is the source's friendly division
-- `Nn[i] / Rr[i]`, i.e. `Nn * recip(Rr)`, so it is also a unary-times-plain product). Every lane is
-- a Lean-ok input: `log` over strictly positive `Pp`, `sqrt` over `Qq` incl. an exact `0.0` (ok),
-- `recip` over nonzero `Rr` of both signs. `sin`/`cos` share `Tt`, so swapping them changes every lane.
def unaryOpsProg : TLProgram := tlprog!{
  axis i : ℕ = 4
  tensor f64 Pp(i), Qq(i), Tt(i), Rr(i), Nn(i), Lg(i), Sq(i), Sn(i), Cs(i), Rc(i)
  Lg[i] := log(Pp[i])
  Sq[i] := sqrt(Qq[i])
  Sn[i] := sin(Tt[i])
  Cs[i] := cos(Tt[i])
  Rc[i] := Nn[i] / Rr[i]
}
def unaryOpsProg32 : TLProgram := tlprog!{
  axis i : ℕ = 4
  tensor f32 Pp(i), Qq(i), Tt(i), Rr(i), Nn(i), Lg(i), Sq(i), Sn(i), Cs(i), Rc(i)
  Lg[i] := log(Pp[i])
  Sq[i] := sqrt(Qq[i])
  Sn[i] := sin(Tt[i])
  Cs[i] := cos(Tt[i])
  Rc[i] := Nn[i] / Rr[i]
}
-- A unary read between two plain reads in one term. This pins that the unary attaches to ITS OWN
-- factor (`Aa · sin(Bb) · Cc`); it does not pin the product order, since a reordering differs by
-- about 1e-16 relative, inside the comparison tolerance.
def unaryMixProg : TLProgram := tlprog!{
  axis i : ℕ = 3
  tensor f64 Aa(i), Bb(i), Cc(i), Mx(i)
  Mx[i] := Aa[i] · sin(Bb[i]) · Cc[i]
}
def unaryMixProg32 : TLProgram := tlprog!{
  axis i : ℕ = 3
  tensor f32 Aa(i), Bb(i), Cc(i), Mx(i)
  Mx[i] := Aa[i] · sin(Bb[i]) · Cc[i]
}
-- A unary read inside a REDUCED axis: `Zr[i] = Σ_j exp(Vv[i, j]) · Ww[j]`, so the per-row fold sums
-- unary-applied factors.
def unaryRedProg : TLProgram := tlprog!{
  axis i : ℕ = 2
  axis j : ℕ = 3
  tensor f64 Vv(i, j), Ww(j), Zr(i)
  Zr[i] := exp(Vv[i, j]) · Ww[j]
}
def unaryRedProg32 : TLProgram := tlprog!{
  axis i : ℕ = 2
  axis j : ℕ = 3
  tensor f32 Vv(i, j), Ww(j), Zr(i)
  Zr[i] := exp(Vv[i, j]) · Ww[j]
}

-- LayerNorm-with-eps shape, from source: `Vs` = mean of squares (`Inv` = 1/3 per lane), `Ve = Vs + eps`
-- (eps > 0, so sqrt's argument is >= eps), `Sd = sqrt(Ve)` (unary read of an intermediate) and
-- `Yl = Xl / Sd` (recip, a unary read of the intermediate `Sd`, times the plain `Xl`).
def unaryLnProg : TLProgram := tlprog!{
  axis i : ℕ = 2
  axis k : ℕ = 3
  tensor f64 Xl(i, k), Inv(k), Eps(i), Vs(i), Ve(i), Sd(i), Yl(i, k)
  Vs[i] := Xl[i, k] · Xl[i, k] · Inv[k]
  Ve[i] := Vs[i] + Eps[i]
  Sd[i] := sqrt(Ve[i])
  Yl[i, k] := Xl[i, k] / Sd[i]
}
def unaryLnProg32 : TLProgram := tlprog!{
  axis i : ℕ = 2
  axis k : ℕ = 3
  tensor f32 Xl(i, k), Inv(k), Eps(i), Vs(i), Ve(i), Sd(i), Yl(i, k)
  Vs[i] := Xl[i, k] · Xl[i, k] · Inv[k]
  Ve[i] := Vs[i] + Eps[i]
  Sd[i] := sqrt(Ve[i])
  Yl[i, k] := Xl[i, k] / Sd[i]
}
-- Empty source: a constant read `Ae[0]` of a ZERO-extent tensor by a non-empty iteration; the read is
-- out of bounds on every lane, so Dense zero-pads and applies `exp`: `exp 0 = 1` per lane.
def unaryEmptyProg : TLProgram := tlprog!{
  axis e : ℕ = 0
  axis i : ℕ = 3
  tensor f64 Ae(e), Ee(i)
  Ee[i] := exp(Ae[0])
}
def unaryEmptyProg32 : TLProgram := tlprog!{
  axis e : ℕ = 0
  axis i : ℕ = 3
  tensor f32 Ae(e), Ee(i)
  Ee[i] := exp(Ae[0])
}

-- An inline unary read in a SCATTER's compute half. `Ye[2 * i] := exp(A[i + 1])`: the last source lane
-- reads `A[3]` out of bounds, so Dense pads then applies `exp` and writes `exp 0 = 1` into cell 4
-- (apply-then-pad would write 0); odd cells are never written. `Ys[2 * i] := sin(V[i, j]) · W[j]`: the
-- unary sits under a contraction inside the compute half (the placement fold then sees one write per cell).
def unaryScatterProg : TLProgram := tlprog!{
  axis i : ℕ = 3
  axis j : ℕ = 2
  axis k : ℕ = 6
  tensor f64 A(i), V(i, j), W(j), Ye(k), Ys(k)
  Ye[2 * i] := exp(A[i + 1])
  Ys[2 * i] := sin(V[i, j]) · W[j]
}
def unaryScatterProg32 : TLProgram := tlprog!{
  axis i : ℕ = 3
  axis j : ℕ = 2
  axis k : ℕ = 6
  tensor f32 A(i), V(i, j), W(j), Ye(k), Ys(k)
  Ye[2 * i] := exp(A[i + 1])
  Ys[2 * i] := sin(V[i, j]) · W[j]
}
-- The sinusoidal timestep embedding that motivates the scatter opt-in: the unary reads an intermediate
-- (`Arg = Ph · Om = [1, 0.1]`), the scatter places it at the even cells (`Te = [sin 1, 0, sin 0.1, 0]`).
def unaryScatterTeProg : TLProgram := tlprog!{
  axis i : ℕ = 2
  axis k : ℕ = 4
  tensor f64 Ph(i), Om(i), Arg(i), Te(k)
  Arg[i] := Ph[i] · Om[i]
  Te[2 * i] := sin(Arg[i])
}
def unaryScatterTeProg32 : TLProgram := tlprog!{
  axis i : ℕ = 2
  axis k : ℕ = 4
  tensor f32 Ph(i), Om(i), Arg(i), Te(k)
  Arg[i] := Ph[i] · Om[i]
  Te[2 * i] := sin(Arg[i])
}
def unaryScatterA : Array Float := #[0.5, -1.0, 2.0]
def unaryScatterV : Array Float := #[0.5, -1.0, 2.0, 3.0, -0.25, 1.5]
def unaryScatterW : Array Float := #[1.5, -0.5]
def unaryScatterOm : Array Float := #[1.0, 0.1]
def unaryScatterPh : Array Float := #[1.0, 1.0]

/-! ## Inputs (shared by both precisions; `t32` narrows) -/

def pwX : Array Float := #[-3.0, -0.5, 0.0, -0.0, 0.5, 1.0, 2.5]
def awPlain : Array Float := #[1.0, 2.0, 3.0, 4.0, 0.5, -1.5, 2.0, 0.25]
def awZeroSum : Array Float := #[1.0, -1.0, 2.0, -2.0, 3.0, -3.0, 0.5, -0.5]
def awZero : Array Float := #[0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
def awLarge : Array Float := #[1000.0, 1001.0, 999.0, 1000.0, -1000.0, -1001.0, 5.0, 6.0]
-- Every entry of row 0 is below `-999`, so a row max folded from `0` instead of from the row's own first
-- entry makes `exp (x - 0)` underflow to exactly 0 and the whole row collapse to zeros (Lean: a real
-- distribution). Row 1 is large-negative too.
def awNegLarge : Array Float := #[-1000.0, -1001.0, -999.0, -1000.0, -500.0, -501.0, -502.0, -503.0]
-- Causal mask `s ≤ q`: every MASKED entry (row 0: s = 1, 2; row 1: s = 2) is huge. A row max that
-- includes masked entries makes `exp (x - 2000)` underflow and the row collapse to zeros.
def causalBig : Array Float := #[0.5, 1000.0, 2000.0, 1.5, 0.25, 900.0, 3.0, 1.0, -2.0]
def nanX : Float := 0.0 / 0.0
def reluNanX : Array Float := #[nanX, -1.0, 2.0, 0.0]
def unaryExpA : Array Float := #[0.5, -1.0, 2.0]
def unaryPp : Array Float := #[0.25, 1.0, 2.0, 7.5]
def unaryQq : Array Float := #[0.0, 0.25, 2.0, 9.0]
def unaryTt : Array Float := #[0.5, -1.0, 2.0, 3.0]
def unaryRr : Array Float := #[0.5, -2.0, 4.0, -0.125]
def unaryNn : Array Float := #[1.0, 3.0, -2.0, 5.0]
def unaryAa : Array Float := #[1.5, -2.0, 0.5]
def unaryBb : Array Float := #[0.5, -1.0, 2.0]
def unaryCc : Array Float := #[3.0, 0.25, -1.5]
def unaryVv : Array Float := #[0.5, -1.0, 2.0, 1.5, 0.25, -0.75]
def unaryWw : Array Float := #[1.0, -0.5, 2.0]
def unaryXl : Array Float := #[1.0, 2.0, 3.0, -1.0, 0.5, 0.0]
def unaryInv : Array Float := #[0.3333333333333333, 0.3333333333333333, 0.3333333333333333]
def unaryEps : Array Float := #[1e-5, 1e-5]
def sq3 : Array Float :=#[0.5, -1.0, 2.0, 1.5, 0.25, -0.75, 3.0, 1.0, -2.0]
def firstAxisX : Array Float := #[0.5, -1.0, 2.0, 1.5, -0.25, 3.0]
def rank3X : Array Float := #[0.5, -1.0, 2.0, 1.5, 0.25, -0.75, 3.0, 1.0, -2.0, 0.0, 0.1, 4.0]

/-- Transformer inputs, hand-chosen and non-identity: `X[q=3, m=4]`, the three head projections
    `[h=2, k=2, m=4]`, `W_O[m=4, h=2, k=2]`, `W_in[d=4, m=4]`, `W_out[m=4, d=4]`. Every weight array
    has distinct entries of both signs, so a transposed or swapped operand changes the result. -/
def trX : Array Float :=
  #[0.5, -1.0, 0.75, 0.25,  1.25, 0.5, -0.5, 1.0,  -0.75, 1.5, 0.25, -1.25]
def trWQ : Array Float :=
  #[0.5, -0.25, 0.75, 0.1,  0.3, 0.6, -0.4, 0.2,  -0.5, 0.35, 0.15, 0.8,  0.45, -0.65, 0.25, -0.15]
def trWK : Array Float :=
  #[0.2, 0.7, -0.3, 0.4,  -0.6, 0.1, 0.55, -0.2,  0.35, -0.45, 0.65, 0.05,  0.15, 0.25, -0.75, 0.5]
def trWV : Array Float :=
  #[0.9, -0.1, 0.3, -0.5,  0.2, 0.4, -0.8, 0.6,  -0.3, 0.7, 0.1, 0.45,  0.55, -0.35, 0.25, 0.15]
def trWO : Array Float :=
  #[0.6, -0.2, 0.3, 0.5,  -0.4, 0.8, 0.1, -0.7,  0.25, 0.45, -0.55, 0.35,  0.7, -0.3, 0.2, 0.9]
def trWin : Array Float :=
  #[0.5, -0.3, 0.8, 0.1,  -0.6, 0.4, 0.2, 0.7,  0.3, 0.9, -0.5, -0.2,  0.15, -0.45, 0.65, 0.35]
def trWout : Array Float :=
  #[0.4, 0.6, -0.2, 0.3,  -0.5, 0.1, 0.7, -0.3,  0.8, -0.4, 0.25, 0.5,  0.2, 0.35, -0.6, 0.9]

/-- RMSNorm inputs of `transformerRmsProg`: `Inv[m=4]` = 1/4 per lane (mean of squares), `Eps[q=3]` = 1e-5. -/
def trInv : Array Float := #[0.25, 0.25, 0.25, 0.25]
def trEps : Array Float := #[1e-5, 1e-5, 1e-5]

/-! ### Two-layer transformer as a scan over the layer axis (`transformer_scan`, `transformer_scan32`)

A STANDARD pre-norm transformer layer (RMSNorm with a learned gain before attention and before the MLP,
residual adds around both, scaled causal attention, gelu MLP) with `iter l = 3` (history extent 3 = two
steps, state `H(q, m, l)`) and UNTIED per-layer weights and gains read as `W[l, ...]`. Weight stacks hold
layer 0 (the one-layer fixture's weights), a derived, genuinely different layer 1 and a NaN layer-2 slice
that a correct two-step scan never reads (a step reading past layer 1 would make every output NaN). -/

/-- Layer-1 weights: layer 0's entries rotated by 5 positions and scaled by 0.8 (both signs, distinct). -/
def scanLayer1 (w : Array Float) : Array Float :=
  (Array.range w.size).map fun i => 0.8 * w[(i + 5) % w.size]!
def scanNanSlice (w : Array Float) : Array Float := w.map fun _ => (0.0 : Float) / 0.0
def scanStack (w : Array Float) : Array Float := w ++ scanLayer1 w ++ scanNanSlice w

def scanProg : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 3
  tensor f64 X(q, m), W_Q(l, h, k, m), W_K(l, h, k, m), W_V(l, h, k, m), W_O(l, m, h, k)
  tensor f64 W_in(l, d, m), W_out(l, m, d), Inv(m), Eps(q), G1(l, m), G2(l, m), Sc()
  tensor f64 H(q, m, l)
  tensor f64 Ss1(q), Ve1(q), Sd1(q), N1(q, m)
  tensor f64 Q(q, h, k), K(s, h, k), V(s, h, k), S(h, q, s), AttnOut(q, h, k), Attn(q, m)
  tensor f64 R1(q, m), Ss2(q), Ve2(q), Sd2(q), N2(q, m), F(q, d), Y(q, m)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ss2[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R1[q, m] + Y[q, m]
}
/-- The binary32 sibling: only the declarations that pin axis order and the history shape. -/
def scanProg32 : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 3
  tensor H(q, m, l)
  tensor S(h, q, s)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ss2[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R1[q, m] + Y[q, m]
}

/-! ### Shared inputs of the scan and the unrolled oracle (`transformer_unrolled`, `transformer_unrolled32`)

One definition: `scanWeights` holds each weight's per-layer shape and its layer-stacked data (layer 0,
layer 1, NaN layer 2). The scan fixtures take the stacks whole; the unrolled oracle takes layer 0 as
`W_x1` and layer 1 as `W_x2` (the NaN slice does not exist in the two-layer unrolled model), sliced out of
the SAME arrays, so scan and unrolled cannot see different values. -/

/-- Scale `Sc[]` (rank 0) = 1/sqrt(k) for the head width k = 2. -/
def trSc : Array Float := #[0.7071067811865476]
/-- Per-layer RMSNorm gains (layer 0, layer 1; all distinct, positive, in [0.8, 1.3], so a swapped gain,
    wrong layer or wrong slice changes the result). The layer-2 slice is NaN like every weight stack. -/
def trG1L0 : Array Float := #[1.10, 0.90, 1.25, 0.85]
def trG1L1 : Array Float := #[0.82, 1.18, 1.02, 1.28]
def trG2L0 : Array Float := #[0.95, 1.20, 0.80, 1.05]
def trG2L1 : Array Float := #[1.12, 0.88, 1.22, 0.98]
def gainStack (l0 l1 : Array Float) : Array Float := l0 ++ l1 ++ scanNanSlice l0

def scanWeights : List (String × List Nat × Array Float) :=
  [("W_Q", [2, 2, 4], scanStack trWQ), ("W_K", [2, 2, 4], scanStack trWK),
   ("W_V", [2, 2, 4], scanStack trWV), ("W_O", [4, 2, 2], scanStack trWO),
   ("W_in", [4, 4], scanStack trWin), ("W_out", [4, 4], scanStack trWout),
   ("G1", [4], gainStack trG1L0 trG1L1), ("G2", [4], gainStack trG2L0 trG2L1)]

/-- Layer `i` of a 3-layer stack. -/
def layerSlice (d : Array Float) (i : Nat) : Array Float :=
  d.extract (i * (d.size / 3)) ((i + 1) * (d.size / 3))

def scanEnv64 : HashMap String DenseTensor :=
  env64 ([("X", t64 [3, 4] trX), ("Inv", t64 [4] trInv), ("Eps", t64 [3] trEps), ("Sc", t64 [] trSc)] ++
    scanWeights.map fun (n, sh, d) => (n, t64 (3 :: sh) d))
def scanEnv32 : NamedDenseEnv32 :=
  env32 ([("X", t32 [3, 4] trX), ("Inv", t32 [4] trInv), ("Eps", t32 [3] trEps), ("Sc", t32 [] trSc)] ++
    scanWeights.map fun (n, sh, d) => (n, t32 (3 :: sh) d))
def unrolledEnv64 : HashMap String DenseTensor :=
  env64 ([("X", t64 [3, 4] trX), ("Inv", t64 [4] trInv), ("Eps", t64 [3] trEps), ("Sc", t64 [] trSc)] ++
    scanWeights.flatMap fun (n, sh, d) =>
      [(n ++ "1", t64 sh (layerSlice d 0)), (n ++ "2", t64 sh (layerSlice d 1))])
def unrolledEnv32 : NamedDenseEnv32 :=
  env32 ([("X", t32 [3, 4] trX), ("Inv", t32 [4] trInv), ("Eps", t32 [3] trEps), ("Sc", t32 [] trSc)] ++
    scanWeights.flatMap fun (n, sh, d) =>
      [(n ++ "1", t32 sh (layerSlice d 0)), (n ++ "2", t32 sh (layerSlice d 1))])

/-- Unrolled oracle: the two pre-norm layers of `scanProg` as two hand-copied flat layers (no scan); layer
    `n` writes `Hn(q, m)`. Per-layer weights are `<name>n`, so the gains `G1`/`G2` of layer `n` are `G1n`/`G2n`
    (`G11` = `G1` of layer 1, `G12` = `G1` of layer 2, `G21` = `G2` of layer 1, `G22` = `G2` of layer 2).
    Same model as `scanProg`; the scan fixtures are tied to it by the oracle in `evalplan_nonlin_smoke.py`. -/
def unrolledProg : TLProgram := tlprog!{
  axis s : ℕ = 3
  tensor f64 X(q, m), W_Q1(h, k, m), W_K1(h, k, m), W_V1(h, k, m), W_O1(m, h, k), W_in1(d, m), W_out1(m, d)
  tensor f64 W_Q2(h, k, m), W_K2(h, k, m), W_V2(h, k, m), W_O2(m, h, k), W_in2(d, m), W_out2(m, d)
  tensor f64 Inv(m), Eps(q), G11(m), G21(m), G12(m), G22(m), Sc()
  tensor f64 Ssa1(q), Vea1(q), Sda1(q), Na1(q, m)
  tensor f64 Q1(q, h, k), K1(s, h, k), V1(s, h, k), AO1(q, h, k), At1(q, m)
  tensor f64 Ra1(q, m), Ssb1(q), Veb1(q), Sdb1(q), Nb1(q, m), F1(q, d), Y1(q, m)
  tensor f64 Ssa2(q), Vea2(q), Sda2(q), Na2(q, m)
  tensor f64 Q2(q, h, k), K2(s, h, k), V2(s, h, k), AO2(q, h, k), At2(q, m)
  tensor f64 Ra2(q, m), Ssb2(q), Veb2(q), Sdb2(q), Nb2(q, m), F2(q, d), Y2(q, m)
  Ssa1[q]          := X[q, m] · X[q, m] · Inv[m]
  Vea1[q]          := Ssa1[q] + Eps[q]
  Sda1[q]          := sqrt(Vea1[q])
  Na1[q, m]        := X[q, m] / Sda1[q] · G11[m]
  Q1[q, h, k]      := W_Q1[h, k, m] · Na1[q, m]
  K1[s, h, k]      := W_K1[h, k, m] · Na1[s, m]
  V1[s, h, k]      := W_V1[h, k, m] · Na1[s, m]
  tensor f64 S1(h, q, s)
  S1[h, q, s.]     := softmax(where s ≤ q)(Q1[q, h, k] · K1[s, h, k] · Sc[])
  AO1[q, h, k]     := S1[h, q, s] · V1[s, h, k]
  At1[q, m]        := W_O1[m, h, k] · AO1[q, h, k]
  Ra1[q, m]        := X[q, m] + At1[q, m]
  Ssb1[q]          := Ra1[q, m] · Ra1[q, m] · Inv[m]
  Veb1[q]          := Ssb1[q] + Eps[q]
  Sdb1[q]          := sqrt(Veb1[q])
  Nb1[q, m]        := Ra1[q, m] / Sdb1[q] · G21[m]
  F1[q, d]         := gelu(W_in1[d, m] · Nb1[q, m])
  Y1[q, m]         := W_out1[m, d] · F1[q, d]
  tensor f64 H1(q, m)
  H1[q, m]         := Ra1[q, m] + Y1[q, m]
  Ssa2[q]          := H1[q, m] · H1[q, m] · Inv[m]
  Vea2[q]          := Ssa2[q] + Eps[q]
  Sda2[q]          := sqrt(Vea2[q])
  Na2[q, m]        := H1[q, m] / Sda2[q] · G12[m]
  Q2[q, h, k]      := W_Q2[h, k, m] · Na2[q, m]
  K2[s, h, k]      := W_K2[h, k, m] · Na2[s, m]
  V2[s, h, k]      := W_V2[h, k, m] · Na2[s, m]
  tensor f64 S2(h, q, s)
  S2[h, q, s.]     := softmax(where s ≤ q)(Q2[q, h, k] · K2[s, h, k] · Sc[])
  AO2[q, h, k]     := S2[h, q, s] · V2[s, h, k]
  At2[q, m]        := W_O2[m, h, k] · AO2[q, h, k]
  Ra2[q, m]        := H1[q, m] + At2[q, m]
  Ssb2[q]          := Ra2[q, m] · Ra2[q, m] · Inv[m]
  Veb2[q]          := Ssb2[q] + Eps[q]
  Sdb2[q]          := sqrt(Veb2[q])
  Nb2[q, m]        := Ra2[q, m] / Sdb2[q] · G22[m]
  F2[q, d]         := gelu(W_in2[d, m] · Nb2[q, m])
  Y2[q, m]         := W_out2[m, d] · F2[q, d]
  tensor f64 H2(q, m)
  H2[q, m]         := Ra2[q, m] + Y2[q, m]
}

/-- The binary32 sibling (`unrollProg32` of the prototype file): only the declarations that pin axis order. -/
def unrolledProg32 : TLProgram := tlprog!{
  axis s : ℕ = 3
  Ssa1[q]          := X[q, m] · X[q, m] · Inv[m]
  Vea1[q]          := Ssa1[q] + Eps[q]
  Sda1[q]          := sqrt(Vea1[q])
  Na1[q, m]        := X[q, m] / Sda1[q] · G11[m]
  Q1[q, h, k]      := W_Q1[h, k, m] · Na1[q, m]
  K1[s, h, k]      := W_K1[h, k, m] · Na1[s, m]
  V1[s, h, k]      := W_V1[h, k, m] · Na1[s, m]
  tensor S1(h, q, s)
  S1[h, q, s.]     := softmax(where s ≤ q)(Q1[q, h, k] · K1[s, h, k] · Sc[])
  AO1[q, h, k]     := S1[h, q, s] · V1[s, h, k]
  At1[q, m]        := W_O1[m, h, k] · AO1[q, h, k]
  Ra1[q, m]        := X[q, m] + At1[q, m]
  Ssb1[q]          := Ra1[q, m] · Ra1[q, m] · Inv[m]
  Veb1[q]          := Ssb1[q] + Eps[q]
  Sdb1[q]          := sqrt(Veb1[q])
  Nb1[q, m]        := Ra1[q, m] / Sdb1[q] · G21[m]
  F1[q, d]         := gelu(W_in1[d, m] · Nb1[q, m])
  Y1[q, m]         := W_out1[m, d] · F1[q, d]
  tensor H1(q, m)
  H1[q, m]         := Ra1[q, m] + Y1[q, m]
  Ssa2[q]          := H1[q, m] · H1[q, m] · Inv[m]
  Vea2[q]          := Ssa2[q] + Eps[q]
  Sda2[q]          := sqrt(Vea2[q])
  Na2[q, m]        := H1[q, m] / Sda2[q] · G12[m]
  Q2[q, h, k]      := W_Q2[h, k, m] · Na2[q, m]
  K2[s, h, k]      := W_K2[h, k, m] · Na2[s, m]
  V2[s, h, k]      := W_V2[h, k, m] · Na2[s, m]
  tensor S2(h, q, s)
  S2[h, q, s.]     := softmax(where s ≤ q)(Q2[q, h, k] · K2[s, h, k] · Sc[])
  AO2[q, h, k]     := S2[h, q, s] · V2[s, h, k]
  At2[q, m]        := W_O2[m, h, k] · AO2[q, h, k]
  Ra2[q, m]        := H1[q, m] + At2[q, m]
  Ssb2[q]          := Ra2[q, m] · Ra2[q, m] · Inv[m]
  Veb2[q]          := Ssb2[q] + Eps[q]
  Sdb2[q]          := sqrt(Veb2[q])
  Nb2[q, m]        := Ra2[q, m] / Sdb2[q] · G22[m]
  F2[q, d]         := gelu(W_in2[d, m] · Nb2[q, m])
  Y2[q, m]         := W_out2[m, d] · F2[q, d]
  tensor H2(q, m)
  H2[q, m]         := Ra2[q, m] + Y2[q, m]
}

/-! ### Scan survey (A3): the existing Lean scan fixtures through the same differential

The donors are IMPORTED from `test/Eval/Plan/ScanCompileTest.lean` (`import Eval.Plan.ScanCompileTest`; the
runner builds that module first), so a fixture cannot drift from the Lean test it came from. Each is run
through its donor's own `explicitF64Sched` (undeclared names are binary64). They are LINEAR (no pointwise,
axiswise or unary step), so the header carries `"linear_ok": true` and the driver skips the "exercises a
nonlinearity" requirement for them. Registry = `scanSurvey64`'s list: adding a fixture is one line.
Classification of every candidate (accepted here, refused by the gate/emitter, refused at prepare) is in
`papers/semantics/jax_scan_fixture_survey.md`. -/

/-- A scan-survey fixture: `fixtureOfSched64` with the scan count pinned, marked `linear_ok`. -/
def surveyFixture64 (name : String) (sched0 : ScheduledProgram) (inputs : HashMap String DenseTensor)
    (scans : Nat) : IO String := do
  let s ← fixtureOfSched64 name (ScanCompileTest.explicitF64Sched sched0) inputs 0 0 none false scans
  pure (s.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True")

/-- The accepted (class A) donors: (fixture name, donor schedule, donor inputs, number of scan steps). -/
def scanSurvey64 : IO (Array String) := do
  let cands : List (String × ScheduledProgram × HashMap String DenseTensor × Nat) :=
    [ ("scan_selfrecur", ScanCompileTest.selfRecurSched, ScanCompileTest.selfRecurInputs, 1)
    , ("scan_scratch", ScanCompileTest.scratchSched, ScanCompileTest.scratchInputs, 1)
    , ("scan_contract", ScanCompileTest.contractSched, ScanCompileTest.contractInputs, 1)
    , ("scan_deephistory", ScanCompileTest.deepHistorySched, ScanCompileTest.deepHistoryInputs, 1)
    , ("scan_extentone", ScanCompileTest.extentOneSched, ScanCompileTest.deepHistoryInputs, 1)
    , ("scan_axispos", ScanCompileTest.axisPosSched, ScanCompileTest.axisPosInputs, 1)
    , ("scan_twoscan", ScanCompileTest.twoScanSched, ScanCompileTest.twoScanInputs, 2)
    , ("scan_stateplainread", ScanCompileTest.statePlainReadSched, ScanCompileTest.rejInputs, 2) ]
  cands.toArray.mapM fun (n, s, i, k) => surveyFixture64 n s i k

/-! ### Two-layer scan transformer with a head (`transformer_head`, `transformer_head32`)

`scanProg` plus, AFTER the scan: a final RMSNorm with learned gain `Gf[m]` of the residual stream
`H[q, m, 2]` (the last layer's slice, pinned read; the embedding is NOT added back: standard pre-norm), an
unembedding `Logits[q, v] = W_U[v, m] · Hf[q, m]` over a new
vocabulary axis `v` of extent 5 (differs from every other extent: q=3, m=4, h=2, k=2, d=4, s=3, l=3), and
a softmax over the vocabulary. `W_U` is a separate input (no weight tying); the scan weights are the SAME
arrays as `scanEnv64`/`scanEnv32`. -/

def trWU : Array Float :=
  #[0.5, -0.3, 0.8, 0.1,  -0.6, 0.4, 0.2, 0.7,  0.3, 0.9, -0.5, -0.2,  0.15, -0.45, 0.65, 0.35,
    -0.25, 0.55, -0.7, 0.05]
/-- Final-norm gain `Gf[m]`: distinct, positive, different from every per-layer gain. -/
def trGf : Array Float := #[1.15, 0.85, 1.30, 0.92]

def headProg : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 3
  axis v : ℕ = 5
  tensor f64 X(q, m), W_Q(l, h, k, m), W_K(l, h, k, m), W_V(l, h, k, m), W_O(l, m, h, k)
  tensor f64 W_in(l, d, m), W_out(l, m, d), Inv(m), Eps(q), G1(l, m), G2(l, m), Sc(), Gf(m), W_U(v, m)
  tensor f64 H(q, m, l)
  tensor f64 Ss1(q), Ve1(q), Sd1(q), N1(q, m)
  tensor f64 Q(q, h, k), K(s, h, k), V(s, h, k), S(h, q, s), AttnOut(q, h, k), Attn(q, m)
  tensor f64 R1(q, m), Ss2(q), Ve2(q), Sd2(q), N2(q, m), F(q, d), Y(q, m)
  tensor f64 Ssf(q), Vef(q), Sdf(q), Hf(q, m), Logits(q, v), P(q, v)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ss2[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R1[q, m] + Y[q, m]
  Ssf[q]           := H[q, m, 2] · H[q, m, 2] · Inv[m]
  Vef[q]           := Ssf[q] + Eps[q]
  Sdf[q]           := sqrt(Vef[q])
  Hf[q, m]         := H[q, m, 2] / Sdf[q] · Gf[m]
  Logits[q, v]     := W_U[v, m] · Hf[q, m]
  P[q, v.]         := softmax(Logits[q, v])
}
/-- The binary32 sibling: only the declarations that pin axis order and the history shape. -/
def headProg32 : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 3
  axis v : ℕ = 5
  tensor H(q, m, l)
  tensor S(h, q, s)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ss2[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R1[q, m] + Y[q, m]
  Ssf[q]           := H[q, m, 2] · H[q, m, 2] · Inv[m]
  Vef[q]           := Ssf[q] + Eps[q]
  Sdf[q]           := sqrt(Vef[q])
  Hf[q, m]         := H[q, m, 2] / Sdf[q] · Gf[m]
  Logits[q, v]     := W_U[v, m] · Hf[q, m]
  P[q, v.]         := softmax(Logits[q, v])
}
def headEnv64 : HashMap String DenseTensor :=
  (scanEnv64.insert "W_U" (t64 [5, 4] trWU)).insert "Gf" (t64 [4] trGf)
def headEnv32 : NamedDenseEnv32 :=
  (scanEnv32.insert "W_U" (t32 [5, 4] trWU)).insert "Gf" (t32 [4] trGf)

/-! ### Predicate masks inside the layer scan (`transformer_window`, `transformer_strict`, `transformer_sink`, each with a `32` sibling)

The standard `scanProg` with ONLY the mask of `S` changed and q = s = 5 (so a window or a sink is non-trivial):
sliding window `s ≤ q ∧ q - s < 2` (subtraction in a predicate term, conjunction), strict `s < q` (query row 0
attends nothing: a fully masked row inside the scan) and attention sink `s ≤ q ∧ (s = 0 ∨ q - s < 2)`
(disjunction, equality with a constant, parentheses). Same weights, gains and `Sc` as `scanEnv64`; `X[5, 4]` and
`Eps[5]` are new. -/

def windowProg : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  tensor f64 X(q, m), W_Q(l, h, k, m), W_K(l, h, k, m), W_V(l, h, k, m), W_O(l, m, h, k)
  tensor f64 W_in(l, d, m), W_out(l, m, d), Inv(m), Eps(q), G1(l, m), G2(l, m), Sc()
  tensor f64 H(q, m, l)
  tensor f64 Ss1(q), Ve1(q), Sd1(q), N1(q, m)
  tensor f64 Q(q, h, k), K(s, h, k), V(s, h, k), S(h, q, s), AttnOut(q, h, k), Attn(q, m)
  tensor f64 R1(q, m), Ss2(q), Ve2(q), Sd2(q), N2(q, m), F(q, d), Y(q, m)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q ∧ q - s < 2)(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ss2[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R1[q, m] + Y[q, m]
}
/-- The binary32 sibling of `windowProg`. -/
def windowProg32 : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  tensor H(q, m, l)
  tensor S(h, q, s)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q ∧ q - s < 2)(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ss2[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R1[q, m] + Y[q, m]
}
def strictProg : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  tensor f64 X(q, m), W_Q(l, h, k, m), W_K(l, h, k, m), W_V(l, h, k, m), W_O(l, m, h, k)
  tensor f64 W_in(l, d, m), W_out(l, m, d), Inv(m), Eps(q), G1(l, m), G2(l, m), Sc()
  tensor f64 H(q, m, l)
  tensor f64 Ss1(q), Ve1(q), Sd1(q), N1(q, m)
  tensor f64 Q(q, h, k), K(s, h, k), V(s, h, k), S(h, q, s), AttnOut(q, h, k), Attn(q, m)
  tensor f64 R1(q, m), Ss2(q), Ve2(q), Sd2(q), N2(q, m), F(q, d), Y(q, m)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s < q)(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ss2[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R1[q, m] + Y[q, m]
}
/-- The binary32 sibling of `strictProg`. -/
def strictProg32 : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  tensor H(q, m, l)
  tensor S(h, q, s)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s < q)(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ss2[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R1[q, m] + Y[q, m]
}
def sinkProg : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  tensor f64 X(q, m), W_Q(l, h, k, m), W_K(l, h, k, m), W_V(l, h, k, m), W_O(l, m, h, k)
  tensor f64 W_in(l, d, m), W_out(l, m, d), Inv(m), Eps(q), G1(l, m), G2(l, m), Sc()
  tensor f64 H(q, m, l)
  tensor f64 Ss1(q), Ve1(q), Sd1(q), N1(q, m)
  tensor f64 Q(q, h, k), K(s, h, k), V(s, h, k), S(h, q, s), AttnOut(q, h, k), Attn(q, m)
  tensor f64 R1(q, m), Ss2(q), Ve2(q), Sd2(q), N2(q, m), F(q, d), Y(q, m)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q ∧ (s = 0 ∨ q - s < 2))(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ss2[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R1[q, m] + Y[q, m]
}
/-- The binary32 sibling of `sinkProg`. -/
def sinkProg32 : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  tensor H(q, m, l)
  tensor S(h, q, s)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q ∧ (s = 0 ∨ q - s < 2))(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ss2[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R1[q, m] + Y[q, m]
}

/-- Five distinct residual rows (the first three are `trX`'s) and five distinct epsilons. -/
def maskX : Array Float :=
  #[0.5, -1.0, 0.75, 0.25,  1.25, 0.5, -0.5, 1.0,  -0.75, 1.5, 0.25, -1.25,  0.9, -0.3, -1.1, 0.6,  -0.2, 0.8, 1.4, -0.65]
def maskEps : Array Float := #[1e-5, 2e-5, 3e-5, 1.5e-5, 2.5e-5]
def maskEnv64 : HashMap String DenseTensor :=
  (scanEnv64.insert "X" (t64 [5, 4] maskX)).insert "Eps" (t64 [5] maskEps)
def maskEnv32 : NamedDenseEnv32 :=
  (scanEnv32.insert "X" (t32 [5, 4] maskX)).insert "Eps" (t32 [5] maskEps)

/-! ### Multi-query attention inside the layer scan (`transformer_mqa`, `transformer_mqa32`)

The standard `scanProg` with the head axis dropped from the key and value projections: `K[s, k]` and `V[s, k]`
read head-free weights `W_K[l, k, m]` and `W_V[l, k, m]`; only `Q[q, h, k]` keeps `h`. The score line
broadcasts the head-free `K` into the masked softmax and the output line broadcasts the head-free `V` back,
both inside the scan. Everything else is the standard fixture's (same extents, same mask, same inputs). -/

def mqaProg : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 3
  tensor f64 X(q, m), W_Q(l, h, k, m), W_K(l, k, m), W_V(l, k, m), W_O(l, m, h, k)
  tensor f64 W_in(l, d, m), W_out(l, m, d), Inv(m), Eps(q), G1(l, m), G2(l, m), Sc()
  tensor f64 H(q, m, l)
  tensor f64 Ss1(q), Ve1(q), Sd1(q), N1(q, m)
  tensor f64 Q(q, h, k), K(s, k), V(s, k), S(h, q, s), AttnOut(q, h, k), Attn(q, m)
  tensor f64 R1(q, m), Ss2(q), Ve2(q), Sd2(q), N2(q, m), F(q, d), Y(q, m)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, k]          := W_K[l, k, m] · N1[s, m]
  V[s, k]          := W_V[l, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ss2[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R1[q, m] + Y[q, m]
}
/-- The binary32 sibling: only the declarations that pin axis order and the history shape. -/
def mqaProg32 : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 3
  tensor H(q, m, l)
  tensor S(h, q, s)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, k]          := W_K[l, k, m] · N1[s, m]
  V[s, k]          := W_V[l, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ss2[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R1[q, m] + Y[q, m]
}

/-- Head-free key and value weights: head 1's slice of the multi-head layer-0 data (`[k=2, m=4]`, entries 8 to
    15), stacked like every weight (layer 0, derived layer 1, NaN layer 2). Both heads then share one effective
    K and V, which the equivalence pin in `evalplan_nonlin_smoke.py` replicates over `h`. Head 1 and not head 0
    because the head-0 slices (K and V) make the binary32 state ill-conditioned (observed 3.6e-6 against the
    float64 numpy model at `MODEL_TOL` 1e-6, Lean and JAX eager agreeing to one ulp); head 1 gives 1.6e-7. -/
def mqaWK : Array Float := scanStack (trWK.extract 8 16)
def mqaWV : Array Float := scanStack (trWV.extract 8 16)
def mqaEnv64 : HashMap String DenseTensor :=
  (scanEnv64.insert "W_K" (t64 [3, 2, 4] mqaWK)).insert "W_V" (t64 [3, 2, 4] mqaWV)
def mqaEnv32 : NamedDenseEnv32 :=
  (scanEnv32.insert "W_K" (t32 [3, 2, 4] mqaWK)).insert "W_V" (t32 [3, 2, 4] mqaWV)

/-! ### Grouped-query attention inside the layer scan (`transformer_gqa`, `transformer_gqa_split`, `transformer_gqa_mha`)

G = 3 key/value groups of R = 2 query heads each (6 query heads, head `h = 2 * g + r` reads group `g`), head width
k = 7, five positions (q = s = 5), so g, r, k and q are pairwise distinct. The three programs are the same model:
* `gqaProg`: a FLAT query-head axis `h` read through the affine map `Q[q, 2 * g + r, k]` (the language has no
  division, so the head-to-group map is written as an affine read of the flat axis);
* `gqaSplitProg`: the query-head axis SPLIT into `(g, r)`, no index arithmetic;
* `gqaMhaProg`: the standard multi-head statements on key/value weights replicated per head
  (`W_K[l, h] = W_K[l, h / 2]`, built here with `Nat` division where division exists).
All three read the same bytes: `[g, r, k, m]` and `[h, k, m]` are one storage order for `h = 2 * g + r`. -/

def gqaProg : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  axis r : ℕ = 2
  tensor f64 X(q, m), W_Q(l, h, k, m), W_K(l, g, k, m), W_V(l, g, k, m), W_O(l, m, h, k)
  tensor f64 W_in(l, d, m), W_out(l, m, d), Inv(m), Eps(q), G1(l, m), G2(l, m), Sc()
  tensor f64 H(q, m, l)
  tensor f64 Ss1(q), Ve1(q), Sd1(q), N1(q, m)
  tensor f64 Q(q, h, k), K(s, g, k), V(s, g, k), S(g, r, q, s), AttnOut(q, g, r, k), Attn(q, m)
  tensor f64 R1(q, m), Ss2(q), Ve2(q), Sd2(q), N2(q, m), F(q, d), Y(q, m)
  H[q, m, 0]          := X[q, m]
  Ss1[q]              := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]              := Ss1[q] + Eps[q]
  Sd1[q]              := sqrt(Ve1[q])
  N1[q, m]            := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]          := W_Q[l, h, k, m] · N1[q, m]
  K[s, g, k]          := W_K[l, g, k, m] · N1[s, m]
  V[s, g, k]          := W_V[l, g, k, m] · N1[s, m]
  S[g, r, q, s.]      := softmax(where s ≤ q)(Q[q, 2 * g + r, k] · K[s, g, k] · Sc[])
  AttnOut[q, g, r, k] := S[g, r, q, s] · V[s, g, k]
  Attn[q, m]          := W_O[l, m, 2 * g + r, k] · AttnOut[q, g, r, k]
  R1[q, m]            := H[q, m, l] + Attn[q, m]
  Ss2[q]              := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]              := Ss2[q] + Eps[q]
  Sd2[q]              := sqrt(Ve2[q])
  N2[q, m]            := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]             := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]             := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]       := R1[q, m] + Y[q, m]
}
/-- The binary32 sibling: only the declarations that pin axis order, the history shape and the extent of `r`. -/
def gqaProg32 : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  axis r : ℕ = 2
  tensor H(q, m, l)
  tensor S(g, r, q, s)
  H[q, m, 0]          := X[q, m]
  Ss1[q]              := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]              := Ss1[q] + Eps[q]
  Sd1[q]              := sqrt(Ve1[q])
  N1[q, m]            := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]          := W_Q[l, h, k, m] · N1[q, m]
  K[s, g, k]          := W_K[l, g, k, m] · N1[s, m]
  V[s, g, k]          := W_V[l, g, k, m] · N1[s, m]
  S[g, r, q, s.]      := softmax(where s ≤ q)(Q[q, 2 * g + r, k] · K[s, g, k] · Sc[])
  AttnOut[q, g, r, k] := S[g, r, q, s] · V[s, g, k]
  Attn[q, m]          := W_O[l, m, 2 * g + r, k] · AttnOut[q, g, r, k]
  R1[q, m]            := H[q, m, l] + Attn[q, m]
  Ss2[q]              := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]              := Ss2[q] + Eps[q]
  Sd2[q]              := sqrt(Ve2[q])
  N2[q, m]            := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]             := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]             := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]       := R1[q, m] + Y[q, m]
}

def gqaSplitProg : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  tensor f64 X(q, m), W_Q(l, g, r, k, m), W_K(l, g, k, m), W_V(l, g, k, m), W_O(l, m, g, r, k)
  tensor f64 W_in(l, d, m), W_out(l, m, d), Inv(m), Eps(q), G1(l, m), G2(l, m), Sc()
  tensor f64 H(q, m, l)
  tensor f64 Ss1(q), Ve1(q), Sd1(q), N1(q, m)
  tensor f64 Q(q, g, r, k), K(s, g, k), V(s, g, k), S(g, r, q, s), AttnOut(q, g, r, k), Attn(q, m)
  tensor f64 R1(q, m), Ss2(q), Ve2(q), Sd2(q), N2(q, m), F(q, d), Y(q, m)
  H[q, m, 0]          := X[q, m]
  Ss1[q]              := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]              := Ss1[q] + Eps[q]
  Sd1[q]              := sqrt(Ve1[q])
  N1[q, m]            := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, g, r, k]       := W_Q[l, g, r, k, m] · N1[q, m]
  K[s, g, k]          := W_K[l, g, k, m] · N1[s, m]
  V[s, g, k]          := W_V[l, g, k, m] · N1[s, m]
  S[g, r, q, s.]      := softmax(where s ≤ q)(Q[q, g, r, k] · K[s, g, k] · Sc[])
  AttnOut[q, g, r, k] := S[g, r, q, s] · V[s, g, k]
  Attn[q, m]          := W_O[l, m, g, r, k] · AttnOut[q, g, r, k]
  R1[q, m]            := H[q, m, l] + Attn[q, m]
  Ss2[q]              := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]              := Ss2[q] + Eps[q]
  Sd2[q]              := sqrt(Ve2[q])
  N2[q, m]            := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]             := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]             := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]       := R1[q, m] + Y[q, m]
}
/-- The binary32 sibling: only the declarations that pin axis order and the history shape. -/
def gqaSplitProg32 : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  tensor H(q, m, l)
  tensor S(g, r, q, s)
  H[q, m, 0]          := X[q, m]
  Ss1[q]              := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]              := Ss1[q] + Eps[q]
  Sd1[q]              := sqrt(Ve1[q])
  N1[q, m]            := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, g, r, k]       := W_Q[l, g, r, k, m] · N1[q, m]
  K[s, g, k]          := W_K[l, g, k, m] · N1[s, m]
  V[s, g, k]          := W_V[l, g, k, m] · N1[s, m]
  S[g, r, q, s.]      := softmax(where s ≤ q)(Q[q, g, r, k] · K[s, g, k] · Sc[])
  AttnOut[q, g, r, k] := S[g, r, q, s] · V[s, g, k]
  Attn[q, m]          := W_O[l, m, g, r, k] · AttnOut[q, g, r, k]
  R1[q, m]            := H[q, m, l] + Attn[q, m]
  Ss2[q]              := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]              := Ss2[q] + Eps[q]
  Sd2[q]              := sqrt(Ve2[q])
  N2[q, m]            := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]             := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]             := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]       := R1[q, m] + Y[q, m]
}

def gqaMhaProg : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  tensor f64 X(q, m), W_Q(l, h, k, m), W_K(l, h, k, m), W_V(l, h, k, m), W_O(l, m, h, k)
  tensor f64 W_in(l, d, m), W_out(l, m, d), Inv(m), Eps(q), G1(l, m), G2(l, m), Sc()
  tensor f64 H(q, m, l)
  tensor f64 Ss1(q), Ve1(q), Sd1(q), N1(q, m)
  tensor f64 Q(q, h, k), K(s, h, k), V(s, h, k), S(h, q, s), AttnOut(q, h, k), Attn(q, m)
  tensor f64 R1(q, m), Ss2(q), Ve2(q), Sd2(q), N2(q, m), F(q, d), Y(q, m)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ss2[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R1[q, m] + Y[q, m]
}
/-- The binary32 sibling: only the declarations that pin axis order and the history shape. -/
def gqaMhaProg32 : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  tensor H(q, m, l)
  tensor S(h, q, s)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ss2[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R1[q, m] + Y[q, m]
}

/-- Head-specific weights by formula (no hand-typed constants): `0.6 * sin (seed + 1.7 i)`, stacked like every
    weight (layer 0, derived layer 1, NaN layer 2). Query and output weights have `h = 6` heads, key and value
    weights `g = 3` groups, head width k = 7, model width m = 4. -/
def gqaGen (seed : Float) (n : Nat) : Array Float :=
  (Array.range n).map fun i => 0.6 * Float.sin (seed + 1.7 * i.toFloat)
def gqaWQ : Array Float := scanStack (gqaGen 4.0 168)   -- [h = 6, k = 7, m = 4]
def gqaWK : Array Float := scanStack (gqaGen 3.0 84)    -- [g = 3, k = 7, m = 4]
def gqaWV : Array Float := scanStack (gqaGen 2.0 84)    -- [g = 3, k = 7, m = 4]
def gqaWO : Array Float := scanStack (gqaGen 4.0 168)   -- [m = 4, h = 6, k = 7]
/-- `Sc[]` = 1 / sqrt k for the head width k = 7. -/
def gqaSc : Array Float := #[1.0 / Float.sqrt 7.0]
/-- The multi-head key/value weights of `gqaMhaProg`: head `h` of each layer is group `h / 2` of the grouped weights. -/
def gqaRep (w : Array Float) : Array Float := Id.run do
  let mut out : Array Float := #[]
  for l in [0:3] do
    for h in [0:6] do
      for j in [0:28] do
        out := out.push w[(l * 3 + h / 2) * 28 + j]!
  return out

/-- The mask fixtures' environment (`X`, `Eps`, MLP weights, gains) with `Sc` and the four head-specific weights
    replaced; `wq`, `wk`, `wo` are the per-layer shapes of `W_Q`, `W_K` (= `W_V`) and `W_O`, `kv` the key/value data map. -/
def gqaEnv64 (wq wk wo : List Nat) (kv : Array Float → Array Float) : HashMap String DenseTensor :=
  [("W_Q", t64 (3 :: wq) gqaWQ), ("W_K", t64 (3 :: wk) (kv gqaWK)), ("W_V", t64 (3 :: wk) (kv gqaWV)),
   ("W_O", t64 (3 :: wo) gqaWO)].foldl (fun e (n, t) => e.insert n t) (maskEnv64.insert "Sc" (t64 [] gqaSc))
def gqaEnv32 (wq wk wo : List Nat) (kv : Array Float → Array Float) : NamedDenseEnv32 :=
  [("W_Q", t32 (3 :: wq) gqaWQ), ("W_K", t32 (3 :: wk) (kv gqaWK)), ("W_V", t32 (3 :: wk) (kv gqaWV)),
   ("W_O", t32 (3 :: wo) gqaWO)].foldl (fun e (n, t) => e.insert n t) (maskEnv32.insert "Sc" (t32 [] gqaSc))

/-- Flat query-head axis (`gqaProg`), split heads (`gqaSplitProg`), replicated multi-head weights (`gqaMhaProg`). -/
def gqaFlatEnv64 := gqaEnv64 [6, 7, 4] [3, 7, 4] [4, 6, 7] id
def gqaFlatEnv32 := gqaEnv32 [6, 7, 4] [3, 7, 4] [4, 6, 7] id
def gqaSplitEnv64 := gqaEnv64 [3, 2, 7, 4] [3, 7, 4] [4, 3, 2, 7] id
def gqaSplitEnv32 := gqaEnv32 [3, 2, 7, 4] [3, 7, 4] [4, 3, 2, 7] id
def gqaMhaEnv64 := gqaEnv64 [6, 7, 4] [6, 7, 4] [4, 6, 7] gqaRep
def gqaMhaEnv32 := gqaEnv32 [6, 7, 4] [6, 7, 4] [4, 6, 7] gqaRep

/-! ### Cross-attention to an external memory inside the layer scan (`transformer_cross`, `transformer_cross_hoisted`)

One decoder layer = the standard causal self-attention sub-block, then a cross-attention sub-block whose keys and
values come from an EXTERNAL memory `Mem[t, m]` (not the scan state) with its own extent t = 7 and no mask, then the
MLP; scanned over layers with untied per-layer weights. Extents q = s = 5, t = 7, h = 3, k = 2, j = 6, m = d = 4 are
pairwise distinct where it matters (the cross head width j = 6 differs from the self-attention head width k = 2).
* `crossProg`: the cross keys and values carry an explicit layer axis (`Kc[t, h, j, l]`), so they are pre-scan
  statements producing STACKED tables, read as `Kc[t, h, j, l]` in the step (like the weight stacks);
* `crossHoistedProg`: the NAIVE form `Kc[t, h, j] := W_Kc[l, h, j, m] · Mem[t, m]`. A statement that reads no scan
  state is not a per-step intermediate, so it runs once BEFORE the scan with `l` an ordinary axis and is summed over
  every layer; the step reads that one table. Pinned as the semantics it is (it silently differs from per-layer
  cross-attention). -/

/-- Cross-attention weights by formula, stacked like every weight (layer 0, derived layer 1, NaN layer 2). Self-attention
    `W_Q`, `W_K`, `W_V` are `[h = 3, k = 2, m = 4]`, `W_O` `[m = 4, h = 3, k = 2]`; cross `W_Qc`, `W_Kc`, `W_Vc` are
    `[h = 3, j = 6, m = 4]`, `W_Oc` `[m = 4, h = 3, j = 6]`; the memory `[t = 7, m = 4]` is not stacked. -/
def crWQ : Array Float := scanStack (gqaGen 1.0 24)
def crWK : Array Float := scanStack (gqaGen 2.0 24)
def crWV : Array Float := scanStack (gqaGen 3.0 24)
def crWO : Array Float := scanStack (gqaGen 4.0 24)
def crWQc : Array Float := scanStack (gqaGen 5.0 72)
def crWKc : Array Float := scanStack (gqaGen 6.0 72)
def crWVc : Array Float := scanStack (gqaGen 7.0 72)
def crWOc : Array Float := scanStack (gqaGen 8.0 72)
def crMem : Array Float := gqaGen 9.0 28
/-- Key and value cross weights of the hoisted fixture only: layer 2 is FINITE (layer 0 rotated by 10 and scaled by
    0.64), so the pre-scan table that sums over all three layers is finite and silently wrong, not NaN. -/
def crFiniteStack (w : Array Float) : Array Float := w ++ scanLayer1 w ++ scanLayer1 (scanLayer1 w)
def crWKcFin : Array Float := crFiniteStack (gqaGen 6.0 72)
def crWVcFin : Array Float := crFiniteStack (gqaGen 7.0 72)
def crGcL0 : Array Float := #[1.05, 0.92, 1.15, 0.88]
def crGcL1 : Array Float := #[0.90, 1.10, 0.85, 1.20]
/-- `Scx[]` = 1 / sqrt j for the cross head width j = 6. -/
def crScx : Array Float := #[1.0 / Float.sqrt 6.0]

def crossEnv64 (kc vc : Array Float) : HashMap String DenseTensor :=
  [("W_Q", t64 [3, 3, 2, 4] crWQ), ("W_K", t64 [3, 3, 2, 4] crWK), ("W_V", t64 [3, 3, 2, 4] crWV),
   ("W_O", t64 [3, 4, 3, 2] crWO), ("W_Qc", t64 [3, 3, 6, 4] crWQc), ("W_Kc", t64 [3, 3, 6, 4] kc),
   ("W_Vc", t64 [3, 3, 6, 4] vc), ("W_Oc", t64 [3, 4, 3, 6] crWOc), ("Mem", t64 [7, 4] crMem),
   ("Gc", t64 [3, 4] (gainStack crGcL0 crGcL1)), ("Scx", t64 [] crScx)].foldl
    (fun e (n, t) => e.insert n t) maskEnv64
def crossEnv32 (kc vc : Array Float) : NamedDenseEnv32 :=
  [("W_Q", t32 [3, 3, 2, 4] crWQ), ("W_K", t32 [3, 3, 2, 4] crWK), ("W_V", t32 [3, 3, 2, 4] crWV),
   ("W_O", t32 [3, 4, 3, 2] crWO), ("W_Qc", t32 [3, 3, 6, 4] crWQc), ("W_Kc", t32 [3, 3, 6, 4] kc),
   ("W_Vc", t32 [3, 3, 6, 4] vc), ("W_Oc", t32 [3, 4, 3, 6] crWOc), ("Mem", t32 [7, 4] crMem),
   ("Gc", t32 [3, 4] (gainStack crGcL0 crGcL1)), ("Scx", t32 [] crScx)].foldl
    (fun e (n, t) => e.insert n t) maskEnv32

def crossProg : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  tensor f64 X(q, m), W_Q(l, h, k, m), W_K(l, h, k, m), W_V(l, h, k, m), W_O(l, m, h, k)
  tensor f64 W_Qc(l, h, j, m), W_Kc(l, h, j, m), W_Vc(l, h, j, m), W_Oc(l, m, h, j), Mem(t, m), Gc(l, m), Scx()
  tensor f64 W_in(l, d, m), W_out(l, m, d), Inv(m), Eps(q), G1(l, m), G2(l, m), Sc()
  tensor f64 H(q, m, l)
  tensor f64 Ss1(q), Ve1(q), Sd1(q), N1(q, m)
  tensor f64 Q(q, h, k), K(s, h, k), V(s, h, k), S(h, q, s), AttnOut(q, h, k), Attn(q, m)
  tensor f64 R1(q, m), Ssc(q), Vq(q), Sdc(q), Nc(q, m)
  tensor f64 Qc(q, h, j), Kc(t, h, j, l), Vc(t, h, j, l), Sx(h, q, t), Ac(q, h, j), Ax(q, m)
  tensor f64 R2(q, m), Ss2(q), Ve2(q), Sd2(q), N2(q, m), F(q, d), Y(q, m)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ssc[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Vq[q]            := Ssc[q] + Eps[q]
  Sdc[q]           := sqrt(Vq[q])
  Nc[q, m]         := R1[q, m] / Sdc[q] · Gc[l, m]
  Qc[q, h, j]      := W_Qc[l, h, j, m] · Nc[q, m]
  Kc[t, h, j, l]   := W_Kc[l, h, j, m] · Mem[t, m]
  Vc[t, h, j, l]   := W_Vc[l, h, j, m] · Mem[t, m]
  Sx[h, q, t.]     := softmax(Qc[q, h, j] · Kc[t, h, j, l] · Scx[])
  Ac[q, h, j]      := Sx[h, q, t] · Vc[t, h, j, l]
  Ax[q, m]         := W_Oc[l, m, h, j] · Ac[q, h, j]
  R2[q, m]         := R1[q, m] + Ax[q, m]
  Ss2[q]           := R2[q, m] · R2[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R2[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R2[q, m] + Y[q, m]
}
/-- The binary32 sibling: only the declarations that pin axis order, the history shape and the extent of `s`. -/
def crossProg32 : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  tensor H(q, m, l)
  tensor S(h, q, s)
  tensor Sx(h, q, t)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ssc[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Vq[q]            := Ssc[q] + Eps[q]
  Sdc[q]           := sqrt(Vq[q])
  Nc[q, m]         := R1[q, m] / Sdc[q] · Gc[l, m]
  Qc[q, h, j]      := W_Qc[l, h, j, m] · Nc[q, m]
  Kc[t, h, j, l]   := W_Kc[l, h, j, m] · Mem[t, m]
  Vc[t, h, j, l]   := W_Vc[l, h, j, m] · Mem[t, m]
  Sx[h, q, t.]     := softmax(Qc[q, h, j] · Kc[t, h, j, l] · Scx[])
  Ac[q, h, j]      := Sx[h, q, t] · Vc[t, h, j, l]
  Ax[q, m]         := W_Oc[l, m, h, j] · Ac[q, h, j]
  R2[q, m]         := R1[q, m] + Ax[q, m]
  Ss2[q]           := R2[q, m] · R2[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R2[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R2[q, m] + Y[q, m]
}

def crossHoistedProg : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  tensor f64 X(q, m), W_Q(l, h, k, m), W_K(l, h, k, m), W_V(l, h, k, m), W_O(l, m, h, k)
  tensor f64 W_Qc(l, h, j, m), W_Kc(l, h, j, m), W_Vc(l, h, j, m), W_Oc(l, m, h, j), Mem(t, m), Gc(l, m), Scx()
  tensor f64 W_in(l, d, m), W_out(l, m, d), Inv(m), Eps(q), G1(l, m), G2(l, m), Sc()
  tensor f64 H(q, m, l)
  tensor f64 Ss1(q), Ve1(q), Sd1(q), N1(q, m)
  tensor f64 Q(q, h, k), K(s, h, k), V(s, h, k), S(h, q, s), AttnOut(q, h, k), Attn(q, m)
  tensor f64 R1(q, m), Ssc(q), Vq(q), Sdc(q), Nc(q, m)
  tensor f64 Qc(q, h, j), Kc(t, h, j), Vc(t, h, j), Sx(h, q, t), Ac(q, h, j), Ax(q, m)
  tensor f64 R2(q, m), Ss2(q), Ve2(q), Sd2(q), N2(q, m), F(q, d), Y(q, m)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ssc[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Vq[q]            := Ssc[q] + Eps[q]
  Sdc[q]           := sqrt(Vq[q])
  Nc[q, m]         := R1[q, m] / Sdc[q] · Gc[l, m]
  Qc[q, h, j]      := W_Qc[l, h, j, m] · Nc[q, m]
  Kc[t, h, j]      := W_Kc[l, h, j, m] · Mem[t, m]
  Vc[t, h, j]      := W_Vc[l, h, j, m] · Mem[t, m]
  Sx[h, q, t.]     := softmax(Qc[q, h, j] · Kc[t, h, j] · Scx[])
  Ac[q, h, j]      := Sx[h, q, t] · Vc[t, h, j]
  Ax[q, m]         := W_Oc[l, m, h, j] · Ac[q, h, j]
  R2[q, m]         := R1[q, m] + Ax[q, m]
  Ss2[q]           := R2[q, m] · R2[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R2[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R2[q, m] + Y[q, m]
}
/-- The binary32 sibling: only the declarations that pin axis order, the history shape and the extent of `s`. -/
def crossHoistedProg32 : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  tensor H(q, m, l)
  tensor S(h, q, s)
  tensor Sx(h, q, t)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ssc[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Vq[q]            := Ssc[q] + Eps[q]
  Sdc[q]           := sqrt(Vq[q])
  Nc[q, m]         := R1[q, m] / Sdc[q] · Gc[l, m]
  Qc[q, h, j]      := W_Qc[l, h, j, m] · Nc[q, m]
  Kc[t, h, j]      := W_Kc[l, h, j, m] · Mem[t, m]
  Vc[t, h, j]      := W_Vc[l, h, j, m] · Mem[t, m]
  Sx[h, q, t.]     := softmax(Qc[q, h, j] · Kc[t, h, j] · Scx[])
  Ac[q, h, j]      := Sx[h, q, t] · Vc[t, h, j]
  Ax[q, m]         := W_Oc[l, m, h, j] · Ac[q, h, j]
  R2[q, m]         := R1[q, m] + Ax[q, m]
  Ss2[q]           := R2[q, m] · R2[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R2[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R2[q, m] + Y[q, m]
}

/-! #### Cross-attention to a memory of its OWN width (`transformer_cross_wide`, `transformer_cross_wide32`)

`crossProg` with `Mem[t, e]` and `W_Kc[l, h, j, e]`, `W_Vc[l, h, j, e]`, where the memory width e = 8 differs from the
model width m = 4 (and from q = s = 5, t = 7, h = 3, k = 2, j = 6), as an encoder-decoder memory generally has its own
width. In `crossProg` the memory shares the axis `m` with the layer state, so an axis mix-up between "the state's
width" and "the memory's width" could not show; here the memory's contraction axis is a different axis with a
different extent, and every cross statement that touches it is `Kc` / `Vc`. Everything else is `crossProg`'s. -/

def crWKcWide : Array Float := scanStack (gqaGen 6.0 144)   -- [h = 3, j = 6, e = 8]
def crWVcWide : Array Float := scanStack (gqaGen 7.0 144)
def crMemWide : Array Float := gqaGen 9.0 56                -- [t = 7, e = 8]

def crossWideEnv64 : HashMap String DenseTensor :=
  [("W_Kc", t64 [3, 3, 6, 8] crWKcWide), ("W_Vc", t64 [3, 3, 6, 8] crWVcWide), ("Mem", t64 [7, 8] crMemWide)].foldl
    (fun e (n, t) => e.insert n t) (crossEnv64 crWKc crWVc)
def crossWideEnv32 : NamedDenseEnv32 :=
  [("W_Kc", t32 [3, 3, 6, 8] crWKcWide), ("W_Vc", t32 [3, 3, 6, 8] crWVcWide), ("Mem", t32 [7, 8] crMemWide)].foldl
    (fun e (n, t) => e.insert n t) (crossEnv32 crWKc crWVc)

def crossWideProg : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  tensor f64 X(q, m), W_Q(l, h, k, m), W_K(l, h, k, m), W_V(l, h, k, m), W_O(l, m, h, k)
  tensor f64 W_Qc(l, h, j, m), W_Kc(l, h, j, e), W_Vc(l, h, j, e), W_Oc(l, m, h, j), Mem(t, e), Gc(l, m), Scx()
  tensor f64 W_in(l, d, m), W_out(l, m, d), Inv(m), Eps(q), G1(l, m), G2(l, m), Sc()
  tensor f64 H(q, m, l)
  tensor f64 Ss1(q), Ve1(q), Sd1(q), N1(q, m)
  tensor f64 Q(q, h, k), K(s, h, k), V(s, h, k), S(h, q, s), AttnOut(q, h, k), Attn(q, m)
  tensor f64 R1(q, m), Ssc(q), Vq(q), Sdc(q), Nc(q, m)
  tensor f64 Qc(q, h, j), Kc(t, h, j, l), Vc(t, h, j, l), Sx(h, q, t), Ac(q, h, j), Ax(q, m)
  tensor f64 R2(q, m), Ss2(q), Ve2(q), Sd2(q), N2(q, m), F(q, d), Y(q, m)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ssc[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Vq[q]            := Ssc[q] + Eps[q]
  Sdc[q]           := sqrt(Vq[q])
  Nc[q, m]         := R1[q, m] / Sdc[q] · Gc[l, m]
  Qc[q, h, j]      := W_Qc[l, h, j, m] · Nc[q, m]
  Kc[t, h, j, l]   := W_Kc[l, h, j, e] · Mem[t, e]
  Vc[t, h, j, l]   := W_Vc[l, h, j, e] · Mem[t, e]
  Sx[h, q, t.]     := softmax(Qc[q, h, j] · Kc[t, h, j, l] · Scx[])
  Ac[q, h, j]      := Sx[h, q, t] · Vc[t, h, j, l]
  Ax[q, m]         := W_Oc[l, m, h, j] · Ac[q, h, j]
  R2[q, m]         := R1[q, m] + Ax[q, m]
  Ss2[q]           := R2[q, m] · R2[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R2[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R2[q, m] + Y[q, m]
}
/-- The binary32 sibling: only the declarations that pin axis order, the history shape and the extent of `s`. -/
def crossWideProg32 : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  tensor H(q, m, l)
  tensor S(h, q, s)
  tensor Sx(h, q, t)
  H[q, m, 0]       := X[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ssc[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Vq[q]            := Ssc[q] + Eps[q]
  Sdc[q]           := sqrt(Vq[q])
  Nc[q, m]         := R1[q, m] / Sdc[q] · Gc[l, m]
  Qc[q, h, j]      := W_Qc[l, h, j, m] · Nc[q, m]
  Kc[t, h, j, l]   := W_Kc[l, h, j, e] · Mem[t, e]
  Vc[t, h, j, l]   := W_Vc[l, h, j, e] · Mem[t, e]
  Sx[h, q, t.]     := softmax(Qc[q, h, j] · Kc[t, h, j, l] · Scx[])
  Ac[q, h, j]      := Sx[h, q, t] · Vc[t, h, j, l]
  Ax[q, m]         := W_Oc[l, m, h, j] · Ac[q, h, j]
  R2[q, m]         := R1[q, m] + Ax[q, m]
  Ss2[q]           := R2[q, m] · R2[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R2[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R2[q, m] + Y[q, m]
}

/-! ### Post-scan statements with the scan axis as an ordinary axis (`scan_postrole`, `scan_postrole32`)

A scaling recurrence `S[j, l] = X[j] · G[j]^l` over `iter l = 4` and six statements that nothing in the
recurrence reads, so each runs once after the scan with `l` an ordinary axis: an Iverson factor `[l ≥ 1]`
over a pinned read, a pinned read times an external `V[l]` (summed over `l`), a free read times `V[l]`
(summed over `l`), the same product kept (`T[j, l]`), a pinned read broadcast over `l`, and a masked
softmax over `l`. The history extent 4 differs from the other extent in the inputs (`j` = 2).

This fixture predates the Iverson lift (the bridge now lowers predicate factors), so `Zc` uses the
external 0/1 mask input `M = [0, 1, 1, 1]` where the Lean-level fixtures (`postRoleProg3`/`4` in
`ScanCompileTest`) use the Iverson `[l ≥ 1]`; the Iverson itself stays covered there. -/

def postRoleX : Array Float := #[1.0, 2.0]
def postRoleG : Array Float := #[2.0, 3.0]
def postRoleV : Array Float := #[1.0, 10.0, 100.0, 1000.0]
def postRoleM : Array Float := #[0.0, 1.0, 1.0, 1.0]

def postRoleProg : TLProgram := tlprog!{
  iter l = 4
  tensor f64 X(j), G(j), V(l), M(l), S(j, l), Zc(j), Ysum(j), Yfree(j), T (j, l), Bc(j, l), Sm(j, l)
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l] · G[j]
  Zc[j]      := S[j, 2] · M[l]
  Ysum[j]    := S[j, 2] · V[l]
  Yfree[j]   := S[j, l] · V[l]
  T[j, l]    := S[j, l] · V[l]
  Bc[j, l]   := S[j, 2]
  Sm[j, l.]  := softmax(where l ≤ 1)(S[j, l])
}
/-- The binary32 sibling: no declarations (the surface syntax pins the axis order). -/
def postRoleProg32 : TLProgram := tlprog!{
  iter l = 4
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l] · G[j]
  Zc[j]      := S[j, 2] · M[l]
  Ysum[j]    := S[j, 2] · V[l]
  Yfree[j]   := S[j, l] · V[l]
  T[j, l]    := S[j, l] · V[l]
  Bc[j, l]   := S[j, 2]
  Sm[j, l.]  := softmax(where l ≤ 1)(S[j, l])
}

/-! ### Two scans chained through a captured post-scan statement (`scan_twoscan_capture`)

`Pc[j] := S[j, 2]` reads the first (`l`) scan's finished history and feeds only the second (`m`) scan's
recurrence, so under the per-component closure of `finalizeScans` it is post for the `l`-scan and a captured
outer input of the `m`-scan; the schedule is `scan S, assign Pc, scan H`. Extents are distinct (j = 2, l = 4,
m = 3) and the pinned read is NOT the last history slot (2 of 0..3), so a wrong slot or a wrong order differs. -/

def twoScanCaptureX : Array Float := #[1.0, 2.0]
def twoScanCaptureA : Array Float := #[2.0, 3.0]

def twoScanCaptureProg : TLProgram := tlprog!{
  iter l = 4
  iter m = 3
  tensor f64 X(j), A(j), S(j, l), Pc(j), H(j, m)
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l] · A[j]
  Pc[j]      := S[j, 2]
  H[j, 0]    := X[j]
  H[j, m +1] := H[j, m] · Pc[j]
}

/-! ### 1-D convolution: a CNN, a causal TCN block and a patch embedding feeding the layer scan

A convolution is the first model whose COMPUTATION is an affine read: output position `o` reads the input
at `stride * o + dilation * i + bias` for kernel tap `i`. Valid convolution (no bias in the index), strided and
dilated reads of inputs AND of intermediates, a negative bias (causal left zero padding: a negative index is
read as zero, an index past the high end is refused at prepare, so zero padding exists on the low side only),
and a non-overlapping window (stride = window: a patch embedding). Every program's input `X(u, c)` (and `Img`) names
its position axis `u`, distinct from every output position axis (a shared name would name two extents).
* `cnnProg`: L = 23, C = 3, K1 = 2, D = 5, o = 22, K2 = 4, E = 6, p = 8, N = 7 (all nine extents distinct).
* `tcnProg`: L = o = 17, C = 2, K = 3 (both layers), D = 5, E = 6.
* `vitProg`: Img[30, 3], patch width 6 = stride, q = 5 patches, m = 4; then the standard pre-norm scan. -/

/-- Small biases by formula (`0.2 * sin (seed + 1.3 i)`), distinct per seed and of both signs. -/
def convBias (seed : Float) (n : Nat) : Array Float :=
  (Array.range n).map fun i => 0.2 * Float.sin (seed + 1.3 * i.toFloat)

def cnnX : Array Float := gqaGen 1.0 69      -- [l = 23, c = 3]
def cnnW1 : Array Float := gqaGen 2.0 30     -- [d = 5, i = 2, c = 3]
def cnnB1 : Array Float := convBias 1.0 5
def cnnW2 : Array Float := gqaGen 3.0 120    -- [e = 6, j = 4, d = 5]
def cnnB2 : Array Float := convBias 2.0 6
def cnnWc : Array Float := gqaGen 4.0 42     -- [n = 7, e = 6]
def cnnBc : Array Float := convBias 3.0 7
/-- `Ip[]` = 1 / p for the pooled extent p = 8. -/
def cnnIp : Array Float := #[1.0 / 8.0]
def cnnEnv64 : HashMap String DenseTensor :=
  env64 [("X", t64 [23, 3] cnnX), ("W1", t64 [5, 2, 3] cnnW1), ("B1", t64 [5] cnnB1),
         ("W2", t64 [6, 4, 5] cnnW2), ("B2", t64 [6] cnnB2), ("Ip", t64 [] cnnIp),
         ("Wc", t64 [7, 6] cnnWc), ("Bc", t64 [7] cnnBc)]
def cnnEnv32 : NamedDenseEnv32 :=
  env32 [("X", t32 [23, 3] cnnX), ("W1", t32 [5, 2, 3] cnnW1), ("B1", t32 [5] cnnB1),
         ("W2", t32 [6, 4, 5] cnnW2), ("B2", t32 [6] cnnB2), ("Ip", t32 [] cnnIp),
         ("Wc", t32 [7, 6] cnnWc), ("Bc", t32 [7] cnnBc)]

def cnnProg : TLProgram := tlprog!{
  axis o : ℕ = 22
  axis p : ℕ = 8
  tensor f64 X(u, c), W1(d, i, c), B1(d), W2(e, j, d), B2(e), Ip(), Wc(n, e), Bc(n)
  tensor f64 Y1(o, d), A1(o, d), Y2(p, e), A2(p, e), Gp(e), Zc(n), Pr(n)
  Y1[o, d] := W1[d, i, c] · X[o + i, c] + B1[d]
  A1[o, d] := relu(Y1[o, d])
  Y2[p, e] := W2[e, j, d] · A1[2 * p + 2 * j, d] + B2[e]
  A2[p, e] := relu(Y2[p, e])
  Gp[e]    := Ip[] · A2[p, e]
  Zc[n]    := Wc[n, e] · Gp[e] + Bc[n]
  Pr[n.]   := softmax(Zc[n])
}
/-- The binary32 sibling: only the declarations that pin the extents of the output position axes. -/
def cnnProg32 : TLProgram := tlprog!{
  axis o : ℕ = 22
  axis p : ℕ = 8
  Y1[o, d] := W1[d, i, c] · X[o + i, c] + B1[d]
  A1[o, d] := relu(Y1[o, d])
  Y2[p, e] := W2[e, j, d] · A1[2 * p + 2 * j, d] + B2[e]
  A2[p, e] := relu(Y2[p, e])
  Gp[e]    := Ip[] · A2[p, e]
  Zc[n]    := Wc[n, e] · Gp[e] + Bc[n]
  Pr[n.]   := softmax(Zc[n])
}

def tcnX : Array Float := gqaGen 1.0 34      -- [l = 17, c = 2]
def tcnW1 : Array Float := gqaGen 2.0 30     -- [d = 5, i = 3, c = 2]
def tcnB1 : Array Float := convBias 1.0 5
def tcnW2 : Array Float := gqaGen 3.0 90     -- [e = 6, j = 3, d = 5]
def tcnB2 : Array Float := convBias 2.0 6
def tcnWr : Array Float := gqaGen 4.0 12     -- [e = 6, c = 2]
def tcnEnv64 : HashMap String DenseTensor :=
  env64 [("X", t64 [17, 2] tcnX), ("W1", t64 [5, 3, 2] tcnW1), ("B1", t64 [5] tcnB1),
         ("W2", t64 [6, 3, 5] tcnW2), ("B2", t64 [6] tcnB2), ("Wr", t64 [6, 2] tcnWr)]
def tcnEnv32 : NamedDenseEnv32 :=
  env32 [("X", t32 [17, 2] tcnX), ("W1", t32 [5, 3, 2] tcnW1), ("B1", t32 [5] tcnB1),
         ("W2", t32 [6, 3, 5] tcnW2), ("B2", t32 [6] tcnB2), ("Wr", t32 [6, 2] tcnWr)]

/-- A TCN residual block: two dilated CAUSAL convolutions (dilations 2 and 4, left zero padding by the negative
    bias, output extent = input extent 17) with a relu after each, a 1x1 convolution on the skip path, residual add. -/
def tcnProg : TLProgram := tlprog!{
  axis o : ℕ = 17
  tensor f64 X(o, c), W1(d, i, c), B1(d), W2(e, j, d), B2(e), Wr(e, c)
  tensor f64 Y1(o, d), A1(o, d), Y2(o, e), A2(o, e), Rs(o, e), Out(o, e)
  Y1[o, d]  := W1[d, i, c] · X[o + 2 * i - 4, c] + B1[d]
  A1[o, d]  := relu(Y1[o, d])
  Y2[o, e]  := W2[e, j, d] · A1[o + 4 * j - 8, d] + B2[e]
  A2[o, e]  := relu(Y2[o, e])
  Rs[o, e]  := Wr[e, c] · X[o, c]
  Out[o, e] := A2[o, e] + Rs[o, e]
}
def tcnProg32 : TLProgram := tlprog!{
  axis o : ℕ = 17
  Y1[o, d]  := W1[d, i, c] · X[o + 2 * i - 4, c] + B1[d]
  A1[o, d]  := relu(Y1[o, d])
  Y2[o, e]  := W2[e, j, d] · A1[o + 4 * j - 8, d] + B2[e]
  A2[o, e]  := relu(Y2[o, e])
  Rs[o, e]  := Wr[e, c] · X[o, c]
  Out[o, e] := A2[o, e] + Rs[o, e]
}

def vitImg : Array Float := gqaGen 9.0 90    -- [l = 30, c = 3]
def vitWp : Array Float := gqaGen 5.0 72     -- [m = 4, i = 6, c = 3]
def vitPos : Array Float := gqaGen 6.0 20    -- [q = 5, m = 4]
def vitEnv64 : HashMap String DenseTensor :=
  (((maskEnv64.erase "X").insert "Img" (t64 [30, 3] vitImg)).insert "Wp" (t64 [4, 6, 3] vitWp)).insert
    "Pos" (t64 [5, 4] vitPos)
def vitEnv32 : NamedDenseEnv32 :=
  (((maskEnv32.erase "X").insert "Img" (t32 [30, 3] vitImg)).insert "Wp" (t32 [4, 6, 3] vitWp)).insert
    "Pos" (t32 [5, 4] vitPos)

/-- A patch embedding (non-overlapping windows of width 6, stride 6, plus a positional embedding) computed BEFORE the
    scan: it reads no scan state, so it is a plain pre-scan statement and its result is the scan's base state. -/
def vitProg : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  tensor f64 Img(u, c), Wp(m, i, c), Pos(q, m), Pe(q, m)
  tensor f64 W_Q(l, h, k, m), W_K(l, h, k, m), W_V(l, h, k, m), W_O(l, m, h, k)
  tensor f64 W_in(l, d, m), W_out(l, m, d), Inv(m), Eps(q), G1(l, m), G2(l, m), Sc()
  tensor f64 H(q, m, l)
  tensor f64 Ss1(q), Ve1(q), Sd1(q), N1(q, m)
  tensor f64 Q(q, h, k), K(s, h, k), V(s, h, k), S(h, q, s), AttnOut(q, h, k), Attn(q, m)
  tensor f64 R1(q, m), Ss2(q), Ve2(q), Sd2(q), N2(q, m), F(q, d), Y(q, m)
  Pe[q, m]         := Wp[m, i, c] · Img[6 * q + i, c] + Pos[q, m]
  H[q, m, 0]       := Pe[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ss2[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R1[q, m] + Y[q, m]
}
def vitProg32 : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 5
  tensor H(q, m, l)
  tensor S(h, q, s)
  Pe[q, m]         := Wp[m, i, c] · Img[6 * q + i, c] + Pos[q, m]
  H[q, m, 0]       := Pe[q, m]
  Ss1[q]           := H[q, m, l] · H[q, m, l] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  N1[q, m]         := H[q, m, l] / Sd1[q] · G1[l, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · N1[q, m]
  K[s, h, k]       := W_K[l, h, k, m] · N1[s, m]
  V[s, h, k]       := W_V[l, h, k, m] · N1[s, m]
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, h, k] · Sc[])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  R1[q, m]         := H[q, m, l] + Attn[q, m]
  Ss2[q]           := R1[q, m] · R1[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  N2[q, m]         := R1[q, m] / Sd2[q] · G2[l, m]
  F[q, d]          := gelu(W_in[l, d, m] · N2[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  H[q, m, l +1]    := R1[q, m] + Y[q, m]
}

/-! ### 1-D U-Net (two levels): pooling, upsampling and skip connections

The conv fixtures above have no resolution change on the way back up. Here an encoder level (causal convolution, relu), a
pool to half the length, a bottleneck convolution, an upsample back to full length, a skip connection from the encoder and a
decoder convolution with a 1x1 output convolution. Two programs cover the variants:
* `unet1d_add`: MAX pool (`maxreduce(E1[2 * p + k, d])`, window axis `k`), TRANSPOSED-convolution upsample (the bijective
  multi-axis scatter `Up[2 * p + k, d]`), the skip as a SUM.
* `unet1d_cat`: MEAN pool (the scalar input `Hf = 1 / 2` times a window sum), NEAREST-neighbour upsample (a 1x1 convolution `Q`,
  then two scatters `Up[2 * p]`, `Up[2 * p + 1]` into one tensor), the skip as a CONCATENATION along channels (two scatters
  `Cat[o, 1 * d]`, `Cat[o, 1 * d + 5]` into one tensor) read by the decoder convolution.
Every convolution is causal (a negative index bias: left zero padding, extent preserved). Extents: o = 16, p = 8, k = 2,
c = 4 (input AND output channels), i = 3 (encoder taps), j = 4 (bottleneck taps), d = 5, f = 6, g = 7, l = 3 (decoder taps,
a separate axis of a separate tensor from `i`), z = 10 (concatenated channels). No two axes of one tensor share an extent. -/

def unetX : Array Float := gqaGen 1.0 64        -- [u = 16, c = 4]
def unetW1 : Array Float := gqaGen 2.0 60       -- [d = 5, i = 3, c = 4]
def unetB1 : Array Float := convBias 1.0 5
def unetW2 : Array Float := gqaGen 3.0 120      -- [f = 6, j = 4, d = 5]
def unetB2 : Array Float := convBias 2.0 6
def unetWt : Array Float := gqaGen 4.0 60       -- [d = 5, k = 2, f = 6]
def unetW3 : Array Float := gqaGen 5.0 105      -- [g = 7, l = 3, d = 5]
def unetB3 : Array Float := convBias 3.0 7
def unetWo : Array Float := gqaGen 6.0 28       -- [c = 4, g = 7]
def unetBo : Array Float := convBias 4.0 4
def unetWn : Array Float := gqaGen 7.0 30       -- [d = 5, f = 6]
def unetBn : Array Float := convBias 5.0 5
def unetWz : Array Float := gqaGen 8.0 210      -- [g = 7, l = 3, z = 10]
/-- `Hf[]` = 1 / k for the pool window k = 2. -/
def unetHf : Array Float := #[0.5]
def unetAddEnv64 : HashMap String DenseTensor :=
  env64 [("X", t64 [16, 4] unetX), ("W1", t64 [5, 3, 4] unetW1), ("B1", t64 [5] unetB1),
         ("W2", t64 [6, 4, 5] unetW2), ("B2", t64 [6] unetB2), ("Wt", t64 [5, 2, 6] unetWt),
         ("W3", t64 [7, 3, 5] unetW3), ("B3", t64 [7] unetB3), ("Wo", t64 [4, 7] unetWo), ("Bo", t64 [4] unetBo)]
def unetAddEnv32 : NamedDenseEnv32 :=
  env32 [("X", t32 [16, 4] unetX), ("W1", t32 [5, 3, 4] unetW1), ("B1", t32 [5] unetB1),
         ("W2", t32 [6, 4, 5] unetW2), ("B2", t32 [6] unetB2), ("Wt", t32 [5, 2, 6] unetWt),
         ("W3", t32 [7, 3, 5] unetW3), ("B3", t32 [7] unetB3), ("Wo", t32 [4, 7] unetWo), ("Bo", t32 [4] unetBo)]
def unetCatEnv64 : HashMap String DenseTensor :=
  env64 [("X", t64 [16, 4] unetX), ("W1", t64 [5, 3, 4] unetW1), ("B1", t64 [5] unetB1), ("Hf", t64 [] unetHf),
         ("W2", t64 [6, 4, 5] unetW2), ("B2", t64 [6] unetB2), ("Wn", t64 [5, 6] unetWn), ("Bn", t64 [5] unetBn),
         ("W3", t64 [7, 3, 10] unetWz), ("B3", t64 [7] unetB3), ("Wo", t64 [4, 7] unetWo), ("Bo", t64 [4] unetBo)]
def unetCatEnv32 : NamedDenseEnv32 :=
  env32 [("X", t32 [16, 4] unetX), ("W1", t32 [5, 3, 4] unetW1), ("B1", t32 [5] unetB1), ("Hf", t32 [] unetHf),
         ("W2", t32 [6, 4, 5] unetW2), ("B2", t32 [6] unetB2), ("Wn", t32 [5, 6] unetWn), ("Bn", t32 [5] unetBn),
         ("W3", t32 [7, 3, 10] unetWz), ("B3", t32 [7] unetB3), ("Wo", t32 [4, 7] unetWo), ("Bo", t32 [4] unetBo)]

def unetAddProg : TLProgram := tlprog!{
  axis o : ℕ = 16
  axis p : ℕ = 8
  axis k : ℕ = 2
  tensor f64 X(u, c), W1(d, i, c), B1(d), W2(f, j, d), B2(f), Wt(d, k, f), W3(g, l, d), B3(g), Wo(c, g), Bo(c)
  tensor f64 Y1(o, d), E1(o, d), P(p, d), Y2(p, f), E2(p, f), Up(o, d), Sk(o, d), Y3(o, g), E3(o, g), Out(o, c)
  Y1[o, d]  := W1[d, i, c] · X[o + i - 2, c] + B1[d]
  E1[o, d]  := relu(Y1[o, d])
  P[p, d]   := maxreduce(E1[2 * p + k, d])
  Y2[p, f]  := W2[f, j, d] · P[p + j - 3, d] + B2[f]
  E2[p, f]  := relu(Y2[p, f])
  Up[2 * p + k, d] := Wt[d, k, f] · E2[p, f]
  Sk[o, d]  := E1[o, d] + Up[o, d]
  Y3[o, g]  := W3[g, l, d] · Sk[o + l - 2, d] + B3[g]
  E3[o, g]  := relu(Y3[o, g])
  Out[o, c] := Wo[c, g] · E3[o, g] + Bo[c]
}
def unetAddProg32 : TLProgram := tlprog!{
  axis o : ℕ = 16
  axis p : ℕ = 8
  axis k : ℕ = 2
  Y1[o, d]  := W1[d, i, c] · X[o + i - 2, c] + B1[d]
  E1[o, d]  := relu(Y1[o, d])
  P[p, d]   := maxreduce(E1[2 * p + k, d])
  Y2[p, f]  := W2[f, j, d] · P[p + j - 3, d] + B2[f]
  E2[p, f]  := relu(Y2[p, f])
  Up[2 * p + k, d] := Wt[d, k, f] · E2[p, f]
  Sk[o, d]  := E1[o, d] + Up[o, d]
  Y3[o, g]  := W3[g, l, d] · Sk[o + l - 2, d] + B3[g]
  E3[o, g]  := relu(Y3[o, g])
  Out[o, c] := Wo[c, g] · E3[o, g] + Bo[c]
}

def unetCatProg : TLProgram := tlprog!{
  axis o : ℕ = 16
  axis p : ℕ = 8
  axis k : ℕ = 2
  axis z : ℕ = 10
  tensor f64 X(u, c), W1(d, i, c), B1(d), Hf(), W2(f, j, d), B2(f), Wn(d, f), Bn(d), W3(g, l, z), B3(g), Wo(c, g), Bo(c)
  tensor f64 Y1(o, d), E1(o, d), P(p, d), Y2(p, f), E2(p, f), Q(p, d), Up(o, d), Cat(o, z), Y3(o, g), E3(o, g), Out(o, c)
  Y1[o, d]  := W1[d, i, c] · X[o + i - 2, c] + B1[d]
  E1[o, d]  := relu(Y1[o, d])
  P[p, d]   := Hf[] · E1[2 * p + k, d]
  Y2[p, f]  := W2[f, j, d] · P[p + j - 3, d] + B2[f]
  E2[p, f]  := relu(Y2[p, f])
  Q[p, d]   := Wn[d, f] · E2[p, f] + Bn[d]
  Up[2 * p, d]     := Q[p, d]
  Up[2 * p + 1, d] := Q[p, d]
  Cat[o, 1 * d]     := E1[o, d]
  Cat[o, 1 * d + 5] := Up[o, d]
  Y3[o, g]  := W3[g, l, z] · Cat[o + l - 2, z] + B3[g]
  E3[o, g]  := relu(Y3[o, g])
  Out[o, c] := Wo[c, g] · E3[o, g] + Bo[c]
}
def unetCatProg32 : TLProgram := tlprog!{
  axis o : ℕ = 16
  axis p : ℕ = 8
  axis k : ℕ = 2
  axis z : ℕ = 10
  tensor Up(o, d), Cat(o, z)
  Y1[o, d]  := W1[d, i, c] · X[o + i - 2, c] + B1[d]
  E1[o, d]  := relu(Y1[o, d])
  P[p, d]   := Hf[] · E1[2 * p + k, d]
  Y2[p, f]  := W2[f, j, d] · P[p + j - 3, d] + B2[f]
  E2[p, f]  := relu(Y2[p, f])
  Q[p, d]   := Wn[d, f] · E2[p, f] + Bn[d]
  Up[2 * p, d]     := Q[p, d]
  Up[2 * p + 1, d] := Q[p, d]
  Cat[o, 1 * d]     := E1[o, d]
  Cat[o, 1 * d + 5] := Up[o, d]
  Y3[o, g]  := W3[g, l, z] · Cat[o + l - 2, z] + B3[g]
  E3[o, g]  := relu(Y3[o, g])
  Out[o, c] := Wo[c, g] · E3[o, g] + Bo[c]
}

/-! ### 1-D U-Net inside a scan, and a colliding scratch scatter in a scan step

`unet1d_add_scan` / `unet1d_cat_scan`: a 3-step scan (`iter t = 3`) whose state `Z(o, c, t)` starts at `X` and whose step is one full pass
of `unet1d_add` / `unet1d_cat` above (same weights and extents) with the residual state write `Z[o, c, t + 1] := Z[o, c, t] + Out[o, c]`.
The upsample is a SINGLE-WRITER scatter into step-local scratch `Up` (the scan-step scratch-scatter admission): the transposed
convolution `Up[2 * p + k, d]` (add) and the nearest-neighbour `Up[2 * p + k, d] := Ones[k] · Q[p, d]` (cat, `Ones` all ones). The cat
variant writes the concatenation skip as SPLIT WEIGHTS: `W3a` / `W3b` are the `z < 5` / `z ≥ 5` halves of `unetWz` (`unet1d_cat`'s `W3`),
so one step equals `unet1d_cat`'s model exactly. `scan_scratch_collide`: the overlapping stride-1 placement `Up[p + j, d]` (p = 4, j = 3:
rows 1 to 4 are written two or three times), so the ⊕ (real sum) collision rule of a scratch scatter is pinned; extents o = 6, c = 2,
f = 4, d = 5. -/

/-- The `[g = 7, l = 3, d = 5]` half of `unetWz` (`[g, l, z = 10]`) at channel offset `off` (0: the `E1` half, 5: the `Up` half). -/
def unetWzHalf (off : Nat) : Array Float :=
  (Array.range 105).map fun n => unetWz[(n / 5) * 10 + off + n % 5]!
def unetOnes : Array Float := #[1.0, 1.0]
def collideX0 : Array Float := gqaGen 9.0 12    -- [o = 6, c = 2]
def collideWe : Array Float := gqaGen 10.0 8    -- [f = 4, c = 2]
def collideWc : Array Float := gqaGen 11.0 60   -- [d = 5, j = 3, f = 4]
def collideWy : Array Float := gqaGen 12.0 10   -- [c = 2, d = 5]
def unetCatScanEnv64 : HashMap String DenseTensor :=
  env64 [("X", t64 [16, 4] unetX), ("W1", t64 [5, 3, 4] unetW1), ("B1", t64 [5] unetB1), ("Hf", t64 [] unetHf),
         ("W2", t64 [6, 4, 5] unetW2), ("B2", t64 [6] unetB2), ("Wn", t64 [5, 6] unetWn), ("Bn", t64 [5] unetBn), ("Ones", t64 [2] unetOnes),
         ("W3a", t64 [7, 3, 5] (unetWzHalf 0)), ("W3b", t64 [7, 3, 5] (unetWzHalf 5)), ("B3", t64 [7] unetB3), ("Wo", t64 [4, 7] unetWo),
         ("Bo", t64 [4] unetBo)]
def unetCatScanEnv32 : NamedDenseEnv32 :=
  env32 [("X", t32 [16, 4] unetX), ("W1", t32 [5, 3, 4] unetW1), ("B1", t32 [5] unetB1), ("Hf", t32 [] unetHf),
         ("W2", t32 [6, 4, 5] unetW2), ("B2", t32 [6] unetB2), ("Wn", t32 [5, 6] unetWn), ("Bn", t32 [5] unetBn), ("Ones", t32 [2] unetOnes),
         ("W3a", t32 [7, 3, 5] (unetWzHalf 0)), ("W3b", t32 [7, 3, 5] (unetWzHalf 5)), ("B3", t32 [7] unetB3), ("Wo", t32 [4, 7] unetWo),
         ("Bo", t32 [4] unetBo)]
def diagWc : Array Float := gqaGen 13.0 12      -- [j = 3, f = 4]
def diagWy : Array Float := gqaGen 14.0 12      -- [c = 2, d = 6]
def diagEnv64 : HashMap String DenseTensor :=
  env64 [("X0", t64 [6, 2] collideX0), ("We", t64 [4, 2] collideWe), ("Wc", t64 [3, 4] diagWc), ("Wy", t64 [2, 6] diagWy)]
def diagEnv32 : NamedDenseEnv32 :=
  env32 [("X0", t32 [6, 2] collideX0), ("We", t32 [4, 2] collideWe), ("Wc", t32 [3, 4] diagWc), ("Wy", t32 [2, 6] diagWy)]
def strideX0 : Array Float := gqaGen 15.0 16     -- [o = 8, c = 2]
def strideW1 : Array Float := gqaGen 16.0 6      -- [f = 3, c = 2]
def strideV : Array Float := gqaGen 17.0 3       -- [f = 3]
def strideWo : Array Float := gqaGen 18.0 8      -- [c = 2, d = 4]
def strideEnv64 : HashMap String DenseTensor :=
  env64 [("X0", t64 [8, 2] strideX0), ("W1", t64 [3, 2] strideW1), ("V", t64 [3] strideV), ("Wo", t64 [2, 4] strideWo)]
def strideEnv32 : NamedDenseEnv32 :=
  env32 [("X0", t32 [8, 2] strideX0), ("W1", t32 [3, 2] strideW1), ("V", t32 [3] strideV), ("Wo", t32 [2, 4] strideWo)]
def collideEnv64 : HashMap String DenseTensor :=
  env64 [("X0", t64 [6, 2] collideX0), ("We", t64 [4, 2] collideWe), ("Wc", t64 [5, 3, 4] collideWc), ("Wy", t64 [2, 5] collideWy)]
def collideEnv32 : NamedDenseEnv32 :=
  env32 [("X0", t32 [6, 2] collideX0), ("We", t32 [4, 2] collideWe), ("Wc", t32 [5, 3, 4] collideWc), ("Wy", t32 [2, 5] collideWy)]

def unetAddScanProg : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 16
  axis p : ℕ = 8
  axis k : ℕ = 2
  tensor f64 X(o, c), W1(d, i, c), B1(d), W2(f, j, d), B2(f), Wt(d, k, f), W3(g, l, d), B3(g), Wo(c, g), Bo(c)
  tensor f64 Z(o, c, t), Y1(o, d), E1(o, d), P(p, d), Y2(p, f), E2(p, f), Up(o, d), Sk(o, d), Y3(o, g), E3(o, g), Out(o, c)
  Z[o, c, 0] := X[o, c]
  Y1[o, d]  := W1[d, i, c] · Z[o + i - 2, c, t] + B1[d]
  E1[o, d]  := relu(Y1[o, d])
  P[p, d]   := maxreduce(E1[2 * p + k, d])
  Y2[p, f]  := W2[f, j, d] · P[p + j - 3, d] + B2[f]
  E2[p, f]  := relu(Y2[p, f])
  Up[2 * p + k, d] := Wt[d, k, f] · E2[p, f]
  Sk[o, d]  := E1[o, d] + Up[o, d]
  Y3[o, g]  := W3[g, l, d] · Sk[o + l - 2, d] + B3[g]
  E3[o, g]  := relu(Y3[o, g])
  Out[o, c] := Wo[c, g] · E3[o, g] + Bo[c]
  Z[o, c, t +1] := Z[o, c, t] + Out[o, c]
}

def unetAddScanProg32 : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 16
  axis p : ℕ = 8
  axis k : ℕ = 2
  tensor X(o, c), W1(d, i, c), B1(d), W2(f, j, d), B2(f), Wt(d, k, f), W3(g, l, d), B3(g), Wo(c, g), Bo(c)
  tensor Z(o, c, t), Y1(o, d), E1(o, d), P(p, d), Y2(p, f), E2(p, f), Up(o, d), Sk(o, d), Y3(o, g), E3(o, g), Out(o, c)
  Z[o, c, 0] := X[o, c]
  Y1[o, d]  := W1[d, i, c] · Z[o + i - 2, c, t] + B1[d]
  E1[o, d]  := relu(Y1[o, d])
  P[p, d]   := maxreduce(E1[2 * p + k, d])
  Y2[p, f]  := W2[f, j, d] · P[p + j - 3, d] + B2[f]
  E2[p, f]  := relu(Y2[p, f])
  Up[2 * p + k, d] := Wt[d, k, f] · E2[p, f]
  Sk[o, d]  := E1[o, d] + Up[o, d]
  Y3[o, g]  := W3[g, l, d] · Sk[o + l - 2, d] + B3[g]
  E3[o, g]  := relu(Y3[o, g])
  Out[o, c] := Wo[c, g] · E3[o, g] + Bo[c]
  Z[o, c, t +1] := Z[o, c, t] + Out[o, c]
}

def unetCatScanProg : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 16
  axis p : ℕ = 8
  axis k : ℕ = 2
  tensor f64 X(o, c), W1(d, i, c), B1(d), Hf(), W2(f, j, d), B2(f), Wn(d, f), Bn(d), Ones(k), W3a(g, l, d), W3b(g, l, d), B3(g), Wo(c, g), Bo(c)
  tensor f64 Z(o, c, t), Y1(o, d), E1(o, d), P(p, d), Y2(p, f), E2(p, f), Q(p, d), Up(o, d), Y3(o, g), E3(o, g), Out(o, c)
  Z[o, c, 0] := X[o, c]
  Y1[o, d]  := W1[d, i, c] · Z[o + i - 2, c, t] + B1[d]
  E1[o, d]  := relu(Y1[o, d])
  P[p, d]   := Hf[] · E1[2 * p + k, d]
  Y2[p, f]  := W2[f, j, d] · P[p + j - 3, d] + B2[f]
  E2[p, f]  := relu(Y2[p, f])
  Q[p, d]   := Wn[d, f] · E2[p, f] + Bn[d]
  Up[2 * p + k, d] := Ones[k] · Q[p, d]
  Y3[o, g]  := W3a[g, l, d] · E1[o + l - 2, d] + W3b[g, l, d] · Up[o + l - 2, d] + B3[g]
  E3[o, g]  := relu(Y3[o, g])
  Out[o, c] := Wo[c, g] · E3[o, g] + Bo[c]
  Z[o, c, t +1] := Z[o, c, t] + Out[o, c]
}

def unetCatScanProg32 : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 16
  axis p : ℕ = 8
  axis k : ℕ = 2
  tensor X(o, c), W1(d, i, c), B1(d), Hf(), W2(f, j, d), B2(f), Wn(d, f), Bn(d), Ones(k), W3a(g, l, d), W3b(g, l, d), B3(g), Wo(c, g), Bo(c)
  tensor Z(o, c, t), Y1(o, d), E1(o, d), P(p, d), Y2(p, f), E2(p, f), Q(p, d), Up(o, d), Y3(o, g), E3(o, g), Out(o, c)
  Z[o, c, 0] := X[o, c]
  Y1[o, d]  := W1[d, i, c] · Z[o + i - 2, c, t] + B1[d]
  E1[o, d]  := relu(Y1[o, d])
  P[p, d]   := Hf[] · E1[2 * p + k, d]
  Y2[p, f]  := W2[f, j, d] · P[p + j - 3, d] + B2[f]
  E2[p, f]  := relu(Y2[p, f])
  Q[p, d]   := Wn[d, f] · E2[p, f] + Bn[d]
  Up[2 * p + k, d] := Ones[k] · Q[p, d]
  Y3[o, g]  := W3a[g, l, d] · E1[o + l - 2, d] + W3b[g, l, d] · Up[o + l - 2, d] + B3[g]
  E3[o, g]  := relu(Y3[o, g])
  Out[o, c] := Wo[c, g] · E3[o, g] + Bo[c]
  Z[o, c, t +1] := Z[o, c, t] + Out[o, c]
}

def collideScanProg : TLProgram := tlprog!{
  iter t = 3
  axis p : ℕ = 4
  axis j : ℕ = 3
  tensor f64 X0(o, c), We(f, c), Wc(d, j, f), Wy(c, d)
  tensor f64 Z(o, c, t), E(p, f), R(p, f), Up(o, d), Y3(o, c)
  Z[o, c, 0] := X0[o, c]
  E[p, f]  := We[f, c] · Z[p, c, t]
  R[p, f]  := relu(E[p, f])
  Up[p + j, d] := Wc[d, j, f] · R[p, f]
  Y3[o, c] := Wy[c, d] · Up[o, d]
  Z[o, c, t +1] := Z[o, c, t] + Y3[o, c]
}

/-- `scan_scratch_diag`: the collision program with a REPEATED axis in the scratch row, `Up[p + j, p + j]` (the diagonal cells `(s, s)`,
    `s = p + j`, receive 1 to 3 summed contributions; every off-diagonal cell stays at the identity). -/
def diagScanProg : TLProgram := tlprog!{
  iter t = 3
  axis p : ℕ = 4
  axis j : ℕ = 3
  tensor f64 X0(o, c), We(f, c), Wc(j, f), Wy(c, d)
  tensor f64 Z(o, c, t), E(p, f), R(p, f), Up(o, d), Y3(o, c)
  Z[o, c, 0] := X0[o, c]
  E[p, f]  := We[f, c] · Z[p, c, t]
  R[p, f]  := relu(E[p, f])
  Up[p + j, p + j] := Wc[j, f] · R[p, f]
  Y3[o, c] := Wy[c, d] · Up[o, d]
  Z[o, c, t +1] := Z[o, c, t] + Y3[o, c]
}

def diagScanProg32 : TLProgram := tlprog!{
  iter t = 3
  axis p : ℕ = 4
  axis j : ℕ = 3
  tensor X0(o, c), We(f, c), Wc(j, f), Wy(c, d)
  tensor Z(o, c, t), E(p, f), R(p, f), Up(o, d), Y3(o, c)
  Z[o, c, 0] := X0[o, c]
  E[p, f]  := We[f, c] · Z[p, c, t]
  R[p, f]  := relu(E[p, f])
  Up[p + j, p + j] := Wc[j, f] · R[p, f]
  Y3[o, c] := Wy[c, d] · Up[o, d]
  Z[o, c, t +1] := Z[o, c, t] + Y3[o, c]
}

/-- `scan_scratch_stride`: a repeated axis with DIFFERENT coefficients per slot, `Up[2 * p, p]` (the cells `(2p, p)`: injective, so no
    collisions; every other cell stays at the identity). The companion of `scan_scratch_diag` (equal coefficients, colliding). -/
def strideScanProg : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis p : ℕ = 4
  tensor f64 X0(o, c), W1(f, c), V(f), Wo(c, d)
  tensor f64 Z(o, c, t), E2(p, f), Up(o, d), Y3(o, c)
  Z[o, c, 0] := X0[o, c]
  E2[p, f] := relu(W1[f, c] · Z[2 * p, c, t])
  Up[2 * p, p] := V[f] · E2[p, f]
  Y3[o, c] := Wo[c, d] · Up[o, d]
  Z[o, c, t +1] := Z[o, c, t] + Y3[o, c]
}

def strideScanProg32 : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis p : ℕ = 4
  tensor X0(o, c), W1(f, c), V(f), Wo(c, d)
  tensor Z(o, c, t), E2(p, f), Up(o, d), Y3(o, c)
  Z[o, c, 0] := X0[o, c]
  E2[p, f] := relu(W1[f, c] · Z[2 * p, c, t])
  Up[2 * p, p] := V[f] · E2[p, f]
  Y3[o, c] := Wo[c, d] · Up[o, d]
  Z[o, c, t +1] := Z[o, c, t] + Y3[o, c]
}

/-- `scan_scratch_unary`: `scan_scratch_stride` with an inline `exp` read in the scratch scatter's compute
    half, `Up[2 * p, p] := V[f] · exp(E2[p, f + 1])`; the lane `f = 2` reads `E2[p, 3]` out of bounds,
    so Dense pads then applies `exp` (`exp 0 = 1`). Same inputs as `scan_scratch_stride`. -/
def unaryScanProg : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis p : ℕ = 4
  tensor f64 X0(o, c), W1(f, c), V(f), Wo(c, d)
  tensor f64 Z(o, c, t), E2(p, f), Up(o, d), Y3(o, c)
  Z[o, c, 0] := X0[o, c]
  E2[p, f] := relu(W1[f, c] · Z[2 * p, c, t])
  Up[2 * p, p] := V[f] · exp(E2[p, f + 1])
  Y3[o, c] := Wo[c, d] · Up[o, d]
  Z[o, c, t +1] := Z[o, c, t] + Y3[o, c]
}
def unaryScanProg32 : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis p : ℕ = 4
  tensor X0(o, c), W1(f, c), V(f), Wo(c, d)
  tensor Z(o, c, t), E2(p, f), Up(o, d), Y3(o, c)
  Z[o, c, 0] := X0[o, c]
  E2[p, f] := relu(W1[f, c] · Z[2 * p, c, t])
  Up[2 * p, p] := V[f] · exp(E2[p, f + 1])
  Y3[o, c] := Wo[c, d] · Up[o, d]
  Z[o, c, t +1] := Z[o, c, t] + Y3[o, c]
}

/-! ### Scatter into the scan STATE (`desugarStateScatter`)

`state_scatter_up`: the transposed-convolution write goes straight into the state, `Z[2 * p + k, c, t +1] := Wt[c, k, f] · E[p, f]`
(the row names two source axes, `p` and `k`; the whole state is replaced each step). The pipeline rewrites it to the scratch scatter
`Z__scatter[2 * p + k, c] := …` plus the plain commit `Z[o, c, t +1] := Z__scatter[o, c]` (`Pipeline/StateScatter.lean`), so every
backend sees only forms it already accepts. `state_scatter_up2d` is the same with two multi-axis slots, `Z[2 * p + a, 2 * q + b, c, t +1]`.
Extents: o = 8, p = 4, k = 2 (1-D); o = 4, r = 6, p = 2, q = 3, a = b = 2 (2-D); c = 2, f = 3. -/

def sUpX : Array Float := gqaGen 19.0 16       -- [o = 8, c = 2]
def sUpW : Array Float := gqaGen 20.0 6        -- [f = 3, c = 2]
def sUpWt : Array Float := gqaGen 21.0 12      -- [c = 2, k = 2, f = 3]
def sUpEnv64 : HashMap String DenseTensor :=
  env64 [("X", t64 [8, 2] sUpX), ("W", t64 [3, 2] sUpW), ("Wt", t64 [2, 2, 3] sUpWt)]
def sUpEnv32 : NamedDenseEnv32 :=
  env32 [("X", t32 [8, 2] sUpX), ("W", t32 [3, 2] sUpW), ("Wt", t32 [2, 2, 3] sUpWt)]
def sUp2X : Array Float := gqaGen 22.0 48      -- [o = 4, r = 6, c = 2]
def sUp2Wt : Array Float := gqaGen 23.0 24     -- [c = 2, a = 2, b = 2, f = 3]
def sUp2Env64 : HashMap String DenseTensor :=
  env64 [("X", t64 [4, 6, 2] sUp2X), ("W", t64 [3, 2] sUpW), ("Wt", t64 [2, 2, 2, 3] sUp2Wt)]
def sUp2Env32 : NamedDenseEnv32 :=
  env32 [("X", t32 [4, 6, 2] sUp2X), ("W", t32 [3, 2] sUpW), ("Wt", t32 [2, 2, 2, 3] sUp2Wt)]

def stateUpProg : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis p : ℕ = 4
  axis k : ℕ = 2
  tensor f64 X(o, c), W(f, c), Wt(c, k, f)
  tensor f64 Z(o, c, t), E(p, f)
  Z[o, c, 0] := X[o, c]
  E[p, f] := relu(W[f, c] · Z[2 * p, c, t])
  Z[2 * p + k, c, t +1] := Wt[c, k, f] · E[p, f]
}

def stateUpProg32 : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis p : ℕ = 4
  axis k : ℕ = 2
  tensor X(o, c), W(f, c), Wt(c, k, f)
  tensor Z(o, c, t), E(p, f)
  Z[o, c, 0] := X[o, c]
  E[p, f] := relu(W[f, c] · Z[2 * p, c, t])
  Z[2 * p + k, c, t +1] := Wt[c, k, f] · E[p, f]
}

def stateUp2dProg : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis r : ℕ = 6
  axis p : ℕ = 2
  axis q : ℕ = 3
  axis a : ℕ = 2
  axis b : ℕ = 2
  tensor f64 X(o, r, c), W(f, c), Wt(c, a, b, f)
  tensor f64 Z(o, r, c, t), E(p, q, f)
  Z[o, r, c, 0] := X[o, r, c]
  E[p, q, f] := relu(W[f, c] · Z[2 * p, 2 * q, c, t])
  Z[2 * p + a, 2 * q + b, c, t +1] := Wt[c, a, b, f] · E[p, q, f]
}

def stateUp2dProg32 : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis r : ℕ = 6
  axis p : ℕ = 2
  axis q : ℕ = 3
  axis a : ℕ = 2
  axis b : ℕ = 2
  tensor X(o, r, c), W(f, c), Wt(c, a, b, f)
  tensor Z(o, r, c, t), E(p, q, f)
  Z[o, r, c, 0] := X[o, r, c]
  E[p, q, f] := relu(W[f, c] · Z[2 * p, 2 * q, c, t])
  Z[2 * p + a, 2 * q + b, c, t +1] := Wt[c, a, b, f] · E[p, q, f]
}

/-! `state_scatter_group`: SEVERAL recurrence writers to the one state. Three writers share `Z`: the multi-axis row `Z[2 * p + k, c, t +1]`, a
strided single-axis row `Z[2 * p + 1, c, t +1]` that overlaps the odd rows of the first (collisions SUM) and an identity-row carry
`Z[o, c, t +1] := Z[o, c, t]`. The pipeline rewrites the group to two scratch scatters (`Z__scatter`, `Z__scatter2`) and ONE commit
`Z[o, c, t +1] := Z__scatter[o, c] + Z__scatter2[o, c] + Z[o, c, t]`. Extents as `state_scatter_up`, plus `V[f, c]`. -/

def sUpV : Array Float := gqaGen 24.0 6        -- [f = 3, c = 2]
def sGrpEnv64 : HashMap String DenseTensor :=
  env64 [("X", t64 [8, 2] sUpX), ("W", t64 [3, 2] sUpW), ("Wt", t64 [2, 2, 3] sUpWt), ("V", t64 [3, 2] sUpV)]
def sGrpEnv32 : NamedDenseEnv32 :=
  env32 [("X", t32 [8, 2] sUpX), ("W", t32 [3, 2] sUpW), ("Wt", t32 [2, 2, 3] sUpWt), ("V", t32 [3, 2] sUpV)]

def stateGroupProg : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis p : ℕ = 4
  axis k : ℕ = 2
  tensor f64 X(o, c), W(f, c), Wt(c, k, f), V(f, c)
  tensor f64 Z(o, c, t), E(p, f)
  Z[o, c, 0] := X[o, c]
  E[p, f] := relu(W[f, c] · Z[2 * p, c, t])
  Z[2 * p + k, c, t +1] := Wt[c, k, f] · E[p, f]
  Z[2 * p + 1, c, t +1] := V[f, c] · E[p, f]
  Z[o, c, t +1] := Z[o, c, t]
}

def stateGroupProg32 : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis p : ℕ = 4
  axis k : ℕ = 2
  tensor X(o, c), W(f, c), Wt(c, k, f), V(f, c)
  tensor Z(o, c, t), E(p, f)
  Z[o, c, 0] := X[o, c]
  E[p, f] := relu(W[f, c] · Z[2 * p, c, t])
  Z[2 * p + k, c, t +1] := Wt[c, k, f] · E[p, f]
  Z[2 * p + 1, c, t +1] := V[f, c] · E[p, f]
  Z[o, c, t +1] := Z[o, c, t]
}

/-! ### CTC forward, sum semiring, in two forms (`ctc_shift`, `ctc_k`)

The connectionist-temporal-classification forward recurrence for the target `[1, 1, 2]` over three classes (blank, 1, 2), T = 6 frames, `S = 7` extended
positions, `P` a softmax of fixed logits. The state holds the PRE-emission forward variable, so each step is `Z[., t +1] ⊕= E[s, t] · Z[s, t]` over the three
transitions stay / advance / skip (the skip masked by `Sk`, forbidden over the repeated label); the result is `Prob = (Z[S-2] + Z[S-1]) · E` at the last frame,
and `E[o, t] = P[l'_o, t]` is gathered by a one-hot `Sel` so `jax.grad` reaches `P`.
* `ctc_shift` (trigger form): three writers to the one state, `Z[o, t +1]`, `Z[1 * q + 1, t +1]`, `Z[1 * r + 2, t +1]`; the group trigger rewrites them to two scratch scatters
  and one commit (the stay writer is a commit term).
* `ctc_k` (k-axis form): one writer `Z[s + k, t +1] := W[s, k] · E[s, t] · Z[s, t]` over `k = 0, 1, 2`; the multi-axis trigger gives one scratch scatter. The state has
  `S + 2 = 9` rows (the last two are padding no source reads).
Oracles: `ctc_reference.py` (numpy alpha, brute force, `torch ctc_loss`); the Lean pins are `Eval/Plan/CtcExampleTest.lean`. -/

def ctcPr : Array Float := #[0.3314989604240915, 0.1513467673652992, 0.5897976636568125, 0.16795274738848678, 0.11271920470830459, 0.5121442915433586, 0.5465493872661796, 0.320401109026613, 0.13160164714691433, 0.7527119923042312, 0.23862655824004825, 0.08899733315712388, 0.12195165230972885, 0.5282521236080877, 0.278600689196273, 0.07933526030728197, 0.6486542370516473, 0.3988583752995175]      -- [c = 3, t = 6]
def ctcSel : Array Float := #[1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0]      -- [o = 7, c = 3]
def ctcSk : Array Float := #[0, 0, 0, 1, 0]      -- [r = 5]
def ctcFm : Array Float := #[0, 0, 0, 0, 0, 1, 1]      -- [o = 7]
def ctcX7 : Array Float := #[1, 1, 0, 0, 0, 0, 0]      -- [o = 7]
def ctcX9 : Array Float := #[1, 1, 0, 0, 0, 0, 0, 0, 0]      -- [o = 9]
def ctcW : Array Float := #[1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0]      -- [s = 7, k = 3]

def ctcShiftEnv64 : HashMap String DenseTensor :=
  env64 [("X", t64 [7] ctcX7), ("Pr", t64 [3, 6] ctcPr), ("Sel", t64 [7, 3] ctcSel), ("Sk", t64 [5] ctcSk), ("Fm", t64 [7] ctcFm)]
def ctcShiftEnv32 : NamedDenseEnv32 :=
  env32 [("X", t32 [7] ctcX7), ("Pr", t32 [3, 6] ctcPr), ("Sel", t32 [7, 3] ctcSel), ("Sk", t32 [5] ctcSk), ("Fm", t32 [7] ctcFm)]
def ctcKEnv64 : HashMap String DenseTensor :=
  env64 [("X", t64 [9] ctcX9), ("Pr", t64 [3, 6] ctcPr), ("Sel", t64 [7, 3] ctcSel), ("W", t64 [7, 3] ctcW), ("Fm", t64 [7] ctcFm)]
def ctcKEnv32 : NamedDenseEnv32 :=
  env32 [("X", t32 [9] ctcX9), ("Pr", t32 [3, 6] ctcPr), ("Sel", t32 [7, 3] ctcSel), ("W", t32 [7, 3] ctcW), ("Fm", t32 [7] ctcFm)]

def ctcShiftProg : TLProgram := tlprog!{
  iter t = 6
  axis o : ℕ = 7
  axis q : ℕ = 6
  axis r : ℕ = 5
  tensor f64 Z(o, t), X(o), E(o, t), Pr(c, t), Sel(o, c), Sk(r), Fm(o), Prob()
  Prob[] := Fm[o] · Z[o, 5] · E[o, 5]
  Z[o, 0] := X[o]
  E[o, t] := Sel[o, c] · Pr[c, t]
  Z[o, t +1] := E[o, t] · Z[o, t]
  Z[1 * q + 1, t +1] := E[q, t] · Z[q, t]
  Z[1 * r + 2, t +1] := Sk[r] · E[r, t] · Z[r, t]
}

def ctcShiftProg32 : TLProgram := tlprog!{
  iter t = 6
  axis o : ℕ = 7
  axis q : ℕ = 6
  axis r : ℕ = 5
  tensor Z(o, t), X(o), E(o, t), Pr(c, t), Sel(o, c), Sk(r), Fm(o), Prob()
  Prob[] := Fm[o] · Z[o, 5] · E[o, 5]
  Z[o, 0] := X[o]
  E[o, t] := Sel[o, c] · Pr[c, t]
  Z[o, t +1] := E[o, t] · Z[o, t]
  Z[1 * q + 1, t +1] := E[q, t] · Z[q, t]
  Z[1 * r + 2, t +1] := Sk[r] · E[r, t] · Z[r, t]
}

def ctcKProg : TLProgram := tlprog!{
  iter t = 6
  axis o : ℕ = 9
  axis s : ℕ = 7
  axis k : ℕ = 3
  tensor f64 Z(o, t), X(o), E(s, t), Pr(c, t), Sel(s, c), W(s, k), Fm(s), Prob()
  Prob[] := Fm[s] · Z[s, 5] · E[s, 5]
  Z[o, 0] := X[o]
  E[s, t] := Sel[s, c] · Pr[c, t]
  Z[s + k, t +1] := W[s, k] · E[s, t] · Z[s, t]
}

def ctcKProg32 : TLProgram := tlprog!{
  iter t = 6
  axis o : ℕ = 9
  axis s : ℕ = 7
  axis k : ℕ = 3
  tensor Z(o, t), X(o), E(s, t), Pr(c, t), Sel(s, c), W(s, k), Fm(s), Prob()
  Prob[] := Fm[s] · Z[s, 5] · E[s, 5]
  Z[o, 0] := X[o]
  E[s, t] := Sel[s, c] · Pr[c, t]
  Z[s + k, t +1] := W[s, k] · E[s, t] · Z[s, t]
}

/-! ### Batched CTC forward, sum semiring (`ctc_bshift`, `ctc_bk`)

The CTC programs of `ctc_shift` / `ctc_k` with a leading batch axis `b` over two RAGGED sequences (record section 44; the same program text and data as
`Eval/Plan/CtcExampleTest.lean`'s batched block): sequence 0 is MAIN (target `[1, 1, 2]`, six frames), sequence 1 has target `[2, 1]` (padded to the same 7 extended
positions) and five frames. The readout is gated per sequence (`Gt[b, t]` one-hot at `T_b - 1`), so the junk sixth frame of sequence 1 cannot reach the value.
Oracle: `ctc_reference.BATCH` (per-sequence alpha, brute force, batched `torch ctc_loss`). -/

def ctcBShiftProg : TLProgram := tlprog!{
  iter t = 6
  axis b : ℕ = 2
  axis o : ℕ = 7
  axis q : ℕ = 6
  axis r : ℕ = 5
  tensor f64 Z(b, o, t), X(b, o), E(b, o, t), Pr(b, c, t), Sel(b, o, c), Sk(b, r), Fm(b, o), Gt(b, t), Prob(b)
  Prob[b] := Fm[b, o] · Gt[b, t] · Z[b, o, t] · E[b, o, t]
  Z[b, o, 0] := X[b, o]
  E[b, o, t] := Sel[b, o, c] · Pr[b, c, t]
  Z[b, o, t +1] := E[b, o, t] · Z[b, o, t]
  Z[b, 1 * q + 1, t +1] := E[b, q, t] · Z[b, q, t]
  Z[b, 1 * r + 2, t +1] := Sk[b, r] · E[b, r, t] · Z[b, r, t]
}

def ctcBShiftProg32 : TLProgram := tlprog!{
  iter t = 6
  axis b : ℕ = 2
  axis o : ℕ = 7
  axis q : ℕ = 6
  axis r : ℕ = 5
  tensor Z(b, o, t), X(b, o), E(b, o, t), Pr(b, c, t), Sel(b, o, c), Sk(b, r), Fm(b, o), Gt(b, t), Prob(b)
  Prob[b] := Fm[b, o] · Gt[b, t] · Z[b, o, t] · E[b, o, t]
  Z[b, o, 0] := X[b, o]
  E[b, o, t] := Sel[b, o, c] · Pr[b, c, t]
  Z[b, o, t +1] := E[b, o, t] · Z[b, o, t]
  Z[b, 1 * q + 1, t +1] := E[b, q, t] · Z[b, q, t]
  Z[b, 1 * r + 2, t +1] := Sk[b, r] · E[b, r, t] · Z[b, r, t]
}

def ctcBKProg : TLProgram := tlprog!{
  iter t = 6
  axis b : ℕ = 2
  axis o : ℕ = 9
  axis s : ℕ = 7
  axis k : ℕ = 3
  tensor f64 Z(b, o, t), X(b, o), E(b, s, t), Pr(b, c, t), Sel(b, s, c), W(b, s, k), Fm(b, s), Gt(b, t), Prob(b)
  Prob[b] := Fm[b, s] · Gt[b, t] · Z[b, s, t] · E[b, s, t]
  Z[b, o, 0] := X[b, o]
  E[b, s, t] := Sel[b, s, c] · Pr[b, c, t]
  Z[b, s + k, t +1] := W[b, s, k] · E[b, s, t] · Z[b, s, t]
}

def ctcBKProg32 : TLProgram := tlprog!{
  iter t = 6
  axis b : ℕ = 2
  axis o : ℕ = 9
  axis s : ℕ = 7
  axis k : ℕ = 3
  tensor Z(b, o, t), X(b, o), E(b, s, t), Pr(b, c, t), Sel(b, s, c), W(b, s, k), Fm(b, s), Gt(b, t), Prob(b)
  Prob[b] := Fm[b, s] · Gt[b, t] · Z[b, s, t] · E[b, s, t]
  Z[b, o, 0] := X[b, o]
  E[b, s, t] := Sel[b, s, c] · Pr[b, c, t]
  Z[b, s + k, t +1] := W[b, s, k] · E[b, s, t] · Z[b, s, t]
}

def ctcBShiftEnv64 : HashMap String DenseTensor :=
  env64 [("Pr", t64 [2, 3, 6] #[0.3314989604240915, 0.1513467673652992, 0.5897976636568125, 0.16795274738848678, 0.11271920470830459, 0.5121442915433586, 0.5465493872661796, 0.320401109026613, 0.13160164714691433, 0.7527119923042312, 0.23862655824004825, 0.08899733315712388, 0.12195165230972885, 0.5282521236080877, 0.278600689196273, 0.07933526030728197, 0.6486542370516473, 0.3988583752995175, 0.38902479913658233, 0.5897976636568125, 0.11900052959305522, 0.3770874347306996, 0.320401109026613, 0.9503302116973794, 0.11145747105020276, 0.278600689196273, 0.6848007660422947, 0.1387227147615025, 0.5282521236080877, 0.0023556330807966807, 0.499517729813215, 0.13160164714691433, 0.19619870436465017, 0.48418985050779806, 0.1513467673652992, 0.04731415522182405]), ("Sel", t64 [2, 7, 3] #[1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]), ("Sk", t64 [2, 5] #[0, 0, 0, 1, 0, 0, 1, 0, 0, 0]), ("Fm", t64 [2, 7] #[0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0]), ("Gt", t64 [2, 6] #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]), ("X", t64 [2, 7] #[1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])]

def ctcBShiftEnv32 : NamedDenseEnv32 :=
  env32 [("Pr", t32 [2, 3, 6] #[0.3314989604240915, 0.1513467673652992, 0.5897976636568125, 0.16795274738848678, 0.11271920470830459, 0.5121442915433586, 0.5465493872661796, 0.320401109026613, 0.13160164714691433, 0.7527119923042312, 0.23862655824004825, 0.08899733315712388, 0.12195165230972885, 0.5282521236080877, 0.278600689196273, 0.07933526030728197, 0.6486542370516473, 0.3988583752995175, 0.38902479913658233, 0.5897976636568125, 0.11900052959305522, 0.3770874347306996, 0.320401109026613, 0.9503302116973794, 0.11145747105020276, 0.278600689196273, 0.6848007660422947, 0.1387227147615025, 0.5282521236080877, 0.0023556330807966807, 0.499517729813215, 0.13160164714691433, 0.19619870436465017, 0.48418985050779806, 0.1513467673652992, 0.04731415522182405]), ("Sel", t32 [2, 7, 3] #[1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]), ("Sk", t32 [2, 5] #[0, 0, 0, 1, 0, 0, 1, 0, 0, 0]), ("Fm", t32 [2, 7] #[0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0]), ("Gt", t32 [2, 6] #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]), ("X", t32 [2, 7] #[1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])]

def ctcBKEnv64 : HashMap String DenseTensor :=
  env64 [("Pr", t64 [2, 3, 6] #[0.3314989604240915, 0.1513467673652992, 0.5897976636568125, 0.16795274738848678, 0.11271920470830459, 0.5121442915433586, 0.5465493872661796, 0.320401109026613, 0.13160164714691433, 0.7527119923042312, 0.23862655824004825, 0.08899733315712388, 0.12195165230972885, 0.5282521236080877, 0.278600689196273, 0.07933526030728197, 0.6486542370516473, 0.3988583752995175, 0.38902479913658233, 0.5897976636568125, 0.11900052959305522, 0.3770874347306996, 0.320401109026613, 0.9503302116973794, 0.11145747105020276, 0.278600689196273, 0.6848007660422947, 0.1387227147615025, 0.5282521236080877, 0.0023556330807966807, 0.499517729813215, 0.13160164714691433, 0.19619870436465017, 0.48418985050779806, 0.1513467673652992, 0.04731415522182405]), ("Sel", t64 [2, 7, 3] #[1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]), ("W", t64 [2, 7, 3] #[1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0]), ("Fm", t64 [2, 7] #[0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0]), ("Gt", t64 [2, 6] #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]), ("X", t64 [2, 9] #[1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0])]

def ctcBKEnv32 : NamedDenseEnv32 :=
  env32 [("Pr", t32 [2, 3, 6] #[0.3314989604240915, 0.1513467673652992, 0.5897976636568125, 0.16795274738848678, 0.11271920470830459, 0.5121442915433586, 0.5465493872661796, 0.320401109026613, 0.13160164714691433, 0.7527119923042312, 0.23862655824004825, 0.08899733315712388, 0.12195165230972885, 0.5282521236080877, 0.278600689196273, 0.07933526030728197, 0.6486542370516473, 0.3988583752995175, 0.38902479913658233, 0.5897976636568125, 0.11900052959305522, 0.3770874347306996, 0.320401109026613, 0.9503302116973794, 0.11145747105020276, 0.278600689196273, 0.6848007660422947, 0.1387227147615025, 0.5282521236080877, 0.0023556330807966807, 0.499517729813215, 0.13160164714691433, 0.19619870436465017, 0.48418985050779806, 0.1513467673652992, 0.04731415522182405]), ("Sel", t32 [2, 7, 3] #[1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]), ("W", t32 [2, 7, 3] #[1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0]), ("Fm", t32 [2, 7] #[0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0]), ("Gt", t32 [2, 6] #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]), ("X", t32 [2, 9] #[1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0])]

def collideScanProg32 : TLProgram := tlprog!{
  iter t = 3
  axis p : ℕ = 4
  axis j : ℕ = 3
  tensor X0(o, c), We(f, c), Wc(d, j, f), Wy(c, d)
  tensor Z(o, c, t), E(p, f), R(p, f), Up(o, d), Y3(o, c)
  Z[o, c, 0] := X0[o, c]
  E[p, f]  := We[f, c] · Z[p, c, t]
  R[p, f]  := relu(E[p, f])
  Up[p + j, d] := Wc[d, j, f] · R[p, f]
  Y3[o, c] := Wy[c, d] · Up[o, d]
  Z[o, c, t +1] := Z[o, c, t] + Y3[o, c]
}

/-! ### 2-D U-Net (two levels): the 1-D U-Net with every spatial axis doubled

The same two programs on an image `X[u, v, c]` (rows `u` = 8, columns `v` = 12, channels `c` = 4): 3 x 3 causal convolutions
(a negative index bias on BOTH spatial axes: top-left zero padding, extent preserved), a 2 x 2 pool, a bottleneck 3 x 3
convolution on the 4 x 6 pooled map, a 2 x 2 upsample back, a skip, a decoder 3 x 3 convolution and a 1x1 output convolution.
* `unet2d_add`: MAX pool (`maxreduce(E1[2 * p + k, 2 * r + m, d])`, window axes `k`, `m`), TRANSPOSED-convolution upsample (the
  bijective multi-axis scatter `Up[2 * p + k, 2 * r + m, d]`), the skip as a SUM.
* `unet2d_cat`: MEAN pool (the scalar input `Hf = 1 / 4` times a window sum), nearest-neighbour upsample (a 1x1 convolution `Q`,
  then FOUR scatters `Up[2 * p + a, 2 * r + b]` into one tensor), the skip as a CONCATENATION along channels (two scatters
  into `Cat`) read by the decoder convolution.
Extents: o = 8, s = 12, p = 4, r = 6, k = m = 2, c = 4, d = 5, f = 6, g = 7, z = 10; every convolution has 3 x 3 taps (axes
`i, a`, `j, b`, `l, e`). Unlike the 1-D fixtures, axes of one tensor DO share an extent (3 x 3 taps, 2 x 2 windows): the 1-D
rule was a precaution, not a limit. -/

def u2X : Array Float := gqaGen 1.0 384      -- [u = 8, v = 12, c = 4]
def u2W1 : Array Float := gqaGen 2.0 180     -- [d = 5, i = 3, a = 3, c = 4]
def u2B1 : Array Float := convBias 1.0 5
def u2W2 : Array Float := gqaGen 3.0 270     -- [f = 6, j = 3, b = 3, d = 5]
def u2B2 : Array Float := convBias 2.0 6
def u2Wt : Array Float := gqaGen 4.0 120     -- [d = 5, k = 2, m = 2, f = 6]
def u2W3 : Array Float := gqaGen 5.0 315     -- [g = 7, l = 3, e = 3, d = 5]
def u2B3 : Array Float := convBias 3.0 7
def u2Wo : Array Float := gqaGen 6.0 28      -- [c = 4, g = 7]
def u2Bo : Array Float := convBias 4.0 4
def u2Wn : Array Float := gqaGen 7.0 30      -- [d = 5, f = 6]
def u2Bn : Array Float := convBias 5.0 5
def u2Wz : Array Float := gqaGen 8.0 630     -- [g = 7, l = 3, e = 3, z = 10]
/-- `Hf[]` = 1 / (k * m) for the 2 x 2 pool window. -/
def u2Hf : Array Float := #[0.25]
def unet2dAddEnv64 : HashMap String DenseTensor :=
  env64 [("X", t64 [8, 12, 4] u2X), ("W1", t64 [5, 3, 3, 4] u2W1), ("B1", t64 [5] u2B1),
         ("W2", t64 [6, 3, 3, 5] u2W2), ("B2", t64 [6] u2B2), ("Wt", t64 [5, 2, 2, 6] u2Wt),
         ("W3", t64 [7, 3, 3, 5] u2W3), ("B3", t64 [7] u2B3), ("Wo", t64 [4, 7] u2Wo), ("Bo", t64 [4] u2Bo)]
def unet2dAddEnv32 : NamedDenseEnv32 :=
  env32 [("X", t32 [8, 12, 4] u2X), ("W1", t32 [5, 3, 3, 4] u2W1), ("B1", t32 [5] u2B1),
         ("W2", t32 [6, 3, 3, 5] u2W2), ("B2", t32 [6] u2B2), ("Wt", t32 [5, 2, 2, 6] u2Wt),
         ("W3", t32 [7, 3, 3, 5] u2W3), ("B3", t32 [7] u2B3), ("Wo", t32 [4, 7] u2Wo), ("Bo", t32 [4] u2Bo)]
def unet2dCatEnv64 : HashMap String DenseTensor :=
  env64 [("X", t64 [8, 12, 4] u2X), ("W1", t64 [5, 3, 3, 4] u2W1), ("B1", t64 [5] u2B1), ("Hf", t64 [] u2Hf),
         ("W2", t64 [6, 3, 3, 5] u2W2), ("B2", t64 [6] u2B2), ("Wn", t64 [5, 6] u2Wn), ("Bn", t64 [5] u2Bn),
         ("W3", t64 [7, 3, 3, 10] u2Wz), ("B3", t64 [7] u2B3), ("Wo", t64 [4, 7] u2Wo), ("Bo", t64 [4] u2Bo)]
def unet2dCatEnv32 : NamedDenseEnv32 :=
  env32 [("X", t32 [8, 12, 4] u2X), ("W1", t32 [5, 3, 3, 4] u2W1), ("B1", t32 [5] u2B1), ("Hf", t32 [] u2Hf),
         ("W2", t32 [6, 3, 3, 5] u2W2), ("B2", t32 [6] u2B2), ("Wn", t32 [5, 6] u2Wn), ("Bn", t32 [5] u2Bn),
         ("W3", t32 [7, 3, 3, 10] u2Wz), ("B3", t32 [7] u2B3), ("Wo", t32 [4, 7] u2Wo), ("Bo", t32 [4] u2Bo)]

def unet2dAddProg : TLProgram := tlprog!{
  axis o : ℕ = 8
  axis s : ℕ = 12
  axis p : ℕ = 4
  axis r : ℕ = 6
  axis k : ℕ = 2
  axis m : ℕ = 2
  tensor f64 X(u, v, c), W1(d, i, a, c), B1(d), W2(f, j, b, d), B2(f), Wt(d, k, m, f), W3(g, l, e, d), B3(g), Wo(c, g), Bo(c)
  tensor f64 Y1(o, s, d), E1(o, s, d), P(p, r, d), Y2(p, r, f), E2(p, r, f), Up(o, s, d), Sk(o, s, d), Y3(o, s, g), E3(o, s, g), Out(o, s, c)
  Y1[o, s, d]  := W1[d, i, a, c] · X[o + i - 2, s + a - 2, c] + B1[d]
  E1[o, s, d]  := relu(Y1[o, s, d])
  P[p, r, d]   := maxreduce(E1[2 * p + k, 2 * r + m, d])
  Y2[p, r, f]  := W2[f, j, b, d] · P[p + j - 2, r + b - 2, d] + B2[f]
  E2[p, r, f]  := relu(Y2[p, r, f])
  Up[2 * p + k, 2 * r + m, d] := Wt[d, k, m, f] · E2[p, r, f]
  Sk[o, s, d]  := E1[o, s, d] + Up[o, s, d]
  Y3[o, s, g]  := W3[g, l, e, d] · Sk[o + l - 2, s + e - 2, d] + B3[g]
  E3[o, s, g]  := relu(Y3[o, s, g])
  Out[o, s, c] := Wo[c, g] · E3[o, s, g] + Bo[c]
}
def unet2dAddProg32 : TLProgram := tlprog!{
  axis o : ℕ = 8
  axis s : ℕ = 12
  axis p : ℕ = 4
  axis r : ℕ = 6
  axis k : ℕ = 2
  axis m : ℕ = 2
  Y1[o, s, d]  := W1[d, i, a, c] · X[o + i - 2, s + a - 2, c] + B1[d]
  E1[o, s, d]  := relu(Y1[o, s, d])
  P[p, r, d]   := maxreduce(E1[2 * p + k, 2 * r + m, d])
  Y2[p, r, f]  := W2[f, j, b, d] · P[p + j - 2, r + b - 2, d] + B2[f]
  E2[p, r, f]  := relu(Y2[p, r, f])
  Up[2 * p + k, 2 * r + m, d] := Wt[d, k, m, f] · E2[p, r, f]
  Sk[o, s, d]  := E1[o, s, d] + Up[o, s, d]
  Y3[o, s, g]  := W3[g, l, e, d] · Sk[o + l - 2, s + e - 2, d] + B3[g]
  E3[o, s, g]  := relu(Y3[o, s, g])
  Out[o, s, c] := Wo[c, g] · E3[o, s, g] + Bo[c]
}

def unet2dCatProg : TLProgram := tlprog!{
  axis o : ℕ = 8
  axis s : ℕ = 12
  axis p : ℕ = 4
  axis r : ℕ = 6
  axis k : ℕ = 2
  axis m : ℕ = 2
  axis z : ℕ = 10
  tensor f64 X(u, v, c), W1(d, i, a, c), B1(d), Hf(), W2(f, j, b, d), B2(f), Wn(d, f), Bn(d), W3(g, l, e, z), B3(g), Wo(c, g), Bo(c)
  tensor f64 Y1(o, s, d), E1(o, s, d), P(p, r, d), Y2(p, r, f), E2(p, r, f), Q(p, r, d), Up(o, s, d), Cat(o, s, z), Y3(o, s, g), E3(o, s, g), Out(o, s, c)
  Y1[o, s, d]  := W1[d, i, a, c] · X[o + i - 2, s + a - 2, c] + B1[d]
  E1[o, s, d]  := relu(Y1[o, s, d])
  P[p, r, d]   := Hf[] · E1[2 * p + k, 2 * r + m, d]
  Y2[p, r, f]  := W2[f, j, b, d] · P[p + j - 2, r + b - 2, d] + B2[f]
  E2[p, r, f]  := relu(Y2[p, r, f])
  Q[p, r, d]   := Wn[d, f] · E2[p, r, f] + Bn[d]
  Up[2 * p, 2 * r, d]         := Q[p, r, d]
  Up[2 * p, 2 * r + 1, d]     := Q[p, r, d]
  Up[2 * p + 1, 2 * r, d]     := Q[p, r, d]
  Up[2 * p + 1, 2 * r + 1, d] := Q[p, r, d]
  Cat[o, s, 1 * d]     := E1[o, s, d]
  Cat[o, s, 1 * d + 5] := Up[o, s, d]
  Y3[o, s, g]  := W3[g, l, e, z] · Cat[o + l - 2, s + e - 2, z] + B3[g]
  E3[o, s, g]  := relu(Y3[o, s, g])
  Out[o, s, c] := Wo[c, g] · E3[o, s, g] + Bo[c]
}
def unet2dCatProg32 : TLProgram := tlprog!{
  axis o : ℕ = 8
  axis s : ℕ = 12
  axis p : ℕ = 4
  axis r : ℕ = 6
  axis k : ℕ = 2
  axis m : ℕ = 2
  axis z : ℕ = 10
  tensor Up(o, s, d), Cat(o, s, z)
  Y1[o, s, d]  := W1[d, i, a, c] · X[o + i - 2, s + a - 2, c] + B1[d]
  E1[o, s, d]  := relu(Y1[o, s, d])
  P[p, r, d]   := Hf[] · E1[2 * p + k, 2 * r + m, d]
  Y2[p, r, f]  := W2[f, j, b, d] · P[p + j - 2, r + b - 2, d] + B2[f]
  E2[p, r, f]  := relu(Y2[p, r, f])
  Q[p, r, d]   := Wn[d, f] · E2[p, r, f] + Bn[d]
  Up[2 * p, 2 * r, d]         := Q[p, r, d]
  Up[2 * p, 2 * r + 1, d]     := Q[p, r, d]
  Up[2 * p + 1, 2 * r, d]     := Q[p, r, d]
  Up[2 * p + 1, 2 * r + 1, d] := Q[p, r, d]
  Cat[o, s, 1 * d]     := E1[o, s, d]
  Cat[o, s, 1 * d + 5] := Up[o, s, d]
  Y3[o, s, g]  := W3[g, l, e, z] · Cat[o + l - 2, s + e - 2, z] + B3[g]
  E3[o, s, g]  := relu(Y3[o, s, g])
  Out[o, s, c] := Wo[c, g] · E3[o, s, g] + Bo[c]
}

/-! ### 2-D U-Net INSIDE A SCAN: `unet2d_add` / `unet2d_cat` as the step of a residual scan over an image state `Z[o, s, c, t]`.
The same step as `unet1d_add_scan` / `unet1d_cat_scan` with every spatial axis doubled (3 x 3 convolutions, 2 x 2 pools): the upsample is a
SINGLE-WRITER multi-axis scatter into step-local scratch, `Up[2 * p + k, 2 * r + m, d]` (transposed conv `Wt[d, k, m, f]`; nearest
neighbour `Ones[k, m]`), and the cat variant writes the concatenation skip as split weights `W3a` / `W3b` (the `z < 5` / `z >= 5` halves of
`unet2d_cat`'s `W3`). Weights, extents and `X` are those of the feed-forward 2-D fixtures. -/
/-- The `[g = 7, l = 3, e = 3, d = 5]` half of `u2Wz` (`[g, l, e, z = 10]`) at channel offset `off`. -/
def u2WzHalf (off : Nat) : Array Float :=
  (Array.range 315).map fun n => u2Wz[(n / 5) * 10 + off + n % 5]!
def u2Ones : Array Float := #[1.0, 1.0, 1.0, 1.0]
def unet2dCatScanEnv64 : HashMap String DenseTensor :=
  env64 [("X", t64 [8, 12, 4] u2X), ("W1", t64 [5, 3, 3, 4] u2W1), ("B1", t64 [5] u2B1), ("Hf", t64 [] u2Hf),
         ("W2", t64 [6, 3, 3, 5] u2W2), ("B2", t64 [6] u2B2), ("Wn", t64 [5, 6] u2Wn), ("Bn", t64 [5] u2Bn), ("Ones", t64 [2, 2] u2Ones),
         ("W3a", t64 [7, 3, 3, 5] (u2WzHalf 0)), ("W3b", t64 [7, 3, 3, 5] (u2WzHalf 5)), ("B3", t64 [7] u2B3), ("Wo", t64 [4, 7] u2Wo), ("Bo", t64 [4] u2Bo)]
def unet2dCatScanEnv32 : NamedDenseEnv32 :=
  env32 [("X", t32 [8, 12, 4] u2X), ("W1", t32 [5, 3, 3, 4] u2W1), ("B1", t32 [5] u2B1), ("Hf", t32 [] u2Hf),
         ("W2", t32 [6, 3, 3, 5] u2W2), ("B2", t32 [6] u2B2), ("Wn", t32 [5, 6] u2Wn), ("Bn", t32 [5] u2Bn), ("Ones", t32 [2, 2] u2Ones),
         ("W3a", t32 [7, 3, 3, 5] (u2WzHalf 0)), ("W3b", t32 [7, 3, 3, 5] (u2WzHalf 5)), ("B3", t32 [7] u2B3), ("Wo", t32 [4, 7] u2Wo), ("Bo", t32 [4] u2Bo)]

def unet2dAddScanProg : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis s : ℕ = 12
  axis p : ℕ = 4
  axis r : ℕ = 6
  axis k : ℕ = 2
  axis m : ℕ = 2
  tensor f64 X(o, s, c), W1(d, i, a, c), B1(d), W2(f, j, b, d), B2(f), Wt(d, k, m, f), W3(g, l, e, d), B3(g), Wo(c, g), Bo(c)
  tensor f64 Z(o, s, c, t), Y1(o, s, d), E1(o, s, d), P(p, r, d), Y2(p, r, f), E2(p, r, f), Up(o, s, d), Sk(o, s, d), Y3(o, s, g), E3(o, s, g), Out(o, s, c)
  Z[o, s, c, 0] := X[o, s, c]
  Y1[o, s, d]  := W1[d, i, a, c] · Z[o + i - 2, s + a - 2, c, t] + B1[d]
  E1[o, s, d]  := relu(Y1[o, s, d])
  P[p, r, d]   := maxreduce(E1[2 * p + k, 2 * r + m, d])
  Y2[p, r, f]  := W2[f, j, b, d] · P[p + j - 2, r + b - 2, d] + B2[f]
  E2[p, r, f]  := relu(Y2[p, r, f])
  Up[2 * p + k, 2 * r + m, d] := Wt[d, k, m, f] · E2[p, r, f]
  Sk[o, s, d]  := E1[o, s, d] + Up[o, s, d]
  Y3[o, s, g]  := W3[g, l, e, d] · Sk[o + l - 2, s + e - 2, d] + B3[g]
  E3[o, s, g]  := relu(Y3[o, s, g])
  Out[o, s, c] := Wo[c, g] · E3[o, s, g] + Bo[c]
  Z[o, s, c, t +1] := Z[o, s, c, t] + Out[o, s, c]
}

def unet2dAddScanProg32 : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis s : ℕ = 12
  axis p : ℕ = 4
  axis r : ℕ = 6
  axis k : ℕ = 2
  axis m : ℕ = 2
  tensor X(o, s, c), W1(d, i, a, c), B1(d), W2(f, j, b, d), B2(f), Wt(d, k, m, f), W3(g, l, e, d), B3(g), Wo(c, g), Bo(c)
  tensor Z(o, s, c, t), Y1(o, s, d), E1(o, s, d), P(p, r, d), Y2(p, r, f), E2(p, r, f), Up(o, s, d), Sk(o, s, d), Y3(o, s, g), E3(o, s, g), Out(o, s, c)
  Z[o, s, c, 0] := X[o, s, c]
  Y1[o, s, d]  := W1[d, i, a, c] · Z[o + i - 2, s + a - 2, c, t] + B1[d]
  E1[o, s, d]  := relu(Y1[o, s, d])
  P[p, r, d]   := maxreduce(E1[2 * p + k, 2 * r + m, d])
  Y2[p, r, f]  := W2[f, j, b, d] · P[p + j - 2, r + b - 2, d] + B2[f]
  E2[p, r, f]  := relu(Y2[p, r, f])
  Up[2 * p + k, 2 * r + m, d] := Wt[d, k, m, f] · E2[p, r, f]
  Sk[o, s, d]  := E1[o, s, d] + Up[o, s, d]
  Y3[o, s, g]  := W3[g, l, e, d] · Sk[o + l - 2, s + e - 2, d] + B3[g]
  E3[o, s, g]  := relu(Y3[o, s, g])
  Out[o, s, c] := Wo[c, g] · E3[o, s, g] + Bo[c]
  Z[o, s, c, t +1] := Z[o, s, c, t] + Out[o, s, c]
}

def unet2dCatScanProg : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis s : ℕ = 12
  axis p : ℕ = 4
  axis r : ℕ = 6
  axis k : ℕ = 2
  axis m : ℕ = 2
  tensor f64 X(o, s, c), W1(d, i, a, c), B1(d), Hf(), W2(f, j, b, d), B2(f), Wn(d, f), Bn(d), Ones(k, m), W3a(g, l, e, d), W3b(g, l, e, d), B3(g), Wo(c, g), Bo(c)
  tensor f64 Z(o, s, c, t), Y1(o, s, d), E1(o, s, d), P(p, r, d), Y2(p, r, f), E2(p, r, f), Q(p, r, d), Up(o, s, d), Y3(o, s, g), E3(o, s, g), Out(o, s, c)
  Z[o, s, c, 0] := X[o, s, c]
  Y1[o, s, d]  := W1[d, i, a, c] · Z[o + i - 2, s + a - 2, c, t] + B1[d]
  E1[o, s, d]  := relu(Y1[o, s, d])
  P[p, r, d]   := Hf[] · E1[2 * p + k, 2 * r + m, d]
  Y2[p, r, f]  := W2[f, j, b, d] · P[p + j - 2, r + b - 2, d] + B2[f]
  E2[p, r, f]  := relu(Y2[p, r, f])
  Q[p, r, d]   := Wn[d, f] · E2[p, r, f] + Bn[d]
  Up[2 * p + k, 2 * r + m, d] := Ones[k, m] · Q[p, r, d]
  Y3[o, s, g]  := W3a[g, l, e, d] · E1[o + l - 2, s + e - 2, d] + W3b[g, l, e, d] · Up[o + l - 2, s + e - 2, d] + B3[g]
  E3[o, s, g]  := relu(Y3[o, s, g])
  Out[o, s, c] := Wo[c, g] · E3[o, s, g] + Bo[c]
  Z[o, s, c, t +1] := Z[o, s, c, t] + Out[o, s, c]
}

def unet2dCatScanProg32 : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis s : ℕ = 12
  axis p : ℕ = 4
  axis r : ℕ = 6
  axis k : ℕ = 2
  axis m : ℕ = 2
  tensor X(o, s, c), W1(d, i, a, c), B1(d), Hf(), W2(f, j, b, d), B2(f), Wn(d, f), Bn(d), Ones(k, m), W3a(g, l, e, d), W3b(g, l, e, d), B3(g), Wo(c, g), Bo(c)
  tensor Z(o, s, c, t), Y1(o, s, d), E1(o, s, d), P(p, r, d), Y2(p, r, f), E2(p, r, f), Q(p, r, d), Up(o, s, d), Y3(o, s, g), E3(o, s, g), Out(o, s, c)
  Z[o, s, c, 0] := X[o, s, c]
  Y1[o, s, d]  := W1[d, i, a, c] · Z[o + i - 2, s + a - 2, c, t] + B1[d]
  E1[o, s, d]  := relu(Y1[o, s, d])
  P[p, r, d]   := Hf[] · E1[2 * p + k, 2 * r + m, d]
  Y2[p, r, f]  := W2[f, j, b, d] · P[p + j - 2, r + b - 2, d] + B2[f]
  E2[p, r, f]  := relu(Y2[p, r, f])
  Q[p, r, d]   := Wn[d, f] · E2[p, r, f] + Bn[d]
  Up[2 * p + k, 2 * r + m, d] := Ones[k, m] · Q[p, r, d]
  Y3[o, s, g]  := W3a[g, l, e, d] · E1[o + l - 2, s + e - 2, d] + W3b[g, l, e, d] · Up[o + l - 2, s + e - 2, d] + B3[g]
  E3[o, s, g]  := relu(Y3[o, s, g])
  Out[o, s, c] := Wo[c, g] · E3[o, s, g] + Bo[c]
  Z[o, s, c, t +1] := Z[o, s, c, t] + Out[o, s, c]
}

/-! ### Recurrent networks over a TIME axis: a GRU, an LSTM and a bidirectional RNN

Every earlier transformer scan fixture scans over the LAYER axis (weights stacked over the scan axis, one
matrix-valued state). Here the scan axis indexes the INPUT SEQUENCE: `X[t, i]` is read at the scan axis, the weights
are shared across steps, the state is a vector and the update is a gated nonlinear cell. Extents (pairwise distinct):
`t` = 7 (a history of six steps; row 6 of `X` is the NaN-sentinel spare slot, never read), `i` = 3, `d` = 4, `v` = 5.
* `rnnGruProg`: a GRU, then a sequence-to-one head `Lg[v] := Wy[v, d] · H[d, 6]` (a PINNED read of the final state) and a softmax.
  There is no subtraction in a term: `1 - z` goes through the scalar input `Neg[] = -1`.
* `rnnLstmProg`: an LSTM with TWO states (`H`, `Cc`) and a readout at EVERY step after the scan (`Yt[t, v]`). The new cell
  state is an intermediate `Cn` read by both updates (a state read at `t +1` on a right-hand side is a parse error).
* `rnnBiProg`: a bidirectional tanh-RNN in ONE scan: the forward layer reads `X[t, i]`, the backward layer the REVERSED
  read `X[5 - t, i]`; the two final states feed one softmax head.
* `rnnStackProg`: a two-layer Elman RNN in ONE scan; layer 2 reads layer 1's NEW state of the SAME step through the
  per-step intermediate `N1` (`A2[d] := W2[d, e] · N1[e] + U2[d, f] · H2[f, t]`), a within-step dependency between two states. -/

/-- ONE definition per input, shared by the 64 and 32 environments. -/
def rnnX : Array Float := gqaGen 1.0 18 ++ scanNanSlice (gqaGen 0.0 3)   -- [t = 7, i = 3], row 6 NaN

def rnnGruInputs : List (String × List Nat × Array Float) :=
  [("X", [7, 3], rnnX), ("H0", [4], gqaGen 2.0 4),
   ("Wz", [4, 3], gqaGen 3.0 12), ("Uz", [4, 4], gqaGen 4.0 16), ("Bz", [4], convBias 1.0 4),
   ("Wr", [4, 3], gqaGen 5.0 12), ("Ur", [4, 4], gqaGen 6.0 16), ("Br", [4], convBias 2.0 4),
   ("Wn", [4, 3], gqaGen 7.0 12), ("Un", [4, 4], gqaGen 8.0 16), ("Bn", [4], convBias 3.0 4),
   ("Neg", [], #[-1.0]), ("Wy", [5, 4], gqaGen 9.0 20)]
def rnnGruEnv64 : HashMap String DenseTensor := env64 (rnnGruInputs.map fun (n, s, d) => (n, t64 s d))
def rnnGruEnv32 : NamedDenseEnv32 := env32 (rnnGruInputs.map fun (n, s, d) => (n, t32 s d))

def rnnGruProg : TLProgram := tlprog!{
  iter t = 7
  tensor f64 X(t, i), H0(d), Wz(d, i), Uz(d, e), Bz(d), Wr(d, i), Ur(d, e), Br(d), Wn(d, i), Un(d, e), Bn(d), Neg(), Wy(v, d)
  tensor f64 H(d, t), Lg(v), Pr(v)
  tensor f64 Az(d), Z(d), Ar(d), R(d), Uh(d), Rh(d), An(d), Nn(d), Zn(d)
  H[d, 0]    := H0[d]
  Az[d]      := Wz[d, i] · X[t, i] + Uz[d, e] · H[e, t] + Bz[d]
  Z[d]       := sigmoid(Az[d])
  Ar[d]      := Wr[d, i] · X[t, i] + Ur[d, e] · H[e, t] + Br[d]
  R[d]       := sigmoid(Ar[d])
  Uh[d]      := Un[d, e] · H[e, t]
  Rh[d]      := R[d] · Uh[d]
  An[d]      := Wn[d, i] · X[t, i] + Rh[d] + Bn[d]
  Nn[d]      := tanh(An[d])
  Zn[d]      := Neg[] · Z[d] · Nn[d]
  H[d, t +1] := Nn[d] + Zn[d] + Z[d] · H[d, t]
  Lg[v]      := Wy[v, d] · H[d, 6]
  Pr[v.]     := softmax(Lg[v])
}
def rnnGruProg32 : TLProgram := tlprog!{
  iter t = 7
  tensor H(d, t)
  H[d, 0]    := H0[d]
  Az[d]      := Wz[d, i] · X[t, i] + Uz[d, e] · H[e, t] + Bz[d]
  Z[d]       := sigmoid(Az[d])
  Ar[d]      := Wr[d, i] · X[t, i] + Ur[d, e] · H[e, t] + Br[d]
  R[d]       := sigmoid(Ar[d])
  Uh[d]      := Un[d, e] · H[e, t]
  Rh[d]      := R[d] · Uh[d]
  An[d]      := Wn[d, i] · X[t, i] + Rh[d] + Bn[d]
  Nn[d]      := tanh(An[d])
  Zn[d]      := Neg[] · Z[d] · Nn[d]
  H[d, t +1] := Nn[d] + Zn[d] + Z[d] · H[d, t]
  Lg[v]      := Wy[v, d] · H[d, 6]
  Pr[v.]     := softmax(Lg[v])
}

def rnnLstmInputs : List (String × List Nat × Array Float) :=
  [("X", [7, 3], gqaGen 11.0 18 ++ scanNanSlice (gqaGen 0.0 3)), ("H0", [4], gqaGen 12.0 4), ("C0", [4], gqaGen 13.0 4),
   ("Wi", [4, 3], gqaGen 14.0 12), ("Ui", [4, 4], gqaGen 15.0 16), ("Bi", [4], convBias 4.0 4),
   ("Wf", [4, 3], gqaGen 16.0 12), ("Uf", [4, 4], gqaGen 17.0 16), ("Bf", [4], convBias 5.0 4),
   ("Wo", [4, 3], gqaGen 18.0 12), ("Uo", [4, 4], gqaGen 19.0 16), ("Bo", [4], convBias 6.0 4),
   ("Wg", [4, 3], gqaGen 20.0 12), ("Ug", [4, 4], gqaGen 21.0 16), ("Bg", [4], convBias 7.0 4),
   ("Wy", [5, 4], gqaGen 22.0 20)]
def rnnLstmEnv64 : HashMap String DenseTensor := env64 (rnnLstmInputs.map fun (n, s, d) => (n, t64 s d))
def rnnLstmEnv32 : NamedDenseEnv32 := env32 (rnnLstmInputs.map fun (n, s, d) => (n, t32 s d))

def rnnLstmProg : TLProgram := tlprog!{
  iter t = 7
  tensor f64 X(t, i), H0(d), C0(d)
  tensor f64 Wi(d, i), Ui(d, e), Bi(d), Wf(d, i), Uf(d, e), Bf(d), Wo(d, i), Uo(d, e), Bo(d), Wg(d, i), Ug(d, e), Bg(d), Wy(v, d)
  tensor f64 H(d, t), Cc(d, t), Yt(t, v)
  tensor f64 Ai(d), Ig(d), Af(d), Fg(d), Ao(d), Og(d), Ag(d), Gg(d), Fc(d), Ic(d), Cn(d), Tc(d)
  H[d, 0]     := H0[d]
  Cc[d, 0]    := C0[d]
  Ai[d]       := Wi[d, i] · X[t, i] + Ui[d, e] · H[e, t] + Bi[d]
  Ig[d]       := sigmoid(Ai[d])
  Af[d]       := Wf[d, i] · X[t, i] + Uf[d, e] · H[e, t] + Bf[d]
  Fg[d]       := sigmoid(Af[d])
  Ao[d]       := Wo[d, i] · X[t, i] + Uo[d, e] · H[e, t] + Bo[d]
  Og[d]       := sigmoid(Ao[d])
  Ag[d]       := Wg[d, i] · X[t, i] + Ug[d, e] · H[e, t] + Bg[d]
  Gg[d]       := tanh(Ag[d])
  Fc[d]       := Fg[d] · Cc[d, t]
  Ic[d]       := Ig[d] · Gg[d]
  Cn[d]       := Fc[d] + Ic[d]
  Tc[d]       := tanh(Cn[d])
  Cc[d, t +1] := Cn[d]
  H[d, t +1]  := Og[d] · Tc[d]
  Yt[t, v]    := Wy[v, d] · H[d, t]
}
def rnnLstmProg32 : TLProgram := tlprog!{
  iter t = 7
  tensor H(d, t), Cc(d, t), Yt(t, v)
  H[d, 0]     := H0[d]
  Cc[d, 0]    := C0[d]
  Ai[d]       := Wi[d, i] · X[t, i] + Ui[d, e] · H[e, t] + Bi[d]
  Ig[d]       := sigmoid(Ai[d])
  Af[d]       := Wf[d, i] · X[t, i] + Uf[d, e] · H[e, t] + Bf[d]
  Fg[d]       := sigmoid(Af[d])
  Ao[d]       := Wo[d, i] · X[t, i] + Uo[d, e] · H[e, t] + Bo[d]
  Og[d]       := sigmoid(Ao[d])
  Ag[d]       := Wg[d, i] · X[t, i] + Ug[d, e] · H[e, t] + Bg[d]
  Gg[d]       := tanh(Ag[d])
  Fc[d]       := Fg[d] · Cc[d, t]
  Ic[d]       := Ig[d] · Gg[d]
  Cn[d]       := Fc[d] + Ic[d]
  Tc[d]       := tanh(Cn[d])
  Cc[d, t +1] := Cn[d]
  H[d, t +1]  := Og[d] · Tc[d]
  Yt[t, v]    := Wy[v, d] · H[d, t]
}

def rnnBiInputs : List (String × List Nat × Array Float) :=
  [("X", [7, 3], gqaGen 31.0 18 ++ scanNanSlice (gqaGen 0.0 3)), ("Hf0", [4], gqaGen 32.0 4), ("Hb0", [4], gqaGen 33.0 4),
   ("Wf", [4, 3], gqaGen 34.0 12), ("Uf", [4, 4], gqaGen 35.0 16),
   ("Wb", [4, 3], gqaGen 36.0 12), ("Ub", [4, 4], gqaGen 37.0 16),
   ("Wo", [5, 4], gqaGen 38.0 20), ("Wp", [5, 4], gqaGen 39.0 20)]
def rnnBiEnv64 : HashMap String DenseTensor := env64 (rnnBiInputs.map fun (n, s, d) => (n, t64 s d))
def rnnBiEnv32 : NamedDenseEnv32 := env32 (rnnBiInputs.map fun (n, s, d) => (n, t32 s d))

def rnnBiProg : TLProgram := tlprog!{
  iter t = 7
  tensor f64 X(t, i), Hf0(d), Hb0(d), Wf(d, i), Uf(d, e), Wb(d, i), Ub(d, e), Wo(v, d), Wp(v, d)
  tensor f64 Hf(d, t), Hb(d, t), Af(d), Nf(d), Ab(d), Nb(d), Lg(v), Pr(v)
  Hf[d, 0]     := Hf0[d]
  Hb[d, 0]     := Hb0[d]
  Af[d]        := Wf[d, i] · X[t, i] + Uf[d, e] · Hf[e, t]
  Nf[d]        := tanh(Af[d])
  Ab[d]        := Wb[d, i] · X[5 - t, i] + Ub[d, e] · Hb[e, t]
  Nb[d]        := tanh(Ab[d])
  Hf[d, t +1]  := Nf[d]
  Hb[d, t +1]  := Nb[d]
  Lg[v]        := Wo[v, d] · Hf[d, 6] + Wp[v, d] · Hb[d, 6]
  Pr[v.]       := softmax(Lg[v])
}
def rnnBiProg32 : TLProgram := tlprog!{
  iter t = 7
  tensor Hf(d, t), Hb(d, t)
  Hf[d, 0]     := Hf0[d]
  Hb[d, 0]     := Hb0[d]
  Af[d]        := Wf[d, i] · X[t, i] + Uf[d, e] · Hf[e, t]
  Nf[d]        := tanh(Af[d])
  Ab[d]        := Wb[d, i] · X[5 - t, i] + Ub[d, e] · Hb[e, t]
  Nb[d]        := tanh(Ab[d])
  Hf[d, t +1]  := Nf[d]
  Hb[d, t +1]  := Nb[d]
  Lg[v]        := Wo[v, d] · Hf[d, 6] + Wp[v, d] · Hb[d, 6]
  Pr[v.]       := softmax(Lg[v])
}

def rnnStackInputs : List (String × List Nat × Array Float) :=
  [("X", [7, 3], gqaGen 41.0 18 ++ scanNanSlice (gqaGen 0.0 3)), ("H10", [4], gqaGen 42.0 4), ("H20", [4], gqaGen 43.0 4),
   ("W1", [4, 3], gqaGen 44.0 12), ("U1", [4, 4], gqaGen 45.0 16),
   ("W2", [4, 4], gqaGen 46.0 16), ("U2", [4, 4], gqaGen 51.0 16)]
def rnnStackEnv64 : HashMap String DenseTensor := env64 (rnnStackInputs.map fun (n, s, d) => (n, t64 s d))
def rnnStackEnv32 : NamedDenseEnv32 := env32 (rnnStackInputs.map fun (n, s, d) => (n, t32 s d))

def rnnStackProg : TLProgram := tlprog!{
  iter t = 7
  tensor f64 X(t, i), H10(d), H20(d), W1(d, i), U1(d, e), W2(d, e), U2(d, f)
  tensor f64 H1(d, t), H2(d, t), A1(d), N1(d), A2(d), N2(d)
  H1[d, 0]     := H10[d]
  H2[d, 0]     := H20[d]
  A1[d]        := W1[d, i] · X[t, i] + U1[d, e] · H1[e, t]
  N1[d]        := tanh(A1[d])
  A2[d]        := W2[d, e] · N1[e] + U2[d, f] · H2[f, t]
  N2[d]        := tanh(A2[d])
  H1[d, t +1]  := N1[d]
  H2[d, t +1]  := N2[d]
}
def rnnStackProg32 : TLProgram := tlprog!{
  iter t = 7
  tensor H1(d, t), H2(d, t)
  H1[d, 0]     := H10[d]
  H2[d, 0]     := H20[d]
  A1[d]        := W1[d, i] · X[t, i] + U1[d, e] · H1[e, t]
  N1[d]        := tanh(A1[d])
  A2[d]        := W2[d, e] · N1[e] + U2[d, f] · H2[f, t]
  N2[d]        := tanh(A2[d])
  H1[d, t +1]  := N1[d]
  H2[d, t +1]  := N2[d]
}

/-! ### Layers × time

The explicit-time tables (`Kn`, `Vn`, `Qr`, `Ix`) are exports, including their NaN spare row.
`timeLayerProg` scans time and then layers, not a nested scan. `layerSkewProg` reads the OLD
state of the layer below, so it is a skewed network, not a stacked RNN.
All inputs below have ONE definition shared by the binary64 and binary32 environments. -/
def layersTimeNanRow (seed : Float) (rows rest : Nat) : Array Float :=
  gqaGen seed ((rows - 1) * rest) ++ scanNanSlice (gqaGen 0.0 rest)
def layersTimeX3 : Array Float := layersTimeNanRow 1.0 6 3
def layersTimeX5 : Array Float := layersTimeNanRow 1.0 6 5

def kvCacheOh : Array Float :=
  (Array.range 30).map fun n =>
    if n % 6 == 5 then (0.0 : Float) / 0.0 else if n / 6 == n % 6 then 1.0 else 0.0
def kvCacheMk : Array Float :=
  (Array.range 30).map fun n =>
    if n % 6 == 5 then (0.0 : Float) / 0.0 else if n / 6 <= n % 6 then 0.0 else -1.0e9
def kvCacheInputs : List (String × List Nat × Array Float) :=
  [("X", [6, 3], layersTimeX3), ("Wq", [4, 3], gqaGen 2.0 12),
   ("Wk", [4, 3], gqaGen 3.0 12), ("Wv", [2, 3], gqaGen 4.0 6),
   ("Kz", [5, 4], Array.replicate 20 0.0), ("Vz", [5, 2], Array.replicate 10 0.0),
   ("Y0", [2], #[0.0, 0.0]), ("Oh", [5, 6], kvCacheOh), ("Mk", [5, 6], kvCacheMk)]
def kvCacheEnv64 : HashMap String DenseTensor := env64 (kvCacheInputs.map fun (n, s, d) => (n, t64 s d))
def kvCacheEnv32 : NamedDenseEnv32 := env32 (kvCacheInputs.map fun (n, s, d) => (n, t32 s d))

def kvCacheProg : TLProgram := tlprog!{
  iter t = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), Kz(s, k), Vz(s, v), Y0(v), Oh(s, t), Mk(s, t)
  tensor f64 Kc(s, k, t), Vc(s, v, t), Yh(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Kw(s, k), Vw(s, v), Sc(s), Pa(s), Yo(v)
  Kc[s, k, 0]    := Kz[s, k]
  Vc[s, v, 0]    := Vz[s, v]
  Yh[v, 0]       := Y0[v]
  Kn[t, k]       := Wk[k, i] · X[t, i]
  Vn[t, v]       := Wv[v, i] · X[t, i]
  Qr[t, k]       := Wq[k, i] · X[t, i]
  Kw[s, k]       := Kc[s, k, t] + Oh[s, t] · Kn[t, k]
  Vw[s, v]       := Vc[s, v, t] + Oh[s, t] · Vn[t, v]
  Sc[s]          := Kw[s, k] · Qr[t, k] + Mk[s, t]
  Pa[s.]         := softmax(Sc[s])
  Yo[v]          := Pa[s] · Vw[s, v]
  Kc[s, k, t +1] := Kw[s, k]
  Vc[s, v, t +1] := Vw[s, v]
  Yh[v, t +1]    := Yo[v]
}
def kvCacheProg32 : TLProgram := tlprog!{
  iter t = 6
  tensor X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), Kz(s, k), Vz(s, v), Y0(v), Oh(s, t), Mk(s, t)
  tensor Kc(s, k, t), Vc(s, v, t), Yh(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Kw(s, k), Vw(s, v), Sc(s), Pa(s), Yo(v)
  Kc[s, k, 0]    := Kz[s, k]
  Vc[s, v, 0]    := Vz[s, v]
  Yh[v, 0]       := Y0[v]
  Kn[t, k]       := Wk[k, i] · X[t, i]
  Vn[t, v]       := Wv[v, i] · X[t, i]
  Qr[t, k]       := Wq[k, i] · X[t, i]
  Kw[s, k]       := Kc[s, k, t] + Oh[s, t] · Kn[t, k]
  Vw[s, v]       := Vc[s, v, t] + Oh[s, t] · Vn[t, v]
  Sc[s]          := Kw[s, k] · Qr[t, k] + Mk[s, t]
  Pa[s.]         := softmax(Sc[s])
  Yo[v]          := Pa[s] · Vw[s, v]
  Kc[s, k, t +1] := Kw[s, k]
  Vc[s, v, t +1] := Vw[s, v]
  Yh[v, t +1]    := Yo[v]
}

/-! ### Step-aware masks: `kv_cache` in the natural spelling, and a sliding window

`kvWhereProg` is `kvCacheProg` with the additive `Mk` table dropped: the step mask `where s ≤ t`
reads the LIVE step `t` (`maskContextRank = 1`). `kvSlideProg` narrows it to a window of 3 slots
(`s > t - 3`), so slot 0 leaves the window at step 3 and slot 1 at step 4: the window SLIDES on JAX.
It also records the per-step attention weights `Ph[s, t+1]`, so the masked slots are visible as exact
zeros. Every input is finite (no NaN spare row: a gradient through `Kn = Wk · X` would multiply a NaN
spare row by a zero cotangent). Extents `t = 6, s = 5, k = 4, i = 3, v = 2`, pairwise distinct. -/
def kvWhereOh : Array Float :=
  (Array.range 30).map fun n => if n / 6 == n % 6 then 1.0 else 0.0
def kvWhereInputs : List (String × List Nat × Array Float) :=
  [("X", [6, 3], gqaGen 1.0 18), ("Wq", [4, 3], gqaGen 2.0 12),
   ("Wk", [4, 3], gqaGen 3.0 12), ("Wv", [2, 3], gqaGen 4.0 6),
   ("Kz", [5, 4], Array.replicate 20 0.0), ("Vz", [5, 2], Array.replicate 10 0.0),
   ("Y0", [2], #[0.0, 0.0]), ("Oh", [5, 6], kvWhereOh)]
def kvWhereEnv64 : HashMap String DenseTensor := env64 (kvWhereInputs.map fun (n, s, d) => (n, t64 s d))
def kvWhereEnv32 : NamedDenseEnv32 := env32 (kvWhereInputs.map fun (n, s, d) => (n, t32 s d))
def kvSlideInputs : List (String × List Nat × Array Float) :=
  kvWhereInputs ++ [("P0", [5], Array.replicate 5 0.0)]
def kvSlideEnv64 : HashMap String DenseTensor := env64 (kvSlideInputs.map fun (n, s, d) => (n, t64 s d))
def kvSlideEnv32 : NamedDenseEnv32 := env32 (kvSlideInputs.map fun (n, s, d) => (n, t32 s d))

def kvWhereProg : TLProgram := tlprog!{
  iter t = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), Kz(s, k), Vz(s, v), Y0(v), Oh(s, t)
  tensor f64 Kc(s, k, t), Vc(s, v, t), Yh(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Kw(s, k), Vw(s, v), Pa(s), Yo(v)
  Kc[s, k, 0]    := Kz[s, k]
  Vc[s, v, 0]    := Vz[s, v]
  Yh[v, 0]       := Y0[v]
  Kn[t, k]       := Wk[k, i] · X[t, i]
  Vn[t, v]       := Wv[v, i] · X[t, i]
  Qr[t, k]       := Wq[k, i] · X[t, i]
  Kw[s, k]       := Kc[s, k, t] + Oh[s, t] · Kn[t, k]
  Vw[s, v]       := Vc[s, v, t] + Oh[s, t] · Vn[t, v]
  Pa[s.]         := softmax(where s ≤ t)(Kw[s, k] · Qr[t, k])
  Yo[v]          := Pa[s] · Vw[s, v]
  Kc[s, k, t +1] := Kw[s, k]
  Vc[s, v, t +1] := Vw[s, v]
  Yh[v, t +1]    := Yo[v]
}
def kvWhereProg32 : TLProgram := tlprog!{
  iter t = 6
  tensor X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), Kz(s, k), Vz(s, v), Y0(v), Oh(s, t)
  tensor Kc(s, k, t), Vc(s, v, t), Yh(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Kw(s, k), Vw(s, v), Pa(s), Yo(v)
  Kc[s, k, 0]    := Kz[s, k]
  Vc[s, v, 0]    := Vz[s, v]
  Yh[v, 0]       := Y0[v]
  Kn[t, k]       := Wk[k, i] · X[t, i]
  Vn[t, v]       := Wv[v, i] · X[t, i]
  Qr[t, k]       := Wq[k, i] · X[t, i]
  Kw[s, k]       := Kc[s, k, t] + Oh[s, t] · Kn[t, k]
  Vw[s, v]       := Vc[s, v, t] + Oh[s, t] · Vn[t, v]
  Pa[s.]         := softmax(where s ≤ t)(Kw[s, k] · Qr[t, k])
  Yo[v]          := Pa[s] · Vw[s, v]
  Kc[s, k, t +1] := Kw[s, k]
  Vc[s, v, t +1] := Vw[s, v]
  Yh[v, t +1]    := Yo[v]
}
def kvSlideProg : TLProgram := tlprog!{
  iter t = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), Kz(s, k), Vz(s, v), Y0(v), Oh(s, t), P0(s)
  tensor f64 Kc(s, k, t), Vc(s, v, t), Yh(v, t), Ph(s, t), Kn(t, k), Vn(t, v), Qr(t, k), Kw(s, k), Vw(s, v), Pa(s), Yo(v)
  Kc[s, k, 0]    := Kz[s, k]
  Vc[s, v, 0]    := Vz[s, v]
  Yh[v, 0]       := Y0[v]
  Ph[s, 0]       := P0[s]
  Kn[t, k]       := Wk[k, i] · X[t, i]
  Vn[t, v]       := Wv[v, i] · X[t, i]
  Qr[t, k]       := Wq[k, i] · X[t, i]
  Kw[s, k]       := Kc[s, k, t] + Oh[s, t] · Kn[t, k]
  Vw[s, v]       := Vc[s, v, t] + Oh[s, t] · Vn[t, v]
  Pa[s.]         := softmax(where s ≤ t ∧ s > t - 3)(Kw[s, k] · Qr[t, k])
  Yo[v]          := Pa[s] · Vw[s, v]
  Kc[s, k, t +1] := Kw[s, k]
  Vc[s, v, t +1] := Vw[s, v]
  Yh[v, t +1]    := Yo[v]
  Ph[s, t +1]    := Pa[s]
}
def kvSlideProg32 : TLProgram := tlprog!{
  iter t = 6
  tensor X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), Kz(s, k), Vz(s, v), Y0(v), Oh(s, t), P0(s)
  tensor Kc(s, k, t), Vc(s, v, t), Yh(v, t), Ph(s, t), Kn(t, k), Vn(t, v), Qr(t, k), Kw(s, k), Vw(s, v), Pa(s), Yo(v)
  Kc[s, k, 0]    := Kz[s, k]
  Vc[s, v, 0]    := Vz[s, v]
  Yh[v, 0]       := Y0[v]
  Ph[s, 0]       := P0[s]
  Kn[t, k]       := Wk[k, i] · X[t, i]
  Vn[t, v]       := Wv[v, i] · X[t, i]
  Qr[t, k]       := Wq[k, i] · X[t, i]
  Kw[s, k]       := Kc[s, k, t] + Oh[s, t] · Kn[t, k]
  Vw[s, v]       := Vc[s, v, t] + Oh[s, t] · Vn[t, v]
  Pa[s.]         := softmax(where s ≤ t ∧ s > t - 3)(Kw[s, k] · Qr[t, k])
  Yo[v]          := Pa[s] · Vw[s, v]
  Kc[s, k, t +1] := Kw[s, k]
  Vc[s, v, t +1] := Vw[s, v]
  Yh[v, t +1]    := Yo[v]
  Ph[s, t +1]    := Pa[s]
}

/-! ### Iverson lift: free-axis history reads on JAX (`kv_hist`, `lin_hist`, `dp_segment`)

`kv_hist` is the NATURAL history spelling (`Kh[k, t+1] := Kn[t, k]`, attend over the slots `s <= t`
through a masked softmax): the Lean guard certificate admits it, JAX needed no production change. `lin_hist`
reads the complete history under a real Iverson window `[s <= t and s > t - 3]` (linear attention; the window
cuts nonzero history, so the guard is value-visible), and `dp_segment`
is a max-plus prefix DP with a maximum segment length (`s <= t and s > t - 3`; `iter t = 7` runs 6 steps).
Guard-false contributions are EVALUATED, then replaced by the reduction identity (real `0`; max-plus `-inf`).
Every input is finite except `dp_segment`'s `-inf` entries (an absorbing row, `-inf` in `W`).

`kv_nat` and `kv_nat_win` (natural softmax KV cache with values, the latter windowed) put the value read
`Yo[v] := Pa[s] . [s <= t] . Vh[v, s]` next to the masked key read. The `[s <= t]` factor changes no finite value
(`Pa[s]` is already zero past `t`) and exists for the causality certificate: a masked softmax certifies only
the key read it feeds, so without that factor the checker refuses `stateReadNotCausal` (pinned at the Lean
level in `ScanIversonRefusalTest`). -/
def ivHistInputs : List (String × List Nat × Array Float) :=
  [("X", [6, 3], gqaGen 1.0 18), ("Wq", [4, 3], gqaGen 2.0 12), ("Wk", [4, 3], gqaGen 3.0 12),
   ("K0", [4], gqaGen 5.0 4), ("Y0", [6], Array.replicate 6 0.0)]
def ivLinInputs : List (String × List Nat × Array Float) :=
  [("X", [6, 3], gqaGen 1.0 18), ("Wq", [4, 3], gqaGen 2.0 12), ("Wk", [4, 3], gqaGen 3.0 12),
   ("Wv", [2, 3], gqaGen 4.0 6), ("K0", [4], gqaGen 5.0 4), ("V0", [2], gqaGen 6.0 2),
   ("Y0", [2], Array.replicate 2 0.0)]
def ivNinf : Float := -1.0 / 0.0
def ivDpW : Array Float :=
  #[1, 5, 2, 20, 3, 0, 2,
    0, 3, 1, 2, ivNinf, 4, 1,
    2, 0, 4, 1, 0, 2, 3,
    1, 1, 0, 6, 2, ivNinf, 5,
    0, 2, 3, 1, 4, 1, 2]
def ivDpInputs : List (String × List Nat × Array Float) :=
  [("D0", [3], #[0.0, ivNinf, -2.0]), ("W", [5, 7], ivDpW)]
def ivHistEnv64 : HashMap String DenseTensor := env64 (ivHistInputs.map fun (n, s, d) => (n, t64 s d))
def ivHistEnv32 : NamedDenseEnv32 := env32 (ivHistInputs.map fun (n, s, d) => (n, t32 s d))
def ivLinEnv64 : HashMap String DenseTensor := env64 (ivLinInputs.map fun (n, s, d) => (n, t64 s d))
def ivLinEnv32 : NamedDenseEnv32 := env32 (ivLinInputs.map fun (n, s, d) => (n, t32 s d))
/-- `kv_nrm` / `kv_l2` inputs: `ivLinInputs` with every entry replaced by 1.5 times its absolute value, so every
live score `Kh . Qr` is positive and the live sum `normalize` divides by stays well away from 0 (min 3.05 over the
steps; the signed stock inputs reach 0.115, which would amplify rounding). The factor 1.5 separates `normalize`
from `softmax` (at factor 1 the scores are so small that softmax is nearly normalize: scaled gap 0.005). -/
def kvPosInputs : List (String × List Nat × Array Float) :=
  ivLinInputs.map fun (n, s, d) => (n, s, d.map fun x => 1.5 * Float.abs x)
def kvPosEnv64 : HashMap String DenseTensor := env64 (kvPosInputs.map fun (n, s, d) => (n, t64 s d))
def kvPosEnv32 : NamedDenseEnv32 := env32 (kvPosInputs.map fun (n, s, d) => (n, t32 s d))
/-- `kv_nat_zero` inputs: `ivLinInputs` with `X` cut to its first token (`[1, 3]`). -/
def ivZeroInputs : List (String × List Nat × Array Float) :=
  ivLinInputs.map fun (n, s, d) => if n == "X" then (n, [1, 3], gqaGen 1.0 3) else (n, s, d)
def ivZeroEnv64 : HashMap String DenseTensor := env64 (ivZeroInputs.map fun (n, s, d) => (n, t64 s d))
def ivZeroEnv32 : NamedDenseEnv32 := env32 (ivZeroInputs.map fun (n, s, d) => (n, t32 s d))
/-- `dp_realhist` inputs: all of `H0` and `W` negative and pairwise distinct (`W[j, t]` is entry `m = 6 j + t`,
scrambled by `7 m mod 19`, a bijection, so no two weights tie); `D0` is finite and unread by the max. -/
def ivRealInputs : List (String × List Nat × Array Float) :=
  [("H0", [3], #[-3.0, -1.5, -2.25]), ("D0", [3], #[0.5, -0.25, 1.0]),
   ("W", [3, 6], (List.range 18).toArray.map fun m => -(0.5 + 0.37 * Float.ofNat ((7 * m) % 19)))]
def ivRealEnv64 : HashMap String DenseTensor := env64 (ivRealInputs.map fun (n, s, d) => (n, t64 s d))
def ivRealEnv32 : NamedDenseEnv32 := env32 (ivRealInputs.map fun (n, s, d) => (n, t32 s d))
def ivDpEnv64 : HashMap String DenseTensor := env64 (ivDpInputs.map fun (n, s, d) => (n, t64 s d))
def ivDpEnv32 : NamedDenseEnv32 := env32 (ivDpInputs.map fun (n, s, d) => (n, t32 s d))
def ivPinf : Float := 1.0 / 0.0
/-- `dp_min_segment` inputs: the exact NEGATION of `ivDpInputs` (`D0 = [0, +inf, 2]`, `W` negated entrywise, the two `-inf`
entries of `W` become `+inf`), so the min-plus DP wins on the same cells as the max-plus `dp_segment` and its `D` is the
negation of that fixture's. -/
def ivDpMinInputs : List (String × List Nat × Array Float) :=
  [("D0", [3], #[0.0, ivPinf, 2.0]), ("W", [5, 7], ivDpW.map fun x => 0.0 - x)]
def ivDpMinEnv64 : HashMap String DenseTensor := env64 (ivDpMinInputs.map fun (n, s, d) => (n, t64 s d))
def ivDpMinEnv32 : NamedDenseEnv32 := env32 (ivDpMinInputs.map fun (n, s, d) => (n, t32 s d))
/-- `dp_min_realhist` / `dp_min_empty` inputs: the entrywise negation of `ivRealInputs`, so `H0`, `W` are all positive and
pairwise distinct. The unwritten real `0` of a real-written history (or a slot 0 flipped to real) is then BELOW every written
value and would win every min. -/
def ivRealMinInputs : List (String × List Nat × Array Float) :=
  ivRealInputs.map fun (n, s, d) => (n, s, d.map fun x => 0.0 - x)
def ivRealMinEnv64 : HashMap String DenseTensor := env64 (ivRealMinInputs.map fun (n, s, d) => (n, t64 s d))
def ivRealMinEnv32 : NamedDenseEnv32 := env32 (ivRealMinInputs.map fun (n, s, d) => (n, t32 s d))

def kvHistProg : TLProgram := tlprog!{
  iter t = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), K0(k), Y0(s)
  tensor f64 Kh(k, t), Yh(s, t), Kn(t, k), Qr(t, k), Pa(s)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Yh[s, 0]    := Y0[s]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yh[s, t +1] := Pa[s]
}
def kvHistProg32 : TLProgram := tlprog!{
  iter t = 6
  tensor X(t, i), Wq(k, i), Wk(k, i), K0(k), Y0(s)
  tensor Kh(k, t), Yh(s, t), Kn(t, k), Qr(t, k), Pa(s)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Yh[s, 0]    := Y0[s]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yh[s, t +1] := Pa[s]
}
def linHistProg : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Y[v, t +1]  := Kh[k, s] · Qr[t, k] · [s ≤ t ∧ s > t - 3] · Vh[v, s]
}
def linHistProg32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Y[v, t +1]  := Kh[k, s] · Qr[t, k] · [s ≤ t ∧ s > t - 3] · Vh[v, s]
}
/-- `kv_nat`: the natural softmax KV cache with values. The value read `Pa[s] · Vh[v, s]` carries no guard of
its own: the `[s ≤ t]` factor the causality certificate needs there changes no finite value (`Pa` is 0 off the mask),
so `propagateStepMasks` appends the producer's mask. `kv_nat_win` windows both the mask and the guard to 3 slots
and keeps the guard WRITTEN (a user-written guard is left untouched; the same program without it is pinned in
`ScanIversonRefusalTest`). -/
def kvNatProg : TLProgram := tlprog!{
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
def kvNatProg32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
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
/-- `kv_nat_inl`: `kv_nat` with the key/value projections inlined into the history recurrences
(`Kh[k, t +1] := Wk[k, i] · X[t, i]`, no `Kn` / `Vn` statements): 9 statements instead of 11. The projection is now a
contraction over `i` INSIDE the scan step instead of a producer feeding the scan, and `Kn` / `Vn` are not exported.
Values are bit-identical to `kv_nat` (probed 2026-11-30); the guard on the value read is still supplied by
`propagateStepMasks`. -/
def kvNatInlProg : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Wk[k, i] · X[t, i]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Wv[v, i] · X[t, i]
  Y[v, 0]     := Y0[v]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvNatInlProg32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor Kh(k, t), Vh(v, t), Y(v, t), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Wk[k, i] · X[t, i]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Wv[v, i] · X[t, i]
  Y[v, 0]     := Y0[v]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
/-- `kv_nat_empty`: `kv_nat_inl` with the slot-0 base statements replaced by the explicit empty-base marker
(`Kh[k, 0] := ∅`, `Vh[v, 0] := ∅`) and the `K0` / `V0` inputs dropped, so slot 0 of the key / value history is the
state's `0_K` (zeros), a sink slot that scores 0, holds the value 0 and still takes softmax weight (`s ≤ t` includes
slot 0). Run on `ivLinEnv64`, which still carries the unused `K0` / `V0` (only the required inputs are exported). -/
def kvNatEmptyProg : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := ∅
  Kh[k, t +1] := Wk[k, i] · X[t, i]
  Vh[v, 0]    := ∅
  Vh[v, t +1] := Wv[v, i] · X[t, i]
  Y[v, 0]     := Y0[v]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvNatEmptyProg32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), Y0(v)
  tensor Kh(k, t), Vh(v, t), Y(v, t), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := ∅
  Kh[k, t +1] := Wk[k, i] · X[t, i]
  Vh[v, 0]    := ∅
  Vh[v, t +1] := Wv[v, i] · X[t, i]
  Y[v, 0]     := Y0[v]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
/-! ### Inlined-projection variants of the KV-cache family (`kv_nat_inl` and its siblings)

Each program below is the corresponding `kv_*` program with the `Kn` / `Vn` statements removed and their right-hand
sides written into the `Kh` / `Vh` recurrences (generated from the source text, not retyped): `kv_nat_inl_win`
(window `s ≤ t ∧ s > t - 3`, short value read: `propagateStepMasks` appends the whole window), `kv_mh_inl`
(two heads), `kv_nrm_inl` / `kv_l2_inl` (`normalize` / `l2normalize` producers on `kvPosEnv`). `kv_nat_qinl` is
`kv_nat_inl` with `Qr` also inlined into the softmax argument (`Kh[k, s] · Wq[k, i] · X[t, i]`). -/
def kvNatInlWinProg : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Wk[k, i] · X[t, i]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Wv[v, i] · X[t, i]
  Y[v, 0]     := Y0[v]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t ∧ s > t - 3)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvMhInlProg : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(h, k, i), Wk(h, k, i), Wv(h, v, i), K0(h, k), V0(h, v), Y0(h, v)
  tensor f64 Kh(h, k, t), Vh(h, v, t), Y(h, v, t), Qr(t, h, k), Pa(h, s), Yo(h, v)
  Kh[h, k, 0]    := K0[h, k]
  Kh[h, k, t +1] := Wk[h, k, i] · X[t, i]
  Vh[h, v, 0]    := V0[h, v]
  Vh[h, v, t +1] := Wv[h, v, i] · X[t, i]
  Y[h, v, 0]     := Y0[h, v]
  Qr[t, h, k]    := Wq[h, k, i] · X[t, i]
  Pa[h, s.]      := softmax(where s ≤ t)(Kh[h, k, s] · Qr[t, h, k])
  Yo[h, v]       := Pa[h, s] · Vh[h, v, s]
  Y[h, v, t +1]  := Yo[h, v]
}
def kvNrmInlProg : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Wk[k, i] · X[t, i]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Wv[v, i] · X[t, i]
  Y[v, 0]     := Y0[v]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := normalize(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvL2InlProg : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Wk[k, i] · X[t, i]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Wv[v, i] · X[t, i]
  Y[v, 0]     := Y0[v]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := l2normalize(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvNatQInlProg : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Wk[k, i] · X[t, i]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Wv[v, i] · X[t, i]
  Y[v, 0]     := Y0[v]
  Pa[s.]      := softmax(where s ≤ t)(Kh[k, s] · Wq[k, i] · X[t, i])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvNatInlWinProg32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor Kh(k, t), Vh(v, t), Y(v, t), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Wk[k, i] · X[t, i]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Wv[v, i] · X[t, i]
  Y[v, 0]     := Y0[v]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t ∧ s > t - 3)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvMhInlProg32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor X(t, i), Wq(h, k, i), Wk(h, k, i), Wv(h, v, i), K0(h, k), V0(h, v), Y0(h, v)
  tensor Kh(h, k, t), Vh(h, v, t), Y(h, v, t), Qr(t, h, k), Pa(h, s), Yo(h, v)
  Kh[h, k, 0]    := K0[h, k]
  Kh[h, k, t +1] := Wk[h, k, i] · X[t, i]
  Vh[h, v, 0]    := V0[h, v]
  Vh[h, v, t +1] := Wv[h, v, i] · X[t, i]
  Y[h, v, 0]     := Y0[h, v]
  Qr[t, h, k]    := Wq[h, k, i] · X[t, i]
  Pa[h, s.]      := softmax(where s ≤ t)(Kh[h, k, s] · Qr[t, h, k])
  Yo[h, v]       := Pa[h, s] · Vh[h, v, s]
  Y[h, v, t +1]  := Yo[h, v]
}
def kvNrmInlProg32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor Kh(k, t), Vh(v, t), Y(v, t), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Wk[k, i] · X[t, i]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Wv[v, i] · X[t, i]
  Y[v, 0]     := Y0[v]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := normalize(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvL2InlProg32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor Kh(k, t), Vh(v, t), Y(v, t), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Wk[k, i] · X[t, i]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Wv[v, i] · X[t, i]
  Y[v, 0]     := Y0[v]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := l2normalize(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvNatQInlProg32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor Kh(k, t), Vh(v, t), Y(v, t), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Wk[k, i] · X[t, i]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Wv[v, i] · X[t, i]
  Y[v, 0]     := Y0[v]
  Pa[s.]      := softmax(where s ≤ t)(Kh[k, s] · Wq[k, i] · X[t, i])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
/-- `kv_nrm` / `kv_l2`: `kv_nat` with `normalize` / `l2normalize` as the masked producer, same SHORT spelling
(no written value guard). Masked entries of both are exactly 0 in the reference semantics, so
`propagateStepMasks` supplies the guard exactly as for softmax. -/
def kvNrmProg : TLProgram := tlprog!{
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
  Pa[s.]      := normalize(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvNrmProg32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := normalize(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvL2Prog : TLProgram := tlprog!{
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
  Pa[s.]      := l2normalize(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvL2Prog32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := l2normalize(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
/-- `kv_nrm_win` / `kv_l2_win`: `kv_nrm` / `kv_l2` with the 3-slot window of `kv_nat_win` as the producer mask.
With a pure causal mask the masked slots are unwritten (exactly 0) history cells, so ignoring the mask is
value-identical; the window masks WRITTEN, nonzero slots. JAX applies a step mask both to the preactivation and to
the row function, and either alone gives these values: the fixtures detect a runtime that applies it to neither.
Value read stays SHORT: `propagateStepMasks` appends the whole windowed mask. -/
def kvNrmWinProg : TLProgram := tlprog!{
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
  Pa[s.]      := normalize(where s ≤ t ∧ s > t - 3)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvNrmWinProg32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := normalize(where s ≤ t ∧ s > t - 3)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvL2WinProg : TLProgram := tlprog!{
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
  Pa[s.]      := l2normalize(where s ≤ t ∧ s > t - 3)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvL2WinProg32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := l2normalize(where s ≤ t ∧ s > t - 3)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvNatWinProg : TLProgram := tlprog!{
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
  Pa[s.]      := softmax(where s ≤ t ∧ s > t - 3)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · [s ≤ t ∧ s > t - 3] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvNatWinProg32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t ∧ s > t - 3)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · [s ≤ t ∧ s > t - 3] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
/-- `kv_mh`: the natural softmax KV cache with HEADS (`h = 2`). The step mask `s ≤ t` is independent of the
head, but the masked shape of the key read is `[h, s]` (rank 2), so the emitted step-mask row has `h * s`
entries: the first fixture whose mask table is read at masked-shape rank 2. `kv_mh_dep` makes the mask
head-dependent (head 0 attends every causal slot, head 1 only the last two): a row read in the wrong layout
(`[s, h]` instead of `[h, s]`) then changes the values, not only the zero pattern. `kv_mh` omits the value guard
(`propagateStepMasks` supplies it, see `kv_nat`); `kv_mh_dep` keeps `[s ≤ t]` WRITTEN. -/
def kvMhProg : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(h, k, i), Wk(h, k, i), Wv(h, v, i), K0(h, k), V0(h, v), Y0(h, v)
  tensor f64 Kh(h, k, t), Vh(h, v, t), Y(h, v, t), Kn(t, h, k), Vn(t, h, v), Qr(t, h, k), Pa(h, s), Yo(h, v)
  Kh[h, k, 0]    := K0[h, k]
  Kh[h, k, t +1] := Kn[t, h, k]
  Vh[h, v, 0]    := V0[h, v]
  Vh[h, v, t +1] := Vn[t, h, v]
  Y[h, v, 0]     := Y0[h, v]
  Kn[t, h, k]    := Wk[h, k, i] · X[t, i]
  Vn[t, h, v]    := Wv[h, v, i] · X[t, i]
  Qr[t, h, k]    := Wq[h, k, i] · X[t, i]
  Pa[h, s.]      := softmax(where s ≤ t)(Kh[h, k, s] · Qr[t, h, k])
  Yo[h, v]       := Pa[h, s] · Vh[h, v, s]
  Y[h, v, t +1]  := Yo[h, v]
}
def kvMhProg32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor X(t, i), Wq(h, k, i), Wk(h, k, i), Wv(h, v, i), K0(h, k), V0(h, v), Y0(h, v)
  tensor Kh(h, k, t), Vh(h, v, t), Y(h, v, t), Kn(t, h, k), Vn(t, h, v), Qr(t, h, k), Pa(h, s), Yo(h, v)
  Kh[h, k, 0]    := K0[h, k]
  Kh[h, k, t +1] := Kn[t, h, k]
  Vh[h, v, 0]    := V0[h, v]
  Vh[h, v, t +1] := Vn[t, h, v]
  Y[h, v, 0]     := Y0[h, v]
  Kn[t, h, k]    := Wk[h, k, i] · X[t, i]
  Vn[t, h, v]    := Wv[h, v, i] · X[t, i]
  Qr[t, h, k]    := Wq[h, k, i] · X[t, i]
  Pa[h, s.]      := softmax(where s ≤ t)(Kh[h, k, s] · Qr[t, h, k])
  Yo[h, v]       := Pa[h, s] · Vh[h, v, s]
  Y[h, v, t +1]  := Yo[h, v]
}
def kvMhDepProg : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(h, k, i), Wk(h, k, i), Wv(h, v, i), K0(h, k), V0(h, v), Y0(h, v)
  tensor f64 Kh(h, k, t), Vh(h, v, t), Y(h, v, t), Kn(t, h, k), Vn(t, h, v), Qr(t, h, k), Pa(h, s), Yo(h, v)
  Kh[h, k, 0]    := K0[h, k]
  Kh[h, k, t +1] := Kn[t, h, k]
  Vh[h, v, 0]    := V0[h, v]
  Vh[h, v, t +1] := Vn[t, h, v]
  Y[h, v, 0]     := Y0[h, v]
  Kn[t, h, k]    := Wk[h, k, i] · X[t, i]
  Vn[t, h, v]    := Wv[h, v, i] · X[t, i]
  Qr[t, h, k]    := Wq[h, k, i] · X[t, i]
  Pa[h, s.]      := softmax(where s ≤ t ∧ (h = 0 ∨ t - s < 2))(Kh[h, k, s] · Qr[t, h, k])
  Yo[h, v]       := Pa[h, s] · [s ≤ t] · Vh[h, v, s]
  Y[h, v, t +1]  := Yo[h, v]
}
def kvMhDepProg32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor X(t, i), Wq(h, k, i), Wk(h, k, i), Wv(h, v, i), K0(h, k), V0(h, v), Y0(h, v)
  tensor Kh(h, k, t), Vh(h, v, t), Y(h, v, t), Kn(t, h, k), Vn(t, h, v), Qr(t, h, k), Pa(h, s), Yo(h, v)
  Kh[h, k, 0]    := K0[h, k]
  Kh[h, k, t +1] := Kn[t, h, k]
  Vh[h, v, 0]    := V0[h, v]
  Vh[h, v, t +1] := Vn[t, h, v]
  Y[h, v, 0]     := Y0[h, v]
  Kn[t, h, k]    := Wk[h, k, i] · X[t, i]
  Vn[t, h, v]    := Wv[h, v, i] · X[t, i]
  Qr[t, h, k]    := Wq[h, k, i] · X[t, i]
  Pa[h, s.]      := softmax(where s ≤ t ∧ (h = 0 ∨ t - s < 2))(Kh[h, k, s] · Qr[t, h, k])
  Yo[h, v]       := Pa[h, s] · [s ≤ t] · Vh[h, v, s]
  Y[h, v, t +1]  := Yo[h, v]
}
/-- Inputs of `kv_mh` / `kv_mh_dep`: two heads, `k = 4`, `v = 3`, `i = 3`. -/
def mhInputs : List (String × List Nat × Array Float) :=
  [("X", [6, 3], gqaGen 1.0 18), ("Wq", [2, 4, 3], gqaGen 2.0 24), ("Wk", [2, 4, 3], gqaGen 3.0 24),
   ("Wv", [2, 3, 3], gqaGen 4.0 18), ("K0", [2, 4], gqaGen 5.0 8), ("V0", [2, 3], gqaGen 6.0 6),
   ("Y0", [2, 3], Array.replicate 6 0.0)]
def mhEnv64 : HashMap String DenseTensor := env64 (mhInputs.map fun (n, s, d) => (n, t64 s d))
def mhEnv32 : NamedDenseEnv32 := env32 (mhInputs.map fun (n, s, d) => (n, t32 s d))
/-- `kv_nat_zero`: `kv_nat` at one token (`iter t = 1`, `axis s = 1`): the scan has ZERO steps, so the runtime
returns the base overlay (`Y = Y0`, `Kh = K0`, `Vh = V0`). The step-only relu supplies a genuine
pointwise record for zero-step metadata validation without changing any output. -/
def kvNatZeroProg : TLProgram := tlprog!{
  iter t = 1
  axis s : ℕ = 1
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
  Y[v, t +1]  := relu(Yo[v])
}
def kvNatZeroProg32 : TLProgram := tlprog!{
  iter t = 1
  axis s : ℕ = 1
  tensor X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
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
  Y[v, t +1]  := relu(Yo[v])
}
/-- `dp_realhist`: a MAX-PLUS reader of a REAL-written history (the numeric twin of the Lean accept pin
`maxOverReal`). `H` is written in the real algebra, so its unwritten cells hold real `0`; the `[s ≤ t]` guard
selects `-inf` there under `maxreduce`. Every input in `H0` and `W` is negative and distinct, so an ignored guard would
pick up the unwritten `0` above every written value. -/
def dpRealProg : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 H0(j), W(j, t), D0(j), H(j, t), D(j, t)
  H[j, 0]    := H0[j]
  H[j, t +1] := W[j, t]
  D[j, 0]    := D0[j]
  D[j, t +1] := maxreduce(H[j, s] · [s ≤ t])
}
def dpRealProg32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor H0(j), W(j, t), D0(j), H(j, t), D(j, t)
  H[j, 0]    := H0[j]
  H[j, t +1] := W[j, t]
  D[j, 0]    := D0[j]
  D[j, t +1] := maxreduce(H[j, s] · [s ≤ t])
}
def dpSegmentProg: TLProgram := tlprog!{
  iter t = 7
  axis s : ℕ = 5
  tensor f64 D0(j), W(s, t), D(j, t)
  D[j, 0]    := D0[j]
  D[j, t +1] := maxreduce(D[j, s] · W[s, t] · [s ≤ t ∧ s > t - 3])
}
def dpSegmentProg32 : TLProgram := tlprog!{
  iter t = 7
  axis s : ℕ = 5
  tensor D0(j), W(s, t), D(j, t)
  D[j, 0]    := D0[j]
  D[j, t +1] := maxreduce(D[j, s] · W[s, t] · [s ≤ t ∧ s > t - 3])
}
/-- `dp_empty`: a max-plus history whose slot-0 base is the explicit empty marker (`H[j, 0] := ∅`, meaning `-inf`), read by a
max-plus guarded max (`D[j, t+1] = max over s ≤ t of H[j, s]`). The `maxreduce` annotation on the neutral recurrence
`H[j, t +1] := maxreduce(W[j, t])` decides the state's sort (the marker abstains from the vote). Every `W` entry is
negative, so slot 0 is value-visible at EVERY step: the correct `-inf` loses to every written entry (and is the whole
answer at `t = 0`, `D[j, 1] = -inf`), while a state silently flipped to real (slot 0 = `0`) would win every max. Run on
`ivRealEnv64` (carries an unused `H0`; only the required `D0` and `W` are exported). -/
def dpEmptyProg : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 W(j, t), D0(j), H(j, t), D(j, t)
  H[j, 0]    := ∅
  H[j, t +1] := maxreduce(W[j, t])
  D[j, 0]    := D0[j]
  D[j, t +1] := maxreduce(H[j, s] · [s ≤ t])
}
def dpEmptyProg32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor W(j, t), D0(j), H(j, t), D(j, t)
  H[j, 0]    := ∅
  H[j, t +1] := maxreduce(W[j, t])
  D[j, 0]    := D0[j]
  D[j, t +1] := maxreduce(H[j, s] · [s ≤ t])
}
/-- `dp_min_segment`: `dp_segment` with `minreduce` in place of `maxreduce` (the history recurrence AND the reader are the
one statement `D[j, t +1] := minreduce(D[j, s] · W[s, t] · [s ≤ t ∧ s > t - 3])`); run on `ivDpMinEnv64`, the negation of
`ivDpEnv64`, so the same cells win and the absorbing row is `+inf`. The three `dpMin*` programs are deliberate clones of their
max-plus donors: `tlprog!` is macro-parsed literal syntax and cannot be parametrised by direction. -/
def dpMinSegmentProg : TLProgram := tlprog!{
  iter t = 7
  axis s : ℕ = 5
  tensor f64 D0(j), W(s, t), D(j, t)
  D[j, 0]    := D0[j]
  D[j, t +1] := minreduce(D[j, s] · W[s, t] · [s ≤ t ∧ s > t - 3])
}
def dpMinSegmentProg32 : TLProgram := tlprog!{
  iter t = 7
  axis s : ℕ = 5
  tensor D0(j), W(s, t), D(j, t)
  D[j, 0]    := D0[j]
  D[j, t +1] := minreduce(D[j, s] · W[s, t] · [s ≤ t ∧ s > t - 3])
}
/-- `dp_min_realhist`: a MIN-PLUS reader of a REAL-written history (`dp_realhist` with `minreduce` for `maxreduce`); the
history stays real (plain sum copy), so its unwritten cells hold real `0`; the `[s ≤ t]` guard selects `+inf` under
`minreduce`. Run on `ivRealMinEnv64` (all `H0` / `W` positive), so an ignored guard would pick up the unwritten `0` below
every written value. -/
def dpMinRealProg : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 H0(j), W(j, t), D0(j), H(j, t), D(j, t)
  H[j, 0]    := H0[j]
  H[j, t +1] := W[j, t]
  D[j, 0]    := D0[j]
  D[j, t +1] := minreduce(H[j, s] · [s ≤ t])
}
def dpMinRealProg32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor H0(j), W(j, t), D0(j), H(j, t), D(j, t)
  H[j, 0]    := H0[j]
  H[j, t +1] := W[j, t]
  D[j, 0]    := D0[j]
  D[j, t +1] := minreduce(H[j, s] · [s ≤ t])
}
/-- `dp_min_empty`: `dp_empty` through min-plus. The base is the explicit empty marker (`H[j, 0] := ∅`, meaning `+inf`) and
the `minreduce` annotation on `H[j, t +1] := minreduce(W[j, t])` decides the state's sort (the marker abstains from the
vote), so the emitter must render `pos_inf`. Every `W` entry is positive, so slot 0 is value-visible at EVERY step: the
correct `+inf` loses to every written entry (and is the whole answer at `t = 0`, `D[j, 1] = +inf`), while a state silently
flipped to real (slot 0 = `0`) would win every min. Run on `ivRealMinEnv64` (carries an unused `H0`). -/
def dpMinEmptyProg : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 W(j, t), D0(j), H(j, t), D(j, t)
  H[j, 0]    := ∅
  H[j, t +1] := minreduce(W[j, t])
  D[j, 0]    := D0[j]
  D[j, t +1] := minreduce(H[j, s] · [s ≤ t])
}
def dpMinEmptyProg32 : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor W(j, t), D0(j), H(j, t), D(j, t)
  H[j, 0]    := ∅
  H[j, t +1] := minreduce(W[j, t])
  D[j, 0]    := D0[j]
  D[j, t +1] := minreduce(H[j, s] · [s ≤ t])
}

def timeLayerInputs : List (String × List Nat × Array Float) :=
  [("X", [6, 5], layersTimeX5), ("H0", [4], gqaGen 13.0 4), ("Wx", [4, 5], gqaGen 14.0 20),
   ("U", [4, 4], gqaGen 15.0 16), ("Wl", [3, 4, 4], layersTimeNanRow 16.0 3 16)]
def timeLayerEnv64 : HashMap String DenseTensor := env64 (timeLayerInputs.map fun (n, s, d) => (n, t64 s d))
def timeLayerEnv32 : NamedDenseEnv32 := env32 (timeLayerInputs.map fun (n, s, d) => (n, t32 s d))

def timeLayerProg : TLProgram := tlprog!{
  iter t = 6, l = 3
  tensor f64 X(t, i), H0(d), Wx(d, i), U(d, e), Wl(l, d, e)
  tensor f64 Hs(d, t), Zz(t, d, l), Ah(d), Nh(d)
  Hs[d, 0]       := H0[d]
  Ah[d]          := Wx[d, i] · X[t, i] + U[d, e] · Hs[e, t]
  Nh[d]          := tanh(Ah[d])
  Hs[d, t +1]    := Nh[d]
  Zz[t, d, 0]    := Hs[d, t]
  Zz[t, d, l +1] := tanh(Wl[l, d, e] · Zz[t, e, l])
}
def timeLayerProg32 : TLProgram := tlprog!{
  iter t = 6, l = 3
  tensor X(t, i), H0(d), Wx(d, i), U(d, e), Wl(l, d, e)
  tensor Hs(d, t), Zz(t, d, l), Ah(d), Nh(d)
  Hs[d, 0]       := H0[d]
  Ah[d]          := Wx[d, i] · X[t, i] + U[d, e] · Hs[e, t]
  Nh[d]          := tanh(Ah[d])
  Hs[d, t +1]    := Nh[d]
  Zz[t, d, 0]    := Hs[d, t]
  Zz[t, d, l +1] := tanh(Wl[l, d, e] · Zz[t, e, l])
}

def rnnSkewInputs : List (String × List Nat × Array Float) :=
  [("X", [6, 3], layersTimeX3), ("H10", [4], gqaGen 7.0 4), ("H20", [4], gqaGen 8.0 4),
   ("W1", [4, 3], gqaGen 9.0 12), ("U1", [4, 4], gqaGen 10.0 16),
   ("W2", [4, 4], gqaGen 11.0 16), ("U2", [4, 4], gqaGen 12.0 16)]
def rnnSkewEnv64 : HashMap String DenseTensor := env64 (rnnSkewInputs.map fun (n, s, d) => (n, t64 s d))
def rnnSkewEnv32 : NamedDenseEnv32 := env32 (rnnSkewInputs.map fun (n, s, d) => (n, t32 s d))

def rnnSkewProg : TLProgram := tlprog!{
  iter t = 6
  tensor f64 X(t, i), H10(d), H20(d), W1(d, i), U1(d, e), W2(d, e), U2(d, f)
  tensor f64 H1(d, t), H2(d, t), A1(d), N1(d), A2(d), N2(d)
  H1[d, 0]       := H10[d]
  H2[d, 0]       := H20[d]
  A1[d]          := W1[d, i] · X[t, i] + U1[d, e] · H1[e, t]
  N1[d]          := tanh(A1[d])
  H1[d, t +1]    := N1[d]
  A2[d]          := W2[d, e] · H1[e, t] + U2[d, f] · H2[f, t]
  N2[d]          := tanh(A2[d])
  H2[d, t +1]    := N2[d]
}
def rnnSkewProg32 : TLProgram := tlprog!{
  iter t = 6
  tensor X(t, i), H10(d), H20(d), W1(d, i), U1(d, e), W2(d, e), U2(d, f)
  tensor H1(d, t), H2(d, t), A1(d), N1(d), A2(d), N2(d)
  H1[d, 0]       := H10[d]
  H2[d, 0]       := H20[d]
  A1[d]          := W1[d, i] · X[t, i] + U1[d, e] · H1[e, t]
  N1[d]          := tanh(A1[d])
  H1[d, t +1]    := N1[d]
  A2[d]          := W2[d, e] · H1[e, t] + U2[d, f] · H2[f, t]
  N2[d]          := tanh(A2[d])
  H2[d, t +1]    := N2[d]
}

def layerSkewInputs : List (String × List Nat × Array Float) :=
  [("X", [6, 5], layersTimeNanRow 21.0 6 5), ("Wx", [4, 5], gqaGen 22.0 20),
   ("E0", [3], #[1.0, 0.0, 0.0]), ("Sh", [3, 3], #[0,0,0, 1,0,0, 0,1,0]),
   ("H0", [3, 4], gqaGen 23.0 12), ("Wp", [3, 4, 4], gqaGen 24.0 48), ("Up", [3, 4, 4], gqaGen 25.0 48)]
def layerSkewEnv64 : HashMap String DenseTensor := env64 (layerSkewInputs.map fun (n, s, d) => (n, t64 s d))
def layerSkewEnv32 : NamedDenseEnv32 := env32 (layerSkewInputs.map fun (n, s, d) => (n, t32 s d))

def layerSkewProg : TLProgram := tlprog!{
  iter t = 6
  tensor f64 X(t, i), Wx(d, i), E0(l), Sh(l, m), H0(l, d), Wp(l, d, e), Up(l, d, e)
  tensor f64 Hl(l, d, t), Ix(t, l, e), Hi(l, e), Aa(l, d), Nn(l, d)
  Hl[l, d, 0]    := H0[l, d]
  Ix[t, l, e]    := E0[l] · Wx[e, i] · X[t, i]
  Hi[l, e]       := Sh[l, m] · Hl[m, e, t] + Ix[t, l, e]
  Aa[l, d]       := Wp[l, d, e] · Hi[l, e] + Up[l, d, e] · Hl[l, e, t]
  Nn[l, d]       := tanh(Aa[l, d])
  Hl[l, d, t +1] := Nn[l, d]
}
def layerSkewProg32 : TLProgram := tlprog!{
  iter t = 6
  tensor X(t, i), Wx(d, i), E0(l), Sh(l, m), H0(l, d), Wp(l, d, e), Up(l, d, e)
  tensor Hl(l, d, t), Ix(t, l, e), Hi(l, e), Aa(l, d), Nn(l, d)
  Hl[l, d, 0]    := H0[l, d]
  Ix[t, l, e]    := E0[l] · Wx[e, i] · X[t, i]
  Hi[l, e]       := Sh[l, m] · Hl[m, e, t] + Ix[t, l, e]
  Aa[l, d]       := Wp[l, d, e] · Hi[l, e] + Up[l, d, e] · Hl[l, e, t]
  Nn[l, d]       := tanh(Aa[l, d])
  Hl[l, d, t +1] := Nn[l, d]
}

/-! ### Skewed single-scan models

Layers consume the NEW lower-layer state by skewing time onto `k = t + l`.
All padding is finite: inactive nonlinear candidates are still computed before masking.
The grid's northwest dependency uses `D` to retain the extra diagonal of history. -/
def rnnLayersX : Array Float := gqaGen 1.0 10 ++ Array.replicate 6 0.0
def rnnLayersAct : Array Float :=
  (Array.range 24).map fun n => if n % 3 <= n / 3 && n / 3 <= 4 + n % 3 then 1.0 else 0.0
def rnnLayersHold : Array Float :=
  (Array.range 24).map fun n => if n % 3 <= n / 3 && n / 3 <= 4 + n % 3 then 0.0 else 1.0
def rnnLayersInputs : List (String × List Nat × Array Float) :=
  [("X", [8, 2], rnnLayersX), ("Wx", [4, 2], gqaGen 22.0 8),
   ("E0", [3], #[1.0, 0.0, 0.0]), ("H0", [3, 4], gqaGen 23.0 12),
   ("Wp", [3, 4, 4], gqaGen 24.0 48), ("Up", [3, 4, 4], gqaGen 25.0 48),
   ("Act", [8, 3], rnnLayersAct), ("Hold", [8, 3], rnnLayersHold)]
def rnnLayersSkewInputs : List (String × List Nat × Array Float) :=
  rnnLayersInputs ++ [("Sh", [3, 3], #[0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 1.0, 0.0])]
def rnnLayersSkewEnv64 : HashMap String DenseTensor :=
  env64 (rnnLayersSkewInputs.map fun (n, s, d) => (n, t64 s d))
def rnnLayersSkewEnv32 : NamedDenseEnv32 :=
  env32 (rnnLayersSkewInputs.map fun (n, s, d) => (n, t32 s d))
def rnnLayersNativeEnv64 : HashMap String DenseTensor :=
  env64 (rnnLayersInputs.map fun (n, s, d) => (n, t64 s d))
def rnnLayersNativeEnv32 : NamedDenseEnv32 :=
  env32 (rnnLayersInputs.map fun (n, s, d) => (n, t32 s d))

def rnnLayersSkewProg : TLProgram := tlprog!{
  iter k = 8
  axis t : ℕ = 5
  tensor f64 X(k, i), Wx(d, i), E0(l), Sh(l, m), H0(l, d), Wp(l, d, e), Up(l, d, e), Act(k, l), Hold(k, l)
  tensor f64 G(l, d, k), Ix(k, l, e), Hi(l, e), Aa(l, d), Nn(l, d), Out(l, d, t)
  G[l, d, 0]     := H0[l, d]
  Ix[k, l, e]    := E0[l] · Wx[e, i] · X[k, i]
  Hi[l, e]       := Sh[l, m] · G[m, e, k] + Ix[k, l, e]
  Aa[l, d]       := Wp[l, d, e] · Hi[l, e] + Up[l, d, e] · G[l, e, k]
  Nn[l, d]       := tanh(Aa[l, d])
  G[l, d, k +1]  := Act[k, l] · Nn[l, d] + Hold[k, l] · G[l, d, k]
  Out[l, d, t]   := G[l, d, t + l + 1]
}
def rnnLayersSkewProg32 : TLProgram := tlprog!{
  iter k = 8
  axis t : ℕ = 5
  tensor X(k, i), Wx(d, i), E0(l), Sh(l, m), H0(l, d), Wp(l, d, e), Up(l, d, e), Act(k, l), Hold(k, l)
  tensor G(l, d, k), Ix(k, l, e), Hi(l, e), Aa(l, d), Nn(l, d), Out(l, d, t)
  G[l, d, 0]     := H0[l, d]
  Ix[k, l, e]    := E0[l] · Wx[e, i] · X[k, i]
  Hi[l, e]       := Sh[l, m] · G[m, e, k] + Ix[k, l, e]
  Aa[l, d]       := Wp[l, d, e] · Hi[l, e] + Up[l, d, e] · G[l, e, k]
  Nn[l, d]       := tanh(Aa[l, d])
  G[l, d, k +1]  := Act[k, l] · Nn[l, d] + Hold[k, l] · G[l, d, k]
  Out[l, d, t]   := G[l, d, t + l + 1]
}

def rnnLayersNativeProg : TLProgram := tlprog!{
  iter k = 8
  tensor f64 X(k, i), Wx(d, i), E0(l), H0(l, d), Wp(l, d, e), Up(l, d, e), Act(k, l), Hold(k, l)
  tensor f64 G(l, d, k), Ix(k, l, e), Hi(l, e), Aa(l, d), Nn(l, d)
  G[l, d, 0]     := H0[l, d]
  Ix[k, l, e]    := E0[l] · Wx[e, i] · X[k, i]
  Hi[l, e]       := G[l - 1, e, k] + Ix[k, l, e]
  Aa[l, d]       := Wp[l, d, e] · Hi[l, e] + Up[l, d, e] · G[l, e, k]
  Nn[l, d]       := tanh(Aa[l, d])
  G[l, d, k +1]  := Act[k, l] · Nn[l, d] + Hold[k, l] · G[l, d, k]
}
def rnnLayersNativeProg32 : TLProgram := tlprog!{
  iter k = 8
  tensor X(k, i), Wx(d, i), E0(l), H0(l, d), Wp(l, d, e), Up(l, d, e), Act(k, l), Hold(k, l)
  tensor G(l, d, k), Ix(k, l, e), Hi(l, e), Aa(l, d), Nn(l, d)
  G[l, d, 0]     := H0[l, d]
  Ix[k, l, e]    := E0[l] · Wx[e, i] · X[k, i]
  Hi[l, e]       := G[l - 1, e, k] + Ix[k, l, e]
  Aa[l, d]       := Wp[l, d, e] · Hi[l, e] + Up[l, d, e] · G[l, e, k]
  Nn[l, d]       := tanh(Aa[l, d])
  G[l, d, k +1]  := Act[k, l] · Nn[l, d] + Hold[k, l] · G[l, d, k]
}

def gridDpW : Array Float := gqaGen 31.0 16
def gridDpWk : Array Float :=
  (Array.range 32).map fun n =>
    if n % 4 <= n / 4 && n / 4 <= n % 4 + 3 then gridDpW[4 * (n % 4) + (n / 4 - n % 4)]! else 0.0
def gridDpAct : Array Float :=
  (Array.range 32).map fun n => if n % 4 <= n / 4 && n / 4 <= n % 4 + 3 then 1.0 else 0.0
def gridDpHold : Array Float :=
  (Array.range 32).map fun n => if n % 4 <= n / 4 && n / 4 <= n % 4 + 3 then 0.0 else 1.0
def gridDpMa : Array Float :=
  (Array.range 16).map fun n => if n / 4 == n % 4 + 1 then 0.7 else 0.0
def gridDpMb : Array Float :=
  (Array.range 16).map fun n => if n / 4 == n % 4 then 0.5 else 0.0
def gridDpMc : Array Float :=
  (Array.range 16).map fun n => if n / 4 == n % 4 + 1 then 0.4 else 0.0
def gridDpInputs : List (String × List Nat × Array Float) :=
  [("Wk", [8, 4], gridDpWk), ("Act", [8, 4], gridDpAct), ("Hold", [8, 4], gridDpHold),
   ("Ma", [4, 4], gridDpMa), ("Mb", [4, 4], gridDpMb), ("Mc", [4, 4], gridDpMc),
   ("Gz", [4], Array.replicate 4 0.0)]
def gridDpEnv64 : HashMap String DenseTensor :=
  env64 (gridDpInputs.map fun (n, s, d) => (n, t64 s d))
def gridDpEnv32 : NamedDenseEnv32 :=
  env32 (gridDpInputs.map fun (n, s, d) => (n, t32 s d))

def gridDpProg : TLProgram := tlprog!{
  iter k = 8
  tensor f64 Wk(k, r), Act(k, r), Hold(k, r), Ma(r, m), Mb(r, m), Mc(r, m), Gz(r)
  tensor f64 G(r, k), D(r, k), Aa(r), Nn(r)
  G[r, 0]     := Gz[r]
  D[r, 0]     := Gz[r]
  Aa[r]       := Ma[r, m] · G[m, k] + Mb[r, m] · G[m, k] + Mc[r, m] · D[m, k] + Wk[k, r]
  Nn[r]       := tanh(Aa[r])
  G[r, k +1]  := Act[k, r] · Nn[r] + Hold[k, r] · G[r, k]
  D[r, k +1]  := G[r, k]
}
def gridDpProg32 : TLProgram := tlprog!{
  iter k = 8
  tensor Wk(k, r), Act(k, r), Hold(k, r), Ma(r, m), Mb(r, m), Mc(r, m), Gz(r)
  tensor G(r, k), D(r, k), Aa(r), Nn(r)
  G[r, 0]     := Gz[r]
  D[r, 0]     := Gz[r]
  Aa[r]       := Ma[r, m] · G[m, k] + Mb[r, m] · G[m, k] + Mc[r, m] · D[m, k] + Wk[k, r]
  Nn[r]       := tanh(Aa[r])
  G[r, k +1]  := Act[k, r] · Nn[r] + Hold[k, r] · G[r, k]
  D[r, k +1]  := G[r, k]
}

/-! ### Diagonal SSM: linear recurrence and its causal-convolution interpretation

`N = A * H[t] + B X[t]`, `H[t+1] = N`, `Y[t+1] = Wy N + Wd X[t]`.
Both histories include slot 0 (`H0`, `Wy H0`); X's seventh row is never read.
The output history is written in the scan so the readout consumes the NEW state without a `t+1` read.
-/
def ssmInputs : List (String × List Nat × Array Float) :=
  [("X", [7, 3], gqaGen 61.0 18 ++ scanNanSlice (gqaGen 0.0 3)), ("H0", [4], gqaGen 62.0 4),
   ("A", [4], #[0.85, -0.75, 0.65, -0.55]), ("B", [4, 3], gqaGen 63.0 12),
   ("Wy", [5, 4], gqaGen 64.0 20), ("Wd", [5, 3], gqaGen 65.0 15)]
def ssmEnv64 : HashMap String DenseTensor := env64 (ssmInputs.map fun (n, s, d) => (n, t64 s d))
def ssmEnv32 : NamedDenseEnv32 := env32 (ssmInputs.map fun (n, s, d) => (n, t32 s d))

def ssmProg : TLProgram := tlprog!{
  iter t = 7
  tensor f64 X(t, i), H0(d), A(d), B(d, i), Wy(v, d), Wd(v, i)
  tensor f64 H(d, t), Y(v, t), N(d)
  H[d, 0]     := H0[d]
  Y[v, 0]     := Wy[v, d] · H0[d]
  N[d]        := A[d] · H[d, t] + B[d, i] · X[t, i]
  H[d, t +1]  := N[d]
  Y[v, t +1]  := Wy[v, d] · N[d] + Wd[v, i] · X[t, i]
}
def ssmProg32 : TLProgram := tlprog!{
  iter t = 7
  tensor H(d, t), Y(v, t)
  H[d, 0]     := H0[d]
  Y[v, 0]     := Wy[v, d] · H0[d]
  N[d]        := A[d] · H[d, t] + B[d, i] · X[t, i]
  H[d, t +1]  := N[d]
  Y[v, t +1]  := Wy[v, d] · N[d] + Wd[v, i] · X[t, i]
}

/-! ### Dense GNN: two directed mean-message layers, self projections and invariant graph readout.

The numeric adjacency has self loops (strictly positive degrees), asymmetric edges and one node
disconnected from every other node. `A[n,j]` means j sends to n; it is not a predicate declaration.
-/
def gnnInputs : List (String × List Nat × Array Float) :=
  [("A", [5, 5], #[1,1,1,0,0, 0,1,1,0,0, 1,0,1,1,0, 0,1,0,1,0, 0,0,0,0,1]),
   ("X", [5, 3], gqaGen 71.0 15),
   ("W1", [4, 3], gqaGen 72.0 12), ("S1", [4, 3], gqaGen 73.0 12), ("B1", [4], convBias 74.0 4),
   ("W2", [2, 4], gqaGen 75.0 8), ("S2", [2, 4], gqaGen 76.0 8), ("B2", [2], convBias 77.0 2),
   ("Wg", [6, 2], gqaGen 78.0 12)]
def gnnEnv64 : HashMap String DenseTensor := env64 (gnnInputs.map fun (n, s, d) => (n, t64 s d))
def gnnEnv32 : NamedDenseEnv32 := env32 (gnnInputs.map fun (n, s, d) => (n, t32 s d))

def gnnProg : TLProgram := tlprog!{
  tensor f64 A(n, j), X(n, i), W1(d, i), S1(d, i), B1(d), W2(e, d), S2(e, d), B2(e), Wg(v, e)
  tensor f64 Deg(n), Agg1(n, i), Mean1(n, i), Z1(n, d), H1(n, d), Agg2(n, d), Mean2(n, d)
  tensor f64 Z2(n, e), H2(n, e), Pool(e), Lg(v), Pr(v)
  Deg[n]      := A[n, j]
  Agg1[n, i]  := A[n, j] · X[j, i]
  Mean1[n, i] := Agg1[n, i] / Deg[n]
  Z1[n, d]    := Mean1[n, i] · W1[d, i] + X[n, i] · S1[d, i] + B1[d]
  H1[n, d]    := tanh(Z1[n, d])
  Agg2[n, d]  := A[n, j] · H1[j, d]
  Mean2[n, d] := Agg2[n, d] / Deg[n]
  Z2[n, e]    := Mean2[n, d] · W2[e, d] + H1[n, d] · S2[e, d] + B2[e]
  H2[n, e]    := tanh(Z2[n, e])
  Pool[e]     := H2[n, e]
  Lg[v]       := Wg[v, e] · Pool[e]
  Pr[v.]      := softmax(Lg[v])
}
def gnnProg32 : TLProgram := tlprog!{
  Deg[n]      := A[n, j]
  Agg1[n, i]  := A[n, j] · X[j, i]
  Mean1[n, i] := Agg1[n, i] / Deg[n]
  Z1[n, d]    := Mean1[n, i] · W1[d, i] + X[n, i] · S1[d, i] + B1[d]
  H1[n, d]    := tanh(Z1[n, d])
  Agg2[n, d]  := A[n, j] · H1[j, d]
  Mean2[n, d] := Agg2[n, d] / Deg[n]
  Z2[n, e]    := Mean2[n, d] · W2[e, d] + H1[n, d] · S2[e, d] + B2[e]
  H2[n, e]    := tanh(Z2[n, e])
  Pool[e]     := H2[n, e]
  Lg[v]       := Wg[v, e] · Pool[e]
  Pr[v.]      := softmax(Lg[v])
}

/-! ### Edge-ID GNN: exact integer selectors instead of nested tensor indices.

`relu(1 - |id - node|)` is one-hot for valid integral IDs. The two relus in the absolute value
and explicit ones factors keep routing inside ordinary covered assignments and pointwise steps.
IDs/coordinates are routing metadata, not differentiable model parameters; intermediates are dense.
-/
def gnnEdgeInputs : List (String × List Nat × Array Float) :=
  [("Src", [7], #[0,1,1,2,3,3,0]), ("Dst", [7], #[1,2,2,0,2,3,3]), ("Id", [5], #[0,1,2,3,4]),
   ("Neg", [], #[-1]), ("OnE", [7], Array.replicate 7 1), ("OnN", [5], Array.replicate 5 1),
   ("X", [5,3], gqaGen 1 15), ("Ws", [2,3], gqaGen 2 6), ("Wt", [2,3], gqaGen 3 6),
   ("Edge", [7], gqaGen 4 7), ("We", [2], gqaGen 5 2)]
def gnnEdgeEnv64 : HashMap String DenseTensor := env64 (gnnEdgeInputs.map fun (n,s,d) => (n,t64 s d))
def gnnEdgeEnv32 : NamedDenseEnv32 := env32 (gnnEdgeInputs.map fun (n,s,d) => (n,t32 s d))

def gnnEdgeProg : TLProgram := tlprog!{
  tensor f64 Src(e), Dst(e), Id(n), Neg(), OnE(e), OnN(n), X(n,f), Ws(h,f), Wt(h,f), Edge(e), We(h)
  tensor f64 Ds(e,n), Ps(e,n), Ns(e,n), Qs(e,n), Ts(e,n), Sm(e,n)
  tensor f64 Dt(e,n), Pt(e,n), Nt(e,n), Qt(e,n), Tt(e,n), Tm(e,n)
  tensor f64 Send(e,f), Recv(e,f), Z(e,h), Msg(e,h), Out(n,h)
  Ds[e,n]   := Src[e] · OnN[n] + Neg[] · Id[n] · OnE[e]
  Ps[e,n]   := relu(Ds[e,n])
  Ns[e,n]   := Neg[] · Ds[e,n]
  Qs[e,n]   := relu(Ns[e,n])
  Ts[e,n]   := OnE[e] · OnN[n] + Neg[] · Ps[e,n] + Neg[] · Qs[e,n]
  Sm[e,n]   := relu(Ts[e,n])
  Dt[e,n]   := Dst[e] · OnN[n] + Neg[] · Id[n] · OnE[e]
  Pt[e,n]   := relu(Dt[e,n])
  Nt[e,n]   := Neg[] · Dt[e,n]
  Qt[e,n]   := relu(Nt[e,n])
  Tt[e,n]   := OnE[e] · OnN[n] + Neg[] · Pt[e,n] + Neg[] · Qt[e,n]
  Tm[e,n]   := relu(Tt[e,n])
  Send[e,f] := Sm[e,n] · X[n,f]
  Recv[e,f] := Tm[e,n] · X[n,f]
  Z[e,h]    := Send[e,f] · Ws[h,f] + Recv[e,f] · Wt[h,f] + Edge[e] · We[h]
  Msg[e,h]  := tanh(Z[e,h])
  Out[n,h]  := Tm[e,n] · Msg[e,h]
}
def gnnEdgeProg32 : TLProgram := tlprog!{
  Ds[e,n]   := Src[e] · OnN[n] + Neg[] · Id[n] · OnE[e]
  Ps[e,n]   := relu(Ds[e,n])
  Ns[e,n]   := Neg[] · Ds[e,n]
  Qs[e,n]   := relu(Ns[e,n])
  Ts[e,n]   := OnE[e] · OnN[n] + Neg[] · Ps[e,n] + Neg[] · Qs[e,n]
  Sm[e,n]   := relu(Ts[e,n])
  Dt[e,n]   := Dst[e] · OnN[n] + Neg[] · Id[n] · OnE[e]
  Pt[e,n]   := relu(Dt[e,n])
  Nt[e,n]   := Neg[] · Dt[e,n]
  Qt[e,n]   := relu(Nt[e,n])
  Tt[e,n]   := OnE[e] · OnN[n] + Neg[] · Pt[e,n] + Neg[] · Qt[e,n]
  Tm[e,n]   := relu(Tt[e,n])
  Send[e,f] := Sm[e,n] · X[n,f]
  Recv[e,f] := Tm[e,n] · X[n,f]
  Z[e,h]    := Send[e,f] · Ws[h,f] + Recv[e,f] · Wt[h,f] + Edge[e] · We[h]
  Msg[e,h]  := tanh(Z[e,h])
  Out[n,h]  := Tm[e,n] · Msg[e,h]
}

/-! ### Dense MoE: input-dependent softmax over experts, two-layer GELU experts, weighted sum.

OnN is a ones vector making bias broadcasting explicit. Every expert runs for every input row;
there is no top-k selection, sparse routing or scan.
-/
def moeInputs : List (String × List Nat × Array Float) :=
  [("X", [4, 3], gqaGen 81 12), ("Wg", [5, 3], gqaGen 82 15), ("Bg", [5], convBias 83 5),
   ("W1", [5, 6, 3], gqaGen 84 90), ("B1", [5, 6], convBias 85 30),
   ("W2", [5, 2, 6], gqaGen 86 60), ("B2", [5, 2], convBias 87 10),
   ("OnN", [4], Array.replicate 4 1)]
def moeEnv64 : HashMap String DenseTensor := env64 (moeInputs.map fun (n, s, d) => (n, t64 s d))
def moeEnv32 : NamedDenseEnv32 := env32 (moeInputs.map fun (n, s, d) => (n, t32 s d))

def moeProg : TLProgram := tlprog!{
  tensor f64 X(n, i), Wg(e, i), Bg(e), W1(e, h, i), B1(e, h), W2(e, o, h), B2(e, o), OnN(n)
  tensor f64 GateLog(n, e), Gate(n, e), Z(n, e, h), H(n, e, h), Expert(n, e, o), Out(n, o)
  GateLog[n,e] := X[n,i] · Wg[e,i] + OnN[n] · Bg[e]
  Gate[n,e.]   := softmax(GateLog[n,e])
  Z[n,e,h]     := X[n,i] · W1[e,h,i] + OnN[n] · B1[e,h]
  H[n,e,h]     := gelu(Z[n,e,h])
  Expert[n,e,o] := H[n,e,h] · W2[e,o,h] + OnN[n] · B2[e,o]
  Out[n,o]     := Gate[n,e] · Expert[n,e,o]
}
def moeProg32 : TLProgram := tlprog!{
  GateLog[n,e] := X[n,i] · Wg[e,i] + OnN[n] · Bg[e]
  Gate[n,e.]   := softmax(GateLog[n,e])
  Z[n,e,h]     := X[n,i] · W1[e,h,i] + OnN[n] · B1[e,h]
  H[n,e,h]     := gelu(Z[n,e,h])
  Expert[n,e,o] := H[n,e,h] · W2[e,o,h] + OnN[n] · B2[e,o]
  Out[n,o]     := Gate[n,e] · Expert[n,e,o]
}

/-! ### Window and negative-lag reads of the complete KV state history. -/

def kvWindowMk : Array Float :=
  (Array.range 30).map fun n => if n % 6 + n / 6 >= 4 then 0.0 else -1.0e9
def kvLagMk : Array Float :=
  (Array.range 30).map fun n => if n % 6 >= n / 6 then 0.0 else -1.0e9
def kvHistoryInputs : List (String × List Nat × Array Float) :=
  [("X", [6, 3], gqaGen 1.0 15 ++ #[0.0, 0.0, 0.0]),
   ("Wq", [4, 3], gqaGen 2.0 12), ("Wk", [4, 3], gqaGen 3.0 12),
   ("Wv", [2, 3], gqaGen 4.0 6), ("K0", [4], gqaGen 5.0 4),
   ("V0", [2], gqaGen 6.0 2), ("Y0", [2], #[0.0, 0.0])]
def kvHistoryEnv64 (mk : Array Float) : HashMap String DenseTensor :=
  env64 ((kvHistoryInputs ++ [("Mk", [5, 6], mk)]).map fun (n, s, d) => (n, t64 s d))
def kvHistoryEnv32 (mk : Array Float) : NamedDenseEnv32 :=
  env32 ((kvHistoryInputs ++ [("Mk", [5, 6], mk)]).map fun (n, s, d) => (n, t32 s d))
def kvWindowEnv64 := kvHistoryEnv64 kvWindowMk
def kvWindowEnv32 := kvHistoryEnv32 kvWindowMk
def kvLagEnv64 := kvHistoryEnv64 kvLagMk
def kvLagEnv32 := kvHistoryEnv32 kvLagMk

def kvWindowProg : TLProgram := tlprog!{
  iter t = 6
  axis u : ℕ = 5
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v), Mk(u, t)
  tensor f64 Kh(k, t), Vh(v, t), Yh(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Sc(u), Pa(u), Yo(v)
  Kh[k, 0]      := K0[k]
  Vh[v, 0]      := V0[v]
  Yh[v, 0]      := Y0[v]
  Kn[t, k]      := Wk[k, i] · X[t, i]
  Vn[t, v]      := Wv[v, i] · X[t, i]
  Qr[t, k]      := Wq[k, i] · X[t, i]
  Sc[u]         := Kh[k, t + u - 4] · Qr[t, k] + Mk[u, t]
  Pa[u.]        := softmax(Sc[u])
  Yo[v]         := Pa[u] · Vh[v, t + u - 4]
  Kh[k, t +1]   := Kn[t, k]
  Vh[v, t +1]   := Vn[t, v]
  Yh[v, t +1]   := Yo[v]
}
def kvWindowProg32 : TLProgram := tlprog!{
  iter t = 6
  axis u : ℕ = 5
  tensor X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v), Mk(u, t)
  tensor Kh(k, t), Vh(v, t), Yh(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Sc(u), Pa(u), Yo(v)
  Kh[k, 0]      := K0[k]
  Vh[v, 0]      := V0[v]
  Yh[v, 0]      := Y0[v]
  Kn[t, k]      := Wk[k, i] · X[t, i]
  Vn[t, v]      := Wv[v, i] · X[t, i]
  Qr[t, k]      := Wq[k, i] · X[t, i]
  Sc[u]         := Kh[k, t + u - 4] · Qr[t, k] + Mk[u, t]
  Pa[u.]        := softmax(Sc[u])
  Yo[v]         := Pa[u] · Vh[v, t + u - 4]
  Kh[k, t +1]   := Kn[t, k]
  Vh[v, t +1]   := Vn[t, v]
  Yh[v, t +1]   := Yo[v]
}
def kvLagProg : TLProgram := tlprog!{
  iter t = 6
  axis u : ℕ = 5
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v), Mk(u, t)
  tensor f64 Kh(k, t), Vh(v, t), Yh(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Sc(u), Pa(u), Yo(v)
  Kh[k, 0]      := K0[k]
  Vh[v, 0]      := V0[v]
  Yh[v, 0]      := Y0[v]
  Kn[t, k]      := Wk[k, i] · X[t, i]
  Vn[t, v]      := Wv[v, i] · X[t, i]
  Qr[t, k]      := Wq[k, i] · X[t, i]
  Sc[u]         := Kh[k, t - u] · Qr[t, k] + Mk[u, t]
  Pa[u.]        := softmax(Sc[u])
  Yo[v]         := Pa[u] · Vh[v, t - u]
  Kh[k, t +1]   := Kn[t, k]
  Vh[v, t +1]   := Vn[t, v]
  Yh[v, t +1]   := Yo[v]
}
def kvLagProg32 : TLProgram := tlprog!{
  iter t = 6
  axis u : ℕ = 5
  tensor X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v), Mk(u, t)
  tensor Kh(k, t), Vh(v, t), Yh(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Sc(u), Pa(u), Yo(v)
  Kh[k, 0]      := K0[k]
  Vh[v, 0]      := V0[v]
  Yh[v, 0]      := Y0[v]
  Kn[t, k]      := Wk[k, i] · X[t, i]
  Vn[t, v]      := Wv[v, i] · X[t, i]
  Qr[t, k]      := Wq[k, i] · X[t, i]
  Sc[u]         := Kh[k, t - u] · Qr[t, k] + Mk[u, t]
  Pa[u.]        := softmax(Sc[u])
  Yo[v]         := Pa[u] · Vh[v, t - u]
  Kh[k, t +1]   := Kn[t, k]
  Vh[v, t +1]   := Vn[t, v]
  Yh[v, t +1]   := Yo[v]
}

def corpus64 : IO (Array String) := do
  return #[
    ← fixture64 "pw" pwProg (env64 [("X", t64 [7] pwX)]) 5,
    ← fixture64 "aw_plain" awProg (env64 [("A", t64 [2, 4] awPlain)]) 0 3,
    ← fixture64 "aw_zerosum" awProg (env64 [("A", t64 [2, 4] awZeroSum)]) 0 3,
    ← fixture64 "aw_zero" awProg (env64 [("A", t64 [2, 4] awZero)]) 0 3,
    ← fixture64 "aw_large" awProg (env64 [("A", t64 [2, 4] awLarge)]) 0 3,
    ← fixture64 "causal" causalProg (env64 [("X", t64 [3, 3] sq3)]) 0 3,
    ← fixture64 "allmasked" allMaskedProg (env64 [("X", t64 [3, 3] sq3)]) 0 2,
    ← fixture64 "firstaxis" firstAxisProg (env64 [("A", t64 [3, 2] firstAxisX)]) 0 1,
    ← fixture64 "rank3" rank3Prog (env64 [("A", t64 [2, 2, 3] rank3X)]) 0 2,
    ← fixture64 "chain" chainProg
        (env64 [("W", t64 [2, 2] #[1.0, -2.0, -1.0, 1.0]), ("X", t64 [2] #[3.0, 1.0]),
                ("Q", t64 [2, 2] #[1.0, 0.0, 0.0, 1.0]), ("K", t64 [2, 2] #[0.5, -0.5, 1.0, 2.0])]) 1 1,
    ← fixture64 "order" orderProg (env64 [("A", t64 [4] #[1e16, 1.0, -1e16, 1.0])]) 0 1,
    ← fixture64 "aw_neglarge" awProg (env64 [("A", t64 [2, 4] awNegLarge)]) 0 3,
    ← fixture64 "causal_big" causalProg (env64 [("X", t64 [3, 3] causalBig)]) 0 3,
    ← fixture64 "relu_nan" reluNanProg (env64 [("X", t64 [4] reluNanX)]) 1,
    ← fixture64 "transformer" transformerProg
        (env64 [("X", t64 [3, 4] trX), ("W_Q", t64 [2, 2, 4] trWQ), ("W_K", t64 [2, 2, 4] trWK),
                ("W_V", t64 [2, 2, 4] trWV), ("W_O", t64 [4, 2, 2] trWO),
                ("W_in", t64 [4, 4] trWin), ("W_out", t64 [4, 4] trWout)])
        1 3 (some (10, 1, 3)),
    ← fixture64 "transformer_rms" transformerRmsProg
        (env64 [("X", t64 [3, 4] trX), ("W_Q", t64 [2, 2, 4] trWQ), ("W_K", t64 [2, 2, 4] trWK),
                ("W_V", t64 [2, 2, 4] trWV), ("W_O", t64 [4, 2, 2] trWO),
                ("W_in", t64 [4, 4] trWin), ("W_out", t64 [4, 4] trWout),
                ("Inv", t64 [4] trInv), ("Eps", t64 [3] trEps)])
        1 1 (some (18, 1, 1)) true,
    ← fixture64 "unary_exp_oob" unaryExpProg (env64 [("A", t64 [3] unaryExpA)])
        0 0 (some (1, 0, 0)) true,
    ← fixture64 "unary_ops" unaryOpsProg
        (env64 [("Pp", t64 [4] unaryPp), ("Qq", t64 [4] unaryQq), ("Tt", t64 [4] unaryTt),
                ("Rr", t64 [4] unaryRr), ("Nn", t64 [4] unaryNn)])
        0 0 (some (5, 0, 0)) true,
    ← fixture64 "unary_mix" unaryMixProg
        (env64 [("Aa", t64 [3] unaryAa), ("Bb", t64 [3] unaryBb), ("Cc", t64 [3] unaryCc)])
        0 0 (some (1, 0, 0)) true,
    ← fixture64 "unary_red" unaryRedProg
        (env64 [("Vv", t64 [2, 3] unaryVv), ("Ww", t64 [3] unaryWw)])
        0 0 (some (1, 0, 0)) true,
    ← fixture64 "unary_ln" unaryLnProg
        (env64 [("Xl", t64 [2, 3] unaryXl), ("Inv", t64 [3] unaryInv), ("Eps", t64 [2] unaryEps)])
        0 0 (some (4, 0, 0)) true,
    ← fixture64 "unary_empty" unaryEmptyProg (env64 [("Ae", t64 [0] #[])])
        0 0 (some (1, 0, 0)) true,
    ← fixture64 "unary_scatter" unaryScatterProg
        (env64 [("A", t64 [3] unaryScatterA), ("V", t64 [3, 2] unaryScatterV), ("W", t64 [2] unaryScatterW)])
        0 0 none true,
    ← fixture64 "unary_scatter_te" unaryScatterTeProg
        (env64 [("Ph", t64 [2] unaryScatterPh), ("Om", t64 [2] unaryScatterOm)]) 0 0 none true,
    ← fixture64 "scan_scratch_unary" unaryScanProg strideEnv64 1 0 none true (scans := 1) (scanScatters := 1),
    ← fixture64 "transformer_scan" scanProg scanEnv64 1 1 (some (19, 1, 1)) true (scans := 1),
    ← fixture64 "transformer_head" headProg headEnv64 1 2 none true (scans := 1),
    ← fixture64 "transformer_window" windowProg maskEnv64 1 1 (some (19, 1, 1)) true (scans := 1),
    ← fixture64 "transformer_strict" strictProg maskEnv64 1 1 (some (19, 1, 1)) true (scans := 1),
    ← fixture64 "transformer_sink" sinkProg maskEnv64 1 1 (some (19, 1, 1)) true (scans := 1),
    ← fixture64 "transformer_mqa" mqaProg mqaEnv64 1 1 (some (19, 1, 1)) true (scans := 1),
    ← fixture64 "transformer_gqa" gqaProg gqaFlatEnv64 1 1 (some (19, 1, 1)) true (scans := 1),
    ← fixture64 "transformer_gqa_split" gqaSplitProg gqaSplitEnv64 1 1 (some (19, 1, 1)) true (scans := 1),
    ← fixture64 "transformer_gqa_mha" gqaMhaProg gqaMhaEnv64 1 1 (some (19, 1, 1)) true (scans := 1),
    ← fixture64 "transformer_cross" crossProg (crossEnv64 crWKc crWVc) 1 2 (some (30, 1, 2)) true (scans := 1),
    ← fixture64 "transformer_cross_hoisted" crossHoistedProg (crossEnv64 crWKcFin crWVcFin) 1 2 (some (30, 1, 2)) true (scans := 1),
    ← fixture64 "transformer_cross_wide" crossWideProg crossWideEnv64 1 2 (some (30, 1, 2)) true (scans := 1),
    ← fixture64 "conv1d_cnn" cnnProg cnnEnv64 2 1 (some (7, 2, 1)),
    ← fixture64 "conv1d_causal" tcnProg tcnEnv64 2 0 (some (6, 2, 0)),
    ← fixture64 "vit_patch" vitProg vitEnv64 1 1 (some (20, 1, 1)) true (scans := 1),
    ← fixture64 "unet1d_add" unetAddProg unetAddEnv64 3 0,
    ← fixture64 "unet1d_cat" unetCatProg unetCatEnv64 3 0,
    ← fixture64 "unet2d_add" unet2dAddProg unet2dAddEnv64 3 0,
    ← fixture64 "unet2d_cat" unet2dCatProg unet2dCatEnv64 3 0,
    ← fixture64 "unet1d_add_scan" unetAddScanProg unetAddEnv64 3 0 (scans := 1) (scanScatters := 1),
    ← fixture64 "unet1d_cat_scan" unetCatScanProg unetCatScanEnv64 3 0 (scans := 1) (scanScatters := 1),
    ← fixture64 "unet2d_add_scan" unet2dAddScanProg unet2dAddEnv64 3 0 (scans := 1) (scanScatters := 1),
    ← fixture64 "unet2d_cat_scan" unet2dCatScanProg unet2dCatScanEnv64 3 0 (scans := 1) (scanScatters := 1),
    ← fixture64 "scan_scratch_collide" collideScanProg collideEnv64 1 0 (scans := 1) (scanScatters := 1),
    ← fixture64 "scan_scratch_diag" diagScanProg diagEnv64 1 0 (scans := 1) (scanScatters := 1),
    ← fixture64 "scan_scratch_stride" strideScanProg strideEnv64 1 0 (scans := 1) (scanScatters := 1),
    ← fixture64 "state_scatter_up" stateUpProg sUpEnv64 1 0 (scans := 1) (scanScatters := 1),
    ← fixture64 "state_scatter_up2d" stateUp2dProg sUp2Env64 1 0 (scans := 1) (scanScatters := 1),
    ← fixture64 "state_scatter_group" stateGroupProg sGrpEnv64 1 0 (scans := 1) (scanScatters := 2),
    ← (fixture64 "ctc_shift" ctcShiftProg ctcShiftEnv64 0 0 none false (scans := 1) (scanScatters := 2)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← (fixture64 "ctc_k" ctcKProg ctcKEnv64 0 0 none false (scans := 1) (scanScatters := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← (fixture64 "ctc_bshift" ctcBShiftProg ctcBShiftEnv64 0 0 none false (scans := 1) (scanScatters := 2)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← (fixture64 "ctc_bk" ctcBKProg ctcBKEnv64 0 0 none false (scans := 1) (scanScatters := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← fixture64 "rnn_gru" rnnGruProg rnnGruEnv64 3 1 (some (13, 3, 1)) true (scans := 1),
    ← fixture64 "rnn_lstm" rnnLstmProg rnnLstmEnv64 5 0 (some (17, 5, 0)) true (scans := 1),
    ← fixture64 "rnn_bi" rnnBiProg rnnBiEnv64 2 1 (some (10, 2, 1)) true (scans := 1),
    ← fixture64 "rnn_stack" rnnStackProg rnnStackEnv64 2 0 (some (8, 2, 0)) true (scans := 1),
    ← fixture64 "kv_cache" kvCacheProg kvCacheEnv64 0 1 (some (14, 0, 1)) true (scans := 1),
    ← fixture64 "time_layer" timeLayerProg timeLayerEnv64 2 0 (some (6, 2, 0)) true (scans := 2),
    ← fixture64 "rnn_skew" rnnSkewProg rnnSkewEnv64 2 0 (some (8, 2, 0)) true (scans := 1),
    ← fixture64 "layer_skew" layerSkewProg layerSkewEnv64 1 0 (some (6, 1, 0)) true (scans := 1),
    ← fixture64 "rnn_layers_skew" rnnLayersSkewProg rnnLayersSkewEnv64 1 0 (some (7, 1, 0)) true (scans := 1),
    ← fixture64 "rnn_layers_native" rnnLayersNativeProg rnnLayersNativeEnv64 1 0 (some (6, 1, 0)) true (scans := 1),
    ← fixture64 "grid_dp" gridDpProg gridDpEnv64 1 0 (some (6, 1, 0)) true (scans := 1),
    ← fixture64 "kv_window" kvWindowProg kvWindowEnv64 0 1 (some (12, 0, 1)) true (scans := 1),
    ← fixture64 "kv_lag" kvLagProg kvLagEnv64 0 1 (some (12, 0, 1)) true (scans := 1),
    ← fixture64 "kv_where" kvWhereProg kvWhereEnv64 0 1 (some (13, 0, 1)) true (scans := 1),
    ← fixture64 "kv_slide" kvSlideProg kvSlideEnv64 0 1 (some (15, 0, 1)) true (scans := 1),
    ← fixture64 "kv_hist" kvHistProg ivHistEnv64 0 1 (some (7, 0, 1)) true (scans := 1),
    ← fixture64 "kv_nat" kvNatProg ivLinEnv64 0 1 (some (11, 0, 1)) true (scans := 1),
    ← fixture64 "kv_nat_inl" kvNatInlProg ivLinEnv64 0 1 (some (9, 0, 1)) true (scans := 1),
    ← fixture64 "kv_nat_inl_win" kvNatInlWinProg ivLinEnv64 0 1 (some (9, 0, 1)) true (scans := 1),
    ← fixture64 "kv_mh_inl" kvMhInlProg mhEnv64 0 1 (some (9, 0, 1)) true (scans := 1),
    ← fixture64 "kv_nrm_inl" kvNrmInlProg kvPosEnv64 0 1 (some (9, 0, 1)) true (scans := 1),
    ← fixture64 "kv_l2_inl" kvL2InlProg kvPosEnv64 0 1 (some (9, 0, 1)) true (scans := 1),
    ← fixture64 "kv_nat_qinl" kvNatQInlProg ivLinEnv64 0 1 (some (8, 0, 1)) true (scans := 1),
    ← fixture64 "kv_nat_empty" kvNatEmptyProg ivLinEnv64 0 1 (some (9, 0, 1)) true (scans := 1),
    ← fixture64 "kv_nat_win" kvNatWinProg ivLinEnv64 0 1 (some (11, 0, 1)) true (scans := 1),
    ← fixture64 "kv_nat_zero" kvNatZeroProg ivZeroEnv64 1 1 (some (11, 1, 1)) true (scans := 1),
    ← fixture64 "kv_mh" kvMhProg mhEnv64 0 1 (some (11, 0, 1)) true (scans := 1),
    ← fixture64 "kv_mh_dep" kvMhDepProg mhEnv64 0 1 (some (11, 0, 1)) true (scans := 1),
    ← fixture64 "kv_nrm" kvNrmProg kvPosEnv64 0 1 (some (11, 0, 1)) true (scans := 1),
    ← fixture64 "kv_l2" kvL2Prog kvPosEnv64 0 1 (some (11, 0, 1)) true (scans := 1),
    ← fixture64 "kv_nrm_win" kvNrmWinProg kvPosEnv64 0 1 (some (11, 0, 1)) true (scans := 1),
    ← fixture64 "kv_l2_win" kvL2WinProg kvPosEnv64 0 1 (some (11, 0, 1)) true (scans := 1),
    ← (fixture64 "dp_realhist" dpRealProg ivRealEnv64 0 0 (some (4, 0, 0)) true (scans := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← (fixture64 "dp_empty" dpEmptyProg ivRealEnv64 0 0 (some (4, 0, 0)) true (scans := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← (fixture64 "lin_hist" linHistProg ivLinEnv64 0 0 (some (9, 0, 0)) true (scans := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← (fixture64 "dp_segment" dpSegmentProg ivDpEnv64 0 0 (some (2, 0, 0)) true (scans := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← (fixture64 "dp_min_segment" dpMinSegmentProg ivDpMinEnv64 0 0 (some (2, 0, 0)) true (scans := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← (fixture64 "dp_min_realhist" dpMinRealProg ivRealMinEnv64 0 0 (some (4, 0, 0)) true (scans := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← (fixture64 "dp_min_empty" dpMinEmptyProg ivRealMinEnv64 0 0 (some (4, 0, 0)) true (scans := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← fixture64 "gnn_dense" gnnProg gnnEnv64 2 1 (some (12, 2, 1)) true,
    ← fixture64 "gnn_edges" gnnEdgeProg gnnEdgeEnv64 7 0 (some (17, 7, 0)),
    ← fixture64 "moe_dense" moeProg moeEnv64 1 1 (some (6, 1, 1)),
    ← (fixture64 "ssm_diag" ssmProg ssmEnv64 0 0 (some (5, 0, 0)) true (scans := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← fixture64 "scan_postrole" postRoleProg
        (env64 [("X", t64 [2] postRoleX), ("G", t64 [2] postRoleG), ("V", t64 [4] postRoleV), ("M", t64 [4] postRoleM)])
        0 0 none true (scans := 1),
    ← (fixture64 "scan_twoscan_capture" twoScanCaptureProg
        (env64 [("X", t64 [2] twoScanCaptureX), ("A", t64 [2] twoScanCaptureA)]) 0 0 none false (scans := 2)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← fixture64 "transformer_unrolled" unrolledProg unrolledEnv64 2 2 (some (36, 2, 2)) true] ++
    (← scanSurvey64)

def corpus32 : IO (Array String) := do
  return #[
    ← fixture32 "pw32" pwProg32 (env32 [("X", t32 [7] pwX)]) 5,
    ← fixture32 "aw_plain32" awProg32 (env32 [("A", t32 [2, 4] awPlain)]) 0 3,
    ← fixture32 "aw_zerosum32" awProg32 (env32 [("A", t32 [2, 4] awZeroSum)]) 0 3,
    ← fixture32 "aw_zero32" awProg32 (env32 [("A", t32 [2, 4] awZero)]) 0 3,
    ← fixture32 "aw_large32" awProg32 (env32 [("A", t32 [2, 4] awLarge)]) 0 3,
    ← fixture32 "causal32" causalProg32 (env32 [("X", t32 [3, 3] sq3)]) 0 3,
    ← fixture32 "allmasked32" allMaskedProg32 (env32 [("X", t32 [3, 3] sq3)]) 0 2,
    ← fixture32 "firstaxis32" firstAxisProg32 (env32 [("A", t32 [3, 2] firstAxisX)]) 0 1,
    ← fixture32 "rank332" rank3Prog32 (env32 [("A", t32 [2, 2, 3] rank3X)]) 0 2,
    ← fixture32 "chain32" chainProg32
        (env32 [("W", t32 [2, 2] #[1.0, -2.0, -1.0, 1.0]), ("X", t32 [2] #[3.0, 1.0]),
                ("Q", t32 [2, 2] #[1.0, 0.0, 0.0, 1.0]), ("K", t32 [2, 2] #[0.5, -0.5, 1.0, 2.0])]) 1 1,
    ← fixture32 "order32" orderProg32 (env32 [("A", t32 [4] #[1e10, 1.0, -1e10, 1.0])]) 0 1,
    ← fixture32 "aw_neglarge32" awProg32 (env32 [("A", t32 [2, 4] awNegLarge)]) 0 3,
    ← fixture32 "causal_big32" causalProg32 (env32 [("X", t32 [3, 3] causalBig)]) 0 3,
    ← fixture32 "relu_nan32" reluNanProg32 (env32 [("X", t32 [4] reluNanX)]) 1,
    ← fixture32 "transformer32" transformerProg32
        (env32 [("X", t32 [3, 4] trX), ("W_Q", t32 [2, 2, 4] trWQ), ("W_K", t32 [2, 2, 4] trWK),
                ("W_V", t32 [2, 2, 4] trWV), ("W_O", t32 [4, 2, 2] trWO),
                ("W_in", t32 [4, 4] trWin), ("W_out", t32 [4, 4] trWout)])
        1 3 (some (10, 1, 3)),
    ← fixture32 "transformer_rms32" transformerRmsProg32
        (env32 [("X", t32 [3, 4] trX), ("W_Q", t32 [2, 2, 4] trWQ), ("W_K", t32 [2, 2, 4] trWK),
                ("W_V", t32 [2, 2, 4] trWV), ("W_O", t32 [4, 2, 2] trWO),
                ("W_in", t32 [4, 4] trWin), ("W_out", t32 [4, 4] trWout),
                ("Inv", t32 [4] trInv), ("Eps", t32 [3] trEps)])
        1 1 (some (18, 1, 1)) true,
    ← fixture32 "unary_exp_oob32" unaryExpProg32 (env32 [("A", t32 [3] unaryExpA)])
        0 0 (some (1, 0, 0)) true,
    ← fixture32 "unary_ops32" unaryOpsProg32
        (env32 [("Pp", t32 [4] unaryPp), ("Qq", t32 [4] unaryQq), ("Tt", t32 [4] unaryTt),
                ("Rr", t32 [4] unaryRr), ("Nn", t32 [4] unaryNn)])
        0 0 (some (5, 0, 0)) true,
    ← fixture32 "unary_mix32" unaryMixProg32
        (env32 [("Aa", t32 [3] unaryAa), ("Bb", t32 [3] unaryBb), ("Cc", t32 [3] unaryCc)])
        0 0 (some (1, 0, 0)) true,
    ← fixture32 "unary_red32" unaryRedProg32
        (env32 [("Vv", t32 [2, 3] unaryVv), ("Ww", t32 [3] unaryWw)])
        0 0 (some (1, 0, 0)) true,
    ← fixture32 "unary_ln32" unaryLnProg32
        (env32 [("Xl", t32 [2, 3] unaryXl), ("Inv", t32 [3] unaryInv), ("Eps", t32 [2] unaryEps)])
        0 0 (some (4, 0, 0)) true,
    ← fixture32 "unary_scatter32" unaryScatterProg32
        (env32 [("A", t32 [3] unaryScatterA), ("V", t32 [3, 2] unaryScatterV), ("W", t32 [2] unaryScatterW)])
        0 0 none true,
    ← fixture32 "unary_scatter_te32" unaryScatterTeProg32
        (env32 [("Ph", t32 [2] unaryScatterPh), ("Om", t32 [2] unaryScatterOm)]) 0 0 none true,
    ← fixture32 "scan_scratch_unary32" unaryScanProg32 strideEnv32 1 0 none true (scans := 1) (scanScatters := 1),
    ← fixture32 "unary_empty32" unaryEmptyProg32 (env32 [("Ae", t32 [0] #[])])
        0 0 (some (1, 0, 0)) true,
    ← fixture32 "transformer_scan32" scanProg32 scanEnv32 1 1 (some (19, 1, 1)) true (scans := 1),
    ← fixture32 "transformer_head32" headProg32 headEnv32 1 2 none true (scans := 1),
    ← fixture32 "transformer_window32" windowProg32 maskEnv32 1 1 (some (19, 1, 1)) true (scans := 1),
    ← fixture32 "transformer_strict32" strictProg32 maskEnv32 1 1 (some (19, 1, 1)) true (scans := 1),
    ← fixture32 "transformer_sink32" sinkProg32 maskEnv32 1 1 (some (19, 1, 1)) true (scans := 1),
    ← fixture32 "transformer_mqa32" mqaProg32 mqaEnv32 1 1 (some (19, 1, 1)) true (scans := 1),
    ← fixture32 "transformer_gqa32" gqaProg32 gqaFlatEnv32 1 1 (some (19, 1, 1)) true (scans := 1),
    ← fixture32 "transformer_gqa_split32" gqaSplitProg32 gqaSplitEnv32 1 1 (some (19, 1, 1)) true (scans := 1),
    ← fixture32 "transformer_gqa_mha32" gqaMhaProg32 gqaMhaEnv32 1 1 (some (19, 1, 1)) true (scans := 1),
    ← fixture32 "transformer_cross32" crossProg32 (crossEnv32 crWKc crWVc) 1 2 (some (30, 1, 2)) true (scans := 1),
    ← fixture32 "transformer_cross_hoisted32" crossHoistedProg32 (crossEnv32 crWKcFin crWVcFin) 1 2 (some (30, 1, 2)) true (scans := 1),
    ← fixture32 "transformer_cross_wide32" crossWideProg32 crossWideEnv32 1 2 (some (30, 1, 2)) true (scans := 1),
    ← fixture32 "conv1d_cnn32" cnnProg32 cnnEnv32 2 1 (some (7, 2, 1)),
    ← fixture32 "conv1d_causal32" tcnProg32 tcnEnv32 2 0 (some (6, 2, 0)),
    ← fixture32 "vit_patch32" vitProg32 vitEnv32 1 1 (some (20, 1, 1)) true (scans := 1),
    ← fixture32 "unet1d_add32" unetAddProg32 unetAddEnv32 3 0,
    ← fixture32 "unet1d_cat32" unetCatProg32 unetCatEnv32 3 0,
    ← fixture32 "unet2d_add32" unet2dAddProg32 unet2dAddEnv32 3 0,
    ← fixture32 "unet2d_cat32" unet2dCatProg32 unet2dCatEnv32 3 0,
    ← fixture32 "unet1d_add_scan32" unetAddScanProg32 unetAddEnv32 3 0 (scans := 1) (scanScatters := 1),
    ← fixture32 "unet1d_cat_scan32" unetCatScanProg32 unetCatScanEnv32 3 0 (scans := 1) (scanScatters := 1),
    ← fixture32 "unet2d_add_scan32" unet2dAddScanProg32 unet2dAddEnv32 3 0 (scans := 1) (scanScatters := 1),
    ← fixture32 "unet2d_cat_scan32" unet2dCatScanProg32 unet2dCatScanEnv32 3 0 (scans := 1) (scanScatters := 1),
    ← fixture32 "scan_scratch_collide32" collideScanProg32 collideEnv32 1 0 (scans := 1) (scanScatters := 1),
    ← fixture32 "scan_scratch_diag32" diagScanProg32 diagEnv32 1 0 (scans := 1) (scanScatters := 1),
    ← fixture32 "scan_scratch_stride32" strideScanProg32 strideEnv32 1 0 (scans := 1) (scanScatters := 1),
    ← fixture32 "state_scatter_up32" stateUpProg32 sUpEnv32 1 0 (scans := 1) (scanScatters := 1),
    ← fixture32 "state_scatter_up2d32" stateUp2dProg32 sUp2Env32 1 0 (scans := 1) (scanScatters := 1),
    ← fixture32 "state_scatter_group32" stateGroupProg32 sGrpEnv32 1 0 (scans := 1) (scanScatters := 2),
    ← (fixture32 "ctc_shift32" ctcShiftProg32 ctcShiftEnv32 0 0 none false (scans := 1) (scanScatters := 2)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← (fixture32 "ctc_k32" ctcKProg32 ctcKEnv32 0 0 none false (scans := 1) (scanScatters := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← (fixture32 "ctc_bshift32" ctcBShiftProg32 ctcBShiftEnv32 0 0 none false (scans := 1) (scanScatters := 2)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← (fixture32 "ctc_bk32" ctcBKProg32 ctcBKEnv32 0 0 none false (scans := 1) (scanScatters := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← fixture32 "rnn_gru32" rnnGruProg32 rnnGruEnv32 3 1 (some (13, 3, 1)) true (scans := 1),
    ← fixture32 "rnn_lstm32" rnnLstmProg32 rnnLstmEnv32 5 0 (some (17, 5, 0)) true (scans := 1),
    ← fixture32 "rnn_bi32" rnnBiProg32 rnnBiEnv32 2 1 (some (10, 2, 1)) true (scans := 1),
    ← fixture32 "rnn_stack32" rnnStackProg32 rnnStackEnv32 2 0 (some (8, 2, 0)) true (scans := 1),
    ← fixture32 "kv_cache32" kvCacheProg32 kvCacheEnv32 0 1 (some (14, 0, 1)) true (scans := 1),
    ← fixture32 "time_layer32" timeLayerProg32 timeLayerEnv32 2 0 (some (6, 2, 0)) true (scans := 2),
    ← fixture32 "rnn_skew32" rnnSkewProg32 rnnSkewEnv32 2 0 (some (8, 2, 0)) true (scans := 1),
    ← fixture32 "layer_skew32" layerSkewProg32 layerSkewEnv32 1 0 (some (6, 1, 0)) true (scans := 1),
    ← fixture32 "rnn_layers_skew32" rnnLayersSkewProg32 rnnLayersSkewEnv32 1 0 (some (7, 1, 0)) true (scans := 1),
    ← fixture32 "rnn_layers_native32" rnnLayersNativeProg32 rnnLayersNativeEnv32 1 0 (some (6, 1, 0)) true (scans := 1),
    ← fixture32 "grid_dp32" gridDpProg32 gridDpEnv32 1 0 (some (6, 1, 0)) true (scans := 1),
    ← fixture32 "kv_window32" kvWindowProg32 kvWindowEnv32 0 1 (some (12, 0, 1)) true (scans := 1),
    ← fixture32 "kv_lag32" kvLagProg32 kvLagEnv32 0 1 (some (12, 0, 1)) true (scans := 1),
    ← fixture32 "kv_where32" kvWhereProg32 kvWhereEnv32 0 1 (some (13, 0, 1)) true (scans := 1),
    ← fixture32 "kv_slide32" kvSlideProg32 kvSlideEnv32 0 1 (some (15, 0, 1)) true (scans := 1),
    ← fixture32 "kv_hist32" kvHistProg32 ivHistEnv32 0 1 (some (7, 0, 1)) true (scans := 1),
    ← fixture32 "kv_nat32" kvNatProg32 ivLinEnv32 0 1 (some (11, 0, 1)) true (scans := 1),
    ← fixture32 "kv_nat_inl32" kvNatInlProg32 ivLinEnv32 0 1 (some (9, 0, 1)) true (scans := 1),
    ← fixture32 "kv_nat_inl_win32" kvNatInlWinProg32 ivLinEnv32 0 1 (some (9, 0, 1)) true (scans := 1),
    ← fixture32 "kv_mh_inl32" kvMhInlProg32 mhEnv32 0 1 (some (9, 0, 1)) true (scans := 1),
    ← fixture32 "kv_nrm_inl32" kvNrmInlProg32 kvPosEnv32 0 1 (some (9, 0, 1)) true (scans := 1),
    ← fixture32 "kv_l2_inl32" kvL2InlProg32 kvPosEnv32 0 1 (some (9, 0, 1)) true (scans := 1),
    ← fixture32 "kv_nat_qinl32" kvNatQInlProg32 ivLinEnv32 0 1 (some (8, 0, 1)) true (scans := 1),
    ← fixture32 "kv_nat_empty32" kvNatEmptyProg32 ivLinEnv32 0 1 (some (9, 0, 1)) true (scans := 1),
    ← fixture32 "kv_nat_win32" kvNatWinProg32 ivLinEnv32 0 1 (some (11, 0, 1)) true (scans := 1),
    ← fixture32 "kv_nat_zero32" kvNatZeroProg32 ivZeroEnv32 1 1 (some (11, 1, 1)) true (scans := 1),
    ← fixture32 "kv_mh32" kvMhProg32 mhEnv32 0 1 (some (11, 0, 1)) true (scans := 1),
    ← fixture32 "kv_mh_dep32" kvMhDepProg32 mhEnv32 0 1 (some (11, 0, 1)) true (scans := 1),
    ← fixture32 "kv_nrm32" kvNrmProg32 kvPosEnv32 0 1 (some (11, 0, 1)) true (scans := 1),
    ← fixture32 "kv_l232" kvL2Prog32 kvPosEnv32 0 1 (some (11, 0, 1)) true (scans := 1),
    ← fixture32 "kv_nrm_win32" kvNrmWinProg32 kvPosEnv32 0 1 (some (11, 0, 1)) true (scans := 1),
    ← fixture32 "kv_l2_win32" kvL2WinProg32 kvPosEnv32 0 1 (some (11, 0, 1)) true (scans := 1),
    ← (fixture32 "dp_realhist32" dpRealProg32 ivRealEnv32 0 0 (some (4, 0, 0)) true (scans := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← (fixture32 "dp_empty32" dpEmptyProg32 ivRealEnv32 0 0 (some (4, 0, 0)) true (scans := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← (fixture32 "lin_hist32" linHistProg32 ivLinEnv32 0 0 (some (9, 0, 0)) true (scans := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← (fixture32 "dp_segment32" dpSegmentProg32 ivDpEnv32 0 0 (some (2, 0, 0)) true (scans := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← (fixture32 "dp_min_segment32" dpMinSegmentProg32 ivDpMinEnv32 0 0 (some (2, 0, 0)) true (scans := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← (fixture32 "dp_min_realhist32" dpMinRealProg32 ivRealMinEnv32 0 0 (some (4, 0, 0)) true (scans := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← (fixture32 "dp_min_empty32" dpMinEmptyProg32 ivRealMinEnv32 0 0 (some (4, 0, 0)) true (scans := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← fixture32 "gnn_dense32" gnnProg32 gnnEnv32 2 1 (some (12, 2, 1)) true,
    ← fixture32 "gnn_edges32" gnnEdgeProg32 gnnEdgeEnv32 7 0 (some (17, 7, 0)),
    ← fixture32 "moe_dense32" moeProg32 moeEnv32 1 1 (some (6, 1, 1)),
    ← (fixture32 "ssm_diag32" ssmProg32 ssmEnv32 0 0 (some (5, 0, 0)) true (scans := 1)).map
        (·.replace "\"kind\": \"named\"" "\"kind\": \"named\", \"linear_ok\": True"),
    ← fixture32 "scan_postrole32" postRoleProg32
        (env32 [("X", t32 [2] postRoleX), ("G", t32 [2] postRoleG), ("V", t32 [4] postRoleV), ("M", t32 [4] postRoleM)])
        0 0 none true (scans := 1),
    ← fixture32 "transformer_unrolled32" unrolledProg32 unrolledEnv32 2 2 (some (36, 2, 2)) true]

/-! ## Boundary pins: Lean REJECTS domain-violating unary reads (the JAX runtime does not check)

The JAX runtime treats `log(v <= 0)`, `sqrt(v < 0)` and `recip(0)` as an unchecked precondition and
agrees with Lean only where Lean returns ok. These pins observe the Lean side end to end (source ->
prepared plan -> Dense): each violating input returns the typed unary-domain error for that op, in
both precisions. They run on every driver invocation and throw (so the runner fails) if one stops
erroring. -/

def domainOpName : UnaryDomainOp → String
  | .log => "log" | .sqrt => "sqrt" | .recip => "recip"

def domainPins : IO Unit := do
  let okEnv : List (String × Array Float) :=
    [("Pp", unaryPp), ("Qq", unaryQq), ("Tt", unaryTt), ("Rr", unaryRr), ("Nn", unaryNn)]
  let swap (k : String) (v : Array Float) := okEnv.map fun (n, d) => (n, if n == k then v else d)
  let cases : List (String × String × Array Float × String) :=
    [("log of 0.0", "Pp", #[0.25, 0.0, 2.0, 7.5], "log"),
     ("log of -1.0", "Pp", #[0.25, -1.0, 2.0, 7.5], "log"),
     ("sqrt of -4.0", "Qq", #[0.0, 0.25, -4.0, 9.0], "sqrt"),
     ("recip of 0.0", "Rr", #[0.5, -2.0, 0.0, -0.125], "recip")]
  -- The un-violated environment must run (so each error below is caused by the one swapped tensor).
  let sched64 ← scheduled "domain" unaryOpsProg
  let sched32 ← scheduled "domain32" unaryOpsProg32
  let ok64 := env64 (okEnv.map fun (n, d) => (n, t64 [4] d))
  let p64ok ← prepared "domain" sched64 (InputSignature.ofDenseInputs ok64)
  match runPreparedDense p64ok ok64 with
  | .ok _ => pure ()
  | .error e => throw (IO.userError s!"domain pins: the in-domain environment failed: {repr e.cause}")
  for (label, k, v, want) in cases do
    let in64 := env64 ((swap k v).map fun (n, d) => (n, t64 [4] d))
    let p64 ← prepared "domain" sched64 (InputSignature.ofDenseInputs in64)
    match runPreparedDense p64 in64 with
    | .error e => match e.cause with
      | .execution (.unaryDomain op _ _) =>
        unless domainOpName op == want do throw (IO.userError s!"domain pin (binary64) {label}: got op {domainOpName op}")
      | other => throw (IO.userError s!"domain pin (binary64) {label}: wrong error {repr other}")
    | .ok _ => throw (IO.userError s!"domain pin (binary64) {label}: Dense returned ok")
    let in32 := env32 ((swap k v).map fun (n, d) => (n, t32 [4] d))
    let sig32 ← match InputSignature.ofDenseInputs32ForDecls sched32.decls in32 with
      | .ok s => pure s
      | .error e => throw (IO.userError s!"domain pin signature failed: {repr e}")
    let p32 ← prepared "domain32" sched32 sig32
    match runPreparedDense32 p32 in32 with
    | .error e => match e.cause with
      | .execution (.unaryDomain32 op _ _) =>
        unless domainOpName op == want do throw (IO.userError s!"domain pin (binary32) {label}: got op {domainOpName op}")
      | other => throw (IO.userError s!"domain pin (binary32) {label}: wrong error {repr other}")
    | .ok _ => throw (IO.userError s!"domain pin (binary32) {label}: Dense returned ok")
  IO.println "domain pins: log(0.0), log(-1.0), sqrt(-4.0), recip(0.0) are typed unary-domain errors in Dense (binary64 and binary32)"

/-- A guard-false read holds an overflow: the square at (1,0) overflows before the visit to
    (0,1), and the false factor selects the identity, so G[1,2] stays finite. -/
def guardedGrid : TLProgram := tlprog!{ iter r = 3, c = 3
  axis s : ℕ = 3
  G[r,0] := Z[r]
  G[r +1,c +1] := G[s,c] · [s ≤ r] + A[r,c] · A[r,c] }

/-- `guardedGrid` over three scan axes: the square at (1,0,0) overflows at Dense's visit 1, before
    its visit 6 to (0,1,1) reads G[2,1,1] under a false factor, and G[1,2,2] stays finite. -/
def guardedCube : TLProgram := tlprog!{ iter a = 3, b = 3, d = 3
  axis s : ℕ = 3
  G[a,b,0] := Z[a,b]
  G[a +1,b +1,d +1] := G[s,b,d] · [s ≤ a] + A[a,b,d] · A[a,b,d] }

/-- `B[r - 1]` is out of range on the steps `r = 0`, so the squared term is `0` there whatever `A[0,c]` holds. -/
def absentGrid : TLProgram := tlprog!{ iter r = 3, c = 3
  G[r,0] := Z[r]
  G[r +1,c +1] := G[r,c] + A[r,c] · A[r,c] · B[r - 1] }

def multiAxisFixtures (f32 : Bool) : IO (Array String) := do
  let gridInputs (z a : Array Float) := env64
    [("Z", t64 [z.size] z), ("A", t64 [z.size, a.size / z.size] a)]
  let orderInputs (x : Float) := gridInputs #[0,0,0] #[1,1,1,x,1,1,1,1,1]
  let cubeInputs (x : Float) := env64
    [("Z", t64 [3,3] (Array.replicate 9 0)), ("A", t64 [3,3,3] ((Array.replicate 27 1).set! 9 x))]
  let absentInputs (x : Float) := env64
    [("Z", t64 [3] #[1,2,3]), ("A", t64 [3,3] #[1,x,3,4,5,6,7,8,9]), ("B", t64 [3] #[2,3,5])]
  let histInputs := env64
    [("Z", t64 [3] #[1,2,3]), ("A", t64 [3,3] (Array.replicate 9 1)), ("V", t64 [3] #[0,3,-1])]
  let square := tlprog!{ iter r = 3, c = 3
    G[r,0] := Z[r]
    G[r +1,c +1] := G[r,c] + A[r,c] }
  let cases : Array (String × TLProgram × NamedDenseEnv) := #[
    ("grid_order", guardedGrid, orderInputs (if f32 then 1.0e30 else 1.0e200)),
    ("grid_finite", guardedGrid, orderInputs 1),
    ("grid_absent", absentGrid, absentInputs (1.0 / 0.0)),
    ("grid_absent_finite", absentGrid, absentInputs 2),
    ("grid_absent_max", tlprog!{ iter r = 3, c = 3
      G[r,0] := Z[r]
      G[r +1,c +1] := maxreduce(G[r,c] · A[r,c] · B[r - 1]) }, absentInputs (1.0 / 0.0)),
    -- A real reader of a tropical history: `H[0, c]` (weight 0) keeps its infinity, and `H[2, c]`
    -- (weight -1) is not written yet where `s ≤ r` excludes it.
    ("grid_hist_max", tlprog!{ iter r = 3, c = 3
      axis s : ℕ = 3
      H[r,0] := maxreduce(Z[r])
      H[r +1,c +1] := maxreduce(H[r,c] · A[r,c])
      D[r,0] := Z[r]
      D[r +1,c +1] := H[s,c] · [s ≤ r ∧ s > 0] · V[s] }, histInputs),
    ("grid_hist_min", tlprog!{ iter r = 3, c = 3
      axis s : ℕ = 3
      H[r,0] := minreduce(Z[r])
      H[r +1,c +1] := minreduce(H[r,c] · A[r,c])
      D[r,0] := Z[r]
      D[r +1,c +1] := H[s,c] · [s ≤ r ∧ s > 0] · V[s] }, histInputs),
    ("grid_rc6", tlprog!{ iter r = 2, c = 2
      G[r,0] := Z[r]
      G[r +1,c +1] := G[r,c] + A[r,c] }, gridInputs #[0,0] #[1,1,1,1]),
    ("grid_rc8", tlprog!{ iter a = 2, b = 2, d = 2
      G[a,b,0] := S[a,b]
      G[a +1,b +1,d +1] := G[a,b,d] + T[a,b,d] },
      env64 [("S", t64 [2,2] (Array.replicate 4 0)), ("T", t64 [2,2,2] (Array.replicate 8 1))]),
    ("grid_rc10", tlprog!{ iter r = 2, c = 2
      G[r,0] := Z[r]
      G[r +1,c +1] := maxreduce(G[r,c] · W[r,c,k]) },
      env64 [("Z", t64 [2] #[2,5]), ("W", t64 [2,2,2] #[1,3,0,0,0,0,0,0])]),
    ("grid_rc10m", tlprog!{ iter r = 2, c = 2
      G[r,0] := Z[r]
      G[r +1,c +1] := minreduce(G[r,c] · W[r,c,k]) },
      env64 [("Z", t64 [2] #[-2,-5]), ("W", t64 [2,2,2] #[-1,-3,0,0,0,0,0,0])]),
    ("grid_a1", tlprog!{ iter r = 2, c = 3
      G[r,0] := Z[r]
      G[r +1,c +1] := G[r,c] + A[r,c] }, gridInputs #[3,5] #[1,2,4,8,16,32]),
    ("grid_a2", tlprog!{ iter r = 3, c = 2
      G[r,0] := Z[r]
      G[r +1,c +1] := G[r,c] + A[r,c] }, gridInputs #[3,5,7] #[1,2,8,16,32,64]),
    ("grid_a3", square, gridInputs #[1,2,3] #[1,2,3,4,5,6,7,8,9]),
    ("grid_a4", tlprog!{ iter r = 3, c = 3
      G[r,0] := Z[r]
      G[r +1,c +1] := maxreduce(G[r,c] · W[r,c,k]) },
      env64 [("Z", t64 [3] #[1,2,3]), ("W", t64 [3,3,2] ((Array.range 18).map fun i => (i + 1).toFloat))]),
    ("grid_b1", tlprog!{ iter r = 1, c = 3
      G[r,0] := Z[r]
      G[r +1,c +1] := G[r,c] + A[r,c] }, gridInputs #[5] #[1,2,4]),
    ("grid_b2", tlprog!{ iter r = 3, c = 1
      G[r,0] := Z[r]
      G[r +1,c +1] := G[r,c] + A[r,c] }, gridInputs #[3,5,7] #[1,2,4]),
    ("grid_d1", tlprog!{ iter r = 3, c = 3
      S[j,r,0] := X[j,r]
      S[j.,r +1,c +1] := softmax(where r ≤ c)(S[j,r,c]) },
      env64 [("X", t64 [2,3] #[1,2,3,4,5,6])]),
    ("grid3_order", guardedCube, cubeInputs (if f32 then 1.0e30 else 1.0e200)),
    ("grid3_finite", guardedCube, cubeInputs 1),
    ("grid3_distinct", tlprog!{ iter a = 3, b = 4, d = 3
      axis s : ℕ = 3
      G[a,b,0] := Z[a,b]
      G[a +1,b +1,d +1] := G[s,b,d] · [s ≤ a] + A[a,b,d] },
      env64 [("Z", t64 [3,4] ((Array.range 12).map fun i => (2 * i + 1).toFloat)),
             ("A", t64 [3,4,3] ((Array.range 36).map fun i => ((i * 7) % 36 + 1).toFloat / 4))]),
    ("grid3_b", tlprog!{ iter a = 3, b = 1, d = 3
      G[a,b,0] := Z[a,b]
      G[a +1,b +1,d +1] := G[a,b,d] + A[a,b,d] },
      env64 [("Z", t64 [3,1] #[3,5,7]), ("A", t64 [3,1,3] #[1,2,4,8,16,32,64,128,256])]),
    ("grid_mixed", tlprog!{ iter r = 3, c = 3
      G[r,0] := Z[r]
      H[j,r,0] := X[j,r]
      G[r +1,c +1] := G[r,c] + W[j] · H[j,r,c]
      H[j,r +1,c +1] := H[j,r,c] · B[j] + G[r,c] · C[j] },
      env64 [("Z", t64 [3] #[1,-2,3]), ("X", t64 [2,3] #[0.5,-1,2,1.5,-0.25,3]),
             ("W", t64 [2] #[0.75,-0.5]), ("B", t64 [2] #[1.5,-2]), ("C", t64 [2] #[0.25,1])])]
  -- Scans with one scratch scatter in the step block (declared tensors keep their written dtype,
  -- so each precision has its own literal).
  let scatterCases : Array (String × TLProgram × NamedDenseEnv) := #[
    ("grid_scatter", if f32 then tlprog!{ iter r = 3, c = 3
      axis o : ℕ = 4
      axis p : ℕ = 2
      tensor X0(o, r), W1(p, o), V(p), A(r, c)
      tensor G(o, r, c), E(p), Up(o)
      G[o, r, 0] := X0[o, r]
      E[p] := relu(W1[p, o] · G[o, r, c] + A[r, c])
      Up[2 * p] := V[p] · E[p]
      G[o, r +1, c +1] := G[o, r, c] + Up[o] } else tlprog!{ iter r = 3, c = 3
      axis o : ℕ = 4
      axis p : ℕ = 2
      tensor f64 X0(o, r), W1(p, o), V(p), A(r, c)
      tensor f64 G(o, r, c), E(p), Up(o)
      G[o, r, 0] := X0[o, r]
      E[p] := relu(W1[p, o] · G[o, r, c] + A[r, c])
      Up[2 * p] := V[p] · E[p]
      G[o, r +1, c +1] := G[o, r, c] + Up[o] },
      env64 [("X0", t64 [4,3] #[0.5,-1,2,1.5,-0.25,3,-2,0.75,1,4,-3,0.125]),
             ("W1", t64 [2,4] #[1,-0.5,0.25,2,-1,1.5,0.5,-0.75]), ("V", t64 [2] #[2,-3]),
             ("A", t64 [3,3] #[0.1,-0.2,0.3,0.4,-0.5,0.6,0.7,-0.8,0.9])])]
  let render (scatters : Nat) (name : String) (prog : TLProgram) (inputs : NamedDenseEnv) : IO String := do
    if f32 then
      fixture32 (name ++ "32") prog (inputs.map fun _ t => t32 t.shape t.data) (scans := 1)
        (scanScatters := scatters)
    else
      fixtureOfSched64 name (ScanCompileTest.explicitF64Sched (← scheduled name prog)) inputs 0 0 none false 1
        (scanScatters := scatters)
  return (← cases.mapM fun (name, prog, inputs) => render 0 name prog inputs) ++
    (← scatterCases.mapM fun (name, prog, inputs) => render 1 name prog inputs)

end JaxBridge.NonlinSmoke

open JaxBridge.NonlinSmoke in
def main (args : List String) : IO Unit := do
  let out64 := args.head?.getD "generated_evalplan_nonlin_smoke64.py"
  let out32 := (args.drop 1).head?.getD "generated_evalplan_nonlin_smoke32.py"
  domainPins
  let f64s := (← corpus64) ++ (← multiAxisFixtures false)
  let f32s := (← corpus32) ++ (← multiAxisFixtures true)
  IO.FS.writeFile out64
    ("# Generated by EvalPlanNonlinSmoke.lean — do not edit.\nFIXTURES = [\n" ++
      String.intercalate ",\n" f64s.toList ++ "\n]\n")
  IO.FS.writeFile out32
    ("# Generated by EvalPlanNonlinSmoke.lean — do not edit.\nFIXTURES = [\n" ++
      String.intercalate ",\n" f32s.toList ++ "\n]\n")
  IO.println s!"wrote {f64s.size} binary64 fixtures to {out64} and {f32s.size} binary32 to {out32}"
