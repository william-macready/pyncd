import LeanNCD.DSL.Compile
import LeanNCD.Eval.Plan.Adapter

/-!
`route` and the plan compiler independently derive affine reads and wiring. This test projects
their structural fields, not payload or extents: route is symbolic and the plan is concrete.
Scatters, bounded writer groups, and scans pin the limits of the correspondence.
-/

namespace LeanNCD.RoutePlanDifferentialTest
open LeanNCD.Eval LeanNCD.Eval.Plan Std

structure Shape where
  cls    : String
  degree : Nat
  reads  : List (Nat × List (List Int) × List Int)
  outs   : List Nat
  deriving BEq, Repr

def identMat (n : Nat) : List (List Int) :=
  (List.range n).map fun r => (List.range n).map fun c => if r == c then 1 else 0

def readOf (r : ReadPlan) : Nat × List (List Int) × List Int :=
  (r.sourceShape.size, r.map.coeffs.toList.map (·.toList), r.map.bias.toList)

def assignShape (cls : String) (a : AssignPlan) (outs : List Nat) : Option Shape :=
  a.terms.toList.head?.bind fun t =>
    if !a.terms.all (fun u => u.iterationShape.size == t.iterationShape.size) then none
    else some {
      cls, degree := t.iterationShape.size, outs
      reads := a.terms.toList.flatMap fun u => u.factors.toList.filterMap fun
        | .read r => some (readOf r)
        | .iverson _ => none }

def readSlots (a : AssignPlan) : List Nat :=
  a.terms.toList.flatMap fun t => t.factors.toList.filterMap fun
    | .read r => some r.sourceSlot
    | .iverson _ => none

def planSteps (rp : RawEvalPlan) : Option (List (Shape × List Nat × List Nat)) :=
  rp.steps.toList.mapM fun
    | .local (.assign a) => do
        let sh ← assignShape "assign" a [a.outputShape.size]
        pure (sh, readSlots a, [a.destinationSlot])
    | .local (.scatter s) => do
        let sh ← assignShape "scatter" s.compute [s.destShape.size]
        pure (sh, readSlots s.compute, [s.compute.destinationSlot])
    | .local (.pointwise p) => some
        ({ cls := "pointwise", degree := p.shape.size
           reads := [(p.shape.size, identMat p.shape.size, List.replicate p.shape.size 0)]
           outs := [p.shape.size] }, [p.sourceSlot], [p.destinationSlot])
    | .local (.axiswise a) => some
        ({ cls := "axiswise", degree := a.shape.size
           reads := [(a.shape.size, identMat a.shape.size, List.replicate a.shape.size 0)]
           outs := [a.shape.size] }, [a.sourceSlot], [a.destinationSlot])
    | .scan _ => none -- Separate base/step blocks have no single-step projection.

def brClass : BrOp → String
  | .contract | .maxreduce | .minreduce => "assign"
  | .scatter => "scatter"
  | .scan | .scanAffine => "scan"
  | .softmax | .normalize | .l2normalize => "axiswise"
  | .relu | .sigmoid | .tanh | .gelu | .leakyrelu => "pointwise"

def routeSteps (tc : ThreadedComposed) : Option (List (Shape × List Wire)) :=
  if tc.steps.length != tc.routing.length then none
  else (tc.steps.zip tc.routing).mapM fun (b, ws) =>
    if b.inputWeaves.length != b.reindexings.length || ws.length != b.inputWeaves.length then none
    else some
      ({ cls := brClass b.op, degree := b.degree.length
         reads := (b.inputWeaves.zip b.reindexings).map fun (w, m) =>
           (weaveRank w, m.coeffs, m.bias)
         outs := b.outputWeaves.map weaveRank }, ws)

/-- Producer step of each read; `none` denotes an external input. -/
def planWiring (ps : List (Shape × List Nat × List Nat)) : List (List (Option Nat)) :=
  ps.zipIdx.map fun ((_, rs, _), i) =>
    rs.map fun s => (ps.zipIdx.find? fun ((_, _, ds), j) =>
      decide (j < i) && ds.contains s).map (·.2)

def routeWiring (rs : List (Shape × List Wire)) : List (List (Option Nat)) :=
  rs.map fun (_, ws) => ws.map fun | .external _ => none | .internal j _ => some j

def inp (xs : List (String × List Nat)) : NamedDenseEnv :=
  xs.foldl (fun m (nm, sh) =>
    m.insert nm ⟨sh, Array.replicate (sh.foldl (· * ·) 1) 1⟩) ({} : NamedDenseEnv)

def scheduled (p : TLProgram) : Option ScheduledProgram :=
  match p.compileToScheduled.run 0 with
  | .ok s _ => some s
  | .error _ _ => none

def prepared (p : TLProgram) (i : NamedDenseEnv) : Option (ScheduledProgram × RawEvalPlan) := do
  let s ← scheduled p
  let pp ← (prepareEvalPlan s (InputSignature.ofDenseInputs i)).toOption
  pure (s, pp.plan.raw)

def compared (p : TLProgram) (i : NamedDenseEnv) :
    Option (List (Shape × List Nat × List Nat) × List (Shape × List Wire)) := do
  let (s, rp) ← prepared p i
  let tc ← match (route s).run 0 with
    | .ok tc _ => some tc
    | .error _ _ => none
  let ps ← planSteps rp
  let rs ← routeSteps tc
  pure (ps, rs)

def agrees (p : TLProgram) (i : NamedDenseEnv) (steps : Nat) : Bool :=
  match compared p i with
  | some (ps, rs) => ps.length == steps && rs.length == steps &&
      ps.map (·.1) == rs.map (·.1) && planWiring ps == routeWiring rs
  | none => false

def matmul : TLProgram := tlprog!{
  axis i : ℕ = 2, j : ℕ = 3, k : ℕ = 4
  tensor f64 A(i, j), B(j, k), C(i, k)
  C[i, k] := A[i, j] · B[j, k]
}
#guard agrees matmul (inp [("A", [2, 3]), ("B", [3, 4])]) 1

def chain : TLProgram := tlprog!{
  axis i : ℕ = 2, j : ℕ = 3, k : ℕ = 4
  tensor f64 A(i, j), B(j, k), Y(i, k), v(k), Z(i)
  Y[i, k] := A[i, j] · B[j, k]
  Z[i] := Y[i, k] · v[k]
}
#guard agrees chain (inp [("A", [2, 3]), ("B", [3, 4]), ("v", [4])]) 2

def reluP : TLProgram := tlprog!{
  axis i : ℕ = 2, j : ℕ = 3
  tensor f64 W(i, j), x(j), H(i)
  H[i] := relu(W[i, j] · x[j])
}
#guard agrees reluP (inp [("W", [2, 3]), ("x", [3])]) 2

def smax : TLProgram := tlprog!{
  axis q : ℕ = 2, s : ℕ = 3
  tensor f64 A(q, s), Y(q, s)
  Y[q, s.] := softmax(A[q, s])
}
#guard agrees smax (inp [("A", [2, 3])]) 2

def convP : TLProgram := tlprog!{
  axis a : ℕ = 4, b : ℕ = 3, k : ℕ
  tensor f64 A(a), B(b), S(k)
  S[a + b] := A[a] · B[b]
}

-- If route is fixed, change this to an equality.
#guard match compared convP (inp [("A", [4]), ("B", [3])]) with
  | some (ps, rs) => match ps, rs with
      | [(p, _, _)], [(r, _)] =>
          p.outs == [1] && r.outs == [0] && { p with outs := r.outs } == r &&
          planWiring ps == routeWiring rs
      | _, _ => false
  | none => false

def shiftRead : TLProgram := tlprog!{
  axis i : ℕ = 3, j : ℕ = 2
  tensor f64 X(i), W(j), Y(i)
  Y[i] := X[i + j] · W[j]
}
#guard agrees shiftRead (inp [("X", [4]), ("W", [2])]) 1

def multiW : TLProgram := tlprog!{
  axis i : ℕ = 3
  tensor f64 A(i), B(i), Y(i)
  Y[i] := A[i]
  Y[i] := B[i]
}
#guard agrees multiW (inp [("A", [3]), ("B", [3])]) 3

def scanP : TLProgram := tlprog!{
  iter l = 3
  tensor f64 G(j, l), X(j), W(j, k)
  G[j, 0] := X[j]
  G[k, l +1] := G[j, l] · W[j, k]
}

-- The plan has positional base/step blocks; route glues their UID axes into one degree.
#guard match prepared scanP (inp [("X", [3]), ("W", [3, 3])]) with
  | some (s, rp) =>
      match rp.steps.toList, (route s).run 0 with
      | [.scan sc], .ok tc _ =>
          match sc.baseBlock.steps.toList, sc.stepBlock.steps.toList, routeSteps tc with
          | [.assign b], [.assign t], some [(r, _)] =>
              match assignShape "assign" b [b.outputShape.size],
                    assignShape "assign" t [t.outputShape.size] with
              | some bs, some ts => r.cls == "scan" && bs.degree == 1 &&
                  ts.degree == 3 && r.degree == 3 && bs != r && ts != r &&
                  ts.reads != r.reads
              | _, _ => false
          | _, _, _ => false
      | _, _ => false
  | none => false

def interleave : TLProgram := tlprog!{
  axis i : ℕ = 2
  axis k : ℕ = 4
  tensor f64 A(i), B(i), S(k)
  S[2*i] := A[i]
  S[2*i + 1] := B[i]
}

def tropical : TLProgram := tlprog!{
  axis i : ℕ = 2
  axis j : ℕ = 1
  axis k : ℕ = 4
  tensor f64 A(i, j), B(i), S(k)
  S[2*i] := maxreduce(A[i, j])
  S[2*i] := B[i]
}

def routeRefusesPlanAccepts (p : TLProgram) (i : NamedDenseEnv) : Bool :=
  match prepared p i with
  | some (s, rp) => rp.steps.size == 3 && match (route s).run 0 with
      | .error (.routeUnsupportedMultiWriter _) _ => true
      | .error _ _ => false
      | .ok _ _ => false
  | none => false

#guard routeRefusesPlanAccepts interleave (inp [("A", [2]), ("B", [2])])
#guard routeRefusesPlanAccepts tropical (inp [("A", [2, 1]), ("B", [2])])

def maskedAttn : TLProgram := tlprog!{
  axis q : ℕ = 3, s : ℕ = 3, d : ℕ = 2
  tensor f64 Q(q, d), K(s, d), A(q, s)
  A[q, s.] := softmax(where s ≤ q)(Q[q, d] · K[s, d])
}
#guard agrees maskedAttn (inp [("Q", [3, 2]), ("K", [3, 2])]) 2

end LeanNCD.RoutePlanDifferentialTest
