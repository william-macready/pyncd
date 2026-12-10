import LeanNCD.DSL.Pipeline.StateScatter
import LeanNCD.DSL.Compile

/-! Structural tests for `desugarStateScatter` (scatter into a scan state, slice 1).

Each fixture is a real `tlprog!` program through the production schedule (`compileToScheduled`). The
positive case pins the rewrite: a multi-axis state row becomes a scratch scatter over the original slots
minus the iteration slot plus a plain commit over the state's own declared axes. The negative cases pin
that nothing admitted before moves: a single-axis strided state row, a non-real-sum state, and a program
with no state scatter keep their statements; a user name equal to the generated one forces a longer one.
Values are pinned at the Eval/JAX level by the `state_scatter_*` fixtures in
`experiments/jax_bridge/EvalPlanNonlinSmoke.lean`. -/

namespace LeanNCD.StateScatterTest
open LeanNCD

private def scheduled (p : TLProgram) : Option ScheduledProgram :=
  match p.compileToScheduled.run 0 with
  | .ok sp _ => some sp
  | .error _ _ => none

/-- The recurrence statements of the program's scans. -/
private def recurOf (sp : ScheduledProgram) : List Stmt :=
  (sp.stmts.filterMap fun | .scan _ _ _ r _ => some r | _ => none).flatten

private def declNames (sp : ScheduledProgram) : List String := sp.decls.map Decl.name

private def isScatterTo (n : String) : Stmt → Bool
  | .scatter m _ _ => m == n
  | _ => false

/-- Declared axis names of tensor `n`. -/
private def axesOf (sp : ScheduledProgram) (n : String) : Option (List String) :=
  (sp.decls.find? (·.name == n)).bind fun
    | .tensor _ ax | .typedTensor _ _ ax => some (ax.map (·.name))
    | _ => none

/-- The tensors read by the commit statement into `Z` (the `Z` write that carries an `iterNext` slot). -/
private def commitReads (sp : ScheduledProgram) : Option (List String) :=
  (recurOf sp).findSome? fun
    | .assign m ls r =>
        if m == "Z" && ls.any (fun | .iterNext _ => true | _ => false)
        then some (r.body.terms.flatMap (·.factors.filterMap fun | .read x _ => some x | _ => none))
        else none
    | _ => none

private def slotKinds (s : Stmt) : List String :=
  s.slots.map fun
    | .free _ => "free" | .freeNorm _ => "freeNorm" | .iterAt .. => "iterAt"
    | .iterNext _ => "iterNext" | .affine _ => "affine"

-- Donor: `strideScanProg` (`experiments/jax_bridge/EvalPlanNonlinSmoke.lean`).
/-- A transposed-convolution style write straight into the state: `Z[2*p + k, c, t +1]` names two axes. -/
def upState : TLProgram := tlprog!{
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

/-- The accept-neighbour: a single-axis strided state row (extent `2*3 + 1 + 1 = 8`), native today. -/
def stridedState : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis p : ℕ = 4
  tensor f64 X(o, c), W(f, c), V(f)
  tensor f64 Z(o, c, t), E(p, c)
  Z[o, c, 0] := X[o, c]
  E[p, c] := relu(W[f, c] · Z[2 * p, c, t])
  Z[2 * p + 1, c, t +1] := V[f] · E[p, c]
}

/-- `upState` with a max-plus recurrence: not real-sum, so it is not rewritten. -/
def upStateMax : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis p : ℕ = 4
  axis k : ℕ = 2
  tensor f64 X(o, c), W(f, c), Wt(c, k, f)
  tensor f64 Z(o, c, t), E(p, f)
  Z[o, c, 0] := X[o, c]
  E[p, f] := relu(W[f, c] · Z[2 * p, c, t])
  Z[2 * p + k, c, t +1] := maxreduce(Wt[c, k, f] · E[p, f])
}

/-- `upState` with a user tensor already named `Z__scatter`. -/
def upStateClash : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis p : ℕ = 4
  axis k : ℕ = 2
  tensor f64 X(o, c), W(f, c), Wt(c, k, f), Z__scatter(o)
  tensor f64 Z(o, c, t), E(p, f)
  Z[o, c, 0] := X[o, c]
  E[p, f] := relu(W[f, c] · Z[2 * p, c, t] + Z__scatter[o])
  Z[2 * p + k, c, t +1] := Wt[c, k, f] · E[p, f]
}


/-- `upState` driven only by an external read `U[p, t]`: the scratch would not join the scan, so no rewrite. -/
def extOnly : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis p : ℕ = 4
  axis k : ℕ = 2
  tensor f64 X(o, c), Wt(c, k, f), U(p, f, t)
  tensor f64 Z(o, c, t)
  Z[o, c, 0] := X[o, c]
  Z[2 * p + k, c, t +1] := Wt[c, k, f] · U[p, f, t]
}

-- (a) the rewrite: one scratch scatter, then the plain commit that reads it.
#guard (scheduled upState).any fun sp => ((recurOf sp).filter (isScatterTo "Z__scatter")).length == 1
#guard (scheduled upState).any fun sp => commitReads sp == some ["Z__scatter"]
-- the scratch has the state's axes minus the iteration axis; the scatter keeps the original slots minus iterNext.
#guard (scheduled upState).any fun sp => axesOf sp "Z__scatter" == some ["o", "c"]
#guard (scheduled upState).any fun sp =>
  (recurOf sp).any fun s => isScatterTo "Z__scatter" s && slotKinds s == ["affine", "free"]
-- the commit's slots are (free, free, iterNext) over the state's own axes.
#guard (scheduled upState).any fun sp =>
  (recurOf sp).any fun s => s.lhsName == "Z" && slotKinds s == ["free", "free", "iterNext"]

-- (b) a native single-axis strided state row is untouched: no scratch declared, the write still names `Z` with an affine slot.
#guard (scheduled stridedState).any fun sp => !(declNames sp).any (·.endsWith "__scatter")
#guard (scheduled stridedState).any fun sp =>
  (recurOf sp).any fun s => s.lhsName == "Z" && slotKinds s == ["affine", "free", "iterNext"]

-- (c) a max-plus recurrence is not rewritten: no scratch is declared and the write still names `Z` with the multi-axis slot
-- (the plan compiler then gives it the existing `multiAxisScatterLhs` refusal, pinned by `ScanCompileTest`).
#guard (scheduled upStateMax).any fun sp => !(declNames sp).any (·.endsWith "__scatter")
#guard (scheduled upStateMax).any fun sp =>
  (recurOf sp).any fun s => s.lhsName == "Z" && slotKinds s == ["affine", "free", "iterNext"]

-- (e) a state scatter whose right-hand side reads no scan-dependent name is not rewritten (the scratch would be
-- hoisted out of the scan and `t` contracted, a silent wrong value): no scratch declared, the write still names `Z`.
#guard (scheduled extOnly).any fun sp => !(declNames sp).any (·.endsWith "__scatter")
#guard (scheduled extOnly).any fun sp =>
  (recurOf sp).any fun s => s.lhsName == "Z" && slotKinds s == ["affine", "free", "iterNext"]

-- (d) a user name equal to the generated one forces a longer one.
#guard (scheduled upStateClash).any fun sp =>
  (declNames sp).contains "Z__scatter" && (declNames sp).contains "Z__scatter_"

end LeanNCD.StateScatterTest
