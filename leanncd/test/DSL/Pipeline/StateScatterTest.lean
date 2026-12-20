import LeanNCD.DSL.Pipeline.StateScatter
import LeanNCD.DSL.Compile

/-! Structural tests for `desugarStateScatter` (scatter into a scan state, slices 1 and 2: one writer, then several).

Each fixture is a real `tlprog!` program through the production schedule (`compileToScheduled`). The
positive case pins the rewrite: a multi-axis state row becomes a scratch scatter over the original slots
minus the iteration slot plus a plain commit over the state's own declared axes. The negative cases pin
that nothing admitted before moves: a single-axis strided state row, a non-real-sum state, and a program
with no state scatter keep their statements; a user name equal to the generated one forces a longer one.
Values are pinned at the Eval/JAX level by the `state_scatter_*` fixtures in
`jax_emit/EvalPlanNonlinSmoke.lean`. -/

namespace LeanNCD.StateScatterTest
open LeanNCD

private def scheduled (p : TLProgram) : Option ScheduledProgram :=
  match p.compileToScheduled.run 0 with
  | .ok sp _ => some sp
  | .error _ _ => none

/-- The recurrence statements of the program's scans. -/
private def recurOf (sp : ScheduledProgram) : List Stmt :=
  (sp.stmts.filterMap fun | .scan _ _ _ r _ => some r | _ => none).flatten

/-- The scratch names `desugarStateScatter` generated that sit in a scan node's recurrence body, in order; `none` if the
program does not compile as far as that phase (`toFinalized`). -/
private def scratchInBody (p : TLProgram) : Option (List String) :=
  match p.toFinalized.run 0 with
  | .ok sp _ =>
      some ((sp.stmts.flatMap fun | .node n => n.recur | _ => []).map Stmt.lhsName
        |>.filter (fun n => (n.splitOn "__scatter").length > 1))
  | .error _ _ => none

/-- Why the program fails to compile (the `CompileError`, as text); `none` if it compiles to a schedule. -/
private def schedError (p : TLProgram) : Option String :=
  match p.compileToScheduled.run 0 with
  | .ok _ _ => none
  | .error e _ => some ((repr e).pretty 1000)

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

private def aggOf : Stmt → Option AggOp
  | .assign _ _ r | .scatter _ _ r => some r.agg

private def isPredicateDecl (sp : ScheduledProgram) (n : String) : Bool :=
  sp.decls.any fun | .predicate m _ => m == n | _ => false

private def slotKinds (s : Stmt) : List String :=
  s.slots.map fun
    | .free _ => "free" | .freeNorm _ => "freeNorm" | .iterAt .. => "iterAt"
    | .iterNext _ => "iterNext" | .affine _ => "affine"

-- Donor: `strideScanProg` (`jax_emit/EvalPlanNonlinSmoke.lean`).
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

/-- `upState` with a max-plus recurrence: rewritten like the real one (slice 1b), the scratch carrying the
state's sort through its own `agg`. -/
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

/-- `upState` over a `predicate` state (Boolean sort): the scratch is declared `predicate` too. -/
def upStateBool : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis p : ℕ = 4
  axis k : ℕ = 2
  predicate X(o, c), W(f, c), Wt(c, k, f)
  predicate Z(o, c, t), E(p, f)
  Z[o, c, 0] := X[o, c]
  E[p, f] := W[f, c] · Z[2 * p, c, t]
  Z[2 * p + k, c, t +1] := Wt[c, k, f] · E[p, f]
}

/-- `upStateMax` with a NON-neutral sum base: the base votes the real sort, the recurrence max-plus. The
rewrite must NOT fire (a real scratch would feed a max-plus state); the conflict stays a compile error. -/
def upStateMixed : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis p : ℕ = 4
  axis k : ℕ = 2
  tensor f64 X(o, c), W(f, c), Wt(c, k, f), Y(o, c, f)
  tensor f64 Z(o, c, t), E(p, f)
  Z[o, c, 0] := Y[o, c, f] · X[o, c]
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


/-- `upState` driven only by an external read `U[p, t]`: the scratch is placed in the scan body (it is a per-step intermediate there), so it is rewritten. -/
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

-- (c) a max-plus recurrence IS rewritten (slice 1b): one scratch scatter that keeps the recurrence's `max` agg, and a
-- commit that reads it. The state's sort reaches the scratch through that annotation.
#guard (scheduled upStateMax).any fun sp => ((recurOf sp).filter (isScatterTo "Z__scatter")).length == 1
#guard (scheduled upStateMax).any fun sp => commitReads sp == some ["Z__scatter"]
#guard (scheduled upStateMax).any fun sp =>
  (recurOf sp).any fun s => isScatterTo "Z__scatter" s && aggOf s == some .max
-- (c2) a predicate state is rewritten onto a predicate scratch (the sort comes from the declaration).
#guard (scheduled upStateBool).any fun sp => ((recurOf sp).filter (isScatterTo "Z__scatter")).length == 1
#guard (scheduled upStateBool).any fun sp => isPredicateDecl sp "Z__scatter"
-- (c3) a conflicting sort vote (sum base, max recurrence) is NOT rewritten: no scratch is declared and the write still
-- names `Z` with the multi-axis slot, so the program keeps its `scanStateAlgebraMismatch` (reported by the evaluators,
-- pinned in `ScatterSurfaceTest`) rather than a real scratch feeding a max-plus state. The accept neighbour is
-- `upStateMax` above (a neutral base adopts the state's sort).
#guard (scheduled upStateMixed).any fun sp => !(declNames sp).any (·.endsWith "__scatter")
#guard (scheduled upStateMixed).any fun sp =>
  (recurOf sp).any fun s => s.lhsName == "Z" && slotKinds s == ["affine", "free", "iterNext"]
-- (e) a state scatter whose right-hand side reads no scan-dependent name IS rewritten, its scratch placed in the scan body (the
-- rewrite runs after `finalizeScans`, so nothing can hoist it out and contract `t`). Values are pinned in
-- `ScatterSurfaceTest` (`extOnly`).
#guard (scheduled extOnly).any fun sp => ((recurOf sp).filter (isScatterTo "Z__scatter")).length == 1
#guard (scheduled extOnly).any fun sp => commitReads sp == some ["Z__scatter"]
-- the scratch is in the body whether or not it reads the state.
#guard scratchInBody extOnly == some ["Z__scatter"]
#guard scratchInBody upState == some ["Z__scatter"]

-- (d) a user name equal to the generated one forces a longer one.
#guard (scheduled upStateClash).any fun sp =>
  (declNames sp).contains "Z__scatter" && (declNames sp).contains "Z__scatter_"

/-! ### Several recurrence writers to one state (slice 2)

The group of recurrence writers of one state is rewritten as a unit: each writer that cannot be a commit TERM
gets its own scratch (`Z__scatter`, `Z__scatter2`, ...), and ONE commit, placed after the last writer, reads
the scratches and carries the terms of the identity-row linear writers. -/

/-- Writers in the order (multi-axis scatter, identity-row carry, strided single-axis row): the carry becomes a
commit TERM, the other two get a scratch each, and the commit goes where the LAST writer was. -/
def groupCarry : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  tensor f64 Z(o, t), X(o), A(p, k), B(q)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := A[p, k] · Z[p, t]
  Z[o, t +1] := Z[o, t]
  Z[2 * q, t +1] := B[q] · Z[2 * q + 1, t]
}

/-- The state's recurrence writes (those carrying an `iterNext` slot), in schedule order. -/
private def zWrites (sp : ScheduledProgram) : List Stmt :=
  (recurOf sp).filter fun s => s.lhsName == "Z" && s.slots.any (fun | .iterNext _ => true | _ => false)

/-- Position of the first recurrence statement satisfying `f`. -/
private def posOf (sp : ScheduledProgram) (f : Stmt → Bool) : Option Nat :=
  (recurOf sp).findIdx? f

-- one scratch per non-term writer, in writer order; the carry gets none.
#guard (scheduled groupCarry).any fun sp =>
  (declNames sp).filter (·.endsWith "__scatter") == ["Z__scatter"] &&
  (declNames sp).contains "Z__scatter2" && !(declNames sp).contains "Z__scatter3"
#guard (scheduled groupCarry).any fun sp =>
  ((recurOf sp).filter (isScatterTo "Z__scatter")).length == 1 &&
  ((recurOf sp).filter (isScatterTo "Z__scatter2")).length == 1
-- exactly ONE recurrence write to Z remains: the commit (slots free, iterNext), summing the scratch, the carry term and the
-- second scratch in WRITER order, in the state's sort (`sum`).
#guard (scheduled groupCarry).any fun sp => (zWrites sp).length == 1
#guard (scheduled groupCarry).any fun sp =>
  (zWrites sp).all fun s => slotKinds s == ["free", "iterNext"] && aggOf s == some .sum
#guard (scheduled groupCarry).any fun sp => commitReads sp == some ["Z__scatter", "Z", "Z__scatter2"]
-- the commit goes AFTER both scratches (after the last writer), and the scratches keep their writers' order.
#guard (scheduled groupCarry).any fun sp =>
  match posOf sp (isScatterTo "Z__scatter"), posOf sp (isScatterTo "Z__scatter2"),
        posOf sp (fun s => s.lhsName == "Z" && slotKinds s == ["free", "iterNext"]) with
  | some a, some b, some c => a < b && b < c
  | _, _, _ => false

/-- A max-plus group: the commit carries the state's sort (`max`), so the uncovered cells fold under `max`. -/
def groupMax : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  tensor f64 Z(o, t), X(o), A(p, k), B(q)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := maxreduce(A[p, k] · Z[p, t])
  Z[2 * q + 1, t +1] := maxreduce(B[q] · Z[q, t])
}
#guard (scheduled groupMax).any fun sp => (zWrites sp).length == 1
#guard (scheduled groupMax).any fun sp => (zWrites sp).all fun s => aggOf s == some .max
#guard (scheduled groupMax).any fun sp => commitReads sp == some ["Z__scatter", "Z__scatter2"]
#guard (scheduled groupMax).any fun sp =>
  (recurOf sp).all fun s => !(isScatterTo "Z__scatter" s || isScatterTo "Z__scatter2" s) || aggOf s == some .max

/-- A min-plus group: the commit's annotation is `min`. -/
def groupMin : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  tensor f64 Z(o, t), X(o), A(p, k), B(q)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := minreduce(A[p, k] · Z[p, t])
  Z[2 * q + 1, t +1] := minreduce(B[q] · Z[q, t])
}
#guard (scheduled groupMin).any fun sp => (zWrites sp).all fun s => aggOf s == some .min
#guard (scheduled groupMin).any fun sp => (zWrites sp).length == 1

/-- A NONLINEAR identity-row writer is never a commit term (the nonlinearity would wrap the whole commit):
it goes through a plain scratch, so the commit reads two scratches and no `Z` term. -/
def groupNonlin : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f64 Z(o, t), X(o), A(p, k), Y(o, g)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := A[p, k] · Z[p, t]
  Z[o, t +1] := relu(Y[o, g] · Z[g, t])
}
#guard (scheduled groupNonlin).any fun sp => commitReads sp == some ["Z__scatter", "Z__scatter2"]
#guard (scheduled groupNonlin).any fun sp => (zWrites sp).length == 1
-- the plain scratch keeps the writer's slot (a `free` axis, not a scatter) and its nonlinearity.
#guard (scheduled groupNonlin).any fun sp =>
  (recurOf sp).any fun s => s.lhsName == "Z__scatter2" && slotKinds s == ["free"] && s.nonlinOf != .identity

/-- Identity-row linear writers merge as commit TERMS, including an EXTERNAL-only one (`U`) and a contraction
(`Y[o, g] · Z[g, t]`): only the scatter writer gets a scratch. -/
def groupTerms : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f64 Z(o, t), X(o), A(p, k), Y(o, g), U(o, t)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := A[p, k] · Z[p, t]
  Z[o, t +1] := U[o, t]
  Z[o, t +1] := Y[o, g] · Z[g, t]
}
#guard (scheduled groupTerms).any fun sp => (declNames sp).filter (·.endsWith "__scatter") == ["Z__scatter"]
#guard (scheduled groupTerms).any fun sp => (zWrites sp).length == 1
#guard (scheduled groupTerms).any fun sp => commitReads sp == some ["Z__scatter", "U", "Y", "Z"]

/-- A mixed-sort group (a max-plus scatter and a SUM contraction) is not rewritten: the conflict keeps its
`scanStateAlgebraMismatch` rather than being averaged. -/
def groupMixed : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f64 Z(o, t), X(o), A(p, k), Y(o, g)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := maxreduce(A[p, k] · Z[p, t])
  Z[o, t +1] := Y[o, g] · Z[g, t]
}
#guard (scheduled groupMixed).any fun sp => !(declNames sp).any (·.endsWith "__scatter")
#guard (scheduled groupMixed).any fun sp => (zWrites sp).length == 2

/-- An EXTERNAL-only scatter writer in a group: its scratch sits in the scan body like any other, so the group is
rewritten as a unit: two scratches, one commit. -/
def groupExtScatter : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  tensor f64 Z(o, t), X(o), A(p, k), V(p, k, t)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := A[p, k] · Z[p, t]
  Z[p + k, t +1] := V[p, k, t]
}
#guard (scheduled groupExtScatter).any fun sp => commitReads sp == some ["Z__scatter", "Z__scatter2"]
#guard (scheduled groupExtScatter).any fun sp => (zWrites sp).length == 1
#guard scratchInBody groupExtScatter == some ["Z__scatter", "Z__scatter2"]

/-- A NONLINEAR external-only identity-row writer needs a plain scratch (never a commit term); the scratch stays
inside the scan. -/
def groupExtNonlin : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f64 Z(o, t), X(o), A(p, k), U(o, t)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := A[p, k] · Z[p, t]
  Z[o, t +1] := relu(U[o, t])
}
#guard (scheduled groupExtNonlin).any fun sp => commitReads sp == some ["Z__scatter", "Z__scatter2"]
#guard (scheduled groupExtNonlin).any fun sp => (zWrites sp).length == 1
#guard scratchInBody groupExtNonlin == some ["Z__scatter", "Z__scatter2"]

/-- Two identity-row TERM writers and NO writer that needs a scratch (a carry plus an external read): the group still triggers,
since both backends refuse two recurrence writers to one state (`duplicateStateResult`) and top-level collection sums them. No scratch is
needed (every writer is a commit term): the writers merge into ONE commit reading the carry's terms, then the external's, in writer order. -/
def groupNoTrigger : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f64 Z(o, t), X(o), U(o, t)
  Z[o, 0] := X[o]
  Z[o, t +1] := Z[o, t]
  Z[o, t +1] := U[o, t]
}
#guard (scheduled groupNoTrigger).any fun sp => !(declNames sp).any (·.endsWith "__scatter")
#guard (scheduled groupNoTrigger).any fun sp => (zWrites sp).length == 1
#guard (scheduled groupNoTrigger).any fun sp => commitReads sp == some ["Z", "U"]
#guard (scheduled groupNoTrigger).any fun sp => (zWrites sp).all fun s => slotKinds s == ["free", "iterNext"] && aggOf s == some .sum
-- no scratch at all
#guard scratchInBody groupNoTrigger == some []

/-- A LONE identity-row writer is not a group: nothing about it moves (one write, no scratch). -/
def loneTerm : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f64 Z(o, t), X(o), U(o, t)
  Z[o, 0] := X[o]
  Z[o, t +1] := Z[o, t] + U[o, t]
}
#guard (scheduled loneTerm).any fun sp => !(declNames sp).any (·.endsWith "__scatter")
#guard (scheduled loneTerm).any fun sp => commitReads sp == some ["Z", "U"]

/-- Terms-only groups fold in the state's own sort: two `maxreduce` writers merge into one `max` commit, two `minreduce` into one `min`. -/
def groupTermsMax : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  tensor f64 Z(o, t), X(o), M1(o), U(o, t)
  Z[o, 0] := X[o]
  Z[o, t +1] := maxreduce(M1[o] · Z[o, t])
  Z[o, t +1] := maxreduce(U[o, t])
}
#guard (scheduled groupTermsMax).any fun sp => !(declNames sp).any (·.endsWith "__scatter")
#guard (scheduled groupTermsMax).any fun sp => (zWrites sp).length == 1
#guard (scheduled groupTermsMax).any fun sp => (zWrites sp).all fun s => aggOf s == some .max
#guard (scheduled groupTermsMax).any fun sp => commitReads sp == some ["M1", "Z", "U"]

/-- A mixed-sort identity-row pair (a SUM contraction and a `maxreduce` contraction, both voting) is not rewritten: the vote conflict keeps
`scanStateAlgebraMismatch` (raised by the backends), as for every other mixed group. (A writer that reduces nothing, a plain carry or a `maxreduce` over no axis, is
sort-NEUTRAL and abstains: carry + `maxreduce(U[o, t])` is a max group.) -/
def groupTermsMixed : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  tensor f64 Z(o, t), X(o), Y(o, g), W(o, h)
  Z[o, 0] := X[o]
  Z[o, t +1] := Y[o, g] · Z[g, t]
  Z[o, t +1] := maxreduce(W[o, h] · Z[h, t])
}
#guard (scheduled groupTermsMixed).any fun sp => !(declNames sp).any (·.endsWith "__scatter")
#guard (scheduled groupTermsMixed).any fun sp => (zWrites sp).length == 2

/-- A Boolean group with a default-sum NON-neutral base: every writer votes `bool` (a `predicate` destination), so both
scatters are rewritten onto `predicate` scratches and one commit. (A `maxreduce` into a `predicate` destination is
itself a compile error, `predicateAgg`, so the slice-1b gap "Boolean state with a `maxreduce` recurrence and a sum
base is not rewritten" is unreachable from the surface; the vote swap changes nothing observable there.) -/
def groupBool : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 6
  predicate Z(o, t), X(o), Y(o, f), A(p, k), B(q)
  Z[o, 0] := Y[o, f] · X[o]
  Z[3 * p + k, t +1] := A[p, k] · Z[p, t]
  Z[2 * q + 1, t +1] := B[q] · Z[q, t]
}
#guard (scheduled groupBool).any fun sp => isPredicateDecl sp "Z__scatter" && isPredicateDecl sp "Z__scatter2"
#guard (scheduled groupBool).any fun sp => (zWrites sp).length == 1
#guard (scheduled groupBool).any fun sp => commitReads sp == some ["Z__scatter", "Z__scatter2"]

/-- A writer that places the iteration slot DIFFERENTLY from the first writer's (`Z[t +1, o]` against `Z[., t +1]`) cannot share
the commit's slots: the whole group is left as written. -/
def groupSwapped : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  tensor f64 Z(o, t), X(o), A(p, k)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := A[p, k] · Z[p, t]
  Z[t +1, o] := Z[o, t]
}
#guard (scheduled groupSwapped).any fun sp => !(declNames sp).any (·.endsWith "__scatter")
#guard (scheduled groupSwapped).any fun sp => (zWrites sp).length == 2

/-- An identity-looking writer over a DIFFERENT axis (`Z[q, t +1]`, `q` is not the declared `o`) is not an identity row: it
goes through a scratch, since as a commit term its `q` would be contracted instead of placed. -/
def groupOtherAxis : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  tensor f64 Z(o, t), X(o), A(p, k), B(q)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := A[p, k] · Z[p, t]
  Z[q, t +1] := B[q] · Z[q, t]
}
#guard (scheduled groupOtherAxis).any fun sp => commitReads sp == some ["Z__scatter", "Z__scatter2"]

/-! ### The repeated-axis state row (slice 3)

A state row whose slots (the iteration slot aside) repeat an axis, `Z[j, j, t +1]` or `Z[2 * j, j, t +1]`, is a diagonal
placement the native state path cannot take, so it triggers the rewrite exactly like a multi-axis row. -/

/-- A diagonal state row. -/
def diagState : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  axis d : ℕ = 2
  tensor f64 Z(o, d, t), X(o, d), V(j)
  Z[o, d, 0] := X[o, d]
  Z[j, j, t +1] := V[j] · Z[j, j, t]
}
#guard (scheduled diagState).any fun sp => ((recurOf sp).filter (isScatterTo "Z__scatter")).length == 1
#guard (scheduled diagState).any fun sp => commitReads sp == some ["Z__scatter"]
-- the scratch has the state's axes minus the iteration axis and keeps both repeated slots; the commit is over the state's own axes.
#guard (scheduled diagState).any fun sp => axesOf sp "Z__scatter" == some ["o", "d"]
#guard (scheduled diagState).any fun sp =>
  (recurOf sp).any fun s => isScatterTo "Z__scatter" s && slotKinds s == ["free", "free"]
#guard (scheduled diagState).any fun sp =>
  (zWrites sp).all fun s => slotKinds s == ["free", "free", "iterNext"]
#guard scratchInBody diagState == some ["Z__scatter"]

/-- A strided-and-repeated row (`2 * j` beside `j`). -/
def diagStrided : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis d : ℕ = 2
  tensor f64 Z(o, d, t), X(o, d), V(j)
  Z[o, d, 0] := X[o, d]
  Z[2 * j, j, t +1] := V[j] · Z[2 * j, j, t]
}
#guard (scheduled diagStrided).any fun sp =>
  (recurOf sp).any fun s => isScatterTo "Z__scatter" s && slotKinds s == ["affine", "free"]
#guard (scheduled diagStrided).any fun sp => commitReads sp == some ["Z__scatter"]

/-- A diagonal row driven only by an external tensor: rewritten AND marked. -/
def diagExt : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  axis d : ℕ = 2
  tensor f64 Z(o, d, t), X(o, d), U(j, t)
  Z[o, d, 0] := X[o, d]
  Z[j, j, t +1] := U[j, t]
}
#guard scratchInBody diagExt == some ["Z__scatter"]
#guard (scheduled diagExt).any fun sp => commitReads sp == some ["Z__scatter"]

/-- A diagonal writer beside an identity-row carry: the carry stays a commit TERM, the diagonal gets the scratch. -/
def diagGroup : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  axis d : ℕ = 2
  tensor f64 Z(o, d, t), X(o, d), V(j)
  Z[o, d, 0] := X[o, d]
  Z[j, j, t +1] := V[j] · Z[j, j, t]
  Z[o, d, t +1] := Z[o, d, t]
}
#guard (scheduled diagGroup).any fun sp => commitReads sp == some ["Z__scatter", "Z"]
#guard (scheduled diagGroup).any fun sp => (zWrites sp).length == 1

/-- A scratch that reads only the capture of ANOTHER scan (`S` runs over `u`) and the external `U[p, t]`: it depends on `u`, not on this
state's iteration axis `t`. It sits in `Z`'s scan body (the rewrite runs after `finalizeScans`), so `t` is bound per step and the
program compiles; run before `finalizeScans` it spanned two scan components and was refused. Values are pinned in
`ScatterSurfaceTest` (`crossScanValues`). -/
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
#guard scratchInBody crossScan == some ["Z__scatter"]
#guard schedError crossScan == none

/-- A look-ahead read (`U[j, t + 1]`, `Z[j, j, t + 1]`) is a `causalityViolation` that `finalizeScans` reports for a state recurrence only, never
for a per-step intermediate. The rewrite turns the writer into an intermediate, so causality must be checked BEFORE it runs: `finalizeScans`
(which precedes the rewrite) refuses these on the recurrence as written. -/
def aheadDiag : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  axis d : ℕ = 2
  tensor f64 Z(o, d, t), X(o, d), U(j, t)
  Z[o, d, 0] := X[o, d]
  Z[j, j, t +1] := U[j, t + 1]
}
def aheadMulti : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis p : ℕ = 2
  axis k : ℕ = 2
  tensor f64 Z(o, t), X(o), U(p, t)
  Z[o, 0] := X[o]
  Z[2 * p + k, t +1] := U[p, t + 1]
}
def aheadState : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  axis d : ℕ = 2
  tensor f64 Z(o, d, t), X(o, d), V(j)
  Z[o, d, 0] := X[o, d]
  Z[j, j, t +1] := V[j] · Z[j, j, t + 1]
}
#guard schedError aheadDiag == some "LeanNCD.CompileError.causalityViolation \"Z\""
#guard schedError aheadMulti == some "LeanNCD.CompileError.causalityViolation \"Z\""
#guard schedError aheadState == some "LeanNCD.CompileError.causalityViolation \"Z\""
#guard scratchInBody aheadDiag == none
/-- C9: the same, for a STATE read at a scaled index (`Z[p, 2 * t + 1]`): the checked plan refuses it, so the front end must too, and
the rewrite must not have run (the error would then name the generated scratch). -/
def aheadScaled : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis p : ℕ = 2
  axis k : ℕ = 2
  tensor f64 Z(o, t), X(o), V(p, k)
  Z[o, 0] := X[o]
  Z[2 * p + k, t +1] := V[p, k] · Z[p, 2 * t + 1]
}
#guard schedError aheadScaled == some "LeanNCD.CompileError.causalityViolation \"Z\""
#guard scratchInBody aheadScaled == none

/-! ### A hand-written per-step intermediate that reads its iteration axis ahead

`finalizeScans` checked `readsIterAhead` on state recurrences only, so a per-step INTERMEDIATE (a non-iteration statement folded into the
recurrence body) with a look-ahead read compiled; the rewrite above is one way to produce such a statement, a user can also write one. -/

/-- An intermediate reading the external `U` ahead. -/
def handAheadExt : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  tensor f64 Z(o, t), X(o), U(o, t), E(o)
  Z[o, 0] := X[o]
  E[o] := U[o, t + 1] · Z[o, t]
  Z[o, t +1] := E[o]
}
/-- An intermediate reading the STATE ahead. -/
def handAheadState : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  tensor f64 Z(o, t), X(o), E(o)
  Z[o, 0] := X[o]
  E[o] := Z[o, t + 1]
  Z[o, t +1] := E[o]
}
/-- The accept neighbour: the same intermediate reading the CURRENT step. -/
def handNow : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  tensor f64 Z(o, t), X(o), U(o, t), E(o)
  Z[o, 0] := X[o]
  E[o] := U[o, t] · Z[o, t]
  Z[o, t +1] := E[o]
}
#guard schedError handAheadExt == some "LeanNCD.CompileError.causalityViolation \"E\""
#guard schedError handAheadState == some "LeanNCD.CompileError.causalityViolation \"E\""
#guard schedError handNow == none
/-- Scope: a POST-scan statement (it ranges over the scan axis as an ordinary axis, fed by no recurrence) may read the state ahead. -/
def handPost : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  tensor f64 Z(o, t), X(o), D(o, t)
  Z[o, 0] := X[o]
  Z[o, t +1] := Z[o, t]
  D[o, t] := Z[o, t + 1]
}
#guard schedError handPost == none

/-! ### A zero coefficient names no axis

`0 * j + k` is an `.affine` slot whose net coefficient on `j` is zero, so it places only `k`: `Z[0 * j + k, j, t +1]` does NOT repeat an axis
(the slots place `k` and `j`). `slotsPlacedUids` drops zero-coefficient axes, as the plan's `scanPlacementUids` does, so the row is
no diagonal and keeps the native state path. Values are pinned in `ScatterSurfaceTest` (`zeroCoeffRow`). -/
def zeroCoeff : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  axis d : ℕ = 2
  tensor f64 Z(o, d, t), X(o, d), V(j, k)
  Z[o, d, 0] := X[o, d]
  Z[0 * j + k, j, t +1] := V[j, k] · Z[k, j, t]
}
#guard (scheduled zeroCoeff).any fun sp => !(declNames sp).any (·.endsWith "__scatter")
#guard (scheduled zeroCoeff).any fun sp => (zWrites sp).any fun s => slotKinds s == ["affine", "free", "iterNext"]
#guard scratchInBody zeroCoeff == some []

/-! ### Several SINGLE-axis recurrence writers to one state (the group trigger)

A carry plus shifted (strided, constant) single-axis rows, or a nonlinear writer beside a strided one, has no multi-axis or
repeated-axis row, yet both backends refuse a state with two recurrence writers (`duplicateStateResult`). The group
is rewritten when it has at least TWO recurrence writers (a group of identity-row term writers alone, `groupNoTrigger`, merges into one commit
with no scratch). A lone shifted row stays native (`stridedState`). -/

/-- CTC-style: a carry and two shifted rows (shift 1 and 2) into one state. The carry is a commit term; each shifted row gets a scratch. -/
def shiftGroup : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  tensor f64 Z(o, t), X(o), E(o, t), M1(q), M2(r)
  Z[o, 0] := X[o]
  Z[o, t +1] := E[o, t] · Z[o, t]
  Z[1 * q + 1, t +1] := M1[q] · E[1 * q + 1, t] · Z[q, t]
  Z[1 * r + 2, t +1] := M2[r] · E[1 * r + 2, t] · Z[r, t]
}
#guard (scheduled shiftGroup).any fun sp => (declNames sp).filter (·.endsWith "__scatter") == ["Z__scatter"]
#guard (scheduled shiftGroup).any fun sp => (declNames sp).contains "Z__scatter2" && !(declNames sp).contains "Z__scatter3"
#guard (scheduled shiftGroup).any fun sp => (zWrites sp).length == 1
#guard (scheduled shiftGroup).any fun sp =>
  (zWrites sp).all fun s => slotKinds s == ["free", "iterNext"] && aggOf s == some .sum
-- commit reads: the carry's terms first (writer order), then the two scratches
#guard (scheduled shiftGroup).any fun sp => commitReads sp == some ["E", "Z", "Z__scatter", "Z__scatter2"]
#guard (scheduled shiftGroup).any fun sp =>
  match posOf sp (isScatterTo "Z__scatter"), posOf sp (isScatterTo "Z__scatter2"),
        posOf sp (fun s => s.lhsName == "Z" && slotKinds s == ["free", "iterNext"]) with
  | some a, some b, some c => a < b && b < c
  | _, _, _ => false
#guard scratchInBody shiftGroup == some ["Z__scatter", "Z__scatter2"]

/-- Max-plus: carry plus a shifted row, the commit carrying `max`. -/
def shiftGroupMax : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  tensor f64 Z(o, t), X(o), E(o, t), M1(q)
  Z[o, 0] := X[o]
  Z[o, t +1] := maxreduce(E[o, t] · Z[o, t])
  Z[1 * q + 1, t +1] := maxreduce(M1[q] · Z[q, t])
}
#guard (scheduled shiftGroupMax).any fun sp => (zWrites sp).length == 1
#guard (scheduled shiftGroupMax).any fun sp => (zWrites sp).all fun s => aggOf s == some .max
#guard (scheduled shiftGroupMax).any fun sp => commitReads sp == some ["E", "Z", "Z__scatter"]
#guard (scheduled shiftGroupMax).any fun sp =>
  (recurOf sp).all fun s => !isScatterTo "Z__scatter" s || aggOf s == some .max

/-- Min-plus. -/
def shiftGroupMin : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  tensor f64 Z(o, t), X(o), E(o, t), M1(q)
  Z[o, 0] := X[o]
  Z[o, t +1] := minreduce(E[o, t] · Z[o, t])
  Z[1 * q + 1, t +1] := minreduce(M1[q] · Z[q, t])
}
#guard (scheduled shiftGroupMin).any fun sp => (zWrites sp).length == 1
#guard (scheduled shiftGroupMin).any fun sp => (zWrites sp).all fun s => aggOf s == some .min

/-- Boolean: both rows `predicate`, the scratch a `predicate` declaration. -/
def shiftGroupBool : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  predicate Z(o, t), X(o), E(o, t), M1(q)
  Z[o, 0] := X[o]
  Z[o, t +1] := E[o, t] · Z[o, t]
  Z[1 * q + 1, t +1] := M1[q] · Z[q, t]
}
#guard (scheduled shiftGroupBool).any fun sp => isPredicateDecl sp "Z__scatter"
#guard (scheduled shiftGroupBool).any fun sp => (zWrites sp).length == 1
#guard (scheduled shiftGroupBool).any fun sp => commitReads sp == some ["E", "Z", "Z__scatter"]

/-- A nonlinear identity-row writer beside a strided one: both get a plain scratch, and the nonlinearity wraps the scratch only. -/
def shiftNonlin : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  tensor f64 Z(o, t), X(o), Y(o, g), B(q)
  Z[o, 0] := X[o]
  Z[o, t +1] := relu(Y[o, g] · Z[g, t])
  Z[2 * q + 1, t +1] := B[q] · Z[q, t]
}
#guard (scheduled shiftNonlin).any fun sp => commitReads sp == some ["Z__scatter", "Z__scatter2"]
#guard (scheduled shiftNonlin).any fun sp => (zWrites sp).length == 1
#guard (scheduled shiftNonlin).any fun sp =>
  (recurOf sp).any fun s => s.lhsName == "Z__scatter" && slotKinds s == ["free"] && s.nonlinOf != .identity
#guard (scheduled shiftNonlin).any fun sp =>
  (recurOf sp).any fun s => s.lhsName == "Z__scatter2" && slotKinds s == ["affine"] && s.nonlinOf == .identity

/-- An EXTERNAL-only shifted writer in the group: its scratch reads no scan state and stays in the scan body. -/
def shiftExt : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  tensor f64 Z(o, t), X(o), E(o, t), U(q, t)
  Z[o, 0] := X[o]
  Z[o, t +1] := E[o, t] · Z[o, t]
  Z[1 * q + 1, t +1] := U[q, t]
}
#guard (scheduled shiftExt).any fun sp => commitReads sp == some ["E", "Z", "Z__scatter"]
#guard (scheduled shiftExt).any fun sp => (zWrites sp).length == 1
#guard scratchInBody shiftExt == some ["Z__scatter"]

/-- A sort-NEUTRAL shifted writer (a bare state read) in a max-plus group: its scratch must carry the state's `max` explicitly. -/
def shiftNeutral : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 7
  tensor f64 Z(o, t), X(o), E(o, t)
  Z[o, 0] := X[o]
  Z[o, t +1] := maxreduce(E[o, t] · Z[o, t])
  Z[2 * q + 1, t +1] := Z[q, t]
}
#guard (scheduled shiftNeutral).any fun sp => (zWrites sp).length == 1
#guard (scheduled shiftNeutral).any fun sp => (zWrites sp).all fun s => aggOf s == some .max
#guard (scheduled shiftNeutral).any fun sp =>
  (recurOf sp).any fun s => s.lhsName == "Z__scatter" && aggOf s == some .max

/-- A mixed-sort shift group (a max-plus shifted row and a SUM carry) is left as written, keeping `scanStateAlgebraMismatch`. -/
def shiftMixed : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  tensor f64 Z(o, t), X(o), E(o, t), M1(q)
  Z[o, 0] := X[o]
  Z[o, t +1] := E[o, t] · Z[o, t]
  Z[1 * q + 1, t +1] := maxreduce(M1[q] · Z[q, t])
}
#guard (scheduled shiftMixed).any fun sp => !(declNames sp).any (·.endsWith "__scatter")
#guard (scheduled shiftMixed).any fun sp => (zWrites sp).length == 2

/-- A group whose carry is a look-ahead writer is refused (`causalityViolation`) by `finalizeScans`, before the rewrite runs. -/
def shiftAhead : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 5
  tensor f64 Z(o, t), X(o), E(o, t), M1(q)
  Z[o, 0] := X[o]
  Z[o, t +1] := E[o, t] · Z[o, t]
  Z[1 * q + 1, t +1] := M1[q] · Z[q, t + 1]
}
#guard schedError shiftAhead == some "LeanNCD.CompileError.causalityViolation \"Z\""

/-! ### A SOURCE-FREE affine slot leaves the whole group as written (`rewriteGroup`'s guard)

`Z[0 * j, t +1]` / `Z[0 * j + 2, t +1]` / `Z[0 * j + 0 * k, t +1]` is an `.affine` slot, not a constant `[=n]`, whose net coefficients are all zero: it names no source axis.
The reference refuses such a row (`names no source axis`) and the plan refuses it (`scanWriteRowNotAdmitted`), so a group holding one is LEFT
AS WRITTEN (no scratch, both recurrence writers kept) and both backends refuse it as `duplicateStateResult`, as before the group trigger.
Rewriting it made the plans accept a program the reference refuses. A constant row `Z[=0, t +1]` is a different slot (`.affine (.const 0)`,
class `.constant`) and still merges. Values in `ScatterSurfaceTest`. -/

/-- A carry plus a source-free `0 * j` row: left whole. -/
def srcFreeZero : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f64 Z(o, t), X(o), V(j)
  Z[o, 0] := X[o]
  Z[o, t +1] := Z[o, t]
  Z[0 * j, t +1] := V[j]
}
#guard (scheduled srcFreeZero).any fun sp => !(declNames sp).any (·.endsWith "__scatter")
#guard (scheduled srcFreeZero).any fun sp => (zWrites sp).length == 2

/-- The same with a bias, `0 * j + 2` (an `.affine` slot with a constant offset but still no axis, so NOT the constant slot `[=n]`). -/
def srcFreeBias : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f64 Z(o, t), X(o), V(j)
  Z[o, 0] := X[o]
  Z[o, t +1] := Z[o, t]
  Z[0 * j + 2, t +1] := V[j]
}
#guard (scheduled srcFreeBias).any fun sp => !(declNames sp).any (·.endsWith "__scatter")
#guard (scheduled srcFreeBias).any fun sp => (zWrites sp).length == 2

/-- Several axes, every coefficient zero (`0 * j + 0 * k`): ALL net coefficients must be zero, not only the first axis's. -/
def srcFreeTwo : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f64 Z(o, t), X(o), V(j, k)
  Z[o, 0] := X[o]
  Z[o, t +1] := Z[o, t]
  Z[0 * j + 0 * k, t +1] := V[j, k]
}
#guard (scheduled srcFreeTwo).any fun sp => !(declNames sp).any (·.endsWith "__scatter")
#guard (scheduled srcFreeTwo).any fun sp => (zWrites sp).length == 2

/-- The source-free writer is the FIRST of the group (the guard must look at every writer, not only the first). -/
def srcFreeFirst : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f64 Z(o, t), X(o), V(j)
  Z[o, 0] := X[o]
  Z[0 * j, t +1] := V[j]
  Z[o, t +1] := Z[o, t]
}
#guard (scheduled srcFreeFirst).any fun sp => !(declNames sp).any (·.endsWith "__scatter")
#guard (scheduled srcFreeFirst).any fun sp => (zWrites sp).length == 2

/-- A multi-axis writer (which would be rewritten alone) beside a source-free one: the group is left WHOLE, so the multi-axis writer
keeps its (refused) native form too. -/
def srcFreeMulti : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  tensor f64 Z(o, t), X(o), A(p, k), V(j)
  Z[o, 0] := X[o]
  Z[p + k, t +1] := A[p, k] · Z[p, t]
  Z[0 * j, t +1] := V[j]
}
#guard (scheduled srcFreeMulti).any fun sp => !(declNames sp).any (·.endsWith "__scatter")
#guard (scheduled srcFreeMulti).any fun sp => (zWrites sp).length == 2

/-- A source-free slot in a row that needs a scratch for another reason (a multi-axis slot beside it): the group is still left whole. -/
def srcFreeBeside : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 4
  axis d : ℕ = 2
  tensor f64 Z(o, d, t), X(o, d), A(p, k), V(j)
  Z[o, d, 0] := X[o, d]
  Z[p + k, 0 * j, t +1] := A[p, k] · V[j]
}
#guard (scheduled srcFreeBeside).any fun sp => !(declNames sp).any (·.endsWith "__scatter")
#guard (scheduled srcFreeBeside).any fun sp => (zWrites sp).length == 1

/-- A PARTLY-zero slot is not source-free: `0 * j + k` still names `k`, so a carry beside it is rewritten as any shifted group (the
guard needs ALL net coefficients zero, not any). -/
def srcFreePartial : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f64 Z(o, t), X(o), V(j, k)
  Z[o, 0] := X[o]
  Z[o, t +1] := Z[o, t]
  Z[0 * j + k, t +1] := V[j, k] · Z[k, t]
}
#guard (scheduled srcFreePartial).any fun sp => (declNames sp).filter (·.endsWith "__scatter") == ["Z__scatter"]
#guard (scheduled srcFreePartial).any fun sp => (zWrites sp).length == 1

/-- The neighbour that must NOT move: a CONSTANT row `Z[=0, t +1]` beside a carry is a different slot and still merges
(one scratch for the constant row, one commit). -/
def constRowGroup : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 3
  tensor f64 Z(o, t), X(o), V(j)
  Z[o, 0] := X[o]
  Z[o, t +1] := Z[o, t]
  Z[=0, t +1] := V[j]
}
#guard (scheduled constRowGroup).any fun sp => (declNames sp).filter (·.endsWith "__scatter") == ["Z__scatter"]
#guard (scheduled constRowGroup).any fun sp => (zWrites sp).length == 1

/-- D12: after `lowerArith` a surface `.assign` with an affine or repeated-axis slot IS a `.scatter`, so a hand-built
`.scatter` writer (a programmatic `TLProgram`; the parser never produces one) is indistinguishable from it when the rewrite runs and is
rewritten the same way. The pre-D12 phase order kept such a group whole (its guard asked every writer to be an `.assign`), and
the later checks then refused it; that guard cannot come back without remembering which `.scatter`s `lowerArith` made. -/
private def asScatter : Stmt → Stmt
  | .assign n ls r => if slotsBecomeScatter ls then .scatter n ls r else .assign n ls r
  | s => s

/-- Donor: `shiftGroup`, with every recurrence writer spelled as `Stmt.scatter`: the two shifted rows and the carry (whose
`t +1` slot is an `.affine` shift until `reclassifyIterSlots`). Only the base `Z[o, 0]` stays an `.assign`. -/
def shiftGroupHand : TLProgram := { shiftGroup with stmts := shiftGroup.stmts.map asScatter }
-- the twin really holds `.scatter` writers, the donor none
#guard (shiftGroupHand.stmts.filter fun | .scatter .. => true | _ => false).length == 3
#guard (shiftGroup.stmts.filter fun | .scatter .. => true | _ => false).length == 0
-- and compiles to the very same scratches and recurrence (two scratches, one commit)
#guard (scheduled shiftGroupHand).any fun sp => (declNames sp).filter (·.endsWith "__scatter") == ["Z__scatter"]
#guard (scheduled shiftGroupHand).any fun sp => (declNames sp).contains "Z__scatter2" && (zWrites sp).length == 1
#guard (scheduled shiftGroupHand).map recurOf == (scheduled shiftGroup).map recurOf
#guard (scheduled shiftGroupHand).map declNames == (scheduled shiftGroup).map declNames

end LeanNCD.StateScatterTest
