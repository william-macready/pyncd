import LeanNCD.DSL.Pipeline.Structural

/-!
# Scatter into a scan state (`desugarStateScatter`): a multi-axis state row as scratch scatter plus commit

A scan recurrence statement whose destination is a STATE and whose LHS has an affine slot naming more than
one source axis, `Z[2*p + k, c, t +1] := rhs`, has no native placement: the checked scan path's
`classifyWriteRow` has no kind for a multi-coefficient row (`multiAxisScatterLhs`). Step-local SCRATCH
already takes exactly that scatter (the top-level `ScatterPlan` worker places it, ⊕-folding collisions, on
the reference, the checked plan and JAX), and a plain state write of the scratch is admitted today. So the
statement is rewritten, before `lowerArith`, into the pair a user could have written by hand:

```
Tmp[2*p + k, c]  := rhs        -- scratch scatter: the original slots minus the iteration slot
Z[o, c, t +1]    := Tmp[o, c]  -- plain commit over the state's own declared axes
```

`Tmp` is declared as the state's declaration with the iteration dimension(s) removed (same `AxisSpec`s, same
element type), so the scatter's image and the state's extent are tied by the existing extent agreement, as
for the hand-written pair. No backend changes.

**Narrow trigger, so nothing admitted today moves.** Only a statement with an `.iterNext` slot AND an
`.affine` slot that `scatterAffineClass` calls `.multiAxis` is rewritten. State rows the native path
already takes (free, strided single-axis, a lowered constant) keep it. The scratch scatter runs in the
state's own sort (real, max-plus, min-plus, Boolean), so the rewrite is sort-agnostic with two exceptions
left as written, so they keep the accurate `multiAxisScatterLhs` / `scanStateAlgebraMismatch` refusal rather
than a silently different program: a `linear` declaration, and a state with another NON-NEUTRAL writer whose
`agg` differs from the trigger's (a sum base under a max recurrence would make the scratch and the state vote
different sorts, which this phase must not second-guess). Base statements, `recurMorphism`, hand-built `.scatter`, and an undeclared or rank-mismatched destination
pass through unchanged.

**The scratch must join the scan.** `finalizeScans` keeps a non-iteration statement in the recurrence only if
it (transitively) reads a scan state (`scanDependence`); a scratch whose right-hand side reads no state
(`Z[2*p + k, t +1] := U[p, t]` with `U` external) would be hoisted out as a loop-invariant statement and
its free `t` CONTRACTED instead of bound per step, a silent wrong value. Such a statement is therefore left
as written (the plan then refuses it with `multiAxisScatterLhs`, as before). Externally driven state
scatters need a marker on the scratch and are parked.

**Names.** The scratch is `<state>__scatter`, with `_` appended until it equals no declared, written or read
name of the program. -/

namespace LeanNCD

/-- The statement is a recurrence write into a state that the native state path cannot place: an
`.iterNext` slot plus a multi-axis affine slot. Its sort is whatever its `agg` and destination say. -/
def Stmt.isMultiAxisStateWrite : Stmt → Bool
  | .assign _ ls rhs =>
      ls.any (fun | .iterNext _ => true | _ => false) &&
      ls.any (fun | .affine e => scatterAffineClass e == .multiAxis | _ => false)
  | _ => false

/-- A declaration's axes when it is a `tensor` / `typedTensor` / `predicate` (the sorts a scratch scatter
runs in); `none` for a `linear` declaration. -/
private def scatterableAxes? : Decl → Option (List AxisSpec)
  | .tensor _ ax | .typedTensor _ _ ax | .predicate _ ax => some ax
  | _ => none

/-- The state's declaration renamed to `tmp` over `axes`. -/
private def renameDecl (tmp : String) (axes : List AxisSpec) : Decl → Option Decl
  | .tensor _ _ => some (.tensor tmp axes)
  | .typedTensor ty _ _ => some (.typedTensor ty tmp axes)
  | .predicate _ _ => some (.predicate tmp axes)
  | _ => none

private def isIterNext : LHSSlot → Bool
  | .iterNext _ => true
  | _ => false

/-- `cand`, then `cand_`, `cand__`, … until a name outside `used` (fuel = `used.length + 1` suffices). -/
private def freshName (used : List String) (cand : String) : Nat → String
  | 0 => cand
  | n + 1 => if used.contains cand then freshName used (cand ++ "_") n else cand

private def stmtNames (s : Stmt) : List String :=
  s.lhsName :: s.readFactors.map (·.1)

/-- Every declared, written or read name: nothing the rewrite invents may equal one. -/
private def programNames (rp : ResolvedProgram) : List String :=
  rp.decls.map Decl.name ++ rp.stmts.flatMap stmtNames

/-- The scratch declaration, the scratch statement and the commit statement for one trigger statement, or
`none` when the state is not a `tensor` / `typedTensor` / `predicate` declaration of matching rank or a slot
of the statement is a scan slot other than `.iterNext`. -/
private def rewriteOne (tmp : String) (decl : Decl) (nm : String) (ls : List LHSSlot) (rhs : RHSExpr) :
    Option (Decl × Stmt × Stmt) := do
  let axes ← scatterableAxes? decl
  guard (ls.length == axes.length)
  guard (ls.all (fun | .iterAt .. => false | _ => true))
  let pairs := ls.zip axes
  let keptAxes := (pairs.filter (fun (sl, _) => !isIterNext sl)).map (·.2)
  let tmpDecl ← renameDecl tmp keptAxes decl
  let scratch := Stmt.assign tmp (ls.filter (fun sl => !isIterNext sl)) rhs
  let commitSlots := pairs.map (fun (sl, ax) => if isIterNext sl then sl else .free ax)
  let commitRhs : RHSExpr :=
    { body := { terms := [{ factors := [.read tmp (keptAxes.map IdxExpr.axis)] }] }, nonlin := .identity }
  return (tmpDecl, scratch, .assign nm commitSlots commitRhs)

/-- Whether every statement writing `nm` is an `.assign` that is sort-neutral or carries the trigger's `agg`
(a non-neutral base of another sort would make the state's sort a vote this phase must not second-guess:
the unrewritten program then keeps `scanStateAlgebraMismatch`). A neutral writer (a plain copy) adopts the
state's sort whatever its annotation. -/
private def writersAgreeOnSort (stmts : List Stmt) (nm : String) (agg : AggOp) : Bool :=
  stmts.all (fun s => s.lhsName != nm ||
    match s with
    | .assign _ _ rhs => s.isSortNeutral || rhs.agg == agg
    | _ => false)

/-- The state-scatter rewrite phase: see the module docstring. Run between `checkScatterNonlin` and
`lowerArith`. -/
def desugarStateScatter (rp : ResolvedProgram) : FreshM ResolvedProgram := do
  let dep := scanDependence rp.stmts
  let mut used := programNames rp
  let mut decls := rp.decls
  let mut env := rp.env
  let mut out : List Stmt := []
  for s in rp.stmts do
    match s with
    | .assign nm ls rhs =>
        -- the scratch joins the scan only if the right-hand side reads something scan-dependent
        let joinsScan := s.readNames.any (fun r => !(dep.getD r []).isEmpty)
        if s.isMultiAxisStateWrite && writersAgreeOnSort rp.stmts nm rhs.agg && joinsScan then
          match env[nm]? with
          | some decl =>
              let tmp := freshName used (nm ++ "__scatter") (used.length + 1)
              match rewriteOne tmp decl nm ls rhs with
              | some (tmpDecl, scratch, commit) =>
                  used := tmp :: used
                  decls := decls ++ [tmpDecl]
                  env := env.insert tmp tmpDecl
                  out := out ++ [scratch, commit]
              | none => out := out ++ [s]
          | none => out := out ++ [s]
        else out := out ++ [s]
    | _ => out := out ++ [s]
  return { rp with decls := decls, stmts := out, env := env }

end LeanNCD
