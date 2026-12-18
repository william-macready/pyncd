import LeanNCD.DSL.Pipeline.Structural

/-!
# Scatter into a scan state (`desugarStateScatter`): the recurrence writers of a state as scratch scatters plus ONE commit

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

**One path for a group of writers (slice 2).** The rewrite works on the GROUP of recurrence writers of one
state (a single writer is a group of one, the form above). Both backends refuse two recurrence writers to one
state (`duplicateStateResult`), so the group gets ONE commit, after the last writer, that ⊕-folds the writers'
contributions in the state's own sort, by the same ⊕ rule as top-level collection (`writerSort?`; this phase inlines the
terms where `desugarMultiWriters` renames every writer to a private `T#k`, and it admits `predicate` scatter groups, which
that pass refuses):

```
S1[3*p + k] := rhs1            -- one scratch per writer that is not a commit term
S2[3*q + 1] := rhs2
Z[o, t +1]  := S1[o] + S2[o] + <terms>     -- tropical: `maxreduce`, the sort's `stateAgg`
```

A writer is a commit TERM, with no scratch, when it is an identity-row linear writer: every slot is the
state's own declared axis in place (or the iteration slot) and its nonlinearity is the identity (a carry
`Z[o, t +1] := Z[o, t]`, an external read, a contraction `Y[o, g] · Z[g, t]`). Every other writer gets a scratch:
the writers `Stmt.needsStateScratch` names (the multi-axis rows, the trigger) and also a strided or constant
row and a NONLINEAR writer (via a plain scratch; a nonlinearity would wrap the whole commit if it were a term).

**Trigger, chosen so nothing admitted today moves.** A group is rewritten only if (a) some writer
`needsStateScratch`: an `.iterNext` slot AND either an `.affine` slot that `scatterAffineClass` calls `.multiAxis` or a
REPEATED AXIS among the other slots (`Z[j, j, t +1]`, `Z[2 * j, j, t +1]`, slice 3: the reference admits such a diagonal row, the
plan's `compileScan` refuses it as `duplicateAxisInLhs` on a state row, while a scratch scatter admits it), OR (b) the state has at
least TWO recurrence writers, whatever their rows: a carry plus shifted or strided rows (the CTC shape), a nonlinear writer beside a
strided one, or identity-row term writers only (a carry plus an external read, which merges into one commit with no scratch). (b) cannot move a
program accepted today: two recurrence writers to one state were always refused (`duplicateStateResult`), and top-level collection sums
several writers to one name, so the merge is the hand-written single row. A LONE writer is not a group: a state row the native path already takes
(a free, strided single-axis or lowered constant row) keeps it. A repeated-axis BASE row (`Z[j, j, 0]`) is not rewritten and stays refused by the plan. The group is rewritten WHOLE or not at all (no half rewrite). It is left as written when:
the state is not a `tensor` / `typedTensor` / `predicate` declaration of matching rank (a `linear` declaration),
a writer's slots are not the declaration's rank or place the iteration slot differently, a slot is a scan slot
other than `.iterNext`, a writer of the name is not an `.assign` (hand-built `.scatter`), the
writers' votes conflict (`writerSort?` is `none`: a mixed sort keeps `scanStateAlgebraMismatch`, this phase must
not second-guess it), or a writer has a SOURCE-FREE affine slot (`Z[0 * j, t +1]`, `Z[0 * j + 2, t +1]`, `Z[0 * j + 0 * k, t +1]`: an `.affine` slot, not the
constant `[=n]`, whose net coefficients are all zero; the reference and the plan refuse such a row, so a group holding one stays whole and a
carry-plus-row group keeps its `duplicateStateResult` on both backends, where a rewrite would have made the plans accept a scratch the reference
refuses). (A scratch that would not join the scan is MARKED, below, not refused). The sort is `writerSort?` over EVERY writer
of the name, base and recurrence, the same vote `scanStateAlgebra` and `desugarMultiWriters` count (a
`predicate` destination votes `bool` whatever the annotation, so a Boolean state with a `maxreduce`
recurrence is rewritten).

**The scratch must join the scan: the scan-dependence marker.** `finalizeScans` keeps a non-iteration statement in the
recurrence only if it (transitively) reads a scan state (`scanDependence`); a scratch whose right-hand side reads no
state (`Z[2*p + k, t +1] := U[p, t]` with `U` external) would be hoisted out as a loop-invariant statement and its free
`t` CONTRACTED instead of bound per step, a silent wrong value. A general "an external read indexed by the iteration
axis is dependent" rule is unsafe (a legitimate loop-invariant `Tot[j] := X[j, t]` is a contraction), so the rewrite
MARKS exactly such a scratch: `ResolvedProgram.scanSeeds` records `(scratch name, the state's iteration-axis UIDs)`,
`lowerArith` carries it to `LoweredProgram.scanSeeds`, and `finalizeScans` seeds `scanDependence` with it. A scratch that
already reads a name depending on the state's OWN iteration axes gets no marker, so nothing admitted before moves; one that reads only a
different scan's names (`Z[2*p + k, t +1] := S[p, 2] · U[p, t]` with `S` a scan over `u`) is marked too, and then spans two scan components, which
`finalizeScans` refuses loudly instead of summing `t` away. An external-only identity-row
writer is still a commit TERM and needs neither scratch nor marker, since the commit carries the `iterNext` slot.

**Neutral writers.** A sort-neutral writer abstains from the vote (`writerVotes`), so a scratch it feeds, and every neutral base of
the state, is given the state's `agg` explicitly: the commit of a one-writer group is a single read, hence neutral, and an
all-neutral state is voted by the annotations of its neutral writers.

**Names.** The scratch is `<state>__scatter` (the second `<state>__scatter2`, ...), with `_` appended until it
equals no declared, written or read name of the program. Each scratch is recorded with its state in `scratchOwners`
(carried to `ScheduledProgram`), so every diagnostic a scratch can raise under its own name (the front end's
multi-component refusal; and, through `renameScratch` over the whole failure, each reference and plan refusal) names the user's
state (`scratchOwnerName`); a tensor the user happened to call `Z__scatter` has no entry and keeps its name. -/

namespace LeanNCD

/-- A SOURCE-FREE row: an `.affine` slot that is not the constant slot `[=n]` (`.affine (.const n)`, which the
backends place as a unit-axis row) yet names no source axis, every net coefficient being zero (`0 * j`, `0 * j + 2`,
`0 * j + 0 * k`). The reference refuses it (`affineWithoutSource`, "names no source axis") and the plan refuses it
(`scanWriteRowNotAdmitted`). This is `LHSSlot.affineWithoutSource` MINUS the constant slot: the reference's own
predicate refuses a raw constant slot too, but a surface constant never reaches it (`lowerArith` rewrites it to a
unit-axis row), so a group holding one must still be rewritten. -/
private def hasSourceFreeSlot (ls : List LHSSlot) : Bool :=
  ls.any fun sl => sl.affineWithoutSource && !sl.view.isConst

/-- THE predicate "this state writer needs a scratch": a recurrence write into a state that the native state
path cannot place: an `.iterNext` slot plus either a multi-axis affine slot or a repeated axis (a diagonal, slice 3).
It is trigger (a) of the rewrite (see the module docstring for the group trigger (b)) and the reason a writer is never a commit term. Its sort is whatever its `agg` and
destination say. -/
def Stmt.needsStateScratch : Stmt → Bool
  | .assign _ ls _ =>
      ls.any LHSSlot.isIterNext &&
      (ls.any (fun | .affine e => scatterAffineClass e == .multiAxis | _ => false) || slotsRepeatAxis ls)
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

/-- `cand`, then `cand_`, `cand__`, … until a name outside `used` (fuel = `used.length + 1` suffices). -/
private def freshName (used : List String) (cand : String) : Nat → String
  | 0 => cand
  | n + 1 => if used.contains cand then freshName used (cand ++ "_") n else cand

private def stmtNames (s : Stmt) : List String :=
  s.lhsName :: s.readFactors.map (·.1)

/-- Every declared, written or read name: nothing the rewrite invents may equal one. -/
private def programNames (rp : ResolvedProgram) : List String :=
  rp.decls.map Decl.name ++ rp.stmts.flatMap stmtNames

/-- A recurrence statement writing `nm`: an `.assign` with an `.iterNext` slot. -/
private def isStateRecurOf (nm : String) : Stmt → Bool
  | .assign n ls _ => n == nm && ls.any LHSSlot.isIterNext
  | _ => false

/-- The iteration axis an `.iterNext` slot carries, for comparing the writers' iteration slots. -/
private def iterKey : LHSSlot → Option UID
  | .iterNext a => some a.uid
  | _ => none

/-- An identity-row linear writer, mergeable as TERMS of the commit: its nonlinearity is the identity and every
slot is the state's own declared axis in place (or the iteration slot). A nonlinear writer is never one. -/
private def isTermWriter (axes : List AxisSpec) (ls : List LHSSlot) (rhs : RHSExpr) : Bool :=
  rhs.nonlin == .identity &&
  (ls.zip axes).all (fun (sl, ax) => match sl with
    | .iterNext _ => true
    | .free a => a.uid == ax.uid
    | _ => false)

/-- What the rewrite of one group has produced so far: the names in use, the scratch declarations, the
statements each writer is replaced by (a scratch scatter, or nothing for a commit term) and the commit's terms. -/
private structure GroupRewrite where
  used  : List String
  decls : List Decl
  legs  : List (List Stmt)
  terms : List ProdTerm
  seeds : List (String × List UID) := []
  owners : List (String × String) := []   -- (scratch, the state it stands for), for diagnostics (`scratchOwnerName`)

/-- The rewrite of the whole group `ws` of recurrence writers of `nm` (state declaration `decl`, sort
annotation `agg`): the scratch declarations and per-writer replacements, and the one commit. `none`, leaving the
group untouched, if ANY writer cannot be rewritten (the state is not a `tensor` / `typedTensor` / `predicate`,
a rank mismatch, a scan slot other than `.iterNext`, an iteration slot placed differently from the first writer's,
a writer with a source-free affine slot (`hasSourceFreeSlot`), or a writer that reads its iteration axis ahead (`readsIterAhead` with `stmts`' states, so `Z[p, 2*t + 1]` counts), which keeps its
`causalityViolation`). -/
private def rewriteGroup (stmts : List Stmt) (joinsScan : Stmt → Bool) (used : List String) (decl : Decl) (nm : String)
    (agg : AggOp) (ws : List Stmt) : Option (GroupRewrite × Stmt) := do
  let axes ← scatterableAxes? decl
  let first ← ws.head?
  let key := first.slots.map iterKey
  let mut acc : GroupRewrite := { used, decls := [], legs := [], terms := [] }
  for s in ws do
    let .assign _ ls rhs := s | none
    guard (ls.length == axes.length)
    guard (ls.map iterKey == key)
    guard (ls.all (fun | .iterAt .. => false | _ => true))
    -- a source-free row (`Z[0 * j, t +1]`) is refused by the reference and the plan alike (and its scratch would be ACCEPTED by the
    -- plan, which places a scratch scatter the reference then refuses): leave the group as written so both keep `duplicateStateResult`
    guard (!hasSourceFreeSlot ls)
    -- `finalizeScans` checks causality (`readsIterAhead`) on a state RECURRENCE only, never on a per-step intermediate, which
    -- the rewritten writer becomes: a look-ahead writer is left as written so it still reports `causalityViolation`
    guard (!(s.iterInfo.any fun it => readsIterAhead (scanStatesOver stmts it.axis.uid) s it.axis.uid))
    if !s.needsStateScratch && isTermWriter axes ls rhs then
      acc := { acc with legs := acc.legs ++ [[]], terms := acc.terms ++ rhs.body.terms }
    else
      -- a scratch that reads nothing scan-dependent is MARKED as depending on the scan's iteration axes: otherwise
      -- `finalizeScans` would hoist it out of the scan as loop-invariant and contract `t`
      let seed := !joinsScan s
      let n := acc.decls.length + 1
      let tmp := freshName acc.used (nm ++ "__scatter" ++ (if n == 1 then "" else toString n))
        (acc.used.length + 1)
      let keptAxes := ((ls.zip axes).filter (fun (sl, _) => !sl.isIterNext)).map (·.2)
      let tmpDecl ← renameDecl tmp keptAxes decl
      let scratch := Stmt.assign tmp (ls.filter (fun sl => !sl.isIterNext)) rhs
      -- a sort-neutral writer abstains from the vote: its scratch must carry the state's sort explicitly
      acc := { used := tmp :: acc.used, decls := acc.decls ++ [tmpDecl]
               seeds := acc.seeds ++ (if seed then [(tmp, first.iterInfo.map (·.axis.uid))] else [])
               owners := acc.owners ++ [(tmp, nm)]
               legs := acc.legs ++ [[if s.isSortNeutral then scratch.withAgg agg else scratch]]
               terms := acc.terms ++ [{ factors := [.read tmp (keptAxes.map IdxExpr.axis)] }] }
  let commitSlots := (first.slots.zip axes).map (fun (sl, ax) => if sl.isIterNext then sl else .free ax)
  return (acc, .assign nm commitSlots { body := { terms := acc.terms }, nonlin := .identity, agg })

/-- The state-scatter rewrite phase: see the module docstring. Run between `checkScatterNonlin` and
`lowerArith`. -/
def desugarStateScatter (rp : ResolvedProgram) : FreshM ResolvedProgram := do
  let dep := scanDependence rp.stmts
  -- the scratch joins THIS state's scan only if the right-hand side reads something that depends on the state's own iteration axes
  -- (a read that depends on another scan only does not: the scratch is then marked, and spans two components)
  let joinsScan (s : Stmt) : Bool :=
    let own := s.iterInfo.map (·.axis.uid)
    s.readNames.any (fun r => (dep.getD r []).any own.contains)
  let names := (rp.stmts.map Stmt.lhsName).eraseDups.filter fun nm =>
    let ws := rp.stmts.filter (isStateRecurOf nm)
    ws.any Stmt.needsStateScratch || ws.length ≥ 2
  let mut used := programNames rp
  let mut decls := rp.decls
  let mut env := rp.env
  let mut repl : List (Nat × List Stmt) := []
  let mut seeds := rp.scanSeeds
  let mut owners := rp.scratchOwners
  for nm in names do
    let idxs := (List.range rp.stmts.length).filter (fun i => (rp.stmts[i]?.map (isStateRecurOf nm)).getD false)
    let allWriters := rp.stmts.filter (·.lhsName == nm)
    -- every writer of `nm` (base and recurrence) votes; a non-`.assign` writer is never rewritten around
    if allWriters.all (fun | .assign .. => true | _ => false) then
      match rp.env[nm]?, writerSort? rp.env allWriters with
      | some decl, some sort =>
          match rewriteGroup rp.stmts joinsScan used decl nm sort.stateAgg (idxs.filterMap (rp.stmts[·]?)) with
          | some (r, commit) =>
              used := r.used
              seeds := seeds ++ r.seeds
              owners := owners ++ r.owners
              decls := decls ++ r.decls
              env := r.decls.foldl (fun e d => e.insert d.name d) env
              repl := repl ++ (idxs.zip r.legs).map
                (fun (i, leg) => (i, if some i == idxs.getLast? then leg ++ [commit] else leg))
              -- the commit of a one-writer group is a single read, so sort-neutral: a neutral BASE of the state must carry the
              -- state's sort too, or the fallback vote of an all-neutral state would count its own annotation
              repl := repl ++ ((List.range rp.stmts.length).filterMap (fun i =>
                (rp.stmts[i]?).bind fun s =>
                  if s.lhsName == nm && !idxs.contains i && s.isSortNeutral then some (i, [s.withAgg sort.stateAgg])
                  else none))
          | none => pure ()
      | _, _ => pure ()
  let out := rp.stmts.zipIdx.flatMap fun (s, i) =>
    match repl.find? (·.1 == i) with
    | some (_, ss) => ss
    | none => [s]
  return { rp with decls := decls, stmts := out, env := env, scanSeeds := seeds, scratchOwners := owners }

end LeanNCD
