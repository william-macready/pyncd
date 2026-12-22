import LeanNCD.DSL.Pipeline.Structural

/-!
# Scatter into a scan state (`desugarStateScatter`): the recurrence writers of a state as scratch scatters plus ONE commit

A scan recurrence statement whose destination is a STATE and whose LHS has an affine slot naming more than
one source axis, `Z[2*p + k, c, t +1] := rhs`, has no native placement: the checked scan path's
`classifyWriteRow` has no kind for a multi-coefficient row (`multiAxisScatterLhs`). Step-local SCRATCH
already takes exactly that scatter (the top-level `ScatterPlan` worker places it, ⊕-folding collisions, on
the reference, the checked plan and JAX), and a plain state write of the scratch is admitted today. So the
statement is rewritten, after `lowerArith` and `finalizeScans`, into the pair a user could have written by hand (the
rewrite is slightly more permissive than the hand-written pair: see the phase-order paragraph below):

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
other than `.iterNext`, the
writers' votes conflict (`writerSort?` is `none`: a mixed sort keeps `scanStateAlgebraMismatch`, this phase must
not second-guess it), or a writer has a SOURCE-FREE affine slot (`Z[0 * j, t +1]`, `Z[0 * j + 2, t +1]`, `Z[0 * j + 0 * k, t +1]`: an `.affine` slot, not the
constant `[=n]`, whose net coefficients are all zero; the reference and the plan refuse such a row, so a group holding one stays whole and a
carry-plus-row group keeps its `duplicateStateResult` on both backends, where a rewrite would have made the plans accept a scratch the reference
refuses). The sort is `writerSort?` over EVERY writer
of the name, base and recurrence, the same vote `scanStateAlgebra` and `desugarMultiWriters` count (a
`predicate` destination votes `bool` whatever the annotation, so a Boolean state with a `maxreduce`
recurrence is rewritten).

**Phase order: the rewrite runs AFTER `finalizeScans`, on each scan node's recurrence body.** The scratch is placed in the
node body, so it is a per-step intermediate of that scan by construction: a scratch whose right-hand side reads no state
(`Z[2*p + k, t +1] := U[p, t]` with `U` external), or only a different scan's names (`... := S[p, 2] · U[p, t]` with `S` a scan over
`u`), still binds `t` per step. (Run before `finalizeScans` it would be hoisted out as loop-invariant and its free `t` contracted,
a silent wrong value, which needed a scan-dependence marker; there is none now.) Causality (`causalityViolation`, a look-ahead
read) was already checked on the recurrence as the user wrote it, so the rewrite needs no look-ahead guard of its own. `ScanNode.ofParts`
re-derives the node's `name` and `isAffine` from the rewritten body (a node with no rewritten group is left untouched). This is
deliberately MORE permissive than the hand-written pair: writing `Tmp[...] := S[p, 2] · U[p, t]` by hand is still refused as a
per-step intermediate spanning two scan components. An external-only identity-row writer is a commit TERM and
needs no scratch, since the commit carries the `iterNext` slot.

**Neutral writers.** A sort-neutral writer abstains from the vote (`writerVotes`), so a scratch it feeds, and every neutral base of
the state, is given the state's `agg` explicitly: the commit of a one-writer group is a single read, hence neutral, and an
all-neutral state is voted by the annotations of its neutral writers.

**Names.** The scratch is `<state>__scatter` (the second `<state>__scatter2`, ...), with `_` appended until it
equals no declared, written or read name of the program. Each scratch is recorded with its state in `scratchOwners`
(carried to `ScheduledProgram`), so every diagnostic a scratch can raise under its own name (through `renameScratch` over
the whole failure, each reference and plan refusal) names the user's state (`scratchOwnerName`); a tensor the user happened to call `Z__scatter` has no entry and keeps its name. -/

namespace LeanNCD

/-- A SOURCE-FREE row: an `.affine` slot that is not the constant slot `[=n]` (`.affine (.const n)`, which the
backends place as a unit-axis row) yet names no source axis, every net coefficient being zero (`0 * j`, `0 * j + 2`,
`0 * j + 0 * k`). The reference refuses it (`affineWithoutSource`, "names no source axis") and the plan refuses it
(`scanWriteRowNotAdmitted`). A surface constant slot has already become a unit-axis row by `lowerArith`, so it never
matches, and a group holding one is still rewritten. -/
private def hasSourceFreeSlot (ls : List LHSSlot) : Bool :=
  ls.any LHSSlot.affineWithoutSource

/-- THE predicate "this state writer needs a scratch": a recurrence write into a state that the native state
path cannot place: an `.iterNext` slot plus either a multi-axis affine slot or a repeated axis (a diagonal, slice 3).
It is trigger (a) of the rewrite (see the module docstring for the group trigger (b)) and the reason a writer is never a commit term. Its sort is whatever its `agg` and
destination say. -/
def Stmt.needsStateScratch : Stmt → Bool
  | .assign _ ls _ | .scatter _ ls _ =>
      ls.any LHSSlot.isIterNext &&
      (ls.any (fun | .affine e => scatterAffineClass e == .multiAxis | _ => false) || slotsRepeatAxis ls)

/-- A declaration's axes when it is a `tensor` / `typedTensor` / `predicate` (the sorts a scratch scatter
runs in); `none` for a `linear` declaration. -/
private def scatterableAxes? : Decl → Option (List AxisSpec)
  | .tensor _ ax | .typedTensor _ _ ax | .predicate _ ax => some ax
  | .linear .. | .typedLinear .. | .axis .. | .iter .. => none

/-- The state's declaration renamed to `tmp` over `axes`. -/
private def renameDecl (tmp : String) (axes : List AxisSpec) : Decl → Option Decl
  | .tensor _ _ => some (.tensor tmp axes)
  | .typedTensor ty _ _ => some (.typedTensor ty tmp axes)
  | .predicate _ _ => some (.predicate tmp axes)
  | .linear .. | .typedLinear .. | .axis .. | .iter .. => none

/-- `cand`, then `cand_`, `cand__`, … until a name outside `used` (fuel = `used.length + 1` suffices). -/
private def freshName (used : List String) (cand : String) : Nat → String
  | 0 => cand
  | n + 1 => if used.contains cand then freshName used (cand ++ "_") n else cand

private def stmtNames (s : Stmt) : List String :=
  s.lhsName :: s.readFactors.map (·.1)

/-- Every declared, written or read name: nothing the rewrite invents may equal one. -/
private def programNames (sp : ScanProgram) : List String :=
  sp.decls.map Decl.name ++ (sp.stmts.flatMap ScanStmt.sourceStmts).flatMap stmtNames

/-- A recurrence statement writing `nm`: a statement with an `.iterNext` slot. -/
private def isStateRecurOf (nm : String) (s : Stmt) : Bool :=
  s.lhsName == nm && s.slots.any LHSSlot.isIterNext

/-- The iteration axis an `.iterNext` slot carries, for comparing the writers' iteration slots. -/
private def iterKey : LHSSlot → Option UID
  | .iterNext a => some a.uid
  | .free _ | .freeNorm _ | .iterAt .. | .affine _ => none

/-- An identity-row linear writer, mergeable as TERMS of the commit: its nonlinearity is the identity and every
slot is the state's own declared axis in place (or the iteration slot). A nonlinear writer is never one. -/
private def isTermWriter (axes : List AxisSpec) (ls : List LHSSlot) (rhs : RHSExpr) : Bool :=
  rhs.nonlin == .identity &&
  (ls.zip axes).all (fun (sl, ax) => match sl with
    | .iterNext _ => true
    | .free a => a.uid == ax.uid
    | .freeNorm _ | .iterAt .. | .affine _ => false)

/-- What the rewrite of one group has produced so far: the names in use, the scratch declarations, the
statements each writer is replaced by (a scratch scatter, or nothing for a commit term) and the commit's terms. -/
private structure GroupRewrite where
  used  : List String
  decls : List Decl
  legs  : List (List Stmt)
  terms : List ProdTerm
  owners : List (String × String) := []   -- (scratch, the state it stands for), for diagnostics (`scratchOwnerName`)

/-- The rewrite of the whole group `ws` of recurrence writers of `nm` (state declaration `decl`, sort
annotation `agg`): the scratch declarations and per-writer replacements, and the one commit. `none`, leaving the
group untouched, if ANY writer cannot be rewritten (the state is not a `tensor` / `typedTensor` / `predicate`,
a rank mismatch, a scan slot other than `.iterNext`, an iteration slot placed differently from the first writer's,
or a writer with a source-free affine slot (`hasSourceFreeSlot`). -/
private def rewriteGroup (used : List String) (decl : Decl) (nm : String)
    (agg : AggOp) (ws : List Stmt) : Option (GroupRewrite × Stmt) := do
  let axes ← scatterableAxes? decl
  let first ← ws.head?
  let key := first.slots.map iterKey
  let mut acc : GroupRewrite := { used, decls := [], legs := [], terms := [] }
  for s in ws do
    let (ls, rhs) := match s with | .assign _ ls rhs | .scatter _ ls rhs => (ls, rhs)
    guard (ls.length == axes.length)
    guard (ls.map iterKey == key)
    guard (ls.all (fun | .iterAt .. => false | _ => true))
    -- a source-free row (`Z[0 * j, t +1]`) is refused by the reference and the plan alike (and its scratch would be ACCEPTED by the
    -- plan, which places a scratch scatter the reference then refuses): leave the group as written so both keep `duplicateStateResult`
    guard (!hasSourceFreeSlot ls)
    if !s.needsStateScratch && isTermWriter axes ls rhs then
      acc := { acc with legs := acc.legs ++ [[]], terms := acc.terms ++ rhs.body.terms }
    else
      let n := acc.decls.length + 1
      let tmp := freshName acc.used (nm ++ "__scatter" ++ (if n == 1 then "" else toString n))
        (acc.used.length + 1)
      let keptAxes := ((ls.zip axes).filter (fun (sl, _) => !sl.isIterNext)).map (·.2)
      let tmpDecl ← renameDecl tmp keptAxes decl
      let kept := ls.filter (fun sl => !sl.isIterNext)
      let scratch := if slotsBecomeScatter kept then Stmt.scatter tmp kept rhs else Stmt.assign tmp kept rhs
      -- a sort-neutral writer abstains from the vote: its scratch must carry the state's sort explicitly
      acc := { used := tmp :: acc.used, decls := acc.decls ++ [tmpDecl]
               owners := acc.owners ++ [(tmp, nm)]
               legs := acc.legs ++ [[if s.isSortNeutral then scratch.withAgg agg else scratch]]
               terms := acc.terms ++ [{ factors := [.read tmp (keptAxes.map IdxExpr.axis)] }] }
  let commitSlots := (first.slots.zip axes).map (fun (sl, ax) => if sl.isIterNext then sl else .free ax)
  return (acc, .assign nm commitSlots { body := { terms := acc.terms }, nonlin := .identity, agg })

/-- The state-scatter rewrite phase: see the module docstring. Run after `finalizeScans`, on each scan node's
recurrence body. -/
def desugarStateScatter (sp : ScanProgram) : FreshM ScanProgram := do
  let all := sp.stmts.flatMap ScanStmt.sourceStmts
  let mut used := programNames sp
  let mut decls := sp.decls
  let mut env := sp.env
  let mut owners := sp.scratchOwners
  let mut out : List ScanStmt := []
  for st in sp.stmts do
    match st with
    | .plain _ => out := out ++ [st]
    | .node n =>
        let names := (n.recur.map Stmt.lhsName).eraseDups.filter fun nm =>
          let ws := n.recur.filter (isStateRecurOf nm)
          ws.any Stmt.needsStateScratch || ws.length ≥ 2
        let mut repl : List (Nat × List Stmt) := []
        let mut base := n.base
        for nm in names do
          let idxs := (List.range n.recur.length).filter (fun i => (n.recur[i]?.map (isStateRecurOf nm)).getD false)
          -- every writer of `nm` (base and recurrence) votes
          match env[nm]?, writerSort? env (all.filter (·.lhsName == nm)) with
          | some decl, some sort =>
              match rewriteGroup used decl nm sort.stateAgg (idxs.filterMap (n.recur[·]?)) with
              | some (r, commit) =>
                  used := r.used
                  owners := owners ++ r.owners
                  decls := decls ++ r.decls
                  env := r.decls.foldl (fun e d => e.insert d.name d) env
                  repl := repl ++ (idxs.zip r.legs).map
                    (fun (i, leg) => (i, if some i == idxs.getLast? then leg ++ [commit] else leg))
                  -- the commit of a one-writer group is a single read, so sort-neutral: a neutral BASE of the state must carry the
                  -- state's sort too, or the fallback vote of an all-neutral state would count its own annotation
                  base := base.map fun s => if s.lhsName == nm && s.isSortNeutral then s.withAgg sort.stateAgg else s
              | none => pure ()
          | _, _ => pure ()
        let recur := n.recur.zipIdx.flatMap fun (s, i) =>
          match repl.find? (·.1 == i) with
          | some (_, ss) => ss
          | none => [s]
        -- a node with no rewritten group is passed through untouched (its `name`/`isAffine` are not re-derived)
        out := out ++ [if repl.isEmpty then st else .node (ScanNode.ofParts n.axes base recur)]
  return { sp with decls := decls, stmts := out, env := env, scratchOwners := owners }

end LeanNCD
