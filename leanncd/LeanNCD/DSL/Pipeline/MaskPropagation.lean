import LeanNCD.DSL.Pipeline.Types

/-!
# Step-mask propagation (`propagateStepMasks`): a scan consumer of a masked softmax needs no `[M]` factor

A scan KV cache used to spell `Yo[v] := Pa[s] · [s ≤ t] · Vh[v, s]` even though `Pa[s.] := softmax(where
s ≤ t)(…)` already carries the mask: the mask belongs to the PRODUCER statement, but the causality checker
(`termCausalityGuards`) looks for a guard on the CONSUMER term that reads the history `Vh[v, s]`. This pass
appends the producer's mask as a `Factor.iverson` to such consumer terms, so the unchanged checker certifies
the short spelling exactly as if the user had written the guard.

**Value neutrality.** The masked entries of an axiswise nonlinearity are EXACTLY zero (`softmaxRowWith`,
`normalizeRowWith`, `l2normalizeRowWith` write `0` at every excluded coordinate). Multiplying a term that reads
the masked tensor `P` at the SAME index tuple by `[M]` (the same predicate, over the same coordinates) therefore
keeps the term where `[M]` is true and selects the reduction identity where it is false: the term's value is
unchanged while the product of its other factors is finite. Where that product is `inf` or NaN at a masked
point, the rewritten term is `0` and the unrewritten one would be NaN. The rewrite is deliberately narrow so the argument stays local: one producer with
exactly one writer in the whole program, every producer slot a plain free axis, a consumer term whose read of
the producer uses the identical index tuple (no substitution is performed), a consumer that is an
identity-nonlinearity sum, a term that reads a scan state and carries no Iverson factor yet, and no unary
function applied to a state (a unary state read under an Iverson factor would turn one refusal into another).

**Identity elsewhere.** Only the `recur` list of a `.scan` node is rewritten; every other `ScanStmt`, every
producer, and every statement or term that does not match is returned unchanged.

**Causality is still decided by the unchanged checker, not by this pass.** The sugar can never make an
uncausal program pass: a mask that does not certify the state read (for example `s ≤ t + 1`) yields the same
refusal as the hand-written guard `[s ≤ t + 1]` would. Pure and total; no fresh names. -/

namespace LeanNCD

/-- The index expression a plain free output slot denotes (`none` for iteration and affine slots). -/
private def freeSlotIdx? : LHSSlot → Option IdxExpr
  | .free a => some (.axis a)
  | .freeNorm a => some (.axis a)
  | .iterAt .. | .iterNext _ | .affine _ => none

/-- A masked axiswise producer: name, its output index tuple, its mask. Requires a single writer of the name
and only plain free slots. -/
private def maskedProducer? (writerCount : String → Nat) : Stmt → Option (String × List IdxExpr × BoolExpr)
  | .assign p slots rhs =>
    match rhs.nonlin, slots.mapM freeSlotIdx? with
    | .axiswise _ (some m), some idxs => if writerCount p == 1 then some (p, idxs, m) else none
    | .identity, _ | .pointwise _, _ | .axiswise _ none, _
    | .axiswise _ (some _), none => none
  | .scatter .. => none

/-- Append the producer mask to one product term when the rule's conditions hold; otherwise the term itself. -/
private def propagateTerm (stateNames : List String) (table : List (String × List IdxExpr × BoolExpr))
    (t : ProdTerm) : ProdTerm :=
  let hasIverson := t.factors.any fun | .iverson _ => true | _ => false
  let readsState := t.factors.any fun | .read n _ => stateNames.contains n | _ => false
  let unaryState := t.factors.any fun | .unaryFn _ n _ => stateNames.contains n | _ => false
  if hasIverson || !readsState || unaryState then t
  else
    match t.factors.findSome? fun
        | .read n idxs => (table.find? fun e => e.1 == n && e.2.1 == idxs).map (·.2.2)
        | .iverson _ | .unaryFn .. => none with
    | some m => { factors := t.factors ++ [Factor.iverson m] }
    | none => t

/-- Rewrite one scan node's recurrence statements. -/
private def propagateRecur (writerCount : String → Nat) (body recur : List Stmt) : List Stmt :=
  let stateNames := (body.filter fun s => s.iterInfo.any (·.isRecur)).map Stmt.lhsName
  let table := recur.filterMap (maskedProducer? writerCount)
  recur.map fun
    | .assign c slots rhs =>
      match rhs.nonlin, rhs.agg with
      | .identity, .sum =>
        .assign c slots { rhs with body := { terms := rhs.body.terms.map (propagateTerm stateNames table) } }
      | .pointwise _, _ | .axiswise .., _ | .identity, .max | .identity, .min => .assign c slots rhs
    | s => s

/-- The step-mask propagation phase: see the module docstring. Run between `finalizeScans` and `schedule`. -/
def propagateStepMasks (sp : ScanProgram) : ScanProgram :=
  -- one entry per writing statement (multiplicity matters: `writerCount`), so `sourceStmts`, not the
  -- deduplicated `ScanStmt.writes`
  let writers := sp.stmts.flatMap fun sc => sc.sourceStmts.map Stmt.lhsName
  let writerCount (n : String) : Nat := (writers.filter (· == n)).length
  { sp with stmts := sp.stmts.map fun
      | .scan nm axes base recur aff => .scan nm axes base (propagateRecur writerCount (base ++ recur) recur) aff
      | s => s }

end LeanNCD
