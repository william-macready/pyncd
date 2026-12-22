import LeanNCD.DSL.Pipeline.RouteFragments

/-! # Additive collection of multi-writer tensors

A tensor written by several plain statements is the ⊕ of the statements' single-statement
collections (spec §19.2, grouped form; Lean `Program.collect_grouped`). Production realizes that
by a desugar, not by a new evaluator: writer `k` (1-based, schedule order) of `T` is renamed to
the private tensor `T#k` in place, and one collector statement

  `T[slots'] := T#1[idx] + … + T#n[idx]`

is inserted immediately after the last writer. The collector carries the identity nonlinearity
and the group's agreed annotation (`writerSort?`: `sum` for a real or predicate group, `max`/`min`
for a tropical one), so each `T#k` keeps its own nonlinearity, and a predicate `T` collects by
`Combine.bool` (OR) through its own declaration.

`desugarMultiWriters` is the identity on every schedule in which each name has at most one writer,
so single-writer programs are byte-identical through every later phase, with one exception (B5c):
a single plain writer of a BOXED destination (`boxedSingleGroups`) is collected like a group of one,
so that the declared shape decides the published shape for every writer count.

Existing all-bare groups keep positionwise UID agreement. Real and tropical groups may also
contain bounded scatter writers, using a distinct declared coordinate basis or the first ordinary
bare assignment. Their retained shape obligations are checked after inference: a destination
declared with every axis pinned by `axis … = n` is a box that each writer's realized extent must fit
(`writerExtentExceedsBox`); every other group requires exact extent equality
(`writerExtentMismatch`). Single-axis, multi-axis and lowered-constant scatter writers are all
collectable (`LHSSlot.collectable`); predicate-destination scatter groups and raw `.affine (.const _)`
writers (only a hand-built schedule that skipped `lowerArith` carries one) remain refused.
A group's sort is the one its writers' votes agree on (`writerSort?`); sort-neutral copy writers
abstain beside a non-neutral writer and are rewritten to the agreed sort (`Stmt.withAgg`), so a
copy's bare out-of-range read pads the group's `0_K` and a copy of a predicate reads it through the group's
bool -> tropical cast (true/false as `1_K`/`0_K`, i.e. `0`/`-inf` for max, not `1`/`0`: the cast follows
the statement's annotation, so the rewrite changes values, not only the pad). A name written by two or more
nodes of which one is a scan node is rejected outright (`multiWriterScan`). The topological-order
assertion on the result is made by `collectDefinitions` in `ScheduledValidation.lean`, which wraps
this pass (`desugarMultiWriters` itself does not check order), because the readiness predicate
lives there. -/

namespace LeanNCD

/-- The private name of writer `k` (1-based, schedule order) of `nm`. -/
def collectorName (nm : String) (k : Nat) : String := s!"{nm}#{k}"

/-- The public tensor a private writer name `collectorName nm k` belongs to (everything before the
    last `#`). Only meaningful for names `desugarMultiWriters` generated: any name without a `#`
    is returned unchanged. Used to name the user's tensor in a diagnostic that would otherwise
    name the private clone. -/
def collectorOwner (nm : String) : String :=
  match nm.splitOn "#" with
  | [] | [_] => nm
  | parts => "#".intercalate parts.dropLast

/-- A tensor-bearing declaration cloned under `fresh`: same constructor, element type and axes.
    `none` for axis declarations. -/
def Decl.cloneAs (fresh : String) : Decl → Option Decl
  | .tensor _ ax => some (.tensor fresh ax)
  | .typedTensor ty _ ax => some (.typedTensor ty fresh ax)
  | .predicate _ ax => some (.predicate fresh ax)
  | .linear _ ax b => some (.linear fresh ax b)
  | .typedLinear ty _ ax b => some (.typedLinear ty fresh ax b)
  | .axis .. | .iter .. => none

/-- The plain statement at a schedule position, if that node is `.plain`. -/
def plainAt? (stmts : List ScanStmt) (i : Nat) : Option Stmt :=
  match stmts[i]? with
  | some (.plain s) => some s
  | none | some (.node _) => none

/-- The schedule positions of the nodes that write each name, per name in first-writer order: ONE pass over the
    schedule, the single answer to "which nodes write `nm`" for `scanWriterConflict?`, `writerGroups`,
    `boxedSingleGroups` and `scheduleAlgebras`. Writers are counted per NODE (`ScanStmt.writes` dedups the names within
    one node), so one scan node that writes a name in both its base and recurrence halves is a single writer. An
    association list, not a `HashMap`: the frozen certificates in `experiments/indexed_execution` evaluate
    `collectorShapeObligations` by `cbv`, which cannot reduce string hashing. -/
def writerIndex (stmts : List ScanStmt) : List (String × List Nat) :=
  stmts.zipIdx.foldl (fun acc (sc, i) =>
    sc.writes.foldl (fun acc nm =>
      if acc.any (·.1 == nm) then acc.map fun (n, ws) => if n == nm then (n, ws ++ [i]) else (n, ws)
      else acc ++ [(nm, [i])]) acc) []

/-- The positions of the nodes that write `nm` (empty for an unwritten name), from `writerIndex`. -/
def writersOf (idx : List (String × List Nat)) (nm : String) : List Nat := (idx.lookup nm).getD []

/-- One collected destination: its name, the schedule positions of its writers, in order (two or
    more, or one for a boxed single writer, `boxedSingleGroups`), and whether it is the newly admitted collection
    surface (bounded scatter writers, a boxed single writer: `needsB5`) rather than a legacy all-bare group. -/
structure WriterGroup where
  name    : String
  writers : List Nat
  needsB5 : Bool
  deriving Repr, DecidableEq

/-- The group of `nm` over `writers`, with `needsB5` decided here, once: a single writer (boxed) or any scatter-shaped
    writer. -/
private def WriterGroup.ofWriters (stmts : List ScanStmt) (nm : String) (writers : List Nat) : WriterGroup :=
  { name := nm, writers
    needsB5 := writers.length == 1 || (writers.filterMap (plainAt? stmts)).any fun
      | .scatter .. => true
      | .assign _ ls _ => slotsBecomeScatter ls }

/-- The first name (in first-writer order) written by two or more nodes of which at least one is a
    scan node (`.scan`): plain + scan, or scan + scan. -/
def scanWriterConflict? (stmts : List ScanStmt) (idx : List (String × List Nat)) : Option String :=
  (idx.find? fun (_, ws) =>
    ws.length ≥ 2 && ws.any fun i => match stmts[i]? with | some (.plain _) => false | _ => true).map (·.1)

/-- The names with two or more writers that this pass collects, in first-writer order. A name is
    skipped when one of its writers is a scan node (`desugarMultiWriters` rejects such multi-writer
    names first, through `scanWriterConflict?`). -/
def writerGroups (stmts : List ScanStmt) (idx : List (String × List Nat)) : List WriterGroup :=
  idx.filterMap fun (nm, writers) =>
    let allPlain := writers.all fun i => match plainAt? stmts i with
      | some (.assign ..) | some (.scatter ..) => true
      | _ => false
    if writers.length ≥ 2 && allPlain then some (.ofWriters stmts nm writers) else none

def Decl.tensorAxes? : Decl → Option (List AxisSpec)
  | .tensor _ ax | .typedTensor _ _ ax | .predicate _ ax
  | .linear _ ax _ | .typedLinear _ _ ax _ => some ax
  | .axis .. | .iter .. => none

/-- Select a full-domain basis. An explicit bare scatter is not a fallback assignment. -/
def writerGroupBasis (env : DeclEnv) (stmts : List ScanStmt) (g : WriterGroup) :
    Except CompileError (List LHSSlot) := do
  if let some ax := (env[g.name]?).bind Decl.tensorAxes? then
    let us := ax.map (·.uid)
    unless us.length == us.eraseDups.length do throw (.multiWriterRepeatedBasis g.name)
    return ax.map LHSSlot.free
  let ws := g.writers.filterMap (plainAt? stmts)
  match ws.find? (fun
    | .assign _ ls _ => !slotsBecomeScatter ls && ls.all (fun s => s.freeUID?.isSome)
    | .scatter .. => false) with
  | some s => return producerSlots s.slots
  | none => throw (.multiWriterNeedsDeclaredShape g.name)

/-- B5c: the names with ONE plain writer that is collected like a group of one, so a pinned
    declaration decides the published shape for every writer count (the rule B5b gave groups).

    A name qualifies when its destination is boxed (a tensor declaration with at least one axis, every
    axis UID in `pinned`, and not a `predicate`: D1, bool collection is not admitted for groups
    either; a rank-0 destination has nothing to pad and the D5 test below is vacuous for it) and its
    writer is one of:

    * an explicit scatter whose every slot is `LHSSlot.collectable` (slice B, B-D1: single-axis,
      multi-axis and lowered-constant forms; not a raw `.affine (.const _)`);
    * a plain assign whose slots are distinct free axes;

    **unless a declared axis occurs among the writer's own SOURCE axes** (D5): `tensor Out(i)` with
    `Out[2*i] := X[i]` declares `Out` over its own source axis, so such a writer keeps the derived
    shape. This also covers the identity writer (`tensor S(i)` with `S[i] := A[i]`, same axis and same
    pinned size, so the shape is the declared one already) and a transposed write over the declared
    axes. The exclusion fires whenever ANY declared axis occurs among the writer's own source axes,
    including an IDENTITY slot over a declared axis: with `tensor S(k, b)` pinned, the lone writer
    `S[=3, b]` is not boxed and keeps the derived shape `[4, 3]`, while two such writers (`S[=3, b]`,
    `S[=5, b]`) are collected and publish the declared `[8, 3]` (fixtures `r1Surf`/`r2Surf` in
    `ScatterSurfaceTest`). So for such a writer the published shape depends on the writer count; this is
    the documented consequence of D5, not a defect. Every excluded case keeps today's behaviour. -/
def boxedSingleGroups (env : DeclEnv) (pinned : Std.HashMap UID Nat) (stmts : List ScanStmt)
    (idx : List (String × List Nat)) : List WriterGroup :=
  idx.filterMap fun (nm, writers) =>
    match writers, (env[nm]?).bind Decl.tensorAxes? with
    | [i], some ax =>
        let declUIDs := ax.map (·.uid)
        let boxed := !ax.isEmpty && ax.all (fun a => pinned.contains a.uid) && !(env.declAlgebra nm).isPredicate
        let sourceUIDs (ls : List LHSSlot) : List UID :=
          ls.flatMap fun sl => (idxAffineForm sl.outIdx).2.map (·.2)
        let collected := match plainAt? stmts i with
          | some (.scatter _ ls _) =>
              ls.all LHSSlot.collectable && !(sourceUIDs ls).any declUIDs.contains
          | some (.assign _ ls _) =>
              let us := ls.filterMap (·.freeUID?)
              us.length == ls.length && us.length == us.eraseDups.length &&
                !(sourceUIDs ls).any declUIDs.contains
          | _ => false
        if boxed && collected then some (.ofWriters stmts nm [i]) else none
    | _, _ => none

/-- Source geometry retained across renaming for a post-inference equality check. -/
structure CollectorShapeObligation where
  name : String
  basis : List LHSSlot
  writers : List (List LHSSlot)
  /-- A declared destination whose every axis is pinned by `axis … = n` (`pinned`): writers need only
      fit inside it. Any other group keeps exact extent equality. -/
  boxed : Bool

def collectorShapeObligations (sched : ScheduledProgram) (pinned : Std.HashMap UID Nat) :
    Except CompileError (List CollectorShapeObligation) :=
  let idx := writerIndex sched.stmts
  ((writerGroups sched.stmts idx ++ boxedSingleGroups sched.env pinned sched.stmts idx).filter
    (·.needsB5)).mapM fun g => do
    let boxed := match (sched.env[g.name]?).bind Decl.tensorAxes? with
      | some ax => ax.all (fun a => pinned.contains a.uid)
      | none => false
    return { name := g.name
             basis := ← writerGroupBasis sched.env sched.stmts g
             writers := (g.writers.filterMap (plainAt? sched.stmts)).map Stmt.slots
             boxed }

/-- A group that passed `checkWriterGroup`, with what the desugar needs from the check: the group's agreed sort and its
    coordinate basis (the declared or first-assign basis for a `needsB5` group, writer 1's slots for a legacy all-bare
    group). -/
structure CheckedWriterGroup where
  group : WriterGroup
  sort  : SortAlgebra
  basis : List LHSSlot

/-- Static geometry, agreed sort, then basis/rank checks for bounded scatter groups.
    Legacy all-bare groups instead retain positionwise UID agreement. -/
def checkWriterGroup (env : DeclEnv) (stmts : List ScanStmt) (g : WriterGroup) :
    Except CompileError CheckedWriterGroup := do
  let ws := g.writers.filterMap (plainAt? stmts)
  for s in ws do
    match s with
    | .scatter _ ls _ =>
        unless ls.all LHSSlot.collectable && !(env.declAlgebra g.name).isPredicate do
          throw (.multiWriterScatter g.name)
    | .assign _ ls _ =>
        if slotsBecomeScatter ls ||
            (g.needsB5 && ls.any (fun s => s.freeUID?.isNone)) then
          throw (.multiWriterScatter g.name)
  let agreed ← match writerSort? env ws with
    | none => throw (.multiWriterAlgebra g.name)
    | some a => pure a
  if g.needsB5 then
    let basis ← writerGroupBasis env stmts g
    for s in ws do
      unless s.slots.length == basis.length do
        throw (.rankMismatch g.name basis.length s.slots.length)
    return ⟨g, agreed, basis⟩
  let first := (ws.head?.map Stmt.slots).getD []
  for (s, k) in ws.zipIdx 1 do
    let ls := s.slots
    for (sl, pos) in ls.zipIdx do
      match sl.freeUID?, (first[pos]?).bind LHSSlot.freeUID? with
      | some u, some u0 => unless u == u0 do throw (.writerShapeMismatch g.name k pos)
      | _, _ => throw (.writerShapeMismatch g.name k pos)
    unless ls.length == first.length do
      throw (.writerShapeMismatch g.name k (min ls.length first.length))
  return ⟨g, agreed, first⟩

/-- The collector statement for `T` with `n` writers, built from the group's coordinate basis
    (writer 1's slots for a legacy all-bare group); `agg` is the group's agreed annotation. -/
def collectorStmt (nm : String) (basis : List LHSSlot) (n : Nat) (agg : AggOp) : Stmt :=
  let slots' := producerSlots basis
  let idx := slots'.filterMap LHSSlot.toReadIdx
  .assign nm slots'
    { body := ⟨(List.range n).map fun k => ⟨[.read (collectorName nm (k + 1)) idx]⟩⟩
      nonlin := .identity
      agg }

/-- Additive-collection desugar (decision note §C). Returns the desugared schedule and the
    generated private names in group order. The identity on single-writer schedules.

    Error priority (the first failing check wins, whatever the order of names in the schedule):
    `multiWriterScan` (any name, `scanWriterConflict?`) first; then, per group in first-writer
    order, geometry, algebra, then basis/shape diagnostics (the order of checks
    inside `checkWriterGroup`; a group's failure stops the pass before the next group is looked
    at); `reservedNameCollision` last, after every group has passed. The groups are the multi-writer
    groups in first-writer order, then (when `pinned` is given) the boxed single writers
    (`boxedSingleGroups`) in first-writer order. -/
def desugarMultiWriters (sched : ScheduledProgram) (pinned : Std.HashMap UID Nat := {}) :
    Except CompileError (ScheduledProgram × List String) := do
  let idx := writerIndex sched.stmts
  if let some nm := scanWriterConflict? sched.stmts idx then throw (.multiWriterScan nm)
  let groups := writerGroups sched.stmts idx ++ boxedSingleGroups sched.env pinned sched.stmts idx
  if groups.isEmpty then return (sched, [])
  let mut checked : List CheckedWriterGroup := []
  for g in groups do
    checked := checked ++ [← checkWriterGroup sched.env sched.stmts g]
  let generated := groups.flatMap fun g =>
    (List.range g.writers.length).map fun k => collectorName g.name (k + 1)
  let inventory := routeNameInventory sched
  for (nm, i) in generated.zipIdx do
    if inventory.contains nm || (generated.take i).contains nm then
      throw (.reservedNameCollision nm)
  -- Rename each writer in place; emit the collector right after its group's last writer.
  let stmts := sched.stmts.zipIdx.flatMap fun (sc, i) =>
    match checked.find? (fun c => c.group.writers.contains i) with
    | none => [sc]
    | some { group := g, sort, basis } =>
        let k := g.writers.idxOf i + 1
        let renamed : ScanStmt := match sc with
          | .plain (.assign _ ls r) =>
              let w := Stmt.assign (collectorName g.name k) ls r
              .plain (if w.isSortNeutral then w.withAgg sort.stateAgg else w)
          | .plain (.scatter _ ls r) =>
              let w := Stmt.scatter (collectorName g.name k) ls r
              .plain (if w.isSortNeutral then w.withAgg sort.stateAgg else w)
          | other => other
        if some i == g.writers.getLast? then
          [renamed, .plain (collectorStmt g.name basis g.writers.length sort.stateAgg)]
        else [renamed]
  -- One clone per writer of each DECLARED destination; undeclared destinations get none.
  let clones := groups.flatMap fun g =>
    match sched.decls.find? (fun d => declaredTensorName? d == some g.name) with
    | none => []
    | some d => (List.range g.writers.length).filterMap fun k =>
        d.cloneAs (collectorName g.name (k + 1))
  return ({ sched with
              stmts
              decls := sched.decls ++ clones
              env := clones.foldl (fun m d => m.insert d.name d) sched.env },
          generated)

end LeanNCD
