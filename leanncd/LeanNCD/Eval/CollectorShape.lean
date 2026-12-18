import LeanNCD.DSL.Pipeline.Collect
import LeanNCD.DSL.Pipeline.ScheduledValidation
import LeanNCD.Eval.Error
import LeanNCD.Eval.SizeInfer

namespace LeanNCD.Eval
open Std

/-- Shape rule for newly enabled groups, after ordinary size inference. A boxed group (declared
    destination, every axis pinned) requires each writer's extent to fit the box; every other group
    keeps strict equality. Dimension indices are zero-based; writer indices are one-based schedule
    order. -/
def checkCollectorShapes (obligations : List CollectorShapeObligation)
    (sizes : Std.HashMap UID Nat) : Except ShapeError Unit := do
  for g in obligations do
    let expected ← g.basis.mapM fun sl =>
      match sl.outExtent (fun u => sizes[u]?) with
      | some n => pure n
      | none => throw (.unsizedScatterOutput sl)
    for (slots, k) in g.writers.zipIdx 1 do
      for (sl, dim) in slots.zipIdx do
        let actual ← match sl.outExtent (fun u => sizes[u]?) with
          | some n => pure n
          | none => throw (.unsizedScatterOutput sl)
        let want := expected[dim]?.getD 0
        if g.boxed then
          unless actual ≤ want do
            throw (.writerExtentExceedsBox g.name k dim want actual)
        else
          unless want == actual do
            throw (.writerExtentMismatch g.name k dim want actual)

/-- Private scratch names of boxed groups. Their scatter outputs may be shorter than the box. -/
def boxedScratchNames (obligations : List CollectorShapeObligation) : List String :=
  obligations.flatMap fun g =>
    if g.boxed then (List.range g.writers.length).map (collectorName g.name ∘ (· + 1)) else []

/-- Size inference sees a boxed group's scatter scratches as assignments, so a collector's bare read
    of a short scratch cannot raise the scatter-output `sizeConflict`. Their right-hand reads still
    size axes, as for scan-local scatters. -/
def sizingView (padded : List String) : Stmt → Stmt
  | .scatter nm slots rhs => if padded.contains nm then .assign nm slots rhs else .scatter nm slots rhs
  | s => s

/-- The statements size inference sees for a checked schedule, in schedule order: a top-level
    statement through `sizingView`, and a scan's base and recurrence statements with a scan-local
    scatter presented as an assignment (its LHS describes placement into persistent state, not a
    standalone scatter output whose placement extent should constrain later reads of that state).
    The ONE copy of this flattening: the reference evaluator and the plan compiler both size from it. -/
def sizingStatements (checked : CheckedScheduledProgram) : List Stmt :=
  let padded := boxedScratchNames checked.shapeObligations
  checked.program.stmts.flatMap (fun
    | .plain s => [sizingView padded s]
    | .scan _ _ base recur _ =>
        (base ++ recur).map (fun
          | .scatter nm slots rhs => .assign nm slots rhs
          | s => s))

/-- Size a checked schedule: infer every axis size from the declared sizes and the supplied tensors'
    shapes (`shapeOf`: a concrete `DenseTensor` for the reference evaluator, a static signature for
    the plan compiler), then check the collector shape obligations against the inferred sizes. A
    collector-shape failure keeps the inference warnings, as an inference failure does. The ONE
    sizing pipeline of both entries: `evalScheduled` and `prepareEvalPlan`. -/
def sizeSchedule (checked : CheckedScheduledProgram) (shapeOf : String → Option (List Nat)) :
    Except EvalFailure (HashMap UID Nat × List EvalWarning) := do
  let (sizes, warnings) ← inferAxisSizesCore checked.explicitSizes shapeOf (sizingStatements checked)
  match checkCollectorShapes checked.shapeObligations sizes with
  | .ok () => pure (sizes, warnings)
  | .error e => throw { error := .shape e, warnings }

end LeanNCD.Eval
