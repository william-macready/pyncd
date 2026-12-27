import LeanNCD.Eval.Entry
import LeanNCD.DSL.Compile
import EvalPlanCodegen

/-! Bounded plain-projection programs and their Dense binary64 oracle. This executable runs
outside the Lake targets and emits Python records for the real-JAX differential verifier. -/

namespace JaxBridge.EinsumCorpus

open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan Std

private def expectedCount : Nat := 3928

private def axes : List (AxisSpec × Nat) :=
  [(⟨"i", 1⟩, 2), (⟨"j", 2⟩, 3), (⟨"k", 3⟩, 4)]

private structure Tensor where
  name : String
  dims : List (AxisSpec × Nat)

private def selections : List (List (AxisSpec × Nat)) :=
  let singles := axes.map fun a => [a]
  let extend := fun xs => xs.flatMap fun ds =>
    (axes.filter fun a => !(ds.any fun d => d.1.uid == a.1.uid)).map fun a => ds ++ [a]
  let pairs := extend singles
  singles ++ pairs ++ extend pairs

private def tensors : List Tensor :=
  selections.map fun ds => ⟨"T_" ++ String.join (ds.map fun d => d.1.name), ds⟩

private def diagonal : Tensor := ⟨"D", [(⟨"i", 1⟩, 2), (⟨"i", 1⟩, 2)]⟩

private def allInputs : List Tensor := tensors ++ [diagonal]

private structure Assignment where
  dest : Tensor
  terms : List (List Tensor)

private def Assignment.stmt (a : Assignment) : Stmt :=
  let terms : List ProdTerm := a.terms.map fun fs =>
    ⟨fs.map fun f => .read f.name (f.dims.map fun d => .axis d.1)⟩
  .assign a.dest.name (a.dest.dims.map fun d => .free d.1)
    { body := ⟨terms⟩, nonlin := .identity, agg := .sum }

private def cases : List (Nat × List Assignment) :=
  let pairs := tensors.zipIdx.flatMap fun (a, i) =>
    (tensors.drop i).map fun b => (a, b)
  let one := selections.flatMap fun ds => tensors.map fun t =>
    ({ dest := ⟨"Y", ds⟩, terms := [[t]] } : Assignment)
  let pairCases := fun tier terms => selections.flatMap fun ds => pairs.map fun (a, b) =>
    (tier, [({ dest := ⟨"Y", ds⟩, terms := terms a b } : Assignment)])
  let chain := (one.zipIdx.filter fun (_, i) => i % 2 == 0).take 100
  let diags := selections.filter fun ds =>
    ["i", "j", "ji"].contains (String.join (ds.map fun d => d.1.name))
  (one.map fun a => (1, [a])) ++
    pairCases 2 (fun a b => [[a, b]]) ++ pairCases 3 (fun a b => [[a], [b]]) ++
    ((chain.zip (tensors.flatMap fun _ => tensors)).map fun ((a, _), b) =>
      (4, [a, { dest := ⟨"Z", b.dims⟩, terms := [[a.dest, b]] }])) ++
    (diags.map fun ds => (5, [{ dest := ⟨"Y", ds⟩, terms := [[diagonal]] }]))

private def inputEnv : HashMap String DenseTensor :=
  allInputs.zipIdx.foldl (init := {}) fun env (t, i) =>
    let shape := t.dims.map Prod.snd
    let data := (Array.range (DenseTensor.sizeOf shape)).map fun n =>
      (1 + (7 * i + 3 * n) % 11).toFloat
    env.insert t.name ⟨shape, data⟩

private def axisNames (t : Tensor) : List String := t.dims.map fun d => d.1.name

private def renderProgram (assignments : List Assignment) : String :=
  let indices := fun t : Tensor => "[" ++ String.intercalate ", " (axisNames t) ++ "]"
  let read := fun t : Tensor => t.name ++ indices t
  let axisDecls := axes.map fun (a, n) => s!"axis {a.name} : ℕ = {n}"
  let inputs := allInputs.filter fun t =>
    assignments.any fun a => a.terms.flatten.any fun f => f.name == t.name
  let decls := (inputs ++ assignments.map Assignment.dest).map fun t =>
    s!"tensor f64 {t.name}({String.intercalate ", " (axisNames t)})"
  let stmts := assignments.map fun a =>
    let rhs := a.terms.map fun fs => String.intercalate " · " (fs.map read)
    s!"{read a.dest} := {String.intercalate " + " rhs}"
  String.intercalate "\n" (axisDecls ++ decls ++ stmts)

private def missingAxis (a : Assignment) (fs : List Tensor) : Bool :=
  (axisNames a.dest).any fun d => !(fs.any fun f => (axisNames f).contains d)

private def structureOf (assignments : List Assignment) : PyLit :=
  let factors := assignments.flatMap fun a => a.terms.flatten.map fun f => (axisNames a.dest, axisNames f)
  let contracts := factors.any fun (dest, src) => src.any fun d => !dest.contains d
  let permutes := factors.any fun (dest, src) =>
    (dest.filter src.contains) != (src.eraseDups.filter dest.contains)
  .dict [
    ("terms", .list (assignments.map fun a => .list (a.terms.map fun fs => .int fs.length))),
    ("broadcasts", .list (assignments.map fun a => .list (a.terms.map fun fs => .bool (missingAxis a fs)))),
    ("contracts", .bool contracts),
    ("permutes", .bool permutes)]

private def renderTensors (names : Array SlotBinding) (env : HashMap String DenseTensor)
    (exact : Bool) : IO String := do
  let entries ← names.mapM fun b => do
    let some t := env[b.name]? | throw (IO.userError s!"missing tensor {b.name}")
    -- Positive integer inputs <= 11, at most 24 reduction coordinates and two terms per
    -- statement. Even a second statement multiplying the first by 11 stays below 2^53.
    if exact then
      for x in t.data do
        unless x.abs < 9007199254740992.0 && x == x.floor do
          throw (IO.userError s!"Dense output {b.name} is not an exact small integer: {x}")
    pure (pyStrLit b.name ++ ": " ++ pyTensorEntry t)
  pure ("{" ++ String.intercalate ", " entries.toList ++ "}")

private def buildCase (index tier : Nat) (assignments : List Assignment) : IO String := do
  let program := renderProgram assignments
  let fail := fun phase msg => IO.userError s!"case {index} {phase}: {msg}\n{program}"
  let inputs := if tier == 5 then [diagonal] else tensors
  let decls := (axes.map fun (a, n) => Decl.axis a (some n)) ++
    ((inputs ++ assignments.map Assignment.dest).map fun t =>
      Decl.typedTensor .f64 t.name (t.dims.map Prod.fst))
  let p : TLProgram := { decls, stmts := assignments.map Assignment.stmt }
  let sched ← match p.compileToScheduled.run 0 with
    | .ok s _ => pure s
    | .error e _ => throw (fail "compile" (reprStr e))
  let prepared ← match prepareEvalPlan sched (InputSignature.ofDenseInputs inputEnv) with
    | .ok p => pure p
    | .error e => throw (fail "prepare" (PlanCompileCause.render e.cause))
  let report ← match runPreparedDense prepared inputEnv with
    | .ok r => pure r
    | .error e => throw (fail "Dense run" (reprStr e.cause))
  unless prepared.plan.checkedNodes.size == assignments.length do
    throw (fail "prepare" "expected one plan node per assignment")
  let generated := match generateNamed .einsumOnly prepared with
    | .ok src => "\"source\": " ++ pyStrLit src ++ ", \"refusal\": None, \"cause\": None"
    | .error e =>
      let text := reprStr e
      -- Repr prefixes its located error with the qualified constructor name.
      let ctor := ((text.takeWhile fun c => !c.isWhitespace).toString.splitOn ".").getLast!
      "\"source\": None, \"refusal\": " ++ pyStrLit text ++ ", \"cause\": " ++ pyStrLit ctor
  let inputSrc ← renderTensors prepared.bindings.requiredInputs.bindings inputEnv false
  let expected ← renderTensors prepared.bindings.materializedNames report.env true
  pure ("{\"index\": " ++ toString index ++ ", \"tier\": " ++ toString tier ++
    ", \"program\": " ++ pyStrLit program ++ ", \"structure\": " ++ (structureOf assignments).print ++
    ", \"inputs\": " ++ inputSrc ++ ", \"expected\": " ++ expected ++ ", " ++ generated ++ "}")

private def allowedRefusals : List (Nat × String) := []

def run (args : List String) : IO Unit := do
  let outputPath := args.head?.getD "generated_evalplan_einsum_corpus.py"
  unless cases.length == expectedCount && expectedCount <= 5000 do
    throw (IO.userError s!"expected {expectedCount} cases (cap 5000), got {cases.length}")
  let mut rendered : Array String := #[]
  for ((tier, assignments), index) in cases.zipIdx do
    rendered := rendered.push (← buildCase index tier assignments)
  let allowList := allowedRefusals.map fun (i, name) => s!"{i}: {pyStrLit name}"
  IO.FS.writeFile outputPath ("# Generated by EvalPlanEinsumCorpus.lean; do not edit.\n" ++
    "ALLOWED_REFUSALS = {" ++ String.intercalate ", " allowList ++ "}\n" ++
    "CASES = [\n" ++ String.intercalate ",\n" rendered.toList ++ "\n]\n")
  IO.println s!"Generated {outputPath} with {rendered.size} cases"

end JaxBridge.EinsumCorpus

def main := JaxBridge.EinsumCorpus.run
