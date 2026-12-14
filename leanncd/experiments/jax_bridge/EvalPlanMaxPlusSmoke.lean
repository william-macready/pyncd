import LeanNCD.Eval.Entry
import LeanNCD.Eval.Plan.Adapter32
import EvalPlanCodegen

namespace JaxBridge.MaxPlusSmoke
open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan Std JaxBridge
def dense (s : List Nat) (d : Array Float) : DenseTensor := ⟨s, d⟩
def retag32 (p : TLProgram) : TLProgram :=
  { p with decls := p.decls.map fun d => match d with
      | .typedTensor .f64 n ax => .typedTensor .f32 n ax
      | d => d }
def compile (name : String) (p : TLProgram) : IO ScheduledProgram :=
  match p.compileToScheduled.run 0 with
  | .ok s _ => pure s | .error e _ => throw (IO.userError s!"{name}: {repr e}")
def prepare (name : String) (s : ScheduledProgram) (sig : InputSignature) : IO PreparedPlan :=
  match prepareEvalPlan s sig with
  | .ok p => pure p | .error e => throw (IO.userError s!"{name}: {renderCompileCause e.cause}")

def gateMatrix : Bool := Id.run do
  for alg in [admittedAlgebraMax, admittedAlgebraMin, admittedAlgebraBool] do
    let sigs := if alg == admittedAlgebraBool then
      idSigs.map (fun s => { s with dtype := .bool }) else idSigs
    let .ok c := checkAssign sigs { idAssign with algebra := alg } | return false
    -- Render-only admission: max-plus, min-plus, and (the `.booleanReach` profile) a Boolean statement
    -- over Boolean signatures. Every other door below stays closed for all three.
    unless (renderAffineAssign sigs c).isOk do return false
    unless (checkJaxAssignSupport sigs 7 c).toOption.isNone &&
      (loweringToAffineTableCandidate sigs 7 c).toOption.isNone &&
      (loweringToEinsumCandidate sigs 7 c).toOption.isNone do return false
    let tables := c.plan.terms.map fun t => t.factors.filterMap fun f => match f with
      | .iverson _ => none
      | .read r =>
          let (safeIndex, validMask) := buildFactorTable t.iterationShape r
          some ({ source := r.sourceSlot, safeIndex, validMask } : AffineTableReadCandidate)
    unless (validateAndConstructKernel sigs (.affineTable { semanticAssignment := c, tables })).toOption.isNone &&
      (validateAndConstructKernel sigs (.einsum { semanticAssignment := c, destination := 1, operands := #[#[0, 0]], outputAxes := #[0] })).toOption.isNone do return false
  let .ok c := checkAssign idSigs { idAssign with algebra := admittedAlgebraMax } | return false
  unless (match renderAffineAssign (idSigs.modify 0 (fun s => { s with shape := #[4] })) c with
    | .error (.invalidSignatureContext 0 _) => true | _ => false) do return false
  let .ok iv := checkAssign idSigs { idIversonAssign with algebra := admittedAlgebraMax } | return false
  -- The Iverson lift: a max-plus Iverson factor renders (it was the located `iversonFactor 0 0 _`).
  unless (renderAffineAssign idSigs iv).isOk do return false
  let .ok ivMin := checkAssign idSigs { idIversonAssign with algebra := admittedAlgebraMin } | return false
  unless (renderAffineAssign idSigs ivMin).isOk do return false
  return true

run_cmd unless gateMatrix do throwError "MAX-T3-GATE-MATRIX: render-only admission differs from max-plus, min-plus and Boolean only"

def pyTensor32 (t : DenseTensor32) : String :=
  "{\"shape\": " ++ pyShapeTuple t.shape.toArray ++ ", \"bits\": [" ++
  String.intercalate ", " (t.data.toList.map fun x => toString x.toBits) ++ "]}"

def rawFixture (name : String) (sigs : Array TensorSignature) (a : AssignPlan)
    (store : Array DenseTensor) : IO String := do
  let a32 := { a with algebra := if a.algebra == admittedAlgebraMax then admittedAlgebraF32Max
    else if a.algebra == admittedAlgebraMin then admittedAlgebraF32Min
    else if a.algebra == admittedAlgebra then admittedAlgebraF32 else a.algebra }
  let sigs32 := sigs.map fun s => { s with dtype := if s.dtype == .f64 then .f32 else s.dtype }
  let c ← match checkAssign sigs a with
    | .ok x => pure x | .error e => throw (IO.userError s!"{name}: check64 {repr e}")
  let c32 ← match checkAssignF32 sigs32 a32 with
    | .ok x => pure x | .error e => throw (IO.userError s!"{name}: check32 {repr e}")
  let expected ← match runDenseAssign c store with
    | .ok x => pure x | .error e => throw (IO.userError s!"{name}: run64 {repr e}")
  let store32 : Array DenseTensor32 := store.map fun t => ⟨t.shape, t.data.map Float.toFloat32⟩
  let expected32 ← match runDenseAssign32 c32 store32 with
    | .ok x => pure x | .error e => throw (IO.userError s!"{name}: run32 {repr e}")
  let node ← match renderAffineAssign sigs c with
    | .ok x => pure x | .error e => throw (IO.userError s!"{name}: render64 {repr e}")
  let node32 ← match renderAffineAssign sigs32 c32 with
    | .ok x => pure x | .error e => throw (IO.userError s!"{name}: render32 {repr e}")
  pure ("{\"name\": " ++ pyStrLit name ++ ", \"assign64\": " ++ node ++
    ", \"assign32\": " ++ node32 ++ ", \"store64\": [" ++
    String.intercalate ", " (store.toList.map pyTensorEntry) ++ "], \"store32\": [" ++
    String.intercalate ", " (store32.toList.map pyTensor32) ++ "], \"expected64\": " ++
    pyTensorEntry expected ++ ", \"expected32\": " ++ pyTensor32 expected32 ++ "}")

def vectorRaw (alg : ContractionAlgebra) (r : ReadPlan) (n : Nat) : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[n], algebra := alg
    terms := #[{ contextPos := #[], iterationShape := #[n], outputPos := #[0], reductionPos := #[], factors := #[.read r] }] }

def mixedContextProg : TLProgram := tlprog!{
  axis i : ℕ = 2
  iter t = 4
  tensor f64 X(i), Y(t, i), S(i, t), R(i, t)
  S[i, 0] := X[i]
  R[i, 0] := maxreduce(X[i])
  S[i, t +1] := Y[t, i]
  R[i, t +1] := maxreduce(Y[t, i])
}

/-- Min-plus twin of `mixedContextProg`: the second state is min-plus (init `+inf`). -/
def mixedMinProg : TLProgram := tlprog!{
  axis i : ℕ = 2
  iter t = 4
  tensor f64 X(i), Y(t, i), S(i, t), R(i, t)
  S[i, 0] := X[i]
  R[i, 0] := minreduce(X[i])
  S[i, t +1] := Y[t, i]
  R[i, t +1] := minreduce(Y[t, i])
}

/-- Three states with three distinct inits: real (`0`), max-plus (`-inf`), min-plus (`+inf`). -/
def mixedMaxMinProg : TLProgram := tlprog!{
  axis i : ℕ = 2
  iter t = 4
  tensor f64 X(i), Y(t, i), S(i, t), R(i, t), Q(i, t)
  S[i, 0] := X[i]
  R[i, 0] := maxreduce(X[i])
  Q[i, 0] := minreduce(X[i])
  S[i, t +1] := Y[t, i]
  R[i, t +1] := maxreduce(Y[t, i])
  Q[i, t +1] := minreduce(Y[t, i])
}

def mixedContextFixtureOf (name : String) (prog : TLProgram) (inits : List StateInit) : IO String := do
  let inputs : NamedDenseEnv := HashMap.ofList [("X", dense [2] #[3, 5]), ("Y", dense [4, 2] #[7, 11, 13, 17, 19, 23, 29, 31])]
  let mut fields := []
  for is32 in [false, true] do
    let s ← compile name (if is32 then retag32 prog else prog)
    let inputs32 : NamedDenseEnv32 := inputs.map fun _ t => ⟨t.shape, t.data.map Float.toFloat32⟩
    let sig ← if is32 then match InputSignature.ofDenseInputs32ForDecls s.decls inputs32 with
      | .ok x => pure x | .error e => throw (IO.userError s!"{repr e}")
      else match InputSignature.ofDenseInputsForDecls s.decls inputs with
      | .ok x => pure x | .error e => throw (IO.userError s!"{repr e}")
    let p ← prepare name s sig
    let #[.scan sc] := p.plan.raw.steps | throw (IO.userError "mixed: expected one scan")
    unless sc.states.size == inits.length && inits.all fun i => sc.states.any (·.initValue == i) do
      throw (IO.userError s!"mixed: expected {inits.length} states with the distinct inits {repr inits}")
    let sigs := p.plan.raw.tensorSigs
    let steps := sc.baseBlock.steps.map fun step => match step with
      | .assign base => .assign { base with outputShape := #[], terms := base.terms.map fun t =>
          { t with iterationShape := #[], outputPos := #[], factors := t.factors.map fun f => match f with
            | .read r => .read { r with map := LeanNCD.Eval.Plan.AffineMap.mk (r.map.coeffs.map fun _ => #[]) r.map.bias }
            | .iverson b => .iverson b } }
      | x => x
    let mut block := { sc.baseBlock with steps := steps }
    for step in steps do
      let .assign base := step | throw (IO.userError "mixed: expected base assign")
      block := { block with tensorSigs := block.tensorSigs.modify base.destinationSlot (fun s => { s with shape := #[] }) }
    let writes := sc.baseWrites.map fun w => { w with map := LeanNCD.Eval.Plan.AffineMap.mk (w.map.coeffs.map fun _ => #[]) w.map.bias }
    let sc := { sc with baseBlock := block, baseWrites := writes }
    let c ← match (if is32 then checkScanPlanF32 else checkScanPlan) sigs sc with
      | .ok x => pure x | .error e => throw (IO.userError s!"mixed check: {repr e}")
    let rendered ← match renderScanNode 0 c with
      | .ok x => pure x | .error e => throw (IO.userError s!"mixed render: {repr e}")
    let mut store := sigs.map fun sig =>
      dense sig.shape.toList (Array.replicate (sig.shape.foldl (· * ·) 1) 0)
    for b in p.bindings.requiredInputs.bindings do
      let some t := inputs[b.name]? | throw (IO.userError "missing mixed input")
      store := store.set! b.slot t
    let result ← if is32 then
      match runDenseScan32 c.sigs c (store.map fun t => ⟨t.shape, t.data.map Float.toFloat32⟩) with
      | .ok x => pure ("[" ++ String.intercalate ", " (x.toList.map pyTensor32) ++ "]")
      | .error e => throw (IO.userError s!"mixed run32: {repr e}")
      else match runDenseScan c.sigs c store with
      | .ok x => pure ("[" ++ String.intercalate ", " (x.toList.map pyTensorEntry) ++ "]")
      | .error e => throw (IO.userError s!"mixed run64: {repr e}")
    let suffix := if is32 then "32" else "64"
    fields := fields ++ [pyStrLit ("scan" ++ suffix) ++ ": " ++ rendered,
      pyStrLit ("store" ++ suffix) ++ ": [" ++ String.intercalate ", "
        (store.toList.map fun t => if is32 then pyTensor32 ⟨t.shape, t.data.map Float.toFloat32⟩ else pyTensorEntry t) ++ "]",
      pyStrLit ("expected" ++ suffix) ++ ": " ++ result]
  pure ("{\"name\": " ++ pyStrLit name ++ ", " ++ String.intercalate ", " fields ++ "}")

def mixedContextFixture : IO String :=
  mixedContextFixtureOf "scan_mixed_init_holes" mixedContextProg [.zero, .negInf]

/-- The tropical raw assignment fixtures of one direction: `alg` is `admittedAlgebraMax` with `tag`
    `"max"` or `admittedAlgebraMin` with `"min"`. The max-plus names are historical
    (`bool_to_tropical_{flag}`, `false_source_opposing_infinity`); the min-plus ones carry the tag. The
    min-plus value data mirrors the max-plus data (negated, NaN kept) so that each fixture isolates the
    same reading in the opposite direction. -/
def tropicalRaw (alg : ContractionAlgebra) (tag : String) : IO (List String) := do
  let nan : Float := 0.0 / 0.0
  let inf : Float := 1.0 / 0.0
  let nz : Float := Float.ofBits 9223372036854775808
  let isMax := alg == admittedAlgebraMax
  -- The data of a min-plus fixture is the max-plus data negated (NaN kept).
  let mir (xs : Array Float) : Array Float :=
    if isMax then xs else xs.map fun x => if x.isNaN then x else -x
  let values := #[0, nz, -2, 0.25, nan, inf, -inf]
  let r : ReadPlan := { sourceSlot := 0, sourceShape := #[7], map := LeanNCD.Eval.Plan.AffineMap.mk #[#[1]] #[0], oobPolicy := .zeroPad }
  let mut out := []
  for flag in [true, false] do
    out := out ++ [← rawFixture (if isMax then s!"bool_to_tropical_{flag}" else s!"bool_to_tropical_{tag}_{flag}")
      #[⟨#[7], .bool⟩, ⟨#[7], .f64⟩]
      (vectorRaw alg { r with boolToTropical := flag } 7) #[dense [7] values]]
  let empty : AssignPlan := { contextShape := #[], destinationSlot := 0, outputShape := #[], algebra := alg, terms := #[] }
  out := out ++ [← rawFixture s!"{tag}_empty_terms" #[⟨#[], .f64⟩] empty #[]]
  out := out ++ [← rawFixture s!"{tag}_empty_factors" #[⟨#[], .f64⟩]
    { empty with terms := #[{ contextPos := #[], iterationShape := #[], outputPos := #[], reductionPos := #[], factors := #[] }] } #[]]
  out := out ++ [← rawFixture s!"{tag}_zero_reduction" #[⟨#[], .f64⟩]
    { empty with terms := #[{ contextPos := #[], iterationShape := #[0], outputPos := #[], reductionPos := #[0], factors := #[] }] } #[]]
  let oob : ReadPlan := { r with sourceShape := #[1] }
  out := out ++ [← rawFixture s!"{tag}_bare_oob" #[⟨#[1], .f64⟩, ⟨#[3], .f64⟩]
    (vectorRaw alg oob 3) #[dense [1] #[2]]]
  out := out ++ [← rawFixture s!"{tag}_log_oob_bypass" #[⟨#[0], .f64⟩, ⟨#[3], .f64⟩]
    (vectorRaw alg { oob with sourceShape := #[0], unary := some .log } 3) #[dense [0] #[]]]
  let poison := vectorRaw alg { r with sourceShape := #[1] } 1
  let term := poison.terms[0]!
  -- A false Boolean source is the algebra's zero (`-inf` max-plus, `+inf` min-plus); the real source
  -- carries the OPPOSITE infinity, so the product is NaN.
  out := out ++ [← rawFixture (if isMax then "false_source_opposing_infinity" else s!"false_source_opposing_infinity_{tag}")
    #[⟨#[1], .bool⟩, ⟨#[1], .f64⟩, ⟨#[1], .f64⟩]
    { poison with destinationSlot := 2, terms := #[{ term with factors :=
      #[.read { r with sourceShape := #[1], boolToTropical := true },
        .read { r with sourceSlot := 1, sourceShape := #[1] }] }] }
    #[dense [1] #[0], dense [1] (mir #[inf])]]
  out := out ++ [← rawFixture s!"{tag}_empty_output" #[⟨#[0], .f64⟩]
    { empty with outputShape := #[0], terms := #[{ contextPos := #[], iterationShape := #[0], outputPos := #[0], reductionPos := #[], factors := #[] }] } #[]]
  let scalarRead : ReadPlan := { sourceSlot := 0, sourceShape := #[], map := LeanNCD.Eval.Plan.AffineMap.mk #[] #[], oobPolicy := .zeroPad }
  out := out ++ [← rawFixture s!"{tag}_factor_order_cancellation"
    #[⟨#[], .f64⟩, ⟨#[], .f64⟩, ⟨#[], .f64⟩, ⟨#[], .f64⟩]
    { empty with destinationSlot := 3, terms := #[{ contextPos := #[], iterationShape := #[], outputPos := #[], reductionPos := #[], factors := #[.read scalarRead,
        .read { scalarRead with sourceSlot := 1 }, .read { scalarRead with sourceSlot := 2 }] }] }
    #[dense [] #[18014398509481984], dense [] #[-18014398509481984], dense [] #[1]]]
  out := out ++ [← rawFixture s!"{tag}_reciprocal_partial_oob" #[⟨#[1], .f64⟩, ⟨#[3], .f64⟩]
    (vectorRaw alg { oob with unary := some .recip } 3) #[dense [1] #[2]]]
  -- Three max-plus terms; a different term wins at coordinates 0 (B), 2 (A), 3 (C), 4 (A, -inf in a non-last term), 5 (NaN in a non-last term propagates).
  -- (Min-plus: the negated data, so the winners are the same terms and `-inf` becomes `+inf`.)
  let multiBase := vectorRaw alg { r with sourceShape := #[6] } 6
  let multiTerm := multiBase.terms[0]!
  let multi : AssignPlan := { multiBase with destinationSlot := 3, terms := #[0, 1, 2].map fun s =>
    { multiTerm with factors := #[.read { r with sourceSlot := s, sourceShape := #[6] }] } }
  out := out ++ [← rawFixture s!"{tag}_multi_term_winners" #[⟨#[6], .f64⟩, ⟨#[6], .f64⟩, ⟨#[6], .f64⟩, ⟨#[6], .f64⟩] multi
    #[dense [6] (mir #[1, -inf, 5, -inf, 9, 1]), dense [6] (mir #[2, -inf, 4, 3, -inf, nan]),
      dense [6] (mir #[0, -inf, 3, 7, 2, 2])]]
  return out

def adversarial : IO (List String) := do
  return (← tropicalRaw admittedAlgebraMax "max") ++ [← mixedContextFixture]

def contextProg : TLProgram := tlprog!{
  axis i : ℕ = 2
  iter t = 4
  tensor f64 X(i), Y(t, i), S(i, t)
  S[i, 0] := X[i]
  S[i, t +1] := maxreduce(Y[t, i])
}

/-- Min-plus twin of `contextProg`: one state, initialised at `+inf`. -/
def contextMinProg : TLProgram := tlprog!{
  axis i : ℕ = 2
  iter t = 4
  tensor f64 X(i), Y(t, i), S(i, t)
  S[i, 0] := X[i]
  S[i, t +1] := minreduce(Y[t, i])
}

def contextZeroProg : TLProgram := tlprog!{
  axis i : ℕ = 2
  iter t = 1
  tensor f64 X(i), Y(t, i), S(i, t)
  S[i, 0] := X[i]
  S[i, t +1] := maxreduce(Y[t, i])
}

def contextMinZeroProg : TLProgram := tlprog!{
  axis i : ℕ = 2
  iter t = 1
  tensor f64 X(i), Y(t, i), S(i, t)
  S[i, 0] := X[i]
  S[i, t +1] := minreduce(Y[t, i])
}

def contextFixtureOf (name : String) (prog : TLProgram) (extent : Nat := 4) : IO String := do
  let inputs : NamedDenseEnv := HashMap.ofList [("X", dense [2] #[3, 5]),
    ("Y", dense [extent, 2] (#[7, 11, 13, 17, 19, 23, 29, 31].extract 0 (extent * 2)))]
  let mut fields := []
  for is32 in [false, true] do
    let s ← compile name (if is32 then retag32 prog else prog)
    let inputs32 : NamedDenseEnv32 := inputs.map fun _ t => ⟨t.shape, t.data.map Float.toFloat32⟩
    let sig ← if is32 then match InputSignature.ofDenseInputs32ForDecls s.decls inputs32 with
      | .ok x => pure x | .error e => throw (IO.userError s!"{repr e}")
      else match InputSignature.ofDenseInputsForDecls s.decls inputs with
      | .ok x => pure x | .error e => throw (IO.userError s!"{repr e}")
    let p ← prepare name s sig
    let #[.scan sc] := p.plan.raw.steps | throw (IO.userError "expected scan")
    let sigs := p.plan.raw.tensorSigs
    let #[.assign base] := sc.baseBlock.steps | throw (IO.userError "expected base assign")
    let terms := base.terms.map fun t => { t with iterationShape := #[], outputPos := #[], factors := t.factors.map fun f =>
      match f with
      | .read r => .read { r with map := LeanNCD.Eval.Plan.AffineMap.mk (r.map.coeffs.map fun _ => #[]) r.map.bias }
      | .iverson b => .iverson b }
    let base := { base with outputShape := #[], terms := terms }
    let block := { sc.baseBlock with tensorSigs := sc.baseBlock.tensorSigs.modify base.destinationSlot (fun s => { s with shape := #[] }), steps := #[.assign base] }
    let writes := sc.baseWrites.map fun w => { w with map := LeanNCD.Eval.Plan.AffineMap.mk (w.map.coeffs.map fun _ => #[]) w.map.bias }
    let sc := { sc with baseBlock := block, baseWrites := writes }
    let c ← match (if is32 then checkScanPlanF32 else checkScanPlan) sigs sc with
      | .ok x => pure x | .error e => throw (IO.userError s!"holes check: {repr e}")
    let rendered ← match renderScanNode 0 c with
      | .ok x => pure x | .error e => throw (IO.userError s!"holes render: {repr e}")
    let mut store := sigs.map fun sig =>
      dense sig.shape.toList (Array.replicate (sig.shape.foldl (· * ·) 1) 0)
    for b in p.bindings.requiredInputs.bindings do
      let some t := inputs[b.name]? | throw (IO.userError "missing input")
      store := store.set! b.slot t
    let result ← if is32 then
      match runDenseScan32 c.sigs c (store.map fun t => ⟨t.shape, t.data.map Float.toFloat32⟩) with
      | .ok x => pure ("[" ++ String.intercalate ", " (x.toList.map pyTensor32) ++ "]")
      | .error e => throw (IO.userError s!"holes run32: {repr e}")
      else match runDenseScan c.sigs c store with
      | .ok x => pure ("[" ++ String.intercalate ", " (x.toList.map pyTensorEntry) ++ "]")
      | .error e => throw (IO.userError s!"holes run64: {repr e}")
    let suffix := if is32 then "32" else "64"
    fields := fields ++ [pyStrLit ("scan" ++ suffix) ++ ": " ++ rendered,
      pyStrLit ("store" ++ suffix) ++ ": [" ++ String.intercalate ", "
        (store.toList.map fun t => if is32 then pyTensor32 ⟨t.shape, t.data.map Float.toFloat32⟩ else pyTensorEntry t) ++ "]",
      pyStrLit ("expected" ++ suffix) ++ ": " ++ result]
  pure ("{\"name\": " ++ pyStrLit name ++ ", " ++ String.intercalate ", " fields ++ "}")

def contextFixture : IO String := contextFixtureOf "scan_context_holes" contextProg

/-! ### Boolean (`ordered_boolean_v1`) raw fixtures

Every expected value is Lean's OWN dense evaluation (`runDenseAssign` / `runDenseScan`, binary64 and
binary32) of the same plan that is rendered. Boolean = (factor `min` seeded 1, reduce `max` seeded 0)
over the real carrier; values are not normalised to {0, 1}. Each fixture isolates ONE reading that a
plausible wrong implementation would get differently (tie order, `*` for min, `+` for max, NaN order,
ignored/unstepped include table, wrong pad or seed); the verifier states which in its asserts. -/

def blId (slot n : Nat) : ReadPlan :=
  { sourceSlot := slot, sourceShape := #[n], map := LeanNCD.Eval.Plan.AffineMap.mk #[#[1]] #[0], oobPolicy := .zeroPad }

def blId2 (slot m n : Nat) : ReadPlan :=
  { sourceSlot := slot, sourceShape := #[m, n]
    map := LeanNCD.Eval.Plan.AffineMap.mk #[#[1, 0], #[0, 1]] #[0, 0], oobPolicy := .zeroPad }

/-- A vector statement `Y[i] := ⊕_terms ⊗ factors` over one iteration axis of extent `n`. -/
def blVec (dest n : Nat) (terms : Array (Array FactorPlan)) : AssignPlan :=
  { contextShape := #[], destinationSlot := dest, outputShape := #[n], algebra := admittedAlgebraBool
    terms := terms.map fun fs =>
      { contextPos := #[], iterationShape := #[n], outputPos := #[0], reductionPos := #[], factors := fs } }

/-- `Y[i] := ⊕_k ⊗ factors` over iteration `(i, k)` of extents `m x n`: output position 0, reduction 1. -/
def blRow (m n : Nat) (factors : Array FactorPlan) : TermPlan :=
  { contextPos := #[], iterationShape := #[m, n], outputPos := #[0], reductionPos := #[1], factors := factors }

def blAssign (dest : Nat) (outShape : Array Nat) (terms : Array TermPlan) : AssignPlan :=
  { contextShape := #[], destinationSlot := dest, outputShape := outShape, algebra := admittedAlgebraBool, terms := terms }

def blSig (shape : Array Nat) : TensorSignature := ⟨shape, .bool⟩

def blStepProg : TLProgram := tlprog!{
  axis j : ℕ = 3
  iter l = 4
  predicate Seed(j), S(j, l)
  tensor f64 Closed(j)
  S[j, 0] := Seed[j]
  S[j, l +1] := S[j, l] · [j ≤ l]
  Closed[j] := S[j, 3]
}

/-- The dual `[l ≤ j]`: the include table SHRINKS with the step. The `[j ≤ l]` toy below is monotone
    (a cell it excludes stays 0 forever), so it cannot tell a stepped include table from an unstepped
    step-0 one; this one can. -/
def blStepGeProg : TLProgram := tlprog!{
  axis j : ℕ = 3
  iter l = 4
  predicate Seed(j), S(j, l)
  tensor f64 Closed(j)
  S[j, 0] := Seed[j]
  S[j, l +1] := S[j, l] · [l ≤ j]
  Closed[j] := S[j, 3]
}

def blStepZeroProg : TLProgram := tlprog!{
  axis j : ℕ = 3
  iter l = 1
  predicate Seed(j), S(j, l)
  tensor f64 Closed(j)
  S[j, 0] := Seed[j]
  S[j, l +1] := S[j, l] · [j ≤ l]
  Closed[j] := S[j, 0]
}

/-- The step-dependent toy `S[j, l+1] := S[j, l] · [j ≤ l]` (Boolean scan, stacked include table):
    prepared, rendered and run through Lean's own `runDenseScan` in both precisions. -/
def blScanFixture (name : String) (prog : TLProgram) (inputs : NamedDenseEnv)
    (produced : List (String × DenseTensor) := []) : IO String := do
  let mut fields := []
  for is32 in [false, true] do
    let s ← compile name (if is32 then retag32 prog else prog)
    let inputs32 : NamedDenseEnv32 := inputs.map fun _ t => ⟨t.shape, t.data.map Float.toFloat32⟩
    let sig ← if is32 then match InputSignature.ofDenseInputs32ForDecls s.decls inputs32 with
      | .ok x => pure x | .error e => throw (IO.userError s!"{repr e}")
      else match InputSignature.ofDenseInputsForDecls s.decls inputs with
      | .ok x => pure x | .error e => throw (IO.userError s!"{repr e}")
    let p ← prepare name s sig
    let some c := p.plan.checkedNodes.toList.findSome? (fun n => match n with | .scan c => some c | _ => none)
      | throw (IO.userError s!"{name}: expected one scan node")
    let sigs := p.plan.raw.tensorSigs
    let rendered ← match renderScanNode 0 c with
      | .ok x => pure x | .error e => throw (IO.userError s!"{name} render: {repr e}")
    let mut store := sigs.map fun sig =>
      dense sig.shape.toList (Array.replicate (sig.shape.foldl (· * ·) 1) 0)
    for b in p.bindings.requiredInputs.bindings do
      let some t := inputs[b.name]? | throw (IO.userError s!"{name}: missing input")
      store := store.set! b.slot t
    -- A tensor the program PRODUCES before the scan (a hoisted pre-node the scan reads) is not run here; the caller supplies its value.
    for (pn, t) in produced do
      let some b := p.bindings.materializedNames.toList.find? (·.name == pn)
        | throw (IO.userError s!"{name}: produced tensor {pn} is not a materialized name")
      store := store.set! b.slot t
    let result ← if is32 then
      match runDenseScan32 c.sigs c (store.map fun t => ⟨t.shape, t.data.map Float.toFloat32⟩) with
      | .ok x => pure ("[" ++ String.intercalate ", " (x.toList.map pyTensor32) ++ "]")
      | .error e => throw (IO.userError s!"{name} run32: {repr e}")
      else match runDenseScan c.sigs c store with
      | .ok x => pure ("[" ++ String.intercalate ", " (x.toList.map pyTensorEntry) ++ "]")
      | .error e => throw (IO.userError s!"{name} run64: {repr e}")
    let suffix := if is32 then "32" else "64"
    fields := fields ++ [pyStrLit ("scan" ++ suffix) ++ ": " ++ rendered,
      pyStrLit ("store" ++ suffix) ++ ": [" ++ String.intercalate ", "
        (store.toList.map fun t => if is32 then pyTensor32 ⟨t.shape, t.data.map Float.toFloat32⟩ else pyTensorEntry t) ++ "]",
      pyStrLit ("expected" ++ suffix) ++ ": " ++ result]
  pure ("{\"name\": " ++ pyStrLit name ++ ", " ++ String.intercalate ", " fields ++ "}")

def booleanRaw : IO (List String) := do
  let nan : Float := 0.0 / 0.0
  let inf : Float := 1.0 / 0.0
  let nz : Float := Float.ofBits 9223372036854775808
  let mut out := []
  -- (a) factor-fold tie order: min(+0,-0) = +0 and min(-0,+0) = -0 (first operand on a tie).
  out := out ++ [← rawFixture "bool_min_tie_order" #[blSig #[2], blSig #[2], blSig #[2]]
    (blVec 2 2 #[#[.read (blId 0 2), .read (blId 1 2)]]) #[dense [2] #[0, nz], dense [2] #[nz, 0]]]
  -- (b) max tie order: through a reduction fold (max(+0,-0) = -0, max(-0,+0) = +0: second operand) ...
  out := out ++ [← rawFixture "bool_max_tie_reduction" #[blSig #[2, 2], blSig #[2]]
    (blAssign 1 #[2] #[blRow 2 2 #[.read (blId2 0 2 2)]]) #[dense [2, 2] #[0, nz, nz, 0]]]
  -- ... and through the term fold (two terms, one read each).
  out := out ++ [← rawFixture "bool_max_tie_terms" #[blSig #[2], blSig #[2], blSig #[2]]
    (blVec 2 2 #[#[.read (blId 0 2)], #[.read (blId 1 2)]]) #[dense [2] #[0, nz], dense [2] #[nz, 0]]]
  -- (c) min is not `*`: (0.5,0.5) -> 0.5 (product .25); (2,2) -> 1 (product 4); (-1,2) -> -1; (2,.5) -> .5.
  out := out ++ [← rawFixture "bool_min_not_product" #[blSig #[4], blSig #[4], blSig #[4]]
    (blVec 2 4 #[#[.read (blId 0 4), .read (blId 1 4)]])
    #[dense [4] #[0.5, 2, -1, 2], dense [4] #[0.5, 2, 2, 0.5]]]
  -- (d) max is not `+` at either fold: row max of [[1,1],[.5,.25]] is [1,.5] (sums 2, .75), then the
  -- second term W = [1,.25] folds by max (a term-fold sum would give 2 and .75).
  out := out ++ [← rawFixture "bool_max_not_sum" #[blSig #[2, 2], blSig #[2], blSig #[2]]
    (blAssign 2 #[2] #[blRow 2 2 #[.read (blId2 0 2 2)],
      { contextPos := #[], iterationShape := #[2], outputPos := #[0], reductionPos := #[], factors := #[.read (blId 1 2)] }])
    #[dense [2, 2] #[1, 1, 0.5, 0.25], dense [2] #[1, 0.25]]]
  -- (e) NaN spreads through the factor fold (either operand, even against 2.0) and the reduction.
  out := out ++ [← rawFixture "bool_nan_factor_fold" #[blSig #[4], blSig #[4], blSig #[4]]
    (blVec 2 4 #[#[.read (blId 0 4), .read (blId 1 4)]])
    #[dense [4] #[nan, 1, 2, 0.5], dense [4] #[1, nan, nan, nan]]]
  out := out ++ [← rawFixture "bool_nan_reduction" #[blSig #[3, 3], blSig #[3]]
    (blAssign 1 #[3] #[blRow 3 3 #[.read (blId2 0 3 3)]])
    #[dense [3, 3] #[0.5, nan, 1, nan, 2, 0.5, 2, 0.5, 1]]]
  -- (f) Iverson in a base block: `Y[i,j] := X[i,j] · [i ≤ j]` (excluded cells fold min with 0).
  let ij : PosPredArith := .affine ⟨#[1, 0], 0⟩
  let jj : PosPredArith := .affine ⟨#[0, 1], 0⟩
  out := out ++ [← rawFixture "bool_iverson_base" #[blSig #[3, 3], blSig #[3, 3]]
    (blAssign 1 #[3, 3] #[{ contextPos := #[], iterationShape := #[3, 3], outputPos := #[0, 1], reductionPos := #[], factors := #[.read (blId2 0 3 3), .iverson (.rel .le ij jj)] }])
    #[dense [3, 3] #[0.5, 2, -1, 1, 0.25, 2, -1, 1, 0.5]]]
  -- (g) Iverson inside a reduction: `Y[i] := max_k X[i,k] · [k ≤ i]` (the include spans the reduction axis).
  out := out ++ [← rawFixture "bool_iverson_reduction" #[blSig #[3, 3], blSig #[3]]
    (blAssign 1 #[3] #[blRow 3 3 #[.read (blId2 0 3 3), .iverson (.rel .le jj ij)]])
    #[dense [3, 3] #[0.2, 0.9, 0.5, 0.1, 0.3, 0.8, 0.4, 0.7, 0.6]]]
  -- (h) step-dependent Iverson `[j ≤ l]` in a Boolean scan, stacked step-major.
  out := out ++ [← blScanFixture "bool_scan_step_iverson" blStepProg
    (HashMap.ofList [("Seed", dense [3] #[1, 0.5, 2])])]
  out := out ++ [← blScanFixture "bool_scan_step_iverson_ge" blStepGeProg
    (HashMap.ofList [("Seed", dense [3] #[1, 0.5, 2])])]
  out := out ++ [← blScanFixture "bool_scan_zero" blStepZeroProg
    (HashMap.ofList [("Seed", dense [3] #[1, 0.5, 2])])]
  -- (i) a unary read in a Boolean statement pads with real 0 THEN applies the unary (Lean `gatherFactorWith`).
  out := out ++ [← rawFixture "bool_unary_sqrt_oob" #[blSig #[2], blSig #[4]]
    (blVec 1 4 #[#[.read { (blId 0 2) with unary := some .sqrt }]]) #[dense [2] #[0.25, nz]]]
  out := out ++ [← rawFixture "bool_unary_exp_oob" #[blSig #[2], blSig #[4]]
    (blVec 1 4 #[#[.read { (blId 0 2) with unary := some .exp }]]) #[dense [2] #[0, -inf]]]
  -- (j) a `Closed`-shaped REAL node reading a Boolean source: plain real record, no cast (a hidden
  -- cast would turn 0.5, -3 and 2 into 1). No `-0` source here: the real fold `0 + (-0)` is `+0` in Lean
  -- and in eager JAX but `-0` under `jit` (XLA drops the literal `+0` seed) — a pre-existing
  -- real-path divergence, parked, not a Boolean one.
  out := out ++ [← rawFixture "real_dest_reads_bool_source" #[blSig #[4], ⟨#[4], .f64⟩]
    (vectorRaw admittedAlgebra (blId 0 4) 4) #[dense [4] #[0.5, -3, 2, 0.25]]]
  -- pad / seed pins: bare out-of-bounds read padded (`bool_bare_oob` cannot distinguish a `-inf` pad from
  -- 0; `bool_bare_oob_negzero` below does), empty factor product 1, zero reduction extent 0.
  out := out ++ [← rawFixture "bool_bare_oob" #[blSig #[1], blSig #[3]]
    (blVec 1 3 #[#[.read (blId 0 1)]]) #[dense [1] #[2]]]
  -- `bool_bare_oob` cannot tell a `-inf` pad from the correct pad 0 (min(1, -inf) = -inf, and the
  -- reduce seed max(0, -inf) = 0). `Y[i] := A[i] · B[i+1]` with the last `A` entry `-0` can: the last
  -- read of `B` is out of bounds, min(-0, pad) keeps `-0` only when the pad is `+0`.
  out := out ++ [← rawFixture "bool_bare_oob_negzero" #[blSig #[3], blSig #[3], blSig #[3]]
    (blVec 2 3 #[#[.read (blId 0 3), .read { (blId 1 3) with map := LeanNCD.Eval.Plan.AffineMap.mk #[#[1]] #[1] }]])
    #[dense [3] #[0.5, 0.75, nz], dense [3] #[9, 0.25, 0.5]]]
  out := out ++ [← rawFixture "bool_empty_factors" #[blSig #[]]
    (blAssign 0 #[] #[{ contextPos := #[], iterationShape := #[], outputPos := #[], reductionPos := #[], factors := #[] }]) #[]]
  out := out ++ [← rawFixture "bool_zero_reduction" #[blSig #[]]
    (blAssign 0 #[] #[{ contextPos := #[], iterationShape := #[0], outputPos := #[], reductionPos := #[0], factors := #[] }]) #[]]
  return out

/-- A scan whose BASE block carries an Iverson factor: `D[j, 0] := max_k X[j,k] · [k ≤ j]`, then
    `D[j, t+1] := D[j, t] · U[j]` (max-plus `+`). The base statement is one unstacked include table. -/
def ivBaseProg : TLProgram := tlprog!{
  iter t = 4
  tensor f64 X(j, k), U(j), D(j, t)
  D[j, 0]    := maxreduce(X[j, k] · [k ≤ j])
  D[j, t +1] := maxreduce(D[j, t] · U[j])
}

/-- The real-algebra twin of `ivBaseProg`: `D[j, 0] := sum_k X[j,k] · [k ≤ j]`, then
    `D[j, t+1] := D[j, t] · U[j]` (real product). -/
def ivRealBaseProg : TLProgram := tlprog!{
  iter t = 4
  tensor f64 X(j, k), U(j), D(j, t)
  D[j, 0]    := X[j, k] · [k ≤ j]
  D[j, t +1] := D[j, t] · U[j]
}

/-- Iverson factors on the UNSTACKED (full iteration shape) include-table path of real and max-plus
    nodes, which the step-major stacked scan fixtures (`lin_hist`, `dp_segment`) do not exercise:
    a non-scan max-plus node, a non-scan real node, and a scan base block. Each excluded cell holds a
    finite value LARGER than the surviving cells, so an ignored guard changes the result. -/
def ivUnstacked : IO (List String) := do
  let ij : PosPredArith := .affine ⟨#[1, 0], 0⟩
  let jj : PosPredArith := .affine ⟨#[0, 1], 0⟩
  let row (alg : ContractionAlgebra) : AssignPlan :=
    { blAssign 1 #[3] #[blRow 3 3 #[.read (blId2 0 3 3), .iverson (.rel .le ij jj)]] with algebra := alg }
  let x := dense [3, 3] #[1, 2, 3, 100, 4.5, 5.25, 90, 80.5, 6]
  let sigs : Array TensorSignature := #[⟨#[3, 3], .f64⟩, ⟨#[3], .f64⟩]
  let mut out := []
  -- `Y[i] := max_j X[i,j] · [i ≤ j]` (max-plus: an excluded cell is `-inf + x`).
  out := out ++ [← rawFixture "iv_maxplus_node" sigs (row admittedAlgebraMax) #[x]]
  -- `Y[i] := sum_j X[i,j] · [i ≤ j]` (real: an excluded cell is `0 * x`).
  out := out ++ [← rawFixture "iv_real_node" sigs (row admittedAlgebra) #[x]]
  out := out ++ [← blScanFixture "iv_maxplus_scan_base" ivBaseProg
    (HashMap.ofList [("X", dense [3, 3] #[1, 50, 60, 2, 3, 70, 4, 5, 6]), ("U", dense [3] #[0.5, 1, -2])])]
  -- Real algebra: an excluded cell is `0 * x` (X as above; U chosen non-degenerate).
  out := out ++ [← blScanFixture "iv_real_scan_base" ivRealBaseProg
    (HashMap.ofList [("X", dense [3, 3] #[1, 50, 60, 2, 3, 70, 4, 5, 6]), ("U", dense [3] #[0.5, 2, -1])])]
  return out

/-- Min-plus twin of `ivBaseProg`: `D[j, 0] := min_k X[j,k] · [k ≤ j]`, then `D[j, t+1] := D[j, t] · U[j]`. -/
def ivMinBaseProg : TLProgram := tlprog!{
  iter t = 4
  tensor f64 X(j, k), U(j), D(j, t)
  D[j, 0]    := minreduce(X[j, k] · [k ≤ j])
  D[j, t +1] := minreduce(D[j, t] · U[j])
}

/-- The min-plus twins of the max-plus Iverson fixtures: the data is negated, so each excluded cell
    holds a finite value SMALLER than the surviving cells and an ignored guard changes the result. -/
def ivMinUnstacked : IO (List String) := do
  let ij : PosPredArith := .affine ⟨#[1, 0], 0⟩
  let jj : PosPredArith := .affine ⟨#[0, 1], 0⟩
  let row : AssignPlan :=
    { blAssign 1 #[3] #[blRow 3 3 #[.read (blId2 0 3 3), .iverson (.rel .le ij jj)]] with algebra := admittedAlgebraMin }
  let sigs : Array TensorSignature := #[⟨#[3, 3], .f64⟩, ⟨#[3], .f64⟩]
  return [← rawFixture "iv_minplus_node" sigs row #[dense [3, 3] #[-1, -2, -3, -100, -4.5, -5.25, -90, -80.5, -6]],
    ← blScanFixture "iv_minplus_scan_base" ivMinBaseProg
      (HashMap.ofList [("X", dense [3, 3] #[-1, -50, -60, -2, -3, -70, -4, -5, -6]), ("U", dense [3] #[0.5, 1, -2])])]

/-- Every min-plus case, appended AFTER the max-plus ones: the raw assignment fixtures (real and Boolean
    sources, both precisions inside each record), the mixed scans (real + min; real + max + min), the
    one-`+inf`-state scan, and the Iverson twins. -/
def minCases : IO (List String) := do
  let raw ← tropicalRaw admittedAlgebraMin "min"
  let mixed ← mixedContextFixtureOf "scan_mixed_init_holes_min" mixedMinProg [.zero, .posInf]
  let mixed3 ← mixedContextFixtureOf "scan_mixed_init_holes_maxmin" mixedMaxMinProg [.zero, .negInf, .posInf]
  let ctx ← contextFixtureOf "scan_context_holes_min" contextMinProg
  let zero ← contextFixtureOf "scan_context_zero_min" contextMinZeroProg 1
  let iv ← ivMinUnstacked
  return raw ++ [mixed, mixed3, ctx, zero] ++ iv

/-! ### Scatter into a scan STATE in the max-plus, min-plus and Boolean sorts (slice 1b)

`Z[3 * p + k, t +1] := maxreduce(Wt[k, f] · E[p, f])` (o = 6, p = 2, k = 2): rewritten by `desugarStateScatter` to a scratch
scatter in the state's own sort plus a plain commit. The placement covers the cells 0, 1, 3, 4; cell 2 is an INTERIOR hole and
cell 5 the TAIL past the scratch image, and both hold the sort's `0_K` (`-inf` / `+inf` / `false`). The Lean value pins live in
`ScatterSurfaceTest` (cells from an independent Python model); these fixtures run the same programs on JAX bit-for-bit against
Lean's own `runDenseScan` / `runDenseScan32`. Donor: `blScanFixture`. -/

def stateTropProg (red : String) : TLProgram :=
  if red == "max" then tlprog!{
    iter t = 3
    axis o : ℕ = 6
    axis p : ℕ = 2
    axis k : ℕ = 2
    tensor f64 X(o), W(f, k), Wt(k, f)
    tensor f64 Z(o, t), E(p, f)
    Z[o, 0] := X[o]
    E[p, f] := maxreduce(W[f, k] · Z[3 * p + k, t])
    Z[3 * p + k, t +1] := maxreduce(Wt[k, f] · E[p, f])
  } else tlprog!{
    iter t = 3
    axis o : ℕ = 6
    axis p : ℕ = 2
    axis k : ℕ = 2
    tensor f64 X(o), W(f, k), Wt(k, f)
    tensor f64 Z(o, t), E(p, f)
    Z[o, 0] := X[o]
    E[p, f] := minreduce(W[f, k] · Z[3 * p + k, t])
    Z[3 * p + k, t +1] := minreduce(Wt[k, f] · E[p, f])
  }

def stateBoolProg : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 6
  axis p : ℕ = 2
  axis k : ℕ = 2
  predicate X(o), W(f, k), Wt(k, f)
  predicate Z(o, t), E(p, f)
  tensor f64 Closed(o)
  Z[o, 0] := X[o]
  E[p, f] := W[f, k] · Z[3 * p + k, t]
  Z[3 * p + k, t +1] := Wt[k, f] · E[p, f]
  Closed[o] := Z[o, 2]
}

def stateTropEnv : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "X" (dense [6] #[0.5, -1, 2, 0, 1, -2])
    |>.insert "W" (dense [2, 2] #[1, 0.25, -0.5, 2]) |>.insert "Wt" (dense [2, 2] #[0.5, 1.5, -1, 0.75])

def stateBoolEnv : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "X" (dense [6] #[1, 0, 0, 1, 0, 1])
    |>.insert "W" (dense [2, 2] #[1, 0, 0, 1]) |>.insert "Wt" (dense [2, 2] #[1, 0, 1, 1])

/-- The max-plus and min-plus state-scatter fixtures (appended to `ADVERSARIAL`). -/
def stateScatterTropical : IO (List String) := do
  return [← blScanFixture "state_scatter_trop_max" (stateTropProg "max") stateTropEnv,
          ← blScanFixture "state_scatter_trop_min" (stateTropProg "min") stateTropEnv]

/-- The Boolean state-scatter fixture (appended to `BOOLEAN`). -/
def stateScatterBoolean : IO String :=
  blScanFixture "state_scatter_bool" stateBoolProg stateBoolEnv

/-! ### Several writers to one max-plus state (slice 2)

`state_scatter_group_max`: two recurrence writers to one state, `Z[3 * p + k, t +1] := maxreduce(Wt[k, f] · E[p, f])` and the strided
`Z[2 * q + 1, t +1] := maxreduce(B[q] · Z[q, t])` (o = 6, p = 2, k = 2, q = 2). The group is rewritten to one scratch scatter per writer
and ONE `maxreduce` commit: the writers overlap at cells 1 and 3 (the fold is a max, not a sum) and cells 2 and 5 are covered by neither image (`-inf`).
The Lean value pins live in `ScatterSurfaceTest` (`grpMax`); this fixture runs the program on JAX against Lean's own `runDenseScan` /
`runDenseScan32`. Donor: `stateTropProg`. -/

def stateGroupMaxProg : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 6
  axis p : ℕ = 2
  axis k : ℕ = 2
  tensor f64 X(o), W(f, k), Wt(k, f), B(q)
  tensor f64 Z(o, t), E(p, f)
  Z[o, 0] := X[o]
  E[p, f] := maxreduce(W[f, k] · Z[3 * p + k, t])
  Z[3 * p + k, t +1] := maxreduce(Wt[k, f] · E[p, f])
  Z[2 * q + 1, t +1] := maxreduce(B[q] · Z[q, t])
}

def stateGroupMaxEnv : NamedDenseEnv :=
  stateTropEnv.insert "B" (dense [2] #[1.5, -0.5])

/-- The max-plus state-group fixture (appended to `ADVERSARIAL`). -/
def stateScatterGroup : IO String :=
  blScanFixture "state_scatter_group_max" stateGroupMaxProg stateGroupMaxEnv

/-! ### The repeated-axis state row and the externally driven state scatter, max-plus (slice 3 and the scan-dependence marker)

`state_scatter_diag_max`: the diagonal state row `Z[j, j, t +1] := maxreduce(V[j] · Z[j, j, t])` on `Z(o = 2, d = 2, t)`, rewritten to a
diagonal scratch scatter plus a commit; the off-diagonal cells are `-inf` from step 1 on. `state_scatter_ext_max`: the same diagonal
driven ONLY by the external `U[j, t]`: the scratch is marked scan-dependent, so `t` is bound per step (a hoisted scratch would
`max`-contract it). The Lean value pins live in `ScatterSurfaceTest` (`diagMax`, `diagExt`); these run the programs on JAX against Lean's
own `runDenseScan` / `runDenseScan32`. Donor: `stateGroupMaxProg`. -/

def stateDiagMaxProg : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  axis d : ℕ = 2
  tensor f64 Z(o, d, t), X(o, d), V(j)
  Z[o, d, 0] := X[o, d]
  Z[j, j, t +1] := maxreduce(V[j] · Z[j, j, t])
}

def stateDiagMaxEnv : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "X" (dense [2, 2] #[0.5, -1, 2, 1.5]) |>.insert "V" (dense [2] #[1, -0.5])

def stateExtMaxProg : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 2
  axis d : ℕ = 2
  tensor f64 Z(o, d, t), X(o, d), U(j, t)
  Z[o, d, 0] := X[o, d]
  Z[j, j, t +1] := maxreduce(U[j, t])
}

def stateExtMaxEnv : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "X" (dense [2, 2] #[0.5, -1, 2, 1.5]) |>.insert "U" (dense [2, 3] #[3, 1, 2, -1, 4, 0])

/-- The two diagonal state-scatter fixtures (appended to `ADVERSARIAL`). -/
def stateScatterDiag : IO (List String) := do
  return [← blScanFixture "state_scatter_diag_max" stateDiagMaxProg stateDiagMaxEnv,
          ← blScanFixture "state_scatter_ext_max" stateExtMaxProg stateExtMaxEnv]

/-! ### Several SINGLE-axis shifted writers to one max-plus state (the group trigger)

`state_scatter_shift_group_max`: `Z[1 * q + 1, t +1] := maxreduce(M1[q] · Z[q, t])` and `Z[1 * r + 3, t +1] := maxreduce(M2[r] · Z[r, t])` on `Z(o = 6, t)`
(images {1, 2, 3} and {3, 4, 5}, overlap at 3, cell 0 covered by neither). Neither row is multi-axis or repeated, yet two recurrence writers to one state
were refused until the group trigger covered a writer that is not a commit term. The Lean value pins live in `ScatterSurfaceTest` (`shiftTrop2Max`). -/

def stateShiftGroupMaxProg : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 6
  tensor f64 Z(o, t), X(o), M1(q), M2(r)
  Z[o, 0] := X[o]
  Z[1 * q + 1, t +1] := maxreduce(M1[q] · Z[q, t])
  Z[1 * r + 3, t +1] := maxreduce(M2[r] · Z[r, t])
}

def stateShiftGroupMaxEnv : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "X" (dense [6] #[0, 1, 2, 3, 4, 5])
    |>.insert "M1" (dense [3] #[0.5, 2, 0.25]) |>.insert "M2" (dense [3] #[10, 20, 5])

/-- The max-plus shift-group fixture (appended to `ADVERSARIAL`). -/
def stateScatterShiftGroup : IO String :=
  blScanFixture "state_scatter_shift_group_max" stateShiftGroupMaxProg stateShiftGroupMaxEnv

/-! ### CTC forward, max-plus and Boolean, in two forms (`ctc_shift_{max,bool}`, `ctc_k_{max,bool}`, plus `_trap` variants)

The CTC recurrence of the nonlinear driver's `ctc_shift` / `ctc_k` (record section 42; Lean pins `Eval/Plan/CtcExampleTest.lean`) in the max-plus and Boolean
semirings. The scan holds the PRE-emission forward variable and the emission table `E[o, t]` (`log P` gathered per extended position, or an allowed-label
table) is an INPUT copied to a produced `E` (a read `E[q, t]` of an INPUT table would tie `q` to the table's own axis `o`, 6 vs 7; a pre-node the scan reads, injected into the store as the Lean test does), so the plan is one scan node. The end-of-sequence readout
`(Z[S-2] ⊕ Z[S-1]) · E[., 5]` is folded in numpy against `ctc_reference.py`. The `_trap` tables make a forbidden skip the winning path (max-plus: score -6 against
-15; Boolean: reachable only through it), so only the skip mask passes them.
* trigger form: `Z[o, t +1]`, `Z[1 * q + 1, t +1]`, `Z[1 * r + 2, t +1]`, three writers to one state (the group trigger);
* k-axis form: `Z[s + k, t +1] := W[s, k] · E[s, t] · Z[s, t]` (the multi-axis trigger; the state has 9 rows). -/

def tsNegInf : Float := -1.0 / 0.0

def ctcEtMax : Array Float := #[-1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -0.6041306053367282, -1.1381816024124847, -2.02797574385531, -0.28407260468617146, -1.432855466878769, -2.4191488742256406, -1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -0.6041306053367282, -1.1381816024124847, -2.02797574385531, -0.28407260468617146, -1.432855466878769, -2.4191488742256406, -1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -2.1041306053367284, -0.6381816024124846, -1.2779757438553099, -2.5340726046861715, -0.4328554668787688, -0.9191488742256407, -1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406]
def ctcEtMaxTrap : Array Float := #[-10, -10, -10, -10, -10, -10, -1, -1, -1, -1, -1, -1, -10, -10, -10, -10, -10, -10, -1, -1, -1, -1, -1, -1, -10, -10, -10, -10, -10, -10, -1, -1, -1, -1, -1, -1, -10, -10, -10, -10, -10, -10]
def ctcEtBool : Array Float := #[1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1]
def ctcEtBoolTrap : Array Float := #[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]
def ctcSkT : Array Float := #[tsNegInf, tsNegInf, tsNegInf, 0, tsNegInf]
def ctcSkB : Array Float := #[0, 0, 0, 1, 0]
def ctcWT : Array Float := #[0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, 0, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, tsNegInf]
def ctcWB : Array Float := #[1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0]
def ctcX7T : Array Float := #[0, 0, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf]
def ctcX9T : Array Float := #[0, 0, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf]
def ctcX7B : Array Float := #[1, 1, 0, 0, 0, 0, 0]
def ctcX9B : Array Float := #[1, 1, 0, 0, 0, 0, 0, 0, 0]

def ctcShiftMaxProg : TLProgram := tlprog!{
  iter t = 6
  axis o : ℕ = 7
  axis q : ℕ = 6
  axis r : ℕ = 5
  tensor f64 Z(o, t), X(o), E(o, t), Et(o, t), Sk(r)
  E[o, t] := maxreduce(Et[o, t])
  Z[o, 0] := X[o]
  Z[o, t +1] := maxreduce(E[o, t] · Z[o, t])
  Z[1 * q + 1, t +1] := maxreduce(E[q, t] · Z[q, t])
  Z[1 * r + 2, t +1] := maxreduce(Sk[r] · E[r, t] · Z[r, t])
}

def ctcKMaxProg : TLProgram := tlprog!{
  iter t = 6
  axis o : ℕ = 9
  axis s : ℕ = 7
  axis k : ℕ = 3
  tensor f64 Z(o, t), X(o), E(s, t), Et(s, t), W(s, k)
  E[s, t] := maxreduce(Et[s, t])
  Z[o, 0] := X[o]
  Z[s + k, t +1] := maxreduce(W[s, k] · E[s, t] · Z[s, t])
}

def ctcShiftBoolProg : TLProgram := tlprog!{
  iter t = 6
  axis o : ℕ = 7
  axis q : ℕ = 6
  axis r : ℕ = 5
  predicate Z(o, t), X(o), E(o, t), Et(o, t), Sk(r)
  tensor f64 Closed(o)
  E[o, t] := Et[o, t]
  Z[o, 0] := X[o]
  Z[o, t +1] := E[o, t] · Z[o, t]
  Z[1 * q + 1, t +1] := E[q, t] · Z[q, t]
  Z[1 * r + 2, t +1] := Sk[r] · E[r, t] · Z[r, t]
  Closed[o] := Z[o, 5]
}

def ctcKBoolProg : TLProgram := tlprog!{
  iter t = 6
  axis o : ℕ = 9
  axis s : ℕ = 7
  axis k : ℕ = 3
  predicate Z(o, t), X(o), E(s, t), Et(s, t), W(s, k)
  tensor f64 Closed(o)
  E[s, t] := Et[s, t]
  Z[o, 0] := X[o]
  Z[s + k, t +1] := W[s, k] · E[s, t] · Z[s, t]
  Closed[o] := Z[o, 5]
}

def ctcShiftEnv (et x sk : Array Float) : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "X" (dense [7] x) |>.insert "Et" (dense [7, 6] et) |>.insert "Sk" (dense [5] sk)

def ctcKEnv (et x wt : Array Float) : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "X" (dense [9] x) |>.insert "Et" (dense [7, 6] et) |>.insert "W" (dense [7, 3] wt)

/-- The max-plus CTC fixtures (appended to `ADVERSARIAL`). -/
def ctcMax : IO (List String) := do
  return [← blScanFixture "ctc_shift_max" ctcShiftMaxProg (ctcShiftEnv ctcEtMax ctcX7T ctcSkT) (produced := [("E", dense [7, 6] ctcEtMax)]),
          ← blScanFixture "ctc_k_max" ctcKMaxProg (ctcKEnv ctcEtMax ctcX9T ctcWT) (produced := [("E", dense [7, 6] ctcEtMax)]),
          ← blScanFixture "ctc_shift_max_trap" ctcShiftMaxProg (ctcShiftEnv ctcEtMaxTrap ctcX7T ctcSkT) (produced := [("E", dense [7, 6] ctcEtMaxTrap)]),
          ← blScanFixture "ctc_k_max_trap" ctcKMaxProg (ctcKEnv ctcEtMaxTrap ctcX9T ctcWT) (produced := [("E", dense [7, 6] ctcEtMaxTrap)])]

/-- The Boolean CTC fixtures (appended to `BOOLEAN`). -/
def ctcBool : IO (List String) := do
  return [← blScanFixture "ctc_shift_bool" ctcShiftBoolProg (ctcShiftEnv ctcEtBool ctcX7B ctcSkB) (produced := [("E", dense [7, 6] ctcEtBool)]),
          ← blScanFixture "ctc_k_bool" ctcKBoolProg (ctcKEnv ctcEtBool ctcX9B ctcWB) (produced := [("E", dense [7, 6] ctcEtBool)]),
          ← blScanFixture "ctc_shift_bool_trap" ctcShiftBoolProg (ctcShiftEnv ctcEtBoolTrap ctcX7B ctcSkB) (produced := [("E", dense [7, 6] ctcEtBoolTrap)]),
          ← blScanFixture "ctc_k_bool_trap" ctcKBoolProg (ctcKEnv ctcEtBoolTrap ctcX9B ctcWB) (produced := [("E", dense [7, 6] ctcEtBoolTrap)])]

/-! ### BATCHED CTC forward, max-plus and Boolean (`ctc_b{shift,k}_{max,bool}` plus `_trap`; record section 43)

The programs of `ctc_{shift,k}_{max,bool}` with a leading batch axis `b` over two RAGGED sequences, the program text and data of the batched block of
`Eval/Plan/CtcExampleTest.lean` without its readout (the scan node runs alone; the readout of each sequence is folded in numpy). Sequence 0 is MAIN, sequence 1 has target
`[2, 1]` (padded to 7 extended positions) and five frames; in the `_trap` instances sequence 0 wins only through the forbidden skip and sequence 1 is ordinary. -/

def ctcBShiftMaxProg : TLProgram := tlprog!{
  iter t = 6
  axis b : ℕ = 2
  axis o : ℕ = 7
  axis q : ℕ = 6
  axis r : ℕ = 5
  tensor f64 Z(b, o, t), X(b, o), E(b, o, t), Et(b, o, t), Sk(b, r)
  Z[b, o, 0] := X[b, o]
  E[b, o, t] := maxreduce(Et[b, o, t])
  Z[b, o, t +1] := maxreduce(E[b, o, t] · Z[b, o, t])
  Z[b, 1 * q + 1, t +1] := maxreduce(E[b, q, t] · Z[b, q, t])
  Z[b, 1 * r + 2, t +1] := maxreduce(Sk[b, r] · E[b, r, t] · Z[b, r, t])
}

def ctcBShiftBoolProg : TLProgram := tlprog!{
  iter t = 6
  axis b : ℕ = 2
  axis o : ℕ = 7
  axis q : ℕ = 6
  axis r : ℕ = 5
  predicate Z(b, o, t), X(b, o), E(b, o, t), Et(b, o, t), Sk(b, r)
  tensor f64 Closed(b, o)
  Closed[b, o] := Z[b, o, 5]
  Z[b, o, 0] := X[b, o]
  E[b, o, t] := Et[b, o, t]
  Z[b, o, t +1] := E[b, o, t] · Z[b, o, t]
  Z[b, 1 * q + 1, t +1] := E[b, q, t] · Z[b, q, t]
  Z[b, 1 * r + 2, t +1] := Sk[b, r] · E[b, r, t] · Z[b, r, t]
}

def ctcBKMaxProg : TLProgram := tlprog!{
  iter t = 6
  axis b : ℕ = 2
  axis o : ℕ = 9
  axis s : ℕ = 7
  axis k : ℕ = 3
  tensor f64 Z(b, o, t), X(b, o), E(b, s, t), Et(b, s, t), W(b, s, k)
  Z[b, o, 0] := X[b, o]
  E[b, s, t] := maxreduce(Et[b, s, t])
  Z[b, s + k, t +1] := maxreduce(W[b, s, k] · E[b, s, t] · Z[b, s, t])
}

def ctcBKBoolProg : TLProgram := tlprog!{
  iter t = 6
  axis b : ℕ = 2
  axis o : ℕ = 9
  axis s : ℕ = 7
  axis k : ℕ = 3
  predicate Z(b, o, t), X(b, o), E(b, s, t), Et(b, s, t), W(b, s, k)
  tensor f64 Closed(b, s)
  Closed[b, s] := Z[b, s, 5]
  Z[b, o, 0] := X[b, o]
  E[b, s, t] := Et[b, s, t]
  Z[b, s + k, t +1] := W[b, s, k] · E[b, s, t] · Z[b, s, t]
}

def ctcBShiftMaxMainEnv : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "Et" (dense [2, 7, 6] #[-1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -0.6041306053367282, -1.1381816024124847, -2.02797574385531, -0.28407260468617146, -1.432855466878769, -2.4191488742256406, -1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -0.6041306053367282, -1.1381816024124847, -2.02797574385531, -0.28407260468617146, -1.432855466878769, -2.4191488742256406, -1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -2.1041306053367284, -0.6381816024124846, -1.2779757438553099, -2.5340726046861715, -0.4328554668787688, -0.9191488742256407, -1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -0.6941121864019142, -2.02797574385531, -1.6286273355187022, -0.7252781960613616, -1.8881816024124847, -3.050945763522998, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -2.1941121864019144, -1.2779757438553099, -0.3786273355187019, -1.9752781960613615, -0.6381816024124846, -6.050945763522998, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833]) |>.insert "Sk" (dense [2, 5] #[tsNegInf, tsNegInf, tsNegInf, 0, tsNegInf, tsNegInf, 0, tsNegInf, tsNegInf, tsNegInf]) |>.insert "X" (dense [2, 7] #[0, 0, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, 0, 0, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf])
def ctcBShiftMaxTrapEnv : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "Et" (dense [2, 7, 6] #[-10, -10, -10, -10, -10, -10, -1, -1, -1, -1, -1, -1, -10, -10, -10, -10, -10, -10, -1, -1, -1, -1, -1, -1, -10, -10, -10, -10, -10, -10, -1, -1, -1, -1, -1, -1, -10, -10, -10, -10, -10, -10, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -0.6941121864019142, -2.02797574385531, -1.6286273355187022, -0.7252781960613616, -1.8881816024124847, -3.050945763522998, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -2.1941121864019144, -1.2779757438553099, -0.3786273355187019, -1.9752781960613615, -0.6381816024124846, -6.050945763522998, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833]) |>.insert "Sk" (dense [2, 5] #[tsNegInf, tsNegInf, tsNegInf, 0, tsNegInf, tsNegInf, 0, tsNegInf, tsNegInf, tsNegInf]) |>.insert "X" (dense [2, 7] #[0, 0, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, 0, 0, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf])
def ctcBShiftBoolMainEnv : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "Et" (dense [2, 7, 6] #[1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1]) |>.insert "Sk" (dense [2, 5] #[0, 0, 0, 1, 0, 0, 1, 0, 0, 0]) |>.insert "X" (dense [2, 7] #[1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])
def ctcBShiftBoolTrapEnv : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "Et" (dense [2, 7, 6] #[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1]) |>.insert "Sk" (dense [2, 5] #[0, 0, 0, 1, 0, 0, 1, 0, 0, 0]) |>.insert "X" (dense [2, 7] #[1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])
def ctcBKMaxMainEnv : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "Et" (dense [2, 7, 6] #[-1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -0.6041306053367282, -1.1381816024124847, -2.02797574385531, -0.28407260468617146, -1.432855466878769, -2.4191488742256406, -1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -0.6041306053367282, -1.1381816024124847, -2.02797574385531, -0.28407260468617146, -1.432855466878769, -2.4191488742256406, -1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -2.1041306053367284, -0.6381816024124846, -1.2779757438553099, -2.5340726046861715, -0.4328554668787688, -0.9191488742256407, -1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -0.6941121864019142, -2.02797574385531, -1.6286273355187022, -0.7252781960613616, -1.8881816024124847, -3.050945763522998, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -2.1941121864019144, -1.2779757438553099, -0.3786273355187019, -1.9752781960613615, -0.6381816024124846, -6.050945763522998, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833]) |>.insert "W" (dense [2, 7, 3] #[0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, 0, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, 0, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, tsNegInf]) |>.insert "X" (dense [2, 9] #[0, 0, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, 0, 0, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf])
def ctcBKMaxTrapEnv : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "Et" (dense [2, 7, 6] #[-10, -10, -10, -10, -10, -10, -1, -1, -1, -1, -1, -1, -10, -10, -10, -10, -10, -10, -1, -1, -1, -1, -1, -1, -10, -10, -10, -10, -10, -10, -1, -1, -1, -1, -1, -1, -10, -10, -10, -10, -10, -10, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -0.6941121864019142, -2.02797574385531, -1.6286273355187022, -0.7252781960613616, -1.8881816024124847, -3.050945763522998, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -2.1941121864019144, -1.2779757438553099, -0.3786273355187019, -1.9752781960613615, -0.6381816024124846, -6.050945763522998, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833]) |>.insert "W" (dense [2, 7, 3] #[0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, 0, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, 0, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, tsNegInf]) |>.insert "X" (dense [2, 9] #[0, 0, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, 0, 0, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf])
def ctcBKBoolMainEnv : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "Et" (dense [2, 7, 6] #[1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1]) |>.insert "W" (dense [2, 7, 3] #[1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0]) |>.insert "X" (dense [2, 9] #[1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0])
def ctcBKBoolTrapEnv : NamedDenseEnv :=
  ({} : NamedDenseEnv).insert "Et" (dense [2, 7, 6] #[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1]) |>.insert "W" (dense [2, 7, 3] #[1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0]) |>.insert "X" (dense [2, 9] #[1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0])
def ctcBEtMax : Array Float := #[-1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -0.6041306053367282, -1.1381816024124847, -2.02797574385531, -0.28407260468617146, -1.432855466878769, -2.4191488742256406, -1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -0.6041306053367282, -1.1381816024124847, -2.02797574385531, -0.28407260468617146, -1.432855466878769, -2.4191488742256406, -1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -2.1041306053367284, -0.6381816024124846, -1.2779757438553099, -2.5340726046861715, -0.4328554668787688, -0.9191488742256407, -1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -0.6941121864019142, -2.02797574385531, -1.6286273355187022, -0.7252781960613616, -1.8881816024124847, -3.050945763522998, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -2.1941121864019144, -1.2779757438553099, -0.3786273355187019, -1.9752781960613615, -0.6381816024124846, -6.050945763522998, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833]
def ctcBEtMaxTrap : Array Float := #[-10, -10, -10, -10, -10, -10, -1, -1, -1, -1, -1, -1, -10, -10, -10, -10, -10, -10, -1, -1, -1, -1, -1, -1, -10, -10, -10, -10, -10, -10, -1, -1, -1, -1, -1, -1, -10, -10, -10, -10, -10, -10, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -0.6941121864019142, -2.02797574385531, -1.6286273355187022, -0.7252781960613616, -1.8881816024124847, -3.050945763522998, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -2.1941121864019144, -1.2779757438553099, -0.3786273355187019, -1.9752781960613615, -0.6381816024124846, -6.050945763522998, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833, -0.9441121864019141, -0.52797574385531, -2.128627335518702, -0.9752781960613615, -1.1381816024124847, -0.05094576352299833]
def ctcBEtBool : Array Float := #[1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1]
def ctcBEtBoolTrap : Array Float := #[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1]
/-- The batched max-plus CTC fixtures (appended to `ADVERSARIAL`). -/
def ctcBMax : IO (List String) := do
  return [← blScanFixture "ctc_bshift_max" ctcBShiftMaxProg ctcBShiftMaxMainEnv (produced := [("E", dense [2, 7, 6] ctcBEtMax)]),
          ← blScanFixture "ctc_bk_max" ctcBKMaxProg ctcBKMaxMainEnv (produced := [("E", dense [2, 7, 6] ctcBEtMax)]),
          ← blScanFixture "ctc_bshift_max_trap" ctcBShiftMaxProg ctcBShiftMaxTrapEnv (produced := [("E", dense [2, 7, 6] ctcBEtMaxTrap)]),
          ← blScanFixture "ctc_bk_max_trap" ctcBKMaxProg ctcBKMaxTrapEnv (produced := [("E", dense [2, 7, 6] ctcBEtMaxTrap)])]
/-- The batched Boolean CTC fixtures (appended to `BOOLEAN`). -/
def ctcBBool : IO (List String) := do
  return [← blScanFixture "ctc_bshift_bool" ctcBShiftBoolProg ctcBShiftBoolMainEnv (produced := [("E", dense [2, 7, 6] ctcBEtBool)]),
          ← blScanFixture "ctc_bk_bool" ctcBKBoolProg ctcBKBoolMainEnv (produced := [("E", dense [2, 7, 6] ctcBEtBool)]),
          ← blScanFixture "ctc_bshift_bool_trap" ctcBShiftBoolProg ctcBShiftBoolTrapEnv (produced := [("E", dense [2, 7, 6] ctcBEtBoolTrap)]),
          ← blScanFixture "ctc_bk_bool_trap" ctcBKBoolProg ctcBKBoolTrapEnv (produced := [("E", dense [2, 7, 6] ctcBEtBoolTrap)])]

end JaxBridge.MaxPlusSmoke
def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "usage: MaxPlus OUTPUT.py")
  let adv ← JaxBridge.MaxPlusSmoke.adversarial
  let ctx ← JaxBridge.MaxPlusSmoke.contextFixture
  let zero ← JaxBridge.MaxPlusSmoke.contextFixtureOf "scan_context_zero" JaxBridge.MaxPlusSmoke.contextZeroProg 1
  let bl ← JaxBridge.MaxPlusSmoke.booleanRaw
  let iv ← JaxBridge.MaxPlusSmoke.ivUnstacked
  let mn ← JaxBridge.MaxPlusSmoke.minCases
  let stTrop ← JaxBridge.MaxPlusSmoke.stateScatterTropical
  let stGrp ← JaxBridge.MaxPlusSmoke.stateScatterGroup
  let stDiag ← JaxBridge.MaxPlusSmoke.stateScatterDiag
  let stShift ← JaxBridge.MaxPlusSmoke.stateScatterShiftGroup
  let ctcM ← JaxBridge.MaxPlusSmoke.ctcMax
  let ctcB ← JaxBridge.MaxPlusSmoke.ctcBool
  let ctcBM ← JaxBridge.MaxPlusSmoke.ctcBMax
  let ctcBB ← JaxBridge.MaxPlusSmoke.ctcBBool
  let st := stTrop ++ [stGrp] ++ stDiag ++ [stShift] ++ ctcM ++ ctcBM
  let stb ← JaxBridge.MaxPlusSmoke.stateScatterBoolean
  IO.FS.writeFile out ("ADVERSARIAL = [\n" ++ String.intercalate ",\n" (adv ++ [ctx, zero] ++ iv ++ mn ++ st) ++ "\n]\n" ++
    "BOOLEAN = [\n" ++ String.intercalate ",\n" (bl ++ [stb] ++ ctcB ++ ctcBB) ++ "\n]\n")
  IO.println s!"max-plus: generated {adv.length + 2 + iv.length} checked edge cases, {mn.length} min-plus cases, {st.length} state-scatter cases, {bl.length + 1 + ctcB.length + ctcBB.length} Boolean raw fixtures"
