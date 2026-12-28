import LeanNCD.Eval.Entry
import LeanNCD.DSL.Compile
import LeanNCD.Eval.Plan.Adapter32
import EvalPlanCodegen
import Batteries.Tactic.OpenPrivate

/-!
# `renderScanNode` structural pins on the two-layer transformer scan

The plan is the real checked scan of the two-layer transformer (as `scanProg` in `EvalPlanNonlinSmoke.lean`;
`iter l = 3`, history extent 3 = two steps, state `H(q, m, l)` of shape `[3, 4, 3]`, untied weights read
as `W[l, ...]`), built through `compileToScheduled` -> `prepareEvalPlan`. Only SIGNATURES matter here
(zero-filled inputs): every pin below is VALUE-INDEPENDENT and is computed from the plan's own geometry
with plain loops, never copied from the emitted string.
-/

namespace ScanAffineEmitTest

open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan Std
open JaxBridge
-- `lowerScanBlockNodes` is private to the generator; pin (a) below needs the per-block node array.
open private lowerScanBlockNodes from EvalPlanCodegen

def zeros (shape : List Nat) : DenseTensor :=
  ⟨shape, Array.replicate (shape.foldl (· * ·) 1) 0.0⟩

def inputs : HashMap String DenseTensor :=
  HashMap.ofList
    [ ("X", zeros [3, 4])
    , ("W_Q", zeros [3, 2, 2, 4]), ("W_K", zeros [3, 2, 2, 4]), ("W_V", zeros [3, 2, 2, 4])
    , ("W_O", zeros [3, 4, 2, 2]), ("W_in", zeros [3, 4, 4]), ("W_out", zeros [3, 4, 4])
    , ("Inv", zeros [4]), ("Eps", zeros [3]) ]

def scanProg64 : TLProgram := tlprog!{
  iter l = 3
  axis s : ℕ = 3
  tensor f64 X(q, m), W_Q(l, h, k, m), W_K(l, h, k, m), W_V(l, h, k, m), W_O(l, m, h, k)
  tensor f64 W_in(l, d, m), W_out(l, m, d), Inv(m), Eps(q)
  tensor f64 H(q, m, l)
  tensor f64 Q(q, h, k), K(s, h, k), V(s, h, k), S(h, q, s), AttnOut(q, h, k), Attn(q, m)
  tensor f64 Z1(q, m), Ss1(q), Ve1(q), Sd1(q), A(q, m), F(q, d), Y(q, m)
  tensor f64 Z2(q, m), Ss2(q), Ve2(q), Sd2(q)
  H[q, m, 0]       := X[q, m]
  Q[q, h, k]       := W_Q[l, h, k, m] · H[q, m, l]
  K[s, h, k]       := W_K[l, h, k, m] · H[s, m, l]
  V[s, h, k]       := W_V[l, h, k, m] · H[s, m, l]
  S[h, q, s.]      := softmax(where s ≤ q)(Q[q, h, k] · K[s, h, k])
  AttnOut[q, h, k] := S[h, q, s] · V[s, h, k]
  Attn[q, m]       := W_O[l, m, h, k] · AttnOut[q, h, k]
  Z1[q, m]         := Attn[q, m] + H[q, m, l]
  Ss1[q]           := Z1[q, m] · Z1[q, m] · Inv[m]
  Ve1[q]           := Ss1[q] + Eps[q]
  Sd1[q]           := sqrt(Ve1[q])
  A[q, m]          := Z1[q, m] / Sd1[q]
  F[q, d]          := relu(W_in[l, d, m] · A[q, m])
  Y[q, m]          := W_out[l, m, d] · F[q, d]
  Z2[q, m]         := Y[q, m] + A[q, m]
  Ss2[q]           := Z2[q, m] · Z2[q, m] · Inv[m]
  Ve2[q]           := Ss2[q] + Eps[q]
  Sd2[q]           := sqrt(Ve2[q])
  H[q, m, l +1]    := Z2[q, m] / Sd2[q]
}

def prepared : Option PreparedPlan :=
  match prog.compileToScheduled.run 0 with
  | .error _ _ => none
  | .ok s _ =>
    match prepareEvalPlan s (InputSignature.ofDenseInputs inputs) with
    | .ok p => some p
    | .error _ => none
where prog := scanProg64

/-- The plan's one scan node and its outer step index. -/
def scanNode : Option (Nat × CheckedScanPlan) :=
  match prepared with
  | none => none
  | some p => p.plan.checkedNodes.toList.zipIdx.findSome? fun (n, i) =>
      match n with | .scan c => some (i, c) | _ => none

def withScan (f : Nat → CheckedScanPlan → Bool) : Bool :=
  match scanNode with | some (i, c) => f i c | none => false

def rendered (i : Nat) (c : CheckedScanPlan) : String :=
  match renderScanNode i c with | .ok s => s | .error _ => ""

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

-- Sanity: the plan is the one we think it is (one scan, one state of shape [3,4,3], T = 2 steps).
#guard withScan fun _ c =>
  c.raw.states.size == 1 && c.stepExtents == #[2] &&
  (c.sigs[c.raw.states[0]!.destSlot]?.map (·.shape)) == some #[3, 4, 3]
#guard withScan fun i c => (renderScanNode i c).toOption.isSome

-- (a) one node record per block step, in both blocks, and every record appears in the scan record.
#guard withScan fun i c =>
  let r := rendered i c
  (match lowerScanBlockNodes i c.stepExtents.size none c.checkedBase with
    | .ok ns => ns.size == c.raw.baseBlock.steps.size && ns.all (fun n => has r n.encode.print)
    | .error _ => false) &&
  (match lowerScanBlockNodes i c.stepExtents.size (some [[0], [1]]) c.checkedStep with
    | .ok ns => ns.size == c.raw.stepBlock.steps.size && ns.size > 1 && ns.all (fun n => has r n.encode.print)
    | .error _ => false)

-- (b) write index tables: state `H[q, m, l]` of shape `[3, 4, 3]`. The step write sends the layer
-- output `[3, 4]` at context `r` to `H[q, m, r + 1]`: step-major, then `(q, m)` row-major, flat offset
-- `(q * 4 + m) * 3 + (r + 1)`. The base write sends `X[q, m]` to `H[q, m, 0]`.
def expectedStepIndex : List Nat :=
  (List.range 2).flatMap fun r => (List.range 3).flatMap fun q =>
    (List.range 4).map fun m => (q * 4 + m) * 3 + (r + 1)
def expectedBaseIndex : List Nat :=
  (List.range 3).flatMap fun q => (List.range 4).map fun m => (q * 4 + m) * 3

#guard expectedStepIndex.length == 2 * 12
#guard withScan fun i c =>
  let r := rendered i c
  has r ("\"state\": 0, \"index\": " ++ pyNatListLit expectedStepIndex.toArray) &&
  has r ("\"state\": 0, \"index\": " ++ pyNatListLit expectedBaseIndex.toArray)

-- (c) a weight read's table is STACKED over the step axis: the step block's `W_Q[l, h, k, m]` read has
-- a term iteration shape `[T, local...]` with the step axis at position 0, a table of length
-- `T * local`, and step `r`'s slice addresses layer `r` of the weight: flat `r*16 + h*8 + k*4 + m`.
def weightRead (c : CheckedScanPlan) : Option (TermPlan × ReadPlan) :=
  c.raw.stepBlock.steps.toList.findSome? fun st => match st with
    | .assign a => a.terms.toList.findSome? fun t => t.factors.toList.findSome? fun f => match f with
        | .read r => if r.sourceShape == #[3, 2, 2, 4] then some (t, r) else none
        | .iverson _ => none
    | _ => none

def expectedLayerSlice (r : Nat) : List Nat :=
  (List.range 3).flatMap fun _q => (List.range 2).flatMap fun h => (List.range 2).flatMap fun k =>
    (List.range 4).map fun m => r * 16 + h * 8 + k * 4 + m

#guard withScan fun i c =>
  match weightRead c with
  | none => false
  | some (t, f) =>
    let (idxs, masks) := buildFactorTable t.iterationShape f
    t.contextPos == #[0] && t.iterationShape == #[2, 3, 2, 2, 4] &&
    idxs.size == 2 * 48 && masks.all id &&
    idxs.toList.take 48 == expectedLayerSlice 0 &&
    (idxs.toList.drop 48).take 48 == expectedLayerSlice 1 &&
    has (rendered i c) ("\"safe_index\": " ++ pyNatListLit idxs)

-- The step block's assignments carry the context contract; pointwise/axiswise records are present.
#guard withScan fun i c =>
  let r := rendered i c
  has r "\"context_pos\": [0]" && has r "\"kind\": \"scan\"" && has r "\"step_count\": 2" &&
  has r "\"kind\": \"pointwise\"" && has r "\"kind\": \"axiswise\"" && has r "\"include\""

/-! ### Boolean reachability (`.booleanReach`) emitter pins

Donors: `brReach` (`reachProg`, copied verbatim from `EvalPlanLogicSmoke.lean` / `ScanJaxGateTest.lean`;
a Boolean scan state `Reach` plus a later real `Closed` reading it) and `brStep`, the step-dependent toy
`S[j, l+1] := S[j, l] · [j ≤ l]`. The Iverson `include` tables are pinned against the plan's OWN geometry
(plain loops), never copied from the emitted string. -/

def brReach : TLProgram := tlprog!{
  axis i : ℕ = 6, j : ℕ = 6, k : ℕ = 6
  iter h = 7
  predicate Edge(i, j), Reach(i, j, h)
  tensor f64 Closed(i, j)
  Reach[i, j, 0] := [i = j]
  Reach[i, j, h +1] := Reach[i, j, h] + Reach[i, k, h] · Edge[k, j]
  Closed[i, j] := Reach[i, j, 6]
}

def brStep : TLProgram := tlprog!{
  axis j : ℕ = 3
  iter l = 4
  predicate Seed(j), S(j, l)
  S[j, 0] := Seed[j]
  S[j, l +1] := S[j, l] · [j ≤ l]
}

def brRetag32 (p : TLProgram) : TLProgram :=
  { p with decls := p.decls.map fun d => match d with
      | .typedTensor .f64 n ax => .typedTensor .f32 n ax
      | d => d }

def brEdgeEnv : NamedDenseEnv := HashMap.ofList [("Edge", ⟨[6, 6], Array.replicate 36 0.0⟩)]
def brSeedEnv : NamedDenseEnv := HashMap.ofList [("Seed", ⟨[3], #[1.0, 0.0, 1.0]⟩)]

def brPrepared? (p : TLProgram) (env : NamedDenseEnv) (f32 : Bool) : Option PreparedPlan :=
  match ((if f32 then brRetag32 p else p).compileToScheduled).run 0 with
  | .error _ _ => none
  | .ok sched _ =>
    if f32 then
      match InputSignature.ofDenseInputs32ForDecls sched.decls
          (env.map fun _ t => ⟨t.shape, t.data.map Float.toFloat32⟩) with
      | .ok sig => (prepareEvalPlan sched sig).toOption
      | .error _ => none
    else
      match InputSignature.ofDenseInputsForDecls sched.decls env with
      | .ok sig => (prepareEvalPlan sched sig).toOption
      | .error _ => none

def brRendered? (p : TLProgram) (env : NamedDenseEnv) (f32 : Bool) : Option String :=
  (brPrepared? p env f32).bind fun pp => (renderAffinePlanNamed pp).toOption

def brCount (s sub : String) : Nat := (s.splitOn sub).length - 1

def brIverson (table : List Nat) : String :=
  "{\"tag\": \"iverson\", \"include\": " ++ pyNatListLit table.toArray ++ "}"

-- The donors prepare and render in both precisions.
#guard (brRendered? brReach brEdgeEnv false).isSome
#guard (brRendered? brReach brEdgeEnv true).isSome

-- (a) `reachProg`: the Boolean base and step statements are tagged Boolean (two assignment nodes:
-- the base block's and the step block's), every step read carries `tag: read` with an explicit
-- `real_to_bool: False` and NO `bool_to_tropical` (that key is max-plus-only), the scan record has no
-- `state_init`, and the one Iverson factor (the base statement `[i = j]`) is the identity diagonal of
-- the 6x6 iteration shape, in `allCoords` order.
def brDiag6 : List Nat :=
  (List.range 6).flatMap fun i => (List.range 6).map fun j => if i == j then 1 else 0

#guard match brRendered? brReach brEdgeEnv false with
  | none => false
  | some s =>
    brDiag6.length == 36 &&
    brCount s "\"algebra\"" == 2 && brCount s "\"algebra\": \"boolean\"" == 2 &&
    brCount s "\"semantics\": \"ordered_boolean_v1\"" == 2 &&
    brCount s "\"tag\": \"read\"" == 3 && brCount s "real_to_bool\": False" == 3 &&
    brCount s "\"tag\": \"iverson\"" == 1 && brCount s "\"include\"" == 1 &&
    has s (brIverson brDiag6) &&
    brCount s "bool_to_tropical" == 0 && brCount s "state_init" == 0

-- The `Closed`-shaped node (a real sum-product destination reading the Boolean state) is the ACCEPT/
-- REFUSE contrast inside the same plan: a plain real record, NO `algebra`/`semantics`/`tag` key — the
-- silent-miscompile hazard if Boolean metadata leaked onto (or off) either side. Rendered through the
-- public single-node renderer; the plan's `Closed` step is its only terminal assignment.
#guard match brPrepared? brReach brEdgeEnv false with
  | none => false
  | some pp =>
    match pp.plan.checkedNodes.findSome? (fun | .local (.assign a) => some a | _ => none) with
    | none => false
    | some a =>
      match renderAffineAssign pp.plan.raw.tensorSigs a with
      | .error _ => false
      | .ok r =>
        brCount r "\"algebra\"" == 0 && brCount r "\"semantics\"" == 0 && brCount r "\"tag\"" == 0 &&
        brCount r "\"source_slot\": 1" == 1

-- (b) the binary32 retag renders like binary64 except for the plan's `"storage"` entry: the tables are
-- dtype-free (shapes, index, mask and include tables, algebra tags) and the Boolean algebra's constants
-- are the same `.bool` ones at both precisions.
#guard (brRendered? brReach brEdgeEnv true).map (·.replace "\"float32\"" "\"float64\"") == brRendered? brReach brEdgeEnv false
#guard (brRendered? brReach brEdgeEnv true).isSome

-- (c) step-dependent predicate `[j ≤ l]` in a step block (j = 3, steps r = 0..2): the include table is
-- STACKED step-major like the term's read tables, entry `(r, j)` holds iff `j ≤ r`.
def brStepInclude : List Nat :=
  (List.range 3).flatMap fun r => (List.range 3).map fun j => if j ≤ r then 1 else 0

#guard brStepInclude.length == 9
#guard match brRendered? brStep brSeedEnv false with
  | none => false
  | some s =>
    has s (brIverson brStepInclude) && brCount s "\"include\"" == 1 &&
    brCount s "\"algebra\": \"boolean\"" == 2 && brCount s "\"context_pos\": [0]" == 1

-- Step-aware masks: a step mask over the scan's own axis reads the live step coordinate
-- (`maskContextRank = 1`). The renderer stacks its include table STEP-MAJOR (`j = 3`, steps
-- `r = 0..2`, entry `(r, j)` holds iff `j ≤ r`) and marks the record `"mask_context_rank": 1`. The
-- shape-major order would read `[1,1,1, 0,1,1, 0,0,1]`; the old coordinate-0 reading `[1,0,0]` at
-- every step. The neighbour, a mask over the output axis only, keeps rank 0: a static table, no
-- marker.
def smStepProg : TLProgram := tlprog!{ iter l = 4
  tensor f64 X(j), S(j, l)
  S[j, 0]      := X[j]
  S[j., l +1]  := softmax(where j ≤ l)(S[j, l]) }
def smOutputProg : TLProgram := tlprog!{ iter l = 4
  tensor f64 X(j), S(j, l)
  S[j, 0]      := X[j]
  S[j., l +1]  := softmax(where j ≤ 1)(S[j, l]) }
def smEnv : NamedDenseEnv := HashMap.ofList [("X", ⟨[3], #[0.0, 0.0, 0.0]⟩)]
def smRendered? (p : TLProgram) (env : NamedDenseEnv) : Option String :=
  (brPrepared? p env false).bind fun pp => (renderAffinePlanNamed pp).toOption
#guard match smRendered? smStepProg smEnv with
  | some s => has s "\"include\": [1, 0, 0, 1, 1, 0, 1, 1, 1], \"mask_context_rank\": 1}" &&
      brCount s "\"mask_context_rank\"" == 1
  | none => false
#guard match smRendered? smOutputProg smEnv with
  | some s => has s "\"include\": [1, 1, 0]}" && brCount s "\"mask_context_rank\"" == 0
  | none => false

-- Zero steps (`iter l = 1`): the step block still renders (the runtime validates it without running
-- it), with an EMPTY stacked table and the marker.
def smZeroProg : TLProgram := tlprog!{ iter l = 1
  tensor f64 X(j), S(j, l)
  S[j, 0]      := X[j]
  S[j., l +1]  := softmax(where j ≤ l)(S[j, l]) }
#guard match smRendered? smZeroProg smEnv with
  | some s => has s "\"step_count\": 0" && has s "\"include\": [], \"mask_context_rank\": 1}"
  | none => false

-- Gate agreement (finding M5 of the Lean slice): for every scan node of these plans the support gate
-- `checkJaxScanSupport` and the renderer `renderScanNode` give the same verdict.
def smGateAgrees (p : TLProgram) (env : NamedDenseEnv) : Bool :=
  match brPrepared? p env false with
  | none => false
  | some pp => pp.plan.checkedNodes.toList.zipIdx.all fun (n, i) =>
      match n with
      | .scan c => (checkJaxScanSupport i c (profile := .booleanReach)).toOption.isSome ==
          (renderScanNode i c).toOption.isSome
      | _ => true
#guard smGateAgrees smStepProg smEnv && smGateAgrees smOutputProg smEnv && smGateAgrees smZeroProg smEnv

-- The rectangular grid stacks the mask and writes by row, with two local entries per step.
def smGridProg : TLProgram := tlprog!{ iter r = 3, c = 4
  tensor f64 X(j, r), G(j, r, c)
  G[j, r, 0]          := X[j, r]
  G[j., r +1, c +1]   := softmax(where r ≤ c)(G[j, r, c]) }
def smGridEnv : NamedDenseEnv := HashMap.ofList [("X", ⟨[2, 3], #[0.0, 1.0, 5.0, 1.0, 2.0, 7.0]⟩)]
#guard match smRendered? smGridProg smGridEnv with
  | some s => has s "\"index\": [5, 17, 6, 18, 7, 19, 9, 21, 10, 22, 11, 23]"
  | none => false
#guard smGateAgrees smGridProg smGridEnv

def rc2Record := smRendered? (tlprog!{ iter l = 3
  tensor f64 S(j,l), X0(j), W(j,k)
  S[j,0] := X0[j]
  S[j,l +1] := relu(S[j,l] · W[j,k]) })
  (HashMap.ofList [("X0", ⟨[1], #[1]⟩), ("W", ⟨[1,1], #[1]⟩)])
#guard rc2Record == some r#"{"num_slots": 3, "input_slots": [0, 1], "storage": "float64", "input_shapes": [[1], [1, 1]], "required_inputs": [("X0", 0), ("W", 1)], "materialized": [("S", 2)], "nodes": [{"kind": "scan", "dests": [2], "state_shapes": [[1, 3]], "step_count": 2, "base": {"num_slots": 2, "input_slots": [0], "nodes": [{"dest": 1, "output_shape": [1], "terms": [{"iteration_shape": [1], "output_pos": [0], "reduction_pos": [], "factors": [{"source_slot": 0, "safe_index": [0], "mask": [True]}]}]}]}, "base_captures": [{"input_slot": 0, "external": 0}], "base_writes": [{"output_slot": 1, "state": 0, "index": [0]}], "step": {"num_slots": 4, "input_slots": [0, 1], "nodes": [{"dest": 2, "output_shape": [1], "terms": [{"iteration_shape": [2, 1, 1], "output_pos": [1], "reduction_pos": [2], "factors": [{"source_slot": 0, "safe_index": [0, 1], "mask": [True, True]}, {"source_slot": 1, "safe_index": [0, 0], "mask": [True, True]}]}], "context_pos": [0]}, {"kind": "pointwise", "source": 2, "dest": 3, "shape": [1], "fn": "relu"}]}, "step_captures": [{"input_slot": 0, "state": 0}, {"input_slot": 1, "external": 1}], "step_writes": [{"output_slot": 3, "state": 0, "index": [1, 2]}]}]}"#

def cubeProg : TLProgram := tlprog!{ iter a = 2, b = 2, d = 2
  tensor f64 S(a,b), T(a,b,d), G(a,b,d)
  G[a,b,0] := S[a,b]
  G[a +1,b +1,d +1] := G[a,b,d] + T[a,b,d] }
def cubeEnv : NamedDenseEnv := HashMap.ofList [("S", zeros [2,2]), ("T", zeros [2,2,2])]

#guard match smRendered? smGridProg smGridEnv with
  | some s => has s "\"step_count\": 6" && has s "\"context_pos\": [0, 1]" &&
      has s "\"include\": [1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1], \"mask_context_rank\": 2"
  | none => false
#guard match smRendered? cubeProg cubeEnv with
  | some s => smGateAgrees cubeProg cubeEnv && has s "\"step_count\": 1" &&
      has s "\"context_pos\": [0, 1, 2]" && !has s "\"step_order\"" &&
      brCount s "\"safe_index\": [0]" == 2
  | none => false

-- A tropical grid must report the state, before inspecting its step assignment.
#guard match brPrepared? (tlprog!{ iter r = 2, c = 2
    tensor f64 Z(r), W(r,c,k), G(r,c)
    G[r,0] := Z[r]
    G[r +1,c +1] := maxreduce(G[r,c] · W[r,c,k]) })
    (HashMap.ofList [("Z", zeros [2]), ("W", zeros [2,2,2])]) false with
  | none => false
  | some pp => (renderAffinePlanNamed pp).toOption.isSome && pp.plan.checkedNodes.any fun
    | .scan c => match checkJaxScanSupport 5 c .realOnly with
      | .error e => e == .scanNonRealState 5 0
      | .ok () => false
    | .local _ => false

-- G[2,1] overflows before the false Iverson factor reads it for G[1,2].
#guard match smRendered? (tlprog!{ iter r = 3, c = 3
    axis s : ℕ = 3
    tensor f64 G(r,c), Z(r), A(r,c)
    G[r,0] := Z[r]
    G[r +1,c +1] := G[s,c] · [s ≤ r] + A[r,c] · A[r,c] })
    (HashMap.ofList [("Z", zeros [3]), ("A", ⟨[3,3], #[1,1,1,1.0e200,1,1,1,1,1]⟩)]) with
  | some s => has s "\"step_count\": 4, \"step_order\": [0, 2, 1, 3]" &&
      has s "\"include\": [1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0]"
  | none => false

-- Three scan axes with two steps each: Dense's i-th visit (axis 0 fastest) is the row-major row
-- `4a + 2b + d` of the coordinate `(a, b, d)`. G[2,1,1] overflows at visit 1, before the false
-- Iverson factor reads it for G[1,2,2] at visit 6 (row 3).
def guardedCubeProg : TLProgram := tlprog!{ iter a = 3, b = 3, d = 3
  axis s : ℕ = 3
  tensor f64 G(a,b,d), Z(a,b), A(a,b,d)
  G[a,b,0] := Z[a,b]
  G[a +1,b +1,d +1] := G[s,b,d] · [s ≤ a] + A[a,b,d] · A[a,b,d] }
def guardedCubeEnv : NamedDenseEnv := HashMap.ofList [("Z", zeros [3,3]), ("A", zeros [3,3,3])]
#guard match smRendered? guardedCubeProg guardedCubeEnv with
  | some s => smGateAgrees guardedCubeProg guardedCubeEnv &&
      has s "\"step_count\": 8, \"step_order\": [0, 4, 2, 6, 1, 5, 3, 7]" &&
      has s "\"context_pos\": [0, 1, 2]"
  | none => false

-- Distinct step extents (2, 3, 2): visit i is `(i % 2, i / 2 % 3, i / 6)`, row `6a + 2b + d`.
def cuboidProg : TLProgram := tlprog!{ iter a = 3, b = 4, d = 3
  axis s : ℕ = 3
  tensor f64 G(a,b,d), Z(a,b), A(a,b,d)
  G[a,b,0] := Z[a,b]
  G[a +1,b +1,d +1] := G[s,b,d] · [s ≤ a] + A[a,b,d] }
#guard match smRendered? cuboidProg (HashMap.ofList [("Z", zeros [3,4]), ("A", zeros [3,4,3])]) with
  | some s => has s "\"step_count\": 12, \"step_order\": [0, 6, 2, 8, 4, 10, 1, 7, 3, 9, 5, 11]" &&
      has s "\"context_pos\": [0, 1, 2]"
  | none => false

-- A scan the support gate refuses renders as that refusal, never as a record: a Boolean state
-- whose step reads a real tensor is `sourceDType` under `.booleanReach`.
def brRealSource : TLProgram := tlprog!{
  axis i : ℕ = 3, j : ℕ = 3, k : ℕ = 3
  iter h = 3
  predicate Reach(i, j, h)
  tensor f64 W(k, j)
  Reach[i, j, 0] := [i = j]
  Reach[i, j, h +1] := Reach[i, j, h] + Reach[i, k, h] · W[k, j] }
#guard match brPrepared? brRealSource (HashMap.ofList [("W", zeros [3,3])]) false with
  | none => false
  | some pp => (renderAffinePlanNamed pp).toOption.isNone &&
      pp.plan.checkedNodes.toList.zipIdx.any fun (n, i) => match n with
        | .scan c => match checkJaxScanSupport i c (profile := .booleanReach), renderScanNode i c with
          | .error e, .error r => r == codegenErrorOfSupport e
          | .ok (), _ | .error _, .ok _ => false
        | .local _ => false

end ScanAffineEmitTest
