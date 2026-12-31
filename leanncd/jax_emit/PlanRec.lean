import LeanNCD.DSL.Ast
import PyLit

/-!
# `PlanRec`: the static plan data the committed Python runtime reads

Records mirror the runtime's grammar (`evalplan_affine_runtime.py`). Field order is emitted key
order, and every record key is written once, in the `encode` of its record. `lower`
(`EvalPlanCodegen`) is the only fallible step; everything here is total.

Quirks the runtime depends on, kept in one place each: an assignment node has no `"kind"`; a scatter
node's `"context_pos"` comes last; a tropical or Boolean marker is present only for that semiring.
-/

namespace JaxBridge

/-- The cast metadata a factor carries under a non-real semiring. -/
inductive ReadTag where
  /-- A tropical node: `"tag"`, `"bool_to_tropical"`, `"real_to_bool"`. -/
  | tropical (boolToTropical : Bool)
  /-- A Boolean-algebra node: `"tag"`, `"real_to_bool"` (the read casts a real value by truth). -/
  | boolean (realToBool : Bool)

/-- One factor of a term: an affine read with its lookup tables, or an Iverson include table. -/
inductive FactorRec where
  | read (sourceSlot : Nat) (safeIndex : Array Nat) (mask : Array Bool)
      (unary : Option String) (tag : Option ReadTag)
  | iverson (table : Array Nat)

structure TermRec where
  iterationShape : Array Nat
  outputPos : Array Nat
  reductionPos : Array Nat
  factors : Array FactorRec

/-- The compute half shared by an assignment and a scatter node. `semiring` is the `"algebra"` and
`"semantics"` pair of a tropical or Boolean node; a real node prints neither. -/
structure AssignRec where
  dest : Nat
  outputShape : Array Nat
  terms : Array TermRec
  semiring : Option (String × String)

/-- A node of a plan or of a scan block. `contextPos = some p` prints `"context_pos": p` (a scan step
block's assignment or scatter; `p` is the scan's step context positions, `scanStepContextPos`). -/
inductive NodeRec where
  | assign (a : AssignRec) (contextPos : Option (Array Nat))
  | scatter (a : AssignRec) (destShape destFlatIndex : Array Nat) (contextPos : Option (Array Nat))
  | pointwise (source dest : Nat) (shape : Array Nat) (fn : String)
  | axiswise (source dest : Nat) (shape : Array Nat) (axisPos : Nat) (fn : String)
      (includeTable : Option (Array Nat)) (maskContextRank : Nat)

/-- A block's header, shared by a plan, a scan's base block and a scan's step block. -/
structure Block (ν : Type) where
  numSlots : Nat
  inputSlots : Array Nat
  nodes : Array ν

inductive CaptureSource where
  | external (outerSlot : Nat)
  | state (stateIndex : Nat)

structure CaptureRec where
  inputSlot : Nat
  source : CaptureSource

structure WriteRec where
  outputSlot : Nat
  state : Nat
  index : Array Nat

structure ScanRec where
  dests : Array Nat
  stateShapes : Array (Array Nat)
  /-- One marker per state; present exactly when some state's init is not zero. -/
  stateInit : Option (Array String)
  stepCount : Nat
  /-- The extent of each step axis, in the order the step nodes' `contextPos` binds them; the product is
  `stepCount`. -/
  stepExtents : Array Nat
  base : Block NodeRec
  baseCaptures : Array CaptureRec
  baseWrites : Array WriteRec
  step : Block NodeRec
  stepCaptures : Array CaptureRec
  stepWrites : Array WriteRec

inductive PlanNode where
  | node (n : NodeRec)
  | scan (s : ScanRec)

/-- A serialized affine plan: its `block`; `storage`, the carrier every input tensor must hold;
`inputShapes`, the shape of each input in `block.inputSlots` order (the checked signatures the runtime
asserts before it binds an input); and the optional `("source name", slot)` `bindings`
(`requiredInputs` then `materialized`). -/
structure PlanRec where
  block : Block PlanNode
  storage : LeanNCD.StorageKind
  inputShapes : Array (Array Nat)
  bindings : Option (Array (String × Nat) × Array (String × Nat))

/-- The text of a storage carrier in the record's `"storage"` key. -/
def storageName : LeanNCD.StorageKind → String
  | .float32 => "float32"
  | .float64 => "float64"

def FactorRec.encode : FactorRec → PyLit
  | .read sourceSlot safeIndex mask unary tag =>
      .dict ([("source_slot", .int sourceSlot), ("safe_index", .nats safeIndex),
        ("mask", .bools mask)]
        ++ (match unary with | none => [] | some op => [("unary", .str op)])
        ++ (match tag with
          | none => []
          | some (.tropical b) => [("tag", .str "read"), ("bool_to_tropical", .bool b),
              ("real_to_bool", .bool false)]
          | some (.boolean b) => [("tag", .str "read"), ("real_to_bool", .bool b)]))
  | .iverson table => .dict [("tag", .str "iverson"), ("include", .nats table)]

def TermRec.encode (t : TermRec) : PyLit :=
  .dict [("iteration_shape", .nats t.iterationShape), ("output_pos", .nats t.outputPos),
    ("reduction_pos", .nats t.reductionPos),
    ("factors", .list (t.factors.toList.map FactorRec.encode))]

/-- The compute half's entries, to be embedded in an assignment or scatter node. -/
def AssignRec.entries (a : AssignRec) : List (String × PyLit) :=
  [("dest", .int a.dest), ("output_shape", .nats a.outputShape),
    ("terms", .list (a.terms.toList.map TermRec.encode))]
  ++ (match a.semiring with
    | none => []
    | some (algebra, semantics) => [("algebra", .str algebra), ("semantics", .str semantics)])

/-- The `"context_pos"` entry of a scan step block node; none for any other node. -/
def contextPosEntries : Option (Array Nat) → List (String × PyLit)
  | none => []
  | some p => [("context_pos", .nats p)]

def NodeRec.encode : NodeRec → PyLit
  | .assign a contextPos =>
      .dict (a.entries ++ contextPosEntries contextPos)
  | .scatter a destShape destFlatIndex contextPos =>
      .dict ([("kind", .str "scatter")] ++ a.entries ++
        [("dest_shape", .nats destShape), ("dest_flat_index", .nats destFlatIndex)] ++
        contextPosEntries contextPos)
  | .pointwise source dest shape fn =>
      .dict [("kind", .str "pointwise"), ("source", .int source), ("dest", .int dest),
        ("shape", .nats shape), ("fn", .str fn)]
  | .axiswise source dest shape axisPos fn includeTable maskContextRank =>
      .dict ([("kind", .str "axiswise"), ("source", .int source), ("dest", .int dest),
        ("shape", .nats shape), ("axis_pos", .int axisPos), ("fn", .str fn)]
        ++ (match includeTable with
          | none => []
          | some t => [("include", .nats t)]
              ++ if maskContextRank == 0 then [] else [("mask_context_rank", .int maskContextRank)]))

/-- A header's entries with `extra` (a plan's bindings) between the input slots and the nodes. -/
def Block.encode {ν : Type} (enc : ν → PyLit) (extra : List (String × PyLit)) (b : Block ν) :
    PyLit :=
  .dict ([("num_slots", .int b.numSlots), ("input_slots", .nats b.inputSlots)] ++ extra ++
    [("nodes", .list (b.nodes.toList.map enc))])

def CaptureRec.encode (c : CaptureRec) : PyLit :=
  .dict [("input_slot", .int c.inputSlot),
    match c.source with
    | .external o => ("external", .int o)
    | .state i => ("state", .int i)]

def WriteRec.encode (w : WriteRec) : PyLit :=
  .dict [("output_slot", .int w.outputSlot), ("state", .int w.state), ("index", .nats w.index)]

def ScanRec.encode (s : ScanRec) : PyLit :=
  .dict ([("kind", .str "scan"), ("dests", .nats s.dests),
      ("state_shapes", .list (s.stateShapes.toList.map PyLit.nats))]
    ++ (match s.stateInit with
      | none => []
      | some ms => [("state_init", .list (ms.toList.map PyLit.str)),
          ("semantics", .str "ordered_scan_v1")])
    ++ [("step_count", .int s.stepCount), ("step_extents", .nats s.stepExtents),
      ("base", s.base.encode NodeRec.encode []),
      ("base_captures", .list (s.baseCaptures.toList.map CaptureRec.encode)),
      ("base_writes", .list (s.baseWrites.toList.map WriteRec.encode)),
      ("step", s.step.encode NodeRec.encode []),
      ("step_captures", .list (s.stepCaptures.toList.map CaptureRec.encode)),
      ("step_writes", .list (s.stepWrites.toList.map WriteRec.encode))])

def PlanNode.encode : PlanNode → PyLit
  | .node n => n.encode
  | .scan s => s.encode

def PlanRec.encode (p : PlanRec) : PyLit :=
  let binding (b : String × Nat) : PyLit := .tuple [.str b.1, .int b.2]
  p.block.encode PlanNode.encode
    ([("storage", .str (storageName p.storage)),
      ("input_shapes", .list (p.inputShapes.toList.map PyLit.nats))] ++
    match p.bindings with
    | none => []
    | some (required, materialized) =>
        [("required_inputs", .list (required.toList.map binding)),
          ("materialized", .list (materialized.toList.map binding))])

end JaxBridge
