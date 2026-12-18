import LeanNCD.Eval.Plan.Kernel
import LeanNCD.Eval.Plan.Coordinates
import LeanNCD.Eval.Plan.Error
import LeanNCD.Eval.Nonlin

/-!
# Nonlinearity thread 4: raw types, checkers, and dense workers

New raw types `RawPointwisePlan` and `RawAxiswisePlan` for the `.pointwise` and `.axiswise`
`PlanStep` cases, with a shared geometry-check helper `checkNonlinIO` and checkers built on it
(Task 1), plus the dense workers `runDensePointwise`/`runDenseAxiswise` (Task 2). These are the
Plan-layer (UID-free, position-based) counterpart to the AST-layer `Nonlin` cases.

**Both carriers (F32-B Task 3).** Checked evidence records the storage kind it was checked FOR, the
pattern `CheckedAssignPlan` already follows. `checkPointwiseCore` and `checkAxiswiseCore` are public
kind-parametric cores, parameterized by that kind; each backs two public siblings: `checkPointwise`/`checkAxiswise` (binary64, today's behavior
exactly) and `checkPointwiseF32`/`checkAxiswiseF32` (native binary32, admitting `.f32` slots where
the binary64 checkers admit `.f64`). Each of the four workers — `runDensePointwise`/
`runDenseAxiswise` over a `DenseTensor` store and `runDensePointwise32`/`runDenseAxiswise32` over a
`DenseTensor32` store — checks the evidence's storage kind as its FIRST statement, before the store
is looked at, so wrong-precision evidence reports `storageKindMismatch` rather than whatever the
store happens to be missing.
-/

namespace LeanNCD.Eval.Plan
open LeanNCD.Eval

-- Manual BEq instances for PointwiseFn and AxiswiseFn, built from their existing DecidableEq.
instance : BEq LeanNCD.PointwiseFn := ⟨fun a b => decide (a = b)⟩
instance : BEq LeanNCD.AxiswiseFn := ⟨fun a b => decide (a = b)⟩

/-- One pointwise (elementwise) nonlinearity operation. -/
structure RawPointwisePlan where
  sourceSlot      : TensorSlot
  destinationSlot : TensorSlot
  shape           : Array Nat
  fn              : LeanNCD.PointwiseFn
  deriving DecidableEq, BEq, Repr, Inhabited

/-- One axiswise (reduction along one axis) nonlinearity operation. `axisPos` is the position
    (0-indexed) of the reduction axis within the tensor's shape. `mask`, when present, is a UID-free
    positional predicate over the LOCAL output coordinate (its non-seeded output basis) whose leaves
    are each `shape.size + maskContextRank` wide (`checkAxiswise`'s mask width check); a coordinate the mask evaluates
    TRUE is INCLUDED in the reduction, one FALSE is excluded. There is no mask-axis-UID field: the
    positional width is exactly `shape.size + maskContextRank`. `maskContextRank` is the number of
    enclosing-block context coordinates (a scan step's live iteration coordinates, in block-context
    order) the mask reads, APPENDED after the tensor coordinates; `0` (the default) is a mask over
    the tensor coordinates alone. Only `0` or the enclosing block's context rank is admitted
    (`maskContextRankMismatch`); a plan with NO mask must have rank `0`
    (`maskContextRankMismatch 0 actual`). -/
structure RawAxiswisePlan where
  sourceSlot      : TensorSlot
  destinationSlot : TensorSlot
  shape           : Array Nat
  axisPos         : Nat
  fn              : LeanNCD.AxiswiseFn
  mask            : Option PosBoolExpr := none
  maskContextRank : Nat := 0
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Geometry-checking errors for pointwise and axiswise operations. -/
inductive NonlinPlanError
  | slotOutOfRange           (slot : TensorSlot) (tableSize : Nat)
  | dtypeNotAdmitted         (slot : TensorSlot) (dtype : ScalarDType)
  | dtypeMismatch            (destination : ScalarDType) (source : ScalarDType)
  | sourceShapeMismatch      (declared : Array Nat) (signature : Array Nat)
  | destinationShapeMismatch (declared : Array Nat) (signature : Array Nat)
  | axisPositionOutOfRange   (position : Nat) (size : Nat)
  | maskWidthMismatch        (expected : Nat) (actual : Nat)
  | maskContextRankMismatch  (contextRank : Nat) (actual : Nat)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Evidence that one `RawPointwisePlan` satisfies every local invariant, for the storage kind it
    records. `storageKind` is the carrier the checker admitted the slots FOR (`checkPointwise`:
    `.float64`; `checkPointwiseF32`: `.float32`), exactly as `CheckedAssignPlan` records its own, so
    each worker can refuse evidence checked for the other carrier. -/
structure CheckedPointwisePlan where private mk ::
  raw         : RawPointwisePlan
  storageKind : LeanNCD.StorageKind
  deriving Repr

/-- Evidence that one `RawAxiswisePlan` satisfies every local invariant, for the storage kind it
    records (see `CheckedPointwisePlan`). -/
structure CheckedAxiswisePlan where private mk ::
  raw         : RawAxiswisePlan
  storageKind : LeanNCD.StorageKind
  deriving Repr

/-- The one real dtype a nonlinearity slot may carry, per graph carrier. -/
private def nonlinDtypeFor : LeanNCD.StorageKind → ScalarDType
  | .float64 => .f64
  | .float32 => .f32

/-- Shared geometry-check core for both pointwise and axiswise operations, for one carrier `kind`.
    Validates rows 1-7 of §4's case×class table (slot range, dtype, shape agreement), where the one
    admitted dtype is `nonlinDtypeFor kind`. Returns the validated source and destination
    signatures on success. -/
private def checkNonlinIOCore (kind : LeanNCD.StorageKind) (sigs : Array TensorSignature)
    (sourceSlot destinationSlot : TensorSlot) (shape : Array Nat) :
    Except NonlinPlanError (TensorSignature × TensorSignature) := do
  let destSig ← match sigs[destinationSlot]? with
    | some s => pure s
    | none => throw (.slotOutOfRange destinationSlot sigs.size)
  let srcSig ← match sigs[sourceSlot]? with
    | some s => pure s
    | none => throw (.slotOutOfRange sourceSlot sigs.size)
  unless destSig.dtype == nonlinDtypeFor kind do
    throw (.dtypeNotAdmitted destinationSlot destSig.dtype)
  unless srcSig.dtype == nonlinDtypeFor kind do
    throw (.dtypeNotAdmitted sourceSlot srcSig.dtype)
  unless srcSig.dtype == destSig.dtype do
    throw (.dtypeMismatch destSig.dtype srcSig.dtype)
  unless srcSig.shape == shape do
    throw (.sourceShapeMismatch shape srcSig.shape)
  unless destSig.shape == shape do
    throw (.destinationShapeMismatch shape destSig.shape)
  return (srcSig, destSig)

/-- The binary64 geometry check, `checkNonlinIOCore .float64`: both slots must be `.f64`. Kept
    public with its pre-binary32 behavior exactly. -/
def checkNonlinIO (sigs : Array TensorSignature) (sourceSlot destinationSlot : TensorSlot)
    (shape : Array Nat) : Except NonlinPlanError (TensorSignature × TensorSignature) :=
  checkNonlinIOCore .float64 sigs sourceSlot destinationSlot shape

def checkPointwiseCore (kind : LeanNCD.StorageKind) (sigs : Array TensorSignature)
    (p : RawPointwisePlan) : Except NonlinPlanError CheckedPointwisePlan := do
  let _ ← checkNonlinIOCore kind sigs p.sourceSlot p.destinationSlot p.shape
  return CheckedPointwisePlan.mk p kind

/-- Validate one pointwise operation against the positional signature table, for binary64. -/
def checkPointwise (sigs : Array TensorSignature) (p : RawPointwisePlan) :
    Except NonlinPlanError CheckedPointwisePlan :=
  checkPointwiseCore .float64 sigs p

/-- Validate one pointwise operation for native binary32: the sibling of `checkPointwise` through
    the same core, admitting `.f32` slots and recording `.float32`. -/
def checkPointwiseF32 (sigs : Array TensorSignature) (p : RawPointwisePlan) :
    Except NonlinPlanError CheckedPointwisePlan :=
  checkPointwiseCore .float32 sigs p

/-- The kind-parametric core behind `checkAxiswise`/`checkAxiswiseF32`. Like every `check…Core` it takes
    the wrapper's arguments in the wrapper's order, with the storage `kind` in front (here `contextRank`
    is required, the wrappers default it to `0`). -/
def checkAxiswiseCore (kind : LeanNCD.StorageKind) (sigs : Array TensorSignature)
    (a : RawAxiswisePlan) (contextRank : Nat) :
    Except NonlinPlanError CheckedAxiswisePlan := do
  let _ ← checkNonlinIOCore kind sigs a.sourceSlot a.destinationSlot a.shape
  unless a.axisPos < a.shape.size do
    throw (.axisPositionOutOfRange a.axisPos a.shape.size)
  -- Context rank: a mask reads no context (`0`) or the WHOLE enclosing context (`contextRank`).
  unless a.maskContextRank == 0 || a.maskContextRank == contextRank do
    throw (.maskContextRankMismatch contextRank a.maskContextRank)
  -- Mask width: each positional mask leaf must span exactly the local output basis plus the context
  -- coordinates it reads (`shape.size + maskContextRank`). A DISTINCT check from `checkAssign`'s
  -- Iverson-FACTOR width check — this one reports the mask.
  let width := a.shape.size + a.maskContextRank
  match a.mask with
  | none =>
      -- A maskless plan reads no context: its expected rank is `0`.
      unless a.maskContextRank == 0 do
        throw (.maskContextRankMismatch 0 a.maskContextRank)
  | some m => match m.affineWidths.find? (· != width) with
      | some w => throw (.maskWidthMismatch width w)
      | none => pure ()
  return CheckedAxiswisePlan.mk a kind

/-- Validate one axiswise operation against the positional signature table, for binary64.
    `contextRank` is the enclosing block's context rank (`0` at the top level, the default); the
    mask's `maskContextRank` must be `0` or exactly `contextRank`, and a plan WITHOUT a mask must
    have rank `0` (`maskContextRankMismatch 0 rank` otherwise). -/
def checkAxiswise (sigs : Array TensorSignature) (a : RawAxiswisePlan) (contextRank : Nat := 0) :
    Except NonlinPlanError CheckedAxiswisePlan :=
  checkAxiswiseCore .float64 sigs a contextRank

/-- Validate one axiswise operation for native binary32: the sibling of `checkAxiswise` through the
    same core, admitting `.f32` slots and recording `.float32`. The rank rules are the same: a mask's
    `maskContextRank` is `0` or exactly `contextRank`, and a plan WITHOUT a mask must have rank `0`
    (`maskContextRankMismatch 0 rank` otherwise). -/
def checkAxiswiseF32 (sigs : Array TensorSignature) (a : RawAxiswisePlan)
    (contextRank : Nat := 0) : Except NonlinPlanError CheckedAxiswisePlan :=
  checkAxiswiseCore .float32 sigs a contextRank

/-- Validate the positional store against the single source shape `checkNonlinIO` already validated,
    returning that source tensor. Generic over the carrier, so the workers of both precisions share
    one copy. The exact `runDenseAssignAt`/`validateStore` (`Dense.lean`) discipline, narrowed to one
    slot: runtime values are a separate trust boundary from plan structure, so this is a value
    check, not a re-validation of the plan. Without it these workers would read `store` through
    `getD … placeholder` at their call sites and silently apply the function to an empty placeholder
    when a slot is missing or misshapen, rather than failing loud. -/
private def validateNonlinSourceOf {α : Type} (sourceSlot : TensorSlot) (shape : Array Nat)
    (store : Array (DenseTensorOf α)) : Except PositionalInputError (DenseTensorOf α) := do
  match store[sourceSlot]? with
  | none => throw (.missingSlot sourceSlot store.size)
  | some d =>
      checkTensorFits sourceSlot shape d.shape d.data.size
      pure d

/-- The axiswise workers' shared mask handling, one copy for both carriers. Re-checks the mask's (if
    any) leaf widths against the local output basis with the SAME cheap symbolic check
    `checkAxiswise` already ran (`affineWidths` vs `shape.size + maskContextRank`, not a per-coordinate `evalPosBool`
    pass), mapping a mismatch into `PositionalInputError.predicateWidthMismatch` so this path fails
    loud rather than the fail-open `included? = true` a raw `.toOption.getD true` would give — an
    unreachable-in-practice error (`checkAxiswise`'s mask width check forbids the only failure
    mode), guarded here at leaf-count cost instead of coordinate-count cost. Once validated, builds
    the full-coordinate `included?` predicate from the mask (a `none` mask includes every
    coordinate, so an unmasked reduction is byte-for-byte the pre-mask behavior). A mask with a
    nonzero `maskContextRank` reads the block context `ctx`, appended after the tensor coordinate;
    `ctx` must then be exactly that long (else `predicateWidthMismatch`), and a rank-0 mask ignores
    `ctx` entirely. -/
private def axiswiseIncluded (a : RawAxiswisePlan) (ctx : List Int) :
    Except PositionalInputError (List Nat → Bool) := do
  let width := a.shape.size + a.maskContextRank
  let env : List Int := if a.maskContextRank == 0 then [] else ctx
  match a.mask with
  | none => pure ()
  | some m =>
      match m.affineWidths.find? (· != width) with
      | some w => throw (.predicateWidthMismatch width w)
      | none => pure ()
      unless env.length == a.maskContextRank do
        throw (.predicateWidthMismatch width (a.shape.size + env.length))
  return fun coord => match a.mask with
    | none => true
    | some m => (evalPosBool (coord.map (Int.ofNat ·) ++ env) m).toOption.getD true

/-- Why an axiswise step has no static include table. -/
inductive AxiswiseIncludeError
  /-- A step-aware mask (nonzero `maskContextRank`) with no step contexts to read: top level or a
      base block, where the checker already forces rank `0`. Carries the rank. -/
  | contextMask (rank : Nat)
  /-- The worker's own mask handling refused the step (a width-mismatched mask or a context of the
      wrong length); unreachable for a checked step. -/
  | refused (e : PositionalInputError)
  deriving Repr

/-- An axiswise step's static include table for a static renderer: `none` for an unmasked step (every
    coordinate included), otherwise one `1`/`0` per coordinate of `a.shape` in row-major order
    (`DenseTensor.allCoords`, the order the dense worker's `perRowCoreWith` walks), decided by the
    SAME predicate the worker applies (`axiswiseIncluded`: width check, then `evalPosBool`, an
    evaluation error counting as included), so a renderer cannot drift from the worker. The runtime
    never sees the mask. Takes the raw step so the backstop is testable on a hand-built plan.

    A step with a nonzero `maskContextRank` (a step-aware mask, which reads the live scan step) needs
    the step contexts `stepCtxs` of its scan's step block (`some`, one context per step, in
    `mixedRadixUnrank stepExtents` order, the order `runDenseScanWith` hands `ctx` to the worker);
    without them (`none`: top level or a base block) it is refused FIRST, as `contextMask`. With them
    the table is STACKED step-major, `steps × prod(shape)` entries: entry `r * prod(shape) + j` is
    `axiswiseIncluded` under context `stepCtxs[r]` at coordinate `j` (its context-length check fails
    loud as `refused`). A rank-0 table is unstacked and supplies no context. -/
def axiswiseIncludeEntries (a : RawAxiswisePlan)
    (stepCtxs : Option (List (List Int)) := none) :
    Except AxiswiseIncludeError (Option (Array Nat)) := do
  if a.maskContextRank != 0 && stepCtxs.isNone then
    throw (.contextMask a.maskContextRank)
  match a.mask with
  | none => return none
  | some _ =>
    let coords := (DenseTensor.allCoords a.shape.toList).toArray
    if a.maskContextRank == 0 then
      match axiswiseIncluded a [] with
      | .error e => throw (.refused e)
      | .ok inc => return some (coords.map fun c => if inc c then 1 else 0)
    let mut out : Array Nat := #[]
    for ctx in stepCtxs.getD [] do
      match axiswiseIncluded a ctx with
      | .error e => throw (.refused e)
      | .ok inc => out := out ++ coords.map fun c => if inc c then 1 else 0
    return some out

/-- Run one checked pointwise operation over a binary64 store. **The storage-kind guard is the FIRST
    statement, before the store is looked at:** `.float32` evidence (from `checkPointwiseF32`) is
    refused as `storageKindMismatch .float64 .float32` even when the store is empty, rather than
    reporting the store's `missingSlot`. Then re-validates its source slot against the checked shape
    (`validateNonlinSourceOf`) — same runtime trust boundary `runDenseAssignAt` honors — and reuses
    `PointwiseFn.apply` (`LeanNCD.Eval.Nonlin`) — no new math. -/
def runDensePointwise (c : CheckedPointwisePlan) (store : Array DenseTensor) :
    Except PositionalInputError DenseTensor := do
  unless c.storageKind == .float64 do
    throw (.storageKindMismatch .float64 c.storageKind)
  let src ← validateNonlinSourceOf c.raw.sourceSlot c.raw.shape store
  return c.raw.fn.apply src

/-- Run one checked pointwise operation over a native binary32 store: the sibling of
    `runDensePointwise`, guarded `.float32` as its FIRST statement, sharing its source validation,
    and applying the native binary32 formula `PointwiseFn.apply32` — never binary64 math with a
    widen/narrow. -/
def runDensePointwise32 (c : CheckedPointwisePlan) (store : Array DenseTensor32) :
    Except PositionalInputError DenseTensor32 := do
  unless c.storageKind == .float32 do
    throw (.storageKindMismatch .float32 c.storageKind)
  let src ← validateNonlinSourceOf c.raw.sourceSlot c.raw.shape store
  return c.raw.fn.apply32 src

/-- Run one checked axiswise operation over a binary64 store. **The storage-kind guard is the FIRST
    statement, before the store is looked at**, exactly as in `runDensePointwise`. Then
    re-validates its source slot against the checked shape (`validateNonlinSourceOf`), builds the
    mask's `included?` predicate (`axiswiseIncluded`), and hands both to `AxiswiseFn.applyCore` —
    the SAME single softmax/normalize/L2 implementation the SOURCE `AxiswiseFn.apply` uses,
    differing only in which predicate language it evaluates. `ctx` is the enclosing block's context
    coordinate, read only by a mask with a nonzero `maskContextRank`. -/
def runDenseAxiswiseAt (c : CheckedAxiswisePlan) (ctx : List Int) (store : Array DenseTensor) :
    Except PositionalInputError DenseTensor := do
  unless c.storageKind == .float64 do
    throw (.storageKindMismatch .float64 c.storageKind)
  let src ← validateNonlinSourceOf c.raw.sourceSlot c.raw.shape store
  let included? ← axiswiseIncluded c.raw ctx
  return c.raw.fn.applyCore c.raw.axisPos included? src

/-- `runDenseAxiswiseAt` with no block context: the top-level graph's binary64 axiswise worker. -/
def runDenseAxiswise (c : CheckedAxiswisePlan) (store : Array DenseTensor) :
    Except PositionalInputError DenseTensor :=
  runDenseAxiswiseAt c [] store

/-- Run one checked axiswise operation over a native binary32 store: the sibling of
    `runDenseAxiswiseAt`, guarded `.float32` as its FIRST statement, sharing its source validation
    and mask handling, and applying the native binary32 row engine `AxiswiseFn.applyCore32`. -/
def runDenseAxiswiseAt32 (c : CheckedAxiswisePlan) (ctx : List Int)
    (store : Array DenseTensor32) : Except PositionalInputError DenseTensor32 := do
  unless c.storageKind == .float32 do
    throw (.storageKindMismatch .float32 c.storageKind)
  let src ← validateNonlinSourceOf c.raw.sourceSlot c.raw.shape store
  let included? ← axiswiseIncluded c.raw ctx
  return c.raw.fn.applyCore32 c.raw.axisPos included? src

/-- `runDenseAxiswiseAt32` with no block context: the top-level graph's binary32 axiswise worker. -/
def runDenseAxiswise32 (c : CheckedAxiswisePlan) (store : Array DenseTensor32) :
    Except PositionalInputError DenseTensor32 :=
  runDenseAxiswiseAt32 c [] store

end LeanNCD.Eval.Plan
