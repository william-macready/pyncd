import LeanNCD.Eval.Plan.Error
import LeanNCD.Eval.Nonlin

/-!
# The Dense scalar carrier (D7)

`Carrier α` is the ONE place a binary-precision fact lives: how a checked plan constant decodes, the
exact zero and the two scan-state infinities, which binary operations exist, what an inline unary
read does and how it fails, and the elementwise/row math of the two nonlinearity operations.
Everything else in the Dense workers — coordinate enumeration, affine application, flattening,
bounds tests, fold order, the graph and scan wiring — is carrier-independent integer/Boolean work and
is written once, over `[Carrier α]`.

A binary32 program must round independently at EVERY primitive operation, so its arithmetic and its
constants are native `Float32`, never a binary64 computation with a cast at the end
(`[16777216, 1, -16777216]` folds to `+0` natively and to `1` if accumulated in binary64). That is
why the two instances below are separate records and not one generic one.

This class is not an unchecked execution door. Every public `runDense…Of` takes CHECKED evidence and
begins with `unless c.storageKind == Carrier.kind α`, so no caller can pair a plan checked for one
precision with the other precision's scalar runtime; the legacy `…`/`…32` names are one-line aliases
fixing `α`. The class is public only because those cores' signatures mention it. Nothing but
convention ties `kind` to `α`, so the two instances below are the only ones: an instance must state
its own storage kind honestly, and a new precision is a new `StorageKind` plus an instance.

It is deliberately FALLIBLE where a carrier may lack semantics. `binOp` SELECTS an implementation of
one `ScalarBinOp` and may refuse — a total `ScalarBinOp → α → α → α` would force a future complex
carrier to invent `min`/`max` semantics it does not have. `decodeConst` may refuse a constant tagged
for the other real carrier instead of silently converting it. `applyUnary` may refuse inline unary
math outright.
-/

namespace LeanNCD.Eval.Plan
open LeanNCD.Eval

/-- One carrier's scalar runtime and storage kind. -/
class Carrier (α : Type) where
  /-- The storage kind checked evidence must carry to run over this carrier. -/
  kind : StorageKind
  /-- Decode one checked plan constant (an algebra identity) into this carrier's own exact value. A
      constant tagged for the OTHER real carrier is refused, never converted — that conversion is
      precisely the silent precision substitution the storage-kind guards exist to prevent. -/
  decodeConst : ScalarConst → Except PositionalInputError α
  /-- This carrier's exact real zero: the out-of-bounds pad of a UNARY read in a real or Boolean
      statement (there an out-of-bounds read contributes `f(0)`), and a `StateInit.zero` scan
      state. In a tropical statement a unary out-of-bounds read is the algebra's decoded 0_K
      instead, and a bare read and an Iverson factor take their values from the algebra's decoded
      identities. -/
  zero : α
  /-- The `StateInit.negInf` scan-state initial value. -/
  negInf : α
  /-- The `StateInit.posInf` scan-state initial value. -/
  posInf : α
  /-- Whether a stored value reads as Boolean true (anything but this carrier's zero): the truth
      test of the bool -> tropical read cast (`ReadPlan.boolToTropical`). -/
  isTrue : α → Bool
  /-- This carrier's implementation of one binary operation, or a refusal for one it has no
      semantics for. -/
  binOp : ScalarBinOp → Except PositionalInputError (α → α → α)
  /-- Apply one inline unary read operation to a value gathered from `slot`, or refuse it. -/
  applyUnary : LeanNCD.UnaryOp → α → TensorSlot → Except PositionalInputError α
  /-- The elementwise tensor map a `PointwiseFn` denotes (`PointwiseFn.apply`/`apply32`). -/
  pointwise : PointwiseFn → DenseTensorOf α → DenseTensorOf α
  /-- The axiswise reduction an `AxiswiseFn` denotes over an `included?` predicate
      (`AxiswiseFn.applyCore`/`applyCore32`). -/
  axiswise : AxiswiseFn → Nat → (List Nat → Bool) → DenseTensorOf α → DenseTensorOf α

/-- The BINARY64 carrier: Wave C's original semantics, unchanged, now behind the seam.

    `.bool` is a semantic tag over the same Float storage, so `true`/`false` decode to the reference
    evaluator's Boolean identities `1.0`/`0.0` (`Combine.bool`'s `unit0`/`unit1`) — no separate
    Boolean carrier, no coercion of gathered values.

    The `.f32` arm of `decodeConst` is a fail-loud `storageKindMismatch`. It stays unreachable
    through the guarded doors — `checkAssign` rejects an `f32` destination and every `f32` read
    (`dtypeAdmitted`), and every `runDense…Of` refuses non-matching evidence before a constant is
    decoded — but "unreachable" is enforced by the decoder itself rather than by silently answering
    zero.

    Inline unary math delegates to the shared `UnaryOp.applyChecked` (`Eval/Error.lean`), the same
    oracle the reference `applyUnaryFn` wraps, and keeps its `UInt64` `unaryDomain` payload. -/
instance : Carrier Float :=
  { kind := .float64
  , decodeConst := fun c => match c with
      | .f64 bits => .ok (Float.ofBits bits)
      | .bool true => .ok 1.0
      | .bool false => .ok 0.0
      | .f32 _ => .error (.storageKindMismatch .float64 .float32)
  , zero := 0.0
  , negInf := -1.0 / 0.0
  , posInf := 1.0 / 0.0
  , isTrue := fun v => v != 0.0
  , binOp := fun op => match op with
      | .add => .ok (fun a b => a + b)
      | .mul => .ok (fun a b => a * b)
      | .min => .ok minNaN
      | .max => .ok maxNaN
  , applyUnary := fun op x slot =>
      (op.applyChecked x).mapError (fun dop => .unaryDomain dop (Float.toBits x) slot)
  , pointwise := PointwiseFn.apply
  , axiswise := AxiswiseFn.applyCore }

/-- The BINARY32 carrier: native `Float32` throughout, with every value written as an exact bit
    pattern rather than a decimal literal so the identities are auditable against IEEE-754 directly
    (`0x3f800000` is `1`, `0x00000000` is `+0`, `0xff800000`/`0x7f800000` are `∓∞`).

    `.bool` decodes to THIS carrier's exact zero/one, not to a `Float` that is then converted: a
    Boolean destination or source inside a binary32 graph lives in the same `Array Float32` store as
    the graph's real tensors, and Boolean-tagged runtime values keep literal `min`/`max` behavior
    exactly as they do in binary64 (they are not coerced to exact zero/one).

    `applyUnary` delegates to the shared `UnaryOp.applyChecked32` (`Eval/Error.lean`), the native
    binary32 sibling of the binary64 carrier's own `UnaryOp.applyChecked` — never the binary64
    helper with a widen/narrow at either end, which would be false f32. It keeps its own `UInt32`
    `unaryDomain32` payload. The nonlinearities are the native `PointwiseFn.apply32` and
    `AxiswiseFn.applyCore32`. -/
instance : Carrier Float32 :=
  { kind := .float32
  , decodeConst := fun c => match c with
      | .f32 bits => .ok (Float32.ofBits bits)
      | .bool true => .ok (Float32.ofBits 0x3f800000)
      | .bool false => .ok (Float32.ofBits 0x00000000)
      | .f64 _ => .error (.storageKindMismatch .float32 .float64)
  , zero := Float32.ofBits 0x00000000
  , negInf := Float32.ofBits 0xff800000
  , posInf := Float32.ofBits 0x7f800000
  , isTrue := fun v => v != Float32.ofBits 0x00000000
  , binOp := fun op => match op with
      | .add => .ok (fun a b => a + b)
      | .mul => .ok (fun a b => a * b)
      | .min => .ok minNaN32
      | .max => .ok maxNaN32
  , applyUnary := fun op x slot =>
      (op.applyChecked32 x).mapError (fun dop => .unaryDomain32 dop (Float32.toBits x) slot)
  , pointwise := PointwiseFn.apply32
  , axiswise := AxiswiseFn.applyCore32 }

end LeanNCD.Eval.Plan
