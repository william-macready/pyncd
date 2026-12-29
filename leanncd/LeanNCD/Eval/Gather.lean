import LeanNCD.Eval.Tensor
import LeanNCD.Eval.Error
import LeanNCD.DSL.Ast
namespace LeanNCD.Eval
open Std

/-- Evaluate an index expression at a coordinate assignment → an integer coordinate. -/
def evalIdx (coord : HashMap UID Int) : IdxExpr → Int
  | .axis a      => (coord[a.uid]?).getD 0
  | .const n     => n
  | .scale c a   => c * (coord[a.uid]?).getD 0
  | .shift a n   => (coord[a.uid]?).getD 0 + n
  | .affine n xs => xs.foldl (fun acc (c, a) => acc + c * (coord[a.uid]?).getD 0) n

/-- Evaluate predicate arithmetic (PredArith) at a coordinate → Int. -/
def evalPred (coord : HashMap UID Int) : PredArith → Int
  | .embed e => evalIdx coord e
  | .mul a b => evalPred coord a * evalPred coord b
  | .iabs a  => ((evalPred coord a).natAbs : Int)        -- |·| ; natAbs : Nat, cast back to Int

/-- Evaluate a Boolean/mask predicate at a coordinate → Bool.
    NB: `.ieq` is the modular/wrapping equality of the DSL; here we approximate it with
    structural Int equality (`==`), which coincides whenever no wraparound occurs. -/
def evalBool (coord : HashMap UID Int) : BoolExpr → Bool
  | .rel op a b =>
      let x := evalPred coord a
      let y := evalPred coord b
      match op with
      | .lt => x < y
      | .le => x ≤ y
      | .eq => x = y
      | .ne => x ≠ y
      | .ge => x ≥ y
      | .gt => x > y
  | .and a b => evalBool coord a && evalBool coord b
  | .or  a b => evalBool coord a || evalBool coord b
  | .not a   => ! evalBool coord a
  | .ieq a b => evalPred coord a == evalPred coord b

/-- Read a tensor at a coordinate: bounds-checked. `none` is an out-of-range coordinate (any coord
    < 0 or ≥ its dim), `some v` the stored value. The one place the bounds test lives; `gatherRead`
    (bare read: out-of-range ⇒ `pad`) and `gatherCast`'s `.unaryFn` case (out-of-range ⇒ the sort's
    0_K or `f(0)`, see there) both build on it. -/
def gatherCell (env : HashMap String DenseTensor) (coord : HashMap UID Int)
    (nm : String) (es : List IdxExpr) : Except EvalError (Option Float) :=
  match env[nm]? with
  | none => .error (.unknownTensor .gather nm)
  | some t =>
      let srcZ : List Int := es.map (evalIdx coord)
      -- bounds check against t.shape
      if (srcZ.zip t.shape).any (fun (z, d) => z < 0 || z ≥ (d : Int)) then
        .ok none
      else
        .ok (some (t.get! (srcZ.map Int.toNat)))

/-- Read a tensor at a coordinate: bounds-checked; an out-of-range coordinate yields `pad`, an
    in-range one the (optionally cast) stored value. -/
def gatherRead (env : HashMap String DenseTensor) (coord : HashMap UID Int) (pad : Float)
    (nm : String) (es : List IdxExpr) (cast : Float → Float := fun v => v) : Except EvalError Float :=
  (gatherCell env coord nm es).map (fun
    | none => pad          -- out-of-range ⇒ pad (never cast)
    | some v => cast v)

/-- Apply a unary transcendental function to a gathered value. `log`/`sqrt`/`recip` fail loud on
    a domain violation (consistent with this evaluator's fail-loud conventions elsewhere —
    unsized axes, unknown tensors, causality violations); `exp`/`sin`/`cos` are total, no domain
    check needed. `recip` (the friendly `/` operator's desugared form) fails on exactly zero
    rather than propagating `inf`. `ctx` is the deterministic tensor/coordinate the failing value
    was gathered from — carried on `EvalError.unaryDomain` for future/typed inspection, but NOT
    part of the initial rendered message (see `Error.lean`'s `EvalContext` doc). -/
def applyUnaryFn (ctx : EvalContext) : UnaryOp → Float → Except EvalError Float
  | op, v => (op.applyChecked v).mapError (fun dop => .unaryDomain dop v ctx)


/-- Gather one factor's value at a coordinate, from the input tensors, for a statement whose
    semiring has additive identity `zero` (0_K) and multiplicative identity `one` (1_K).
    `.read nm es`: map each `eᵢ` to its source coord via `evalIdx`; out-of-range (any coord < 0
    or ≥ dim) pads with `zero` (0_K of the statement's sort: real 0.0, bool 0.0, max-plus -inf,
    min-plus +inf). `.iverson b`: `one` if the predicate holds else `zero`. `.unaryFn op nm es`:
    reads like `.read nm es`, then applies `op` to an in-range value (the result is taken as-is). An
    out-of-range read under `op` depends on the statement's sort (`zero` tells them apart: a
    tropical sort's 0_K is infinite, the real and Boolean sorts' is 0.0): in a TROPICAL statement
    the factor is `zero` itself (absent, like a bare out-of-range read; `op` is NOT applied to the
    pad, so `f(0)` can never win the reduction); in a real or Boolean statement the pad is the real
    0.0 and `op` is applied (`exp(0) = 1` still contributes).

    `castOf nm` is the statement's SOURCE READ CAST (S3b design §3): applied to the value of a BARE
    in-bounds read of `nm` (the bool -> tropical cast: a Boolean source read by a tropical statement
    is `0_K`/`1_K` of that statement, not the raw 0/1). It is NOT applied to the out-of-range pad
    (already `zero`) nor under a `.unaryFn` (the primitive takes real input). -/
def gatherCast (zero one : Float) (castOf : String → Float → Float)
    (env : HashMap String DenseTensor) (coord : HashMap UID Int) :
    Factor → Except EvalError Float
  | .iverson b => .ok (if evalBool coord b then one else zero)
  | .read nm es => gatherRead env coord zero nm es (castOf nm)
  | .unaryFn op nm es =>
      let ctx : EvalContext := { tensor := nm, coord := es.map (evalIdx coord) }
      (gatherCell env coord nm es).bind (fun
        | some v => applyUnaryFn ctx op v
        | none => if zero == 0.0 then applyUnaryFn ctx op 0.0 else .ok zero)

/-- `gatherCast` with no source cast: the real and Boolean statements' gather. -/
def gather (zero one : Float) (env : HashMap String DenseTensor) (coord : HashMap UID Int) :
    Factor → Except EvalError Float :=
  gatherCast zero one (fun _ v => v) env coord

/-- ONE term's value at one coordinate: the `mul` fold of its factors' `gatherCast` values from `one`
    (1_K), left to right, unless any `.iverson` factor is false, in which case it is `zero` (0_K)
    whatever the other factors hold (`inf`, NaN). Every factor is gathered first, in order, so the
    first factor error is returned even under a false guard.

    The plan's `termProduct` (`Eval/Plan/Dense.lean`) and the JAX runtime's `_run_term`
    (`jax_emit/evalplan_affine_runtime.py`) implement the same rule. It is deliberately not shared with
    `termProduct`: reference and plan are independent oracles for each other. -/
def gatherProduct (mul : Float → Float → Float) (zero one : Float)
    (castOf : String → Float → Float) (env : HashMap String DenseTensor) (coord : HashMap UID Int)
    (factors : List Factor) : Except EvalError Float := do
  -- `none` is a factor that annihilates the term: only a false `.iverson`.
  let vals ← factors.mapM (fun f => match f with
    | .iverson b => .ok (if evalBool coord b then some one else none)
    | .read _ _ | .unaryFn _ _ _ => (gatherCast zero one castOf env coord f).map some)
  match vals.mapM id with
  | some vs => pure (vs.foldl mul one)
  | none => pure zero

end LeanNCD.Eval
