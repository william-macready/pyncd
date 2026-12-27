import LeanNCD.Eval.Entry
import LeanNCD.DSL.Compile
import LeanNCD.Eval.Plan.Adapter32
import EvalPlanCodegen

/-!
# A scan block assignment with an Iverson factor: gate and emitter both ADMIT it (the JAX Iverson lift)

`checkJaxScanSupport` (the production support gate) does not look at predicate factors, and since the
Iverson lift neither does the emitter: `renderScanNode` emits the factor's static `include` table (0/1 per
iteration coordinate, decided by `iversonIncludeTable`) in a real sum-product scan block. The step block's
table is the WHOLE step-major iteration box (`[l, j]`, one row per step), which the Python runtime slices
per step (`_run_scan_node`). The file keeps its historical name (it pinned the former refusal). The
`einsumOnly` and the affine-table candidate conversion still refuse; that is pinned in `EvalPlanCodegenTest.lean`.
-/

namespace ScanIversonRefusalTest

open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan Std
open JaxBridge

def inputs : HashMap String DenseTensor :=
  HashMap.ofList [("X", ⟨[2], #[1.0, 2.0]⟩)]

/-- Step assignment with an Iverson factor. -/
def iverStep : TLProgram := tlprog!{
  iter l = 3
  tensor f64 X(j), S(j, l)
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l] · [j ≤ 0]
}

/-- Base assignment with an Iverson factor. -/
def iverBase : TLProgram := tlprog!{
  iter l = 3
  tensor f64 X(j), S(j, l)
  S[j, 0]    := X[j] · [j ≤ 0]
  S[j, l +1] := S[j, l]
}

/-- The neighbour: the same scan with no predicate. -/
def noIver : TLProgram := tlprog!{
  iter l = 3
  tensor f64 X(j), S(j, l)
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l]
}

/-- The plan's scan node and its outer step index. -/
def scanOf (p : TLProgram) : Option (Nat × CheckedScanPlan) :=
  match p.compileToScheduled.run 0 with
  | .error _ _ => none
  | .ok s _ =>
    match prepareEvalPlan s (InputSignature.ofDenseInputs inputs) with
    | .error _ => none
    | .ok pp => pp.plan.checkedNodes.toList.zipIdx.findSome? fun (n, i) =>
        match n with | .scan c => some (i, c) | _ => none

/-- The production support gate admits the scan. -/
def gateAdmits (p : TLProgram) : Bool :=
  match scanOf p with
  | some (i, c) => (checkJaxScanSupport i c).toOption.isSome
  | none => false

/-- The emitter's rendering of the scan node (`none`: no scan node; `.error`: a refusal). -/
def emitter (p : TLProgram) : Option (Except JaxCodegenError String) :=
  (scanOf p).map fun (i, c) => renderScanNode i c

/-- The rendering contains `sub` exactly once. -/
def hasOnce (p : TLProgram) (sub : String) : Bool :=
  match emitter p with
  | some (.ok s) => (s.splitOn sub).length == 2
  | _ => false

def iv (table : List Nat) : String :=
  "{\"tag\": \"iverson\", \"include\": " ++ pyNatListLit table.toArray ++ "}"

#guard gateAdmits iverStep
#guard gateAdmits iverBase
#guard gateAdmits noIver
-- Step block: the stacked `[l, j]` table of `[j ≤ 0]` (one row of `[1, 0]` per step).
#guard hasOnce iverStep (iv [1, 0, 1, 0])
-- Base block: the `[j]` table.
#guard hasOnce iverBase (iv [1, 0])
-- The neighbour renders and carries no Iverson factor at all.
#guard (match emitter noIver with | some (.ok s) => (s.splitOn "\"iverson\"").length == 1 | _ => false)

/-! ## Cross-algebra Iverson state reads, end to end (DSL and raw plan)

The Lean causality checker certifies a bare state read under an Iverson guard only when the captured state's
initial value is finite `zero` or the READING algebra's own `0_K` (`algebraStateInit`), because the unwritten
cells keep that initial value and a false guard must annihilate them (`-inf * 0` and `+inf + -inf` are NaN).
So a REAL reader of a max-plus history (init `-inf`) is refused at `prepareEvalPlan`, before any JAX emitter
runs: a DSL user sees `PlanCompileCause.scan (.stateReadNotCausal state state stmt term factor)`. The same
program with the history in the reader's own algebra is admitted and RENDERS (values: the nonlin fixtures
`lin_hist`, `dp_segment`). A max-plus reader of a MIN-plus history has no legal source spelling (the DSL's own
cast check, `sortCastUnsupported`, refuses it earlier); only a hand-built RAW plan reaches the checker, where
the refusal is `causalityFailure` (pinned for the library in `ScanTest.lean`, here through `checkPlan`).
The converse pair is accepted: a MAX-PLUS reader of a REAL-written history (`maxOverReal`; the history's unwritten
cells hold finite `0`, which the max-plus guard annihilates). -/

def xInputs : HashMap String DenseTensor :=
  HashMap.ofList [("H0", ⟨[1], #[1.0]⟩), ("D0", ⟨[1], #[0.0]⟩), ("W", ⟨[1, 3], #[2.0, 3.0, 4.0]⟩)]

/-- History written in `histAlg`, read under `[s ≤ t]` by a reader in `readAlg` (source spelling). -/
def realOverMax : TLProgram := tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t), D(j, t)
  H[j, 0]    := maxreduce(H0[j])
  H[j, t +1] := maxreduce(W[j, t])
  D[j, 0]    := D0[j]
  D[j, t +1] := H[j, s] · [s ≤ t] }
/-- Accepting neighbour: the same program with the history in the reader's own algebra (real). -/
def realOverReal : TLProgram := tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t), D(j, t)
  H[j, 0]    := H0[j]
  H[j, t +1] := W[j, t]
  D[j, 0]    := D0[j]
  D[j, t +1] := H[j, s] · [s ≤ t] }
/-- Max-plus reader of a max-plus history (own `0_K = -inf`): accepted. -/
def maxOverMax : TLProgram := tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t), D(j, t)
  H[j, 0]    := maxreduce(H0[j])
  H[j, t +1] := maxreduce(W[j, t])
  D[j, 0]    := D0[j]
  D[j, t +1] := maxreduce(H[j, s] · [s ≤ t]) }
/-- Max-plus reader of a REAL-written history: accepted. The history's unwritten cells hold finite `0`
(its writer's `zero`), which the max-plus guard annihilates (`0 + -inf = -inf`), so no NaN arises. -/
def maxOverReal : TLProgram := tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t), D(j, t)
  H[j, 0]    := H0[j]
  H[j, t +1] := W[j, t]
  D[j, 0]    := D0[j]
  D[j, t +1] := maxreduce(H[j, s] · [s ≤ t]) }
/-- Max-plus reader of a MIN-plus history (opposite infinity): no legal source spelling. -/
def maxOverMin : TLProgram := tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t), D(j, t)
  H[j, 0]    := minreduce(H0[j])
  H[j, t +1] := minreduce(W[j, t])
  D[j, 0]    := D0[j]
  D[j, t +1] := maxreduce(H[j, s] · [s ≤ t]) }

/-- The input signature is built from `ins` (default `xInputs`): the plan depends only on the shapes. -/
def prepared? (p : TLProgram) (ins : HashMap String DenseTensor := xInputs) : Option PreparedPlan :=
  match p.compileToScheduled.run 0 with
  | .error _ _ => none
  | .ok s _ => (prepareEvalPlan s (InputSignature.ofDenseInputs ins)).toOption

def refusalCause (p : TLProgram) (ins : HashMap String DenseTensor := xInputs) : Option PlanCompileCause :=
  match p.compileToScheduled.run 0 with
  | .error _ _ => none
  | .ok s _ => match prepareEvalPlan s (InputSignature.ofDenseInputs ins) with
    | .error e => some e.cause
    | .ok _ => none

/-- The JAX emitter's verdict on a prepared plan's scan node, rendering once with one Iverson table. -/
def rendersIverson (p : TLProgram) (ins : HashMap String DenseTensor := xInputs) : Bool :=
  match prepared? p ins with
  | none => false
  | some pp => match pp.plan.checkedNodes.toList.zipIdx.findSome? (fun (n, i) => match n with | .scan c => some (i, c) | _ => none) with
    | none => false
    | some (i, c) => match renderScanNode i c with
      | .ok r => (r.splitOn "\"iverson\"").length == 2
      | .error _ => false

-- REFUSE (source): real reader of a max-plus history; neighbours differ in ONE place (the history's algebra).
#guard refusalCause realOverMax == some (.scan (.stateReadNotCausal "H" "H" 1 0 0))
#guard rendersIverson realOverReal
#guard rendersIverson maxOverMax
-- ACCEPT (source): max-plus reader of a REAL-written history (finite-`0` init, annihilated by the max-plus guard).
#guard rendersIverson maxOverReal
-- No legal source spelling reaches the opposite-infinity refusal: the DSL refuses the cast first.
#guard (match refusalCause maxOverMin with | some (.sourceInvariant _) => true | _ => false)

/-- RAW plan: the accepted real/real program with every scan state initialised to min-plus `+inf`
(`algebraStateInit admittedAlgebraMin`) is refused by `checkPlan` before causality is reached: a state's init
must match its WRITING algebra (`stateInitAlgebraMismatch`). The raw `causalityFailure` for a CONSISTENT
min-plus history read by a real or max-plus reader needs hand-built min-plus writers and is pinned in the
library (`ScanTest.lean`, `gcCheck gcInitSigs (gcInitScan admittedAlgebraMin admittedAlgebra) ==
some (Located.mk [Loc.block false, .node 1, .term 0, .factor 0] (.causalityFailure 1))`); no JAX fixture reaches it. -/
def rawPosInfInit (p : TLProgram) : Option (RawEvalPlan × RawEvalPlan) :=
  (prepared? p).map fun pp =>
    let raw := pp.plan.raw
    (raw, { raw with steps := raw.steps.map fun st => match st with
      | .scan sc => .scan { sc with states := sc.states.map fun s => { s with initValue := algebraStateInit admittedAlgebraMin } }
      | x => x })

#guard (match rawPosInfInit realOverReal with
  | some (ok, bad) => (checkPlan ok).isOk &&
      (match checkPlan bad with
       | .error e => ((toString (repr e)).splitOn "stateInitAlgebraMismatch").length == 2
       | .ok _ => false)
  | none => false)

/-! ### The min-plus half of the matrix (the support gate admits `.posInf` states and min-plus statements)

The certificate is symmetric: a history in the reader's own algebra, or a REAL-written history (finite `0`
init, annihilated by the min-plus guard `0 + +inf = +inf`), is accepted AND renders; a real reader of a
min-plus history (init `+inf`) is refused at the same place as the max-plus case (`stateReadNotCausal`,
a plan-layer rule the gate flip does not touch); a min-plus reader of a max-plus history has no legal source
spelling (`sourceInvariant`), as the converse `maxOverMin` above. -/

/-- Min-plus reader of a min-plus history (own `0_K = +inf`): accepted. -/
def minOverMin : TLProgram := tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t), D(j, t)
  H[j, 0]    := minreduce(H0[j])
  H[j, t +1] := minreduce(W[j, t])
  D[j, 0]    := D0[j]
  D[j, t +1] := minreduce(H[j, s] · [s ≤ t]) }
/-- Min-plus reader of a REAL-written history: accepted. -/
def minOverReal : TLProgram := tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t), D(j, t)
  H[j, 0]    := H0[j]
  H[j, t +1] := W[j, t]
  D[j, 0]    := D0[j]
  D[j, t +1] := minreduce(H[j, s] · [s ≤ t]) }
/-- Real reader of a min-plus history: refused (the unwritten cells hold `+inf`; `+inf * 0` is NaN). -/
def realOverMin : TLProgram := tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t), D(j, t)
  H[j, 0]    := minreduce(H0[j])
  H[j, t +1] := minreduce(W[j, t])
  D[j, 0]    := D0[j]
  D[j, t +1] := H[j, s] · [s ≤ t] }
/-- Min-plus reader of a MAX-plus history (opposite infinity): no legal source spelling. -/
def minOverMax : TLProgram := tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t), D(j, t)
  H[j, 0]    := maxreduce(H0[j])
  H[j, t +1] := maxreduce(W[j, t])
  D[j, 0]    := D0[j]
  D[j, t +1] := minreduce(H[j, s] · [s ≤ t]) }

#guard refusalCause realOverMin == some (.scan (.stateReadNotCausal "H" "H" 1 0 0))
#guard rendersIverson minOverMin
#guard rendersIverson minOverReal
#guard (match refusalCause minOverMax with | some (.sourceInvariant _) => true | _ => false)

/-! ## The natural KV cache (nonlin fixture `kv_nat`): the value read needs its own causality certificate

A masked softmax (`softmax(where s ≤ t)`) certifies only the KEY read `Kh[k, s]` it feeds. The value read
`Vh[v, s]` of the same history axis is a separate bare state read, so it needs its own `[s ≤ t]` factor for
the checker. That factor is value-redundant (`Pa[s]` is already zero past `t`), so `propagateStepMasks`
appends the producer's mask to such a consumer term: the user may write it (`kvNatGuarded`) or omit it
(`kvNatUnguarded`), and both are accepted with bit-identical values. The pass only supplies the factor the
user would have written: where the mask does not certify (no `where`, `where s ≤ t + 1`) the refusal is the
one the hand-written guard gets. Only shapes matter for the signature, so most inputs are zero-filled. -/

def zeros (shape : List Nat) : DenseTensor :=
  ⟨shape, Array.replicate (shape.foldl (· * ·) 1) 0.0⟩

def kvNatInputs : HashMap String DenseTensor :=
  HashMap.ofList [("X", zeros [6, 3]), ("Wq", zeros [4, 3]), ("Wk", zeros [4, 3]), ("Wv", zeros [2, 3]),
    ("K0", zeros [4]), ("V0", zeros [2]), ("Y0", zeros [2])]

/-- Natural softmax KV cache with values: both history reads are guarded (accepted). -/
def kvNatGuarded : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · [s ≤ t] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
/-- Accepted neighbour: the same program without the `[s ≤ t]` factor on the value read. The producer's
mask is propagated onto the consumer term by `propagateStepMasks`, so the checker sees the guard. -/
def kvNatUnguarded : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}

#guard rendersIverson kvNatGuarded kvNatInputs
-- The short spelling is accepted: `propagateStepMasks` gave the value read the producer's mask.
#guard rendersIverson kvNatUnguarded kvNatInputs

/-! ### Value neutrality: the short spelling and the hand-written guard compute the same bits

`ramp` fills a tensor with small deterministic non-constant values so the comparison is not vacuous
(`Pa` and the histories are non-zero). The compared array is `Y`'s data as IEEE bit patterns. -/

def ramp (shape : List Nat) (seed : Nat) : DenseTensor :=
  ⟨shape, (Array.range (shape.foldl (· * ·) 1)).map fun i => Float.ofNat ((i * 7 + seed * 3) % 11) / 5.0 - 1.0⟩

def kvNatRunInputs : HashMap String DenseTensor :=
  HashMap.ofList [("X", ramp [6, 3] 1), ("Wq", ramp [4, 3] 2), ("Wk", ramp [4, 3] 3), ("Wv", ramp [2, 3] 4),
    ("K0", ramp [4] 5), ("V0", ramp [2] 6), ("Y0", ramp [2] 7)]

/-- The reference run (`runPreparedDense` on the prepared plan): `Y`'s data as bit patterns. -/
def runYBits (p : TLProgram) (ins : HashMap String DenseTensor) : Option (Array UInt64) :=
  match p.compileToScheduled.run 0 with
  | .error _ _ => none
  | .ok s _ => match prepareEvalPlan s (InputSignature.ofDenseInputs ins) with
    | .error _ => none
    | .ok pp => match runPreparedDense pp ins with
      | .error _ => none
      | .ok r => (r.env["Y"]?).map fun t => t.data.map Float.toBits

/-- `Y` is produced, has the full `[v, t]` size, and is not constant zero (the comparison means something). -/
def nonTrivial (bits : Option (Array UInt64)) : Bool :=
  match bits with
  | some b => b.size == 12 && b.any (· != 0) && b.any (· != 0.0.toBits)
  | none => false

#guard nonTrivial (runYBits kvNatGuarded kvNatRunInputs)
#guard runYBits kvNatUnguarded kvNatRunInputs == runYBits kvNatGuarded kvNatRunInputs

/-- Windowed mask, short spelling: the whole conjunction is propagated. -/
def kvNatWinShort : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t ∧ t - s < 3)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
/-- Windowed mask, hand-written `[s ≤ t]` consumer guard. -/
def kvNatWinGuarded : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t ∧ t - s < 3)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · [s ≤ t] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}

#guard rendersIverson kvNatWinGuarded kvNatInputs
#guard rendersIverson kvNatWinShort kvNatInputs
#guard nonTrivial (runYBits kvNatWinGuarded kvNatRunInputs)
#guard runYBits kvNatWinShort kvNatRunInputs == runYBits kvNatWinGuarded kvNatRunInputs
-- The window changes the values (the pair above is not just the full-mask pair again).
#guard runYBits kvNatWinShort kvNatRunInputs != runYBits kvNatUnguarded kvNatRunInputs

/-! ### `normalize` / `l2normalize` producers

The pass propagates the mask of any axiswise producer, not only softmax: masked entries of `normalize` and
`l2normalize` are exactly 0 in the reference semantics too. Short spelling vs hand-written guard, as above. -/

def kvNrmShort : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := normalize(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvNrmGuarded : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := normalize(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · [s ≤ t] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvL2Short : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := l2normalize(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
def kvL2Guarded : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := l2normalize(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · [s ≤ t] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}

#guard rendersIverson kvNrmShort kvNatInputs
#guard rendersIverson kvNrmGuarded kvNatInputs
#guard nonTrivial (runYBits kvNrmGuarded kvNatRunInputs)
#guard runYBits kvNrmShort kvNatRunInputs == runYBits kvNrmGuarded kvNatRunInputs
#guard rendersIverson kvL2Short kvNatInputs
#guard rendersIverson kvL2Guarded kvNatInputs
#guard nonTrivial (runYBits kvL2Guarded kvNatRunInputs)
#guard runYBits kvL2Short kvNatRunInputs == runYBits kvL2Guarded kvNatRunInputs
-- The three producers are different functions (the pairs above are not softmax again).
#guard runYBits kvNrmShort kvNatRunInputs != runYBits kvL2Short kvNatRunInputs
#guard runYBits kvNrmShort kvNatRunInputs != runYBits kvNatUnguarded kvNatRunInputs

/-! ### Refusal neighbours: the pass adds no acceptance

Where the producer's mask does not certify, the unguarded consumer is refused with exactly the cause of the
hand-written guard. -/

/-- No `where`: there is no mask to propagate. -/
def kvNatNoWhere : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
/-- The same with the hand-written consumer guard. -/
def kvNatNoWhereGuarded : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · [s ≤ t] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
/-- A look-ahead mask `s ≤ t + 1` does not certify; the unguarded consumer gets the propagated look-ahead. -/
def kvNatLookahead : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t + 1)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}
/-- The same with the hand-written look-ahead guard `[s ≤ t + 1]`. -/
def kvNatLookaheadGuarded : TLProgram := tlprog!{
  iter t = 6
  axis s : ℕ = 6
  tensor f64 X(t, i), Wq(k, i), Wk(k, i), Wv(v, i), K0(k), V0(v), Y0(v)
  tensor f64 Kh(k, t), Vh(v, t), Y(v, t), Kn(t, k), Vn(t, v), Qr(t, k), Pa(s), Yo(v)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Kn[t, k]    := Wk[k, i] · X[t, i]
  Vn[t, v]    := Wv[v, i] · X[t, i]
  Qr[t, k]    := Wq[k, i] · X[t, i]
  Pa[s.]      := softmax(where s ≤ t + 1)(Kh[k, s] · Qr[t, k])
  Yo[v]       := Pa[s] · [s ≤ t + 1] · Vh[v, s]
  Y[v, t +1]  := Yo[v]
}

-- (i) no `where`: refused at the producer's key read, as before; the hand-written consumer guard changes nothing.
#guard refusalCause kvNatNoWhere kvNatInputs == some (.scan (.stateReadNotCausal "Kh" "Kh" 2 0 0))
#guard refusalCause kvNatNoWhere kvNatInputs == refusalCause kvNatNoWhereGuarded kvNatInputs
-- (ii) a non-certifying mask: refused, with the cause of the hand-written `[s ≤ t + 1]` variant.
#guard refusalCause kvNatLookahead kvNatInputs == some (.scan (.stateReadNotCausal "Kh" "Kh" 2 0 0))
#guard refusalCause kvNatLookahead kvNatInputs == refusalCause kvNatLookaheadGuarded kvNatInputs

/-! ## A unary read under an Iverson guard is refused; under a mask it is accepted

The Iverson adapter certifies BARE state reads only. The max-plus history's unwritten cells hold `-inf`, and a
false guard annihilates them only if nothing was applied to them first: `sin(-inf)` is NaN (the reference
evaluator really produces NaN), so `unaryUnderIverson` is refused at `prepareEvalPlan`, before any emitter runs.
`bareUnderIverson` differs in exactly one place (no `sin`) and is accepted. `unaryUnderMask` shows the unary read
is accepted when a MASK (`softmax(where s ≤ t)`) certifies it instead: the masked softmax removes the excluded
cells after the function was applied, which is harmless for `exp` (`exp(0) = 1` is finite, then masked out). A
function that FAILS on the unwritten value (`log` or `recip` of `0`) still fails loudly there: that is a parked
gap, not covered by this pin. Only shapes matter for the signature, so the inputs are zero-filled. -/

def unaryIverIns : HashMap String DenseTensor :=
  HashMap.ofList [("D0", zeros [1]), ("W", zeros [4, 4])]

/-- Refused: `sin` applied to a history read that only an Iverson guard certifies. -/
def unaryUnderIverson : TLProgram := tlprog!{ iter t = 4
  axis s : ℕ = 4
  tensor f64 D0(j), W(s, t), D(j, t)
  D[j, 0]    := D0[j]
  D[j, t +1] := maxreduce(sin(D[j, s]) · W[s, t] · [s ≤ t]) }
/-- Accepting neighbour: the same program without `sin`. -/
def bareUnderIverson : TLProgram := tlprog!{ iter t = 4
  axis s : ℕ = 4
  tensor f64 D0(j), W(s, t), D(j, t)
  D[j, 0]    := D0[j]
  D[j, t +1] := maxreduce(D[j, s] · W[s, t] · [s ≤ t]) }

def unaryMaskIns : HashMap String DenseTensor :=
  HashMap.ofList [("K0", zeros [2]), ("Y0", zeros [4]), ("Kn", zeros [4, 2]), ("Qr", zeros [4, 2])]

/-- Accepted: an `exp` history read certified by the mask of a `softmax(where s ≤ t)`, no Iverson factor. -/
def unaryUnderMask : TLProgram := tlprog!{ iter t = 4
  axis s : ℕ = 4
  tensor f64 K0(k), Y0(s), Kn(t, k), Qr(t, k), Kh(k, t), Yh(s, t), Pa(s)
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Yh[s, 0]    := Y0[s]
  Pa[s.]      := softmax(where s ≤ t)(exp(Kh[k, s]) · Qr[t, k])
  Yh[s, t +1] := Pa[s] }

#guard refusalCause unaryUnderIverson unaryIverIns == some (.scan (.stateReadNotCausal "D" "D" 0 0 0))
#guard rendersIverson bareUnderIverson unaryIverIns
#guard (prepared? unaryUnderMask unaryMaskIns).isSome

end ScanIversonRefusalTest
