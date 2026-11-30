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
einsum candidate path (`requireNoIverson`) still refuses; that is pinned in `EvalPlanCodegen.lean`.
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
some (ScanPlanError.causalityFailure 1 1 0 0)`); no JAX-level fixture reaches it. -/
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

/-! ## The natural KV cache (nonlin fixture `kv_nat`): the value read needs its own causality certificate

A masked softmax (`softmax(where s ≤ t)`) certifies only the KEY read `Kh[k, s]` it feeds. The value read
`Vh[v, s]` of the same history axis is a separate bare state read, so it carries its own `[s ≤ t]` factor.
That factor is value-redundant (`Pa[s]` is already zero past `t`); it exists for the checker. Without it the
checker refuses the program with `stateReadNotCausal "Kh" "Vh" 3 0 1`; the two programs below differ in
exactly that one factor. Only shapes matter for the signature, so the inputs are zero-filled. -/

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
/-- Refused neighbour: the same program without the `[s ≤ t]` factor on the value read. -/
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
#guard refusalCause kvNatUnguarded kvNatInputs == some (.scan (.stateReadNotCausal "Kh" "Vh" 3 0 1))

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
