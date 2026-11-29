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

end ScanIversonRefusalTest
