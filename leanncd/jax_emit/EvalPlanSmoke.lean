import LeanNCD.Eval.Plan.Adapter
import LeanNCD.DSL.Compile
import EvalPlanCodegen

/-!
# Wave C JAX evaluator smoke test — einsum driver (`docs/superpowers/plans/2026-08-10-jax-evalplan-smoke.md`)

The executable driver for the completed `einsumOnly` smoke. All reusable code generation now lives
in `EvalPlanCodegen.lean` (`JaxBridge` namespace, plan 2026-08-10-jax-full-affine-semantics Task 2);
this file keeps only fixture selection, Dense execution, generated-module assembly, and the
adversarial rejection check. Behavior is unchanged: it still compiles the affine-bias fixture
through `prepareEvalPlan`, emits a real `jnp.einsum` module, and confirms the shifted fixture is
rejected with `nonzeroAffineBias` before any Python is written for it.

Kept out of the default build: registered only in the non-default `JaxEmit` `lean_lib`, no
`LeanNCD` public API touched, no JAX dependency added anywhere in this project's own toolchain.
-/

namespace LeanNCD.Eval.Plan.JaxSmoke

open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan Std

def affineProg : TLProgram := tlprog!{
  tensor f64 W(i, j), x(j), b(i), Y(i)
  Y[i] := W[i, j] · x[j] + b[i]
}

def affineInputs : HashMap String DenseTensor :=
  HashMap.ofList
    [ ("W", ⟨[2, 1], #[2.0, 3.0]⟩)
    , ("x", ⟨[1], #[5.0]⟩)
    , ("b", ⟨[2], #[1.0, 1.0]⟩) ]

def shiftedProg : TLProgram := tlprog!{
  axis i : ℕ = 3
  tensor f64 A(i), Y(i)
  Y[i] := A[i + 1]
}

/-- Scores plus bias: the `b[k]` term reads no `q`, so `einsumOnly` einsums it over `k` and broadcasts
    it across `q`. With `Q = I₂` and `K = [[1,2],[3,4],[5,6]]` Dense gives `K[k,·]·Q[q,·] + b[k]`. -/
def scoresBiasProg : TLProgram := tlprog!{
  tensor f64 Q(q, d), K(k, d), b(k), S(q, k)
  S[q, k] := Q[q, d] · K[k, d] + b[k]
}

def scoresBiasInputs : HashMap String DenseTensor :=
  HashMap.ofList
    [ ("Q", ⟨[2, 2], #[1.0, 0.0, 0.0, 1.0]⟩)
    , ("K", ⟨[3, 2], #[1.0, 2.0, 3.0, 4.0, 5.0, 6.0]⟩)
    , ("b", ⟨[3], #[100.0, 200.0, 300.0]⟩) ]

/-- The uncovered output position is the TRAILING one and both extents are 2: numpy's trailing-axis
    alignment would return the transpose, so only the reshape makes this right. -/
def trailingProg : TLProgram := tlprog!{
  axis k : ℕ = 2
  tensor f64 a(q), Y(q, k)
  Y[q, k] := a[q]
}

def trailingInputs : HashMap String DenseTensor :=
  HashMap.ofList [("a", ⟨[2], #[1.0, 2.0]⟩)]

end LeanNCD.Eval.Plan.JaxSmoke

open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan LeanNCD.Eval.Plan.JaxSmoke Std
open JaxBridge

/-- Compile, prepare and run `prog` on Dense, require Dense's `outName` to be exactly `expected`, and
    write an `einsumOnly` module carrying the inputs and Dense's result for the Python verifier. -/
def emitBroadcastModule (prog : TLProgram) (inputs : HashMap String DenseTensor) (outName : String)
    (expectedShape : List Nat) (expected : Array Float) (path : String) : IO Unit := do
  let sched ← match prog.compileToScheduled.run 0 with
    | .ok sched _ => pure sched
    | .error e _  => throw (IO.userError s!"{outName} compile failed: {repr e}")
  let prepared ← match prepareEvalPlan sched (InputSignature.ofDenseInputs inputs) with
    | .ok p => pure p
    | .error f => throw (IO.userError s!"{outName} prepare failed: {LeanNCD.Eval.Plan.PlanCompileCause.render f.cause}")
  let report ← match runPreparedDense prepared inputs with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{outName} Dense run failed: {repr e.cause}")
  let t ← match report.env[outName]? with
    | some t => pure t
    | none => throw (IO.userError s!"{outName} Dense run produced no '{outName}' tensor")
  unless t.shape == expectedShape && t.data == expected do
    throw (IO.userError s!"{outName} Dense mismatch: shape={t.shape} data={t.data}")
  let src ← match generateNamed .einsumOnly prepared with
    | .ok src => pure src
    | .error e => throw (IO.userError s!"{outName} codegen failed: {repr e}")
  let inputConsts ← match renderInputConstants prepared inputs with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"{outName} input-constant rendering failed: {repr e}")
  let moduleSrc := String.intercalate "\n\n"
    ["import jax.numpy as jnp", inputConsts, renderExpectedOutputConstants outName t, src]
  IO.FS.writeFile path (moduleSrc ++ "\n")
  IO.println s!"Generated {path}"

def main (args : List String) : IO Unit := do
  let outputPath := args.head?.getD "generated_evalplan_smoke.py"
  -- Optional second and third arguments: the broadcast-term modules (see `scoresBiasProg`).
  match args with
  | _ :: scoresPath :: trailingPath :: _ =>
      emitBroadcastModule scoresBiasProg scoresBiasInputs "S" [2, 3]
        #[101.0, 203.0, 305.0, 102.0, 204.0, 306.0] scoresPath
      emitBroadcastModule trailingProg trailingInputs "Y" [2, 2] #[1.0, 1.0, 2.0, 2.0] trailingPath
  | _ => pure ()
  -- Compile + prepare the affine fixture.
  let sched ← match affineProg.compileToScheduled.run 0 with
    | .ok sched _ => pure sched
    | .error e _  => throw (IO.userError s!"affineProg compile failed: {repr e}")
  let prepared ← match prepareEvalPlan sched (InputSignature.ofDenseInputs affineInputs) with
    | .ok p => pure p
    | .error f => throw (IO.userError s!"affineProg prepare failed: {LeanNCD.Eval.Plan.PlanCompileCause.render f.cause}")
  -- Run Dense and require the known-good result.
  let report ← match runPreparedDense prepared affineInputs with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"affineProg Dense run failed: {repr e.cause}")
  let yTensor ← match report.env["Y"]? with
    | some t => pure t
    | none => throw (IO.userError "affineProg Dense run produced no 'Y' tensor")
  unless yTensor.shape == [2] && yTensor.data == #[11.0, 16.0] do
    throw (IO.userError s!"affineProg Dense Y mismatch: shape={yTensor.shape} data={yTensor.data}")
  -- Generate the Python module from the checked, prepared plan only (einsumOnly mode).
  let forwardSrc ← match generateNamed .einsumOnly prepared with
    | .ok src => pure src
    | .error e => throw (IO.userError s!"affineProg codegen failed: {repr e}")
  let inputConsts ← match
      renderInputConstants prepared affineInputs with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"input-constant rendering failed: {repr e}")
  let outputConsts := renderExpectedOutputConstants "Y" yTensor
  let moduleSrc := String.intercalate "\n\n"
    ["import jax.numpy as jnp", inputConsts, outputConsts, forwardSrc]
  IO.FS.writeFile outputPath (moduleSrc ++ "\n")
  IO.println s!"Generated {outputPath}"
  -- Confirm the shifted-affine fixture is rejected by codegen BEFORE any Python is emitted for it.
  let shiftedSched ← match shiftedProg.compileToScheduled.run 0 with
    | .ok sched _ => pure sched
    | .error e _  => throw (IO.userError s!"shiftedProg compile failed: {repr e}")
  let shiftedInputs : HashMap String DenseTensor := HashMap.ofList [("A", ⟨[3], #[1.0, 2.0, 3.0]⟩)]
  let shiftedPrepared ← match prepareEvalPlan shiftedSched (InputSignature.ofDenseInputs shiftedInputs) with
    | .ok p => pure p
    | .error f =>
        throw (IO.userError s!"shiftedProg prepare failed: {LeanNCD.Eval.Plan.PlanCompileCause.render f.cause}")
  match generateNamed .einsumOnly shiftedPrepared with
  | .ok _ => throw (IO.userError "shiftedProg codegen unexpectedly succeeded: expected a nonzeroAffineBias rejection")
  | .error (.nonzeroAffineBias ni ti fi ri biasVal) =>
      IO.println
        s!"shiftedProg correctly rejected: nonzeroAffineBias node={ni} term={ti} factor={fi} \
row={ri} bias={biasVal}"
  | .error other =>
      throw (IO.userError s!"shiftedProg codegen failed with the wrong error: {repr other}")
