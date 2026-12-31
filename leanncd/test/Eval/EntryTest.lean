import Eval.ExplicitF64
import LeanNCD.Eval.Entry

/-!
# Evaluator entry/report boundary

These checks pin the Wave-E boundary rather than numeric semantics already covered elsewhere:
`evalScheduled` consumes a compiled schedule without owning compilation, and `TLProgram.eval`
preserves warnings in both `EvalReport` and `EvalFailure`.
-/

namespace LeanNCD.Eval
open Std

private def paddedProgram : TLProgram := tlprog!{
  axis i : ℕ = 4
  axis j : ℕ = 3
  Y[i, j] := X[2 * i + j]
}

private def paddedInputs : HashMap String DenseTensor :=
  ({} : HashMap String DenseTensor).insert "X" (DenseTensor.zeros [6])

private def paddedDomainProgram : TLProgram := tlprog!{
  axis i : ℕ = 4
  axis j : ℕ = 3
  Y[i, j] := log(X[2 * i + j])
}

private def paddedConflictProgram : TLProgram := tlprog!{
  axis i : ℕ = 4
  axis j : ℕ = 3
  axis k : ℕ = 2
  Y[i, j, k] := X[2 * i + j] · A[k]
}

/-- Check the complete structured padded-access payload rather than merely its rendered prefix. -/
private def isExpectedPadding : List EvalWarning → Bool
  | [.paddedAccess source 8 6] => source.startsWith "X["
  | _ => false

-- The warning first produced by `inferAxisSizes` reaches the compiler-independent worker report.
run_cmd do
  match paddedProgram.explicitF64.compileToScheduled.run 0 with
  | .error e _ => throwError s!"report worker setup did not compile: {repr e}"
  | .ok sched _ =>
      match evalScheduled sched paddedInputs with
      | .error e => throwError s!"scheduled report evaluation failed: {e}"
      | .ok report =>
          unless isExpectedPadding report.warnings do
            throwError s!"scheduled report lost warning payload: {report.warnings.map toString}"
          unless report.env["Y"]?.map (·.shape) == some [4, 3] do
            throwError "scheduled report did not preserve the full output environment"

-- The source entry returns the same structured warning and full environment.
run_cmd do
  match TLProgram.eval paddedProgram.explicitF64 paddedInputs with
  | .error e => throwError s!"source report evaluation failed: {e}"
  | .ok report =>
      unless isExpectedPadding report.warnings do
        throwError s!"source report lost warning payload: {report.warnings.map toString}"
      unless report.warnings.any (fun w => (toString w).contains "padded-access warning") do
        throwError "warning renderer no longer preserves its compatibility text"
      unless report.env["Y"]?.map (·.shape) == some [4, 3] do
        throwError "source report did not preserve the evaluated environment"

-- The warning's text says what the evaluator does at an out-of-range read, which is not to pad it with zero: a bare
-- read makes its whole term the reduction identity (a pad would give `0 · inf = NaN`), an inline unary of a real
-- statement reads `f(0)`.
#guard (EvalWarning.paddedAccess "X[i]" 8 6).render ==
  "padded-access warning: X[i] max-index 8 ≥ dim 6; an out-of-range read makes its term the reduction identity \
(an inline unary in a real or Boolean statement reads f(0))"
run_cmd do
  let env := paddedInputs.insert "W" ⟨[4], Array.replicate 4 (1.0 / 0.0)⟩
  let bare := tlprog!{
    axis i : ℕ = 4
    axis j : ℕ = 3
    Y[i, j] := X[2 * i + j] · W[i] }
  let unary := tlprog!{
    axis i : ℕ = 4
    axis j : ℕ = 3
    Y[i, j] := exp(X[2 * i + j]) }
  for (prog, want) in [(bare, 0.0), (unary, 1.0)] do
    match TLProgram.eval prog.explicitF64 env with
    | .error e => throwError s!"padded evaluation failed: {e}"
    | .ok report =>
        unless isExpectedPadding report.warnings do
          throwError s!"padded evaluation lost its warning: {report.warnings.map toString}"
        -- `i = 3, j = 2` reads `X[8]` of six elements.
        unless (report.env["Y"]?.bind (·.data[11]?)) == some want do
          throwError s!"the warning's text is wrong about the value: {report.env["Y"]?.map (·.data)}"

-- Warning-free evaluation reports an empty list rather than printing or fabricating diagnostics.
run_cmd do
  let env : HashMap String DenseTensor :=
    ({} : HashMap String DenseTensor).insert "X" (DenseTensor.zeros [2])
  match TLProgram.eval (TLProgram.explicitF64 <| tlprog!{ Y[i] := X[i] }) env with
  | .error e => throwError s!"warning-free report evaluation failed: {e}"
  | .ok report =>
      unless report.warnings.isEmpty do
        throwError s!"warning-free evaluation returned {report.warnings.map toString}"

-- A later fatal worker error must not erase warnings already discovered during shape inference.
-- This program has the same padded affine read as above, then fails immediately because X[0] = 0
-- is outside log's domain.
run_cmd do
  match TLProgram.eval paddedDomainProgram.explicitF64 paddedInputs with
  | .error failure =>
      match failure.error with
      | .unaryDomain .log value context =>
          unless value == 0.0 do
            throwError s!"expected log(0) domain failure, got value {value}"
          unless context.tensor == "X" && context.coord == [0] do
            throwError s!"domain failure lost its source context: {context.tensor} {context.coord}"
          unless isExpectedPadding failure.warnings do
            throwError s!"fatal evaluation lost prior warnings: {failure.warnings.map toString}"
      | error => throwError s!"expected log domain failure after warning, got: {error}"
  | .ok _ => throwError "expected padded-domain program to fail"

-- Inference can itself fail after an earlier position emitted a warning. The X position warns
-- first; the later bare A[k] position conflicts with explicit k=2 versus A's dimension 3.
run_cmd do
  let inputs := paddedInputs.insert "A" (DenseTensor.zeros [3])
  match TLProgram.eval paddedConflictProgram.explicitF64 inputs with
  | .error failure =>
      match failure.error with
      | .shape (.sizeConflict _uid 2 3) =>
          unless isExpectedPadding failure.warnings do
            throwError s!"shape inference failure lost prior warnings: {failure.warnings.map toString}"
      | error => throwError s!"expected size conflict after warning, got: {error}"
  | .ok _ => throwError "expected padded-conflict program to fail during shape inference"

/-! ## f32 Task 1, fixture 7: `evalScheduled` refuses an f32 schedule at its entry

Clones of the accepted identity program (`Y[i] := X[i]`) and of the shape-failing contraction
(`s[] := A[i] · B[i]`) at the bottom of this file, with their declarations made `f32`. The
rejection names `X` / `A` — the first f32 name in USED-name order (external reads, then writes) —
and, crucially, precedes each program's own planted shape or environment failure. -/

private def f32IdentityProgram : TLProgram := tlprog!{
  tensor f32 X(i), Y(i)
  Y[i] := X[i]
}

-- (a) the input is omitted: the refusal precedes the environment failure `evalAssign` would raise.
run_cmd do
  match TLProgram.eval f32IdentityProgram ({} : HashMap String DenseTensor) with
  | .error { error := .unsupportedDtype "X", warnings := [] } => pure ()
  | .error failure =>
      throwError s!"expected the f32 rejection to precede the missing-input failure, got: {failure}"
  | .ok _ => throwError "expected an f32-declared program to be refused by the reference evaluator"

-- (b) the input is supplied: the rejection is about the declared storage kind, nothing else.
run_cmd do
  let inputs : HashMap String DenseTensor :=
    ({} : HashMap String DenseTensor).insert "X" (DenseTensor.zeros [2])
  match TLProgram.eval f32IdentityProgram inputs with
  | .error { error := .unsupportedDtype "X", warnings := [] } => pure ()
  | .error failure => throwError s!"wrong failure for a well-supplied f32 program: {failure}"
  | .ok _ => throwError "expected an f32-declared program to be refused even with its input present"

-- (c) the extents are inconsistent, so SIZE INFERENCE itself fails. This is what makes the guard's
-- POSITION observable: the refusal must come before `inferAxisSizes`, not merely before execution.
private def f32ConflictProgram : TLProgram := tlprog!{
  tensor f32 A(i), B(i)
  s[] := A[i] · B[i]
}

private def conflictEnv : HashMap String DenseTensor :=
  (({} : HashMap String DenseTensor).insert "A" (DenseTensor.zeros [3])).insert "B"
    (DenseTensor.zeros [2])

run_cmd do
  match TLProgram.eval f32ConflictProgram conflictEnv with
  | .error { error := .unsupportedDtype "A", warnings := [] } => pure ()
  | .error failure =>
      throwError s!"expected the f32 rejection to precede the shape failure, got: {failure}"
  | .ok _ => throwError "expected the f32 contraction to be refused before size inference"

-- Control: the SAME program spelled `tensor f64` does reach size inference and fails
-- there — so (c)'s claim is about precedence, not about the shape failure being absent.
run_cmd do
  match TLProgram.eval (TLProgram.explicitF64 <| tlprog!{
    tensor f64 A(i), B(i)
    s[] := A[i] · B[i]
  }) conflictEnv with
  | .error { error := .shape (.solveFailure _), warnings := [] } => pure ()
  | .error failure => throwError s!"fixture 7 control: expected the shape failure, got: {failure}"
  | .ok _ => throwError "fixture 7 control: the planted extent conflict was not reported"

-- Source compilation failures remain typed causes at the entry boundary.
run_cmd do
  match TLProgram.eval (TLProgram.explicitF64 <| tlprog!{
    tensor X(j)
    G[j, 0] := X[j]
    G[j, l + 1] := G[j, l]
  }) ({} : HashMap String DenseTensor) with
  | .error { error := .compile (.scanAxisNotIter "l"), warnings := [] } => pure ()
  | .error failure => throwError s!"compile cause was changed or flattened: {failure}"
  | .ok _ => throwError "expected source entry to preserve scanAxisNotIter"

-- Worker failures likewise retain their nested shape cause through the source entry.
run_cmd do
  let env : HashMap String DenseTensor :=
    (({} : HashMap String DenseTensor).insert "A" (DenseTensor.zeros [3])).insert "B"
      (DenseTensor.zeros [2])
  match TLProgram.eval (TLProgram.explicitF64 <| tlprog!{ s[] := A[i] · B[i] }) env with
  | .error { error := .shape (.solveFailure diagnostic), warnings } =>
      unless warnings.isEmpty do
        throwError s!"shape inference failure unexpectedly carried warnings: {warnings.map toString}"
      unless decide (diagnostic.kind = .inconsistent) do
        throwError s!"expected inconsistent shape diagnostic, got: {renderSolveDiagnostic diagnostic}"
  | .error failure => throwError s!"shape cause was changed or flattened: {failure}"
  | .ok _ => throwError "expected source entry to preserve the shape failure"

/-! ## Buffer length: a supplied tensor holds exactly the cells its header implies

The workers size from the header and read a cell the buffer lacks as `0.0`, so `X` of shape `[2]`
holding one stored `7` used to evaluate `Y[i] := X[i]` to `[7, 0]`. The checked backend refuses such an
input; the reference does too, as `inputBufferMismatch`. -/

private def bufferProgram : TLProgram := TLProgram.explicitF64 <| tlprog!{ Y[i] := X[i] }

private def envOf (entries : List (String × DenseTensor)) : HashMap String DenseTensor :=
  entries.foldl (fun env (nm, t) => env.insert nm t) {}

-- A short buffer is refused, naming the input, its header and the stored length ...
run_cmd do
  match TLProgram.eval bufferProgram (envOf [("X", DenseTensor.mk [2] #[7.0])]) with
  | .error { error := .inputBufferMismatch "X" [2] 1, warnings := [] } => pure ()
  | .error failure => throwError s!"short buffer: wrong refusal: {failure}"
  | .ok _ => throwError "short buffer was accepted and zero-extended"

-- ... and so is a long one (cropped before).
run_cmd do
  match TLProgram.eval bufferProgram (envOf [("X", DenseTensor.mk [2] #[7.0, 0.0, 5.0])]) with
  | .error { error := .inputBufferMismatch "X" [2] 3, warnings := [] } => pure ()
  | .error failure => throwError s!"long buffer: wrong refusal: {failure}"
  | .ok _ => throwError "long buffer was accepted and cropped"

-- Nearest legal neighbour: the same data stored in full is accepted and read as stored.
run_cmd do
  match TLProgram.eval bufferProgram (envOf [("X", DenseTensor.mk [2] #[7.0, 0.0])]) with
  | .ok report =>
      unless report.env["Y"]?.map (·.data) == some #[7.0, 0.0] do
        throwError s!"well-formed buffer read wrongly: {report.env["Y"]?.map (·.data)}"
  | .error failure => throwError s!"well-formed buffer refused: {failure}"

-- A coordinate outside the DOMAIN is a legal padded read, untouched by the buffer check:
-- `Y[1] = X[2]` lies past `X`'s extent and is `0`, while `Y[0] = X[1]` is stored.
run_cmd do
  match TLProgram.eval (TLProgram.explicitF64 <| tlprog!{
      axis i : ℕ = 2
      Y[i] := X[i + 1] }) (envOf [("X", DenseTensor.mk [2] #[7.0, 9.0])]) with
  | .ok report =>
      unless report.env["Y"]?.map (·.data) == some #[9.0, 0.0] do
        throwError s!"padded read changed: {report.env["Y"]?.map (·.data)}"
  | .error failure => throwError s!"padded read refused: {failure}"

-- First-error order: a defined name that is supplied is refused before the buffer is examined ...
run_cmd do
  match TLProgram.eval bufferProgram
      (envOf [("X", DenseTensor.mk [2] #[7.0]), ("Y", DenseTensor.mk [2] #[1.0, 2.0])]) with
  | .error { error := .inputIsDefined "Y", .. } => pure ()
  | .error failure => throwError s!"order: expected inputIsDefined to come first, got: {failure}"
  | .ok _ => throwError "order: malformed input with a defined name was accepted"

-- ... and the buffer is examined before size inference, so a mis-ranked AND short input reports the buffer.
run_cmd do
  match TLProgram.eval bufferProgram (envOf [("X", DenseTensor.mk [2, 2] #[1.0])]) with
  | .error { error := .inputBufferMismatch "X" [2, 2] 1, .. } => pure ()
  | .error failure => throwError s!"order: expected the buffer refusal before sizing, got: {failure}"
  | .ok _ => throwError "order: mis-ranked short input was accepted"

-- An input the program does not use is not examined.
run_cmd do
  match TLProgram.eval bufferProgram
      (envOf [("X", DenseTensor.mk [2] #[7.0, 0.0]), ("Unused", DenseTensor.mk [2] #[1.0])]) with
  | .ok _ => pure ()
  | .error failure => throwError s!"an unused malformed input was refused: {failure}"

end LeanNCD.Eval
