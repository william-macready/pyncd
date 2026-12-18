import LeanNCD.Eval.Plan.Adapter

/-!
# Shared fixtures for the JAX bridge tests and drivers

The plans and assignments that both `EvalPlanCodegenTest` and the smoke drivers
(`EvalPlanMaxPlusSmoke`, `EvalPlanAffineSmoke32`) build from. They were embedded in
`EvalPlanCodegen.lean` before refactor-program B7; the generator no longer carries any test or
fixture. Donors are named in each docstring or comment; the fixtures keep their original text.
-/

namespace JaxBridge

open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan Std

def idSigs : Array TensorSignature :=
  #[ { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 } ]

def idRead : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[3], oobPolicy := .zeroPad }

def idAssign : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[3]
  , terms := #[{ iterationShape := #[3], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read idRead] }]
  , algebra := admittedAlgebra }

def idIversonPred : PosBoolExpr :=
  .rel .eq (.affine ⟨#[0], 0⟩) (.affine ⟨#[0], 0⟩)

-- `Y[i] := X[i] · [0 = 0]`: the identity read at factor index 0, an Iverson at all-factor index 1.
def idIversonAssign : AssignPlan :=
  { idAssign with terms := #[{ idAssign.terms[0]! with
      factors := #[.read idRead, .iverson idIversonPred] }] }

def scalarRead : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[], bias := #[] }
  , sourceShape := #[], oobPolicy := .zeroPad }

/-- `lowerAssign` rejects with exactly `expected` AND `validateEinsum` rejects the candidate the
    conversion builds for the same assignment — `einsumRenderAgrees`, fixture 12's own agreement
    helper, reused unchanged for the extent rule. -/
def padSigs (srcExtent : Nat) : Array TensorSignature :=
  #[ { shape := #[srcExtent], dtype := .f64 }, { shape := #[3], dtype := .f64 } ]

def padRead (srcExtent : Nat) : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[srcExtent], oobPolicy := .zeroPad }

def padAssign (srcExtent : Nat) : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[3]
  , terms := #[{ iterationShape := #[3], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read (padRead srcExtent)] }]
  , algebra := admittedAlgebra }

def retag32Sigs (sigs : Array TensorSignature) : Array TensorSignature :=
  sigs.map (fun s => if s.dtype == .f64 then { s with dtype := .f32 } else s)

def retag32Assign (a : AssignPlan) : AssignPlan := { a with algebra := admittedAlgebraF32 }

/-- Zero-pad label-extent mismatch (clone `padAssign 2`): `einsumOnly` refuses it for the storage
    kind (before it could reach `labelExtentMismatch`), `affineReference` renders it and its kernel
    validates as `orderedReference32`. Executed bit-exactly in Python by `EvalPlanAffineSmoke32`'s
    standalone-assign route (`f32Pad`). -/
def f32PadSigs : Array TensorSignature := retag32Sigs (padSigs 2)
def f32PadAssign : AssignPlan := retag32Assign (padAssign 2)

end JaxBridge
