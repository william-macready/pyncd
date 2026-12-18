import LeanNCD
import LeanNCD.Bridge.Realize

/-! The one link from the semantic tower to the categorical base: the signed formal stride
matrix `-2 i + 3` is realized by `realizeStMat`, and its polynomial coordinate is the raw
affine value.

Lives in `CategoricalSpecTests` (not `Tests`) because it needs `Bridge.Realize`, which the
default build no longer contains (refactor program B6). It was `existing_stmat_seam` in
`Semantics/ContractTest` before that. -/

namespace LeanNCD.Semantics.Fixtures

namespace SignedStride

def signedAxis : AxisSpec := ⟨"i", 7, .nat⟩
def signedIdx : IdxExpr := .affine 3 [(-2, signedAxis)]
def signedPresentation : StMatP :=
  { domLen := 1, codLen := 1, coeffs := [(idxToRow [7] signedIdx).1]
    «bias» := [(idxToRow [7] signedIdx).2] }

example : signedPresentation.wellFormed = true := by decide
example : signedPresentation.coeffs = [[-2]] ∧ signedPresentation.bias = [3] := by decide

abbrev oneAxis : StObj := [{ name := some "i", size := .lit 4 }]
noncomputable def signedMatrix : StMat oneAxis oneAxis :=
  realizeStMat signedPresentation oneAxis oneAxis

noncomputable def coordinate (m : StMat dom cod) (x : Fin dom.length → Coeff) :
    Fin cod.length → Coeff :=
  fun i => (∑ j, m.coeffs i j * x j) + m.bias i

/-- Polynomial coordinates really implement the realized DSL coefficient and bias. -/
theorem signed_coordinate (x : Int) :
    coordinate signedMatrix (fun _ => intToCoeff x) 0 = intToCoeff (-2 * x + 3) := by
  simp [coordinate, signedMatrix, realizeStMat, signedPresentation, signedIdx,
    signedAxis, idxToRow, idxAffineForm, idxDensify, oneAxis, intToCoeff]

noncomputable def integerCoordinate (x : Int) : Int :=
  MvPolynomial.eval (fun _ => (0 : Int))
    (coordinate signedMatrix (fun _ => intToCoeff x) 0)

theorem integerCoordinate_eq (x : Int) : integerCoordinate x = -2 * x + 3 := by
  rw [integerCoordinate, signed_coordinate]
  exact MvPolynomial.eval_C _

end SignedStride

def signedRaw (x : Int) : Int := -2 * x + 3
theorem existing_stmat_seam (x : Int) :
    signedRaw x = SignedStride.integerCoordinate x :=
  (SignedStride.integerCoordinate_eq x).symm

#guard signedRaw 2 == -1
#print axioms existing_stmat_seam

end LeanNCD.Semantics.Fixtures
