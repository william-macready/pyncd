import LeanNCD.Eval.Tensor

/-! Shared test fixtures for the Float evaluator: a dense tensor from a shape and a flat list, and the two
infinities the tropical tests compare against. Open `TestCommon` to use them. -/
namespace TestCommon

def tensorOf (shape : List Nat) (xs : List Float) : LeanNCD.Eval.DenseTensor := ⟨shape, xs.toArray⟩

def negInf : Float := -1.0 / 0.0

def pinf : Float := 1.0 / 0.0

end TestCommon
