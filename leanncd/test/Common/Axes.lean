import LeanNCD.DSL.Ast

/-! Shared test fixture: a real-kind axis from a name and a uid. Open `TestCommon` to use it. -/
namespace TestCommon

def ax (nm : String) (u : Nat) : LeanNCD.AxisSpec := { name := nm, uid := u, kind := .real }

end TestCommon
