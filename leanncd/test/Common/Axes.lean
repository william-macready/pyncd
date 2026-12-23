import LeanNCD.DSL.Ast

/-! Shared test fixture: an axis from a name and a UID. Open `TestCommon` to use it. -/
namespace TestCommon

def ax (nm : String) (u : Nat) : LeanNCD.AxisSpec := { name := nm, uid := u }

end TestCommon
