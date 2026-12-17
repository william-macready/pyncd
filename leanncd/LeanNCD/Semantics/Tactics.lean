import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Use
import Mathlib.Tactic.Set
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Lift
import Mathlib.Tactic.Monotonicity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Aesop

/-!
# The Mathlib tactics the `Semantics` layer uses

`Semantics/Types` re-exports exactly these tactic modules instead of `Mathlib.Tactic`, whose
import closure is about 2,660 modules and costs ~9 s per importing module; this set costs ~1 s.
A proof that needs another Mathlib tactic adds its module here, not `Mathlib.Tactic`.
-/
