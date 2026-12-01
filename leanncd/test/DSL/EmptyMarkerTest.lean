import LeanNCD.DSL.Compile
namespace LeanNCD

/-!
# The `∅` empty marker

`∅` is a `tl_rhs` alternative that elaborates to an empty-terms identity RHS.  It means "this scan
state starts empty", so the elaborator accepts it only on a scan BASE statement (an LHS with a
numeric slot) and rejects it anywhere else.
-/

-- Accepted: the marker as a scan base, in every position of the numeric slot.
private def baseLast : TLProgram := tlprog!{ iter t = 3
  tensor f64 W(j, t), H(j, t)
  H[j, 0]    := ∅
  H[j, t +1] := H[j, t] + W[j, t] }
#guard match baseLast.stmts.head? with
  | some (.assign "H" [_, .iterAt _ 0] r) => r == { body := ⟨[]⟩, nonlin := .identity }
  | _ => false

private def baseFirst : TLProgram := tlprog!{ iter t = 3
  tensor f64 W(t, k), K(t, k)
  K[0, k]    := ∅
  K[t +1, k] := K[t, k] + W[t, k] }
#guard baseFirst.stmts.length == 2

private def baseOnlySlot : TLProgram := tlprog!{ iter t = 3
  tensor f64 W(t), H(t)
  H[0]    := ∅
  H[t +1] := H[t] + W[t] }
#guard baseOnlySlot.stmts.length == 2

private def baseMulti : TLProgram := tlprog!{ iter r = 2, c = 2
  tensor f64 W(r, c, j), S(r, c, j)
  S[0, c, j] := ∅
  S[r +1, c, j] := S[r, c, j] + W[r, c, j] }
#guard baseMulti.stmts.length == 2

-- Rejected: top level, no numeric slot.
/-- error: `∅` is only allowed on a scan base statement (an LHS with a numeric slot, e.g. `H[j, 0] := ∅`) -/
#guard_msgs (error) in
private def topLevel : TLProgram := tlprog!{ tensor f64 Y(i)
  Y[i] := ∅ }

-- Rejected: as the recurrence (the silent-zero-state hazard).
/-- error: `∅` is only allowed on a scan base statement (an LHS with a numeric slot, e.g. `H[j, 0] := ∅`) -/
#guard_msgs (error) in
private def asRecurrence : TLProgram := tlprog!{ iter t = 3
  tensor f64 H0(j), H(j, t)
  H[j, 0]    := H0[j]
  H[j, t +1] := ∅ }

end LeanNCD
