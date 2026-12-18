import LeanNCD.DSL.Ast

/-!
# `LHSSlot.view`: the one slot classifier and the one net-coefficient normaliser

Every question about which axes an LHS slot names (placement UIDs, a repeated axis, a source-free
row, the scan-slot tests) is a projection of `LHSSlot.view`, whose `.row` arm carries
`normalizeCoeffs`. Before it, the front end answered from `idxDensify` over a first-seen basis and
the checked plan from `normalizeCoeffs`, and nothing pinned them equal. This file pins them equal on
the slot grammar, against an oracle that never calls `idxAffineForm`, and pins the ONE place they
differ, the list ORDER (ascending UID for `normalizeCoeffs`, first seen for a densified basis).
-/

namespace LeanNCD.SlotViewTest
open LeanNCD

def ax (n : String) (u : UID) : AxisSpec := { name := n, uid := u, kind := .nat }
def A := ax "a" 1
def B := ax "b" 2
def C := ax "c" 3

/-- The densified view: first-seen basis, nonzero entries, as `(uid, coeff)` in basis order. -/
def densifiedNet (e : IdxExpr) : List (UID × Int) :=
  let (_, cf) := idxAffineForm e
  let us := (cf.map (·.2)).eraseDups
  (us.zip (idxDensify cf us)).filter (fun (_, c) => c != 0)

/-- The oracle: the net coefficient per uid straight from the `IdxExpr`, ascending uid. -/
def oracle (e : IdxExpr) : List (UID × Int) :=
  let terms : List (Int × UID) := match e with
    | .axis a => [(1, a.uid)] | .const _ => [] | .scale c a => [(c, a.uid)]
    | .shift a _ => [(1, a.uid)] | .affine _ xs => xs.map (fun (c, a) => (c, a.uid))
  [1, 2, 3].filterMap (fun u =>
    let s := (terms.filter (·.2 == u)).foldl (fun acc (c, _) => acc + c) 0
    if s == 0 then none else some (u, s))

def oracleBias (e : IdxExpr) : Int := match e with
  | .const n => n | .shift _ n => n | .affine n _ => n | _ => 0

def sortByUid (l : List (UID × Int)) : List (UID × Int) := l.toArray.qsort (fun a b => a.1 < b.1) |>.toList

def coefs : List Int := [-2, -1, 0, 1, 2]
def axes : List AxisSpec := [A, B, C]
def terms : List (Int × AxisSpec) := coefs.flatMap (fun c => axes.map (fun a => (c, a)))

def lists : Nat → List (List (Int × AxisSpec))
  | 0 => [[]]
  | n + 1 => [] :: (lists n).flatMap (fun l => if l.length < 3 then terms.map (fun t => t :: l) else [])

/-- Every expression form over three axes, coefficients in `[-2, 2]`, up to three terms (repeats
and cancellations included): 18,124 expressions. -/
def grid : List IdxExpr :=
  (coefs.map IdxExpr.const) ++ (axes.map IdxExpr.axis) ++
  (coefs.flatMap (fun c => axes.map (IdxExpr.scale c))) ++
  ((List.range 7).flatMap (fun (k : Nat) => axes.map (fun a => IdxExpr.shift a ((k : Int) - 3)))) ++
  (coefs.flatMap (fun n => (lists 3).map (IdxExpr.affine n)))

#guard grid.length == 18124

/-! ## The two normalisers agree on every value, bias and classification -/

#guard grid.all fun e => sortByUid (densifiedNet e) == oracle e
#guard grid.all fun e => (normalizeCoeffs (idxAffineForm e).2).map (fun (c, u) => (u, c)) == oracle e
#guard grid.all fun e => (idxAffineForm e).1 == oracleBias e
-- "names no source axis" is the same question either way.
#guard grid.all fun e => (densifiedNet e).isEmpty == (normalizeCoeffs (idxAffineForm e).2).isEmpty
-- ... and so is the multi-axis class `scatterAffineClass` (checked against the oracle, not against the
-- normaliser it is built from).
#guard grid.all fun e => (scatterAffineClass e == .multiAxis) == decide ((oracle e).length > 1)

/-! ## The decided order: ascending UID, where a first-seen basis keeps source order

`B + A` is the witness: the densified basis lists `[B, A]`, `normalizeCoeffs` lists `[A, B]`. The
placed-UID list of a slot follows `normalizeCoeffs`; a consumer that wants source order (the
reference's `scanScatterSourceAxes`) derives it itself. -/

def swapped : IdxExpr := .affine 0 [(1, B), (1, A)]
#guard (densifiedNet swapped).map (·.1) == [2, 1]
#guard (normalizeCoeffs (idxAffineForm swapped).2).map (·.2) == [1, 2]
#guard (LHSSlot.affine swapped).placedUids == [1, 2]
-- Ascending and duplicate-free on the whole grid.
#guard grid.all fun e =>
  let us := (normalizeCoeffs (idxAffineForm e).2).map (·.2)
  us == (us.toArray.qsort (· < ·)).toList && us.eraseDups == us

/-! ## `LHSSlot.view` and what is derived from it -/

#guard (LHSSlot.free A).view == .free 1 false
#guard (LHSSlot.freeNorm A).view == .free 1 true
#guard (LHSSlot.iterAt A 3).view == .iterAt 1 3
#guard (LHSSlot.iterNext A).view == .iterNext 1
#guard (LHSSlot.affine (.const 3)).view == .const 3
#guard (LHSSlot.affine (.shift A 2)).view == .row 2 [(1, 1)]
-- duplicates fold, cancellations drop, ascending UID.
#guard (LHSSlot.affine (.affine 0 [(2, B), (3, A), (-2, B), (1, C), (1, A)])).view == .row 0 [(4, 1), (1, 3)]

#guard (LHSSlot.free A).placedUids == [1]
#guard (LHSSlot.freeNorm B).placedUids == [2]
#guard (LHSSlot.iterNext A).placedUids == []
#guard (LHSSlot.iterAt A 0).placedUids == []
#guard (LHSSlot.affine (.const 3)).placedUids == []
#guard (LHSSlot.affine (.affine 0 [(1, A), (-1, A), (1, B)])).placedUids == [2]

-- a repeated axis is a diagonal placement: through two slots, through `2 * j` beside `j`, through
-- `free` beside `freeNorm`; an iteration slot and a cancelled axis do not count.
#guard slotsRepeatAxis [.free A, .free A, .iterNext C]
#guard slotsRepeatAxis [.affine (.scale 2 A), .free A, .iterNext C]
#guard slotsRepeatAxis [.free A, .freeNorm A]
#guard !slotsRepeatAxis [.affine (.affine 0 [(0, A), (1, B)]), .free A, .iterNext C]
#guard !slotsRepeatAxis [.affine (.affine 0 [(1, A), (-1, A)]), .free A]
#guard !slotsRepeatAxis [.free A, .iterNext A]

/-! ## One source-free predicate, and the constant slot it deliberately includes

`LHSSlot.affineWithoutSource` is true for the constant slot `[=n]` as well as for a row whose net
coefficients are all zero. The state-scatter rewrite (`hasSourceFreeSlot`, private) excludes the
constant slot by `view.isConst` because `lowerArith` rewrites a surface constant to a unit-axis row;
`StateScatterTest` pins that exclusion on whole programs (`Z[=0, t +1]` merges, `Z[0 * j, t +1]` is
left whole). Here the two classes are told apart at the slot. -/

#guard (LHSSlot.affine (.const 3)).affineWithoutSource
#guard (LHSSlot.affine (.const 3)).view.isConst
#guard (LHSSlot.affine (.scale 0 A)).affineWithoutSource
#guard !(LHSSlot.affine (.scale 0 A)).view.isConst
#guard (LHSSlot.affine (.affine 2 [(0, A), (0, B)])).affineWithoutSource
#guard (LHSSlot.affine (.affine 0 [(1, A), (-1, A)])).affineWithoutSource
#guard !(LHSSlot.affine (.affine 0 [(0, A), (1, B)])).affineWithoutSource
#guard !(LHSSlot.free A).affineWithoutSource
#guard !(LHSSlot.iterAt A 0).affineWithoutSource
-- on the whole grid the slot predicate is the normaliser's emptiness, constant slot included.
#guard grid.all fun e =>
  (LHSSlot.affine e).affineWithoutSource == (normalizeCoeffs (idxAffineForm e).2).isEmpty

/-! ## Scan-slot tests -/

#guard (LHSSlot.iterNext A).isIterNext && !(LHSSlot.iterAt A 0).isIterNext && !(LHSSlot.free A).isIterNext
#guard (LHSSlot.iterNext A).isScanSlot && (LHSSlot.iterAt A 0).isScanSlot
#guard !(LHSSlot.free A).isScanSlot && !(LHSSlot.affine (.shift A 1)).isScanSlot
#guard slotsCarryIterSlot [.free B, .iterAt A 1]
#guard !slotsCarryIterSlot [.free B, .affine (.shift A 1)]

end LeanNCD.SlotViewTest
