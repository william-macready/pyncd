import LeanNCD.Eval.Plan.Compile
import LeanNCD.Eval.Plan.Scan
import LeanNCD.Eval.Contract

/-!
# The contraction table has one owner (`SortAlgebra.ops.contraction`)

Every algebra constant, selector, recognizer and reference `Combine` now DERIVES from the owner. This module
(1) pins each derived value to a literal copy of the hand-written table it replaced (taken from `main`
65fd7bff), so the derivation provably changed nothing, and (2) states the laws a future sort must satisfy.
The literals are deliberately written out in full: they are the specification, not a second owner.
-/
namespace LeanNCD.Laws.ContractionOwner
open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan

private def inf : Float := 1.0 / 0.0
private def nan : Float := 0.0 / 0.0

/-! ## Plan layer: derived constants equal the old literals -/
private def oldReal : ContractionAlgebra :=
  { factorOp := .mul, factorId := .f64 (Float.toBits 1.0), reduceOp := .add, reduceId := .f64 (Float.toBits 0.0) }
private def oldMax : ContractionAlgebra :=
  { factorOp := .add, factorId := .f64 (Float.toBits 0.0), reduceOp := .max, reduceId := .f64 (Float.toBits (-inf)) }
private def oldMin : ContractionAlgebra :=
  { factorOp := .add, factorId := .f64 (Float.toBits 0.0), reduceOp := .min, reduceId := .f64 (Float.toBits inf) }
private def oldBool : ContractionAlgebra :=
  { factorOp := .min, factorId := .bool true, reduceOp := .max, reduceId := .bool false }
private def oldRealF32 : ContractionAlgebra :=
  { factorOp := .mul, factorId := .f32 0x3f800000, reduceOp := .add, reduceId := .f32 0x00000000 }
private def oldMaxF32 : ContractionAlgebra :=
  { factorOp := .add, factorId := .f32 0x00000000, reduceOp := .max, reduceId := .f32 0xff800000 }
private def oldMinF32 : ContractionAlgebra :=
  { factorOp := .add, factorId := .f32 0x00000000, reduceOp := .min, reduceId := .f32 0x7f800000 }

#guard admittedAlgebra == oldReal
#guard admittedAlgebraMax == oldMax
#guard admittedAlgebraMin == oldMin
#guard admittedAlgebraBool == oldBool
#guard admittedAlgebraF32 == oldRealF32
#guard admittedAlgebraF32Max == oldMaxF32
#guard admittedAlgebraF32Min == oldMinF32
#guard admittedAlgebras == [oldReal, oldMax, oldMin]
#guard admittedAlgebrasF32 == [oldRealF32, oldMaxF32, oldMinF32]
#guard admittedAlgebrasFor .f64 == [oldReal, oldMax, oldMin]
#guard admittedAlgebrasFor .bool == [oldBool]
#guard admittedAlgebrasFor .f32 == []
#guard admittedAlgebrasForF32 .f32 == [oldRealF32, oldMaxF32, oldMinF32]
#guard admittedAlgebrasForF32 .bool == [oldBool]
#guard admittedAlgebrasForF32 .f64 == []
#guard algebraForAgg .sum == oldReal && algebraForAgg .max == oldMax && algebraForAgg .min == oldMin
#guard algebraForAggF32 .sum == oldRealF32 && algebraForAggF32 .max == oldMaxF32 && algebraForAggF32 .min == oldMinF32
#guard algebraForDest .bool .sum == oldBool && algebraForDest .f64 .max == oldMax && algebraForDest .f32 .min == oldMinF32
-- (a `bool` destination with `max`/`min` is the unchecked pair `checkPredicateOutput` refuses: the old table handed it
-- `oldBool`, `select` gives it the tropical sort, so the `tropical` read-cast flag and the algebra now agree)

/-- The recognizer this replaces, verbatim. -/
private def oldStateInit (alg : ContractionAlgebra) : StateInit :=
  match alg.factorOp, alg.reduceOp with
  | .add, .max => .negInf
  | .add, .min => .posInf
  | _, _ => .zero

private def allOps : List ScalarBinOp := [.add, .mul, .min, .max]
-- Over EVERY operation pair (also pairs no sort uses) the identities are irrelevant to the old rule.
#guard allOps.all fun f => allOps.all fun r =>
  let a : ContractionAlgebra := { factorOp := f, factorId := .f64 0, reduceOp := r, reduceId := .f64 0 }
  algebraStateInit a == oldStateInit a

/-! ## Reference layer: derived `Combine`s behave as the old constants on a value grid (bit-exact) -/
private def oldCombineReal : Combine := ⟨(· * ·), (· + ·), 0.0, 1.0⟩
private def oldCombineBool : Combine := ⟨minNaN, maxNaN, 0.0, 1.0⟩
private def oldCombineMax : Combine := ⟨(· + ·), maxNaN, -inf, 0.0⟩
private def oldCombineMin : Combine := ⟨(· + ·), minNaN, inf, 0.0⟩

private def grid : List Float := [0.0, -0.0, 1.0, -1.0, 2.5, -3.5, 0.5, inf, -inf, nan]
private def sameCombine (a b : Combine) : Bool :=
  a.unit0.toBits == b.unit0.toBits && a.unit1.toBits == b.unit1.toBits &&
  grid.all fun x => grid.all fun y =>
    (a.mul x y).toBits == (b.mul x y).toBits && (a.combine x y).toBits == (b.combine x y).toBits

#guard sameCombine Combine.real oldCombineReal
#guard sameCombine Combine.bool oldCombineBool
#guard sameCombine Combine.max oldCombineMax
#guard sameCombine Combine.min oldCombineMin

private def oldCombineFor (decls : List Decl) (nm : String) (agg : AggOp) : Combine :=
  match agg with
  | .max => oldCombineMax
  | .min => oldCombineMin
  | .sum => if isPredicateDest decls nm then oldCombineBool else oldCombineReal

private def predDecls : List Decl := [.predicate "P" []]
-- Equal to the old table on EVERY (annotation, destination) pair, the unchecked ones included.
#guard [AggOp.sum, .max, .min].all fun agg => ["P", "X"].all fun nm => [predDecls, []].all fun ds =>
  sameCombine (combineFor ds nm agg) (oldCombineFor ds nm agg)
-- The one priority (`SortAlgebra.select`), annotation first: a `max`/`min` statement into a predicate-named
-- destination is tropical (`ContractTest` pins its reads uncoerced); only `sum` lets a predicate select `bool`.
-- `Stmt.algebra` ranked the declaration first before C1; the two differ only on the pair `checkPredicateOutput`
-- refuses, and they now agree.
#guard sameCombine (combineFor predDecls "P" .max) oldCombineMax
#guard SortAlgebra.select true .max == SortAlgebra.maxPlus && SortAlgebra.select true .min == SortAlgebra.minPlus
#guard SortAlgebra.select true .sum == SortAlgebra.bool && SortAlgebra.select false .sum == SortAlgebra.real
#guard SortAlgebra.select false .max == SortAlgebra.maxPlus && SortAlgebra.select false .min == SortAlgebra.minPlus

/-- The `boolReadCast` this replaces, verbatim (taking the combine as the old selection did). -/
private def oldBoolReadCast (decls : List Decl) (nm : String) (c : Combine) (agg : AggOp) :
    String → Float → Float :=
  match agg with
  | .sum => fun src v =>
      if isPredicateDest decls nm && !isPredicateDest decls src then
        (if v != 0.0 then c.unit1 else c.unit0)
      else v
  | .max | .min => fun src v =>
      if isPredicateDest decls src then (if v != 0.0 then c.unit1 else c.unit0) else v

#guard [AggOp.sum, .max, .min].all fun agg => ["P", "X"].all fun nm => ["P", "X"].all fun src =>
  grid.all fun v =>
    let c := combineFor predDecls nm agg
    (boolReadCast predDecls nm c agg src v).toBits == (oldBoolReadCast predDecls nm c agg src v).toBits

/-! ## Laws a sort must satisfy (the checks a future sort runs through) -/
private def dtypesOf (s : SortAlgebra) : List ScalarDType :=
  if s.ops.destClass == .predicate then [.bool] else [.f64, .f32]

-- recognition round-trips: the operation pair identifies the sort (so pairs are pairwise distinct)
#guard SortAlgebra.all.all fun s => (dtypesOf s).all fun d => (ContractionAlgebra.ofSort d s).sort? == some s
-- the only sorts with a Boolean form use `zero` as `0_K` (pins `reduceConst`'s totality on `.bool`)
#guard SortAlgebra.all.all fun s => s.ops.destClass != .predicate || s.ops.contraction.reduceId == .zero
-- every sort is admitted on exactly the dtypes of its class
#guard SortAlgebra.all.all fun s => (dtypesOf s).all fun d => (ContractionAlgebra.forDtype d).contains (ContractionAlgebra.ofSort d s)
-- the previously stored facts, now derived or tabulated, are unchanged
#guard SortAlgebra.all.map (·.isTropical) == [false, false, true, true]
#guard SortAlgebra.all.map (·.ops.stateAgg) == [.sum, .sum, .max, .min]
#guard SortAlgebra.all.map (·.isPredicate) == [false, true, false, false]
-- `AggOp.sum.algebra` is the sort `writerVotes` treats as "no tropical choice"
#guard SortAlgebra.all.map (· != AggOp.sum.algebra) == [false, true, true, true]
#guard AggOp.algebra .sum == SortAlgebra.real && AggOp.algebra .max == SortAlgebra.maxPlus && AggOp.algebra .min == SortAlgebra.minPlus

/-! ## Semiring axioms, independent of the owner table

The plan and reference layers both derive from `SortAlgebra.ops.contraction`, so a differential between them cannot
notice a wrong sort -> (⊗, ⊕, `1_K`, `0_K`) choice, and the literal pins above are the only other check. These
laws are a second one that does not copy the table: whatever the owner says, each sort's reference `Combine` must
satisfy the semiring axioms on exact (dyadic) values. -/
private def lawGrid (s : SortAlgebra) : List Float :=
  if s.isPredicate then [0.0, 1.0] else [0.0, 1.0, -1.0, 2.0, 0.5, -3.5]

private def semiringLaws (c : Combine) (g : List Float) : Bool :=
  g.all fun x =>
    c.combine c.unit0 x == x && c.combine x c.unit0 == x &&
    c.mul c.unit1 x == x && c.mul x c.unit1 == x &&
    c.mul c.unit0 x == c.unit0 && c.mul x c.unit0 == c.unit0 &&
    g.all fun y =>
      c.combine x y == c.combine y x &&
      g.all fun z =>
        c.combine (c.combine x y) z == c.combine x (c.combine y z) &&
        c.mul x (c.combine y z) == c.combine (c.mul x y) (c.mul x z) &&
        c.mul (c.combine y z) x == c.combine (c.mul y x) (c.mul z x)

#guard SortAlgebra.all.all fun s => semiringLaws (Combine.ofContraction s.ops.contraction) (lawGrid s)
-- the check can fail: a wrong `0_K` (real with `1`), a wrong `1_K` (max-plus with `1`), a wrong ⊕ (real with ⊗ for ⊕)
#guard !semiringLaws { Combine.real with unit0 := 1.0 } (lawGrid .real)
#guard !semiringLaws { Combine.max with unit1 := 1.0 } (lawGrid .maxPlus)
#guard !semiringLaws { Combine.real with combine := Combine.real.mul } (lawGrid .real)

/-! ## A statement's writer vote is its statement sort

`Stmt.ownAlgebra?` reads `Stmt.algebra` (annotation first), so the vote and the statement sort cannot disagree, on
the pair `checkPredicateOutput` refuses (a `max` copy into a predicate) included. A sort-neutral copy abstains
unless its destination is a predicate. -/
private def voteAxis : AxisSpec := ⟨"j", 9201⟩
private def copyInto (dst : String) (agg : AggOp) : Stmt :=
  .assign dst [.free voteAxis]
    { body := { terms := [{ factors := [.read "X" [.axis voteAxis]] }] }, nonlin := .identity, agg := agg }
private def voteEnv : DeclEnv := Std.HashMap.ofList [("P", Decl.predicate "P" [])]

#guard (copyInto "Y" .sum).isSortNeutral
#guard (copyInto "Y" .sum).ownAlgebra? voteEnv == none
#guard (copyInto "P" .sum).ownAlgebra? voteEnv == some SortAlgebra.bool
#guard (copyInto "P" .max).ownAlgebra? voteEnv == some SortAlgebra.maxPlus
#guard ["P", "Y"].all fun d => [AggOp.sum, .max, .min].all fun a =>
  match (copyInto d a).ownAlgebra? voteEnv with
  | some x => x == (copyInto d a).algebra voteEnv
  | none => (copyInto d a).isSortNeutral && !(voteEnv.declAlgebra d).isPredicate

end LeanNCD.Laws.ContractionOwner
