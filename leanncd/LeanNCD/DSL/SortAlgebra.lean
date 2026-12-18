import Lean   -- Lean.ToExpr

/-!
# `SortAlgebra`: the one owner of "which semiring"

Every fact that differs between the four sorts is a field of `SortAlgebra.Ops`, filled once in
`SortAlgebra.ops`. Code outside this file cannot case-split on a sort: the tag is private, the four
sorts are `@[irreducible]` constants (not constructors, so a `match` cannot see through them), and
the constructor is private (so `{ s with … }` and `⟨…⟩` are refused). Adding a sort means adding a
tag and one `ops` arm; adding a per-sort fact means adding an `Ops` field, which fails to compile
until every sort supplies it (no field has a default).

Proofs about the constants are stated here, where they unfold; elsewhere use evaluation (`#guard`).
-/
namespace LeanNCD

-- Reduction operation for contraction (sum is standard; max/min are tropical).
inductive AggOp | sum | max | min
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- The additive identity `0_K` of a sort, as a neutral tag (the plan layer maps it to its
    `StateInit`; this file stays below the plan layer). -/
inductive ZeroKind | zero | negInf | posInf
  deriving DecidableEq, Repr, Inhabited

/-- A binary scalar operation of a contraction, as a layer-neutral tag (each layer maps it once to its
    own representation: the plan's `ScalarBinOp`, the reference's `Float` function). -/
inductive ContractOp | add | mul | min | max
  deriving DecidableEq, BEq, Repr, Inhabited

/-- The identity of the FACTOR product (`1_K`): `one` for real and Boolean (`true`), `zero` for the
    tropical sorts (their ⊗ is `+`). -/
inductive FactorId | zero | one
  deriving DecidableEq, BEq, Repr, Inhabited

/-- A sort's contraction: ⊗ is `factorOp` with identity `factorId`; ⊕ is `reduceOp` with identity
    `reduceId` (`0_K`, also the initial value of a scan state of the sort). -/
structure Contraction where
  factorOp : ContractOp
  factorId : FactorId
  reduceOp : ContractOp
  reduceId : ZeroKind
  deriving DecidableEq, BEq, Repr

/-- Which destination dtypes run a sort: the numeric carriers (`f64`/`f32`) or the predicate tag. -/
inductive DestClass | numeric | predicate
  deriving DecidableEq, BEq, Repr, Inhabited

private inductive SortTag | real | bool | maxPlus | minPlus
  deriving DecidableEq, Repr

/-- The semiring a statement (or tensor) computes in — its SORT. There is no
    declaration syntax: a destination declared `predicate` is `bool`; otherwise the statement's
    `agg` annotation chooses (`sum` = `real`, `max` = `maxPlus`, `min` = `minPlus`). -/
structure SortAlgebra where
  private mk ::
  private tag : SortTag
  deriving DecidableEq

namespace SortAlgebra

/-- Everything that differs per sort. No defaults: a new field must be answered for every sort. -/
structure Ops where
  /-- Display name (printing only; never branch on it). -/
  display     : String
  /-- The aggregation annotation that selects the sort's contraction (`bool` has none: `sum`). -/
  stateAgg    : AggOp
  /-- ⊗ / ⊕ and their identities (`reduceId` is also the initial value of a scan state). -/
  contraction : Contraction
  /-- Which destination dtypes run this sort. -/
  destClass   : DestClass

@[irreducible] def real    : SortAlgebra := ⟨.real⟩
@[irreducible] def bool    : SortAlgebra := ⟨.bool⟩
@[irreducible] def maxPlus : SortAlgebra := ⟨.maxPlus⟩
@[irreducible] def minPlus : SortAlgebra := ⟨.minPlus⟩

/-- The ONLY elimination form of a sort. -/
def ops (s : SortAlgebra) : Ops :=
  match s.tag with
  | .real    => { display := "real",    stateAgg := .sum, destClass := .numeric
                  contraction := ⟨.mul, .one,  .add, .zero⟩ }
  | .bool    => { display := "bool",    stateAgg := .sum, destClass := .predicate
                  contraction := ⟨.min, .one,  .max, .zero⟩ }
  | .maxPlus => { display := "maxPlus", stateAgg := .max, destClass := .numeric
                  contraction := ⟨.add, .zero, .max, .negInf⟩ }
  | .minPlus => { display := "minPlus", stateAgg := .min, destClass := .numeric
                  contraction := ⟨.add, .zero, .min, .posInf⟩ }

/-- Every sort, for law checks and exhaustive tests. -/
def all : List SortAlgebra := [real, bool, maxPlus, minPlus]

instance : BEq SortAlgebra := ⟨fun a b => decide (a = b)⟩
instance : Repr SortAlgebra := ⟨fun s _ => s.ops.display⟩
instance : Inhabited SortAlgebra := ⟨real⟩

/-- Whether a sort is one of the two tropical semirings: ⊗ is `+` and ⊕ is an ordered `min`/`max`. Derived
    from the contraction, so it cannot disagree with it. -/
def isTropical (s : SortAlgebra) : Bool :=
  let c := s.ops.contraction
  c.factorOp == .add && (c.reduceOp == .max || c.reduceOp == .min)

/-- Whether a sort runs on a `predicate` destination (a Boolean tensor). Derived from `destClass`. -/
def isPredicate (s : SortAlgebra) : Bool := s.ops.destClass == .predicate

/-- The aggregation annotation that selects a sort's contraction: the inverse of `AggOp.algebra` on
    the three annotation-selected sorts. -/
abbrev stateAgg (s : SortAlgebra) : AggOp := s.ops.stateAgg

end SortAlgebra

/-- The sort an aggregation annotation selects for a non-predicate destination. -/
def AggOp.algebra : AggOp → SortAlgebra
  | .sum => .real | .max => .maxPlus | .min => .minPlus

/-- The sort of a statement. THE one priority: a `max`/`min` annotation selects its tropical sort, even into
    a destination declared `predicate` (the reference evaluator pins that a tropical statement into a
    predicate-named destination is NOT a Boolean one); only under `sum` does a `predicate` destination
    select `bool`. The reference's `combineFor`/`boolReadCast`, `Stmt.algebra` and the plan's `algebraForDest`
    and `tropical` flag all read it here. (A program that checks never has a predicate destination with a
    non-`sum` annotation, `checkPredicateOutput`, so the order matters only for an unchecked one.) -/
def SortAlgebra.select (isPredicate : Bool) (agg : AggOp) : SortAlgebra :=
  if agg == .sum && isPredicate then .bool else agg.algebra

end LeanNCD
