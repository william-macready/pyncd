import LeanNCD.Eval.Entry
import LeanNCD.DSL.Compile
import LeanNCD.Eval.Plan.Adapter32
import EvalPlanCodegen

/-!
# The explicit empty base case `H[j, 0] := ∅`: same verdict and value as the sort's own identity base

`∅` is a scan BASE statement with no term at all (`terms = []`): "this state starts empty", i.e. at the
`0_K` of the state's sort (real `0`, max-plus `-inf`, min-plus `+inf`, Boolean `false`). It is the empty
sum, which `Stmt.isSortNeutral` treats as neutral: it casts no vote, so the state's sort is decided by
the OTHER writers (`writerVotes`), exactly as for any neutral base. Were the empty sum non-neutral, its
default `sum` annotation would vote REAL and flip a max-plus / min-plus state to real (`H` slot 0 = `0`
instead of `-inf`), turn the certificate refusals below into acceptances (`prepareEvalPlan` accepted
`realOverMax` and `maxOverMin`) and make every tropical recurrence a `scanStateAlgebraMismatch`.

Every row spells the marker `∅` in `tlprog!` source. "Accepted" is `prepared?.isSome` (never
`refusalCause == none`, which also means COMPILE ERROR). Values come from the reference evaluator
(`evalScheduled`) and the f64 plan runner (`runPreparedDense`); both are pinned because they agree.
-/

namespace ScanEmptyBaseTest

open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan Std
open JaxBridge

def inf : Float := 1.0 / 0.0
def ninf : Float := -1.0 / 0.0
def mk (shape : List Nat) (xs : List Float) : DenseTensor := ⟨shape, xs.toArray⟩
def env (l : List (String × DenseTensor)) : HashMap String DenseTensor := HashMap.ofList l

def prepared? (p : TLProgram) (ins : HashMap String DenseTensor) : Option PreparedPlan :=
  match p.compileToScheduled.run 0 with
  | .error _ _ => none
  | .ok s _ => match InputSignature.ofDenseInputsForDecls s.decls ins with
    | .ok sig => (prepareEvalPlan s sig).toOption
    | .error _ => none

def refusalCause (p : TLProgram) (ins : HashMap String DenseTensor) : Option PlanCompileCause :=
  match p.compileToScheduled.run 0 with
  | .error _ _ => none
  | .ok s _ => match InputSignature.ofDenseInputsForDecls s.decls ins with
    | .ok sig => match prepareEvalPlan s sig with
      | .error e => some e.cause
      | .ok _ => none
    | .error _ => none

/-- The JAX emitter renders the scan node with one Iverson table. -/
def rendersIverson (p : TLProgram) (ins : HashMap String DenseTensor) : Bool :=
  match prepared? p ins with
  | none => false
  | some pp => match pp.plan.checkedNodes.toList.zipIdx.findSome? (fun (n, i) => match n with | .scan c => some (i, c) | _ => none) with
    | none => false
    | some (i, c) => match renderScanNode i c with
      | .ok r => (r.splitOn "\"iverson\"").length == 2
      | .error _ => false

def vals (e : HashMap String DenseTensor) (n : String) : Option (List Float) :=
  (e[n]?).map (·.data.toList)

/-- The reference evaluator's values of tensor `n`. -/
def refVals (p : TLProgram) (ins : HashMap String DenseTensor) (n : String) : Option (List Float) :=
  match p.compileToScheduled.run 0 with
  | .error _ _ => none
  | .ok s _ => match evalScheduled s ins with
    | .ok r => vals r.env n
    | .error _ => none

/-- The f64 plan runner's values of tensor `n` (`none` when the plan is refused). -/
def planVals (p : TLProgram) (ins : HashMap String DenseTensor) (n : String) : Option (List Float) :=
  (prepared? p ins).bind fun pp => match runPreparedDense pp ins with
    | .ok r => vals r.env n
    | .error _ => none

/-- Reference and plan runner both give `expected` for tensor `n`. -/
def valuesAre (p : TLProgram) (ins : HashMap String DenseTensor) (n : String) (expected : List Float) : Bool :=
  refVals p ins n == some expected && planVals p ins n == some expected

/-! ## The five certificate donors of `ScanIversonRefusalTest`, marker base on the history `H` -/

def xIns : HashMap String DenseTensor :=
  env [("H0", mk [1] [1]), ("D0", mk [1] [0]), ("W", mk [1, 3] [2, 3, 4])]

def realOverRealM : TLProgram := tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t), D(j, t)
  H[j, 0]    := ∅
  H[j, t +1] := W[j, t]
  D[j, 0]    := D0[j]
  D[j, t +1] := H[j, s] · [s ≤ t] }
def maxOverMaxM : TLProgram := tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t), D(j, t)
  H[j, 0]    := ∅
  H[j, t +1] := maxreduce(W[j, t])
  D[j, 0]    := D0[j]
  D[j, t +1] := maxreduce(H[j, s] · [s ≤ t]) }
/-- Explicit twin of `maxOverMaxM`: the base is the max-plus identity `-inf`, supplied as an input. -/
def maxOverMaxE : TLProgram := tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 N0(j), D0(j), W(j, t), H(j, t), D(j, t)
  H[j, 0]    := maxreduce(N0[j])
  H[j, t +1] := maxreduce(W[j, t])
  D[j, 0]    := D0[j]
  D[j, t +1] := maxreduce(H[j, s] · [s ≤ t]) }
def maxOverMinM : TLProgram := tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t), D(j, t)
  H[j, 0]    := ∅
  H[j, t +1] := minreduce(W[j, t])
  D[j, 0]    := D0[j]
  D[j, t +1] := maxreduce(H[j, s] · [s ≤ t]) }
def maxOverRealM : TLProgram := tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t), D(j, t)
  H[j, 0]    := ∅
  H[j, t +1] := W[j, t]
  D[j, 0]    := D0[j]
  D[j, t +1] := maxreduce(H[j, s] · [s ≤ t]) }
def realOverMaxM : TLProgram := tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t), D(j, t)
  H[j, 0]    := ∅
  H[j, t +1] := maxreduce(W[j, t])
  D[j, 0]    := D0[j]
  D[j, t +1] := H[j, s] · [s ≤ t] }

def xInsN : HashMap String DenseTensor :=
  env [("N0", mk [1] [ninf]), ("D0", mk [1] [0]), ("W", mk [1, 3] [2, 3, 4])]

-- Row 1: real history, real reader: accepted and rendered; the empty base is real `0`.
#guard rendersIverson realOverRealM xIns
#guard valuesAre realOverRealM xIns "H" [0, 2, 3]
-- Row 2: max-plus reader of a max-plus history: accepted; the SORT-FLIP TRAP: slot 0 is `-inf`, not `0`,
-- and the marker's values equal the explicit twin's (base `-inf`).
#guard rendersIverson maxOverMaxM xIns
#guard valuesAre maxOverMaxM xIns "H" [ninf, 2, 3]
#guard valuesAre maxOverMaxM xIns "D" [0, ninf, 2]
#guard rendersIverson maxOverMaxE xInsN
#guard refVals maxOverMaxM xIns "H" == refVals maxOverMaxE xInsN "H"
#guard refVals maxOverMaxM xIns "D" == refVals maxOverMaxE xInsN "D"
-- Row 3: max-plus reader of a REAL-written history: accepted (the empty base is the real `0`).
#guard rendersIverson maxOverRealM xIns
#guard valuesAre maxOverRealM xIns "H" [0, 2, 3]
-- Row 4: the certificate control. A real reader of a max-plus history is refused with the SAME cause as
-- the explicit base (coordinates identical); with `∅` non-neutral it was accepted.
#guard refusalCause realOverMaxM xIns == some (.scan (.stateReadNotCausal "H" "H" 1 0 0))
-- Row 5: a max-plus reader of a min-plus history has no legal spelling: the DSL's cast check refuses it.
#guard refusalCause maxOverMinM xIns == some (.sourceInvariant (.sortCastUnsupported "D" "H"))
#guard (prepared? maxOverMinM xIns).isNone && (prepared? realOverMaxM xIns).isNone

/-! ## Recurrences with no history reader: the annotation of the OTHER writer picks the sort -/

def wIns : HashMap String DenseTensor := env [("W", mk [1, 3] [2, 3, 4])]

/-- All-neutral state: the marker base and a copy recurrence. The annotation picks the sort. -/
def copyM (agg : String) : TLProgram :=
  match agg with
  | "max" => tlprog!{ iter t = 3
      tensor f64 W(j, t), H(j, t)
      H[j, 0] := ∅
      H[j, t +1] := maxreduce(W[j, t]) }
  | "min" => tlprog!{ iter t = 3
      tensor f64 W(j, t), H(j, t)
      H[j, 0] := ∅
      H[j, t +1] := minreduce(W[j, t]) }
  | _ => tlprog!{ iter t = 3
      tensor f64 W(j, t), H(j, t)
      H[j, 0] := ∅
      H[j, t +1] := W[j, t] }
/-- Non-neutral recurrence `H[t+1] = ⊕ (H[t] + W[t])`: the base used to be a REAL voter against it. -/
def recM (agg : String) : TLProgram :=
  match agg with
  | "max" => tlprog!{ iter t = 3
      tensor f64 W(j, t), H(j, t)
      H[j, 0] := ∅
      H[j, t +1] := maxreduce(W[j, t] · H[j, t] + W[j, t]) }
  | "min" => tlprog!{ iter t = 3
      tensor f64 W(j, t), H(j, t)
      H[j, 0] := ∅
      H[j, t +1] := minreduce(W[j, t] · H[j, t] + W[j, t]) }
  | _ => tlprog!{ iter t = 3
      tensor f64 W(j, t), H(j, t)
      H[j, 0] := ∅
      H[j, t +1] := W[j, t] · H[j, t] + W[j, t] }

-- Row 6: all-neutral copy recurrence.
#guard valuesAre (copyM "max") wIns "H" [ninf, 2, 3]
#guard valuesAre (copyM "min") wIns "H" [inf, 2, 3]
-- Row 7: non-neutral recurrence (before the sort-neutral arm: `scanStateAlgebraMismatch "H"`).
#guard valuesAre (recM "max") wIns "H" [ninf, 2, 5]
#guard valuesAre (recM "min") wIns "H" [inf, 2, 3]
#guard valuesAre (recM "sum") wIns "H" [0, 2, 9]

/-! ## A min-plus history read by a min-plus reader, a Boolean state, a coupled scan, one step, an output base -/

def minOverMinM : TLProgram := tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 D0(j), W(j, t), H(j, t), D(j, t)
  H[j, 0]    := ∅
  H[j, t +1] := minreduce(W[j, t])
  D[j, 0]    := D0[j]
  D[j, t +1] := minreduce(H[j, s] · [s ≤ t]) }
def minIns : HashMap String DenseTensor := env [("D0", mk [1] [0]), ("W", mk [1, 3] [2, 3, 4])]

-- Row 8: accepted, `H` starts at `+inf`. (The JAX renderer takes it too: Row 17 pins the render.)
#guard (prepared? minOverMinM minIns).isSome
#guard valuesAre minOverMinM minIns "H" [inf, 2, 3]
#guard valuesAre minOverMinM minIns "D" [0, inf, 2]

/-- Boolean state seeded by `[i = j]`, with the marker base (`false`). -/
def boolSeedM : TLProgram := tlprog!{ iter h = 3
  axis i : ℕ = 3, j : ℕ = 3, k : ℕ = 3
  predicate Edge(i, j), Reach(i, j, h)
  tensor f64 Closed(i, j)
  Reach[i, j, 0] := ∅
  Reach[i, j, h +1] := [i = j] + Reach[i, k, h] · Edge[k, j]
  Closed[i, j] := Reach[i, j, 2] }
/-- Explicit twin: the base is the all-false predicate `Z0`. -/
def boolSeedE : TLProgram := tlprog!{ iter h = 3
  axis i : ℕ = 3, j : ℕ = 3, k : ℕ = 3
  predicate Edge(i, j), Z0(i, j), Reach(i, j, h)
  tensor f64 Closed(i, j)
  Reach[i, j, 0] := Z0[i, j]
  Reach[i, j, h +1] := [i = j] + Reach[i, k, h] · Edge[k, j]
  Closed[i, j] := Reach[i, j, 2] }
def edge3 : DenseTensor := mk [3, 3] [0, 1, 0, 0, 0, 1, 0, 0, 0]
def boolIns : HashMap String DenseTensor := env [("Edge", edge3)]
def boolInsE : HashMap String DenseTensor := env [("Edge", edge3), ("Z0", mk [3, 3] (List.replicate 9 0))]

-- Row 9: Boolean state: accepted, rendered, and the same reachability closure as the explicit false base.
#guard rendersIverson boolSeedM boolIns
#guard rendersIverson boolSeedE boolInsE
#guard (refVals boolSeedM boolIns "Closed").isSome
#guard refVals boolSeedM boolIns "Closed" == refVals boolSeedE boolInsE "Closed"
#guard planVals boolSeedM boolIns "Closed" == refVals boolSeedM boolIns "Closed"
#guard refVals boolSeedM boolIns "Reach" == refVals boolSeedE boolInsE "Reach"

/-- Coupled scan: the marker on `H` only; `G` keeps an explicit max-plus base (`-inf`). -/
def coupMaxM : TLProgram := tlprog!{ iter t = 3
  tensor f64 N0(j), W(j, t), H(j, t), G(j, t)
  H[j, 0] := ∅
  H[j, t +1] := maxreduce(H[j, t] + W[j, t])
  G[j, 0] := maxreduce(N0[j])
  G[j, t +1] := maxreduce(G[j, t] + H[j, t]) }
def coupMaxE : TLProgram := tlprog!{ iter t = 3
  tensor f64 N0(j), W(j, t), H(j, t), G(j, t)
  H[j, 0] := maxreduce(N0[j])
  H[j, t +1] := maxreduce(H[j, t] + W[j, t])
  G[j, 0] := maxreduce(N0[j])
  G[j, t +1] := maxreduce(G[j, t] + H[j, t]) }
def coupIns : HashMap String DenseTensor := env [("N0", mk [1] [ninf]), ("W", mk [1, 3] [2, 3, 4])]

-- Row 10: coupled scan: both states max-plus, equal to the all-explicit twin.
#guard valuesAre coupMaxM coupIns "H" [ninf, 2, 3]
#guard valuesAre coupMaxM coupIns "G" [ninf, ninf, 2]
#guard refVals coupMaxM coupIns "G" == refVals coupMaxE coupIns "G"

/-- One-step scan (`iter t = 1`): the state is its base alone. -/
def oneStepM : TLProgram := tlprog!{ iter t = 1
  tensor f64 W(j, t), H(j, t)
  H[j, 0] := ∅
  H[j, t +1] := maxreduce(H[j, t] + W[j, t]) }
-- Row 11.
#guard valuesAre oneStepM (env [("W", mk [1, 1] [2])]) "H" [ninf]

/-- An output state (read by nothing) with an empty max-plus base. -/
def outMaxM : TLProgram := tlprog!{ iter t = 3
  tensor f64 H0(j), W(j, t), H(j, t), Y(j, t)
  H[j, 0] := H0[j]
  H[j, t +1] := H[j, t] + W[j, t]
  Y[j, 0] := ∅
  Y[j, t +1] := maxreduce(W[j, t]) }
-- Row 12: `Y[0] = -inf` (the max-plus identity); the real state `H` beside it is unaffected.
#guard valuesAre outMaxM (env [("H0", mk [1] [1]), ("W", mk [1, 3] [2, 3, 4])]) "Y" [ninf, 2, 3]
#guard valuesAre outMaxM (env [("H0", mk [1] [1]), ("W", mk [1, 3] [2, 3, 4])]) "H" [1, 3, 6]

/-! ## The neutral rewrite: the marker's default `sum` annotation is replaced by the state's sort

`scanStateStmts` rewrites a neutral writer's annotation to the state's own aggregation. The marker is
elaborated with the default `sum`; without the rewrite a max-plus state's base would be a SUM base. -/

def baseAgg? (p : TLProgram) (adopt : Bool) : Option AggOp :=
  match p.compileToScheduled.run 0 with
  | .error _ _ => none
  | .ok s _ => s.stmts.findSome? fun sc => match sc with
    | .scan _ _ b r _ =>
        let b' := if adopt then (scanStateStmts s.env b r).1 else b
        b'.findSome? fun st => match st with
          | .assign _ _ rhs => some rhs.agg
          | _ => none
    | _ => none

-- Row 13: a max-plus state's marker base is annotated `sum` as written and `max` after the rewrite; the
-- real state's stays `sum`.
#guard baseAgg? (copyM "max") false == some .sum && baseAgg? (copyM "max") true == some .max
#guard baseAgg? (copyM "min") true == some .min
#guard baseAgg? (copyM "sum") true == some .sum

/-! ## The reverse trap: the marker cannot pick a tropical sort by itself

`∅` abstains from the sort vote, so with a plain-`sum` copy recurrence NOTHING votes tropical and the
state is REAL (slot 0 = `0`). Writing the max-plus identity as an explicit base (`maxreduce(N0[j])`)
makes the same recurrence max-plus (slot 0 = `-inf`). The tropical annotation has to sit on the
recurrence, as `copyM "max"` / `dp_empty` do. -/

def copyTropE : TLProgram := tlprog!{ iter t = 3
  tensor f64 N0(j), W(j, t), H(j, t)
  H[j, 0] := maxreduce(N0[j])
  H[j, t +1] := W[j, t] }
def copyTropIns : HashMap String DenseTensor := env [("N0", mk [1] [ninf]), ("W", mk [1, 3] [2, 3, 4])]

-- Row 14: same recurrence, different base: real `0` against the explicit tropical identity.
#guard valuesAre (copyM "sum") wIns "H" [0, 2, 3]
#guard valuesAre copyTropE copyTropIns "H" [ninf, 2, 3]
#guard refVals (copyM "sum") wIns "H" != refVals copyTropE copyTropIns "H"

/-! ## A conflict among NON-neutral voters survives the marker

The marker abstains, but a `minreduce` base and a `maxreduce` recurrence still disagree: the state is
refused with the same cause as the program without the marker (`prepareEvalPlan`; `compileToScheduled`
succeeds for both). -/

def conflictM : TLProgram := tlprog!{ iter t = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t)
  H[j, 0] := ∅
  H[j, 0] := minreduce(H0[j] + D0[j])
  H[j, t +1] := maxreduce(H[j, t] + W[j, t]) }
def conflictCtl : TLProgram := tlprog!{ iter t = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t)
  H[j, 0] := minreduce(H0[j] + D0[j])
  H[j, t +1] := maxreduce(H[j, t] + W[j, t]) }
def conflictIns : HashMap String DenseTensor :=
  env [("H0", mk [1] [1]), ("D0", mk [1] [0]), ("W", mk [1, 3] [2, 3, 4])]

-- Row 15: both refused, same cause; the marker alone (no min base) is accepted, so the refusal is the conflict.
#guard refusalCause conflictM conflictIns == some (.sourceInvariant (.scanStateAlgebraMismatch "H"))
#guard refusalCause conflictCtl conflictIns == some (.sourceInvariant (.scanStateAlgebraMismatch "H"))
#guard (prepared? (copyM "max") wIns).isSome

/-! ## The categorical lowering (`TLProgram.compile`, what `tl!{ … }` runs)

`compile = compileToScheduled >>= route`; the routed term (`ThreadedComposed`) cannot be evaluated, it
collapses scan bodies, so only its shape is pinned. A marker scan routes like its explicit twin minus the
base input: the base reads nothing, so the scan step has exactly one external wire fewer (no phantom
initial-state wire and no compile error). The routed op is the same `scanAffine` whatever the state's
sort (the term carries neither the sort nor the initial value of a scan, with or without the marker). -/

def routed? (p : TLProgram) : Option ThreadedComposed :=
  match p.compile.run 0 with
  | .ok tc _ => some tc
  | .error _ _ => none

def copyMaxE : TLProgram := tlprog!{ iter t = 3
  tensor f64 N0(j), W(j, t), H(j, t)
  H[j, 0] := maxreduce(N0[j])
  H[j, t +1] := maxreduce(W[j, t]) }

/-- Both programs route, with the same number of steps and operators, and the marker one has one external
    input fewer than its explicit twin. -/
def routesMinusBase (marker twin : TLProgram) : Bool :=
  match routed? marker, routed? twin with
  | some m, some e => m.steps.length == e.steps.length && m.steps.map (·.op) == e.steps.map (·.op)
      && m.nExternal + 1 == e.nExternal
  | _, _ => false

-- Row 16: a max-plus state read through a scan, the real-reader pair `maxOverMax`, and the Boolean state.
#guard routesMinusBase (copyM "max") copyMaxE
#guard routesMinusBase maxOverMaxM maxOverMaxE
#guard routesMinusBase boolSeedM boolSeedE
#guard (routed? (copyM "max")).map (·.nExternal) == some 1 && (routed? copyMaxE).map (·.nExternal) == some 2

/-! ## The min-plus history on the JAX renderer (Row 8's program)

The gate admits `.posInf` states and min-plus statements, so the `∅` min-plus program of Row 8 renders: one
Iverson table, the min-plus node keys, and a `pos_inf` marker on `H` (the identity of the state's sort, as
the Lean backends evaluate it: Row 8's `[inf, 2, 3]`). Without the marker the renderer would start the
state at `0`, silently. -/

def renderedScan? (p : TLProgram) (ins : HashMap String DenseTensor) : Option String :=
  (prepared? p ins).bind fun pp =>
    (pp.plan.checkedNodes.toList.zipIdx.findSome? fun (n, i) => match n with | .scan c => some (i, c) | _ => none).bind
      fun (i, c) => (renderScanNode i c).toOption

-- Row 17.
#guard rendersIverson minOverMinM minIns
#guard (renderedScan? minOverMinM minIns).any fun s =>
  (s.splitOn "\"state_init\": [\"pos_inf\", \"pos_inf\"]").length == 2 &&
  (s.splitOn "\"algebra\": \"min_plus\", \"semantics\": \"ordered_min_plus_v1\"").length > 1 &&
  (s.splitOn "neg_inf").length == 1
-- The max-plus twin keeps `neg_inf` (the marker is the state's own sort, not a constant).
#guard (renderedScan? maxOverMaxM xIns).any fun s =>
  (s.splitOn "\"state_init\": [\"neg_inf\", \"neg_inf\"]").length == 2 && (s.splitOn "pos_inf").length == 1

end ScanEmptyBaseTest
