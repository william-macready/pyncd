import LeanNCD.Eval.Plan.Compile
import LeanNCD.Eval.Plan.Adapter
import LeanNCD.Eval.Eval
import LeanNCD.DSL.Compile
import Eval.ExplicitF64

/-!
# Wave F F4 Task 3: source scan admission and residualization tests

`ScanTest.lean` builds `RawScanPlan`s by hand and asks `checkScanPlan`/`runDenseScan` about them.
This file goes the other way: it feeds `prepareEvalPlan` real `ScheduledProgram`s containing
`ScanStmt.scan` nodes and asserts the STRUCTURE of what the compiler residualized — outer tensor
signatures, persistent-state order, `advancingDims`, captures, block inputs/outputs, write maps, and
the affine coefficients and biases inside them. Execution-only assertions would not discriminate
between a correct residualization and several wrong ones that happen to agree numerically on one
input, so the acceptance fixtures assert whole `RawScanPlan` values or named sub-fields, not just
`.isOk`.

Four parts:

1. **Acceptance** — the twelve admitted source shapes, each asserted structurally.
2. **Typed rejection** — every `ScanCompileError` constructor plus the two `CapabilityError` ones
   F4 owns, each pinned to its exact value (not merely "fails").
3. **Precedence** — a program that violates two phases at once reports the EARLIER phase.
4. **Checker agreement** — every acceptance fixture's compiled scan is additionally re-run through
   `checkScanPlan` against the compiled outer signature table, so "the compiler accepted it" and
   "F3's checker accepts what the compiler produced" are two separate, both-asserted facts.
-/

namespace LeanNCD.Eval.Plan.ScanCompileTest
open LeanNCD LeanNCD.Eval.Plan LeanNCD.Eval.ExplicitF64
open Std

/-! ## Part 0: shared helpers -/

/-- `sched` with every UNDECLARED tensor name declared `tensor f64` (`explicitF64Decls` over the
    schedule's source statements, scan bodies included, so the scan state names `X`/`S` are
    declared too). The fixtures below pair names with the binary64 `Float` carrier
    (`InputSignature.ofDenseInputs`, `runPreparedDense`); since the f32 default flip an undeclared
    name is binary32, so a fixture that is not about the default states binary64 explicitly. A
    declared name (plain `tensor`, `f32`, `predicate`) is left exactly as written. Same helper as
    `CompileTest.explicitF64Sched`. -/
def explicitF64Sched (sched : ScheduledProgram) : ScheduledProgram :=
  { sched with decls := explicitF64Decls sched.decls (sched.stmts.flatMap ScanStmt.sourceStmts) }

def causeOf : Except PlanCompileFailure PreparedPlan → Option PlanCompileCause
  | .ok _ => none | .error e => some e.cause

/-- The `i`-th outer step as a scan, or `none` if it is an assignment / absent. -/
def scanAt (p : PreparedPlan) (i : Nat) : Option RawScanPlan :=
  match p.plan.raw.steps[i]? with | some (.scan s) => some s | _ => none

def assignAt (p : PreparedPlan) (i : Nat) : Option AssignPlan :=
  match p.plan.raw.steps[i]? with | some (.assign a) => some a | _ => none

def prepared (sched : ScheduledProgram) (inputs : HashMap String DenseTensor) :
    Option PreparedPlan :=
  (prepareEvalPlan (explicitF64Sched sched) (InputSignature.ofDenseInputs inputs)).toOption

/-- Assert that a fixture compiles, and hand its `PreparedPlan` to `k`. Reports the real compile
    cause on failure rather than a bare `none`, which is what makes an unexpected rejection
    diagnosable instead of merely red. -/
def withPrepared (name : String) (sched : ScheduledProgram) (inputs : HashMap String DenseTensor)
    (k : PreparedPlan → Except String Unit) : Except String Unit :=
  match prepareEvalPlan (explicitF64Sched sched) (InputSignature.ofDenseInputs inputs) with
  | .error e => .error s!"{name}: expected acceptance, got {PlanCompileCause.render e.cause}"
  | .ok p => k p

def expectEq [BEq α] [Repr α] (what : String) (actual expected : α) : Except String Unit :=
  if actual == expected then .ok () else
    .error s!"{what}: got {repr actual}, expected {repr expected}"

/-- Re-run one accepted fixture's compiled scan through F3's own checker, against the compiled outer
    signature table. `prepareEvalPlan` already routes every scan through `checkPlan` → `checkScanPlan`
    (a rejection there surfaces as `invalidPlan`), so this is a redundancy on purpose: it pins WHICH
    step was checked and turns a future regression that stops emitting scan steps at all — every
    `scanAt` returning `none`, every acceptance fixture still "passing" — into a failure. -/
def checkerAgrees (name : String) (p : PreparedPlan) (i : Nat) : Except String Unit :=
  match scanAt p i with
  | none => .error s!"{name}: step {i} is not a scan step"
  | some raw =>
      match checkScanPlan p.plan.raw.tensorSigs raw with
      | .ok _ => .ok ()
      | .error e => .error s!"{name}: checkScanPlan rejected the compiled scan: {repr e}"

/-! ## Part 1: acceptance fixtures

### A. One-axis self recurrence, asserted as a whole `RawScanPlan`

`iter l = 3`; `S[l@0] := S0`, `S[l+1] := S[l] + X[l]`. Deliberately the SAME recurrence
`ScanTest.lean`'s hand-built `linearScan` encodes, so the compiler's output can be read against a
raw fixture that F3 already verified independently — including the outer signature table
(`[S0 : scalar, X : [3], S : [3]]`) and `stateS.destSlot = 2`. -/

def axL : AxisSpec := ⟨"l", 1, .nat⟩

def selfRecurSched : ScheduledProgram :=
  { decls := [.iter axL 3]
  , stmts := [.scan "S" [axL]
      [ .assign "S" [.iterAt axL 0]
          { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity } ]
      [ .assign "S" [.iterNext axL]
          { body := { terms := [ { factors := [.read "S" [.axis axL]] }
                               , { factors := [.read "X" [.axis axL]] } ] }
          , nonlin := .identity } ]
      false ]
  , env := {}, extNames := insert "S0" (insert "X" (∅ : Finset String))
  , explicitSizes := (({} : HashMap UID Nat).insert axL.uid 3) }

def selfRecurInputs : HashMap String DenseTensor :=
  (({} : HashMap String DenseTensor).insert "S0" ⟨[], #[5.0]⟩).insert "X" ⟨[3], #[1.0, 2.0, 3.0]⟩

/-- The complete expected residualization. Every field is hand-derived from the source above:
    * `states`: one state `S`, outer slot `2` (after the two externals), advancing dimension `0`.
    * base block: `S0` captured into local input `0`; the single base assignment writes local slot
      `1` with a scalar output and one factor whose affine map is `0 × 0` (a scalar read).
    * `baseWrites`: `S[0]` — one coefficient row of width `0` (no free output positions) and bias
      `0`, i.e. `classifyWriteRow`'s `.pinned 0`.
    * step block: context `#[2]` (`historyExtents - 1`); `S` captured as state `0` into local input
      `0`, `X` as external outer slot `1` into local input `1` — capture order is first-seen READ
      order, and `S[l]` is read before `X[l]`.
    * `stepWrites`: `S[l+1]` — a single `1` at CONTEXT position `0` with bias `1`, the canonical
      advancing row the compiler must construct itself. -/
def selfRecurExpected : RawScanPlan :=
  { states := #[{ destSlot := 2, advancingDims := #[0], materialization := .completeHistory }]
  , baseBlock :=
      { contextShape := #[]
      , tensorSigs := #[{ shape := #[], dtype := .f64 }, { shape := #[], dtype := .f64 }]
      , inputs := #[0]
      , steps := #[
          .assign
            { contextShape := #[], destinationSlot := 1, outputShape := #[]
            , terms := #[{ iterationShape := #[], contextPos := #[], outputPos := #[]
                         , reductionPos := #[]
                         , factors := #[.read { sourceSlot := 0, map := { coeffs := #[], «bias» := #[] }, sourceShape := #[], oobPolicy := .zeroPad }] }]
            , algebra := admittedAlgebra }]
      , outputs := #[1] }
  , baseCaptures := #[{ inputSlot := 0, source := .external 0 }]
  , baseWrites := #[{ outputSlot := 1, stateIndex := 0
                    , map := { coeffs := #[#[]], «bias» := #[0] } }]
  , stepBlock :=
      { contextShape := #[2]
      , tensorSigs := #[{ shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 }
                       , { shape := #[], dtype := .f64 }]
      , inputs := #[0, 1]
      , steps := #[
          .assign
            { contextShape := #[2], destinationSlot := 2, outputShape := #[]
            , terms := #[
                { iterationShape := #[2], contextPos := #[0], outputPos := #[], reductionPos := #[]
                , factors := #[.read { sourceSlot := 0, map := { coeffs := #[#[1]], «bias» := #[0] }, sourceShape := #[3], oobPolicy := .zeroPad }] }
              , { iterationShape := #[2], contextPos := #[0], outputPos := #[], reductionPos := #[]
                , factors := #[.read { sourceSlot := 1, map := { coeffs := #[#[1]], «bias» := #[0] }, sourceShape := #[3], oobPolicy := .zeroPad }] }]
            , algebra := admittedAlgebra }]
      , outputs := #[2] }
  , stepCaptures := #[{ inputSlot := 0, source := .state 0 }
                     , { inputSlot := 1, source := .external 1 }]
  , stepWrites := #[{ outputSlot := 2, stateIndex := 0
                    , map := { coeffs := #[#[1]], «bias» := #[1] } }]
  , historyExtents := #[3]
  , iterationOrder := .axisZeroFastest
  , boundaryPolicy := .zeroThenBaseOverlay
  , snapshotPolicy := .immutablePreStep }

def selfRecurCheck : Except String Unit :=
  withPrepared "A/selfRecur" selfRecurSched selfRecurInputs (fun p => do
    expectEq "A: outer tensorSigs" p.plan.raw.tensorSigs
      #[{ shape := #[], dtype := .f64 }, { shape := #[3], dtype := .f64 }
       , { shape := #[3], dtype := .f64 }]
    expectEq "A: outer inputSlots" p.plan.raw.inputSlots #[0, 1]
    expectEq "A: step count" p.plan.raw.steps.size 1
    expectEq "A: requiredInputs" (p.bindings.requiredInputs.bindings)
      #[{ name := "S0", slot := 0 }, { name := "X", slot := 1 }]
    expectEq "A: materializedNames" p.bindings.materializedNames #[{ name := "S", slot := 2 }]
    expectEq "A: whole RawScanPlan" (scanAt p 0) (some selfRecurExpected)
    checkerAgrees "A" p 0)

run_cmd match selfRecurCheck with | .ok _ => pure () | .error m => throwError m

/-! ### B. Coupled states, different advancing-dimension positions and orders

Two advancing axes `r`, `c` (context order `[r, c]`, extents `3`/`3`) and two coupled states whose
tensor dimensions disagree with the context order in DIFFERENT ways:

* `G[r, j, c]` — `advancingDims = #[0, 2]` (an interior non-advancing dimension);
* `H[c, r]`    — `advancingDims = #[1, 0]` (the context axes PERMUTED).

This is plan §4.3's illustrative case made real: the same context axis lands at different tensor
dimensions in different states, so context order can never be reused as state-dimension order. -/

def axR : AxisSpec := ⟨"r", 11, .nat⟩
def axC : AxisSpec := ⟨"c", 12, .nat⟩
def axJ : AxisSpec := ⟨"j", 13, .nat⟩

def coupledSched : ScheduledProgram :=
  { decls := [.iter axR 3, .iter axC 3, .axis axJ (some 2)]
  , stmts := [.scan "G" [axR, axC]
      [ .assign "G" [.iterAt axR 0, .free axJ, .iterAt axC 0]
          { body := { terms := [{ factors := [.read "G0" [.axis axJ]] }] }, nonlin := .identity }
      , .assign "H" [.iterAt axC 0, .iterAt axR 0]
          { body := { terms := [{ factors := [.read "H0" []] }] }, nonlin := .identity } ]
      [ .assign "G" [.iterNext axR, .free axJ, .iterNext axC]
          { body := { terms := [{ factors :=
              [.read "G" [.axis axR, .axis axJ, .axis axC], .read "W" [.axis axJ]] }] }
          , nonlin := .identity }
      , .assign "H" [.iterNext axC, .iterNext axR]
          { body := { terms := [ { factors := [.read "H" [.axis axC, .axis axR]] }
                               , { factors := [.read "G" [.axis axR, .axis axJ, .axis axC]] } ] }
          , nonlin := .identity } ]
      false ]
  , env := {}
  , extNames := insert "G0" (insert "H0" (insert "W" (∅ : Finset String)))
  , explicitSizes :=
      ((({} : HashMap UID Nat).insert axR.uid 3).insert axC.uid 3).insert axJ.uid 2 }

def coupledInputs : HashMap String DenseTensor :=
  ((({} : HashMap String DenseTensor).insert "G0" ⟨[2], #[1.0, 2.0]⟩).insert
    "H0" ⟨[], #[7.0]⟩).insert "W" ⟨[2], #[1.0, 1.0]⟩

def coupledCheck : Except String Unit :=
  withPrepared "B/coupled" coupledSched coupledInputs (fun p => do
    match scanAt p 0 with
    | none => .error "B: step 0 is not a scan"
    | some s => do
        -- persistent-state order is BASE-DESTINATION order (`G`, then `H`), not name order and not
        -- `ScanStmt.outputs` order.
        expectEq "B: materializedNames" p.bindings.materializedNames
          #[{ name := "G", slot := 3 }, { name := "H", slot := 4 }]
        expectEq "B: outer tensorSigs" p.plan.raw.tensorSigs
          #[{ shape := #[2], dtype := .f64 }        -- G0
          , { shape := #[], dtype := .f64 }         -- H0
          , { shape := #[2], dtype := .f64 }        -- W
          , { shape := #[3, 2, 3], dtype := .f64 }  -- G
          , { shape := #[3, 3], dtype := .f64 }]    -- H
        expectEq "B: state dest slots" (s.states.map (·.destSlot)) #[3, 4]
        -- the whole point: same context order, different dimension mappings, one of them permuted.
        expectEq "B: advancingDims" (s.states.map (·.advancingDims)) #[#[0, 2], #[1, 0]]
        expectEq "B: historyExtents" s.historyExtents #[3, 3]
        expectEq "B: step contextShape" s.stepBlock.contextShape #[2, 2]
        -- H's step write: `H[c+1, r+1]`, i.e. dimension 0 is driven by context position 1 (`c`) and
        -- dimension 1 by context position 0 (`r`) — each a single `1` at its OWN context column
        -- with bias 1, and the permutation visible directly in the coefficient rows.
        expectEq "B: H step write" (s.stepWrites.getD 1 default).map
          { coeffs := #[#[0, 1], #[1, 0]], «bias» := #[1, 1] }
        -- G's step write: `G[r+1, j, c+1]` — dimensions 0 and 2 are advancing rows at context
        -- columns 0 and 1 respectively (bias 1 each), while the interior free `j` row passes output
        -- position 0 through at column `numAxes + 0 = 2` with bias 0.
        expectEq "B: G step write" (s.stepWrites.getD 0 default).map
          { coeffs := #[#[1, 0, 0], #[0, 0, 1], #[0, 1, 0]], «bias» := #[1, 0, 1] }
        -- base writes: `G[0, j, 0]` (two pinned rows, one free) and `H[0, 0]` (fully pinned).
        expectEq "B: G base write" (s.baseWrites.getD 0 default).map
          { coeffs := #[#[0], #[1], #[0]], «bias» := #[0, 0, 0] }
        expectEq "B: H base write" (s.baseWrites.getD 1 default).map
          { coeffs := #[#[], #[]], «bias» := #[0, 0] }
        -- step captures: first-seen read order over the recurrence list is `G`, `W`, `H`.
        expectEq "B: step captures" s.stepCaptures
          #[{ inputSlot := 0, source := .state 0 }
          , { inputSlot := 1, source := .external 2 }
          , { inputSlot := 2, source := .state 1 }]
        expectEq "B: step block inputs" s.stepBlock.inputs #[0, 1, 2]
        expectEq "B: step block outputs" s.stepBlock.outputs #[3, 4]
        expectEq "B: base captures" s.baseCaptures
          #[{ inputSlot := 0, source := .external 0 }, { inputSlot := 1, source := .external 1 }]
        expectEq "B: base block outputs" s.baseBlock.outputs #[2, 3]
        checkerAgrees "B" p 0)

run_cmd match coupledCheck with | .ok _ => pure () | .error m => throwError m

/-! ### C. Scratch produced and consumed before a state result

`T` is written by the recurrence list but has no base statement, so it is block-local scratch: it
gets an ordinary block slot, is readable only by LATER statements, and never becomes an outer slot
or a materialized name. The state result `S` reads it. -/

def axM : AxisSpec := ⟨"m", 21, .nat⟩

def scratchSched : ScheduledProgram :=
  { decls := [.iter axM 3]
  , stmts := [.scan "S" [axM]
      [ .assign "S" [.iterAt axM 0]
          { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity } ]
      [ .assign "T"
          [] { body := { terms := [{ factors := [.read "S" [.axis axM], .read "K" [.axis axM]] }] }
             , nonlin := .identity }
      , .assign "S" [.iterNext axM]
          { body := { terms := [{ factors := [.read "T" []] }] }, nonlin := .identity } ]
      false ]
  , env := {}, extNames := insert "S0" (insert "K" (∅ : Finset String))
  , explicitSizes := (({} : HashMap UID Nat).insert axM.uid 3) }

def scratchInputs : HashMap String DenseTensor :=
  (({} : HashMap String DenseTensor).insert "S0" ⟨[], #[1.0]⟩).insert "K" ⟨[3], #[2.0, 3.0, 4.0]⟩

def scratchCheck : Except String Unit :=
  withPrepared "C/scratch" scratchSched scratchInputs (fun p => do
    match scanAt p 0 with
    | none => .error "C: step 0 is not a scan"
    | some s => do
        -- scratch privacy: `T` is neither an outer signature nor a materialized name.
        expectEq "C: outer tensorSigs" p.plan.raw.tensorSigs
          #[{ shape := #[], dtype := .f64 }, { shape := #[3], dtype := .f64 }
           , { shape := #[3], dtype := .f64 }]
        expectEq "C: materializedNames" p.bindings.materializedNames #[{ name := "S", slot := 2 }]
        -- block slots: 0 = state capture `S`, 1 = external capture `K`, 2 = `T`, 3 = `S`'s result.
        expectEq "C: step captures" s.stepCaptures
          #[{ inputSlot := 0, source := .state 0 }, { inputSlot := 1, source := .external 1 }]
        expectEq "C: step assignment dests"
          (s.stepBlock.steps.filterMap BlockStep.assign? |>.map (·.destinationSlot))
          #[2, 3]
        -- only the state result is a block OUTPUT; `T` is produced but never leaves the block.
        expectEq "C: step block outputs" s.stepBlock.outputs #[3]
        -- and the result assignment reads `T` at its own local slot, not at a capture.
        expectEq "C: result reads scratch slot"
          (((s.stepBlock.steps.getD 1 default).assign?.getD default).terms.getD 0 default).factors
          #[.read { sourceSlot := 2, map := { coeffs := #[], «bias» := #[] }, sourceShape := #[], oobPolicy := .zeroPad }]
        checkerAgrees "C" p 0)

run_cmd match scratchCheck with | .ok _ => pure () | .error m => throwError m

/-- Task 4.4, fixture 3: `scratchSched` with its block-local scratch `T` declared a predicate while
    the persistent state `S` stays real — the paired negative case to fixture 1/2's Boolean STATE:
    a Boolean SCRATCH must ALSO derive its local block signature dtype from the declaration, not the
    former hardcoded `.f64` (`compileScan`'s step-assignment site, Task 4.4). `S`'s later recurrence
    assignment reads `T` unchanged (`S[m+1] := T[]`) — an `f64` destination reading a `bool` source
    is admitted (plan §1.2.2), so this does not additionally require `S` to become Boolean. -/
def scratchPredicateSched : ScheduledProgram :=
  { decls := [.iter axM 3, .predicate "T" []]
  , stmts := [.scan "S" [axM]
      [ .assign "S" [.iterAt axM 0]
          { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity } ]
      [ .assign "T"
          [] { body := { terms := [{ factors := [.read "S" [.axis axM], .read "K" [.axis axM]] }] }
             , nonlin := .identity }
      , .assign "S" [.iterNext axM]
          { body := { terms := [{ factors := [.read "T" []] }] }, nonlin := .identity } ]
      false ]
  , env := {}, extNames := insert "S0" (insert "K" (∅ : Finset String))
  , explicitSizes := (({} : HashMap UID Nat).insert axM.uid 3) }

def scratchPredicateInputs : HashMap String DenseTensor := scratchInputs

def scratchPredicateCheck : Except String Unit :=
  withPrepared "T4.4/scratchPredicate" scratchPredicateSched scratchPredicateInputs (fun p => do
    match scanAt p 0 with
    | none => .error "T4.4/scratchPredicate: step 0 is not a scan"
    | some s => do
        -- `S` (the persistent state) is unaffected: still `f64`, same outer table as `scratchSched`.
        expectEq "T4.4/scratchPredicate: outer tensorSigs" p.plan.raw.tensorSigs
          #[{ shape := #[], dtype := .f64 }, { shape := #[3], dtype := .f64 }
           , { shape := #[3], dtype := .f64 }]
        -- block slot 2 is `T`'s own (block-local, never published) result — now `bool`.
        expectEq "T4.4/scratchPredicate: scratch signature"
          (s.stepBlock.tensorSigs.getD 2 { shape := #[], dtype := .f64 }) { shape := #[], dtype := .bool }
        checkerAgrees "T4.4/scratchPredicate" p 0)

run_cmd match scratchPredicateCheck with | .ok _ => pure () | .error m => throwError m

/-! ### f32 Task 1, fixture 14: scan SCRATCH participates in the schedule-wide storage derivation

`scratchSched`'s `T` is written by the recurrence list and has no base statement, so it is present
in `ScanStmt.writes` but ABSENT from `ScanStmt.outputs`. Declaring it `f32` while the published
state `S` stays `f64` is therefore a mixed-precision schedule that only a `writes`-based used-name
scan can see; an `outputs`-based one would accept it and compile an f64 plan for an f32 tensor.

The control below is the other half: an f32 declaration that is neither external nor written does
not participate at all, so the otherwise-f64 program stays accepted. -/

def scratchF32Sched : ScheduledProgram :=
  { scratchSched with
    decls := [.iter axM 3, .typedTensor .f64 "S" [axM], .typedTensor .f32 "T" []] }

#guard causeOf (prepareEvalPlan (explicitF64Sched scratchF32Sched) (InputSignature.ofDenseInputs scratchInputs)) ==
  some (.capability (.unsupportedDtype "T: mixed f32/f64 storage in one schedule"))

/-- Control: `Unused` is f32 but appears in no read and no write, so it constrains nothing. -/
def scratchUnusedF32Sched : ScheduledProgram :=
  { scratchSched with
    decls := [.iter axM 3, .typedTensor .f64 "S" [axM], .typedTensor .f32 "Unused" []] }

run_cmd
  match prepareEvalPlan (explicitF64Sched scratchUnusedF32Sched) (InputSignature.ofDenseInputs scratchInputs) with
  | .ok _ => pure ()
  | .error e =>
      throwError s!"fixture 14 control: an UNUSED f32 declaration changed the verdict: {PlanCompileCause.render e.cause}"

/-! ### D/E. External current-coordinate reads and contractions inside a recurrence

`S[l+1] := Σ_k S[l] · M[k, l]` contracts over `k`, which is neither context nor output, while `M`
is read at the CURRENT iteration coordinate. The term basis is `context ++ output ++ reduction`, so
`k` lands at position 1 and `M[k, l]`'s two rows are `k` then `l`. -/

def axK : AxisSpec := ⟨"k", 31, .nat⟩

def contractSched : ScheduledProgram :=
  { decls := [.iter axL 4, .axis axK (some 2)]
  , stmts := [.scan "S" [axL]
      [ .assign "S" [.iterAt axL 0]
          { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity } ]
      [ .assign "S" [.iterNext axL]
          { body := { terms := [{ factors :=
              [.read "S" [.axis axL], .read "M" [.axis axK, .axis axL]] }] }
          , nonlin := .identity } ]
      false ]
  , env := {}, extNames := insert "S0" (insert "M" (∅ : Finset String))
  , explicitSizes := ((({} : HashMap UID Nat).insert axL.uid 4).insert axK.uid 2) }

def contractInputs : HashMap String DenseTensor :=
  (({} : HashMap String DenseTensor).insert "S0" ⟨[], #[1.0]⟩).insert
    "M" ⟨[2, 4], #[1.0, 1.0, 1.0, 1.0, 2.0, 2.0, 2.0, 2.0]⟩

def contractCheck : Except String Unit :=
  withPrepared "D-E/contract" contractSched contractInputs (fun p => do
    match scanAt p 0 with
    | none => .error "D-E: step 0 is not a scan"
    | some s => do
        let t := ((s.stepBlock.steps.getD 0 default).assign?.getD default).terms.getD 0 default
        -- basis is `[l, k]`: context first, then this TERM's own contracted axis. `l` is the STEP
        -- extent (3 = 4 - 1), `k` its ordinary size.
        expectEq "D-E: iterationShape" t.iterationShape #[3, 2]
        expectEq "D-E: contextPos" t.contextPos #[0]
        expectEq "D-E: outputPos" t.outputPos #[]
        expectEq "D-E: reductionPos" t.reductionPos #[1]
        -- `S[l]`: one row (rank-1 state history), `1` on the context column.
        expectEq "D-E: state read map" (t.factors.getD 0 default).readOrDefault.map
          { coeffs := #[#[1, 0]], «bias» := #[0] }
        -- `M[k, l]`: read at the CURRENT coordinate — row 0 selects `k`, row 1 selects `l` with no
        -- bias — against `M`'s full declared shape, which is the history length, not the step count.
        expectEq "D-E: external read map" (t.factors.getD 1 default).readOrDefault.map
          { coeffs := #[#[0, 1], #[1, 0]], «bias» := #[0, 0] }
        expectEq "D-E: external read shape" (t.factors.getD 1 default).readOrDefault.sourceShape #[2, 4]
        checkerAgrees "D-E" p 0)

run_cmd match contractCheck with | .ok _ => pure () | .error m => throwError m

/-! ### F. Constant deep history with zero padding

`S[l+1] := S[l] + S[l-2]`. The look-back read has bias `-2`, which `causalAdvancingRow` admits
(non-positive bias); at `l < 2` it addresses a negative coordinate that `oobPolicy := .zeroPad`
resolves to `0`. Nothing about the deep read is special-cased in the compiler — it is the ordinary
affine lowering of `.shift l (-2)`. -/

def deepHistorySched : ScheduledProgram :=
  { decls := [.iter axL 4]
  , stmts := [.scan "S" [axL]
      [ .assign "S" [.iterAt axL 0]
          { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity } ]
      [ .assign "S" [.iterNext axL]
          { body := { terms := [ { factors := [.read "S" [.axis axL]] }
                               , { factors := [.read "S" [.shift axL (-2)]] } ] }
          , nonlin := .identity } ]
      false ]
  , env := {}, extNames := insert "S0" (∅ : Finset String)
  , explicitSizes := (({} : HashMap UID Nat).insert axL.uid 4) }

def deepHistoryInputs : HashMap String DenseTensor :=
  ({} : HashMap String DenseTensor).insert "S0" ⟨[], #[1.0]⟩

def deepHistoryCheck : Except String Unit :=
  withPrepared "F/deepHistory" deepHistorySched deepHistoryInputs (fun p => do
    match scanAt p 0 with
    | none => .error "F: step 0 is not a scan"
    | some s => do
        let a := (s.stepBlock.steps.getD 0 default).assign?.getD default
        expectEq "F: immediate read" ((a.terms.getD 0 default).factors.getD 0 default).readOrDefault.map
          { coeffs := #[#[1]], «bias» := #[0] }
        expectEq "F: look-back read" ((a.terms.getD 1 default).factors.getD 0 default).readOrDefault.map
          { coeffs := #[#[1]], «bias» := #[-2] }
        expectEq "F: zero padding" ((a.terms.getD 1 default).factors.getD 0 default).readOrDefault.oobPolicy
          .zeroPad
        -- both reads share ONE state capture; a second capture of the same state would break the
        -- immutable-pre-step snapshot into two independently-bound inputs.
        expectEq "F: single state capture" s.stepCaptures
          #[{ inputSlot := 0, source := .state 0 }]
        checkerAgrees "F" p 0)

run_cmd match deepHistoryCheck with | .ok _ => pure () | .error m => throwError m

/-! ### G. Extent one

`iter l = 1`: the base block runs, the step block runs zero times. The compiler must still emit a
well-formed step block whose context shape is `#[0]` — `stepExtents = historyExtents - 1` — with
every term's iteration shape agreeing at the context position. -/

def extentOneSched : ScheduledProgram :=
  { decls := [.iter axL 1]
  , stmts := [.scan "S" [axL]
      [ .assign "S" [.iterAt axL 0]
          { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity } ]
      [ .assign "S" [.iterNext axL]
          { body := { terms := [{ factors := [.read "S" [.axis axL]] }] }, nonlin := .identity } ]
      false ]
  , env := {}, extNames := insert "S0" (∅ : Finset String)
  , explicitSizes := (({} : HashMap UID Nat).insert axL.uid 1) }

def extentOneCheck : Except String Unit :=
  withPrepared "G/extentOne" extentOneSched deepHistoryInputs (fun p => do
    match scanAt p 0 with
    | none => .error "G: step 0 is not a scan"
    | some s => do
        expectEq "G: historyExtents" s.historyExtents #[1]
        expectEq "G: step contextShape" s.stepBlock.contextShape #[0]
        expectEq "G: state shape" (p.plan.raw.tensorSigs.getD 1 { shape := #[9], dtype := .f64 })
          { shape := #[1], dtype := .f64 }
        expectEq "G: term iterationShape"
          (((s.stepBlock.steps.getD 0 default).assign?.getD default).terms.getD 0 default).iterationShape #[0]
        checkerAgrees "G" p 0)

run_cmd match extentOneCheck with | .ok _ => pure () | .error m => throwError m

/-! ### H. Arbitrary state-axis positions

`S[j, l]` puts the advancing axis at dimension `1`, behind a free axis. `advancingDims` must follow
the LHS, not the context list's position. -/

def axisPosSched : ScheduledProgram :=
  { decls := [.iter axL 3, .axis axJ (some 2)]
  , stmts := [.scan "S" [axL]
      [ .assign "S" [.free axJ, .iterAt axL 0]
          { body := { terms := [{ factors := [.read "S0" [.axis axJ]] }] }, nonlin := .identity } ]
      [ .assign "S" [.free axJ, .iterNext axL]
          { body := { terms := [{ factors := [.read "S" [.axis axJ, .axis axL]] }] }
          , nonlin := .identity } ]
      false ]
  , env := {}, extNames := insert "S0" (∅ : Finset String)
  , explicitSizes := ((({} : HashMap UID Nat).insert axL.uid 3).insert axJ.uid 2) }

def axisPosInputs : HashMap String DenseTensor :=
  ({} : HashMap String DenseTensor).insert "S0" ⟨[2], #[1.0, 2.0]⟩

def axisPosCheck : Except String Unit :=
  withPrepared "H/axisPos" axisPosSched axisPosInputs (fun p => do
    match scanAt p 0 with
    | none => .error "H: step 0 is not a scan"
    | some s => do
        expectEq "H: advancingDims" (s.states.map (·.advancingDims)) #[#[1]]
        expectEq "H: state shape" (p.plan.raw.tensorSigs.getD 1 { shape := #[9], dtype := .f64 })
          { shape := #[2, 3], dtype := .f64 }
        -- base write `S[j, 0]`: row 0 passes free output position 0 through, row 1 is pinned to 0.
        expectEq "H: base write" (s.baseWrites.getD 0 default).map
          { coeffs := #[#[1], #[0]], «bias» := #[0, 0] }
        -- step write `S[j, l+1]`: row 0 is the free pass-through at column `numAxes + 0 = 1`,
        -- row 1 is the advancing row at context column 0 with bias 1.
        expectEq "H: step write" (s.stepWrites.getD 0 default).map
          { coeffs := #[#[0, 1], #[1, 0]], «bias» := #[0, 1] }
        -- causality is checked at the state's OWN advancing dimension (1), not at dimension 0.
        expectEq "H: state read map"
          ((((s.stepBlock.steps.getD 0 default).assign?.getD default).terms.getD 0 default).factors.getD 0 default).readOrDefault.map
          { coeffs := #[#[0, 1], #[1, 0]], «bias» := #[0, 0] }
        checkerAgrees "H" p 0)

run_cmd match axisPosCheck with | .ok _ => pure () | .error m => throwError m

/-! ### I/J. Duplicate pinned-UID bias substitution, and one state with multiple disjoint base writes

Two advancing axes `r`, `c`. `dp`'s boundary is a free-axis face at `r = 0` plus a fully-pinned
point override at `(r, c) = (1, 0)` — disjoint because `r` is pinned to different literals, and
boundary-touching because the point pins `c` (also advancing) to `0`. §5.1's admitted multi-write
form, exactly.

The point override's RHS is `X[1 + 2r + 4r]` with `r` pinned to `1`: the two `r` coefficients must
BOTH fold into the bias (`1 + 6·1 = 7`) and `r` must leave the residual basis entirely rather than
becoming a contracted axis — proposal §8.4's "a pinned axis is never accidentally contracted". -/

def multiBaseSched : ScheduledProgram :=
  { decls := [.iter axR 3, .iter axC 3]
  , stmts := [.scan "dp" [axR, axC]
      [ .assign "dp" [.iterAt axR 0, .free axC]
          { body := { terms := [{ factors := [.read "ROW" [.axis axC]] }] }, nonlin := .identity }
      , .assign "dp" [.iterAt axR 1, .iterAt axC 0]
          { body := { terms := [{ factors :=
              [.read "X" [.affine 1 [(2, axR), (4, axR)]]] }] }
          , nonlin := .identity } ]
      [ .assign "dp" [.iterNext axR, .iterNext axC]
          { body := { terms := [{ factors := [.read "dp" [.axis axR, .axis axC]] }] }
          , nonlin := .identity } ]
      false ]
  , env := {}, extNames := insert "ROW" (insert "X" (∅ : Finset String))
  , explicitSizes := ((({} : HashMap UID Nat).insert axR.uid 3).insert axC.uid 3) }

def multiBaseInputs : HashMap String DenseTensor :=
  (({} : HashMap String DenseTensor).insert "ROW" ⟨[3], #[1.0, 2.0, 3.0]⟩).insert
    "X" ⟨[14], (Array.range 14).map (fun i => (i.toFloat))⟩

def multiBaseCheck : Except String Unit :=
  withPrepared "I-J/multiBase" multiBaseSched multiBaseInputs (fun p => do
    match scanAt p 0 with
    | none => .error "I-J: step 0 is not a scan"
    | some s => do
        expectEq "I-J: one state" (s.states.map (·.destSlot)) #[2]
        expectEq "I-J: advancingDims" (s.states.map (·.advancingDims)) #[#[0, 1]]
        -- TWO base writes for one state, both against state index 0.
        expectEq "I-J: base write count" s.baseWrites.size 2
        expectEq "I-J: base write states" (s.baseWrites.map (·.stateIndex)) #[0, 0]
        -- face `dp[0, c]`: row 0 pinned to 0, row 1 the free pass-through.
        expectEq "I-J: face write" (s.baseWrites.getD 0 default).map
          { coeffs := #[#[0], #[1]], «bias» := #[0, 0] }
        -- point `dp[1, 0]`: both rows pinned, no free positions, so both rows are width 0.
        expectEq "I-J: point write" (s.baseWrites.getD 1 default).map
          { coeffs := #[#[], #[]], «bias» := #[1, 0] }
        -- the pin substitution: `1 + 2r + 4r` at `r = 1` collapses to bias 7 over an EMPTY basis.
        let pointTerm := ((s.baseBlock.steps.getD 1 default).assign?.getD default).terms.getD 0 default
        expectEq "I-J: pinned basis is empty" pointTerm.iterationShape #[]
        expectEq "I-J: pinned axis is not contracted" pointTerm.reductionPos #[]
        expectEq "I-J: pinned bias accumulation" (pointTerm.factors.getD 0 default).readOrDefault.map
          { coeffs := #[#[]], «bias» := #[7] }
        -- the face write's own assignment keeps `c` as a real free output axis of extent 3.
        expectEq "I-J: face output shape"
          ((s.baseBlock.steps.getD 0 default).assign?.getD default).outputShape #[3]
        checkerAgrees "I-J" p 0)

run_cmd match multiBaseCheck with | .ok _ => pure () | .error m => throwError m

/-! ### K/L. More than one scan in an outer schedule, and a later plain statement consuming a history

Two independent scans followed by a plain assignment that reads BOTH complete histories. Exercises
outer-graph interleaving (`PlanStep.assign` after two `PlanStep.scan`s), per-scan slot allocation,
and the fact that a state history becomes an ordinary readable outer slot once published. -/

def axP : AxisSpec := ⟨"p", 41, .nat⟩

def twoScanSched : ScheduledProgram :=
  { decls := [.iter axL 3, .iter axP 3]
  , stmts :=
      [ .scan "A" [axL]
          [ .assign "A" [.iterAt axL 0]
              { body := { terms := [{ factors := [.read "A0" []] }] }, nonlin := .identity } ]
          [ .assign "A" [.iterNext axL]
              { body := { terms := [{ factors := [.read "A" [.axis axL]] }] }
              , nonlin := .identity } ]
          false
      , .scan "B" [axP]
          [ .assign "B" [.iterAt axP 0]
              { body := { terms := [{ factors := [.read "B0" []] }] }, nonlin := .identity } ]
          [ .assign "B" [.iterNext axP]
              { body := { terms := [{ factors := [.read "B" [.axis axP]] }] }
              , nonlin := .identity } ]
          false
      , .plain (.assign "Z" [.free axL]
          { body := { terms := [{ factors := [.read "A" [.axis axL], .read "B" [.axis axL]] }] }
          , nonlin := .identity }) ]
  , env := {}, extNames := insert "A0" (insert "B0" (∅ : Finset String))
  , explicitSizes := ((({} : HashMap UID Nat).insert axL.uid 3).insert axP.uid 3) }

def twoScanInputs : HashMap String DenseTensor :=
  (({} : HashMap String DenseTensor).insert "A0" ⟨[], #[1.0]⟩).insert "B0" ⟨[], #[2.0]⟩

def twoScanCheck : Except String Unit :=
  withPrepared "K-L/twoScans" twoScanSched twoScanInputs (fun p => do
    expectEq "K-L: step count" p.plan.raw.steps.size 3
    expectEq "K-L: outer tensorSigs" p.plan.raw.tensorSigs
      #[{ shape := #[], dtype := .f64 }      -- A0
      , { shape := #[], dtype := .f64 }      -- B0
      , { shape := #[3], dtype := .f64 }     -- A (scan 1's history)
      , { shape := #[3], dtype := .f64 }     -- B (scan 2's history)
      , { shape := #[3], dtype := .f64 }]    -- Z
    expectEq "K-L: materializedNames" p.bindings.materializedNames
      #[{ name := "A", slot := 2 }, { name := "B", slot := 3 }, { name := "Z", slot := 4 }]
    -- the second scan's state lands after the first scan's, with no slot reuse.
    match scanAt p 0, scanAt p 1 with
    | some s0, some s1 => do
        expectEq "K-L: scan 0 state slot" (s0.states.map (·.destSlot)) #[2]
        expectEq "K-L: scan 1 state slot" (s1.states.map (·.destSlot)) #[3]
    | _, _ => .error "K-L: steps 0 and 1 must both be scans"
    -- the later plain statement reads both histories as ordinary outer slots.
    match assignAt p 2 with
    | none => .error "K-L: step 2 is not an assignment"
    | some a =>
        expectEq "K-L: plain consumer sources"
          ((a.terms.getD 0 default).factors.map (·.readOrDefault.sourceSlot)) #[2, 3]
    checkerAgrees "K-L: scan 0" p 0
    checkerAgrees "K-L: scan 1" p 1)

run_cmd match twoScanCheck with | .ok _ => pure () | .error m => throwError m

/-! ## Part 2: typed rejection fixtures

Two shared playgrounds — a one-axis scan (`sc`, `iter l = 3`) and a two-axis one (`sc2`,
`iter r = 3`, `iter c = 3`) — whose base/recurrence lists each fixture overrides. Every assertion
pins the EXACT error value (phase tag, constructor, and every locator), so a fixture cannot pass by
failing for an unrelated reason or in an unrelated phase. -/

def axK2 : AxisSpec := ⟨"k2", 51, .nat⟩

def rejSchedRaw (base recur : List Stmt) : ScheduledProgram :=
  { decls := [.iter axL 3, .axis axJ (some 2), .axis axK2 (some 5)]
  , stmts := [.scan "sc" [axL] base recur false]
  , env := {}, extNames := insert "S0" (insert "X" (∅ : Finset String))
  , explicitSizes :=
      ((({} : HashMap UID Nat).insert axL.uid 3).insert axJ.uid 2).insert axK2.uid 5 }

def rejSched (base recur : List Stmt) : ScheduledProgram :=
  explicitF64Sched (rejSchedRaw base recur)

def rejInputs : HashMap String DenseTensor :=
  (({} : HashMap String DenseTensor).insert "S0" ⟨[], #[1.0]⟩).insert "X" ⟨[3], #[1.0, 2.0, 3.0]⟩

def rejSig : InputSignature := InputSignature.ofDenseInputs rejInputs

/-- Compile a one-axis playground program and return its failure cause (`none` if it was accepted).
    Most fixtures below expect a specific rejection cause, so `none` is a failure for them; the
    `badAgg … == none` fixtures are the exception — max/min aggregation is admitted, so acceptance
    (`none`) is exactly what they assert. -/
def rej (base recur : List Stmt) : Option PlanCompileCause :=
  causeOf (prepareEvalPlan (rejSched base recur) rejSig)

/-- `rejSig` at the binary32 default: the same shapes, every input `f32`. -/
def rejSigF32 : InputSignature := InputSignature.mk
  ((({} : HashMap String TensorSignature).insert "S0" { shape := #[], dtype := .f32 }).insert
    "X" { shape := #[3], dtype := .f32 })

/-- `rej` for the fixtures whose pinned error is a malformed `S` left-hand side: UNWRAPPED
    (`rejSchedRaw`, every name undeclared, hence binary32) against the `f32` input signature
    `rejSigF32`. No binary64 declaration of `S` can serve them: `explicitF64Decls` derives `S`'s
    rank from its first write, and these fixtures' base and recurrence write `S` at DIFFERENT ranks
    or with a duplicated/non-context axis (the malformation is the point), so any declared rank
    reports `rankMismatch "S"` before the pinned scan error; declaring only `S0`/`X` as binary64
    leaves `S` binary32 and reports `unsupportedDtype "S: mixed f32/f64 storage"`. A whole-binary32
    schedule has neither problem, and the scan errors pinned here are dtype-independent. -/
def rejF32 (base recur : List Stmt) : Option PlanCompileCause :=
  causeOf (prepareEvalPlan (rejSchedRaw base recur) rejSigF32)

def capabilityErr (base recur : List Stmt) : Option CapabilityError :=
  match capabilityPreflight (rejSched base recur) with
  | .ok _ => none
  | .error e => some e

/-- `rej` plus an earlier scan that writes `NOPE` as block-local scratch. Such a write is not a
    publication, so a later scan read must fail the shared topology check rather than reach
    block-local resolution. -/
def rejScratchNope (base recur : List Stmt) : Option PlanCompileCause :=
  causeOf (prepareEvalPlan
    { rejSched base recur with
        stmts := [ .scan "pre" [axL]
                     [ .assign "P" [.iterAt axL 0]
                         { body := { terms := [{ factors := [.read "S0" []] }] }
                         , nonlin := .identity } ]
                     [ .assign "NOPE" []
                         { body := { terms := [{ factors := [.read "S0" []] }] }
                         , nonlin := .identity }
                     , .assign "P" [.iterNext axL]
                         { body := { terms := [{ factors := [.read "P" [.axis axL]] }] }
                         , nonlin := .identity } ]
                     false
                 , .scan "sc" [axL] base recur false ] }
    rejSig)

def okBase : Stmt := .assign "S" [.iterAt axL 0]
  { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }
def okRecur : Stmt := .assign "S" [.iterNext axL]
  { body := { terms := [{ factors := [.read "S" [.axis axL]] }] }, nonlin := .identity }

#guard rej [okBase] [okRecur] == none   -- the playground itself must compile

-- The binary32 default, pinned: with NO declaration of `S`, `S0` or `X`, the same playground
-- compiles against the all-`f32` signature, and every compiled tensor signature — the scan state
-- `S`'s included — is `f32` (an undeclared name's dtype is `dtypeOfDecl none`). Were the default
-- binary64 again, `S0`/`X` would mismatch the `f32` signature and the compile would be rejected.
#guard (prepareEvalPlan (rejSchedRaw [okBase] [okRecur]) rejSigF32).toOption.map
    (fun p => (p.plan.raw.tensorSigs.size > 0 && p.plan.raw.tensorSigs.all (·.dtype == .f32)))
  == some true
#guard rejF32 [okBase] [okRecur] == none

def rej2Sched (base recur : List Stmt) : ScheduledProgram :=
  explicitF64Sched
  { decls := [.iter axR 3, .iter axC 3]
  , stmts := [.scan "sc2" [axR, axC] base recur false]
  , env := {}, extNames := insert "ROW" (∅ : Finset String)
  , explicitSizes := ((({} : HashMap UID Nat).insert axR.uid 3).insert axC.uid 3) }

def rej2Sig : InputSignature := InputSignature.ofDenseInputs
  (({} : HashMap String DenseTensor).insert "ROW" ⟨[3], #[1.0, 2.0, 3.0]⟩)

def rej2 (base recur : List Stmt) : Option PlanCompileCause :=
  causeOf (prepareEvalPlan (rej2Sched base recur) rej2Sig)

def okBase2 : Stmt := .assign "dp" [.iterAt axR 0, .free axC]
  { body := { terms := [{ factors := [.read "ROW" [.axis axC]] }] }, nonlin := .identity }
def okRecur2 : Stmt := .assign "dp" [.iterNext axR, .iterNext axC]
  { body := { terms := [{ factors := [.read "dp" [.axis axR, .axis axC]] }] }
  , nonlin := .identity }

#guard rej2 [okBase2] [okRecur2] == none   -- the two-axis playground must compile too

/-! ### 2.1 `CapabilityError` — the two categories F4 owns -/

-- empty advancing-axis list
#guard causeOf (prepareEvalPlan
    { rejSched [okBase] [okRecur] with stmts := [.scan "sc" [] [okBase] [okRecur] false] } rejSig)
  == some (.capability (.noAdvancingAxis "sc"))

/-! ### 2.2 Unsupported assignment syntax inside base and recurrence blocks

Every category `checkScanBlockStmt` can reject, exercised on BOTH sides — the base list and the
recurrence list — since `checkScanStmt` walks `base ++ recur` and a rule applied to only one of them
would still pass a base-only or recur-only fixture. -/

def badAffineLhs (nm : String) : Stmt := .assign nm [.affine (.axis axL)]
  { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }
def badAgg (nm : String) (adv : LHSSlot) (op : AggOp) : Stmt := .assign nm [adv]
  { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity, agg := op }
def badIverson (nm : String) (adv : LHSSlot) : Stmt := .assign nm [adv]
  { body := { terms := [{ factors := [.iverson (.rel .eq (.embed (.const 0)) (.embed (.const 0)))] }] }
  , nonlin := .identity }
def badUnary (nm : String) (adv : LHSSlot) : Stmt := .assign nm [adv]
  { body := { terms := [{ factors := [.unaryFn .log "S0" []] }] }, nonlin := .identity }
def scanScatter (nm : String) (adv : LHSSlot) : Stmt :=
  .scatter nm [.affine (.scale 2 axJ), adv]
    { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }

def pinL : LHSSlot := .iterAt axL 0
def nextL : LHSSlot := .iterNext axL

-- in the BASE list. `.freeNorm`, `.pointwise`, `.axiswise`, `.max`/`.min` aggregation, unary
-- factors, and now Iverson predicate factors are NO
-- LONGER preflight rejections: `compileScan` now admits and lowers the nonlinearities (Thread 4
-- Task 4), `.max`/`.min` compile to the tropical algebras (max/min-aggregation thread), unary
-- factors lower to unary-carrying `ReadPlan`s, and a source Iverson predicate lowers to a positional
-- `PosBoolExpr` factor (predicate/mask parity thread, via `lowerFactorPredicate`). Their
-- positive coverage is the accept-path fixtures (the `== none` `badAgg`/`badIverson` cases below,
-- plus `ScanTest.lean` and the `DifferentialTest.lean` scan-Iverson parity fixtures); the
-- marker-consistency and masked-axiswise negatives — which now surface at the
-- `resolveNonlinAxis` tier, not preflight — are Task 4's Task 2.
-- An affine `.assign` remains malformed on both legs. A real `.scatter`, however, now passes
-- capability preflight on both legs; Task 6 owns lowering that admitted source form into block
-- assignments and write maps.
#guard rej [badAffineLhs "S"] [okRecur] == some (.capability (.scatterOrAffineLhs "S: affine LHS slot"))
#guard rej [badAgg "S" pinL .max] [okRecur] == none   -- max agg now admitted
#guard rej [badAgg "S" pinL .min] [okRecur] == none   -- min agg now admitted
#guard rej [badIverson "S" pinL] [okRecur] == none   -- iverson factor now admitted (base leg)
#guard rej [badUnary "S" pinL] [okRecur] == none   -- unary factor now admitted
#guard capabilityErr [scanScatter "S" pinL] [okRecur] == none

-- in the RECURRENCE list (`.freeNorm`/`.pointwise`/`.axiswise`, `.max`/`.min`, unary factors, and
-- Iverson predicate factors admitted — see note)
#guard rej [okBase] [badAffineLhs "S"] == some (.capability (.scatterOrAffineLhs "S: affine LHS slot"))
#guard rej [okBase] [badAgg "S" nextL .max] == none   -- max agg now admitted
#guard rej [okBase] [badAgg "S" nextL .min] == none   -- min agg now admitted
#guard rej [okBase] [badIverson "S" nextL] == none   -- iverson factor now admitted (recurrence leg)
#guard rej [okBase] [badUnary "S" nextL] == none   -- unary factor now admitted
#guard capabilityErr [okBase] [scanScatter "S" nextL] == none

/-! ### 2.3 `ScanCompileError` — state/base/result pairing -/

-- no base statement at all: nothing can be persistent state.
#guard rej [] [okRecur] == some (.scan (.noPersistentState "sc"))

-- a base with no matching all-axis recurrence result.
#guard rej [okBase] [] == some (.scan (.orphanBaseState "sc" "S"))

-- an advancing result for a name no base statement writes.
#guard rej [okBase]
    [okRecur, .assign "T" [.iterNext axL]
      { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }]
  == some (.scan (.orphanAdvancingResult "sc" "T" 1))

-- two advancing results for one state.
#guard rej [okBase] [okRecur, okRecur] == some (.scan (.duplicateStateResult "sc" "S" 0 1))

-- a recurrence statement writing a state name WITHOUT advancing it — this would silently shadow the
-- state's own immutable capture with block-local scratch, so it is rejected rather than reclassified.
#guard rej [okBase]
    [.assign "S" [.free axJ] { body := { terms := [{ factors := [.read "S0" []] }] }
                             , nonlin := .identity }]
  == some (.scan (.stateResultNotAdvancing "sc" "S" 0))

-- a result advancing only SOME of the context axes (the only non-canonical step-write geometry the
-- source language can express: every other shape is rejected earlier as `.iterAt` in a step block,
-- a duplicated axis, or a missing advancing axis).
#guard rej2 [okBase2] [.assign "dp" [.iterNext axR, .free axC]
    { body := { terms := [{ factors := [.read "dp" [.axis axR, .axis axC]] }] }
    , nonlin := .identity }]
  == some (.scan (.partialAdvancingResult "sc2" "dp" 0 1 2))

-- the same constructor's other direction: a result advancing an axis that is not scan context at
-- all, so `declared` (2) EXCEEDS the context width (1). Both directions break the canonical all-axis
-- `+1` geometry identically, which is why they share a constructor.
#guard rejF32 [okBase] [.assign "S" [.iterNext axL, .iterNext axJ]
      { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }]
  == some (.scan (.partialAdvancingResult "sc" "S" 0 2 1))

-- the degenerate sub-case: a result advancing the RIGHT NUMBER of axes (2, matching `numAxes = 2`)
-- but the WRONG SET (`{axR, axJ}` instead of `{axR, axC}`) — `declared` and `expected` agree as
-- counts, so only the set disagrees.
def partialSetSched : ScheduledProgram :=
  { decls := [.iter axR 3, .iter axC 3, .axis axJ (some 2)]
  , stmts := [.scan "sc2" [axR, axC]
      [okBase2]
      [.assign "dp" [.iterNext axR, .iterNext axJ]
        { body := { terms := [{ factors := [.read "dp" [.axis axR, .axis axC]] }] }
        , nonlin := .identity }] false]
  , env := {}, extNames := insert "ROW" (∅ : Finset String)
  , explicitSizes :=
      (((({} : HashMap UID Nat).insert axR.uid 3).insert axC.uid 3).insert axJ.uid 2) }

#guard causeOf (prepareEvalPlan (explicitF64Sched partialSetSched) rej2Sig)
  == some (.scan (.partialAdvancingResult "sc2" "dp" 0 2 2))

-- two producers for one scratch name.
def scratchT : Stmt := .assign "T" []
  { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }
#guard rej [okBase] [scratchT, scratchT, okRecur]
  == some (.scan (.duplicateScratchProducer "sc" "T" 0 1))

/-! ### 2.4 `ScanCompileError` — block dependency order -/

-- forward scratch read: statement 0 reads `T`, whose producer is statement 1.
#guard rej [okBase]
    [ .assign "U" [] { body := { terms := [{ factors := [.read "T" []] }] }, nonlin := .identity }
    , scratchT
    , okRecur ]
  == some (.scan (.blockReadNotAvailable "sc" false 0 "T" .forwardReference))

-- a base read of a name that is neither a state nor an available outer tensor. `NOPE` is PRODUCED
-- as block-local scratch by an EARLIER scan, so it is not an external input either: preparation
-- derives external names from the statements themselves (reads minus produced), so reaching this
-- rejection needs a genuinely unavailable name rather than one merely missing from the cached
-- `extNames`.
#guard rejScratchNope [.assign "S" [.iterAt axL 0]
      { body := { terms := [{ factors := [.read "NOPE" []] }] }, nonlin := .identity }] [okRecur]
  == some (.sourceInvariant
       (.cyclicDataflow "scheduled program: statements are not in producer-before-consumer order"))

-- a base block reading persistent state (proposal §8.4: initialization must not become a second,
-- implicit state machine).
#guard rej [okBase, .assign "S" [.iterAt axL 1]
      { body := { terms := [{ factors := [.read "S" [.axis axL]] }] }, nonlin := .identity }]
    [okRecur]
  == some (.scan (.stateReadInBaseBlock "sc" 1 "S"))

-- a scratch statement reading ITSELF: "available only after its producer" is strict, so a name is
-- not readable by the very statement that produces it (`producer < ri`, not `≤`).
#guard rej [okBase]
    [ .assign "T" [] { body := { terms := [{ factors := [.read "T" []] }] }, nonlin := .identity }
    , okRecur ]
  == some (.scan (.blockReadNotAvailable "sc" false 0 "T" .selfRead))

-- a step read of a name that is neither state, nor scratch, nor an available outer tensor (the
-- recurrence-side counterpart of the base-side fixture above — the two blocks resolve names through
-- separate code paths). Same earlier-scan-scratch construction, for the same reason.
#guard rejScratchNope [okBase]
    [ .assign "T" [] { body := { terms := [{ factors := [.read "NOPE" []] }] }
                     , nonlin := .identity }
    , okRecur ]
  == some (.sourceInvariant
       (.cyclicDataflow "scheduled program: statements are not in producer-before-consumer order"))

-- the FORWARD-reference outer shape the two fixtures above used to be built on — the scan reads
-- `NOPE`, and the plain statement producing it comes after. That is no longer a scan-block
-- resolution failure at all: `prepareEvalPlan`'s Step 0 rejects the statement ORDER first, with
-- `schedule`'s own topological predicate and error, before any statement is compiled.
def lateNopeSched : ScheduledProgram :=
  { rejSched [okBase] [okRecur] with
      stmts := [ .scan "sc" [axL]
                   [ .assign "S" [.iterAt axL 0]
                       { body := { terms := [{ factors := [.read "NOPE" []] }] }
                       , nonlin := .identity } ]
                   [okRecur] false
               , .plain (.assign "NOPE" []
                   { body := { terms := [{ factors := [.read "S0" []] }] }
                   , nonlin := .identity }) ] }

#guard causeOf (prepareEvalPlan (explicitF64Sched lateNopeSched) rejSig)
  == some (.sourceInvariant
       (.cyclicDataflow "scheduled program: statements are not in producer-before-consumer order"))

-- A recurrence-only destination is block-local scratch, not a scan publication. The shared
-- topology predicate must therefore reject a following plain read before either backend can treat
-- caller input under that name as its value. The scan itself remains valid: its recurrence reads
-- its own persistent state, and valid scan-internal self-dependencies stay eligible.
def scratchThenPlainReadSched : ScheduledProgram :=
  { rejSched [okBase] [okRecur] with
      stmts := [ .scan "pre" [axL]
                   [ .assign "P" [.iterAt axL 0]
                       { body := { terms := [{ factors := [.read "S0" []] }] }
                       , nonlin := .identity } ]
                   [ .assign "NOPE" []
                       { body := { terms := [{ factors := [.read "S0" []] }] }
                       , nonlin := .identity }
                   , .assign "P" [.iterNext axL]
                       { body := { terms := [{ factors := [.read "P" [.axis axL]] }] }
                       , nonlin := .identity } ]
                   false
               , .scan "sc" [axL] [okBase] [okRecur] false
               , .plain (.assign "Y" [.free axJ]
                   { body := { terms := [{ factors := [.read "NOPE" []] }] }
                   , nonlin := .identity }) ] }

#guard causeOf (prepareEvalPlan (explicitF64Sched scratchThenPlainReadSched) rejSig)
  == some (.sourceInvariant
       (.cyclicDataflow "scheduled program: statements are not in producer-before-consumer order"))

run_cmd do
  let inputs := rejInputs.insert "NOPE" ⟨[], #[37.0]⟩
  match evalScheduled scratchThenPlainReadSched inputs with
  | .error { error := .compile (.cyclicDataflow
      "scheduled program: statements are not in producer-before-consumer order"), warnings := [] } =>
      pure ()
  | .error failure => throwError s!"post-scan scratch read reported: {failure.error}"
  | .ok _ => throwError "post-scan scratch read consumed caller-provided scratch"

-- the same program with the plain statement reading the scan's published STATE `S` instead of its
-- private scratch: the guard rejects unpublished names, not locally produced ones, so this must
-- still compile and `Y` must read `S`'s own materialized outer slot rather than an input slot.
def statePlainReadSched : ScheduledProgram :=
  { scratchThenPlainReadSched with
      stmts := (scratchThenPlainReadSched.stmts.dropLast ++
        [ .plain (.assign "Y" [.free axL]
            { body := { terms := [{ factors := [.read "S" [.axis axL]] }] }
            , nonlin := .identity }) ]) }

#guard causeOf (prepareEvalPlan (explicitF64Sched statePlainReadSched) rejSig) == none
-- and it reads `S`'s materialized slot, not an input slot: `S0` is the only name this program reads
-- without producing, so it alone owns input slot 0; slot 1 is `pre`'s published state `P` and slot 2
-- is `sc`'s published state `S`. A slot-zero fallback would show up here as `#[0]`.
#guard (prepared statePlainReadSched rejInputs).bind (fun p => (assignAt p 2).map
    (fun a => (a.terms.getD 0 default).factors.map (·.readOrDefault.sourceSlot)))
  == some #[2]

/-! #### Plain-statement pinned reads of a scan state's advancing dimension

A plain statement reading a scan state at a literal on an ADVANCING dimension names a history slot;
outside `[0, extent)` there is no such slot, so it is a compile error (`plainStatePinOutOfRange`),
not a silent zero. Out-of-range reads that are free, shifted, or on a non-advancing dimension keep
the zero-pad semantics, and the accepted neighbours below pin exactly that boundary. The one-axis
state is `sc`'s `S` (extent 3, statement index 2 after the two scans); the multi-axis one is
`coupledSched`'s `G` (dims `(r, j, c)`, advancing dims 0 and 2, extents `(3, 2, 3)`, statement index 1). -/

def plainReadAfterScans (lhs : List LHSSlot) (f : Factor) : ScheduledProgram :=
  { scratchThenPlainReadSched with
      stmts := (scratchThenPlainReadSched.stmts.dropLast ++
        [ .plain (.assign "Y" lhs
            { body := { terms := [{ factors := [f] }] }, nonlin := .identity }) ]) }

def plainReadAfterScansCause (lhs : List LHSSlot) (f : Factor) : Option PlanCompileCause :=
  causeOf (prepareEvalPlan (explicitF64Sched (plainReadAfterScans lhs f)) rejSig)

-- REJECT: pinned at the extent; pinned negative; through a unary factor (same `ReadPlan` path).
#guard plainReadAfterScansCause [] (.read "S" [.const 3])
  == some (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 3 3))
#guard plainReadAfterScansCause [] (.read "S" [.const (-1)])
  == some (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 (-1) 3))
#guard plainReadAfterScansCause [] (.unaryFn .exp "S" [.const 3])
  == some (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 3 3))

-- ACCEPT neighbours: pinned at the last slot (extent - 1) reads `S`'s own slot; a shifted read that
-- is out of range at the boundary (`l - 1` at `l = 0`) still zero-pads; the free read is the
-- untouched `statePlainReadSched` fixture above.
#guard plainReadAfterScansCause [] (.read "S" [.const 2]) == none
#guard plainReadAfterScansCause [.free axL] (.read "S" [.shift axL (-1)]) == none
#guard plainReadAfterScansCause [.free axL] (.read "S" [.shift axL 1]) == none
#guard (prepared (plainReadAfterScans [] (.read "S" [.const 2])) rejInputs).bind (fun p =>
    (assignAt p 2).map (fun a => (a.terms.getD 0 default).factors.map (·.readOrDefault.sourceSlot)))
  == some #[2]

-- The same rule through a top-level SCATTER (`Y[2l] += S[k] * X[l]`, source axis `l`): the scatter arm
-- of `prepareEvalPlan` is matched before the general plain branch and must range-check its compute
-- half's reads too, else the pinned read zero-pads while the reference rejects. Cloned from
-- `plainReadAfterScans` with the final statement swapped for a scatter.
def scatterReadAfterScans (k : Int) : ScheduledProgram :=
  { scratchThenPlainReadSched with
      stmts := (scratchThenPlainReadSched.stmts.dropLast ++
        [ .plain (.scatter "Y" [.affine (.scale 2 axL)]
            { body := { terms := [{ factors := [.read "S" [.const k], .read "X" [.axis axL]] }] }
            , nonlin := .identity }) ]) }

def scatterReadAfterScansCause (k : Int) : Option PlanCompileCause :=
  causeOf (prepareEvalPlan (explicitF64Sched (scatterReadAfterScans k)) rejSig)

-- REJECT: pinned at the extent and pinned negative, reported against statement 2's first term/factor.
#guard scatterReadAfterScansCause 3 == some (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 3 3))
#guard scatterReadAfterScansCause (-1) == some (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 (-1) 3))

-- ACCEPT neighbour: pinned at the last slot compiles, and the scatter's compute read `S[2]` takes
-- `S`'s own published slot (3: inputs `S0`, `X` hold 0 and 1, then `pre`'s `P`), not an input slot.
#guard scatterReadAfterScansCause 2 == none
#guard (prepared (scatterReadAfterScans 2) rejInputs).bind (fun p =>
    match p.plan.raw.steps[2]? with
    | some (PlanStep.scatter sp) => some ((sp.compute.terms.getD 0 default).factors.map (·.readOrDefault.sourceSlot))
    | _ => none)
  == some #[3, 1]

def plainReadAfterCoupled (lhs : List LHSSlot) (f : Factor) : ScheduledProgram :=
  { coupledSched with
      stmts := coupledSched.stmts ++
        [ .plain (.assign "Y" lhs
            { body := { terms := [{ factors := [f] }] }, nonlin := .identity }) ] }

def plainReadAfterCoupledCause (lhs : List LHSSlot) (f : Factor) : Option PlanCompileCause :=
  causeOf (prepareEvalPlan (explicitF64Sched (plainReadAfterCoupled lhs f))
    (InputSignature.ofDenseInputs coupledInputs))

-- REJECT on each advancing dimension separately (dim 0 out of range with dim 2 in range, and the
-- reverse), reported against that dimension's own extent.
#guard plainReadAfterCoupledCause [.free axJ] (.read "G" [.const 3, .axis axJ, .const 2])
  == some (.scan (.plainStatePinOutOfRange "G" 1 0 0 0 3 3))
#guard plainReadAfterCoupledCause [.free axJ] (.read "G" [.const 0, .axis axJ, .const 3])
  == some (.scan (.plainStatePinOutOfRange "G" 1 0 0 2 3 3))

-- ACCEPT: in range on both advancing dims, and an out-of-range pin on the NON-advancing dim `j`
-- (extent 2) keeps the zero-pad.
#guard plainReadAfterCoupledCause [.free axJ] (.read "G" [.const 2, .axis axJ, .const 2]) == none
#guard plainReadAfterCoupledCause [.free axR, .free axC]
    (.read "G" [.axis axR, .const 5, .axis axC]) == none

/-! #### A LATER scan's block reading an earlier scan's state at a pinned literal

The same rule for a scan whose base block (`inBase`) or step block reads the published state `S` of
the earlier scan `sc` (extent 3): a literal outside `[0, extent)` on `S`'s advancing dimension is
`plainStatePinOutOfRange` (the constructor name predates the block case), reported against the
`.scan`'s statement index (2, after `pre` and `sc`) and the term/factor within the offending block
assignment. The third scan `T` is `T[0] := <base>`, `T[l+1] := <step>`; `f` is the read under test
placed in the base block or, as the second factor of `T[l] * f`, in the step block. -/

def laterScanReadsState (inBase : Bool) (f : Factor) : ScheduledProgram :=
  { scratchThenPlainReadSched with
      stmts := (scratchThenPlainReadSched.stmts.dropLast ++
        [ .scan "T" [axL]
            [ .assign "T" [.iterAt axL 0]
                { body := { terms := [{ factors := [if inBase then f else .read "S0" []] }] }
                , nonlin := .identity } ]
            [ .assign "T" [.iterNext axL]
                { body := { terms := [{ factors :=
                    if inBase then [.read "T" [.axis axL]] else [.read "T" [.axis axL], f] }] }
                , nonlin := .identity } ]
            false ]) }

def laterScanReadCause (inBase : Bool) (f : Factor) : Option PlanCompileCause :=
  causeOf (prepareEvalPlan (explicitF64Sched (laterScanReadsState inBase f)) rejSig)

-- REJECT: pinned at the extent and pinned negative, base block (term 0, factor 0) and step block
-- (`T[l] * S[k]`: the pinned read is factor 1).
#guard laterScanReadCause true (.read "S" [.const 3])
  == some (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 3 3))
#guard laterScanReadCause true (.read "S" [.const (-1)])
  == some (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 (-1) 3))
#guard laterScanReadCause false (.read "S" [.const 3])
  == some (.scan (.plainStatePinOutOfRange "S" 2 0 1 0 3 3))
#guard laterScanReadCause false (.read "S" [.const (-1)])
  == some (.scan (.plainStatePinOutOfRange "S" 2 0 1 0 (-1) 3))

-- ACCEPT neighbours: pinned in range compiles and the block's capture is `S`'s own outer slot (2:
-- `S0`, `pre`'s `P`, then `S`); a shifted step read that is out of range at the boundary (`l - 1` at
-- `l = 0`) still zero-pads, and so does the free read `S[l]`.
#guard laterScanReadCause true (.read "S" [.const 2]) == none
#guard laterScanReadCause false (.read "S" [.const 2]) == none
#guard laterScanReadCause false (.read "S" [.shift axL (-1)]) == none
#guard laterScanReadCause false (.read "S" [.axis axL]) == none
#guard (prepared (laterScanReadsState true (.read "S" [.const 2])) rejInputs).bind (fun p =>
    (scanAt p 2).map (fun s => s.baseCaptures.map (·.source)))
  == some #[.external 2]
#guard (prepared (laterScanReadsState false (.read "S" [.const 2])) rejInputs).bind (fun p =>
    (scanAt p 2).map (fun s => s.stepCaptures.filterMap (fun c => match c.source with
      | .external g => some g | .state _ => none)))
  == some #[2]

/-! #### Pinned state reads: the offending read in a later TERM, per-dimension extents, non-states

Three boundaries of the same rule. (1) The offending read sits in the SECOND term of a plain
statement (`Y[l] := X[l] + S[k]`), so the reported term index is 1, not a default 0. (2) A state whose
two advancing dimensions have DIFFERENT extents (`coupledSched4`: `G[r, j, c]` with `r` extent 3 and
`c` extent 4): each dimension is checked against its OWN extent. (3) A pinned out-of-range read of a
NON-state tensor (an input, an earlier plain statement's destination) keeps the zero-pad: only
published scan states carry history slots. -/

def twoTermReadAfterScans (k : Int) : ScheduledProgram :=
  { scratchThenPlainReadSched with
      stmts := (scratchThenPlainReadSched.stmts.dropLast ++
        [ .plain (.assign "Y" [.free axL]
            { body := { terms := [ { factors := [.read "X" [.axis axL]] }
                                 , { factors := [.read "S" [.const k]] } ] }
            , nonlin := .identity }) ]) }

def twoTermReadAfterScansCause (k : Int) : Option PlanCompileCause :=
  causeOf (prepareEvalPlan (explicitF64Sched (twoTermReadAfterScans k)) rejSig)

-- REJECT in term 1 (factor 0): pinned at the extent and pinned negative; ACCEPT at the last slot.
#guard twoTermReadAfterScansCause 3 == some (.scan (.plainStatePinOutOfRange "S" 2 1 0 0 3 3))
#guard twoTermReadAfterScansCause (-1) == some (.scan (.plainStatePinOutOfRange "S" 2 1 0 0 (-1) 3))
#guard twoTermReadAfterScansCause 2 == none

/-- `coupledSched` with the `c` iteration extent 4: `G` is `[3, 2, 4]`, advancing dims 0 and 2 with
    extents 3 and 4. -/
def coupledSched4 : ScheduledProgram :=
  { coupledSched with
      decls := [.iter axR 3, .iter axC 4, .axis axJ (some 2)]
      explicitSizes :=
        ((({} : HashMap UID Nat).insert axR.uid 3).insert axC.uid 4).insert axJ.uid 2 }

def plainReadAfterCoupled4 (lhs : List LHSSlot) (f : Factor) : ScheduledProgram :=
  { coupledSched4 with
      stmts := coupledSched4.stmts ++
        [ .plain (.assign "Y" lhs
            { body := { terms := [{ factors := [f] }] }, nonlin := .identity }) ] }

def plainReadAfterCoupled4Cause (lhs : List LHSSlot) (f : Factor) : Option PlanCompileCause :=
  causeOf (prepareEvalPlan (explicitF64Sched (plainReadAfterCoupled4 lhs f))
    (InputSignature.ofDenseInputs coupledInputs))

-- the donor itself: `G` really is `[3, 2, 4]` (so the extents below are the geometry, not a guess).
#guard (prepared coupledSched4 coupledInputs).map (fun p => p.plan.raw.tensorSigs[3]?.map (·.shape))
  == some (some #[3, 2, 4])

-- REJECT, each dimension against its OWN extent: dim 0 (extent 3) with dim 2 in range; dim 2
-- (extent 4, payload 4 rather than dim 0's 3) with dim 0 in range.
#guard plainReadAfterCoupled4Cause [.free axJ] (.read "G" [.const 3, .axis axJ, .const 0])
  == some (.scan (.plainStatePinOutOfRange "G" 1 0 0 0 3 3))
#guard plainReadAfterCoupled4Cause [.free axJ] (.read "G" [.const 1, .axis axJ, .const 4])
  == some (.scan (.plainStatePinOutOfRange "G" 1 0 0 2 4 4))
-- ACCEPT: 3 is out of range of dim 0 (extent 3) but in range of dim 2 (extent 4), and 2 / 3 are
-- the last slots of their own dims.
#guard plainReadAfterCoupled4Cause [.free axJ] (.read "G" [.const 0, .axis axJ, .const 3]) == none
#guard plainReadAfterCoupled4Cause [.free axJ] (.read "G" [.const 2, .axis axJ, .const 3]) == none

-- NON-STATE tensors: a pinned out-of-range read of an input (`X`, extent 3) and of an earlier plain
-- statement's destination (`Z`, extent 3) after the scans still compiles (zero-pad).
def nonStateReadAfterScans (viaPlainDest : Bool) : ScheduledProgram :=
  { scratchThenPlainReadSched with
      stmts := (scratchThenPlainReadSched.stmts.dropLast ++
        [ .plain (.assign "Z" [.free axL]
            { body := { terms := [{ factors := [.read "X" [.axis axL]] }] }, nonlin := .identity })
        , .plain (.assign "Y" [.free axL]
            { body := { terms := [{ factors :=
                [.read (if viaPlainDest then "Z" else "X") [.const 9], .read "X" [.axis axL]] }] }
            , nonlin := .identity }) ]) }

#guard causeOf (prepareEvalPlan (explicitF64Sched (nonStateReadAfterScans false)) rejSig) == none
#guard causeOf (prepareEvalPlan (explicitF64Sched (nonStateReadAfterScans true)) rejSig) == none

/-! ### 2.5 `ScanCompileError` — context axes and per-state geometry -/

-- the same axis declared twice as scan context.
#guard causeOf (prepareEvalPlan
    { rejSchedRaw [] [] with
        stmts := [.scan "sc" [axL, axL] [okBase] [okRecur] false] } rejSigF32)
  == some (.scan (.duplicateContextAxis "sc" 0 axL.uid))

-- extent zero, discovered only after shape inference.
def zeroExtentSched : ScheduledProgram :=
  { decls := [.iter axL 0]
  , stmts := [.scan "sc" [axL] [okBase] [okRecur] false]
  , env := {}, extNames := insert "S0" (∅ : Finset String)
  , explicitSizes := (({} : HashMap UID Nat).insert axL.uid 0) }
#guard causeOf (prepareEvalPlan (explicitF64Sched zeroExtentSched) rejSig)
  == some (.scan (.scanAxisZeroExtent "sc" 0 axL.uid))

-- `.iterNext` in a base statement / `.iterAt` in a recurrence statement: both syntactically admitted
-- by preflight (which sees `base ++ recur` uniformly), both rejected here.
#guard rej [.assign "S" [.iterNext axL]
      { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }] [okRecur]
  == some (.scan (.iterNextInBaseBlock "sc" "S" 0 axL.uid))
#guard rej [okBase] [.assign "S" [.iterAt axL 0]
      { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }]
  == some (.scan (.iterAtInStepBlock "sc" "S" 0 axL.uid))

-- pinning an axis that is not scan context.
#guard rejF32 [.assign "S" [.iterAt axL 0, .iterAt axJ 0]
      { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }] [okRecur]
  == some (.scan (.pinnedAxisNotContext "sc" "S" 0 axJ.uid))

-- a scratch statement reusing a context axis as a free output axis (the loop coordinate is already
-- bound by the enclosing step, so this would put one UID in the basis twice).
#guard rej [okBase]
    [.assign "T" [.free axL] { body := { terms := [{ factors := [.read "X" [.axis axL]] }] }
                             , nonlin := .identity }, okRecur]
  == some (.scan (.contextAxisAsFreeOutput "sc" "T" 0 axL.uid))

-- one axis occupying two LHS positions, on each side: a base statement pinning and freeing the same
-- axis, and a result advancing the same axis twice (which would otherwise make `advancing.length`
-- agree with the context width while leaving a context axis unadvanced).
#guard rejF32 [.assign "S" [.iterAt axL 0, .free axL]
      { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }] [okRecur]
  == some (.scan (.duplicateAxisInLhs "sc" "S" true 0 axL.uid))
#guard rejF32 [okBase] [.assign "S" [.iterNext axL, .iterNext axL]
      { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }]
  == some (.scan (.duplicateAxisInLhs "sc" "S" false 0 axL.uid))

-- a base placement that never mentions the advancing axis.
#guard rej [.assign "S" [.free axJ, .free axK2]
      { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }]
    [.assign "S" [.iterNext axL, .free axJ]
      { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }]
  == some (.scan (.advancingAxisNotInLhs "sc" "S" true 0 axL.uid))

-- base and result disagreeing on the advancing axis's tensor dimension.
#guard rej [.assign "S" [.iterAt axL 0, .free axJ]
      { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }]
    [.assign "S" [.free axJ, .iterNext axL]
      { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }]
  == some (.scan (.inconsistentAdvancingDim "sc" "S" axL.uid 0 1))

-- base and result disagreeing on rank.
#guard rejF32 [okBase]
    [.assign "S" [.iterNext axL, .free axJ]
      { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }]
  == some (.scan (.inconsistentStateRank "sc" "S" false 0 1 2))

-- base and result agreeing on rank and advancing dimension but disagreeing on a free dimension's
-- extent (`j = 2` vs `k2 = 5` at dimension 1).
#guard rej [.assign "S" [.iterAt axL 0, .free axJ]
      { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }]
    [.assign "S" [.iterNext axL, .free axK2]
      { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }]
  == some (.scan (.inconsistentStateExtent "sc" "S" 1 2 5))

/-! ### 2.6 `ScanCompileError` — base write placement -/

-- interior-only: no advancing dimension pinned to `0`, so the write touches no boundary.
#guard rej [.assign "S" [.iterAt axL 1]
      { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }] [okRecur]
  == some (.scan (.baseWriteNotAtBoundary "sc" "S" 0))

-- out of range above: `c = 5` on an extent-3 dimension (the write still touches the `r = 0`
-- boundary, so this is genuinely the range check firing, not the boundary check).
#guard rej2 [.assign "dp" [.iterAt axR 0, .iterAt axC 5]
      { body := { terms := [{ factors := [.read "ROW" [.axis axC]] }] }, nonlin := .identity }]
    [okRecur2]
  == some (.scan (.baseWritePinOutOfRange "sc2" "dp" 0 1 5 3))

-- out of range below: a negative pinned literal.
#guard rej2 [.assign "dp" [.iterAt axR 0, .iterAt axC (-1)]
      { body := { terms := [{ factors := [.read "ROW" [.axis axC]] }] }, nonlin := .identity }]
    [okRecur2]
  == some (.scan (.baseWritePinOutOfRange "sc2" "dp" 0 1 (-1) 3))

-- boundary contact is checked PER WRITE, not per state: a state whose FIRST write is a legitimate
-- boundary face still rejects a second, interior-only write — and the reported write index is `1`.
#guard rej2 [okBase2, .assign "dp" [.iterAt axR 1, .iterAt axC 1]
      { body := { terms := [{ factors := [.read "ROW" [.axis axC]] }] }, nonlin := .identity }]
    [okRecur2]
  == some (.scan (.baseWriteNotAtBoundary "sc2" "dp" 1))

-- two full free-axis faces: individually well-formed and boundary-touching, but never disjoint
-- (proposal §5.1's rejected row-0-plus-column-0 pair — rejected on REGIONS, not on values).
#guard rej2 [okBase2, .assign "dp" [.free axR, .iterAt axC 0]
      { body := { terms := [{ factors := [.read "ROW" [.axis axR]] }] }, nonlin := .identity }]
    [okRecur2]
  == some (.scan (.baseWritesOverlap "sc2" "dp" 0 1))

-- two fully-pinned point writes at the SAME coordinate: no dimension pins them apart, so they
-- collide even though neither leaves any axis free. (The face-plus-point acceptance fixture I/J
-- shows the same machinery admitting a genuinely disjoint pair.)
def pointBase (r c : Int) : Stmt := .assign "dp" [.iterAt axR r, .iterAt axC c]
  { body := { terms := [{ factors := [] }] }, nonlin := .identity }
#guard rej2 [pointBase 0 0, pointBase 0 0] [okRecur2]
  == some (.scan (.baseWritesOverlap "sc2" "dp" 0 1))
-- ... and the same pair pinned apart on `r` is accepted (both still touch the `c = 0` boundary).
#guard rej2 [pointBase 0 0, pointBase 1 0] [okRecur2] == none

/-! ### 2.7 `ScanCompileError` — step causality (proposal §7.4)

Four distinct violations of `causalAdvancingRow`'s single row shape: a positive bias (look-ahead), a
coefficient other than `1` (scaled), a `1` at the WRONG context column (cross-axis), and a `1` at an
output-slice column rather than a context column (slice-dependent). -/

-- look-ahead: `S[l + 1]`
#guard rej [okBase] [.assign "S" [.iterNext axL]
      { body := { terms := [{ factors := [.read "S" [.shift axL 1]] }] }, nonlin := .identity }]
  == some (.scan (.stateReadNotCausal "sc" "S" 0 0 0))

-- scaled: `S[2l]`
#guard rej [okBase] [.assign "S" [.iterNext axL]
      { body := { terms := [{ factors := [.read "S" [.scale 2 axL]] }] }, nonlin := .identity }]
  == some (.scan (.stateReadNotCausal "sc" "S" 0 0 0))

-- cross-axis: `dp[c, r]` reads dimension 0 (whose advancing axis is `r`, context position 0) at the
-- OTHER axis's context position.
#guard rej2 [okBase2] [.assign "dp" [.iterNext axR, .iterNext axC]
      { body := { terms := [{ factors := [.read "dp" [.axis axC, .axis axR]] }] }
      , nonlin := .identity }]
  == some (.scan (.stateReadNotCausal "sc2" "dp" 0 0 0))

-- slice-dependent: the advancing dimension is addressed by an OUTPUT-slice axis (`j`), not by the
-- scan context, so the read is not a bounded look-back at all.
#guard rej [.assign "S" [.free axJ, .iterAt axL 0]
      { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }]
    [.assign "S" [.free axJ, .iterNext axL]
      { body := { terms := [{ factors := [.read "S" [.axis axJ, .axis axJ]] }] }
      , nonlin := .identity }]
  == some (.scan (.stateReadNotCausal "sc" "S" 0 0 0))

def winStmt (e : IdxExpr) : Stmt := .assign "S" [.iterNext axL]
  { body := { terms := [{ factors := [.read "S" [e]] }] }, nonlin := .identity }

#guard rej [okBase] [winStmt (.affine (-1) [(1, axL), (1, axJ)])] == none
#guard rej [okBase] [winStmt (.affine 0 [(1, axL), (-1, axJ)])] == none
#guard rej [okBase] [winStmt (.affine 0 [(1, axL), (1, axJ)])]
  == some (.scan (.stateReadNotCausal "sc" "S" 0 0 0))
#guard rej [okBase] [winStmt (.axis axJ)]
  == some (.scan (.stateReadNotCausal "sc" "S" 0 0 0))
#guard rej [okBase] [winStmt (.affine (-3) [(2, axL), (1, axJ)])]
  == some (.scan (.stateReadNotCausal "sc" "S" 0 0 0))
#guard rej [okBase] [winStmt (.shift axL (-1))] == none
#guard rej [okBase] [winStmt (.shift axL 1)]
  == some (.scan (.stateReadNotCausal "sc" "S" 0 0 0))

-- loop-axis-ignoring constant read `S[0]`: the advancing row has NO nonzero coefficient at all, so
-- it is not a look-back on the loop axis and its value depends on when the read happens. This is
-- the Jacobi/Gauss-Seidel discriminator `ScanTest.lean` Part 4 pins at the checker; here it is
-- rejected one layer earlier, at the source.
#guard rej [okBase] [.assign "S" [.iterNext axL]
      { body := { terms := [{ factors := [.read "S" [.const 0]] }] }, nonlin := .identity }]
  == some (.scan (.stateReadNotCausal "sc" "S" 0 0 0))

-- causality binds every step-block statement, not only the ones producing state results: a SCRATCH
-- statement reading the state ahead is rejected with the scratch statement's own index.
#guard rej [okBase]
    [ .assign "T" [] { body := { terms := [{ factors := [.read "S" [.shift axL 1]] }] }
                     , nonlin := .identity }
    , okRecur ]
  == some (.scan (.stateReadNotCausal "sc" "S" 0 0 0))

-- the term/factor locators are real positions, not placeholders: the offending read below sits at
-- term 1, factor 1.
#guard rej [okBase] [.assign "S" [.iterNext axL]
      { body := { terms :=
          [ { factors := [.read "X" [.axis axL]] }
          , { factors := [.read "X" [.axis axL], .read "S" [.shift axL 1]] } ] }
      , nonlin := .identity }]
  == some (.scan (.stateReadNotCausal "sc" "S" 0 1 1))

-- Source causality factor locator (predicate/mask parity thread): the SAME term-1 shape as the
-- fixture above, but with an Iverson predicate factor inserted IMMEDIATELY BEFORE the noncausal
-- state read. `compileScan`'s Phase-5 causality loop skips the `.iverson` factor yet keeps the
-- ORIGINAL all-factor index, so the noncausal `S[l + 1]` read now sits at all-factor index `fi = 2`
-- (not the filtered-read index `1`). The reported locator must therefore be `… "S" 0 1 2`: this is
-- the fixture that first EXERCISES the locator invariant with a real source Iverson, and a filtered-
-- read reindexing of the loop would (wrongly) report `1` here. Without the inserted Iverson the read
-- index and factor index coincide (they do in the donor above), so only an Iverson-bearing term can
-- separate them.
#guard rej [okBase] [.assign "S" [.iterNext axL]
      { body := { terms :=
          [ { factors := [.read "X" [.axis axL]] }
          , { factors := [ .read "X" [.axis axL]
                         , .iverson (.rel .eq (.embed (.const 0)) (.embed (.const 0)))
                         , .read "S" [.shift axL 1] ] } ] }
      , nonlin := .identity }]
  == some (.scan (.stateReadNotCausal "sc" "S" 0 1 2))

/-! ## Part 3: precedence

The first failure in the phase order `capability → input signature → shape → scan specialization`
wins, regardless of how many later phases the same program would also fail. -/

-- A multi-axis scan scatter (phase A) PLUS a missing input signature (phase B): the form rejection
-- wins before input/shape validation.
def emptySig : InputSignature := InputSignature.mk ({} : HashMap String TensorSignature)
def capabilityBeforeInputScatter : Stmt :=
  .scatter "S"
    [.affine (.affine 0 [(1, axJ), (1, axK2)]), .iterNext axL]
    { body := { terms := [{ factors := [.read "Missing" []] }] }, nonlin := .identity }
#guard causeOf (prepareEvalPlan
    (rejSchedRaw [okBase] [capabilityBeforeInputScatter]) emptySig)
  == some (.capability (.multiAxisScatterLhs "S: affine LHS slot"))

-- Valid syntax, an unsized scan axis (phase C/geometry-sizing) AND an orphan base (phase D pairing):
-- the shape failure wins, and the pairing failure is never reported. `axis l` — deliberately not
-- `iter l = 3` — leaves `l` with no pinned size, and no read constrains it.
def shapeBeforePairingSched : ScheduledProgram :=
  { decls := [.axis axL none]
  , stmts := [.scan "sc" [axL] [okBase] [] false]
  , env := {}, extNames := insert "S0" (∅ : Finset String)
  , explicitSizes := {} }
#guard causeOf (prepareEvalPlan (explicitF64Sched shapeBeforePairingSched) rejSig)
  == some (.shape (.unsizedAxis axL.uid (.scanIteration "l")))
-- and the SAME program with `l` pinned does report the pairing failure, proving the fixture above
-- is really about precedence and not about the pairing check being absent.
#guard rej [okBase] [] == some (.scan (.orphanBaseState "sc" "S"))

/-! ## Part 4: Thread 4 Task 4 — nonlinear scan source admission (accept path)

`compileScan` now admits and lowers unmasked pointwise/axiswise base/recurrence statements into the
`.assign → .pointwise`/`.axiswise` block-step chain. These fixtures pin that the compiled checked-Plan
output equals the value the legacy evaluator produces — the six values re-observed in
`papers/implementation_seeds/nonlinearity_route_fragments/nonlinear_scan_admission/OracleFixtureSeed.lean`
(§0.4 of this slice's plan). The value-bearing fixtures (4, 2/5, 11) run the whole pipeline through
`runPreparedDense`; the structural fixtures (1, 3, 12, 13) pin acceptance and the materialized shape
for shapes whose legacy value is not one of the pinned numbers. -/

def t4rhs (name : String) (idxs : List IdxExpr) (nonlin := Nonlin.identity) : RHSExpr :=
  { body := { terms := [{ factors := [.read name idxs] }] }, nonlin }
def t4rhs2 (a : String) (ai : List IdxExpr) (b : String) (bi : List IdxExpr)
    (nonlin := Nonlin.identity) : RHSExpr :=
  { body := { terms := [{ factors := [.read a ai, .read b bi] }] }, nonlin }

/-- Compile a source scan, run it through the checked Plan path (`runPreparedDense`), and assert the
    materialized output tensor approx-equals `expected`. Reports the real compile/run cause on
    failure rather than a bare `none`. -/
def t4run (name : String) (sched : ScheduledProgram) (inputs : HashMap String DenseTensor)
    (outName : String) (expected : DenseTensor) : Except String Unit :=
  match prepareEvalPlan (explicitF64Sched sched) (InputSignature.ofDenseInputs inputs) with
  | .error e => .error s!"{name}: expected acceptance, got {PlanCompileCause.render e.cause}"
  | .ok p =>
    match runPreparedDense p inputs with
    | .error f => .error s!"{name}: run failed: {repr f.cause}"
    | .ok report =>
      match report.env[outName]? with
      | none => .error s!"{name}: no materialized {outName}"
      | some tOut =>
          if DenseTensor.approxEq tOut expected then .ok ()
          else .error
            s!"{name}: got {repr tOut.shape}/{repr tOut.data}, expected {repr expected.shape}/{repr expected.data}"

/-- Compile a source scan, run it, and assert only the materialized output SHAPE (a structural
    acceptance check for shapes whose legacy value is not one of the pinned §0.4 numbers). -/
def t4shape (name : String) (sched : ScheduledProgram) (inputs : HashMap String DenseTensor)
    (outName : String) (expectedShape : List Nat) : Except String Unit :=
  match prepareEvalPlan (explicitF64Sched sched) (InputSignature.ofDenseInputs inputs) with
  | .error e => .error s!"{name}: expected acceptance, got {PlanCompileCause.render e.cause}"
  | .ok p =>
    match runPreparedDense p inputs with
    | .error f => .error s!"{name}: run failed: {repr f.cause}"
    | .ok report =>
      match report.env[outName]? with
      | none => .error s!"{name}: no materialized {outName}"
      | some tOut =>
          if tOut.shape == expectedShape then .ok ()
          else .error s!"{name}: got shape {repr tOut.shape}, expected {repr expectedShape}"

/-- Source→checked DIFFERENTIAL for a scan: `t4run`'s checked-path value check PLUS the legacy
    reference evaluator (`evalScheduled`) on the same source `ScheduledProgram`, both asserted to
    approx-equal `expected`. Used by Slice 5.3's masked-scan fixtures so "the checked masked
    reduction" and "the reference masked reduction" are two separate, both-asserted facts. -/
def t4diff (name : String) (sched : ScheduledProgram) (inputs : HashMap String DenseTensor)
    (outName : String) (expected : DenseTensor) : Except String Unit :=
  match t4run name sched inputs outName expected with
  | .error m => .error m
  | .ok _ =>
    match evalScheduledF64 sched inputs with
    | .error _ => .error s!"{name}: source (reference) eval failed"
    | .ok report =>
      match report.env[outName]? with
      | none => .error s!"{name}: source produced no {outName}"
      | some tOut =>
          if DenseTensor.approxEq tOut expected then .ok ()
          else .error
            s!"{name}: SOURCE got {repr tOut.shape}/{repr tOut.data}, expected {repr expected.data}"

/-! ### Fixture 4 — leading-axis pointwise scratch (value; = OracleFixtureSeed.fixture1)
`S[i,0]:=X[i]`; scratch `T[i]:=relu(S[i,l]·K[i])`; `S[i,l+1]:=T[i]`, `X=[-1,2]`, `K=[-2,3]`. -/
def p4i : AxisSpec := ⟨"i", 4141, .real⟩
def p4l : AxisSpec := ⟨"l", 4142, .nat⟩
def leadingPointwiseScratch : ScheduledProgram :=
  { decls := [.iter p4l 3]
  , stmts := [.scan "S" [p4l]
      [.assign "S" [.free p4i, .iterAt p4l 0] (t4rhs "X" [.axis p4i])]
      [ .assign "T" [.free p4i]
          (t4rhs2 "S" [.axis p4i, .axis p4l] "K" [.axis p4i] (.pointwise .relu))
      , .assign "S" [.free p4i, .iterNext p4l] (t4rhs "T" [.axis p4i]) ]
      false]
  , env := {}, extNames := {"X", "K"}
  , explicitSizes := ({} : HashMap UID Nat).insert p4l.uid 3 }
def leadingPointwiseScratchInputs : HashMap String DenseTensor :=
  (({} : HashMap String DenseTensor).insert "X" ⟨[2], #[-1, 2]⟩).insert "K" ⟨[2], #[-2, 3]⟩
def leadingPointwiseScratchCheck : Except String Unit :=
  t4run "T4.4 leadingPointwiseScratch" leadingPointwiseScratch leadingPointwiseScratchInputs "S"
    ⟨[2, 3], #[-1, 2, 0, 2, 6, 18]⟩
run_cmd match leadingPointwiseScratchCheck with | .ok _ => pure () | .error m => throwError m

/-! ### Fixtures 2 and 5 — interleaved axiswise (value; = OracleFixtureSeed.fixture2)
`S[l+1, i., m+1] := normalize(S[l,i,m])` over two iteration axes; marker `.freeNorm i` at LHS index 1,
strictly between iteration slots 0 and 2. `X=[1,3]`, both extents 3. The marker's non-leading LHS
position makes this the retained-axis-mapping locator (Task 1 mutation 2). -/
def p2l : AxisSpec := ⟨"l", 4121, .nat⟩
def p2i : AxisSpec := ⟨"i", 4122, .real⟩
def p2m : AxisSpec := ⟨"m", 4123, .nat⟩
def interleavedAxiswise : ScheduledProgram :=
  { decls := [.iter p2l 3, .iter p2m 3]
  , stmts := [.scan "S" [p2l, p2m]
      [.assign "S" [.iterAt p2l 0, .free p2i, .iterAt p2m 0] (t4rhs "X" [.axis p2i])]
      [.assign "S" [.iterNext p2l, .freeNorm p2i, .iterNext p2m]
        (t4rhs "S" [.axis p2l, .axis p2i, .axis p2m] (.axiswise .normalize none))]
      false]
  , env := {}, extNames := {"X"}
  , explicitSizes := (({} : HashMap UID Nat).insert p2l.uid 3).insert p2m.uid 3 }
def interleavedAxiswiseInputs : HashMap String DenseTensor :=
  ({} : HashMap String DenseTensor).insert "X" ⟨[2], #[1, 3]⟩
def interleavedAxiswiseCheck : Except String Unit :=
  t4run "T4.2/5 interleavedAxiswise" interleavedAxiswise interleavedAxiswiseInputs "S"
    ⟨[3, 2, 3], #[1, 0, 0, 3, 0, 0, 0, 0.25, 0, 0, 0.75, 0, 0, 0, 0.25, 0, 0, 0.75]⟩
run_cmd match interleavedAxiswiseCheck with | .ok _ => pure () | .error m => throwError m

/-! ### Fixture 11 — pointwise nonlinear base, linear recurrence (value; = OracleFixtureSeed.fixture4)
base `S[i,0] := relu(X[i])`, recurrence `S[i,l+1] := S[i,l]·A[i]`, `X=[-2,3]`, `A=[2,-1]`. The base's
preactivation (`relu(X)`) and result differ on the negative input: this is the
preactivation-vs-result locator (Task 1 mutation 1). -/
def p11i : AxisSpec := ⟨"i", 4111, .real⟩
def p11l : AxisSpec := ⟨"l", 4112, .nat⟩
def nonlinearBase : ScheduledProgram :=
  { decls := [.iter p11l 3]
  , stmts := [.scan "S" [p11l]
      [.assign "S" [.free p11i, .iterAt p11l 0] (t4rhs "X" [.axis p11i] (.pointwise .relu))]
      [.assign "S" [.free p11i, .iterNext p11l]
        (t4rhs2 "S" [.axis p11i, .axis p11l] "A" [.axis p11i])]
      false]
  , env := {}, extNames := {"X", "A"}
  , explicitSizes := ({} : HashMap UID Nat).insert p11l.uid 3 }
def nonlinearBaseInputs : HashMap String DenseTensor :=
  (({} : HashMap String DenseTensor).insert "X" ⟨[2], #[-2, 3]⟩).insert "A" ⟨[2], #[2, -1]⟩
def nonlinearBaseCheck : Except String Unit :=
  t4run "T4.11 nonlinearBase" nonlinearBase nonlinearBaseInputs "S" ⟨[2, 3], #[0, 0, 0, 3, -3, 3]⟩
run_cmd match nonlinearBaseCheck with | .ok _ => pure () | .error m => throwError m

/-! ### Fixture 1 — softmax recurrence, marker FIRST (local axis position 0; structural) -/
def p1l : AxisSpec := ⟨"l", 4101, .nat⟩
def p1j : AxisSpec := ⟨"j", 4102, .real⟩
def softmaxMarkerFirst : ScheduledProgram :=
  { decls := [.iter p1l 3]
  , stmts := [.scan "S" [p1l]
      [.assign "S" [.iterAt p1l 0, .free p1j] (t4rhs "X" [.axis p1j])]
      [.assign "S" [.iterNext p1l, .freeNorm p1j]
        (t4rhs "S" [.axis p1l, .axis p1j] (.axiswise .softmax none))]
      false]
  , env := {}, extNames := {"X"}
  , explicitSizes := ({} : HashMap UID Nat).insert p1l.uid 3 }
def softmaxMarkerFirstInputs : HashMap String DenseTensor :=
  ({} : HashMap String DenseTensor).insert "X" ⟨[2], #[1, 3]⟩
def softmaxMarkerFirstCheck : Except String Unit :=
  t4shape "T4.1 softmaxMarkerFirst" softmaxMarkerFirst softmaxMarkerFirstInputs "S" [3, 2]
run_cmd match softmaxMarkerFirstCheck with | .ok _ => pure () | .error m => throwError m

/-! ### Fixture 3 — normalize recurrence, marker LAST among several local axes (structural) -/
def p3l : AxisSpec := ⟨"l", 4131, .nat⟩
def p3a : AxisSpec := ⟨"a", 4132, .real⟩
def p3j : AxisSpec := ⟨"j", 4133, .real⟩
def normalizeMarkerLast : ScheduledProgram :=
  { decls := [.iter p3l 3]
  , stmts := [.scan "S" [p3l]
      [.assign "S" [.iterAt p3l 0, .free p3a, .free p3j] (t4rhs "X" [.axis p3a, .axis p3j])]
      [.assign "S" [.iterNext p3l, .free p3a, .freeNorm p3j]
        (t4rhs "S" [.axis p3l, .axis p3a, .axis p3j] (.axiswise .normalize none))]
      false]
  , env := {}, extNames := {"X"}
  , explicitSizes := ({} : HashMap UID Nat).insert p3l.uid 3 }
def normalizeMarkerLastInputs : HashMap String DenseTensor :=
  ({} : HashMap String DenseTensor).insert "X" ⟨[2, 2], #[1, 3, 2, 4]⟩
def normalizeMarkerLastCheck : Except String Unit :=
  t4shape "T4.3 normalizeMarkerLast" normalizeMarkerLast normalizeMarkerLastInputs "S" [3, 2, 2]
run_cmd match normalizeMarkerLastCheck with | .ok _ => pure () | .error m => throwError m

/-! ### Fixture 12 — nonlinear base over a 2-D free face plus point override (structural) -/
def p12i : AxisSpec := ⟨"i", 4151, .real⟩
def p12j : AxisSpec := ⟨"j", 4152, .real⟩
def p12l : AxisSpec := ⟨"l", 4153, .nat⟩
def nonlinearBaseFace : ScheduledProgram :=
  { decls := [.iter p12l 3]
  , stmts := [.scan "S" [p12l]
      [.assign "S" [.free p12i, .free p12j, .iterAt p12l 0]
        (t4rhs "X" [.axis p12i, .axis p12j] (.pointwise .relu))]
      [.assign "S" [.free p12i, .free p12j, .iterNext p12l]
        (t4rhs2 "S" [.axis p12i, .axis p12j, .axis p12l] "A" [.axis p12i])]
      false]
  , env := {}, extNames := {"X", "A"}
  , explicitSizes := ({} : HashMap UID Nat).insert p12l.uid 3 }
def nonlinearBaseFaceInputs : HashMap String DenseTensor :=
  (({} : HashMap String DenseTensor).insert "X" ⟨[2, 2], #[-1, 2, 3, -4]⟩).insert "A" ⟨[2], #[1, 1]⟩
def nonlinearBaseFaceCheck : Except String Unit :=
  t4shape "T4.12 nonlinearBaseFace" nonlinearBaseFace nonlinearBaseFaceInputs "S" [2, 2, 3]
run_cmd match nonlinearBaseFaceCheck with | .ok _ => pure () | .error m => throwError m

/-! ### Fixture 13 — axiswise nonlinear base, linear recurrence (structural) -/
def p13i : AxisSpec := ⟨"i", 4161, .real⟩
def p13l : AxisSpec := ⟨"l", 4162, .nat⟩
def axiswiseBase : ScheduledProgram :=
  { decls := [.iter p13l 3]
  , stmts := [.scan "S" [p13l]
      [.assign "S" [.freeNorm p13i, .iterAt p13l 0] (t4rhs "X" [.axis p13i] (.axiswise .normalize none))]
      [.assign "S" [.free p13i, .iterNext p13l]
        (t4rhs2 "S" [.axis p13i, .axis p13l] "A" [.axis p13i])]
      false]
  , env := {}, extNames := {"X", "A"}
  , explicitSizes := ({} : HashMap UID Nat).insert p13l.uid 3 }
def axiswiseBaseInputs : HashMap String DenseTensor :=
  (({} : HashMap String DenseTensor).insert "X" ⟨[2], #[1, 3]⟩).insert "A" ⟨[2], #[2, -1]⟩
def axiswiseBaseCheck : Except String Unit :=
  t4shape "T4.13 axiswiseBase" axiswiseBase axiswiseBaseInputs "S" [2, 3]
run_cmd match axiswiseBaseCheck with | .ok _ => pure () | .error m => throwError m

/-! ## Part 5: Thread 4 Task 4 — soundness matrix (publication/dependency + negative/write-safety)

Task 2 of the slice plan. The publication/dependency fixtures (6-10) pin that preactivations are
never published or state-written and that a nonlinear step's dependency wiring is correct; the
negative fixtures (14-19) pin that masked axiswise, an inconsistent `.freeNorm` marker, a `.freeNorm`
on a context axis, and a preactivation write source are all rejected at their named constructor. -/

/-- Compile a source scan and return its failure cause (`none` if accepted, itself a fixture failure
    for the negative cases). -/
def t4cause (sched : ScheduledProgram) (inputs : HashMap String DenseTensor) : Option PlanCompileCause :=
  causeOf (prepareEvalPlan (explicitF64Sched sched) (InputSignature.ofDenseInputs inputs))

/-! ### Fixture 6 — nonlinear scratch consumed by a later scratch (= OracleFixtureSeed.fixture5)
`T := relu(S[l]·A[l])`; `U := T·B[l]`; `S[l+1] := U`, `X=1`, `A=[2,-3,4]`, `B=[3,2,1]` ⇒ `S=[1,6,0]`.
Value plus the publication structural fact: only the state result is a block output; `T`/`U` are
internal (never materialized, never block outputs). -/
def p6l : AxisSpec := ⟨"l", 4601, .nat⟩
def scratchToScratchToState : ScheduledProgram :=
  { decls := [.iter p6l 3]
  , stmts := [.scan "S" [p6l]
      [.assign "S" [.iterAt p6l 0] (t4rhs "X" [])]
      [ .assign "T" [] (t4rhs2 "S" [.axis p6l] "A" [.axis p6l] (.pointwise .relu))
      , .assign "U" [] (t4rhs2 "T" [] "B" [.axis p6l])
      , .assign "S" [.iterNext p6l] (t4rhs "U" []) ]
      false]
  , env := {}, extNames := {"X", "A", "B"}
  , explicitSizes := ({} : HashMap UID Nat).insert p6l.uid 3 }
def scratchToScratchToStateInputs : HashMap String DenseTensor :=
  ((({} : HashMap String DenseTensor).insert "X" ⟨[], #[1]⟩).insert
    "A" ⟨[3], #[2, -3, 4]⟩).insert "B" ⟨[3], #[3, 2, 1]⟩
def fixture6Check : Except String Unit :=
  t4run "T4.6 scratchToScratchToState" scratchToScratchToState scratchToScratchToStateInputs "S"
    ⟨[3], #[1, 6, 0]⟩
run_cmd match fixture6Check with | .ok _ => pure () | .error m => throwError m
-- publication: `T`/`U` are neither materialized names nor step-block outputs; only `S`'s result is.
def fixture6Publication : Except String Unit :=
  withPrepared "T4.6 publication" scratchToScratchToState scratchToScratchToStateInputs (fun p => do
    match scanAt p 0 with
    | none => .error "T4.6: step 0 is not a scan"
    | some s => do
        expectEq "T4.6: materialized names" (p.bindings.materializedNames.map (·.name)) #["S"]
        expectEq "T4.6: step block output count" s.stepBlock.outputs.size 1)
run_cmd match fixture6Publication with | .ok _ => pure () | .error m => throwError m

/-! ### Fixture 7 — nonlinear scratch consumed by a state (clone fixture 6, drop the second scratch)
`T := relu(S[l]·A[l])`; `S[l+1] := T`, same inputs ⇒ `S=[1,2,0]`. -/
def p7l : AxisSpec := ⟨"l", 4701, .nat⟩
def scratchToState : ScheduledProgram :=
  { decls := [.iter p7l 3]
  , stmts := [.scan "S" [p7l]
      [.assign "S" [.iterAt p7l 0] (t4rhs "X" [])]
      [ .assign "T" [] (t4rhs2 "S" [.axis p7l] "A" [.axis p7l] (.pointwise .relu))
      , .assign "S" [.iterNext p7l] (t4rhs "T" []) ]
      false]
  , env := {}, extNames := {"X", "A"}
  , explicitSizes := ({} : HashMap UID Nat).insert p7l.uid 3 }
def scratchToStateInputs : HashMap String DenseTensor :=
  (({} : HashMap String DenseTensor).insert "X" ⟨[], #[1]⟩).insert "A" ⟨[3], #[2, -3, 4]⟩
def fixture7Check : Except String Unit :=
  t4run "T4.7 scratchToState" scratchToState scratchToStateInputs "S" ⟨[3], #[1, 2, 0]⟩
run_cmd match fixture7Check with | .ok _ => pure () | .error m => throwError m

/-! ### Fixture 8 — persistent state's own nonlinear recurrence (base + recurrence writes)
`S[j,0]:=X[j]`; `S[j,l+1] := relu(S[j,l]·A[j])`, `X=[1]`, `A=[-1]`, extent 2 ⇒ `S=[1,0]`. -/
def p8j : AxisSpec := ⟨"j", 4811, .real⟩
def p8l : AxisSpec := ⟨"l", 4812, .nat⟩
def persistentNonlinRecur : ScheduledProgram :=
  { decls := [.iter p8l 2]
  , stmts := [.scan "S" [p8l]
      [.assign "S" [.free p8j, .iterAt p8l 0] (t4rhs "X" [.axis p8j])]
      [.assign "S" [.free p8j, .iterNext p8l]
        (t4rhs2 "S" [.axis p8j, .axis p8l] "A" [.axis p8j] (.pointwise .relu))]
      false]
  , env := {}, extNames := {"X", "A"}
  , explicitSizes := ({} : HashMap UID Nat).insert p8l.uid 2 }
def persistentNonlinRecurInputs : HashMap String DenseTensor :=
  (({} : HashMap String DenseTensor).insert "X" ⟨[1], #[1]⟩).insert "A" ⟨[1], #[-1]⟩
def fixture8Check : Except String Unit :=
  t4run "T4.8 persistentNonlinRecur" persistentNonlinRecur persistentNonlinRecurInputs "S"
    ⟨[1, 2], #[1, 0]⟩
run_cmd match fixture8Check with | .ok _ => pure () | .error m => throwError m

/-! ### Fixture 9 — coupled linear/nonlinear states (= EvalExamplesTest example 5)
`G[j,0]:=X`; `G[j,l+1]:=relu(G·W_G + H·U)`; `H[j,0]:=Y`; `H[j,l+1]:=relu(H·W_H + G·V)`, all weights
`[[1]]`, `X=[1]`, `Y=[2]` ⇒ `G=[1,3,6]`, `H=[2,3,6]`. -/
def cj : AxisSpec := ⟨"j", 4911, .real⟩
def ck : AxisSpec := ⟨"k", 4912, .real⟩
def cl : AxisSpec := ⟨"l", 4913, .nat⟩
def coupledScan : ScheduledProgram :=
  { decls := [.iter cl 3]
  , stmts := [.scan "G" [cl]
      [ .assign "G" [.free cj, .iterAt cl 0] (t4rhs "X" [.axis cj])
      , .assign "H" [.free cj, .iterAt cl 0] (t4rhs "Y" [.axis cj]) ]
      [ .assign "G" [.free cj, .iterNext cl]
          { body := { terms :=
              [ { factors := [.read "G" [.axis cj, .axis cl], .read "W_G" [.axis cj, .axis ck]] }
              , { factors := [.read "H" [.axis cj, .axis cl], .read "U" [.axis cj, .axis ck]] } ] }
          , nonlin := .pointwise .relu }
      , .assign "H" [.free cj, .iterNext cl]
          { body := { terms :=
              [ { factors := [.read "H" [.axis cj, .axis cl], .read "W_H" [.axis cj, .axis ck]] }
              , { factors := [.read "G" [.axis cj, .axis cl], .read "V" [.axis cj, .axis ck]] } ] }
          , nonlin := .pointwise .relu } ]
      false]
  , env := {}
  , extNames := insert "X" (insert "Y" (insert "W_G" (insert "U" (insert "W_H"
      (insert "V" (∅ : Finset String))))))
  , explicitSizes := ({} : HashMap UID Nat).insert cl.uid 3 }
def coupledScanInputs : HashMap String DenseTensor :=
  ((((((({} : HashMap String DenseTensor).insert "X" ⟨[1], #[1]⟩).insert "Y" ⟨[1], #[2]⟩).insert
    "W_G" ⟨[1, 1], #[1]⟩).insert "U" ⟨[1, 1], #[1]⟩).insert "W_H" ⟨[1, 1], #[1]⟩).insert
    "V" ⟨[1, 1], #[1]⟩)
def fixture9CheckG : Except String Unit :=
  t4run "T4.9 coupled G" coupledScan coupledScanInputs "G" ⟨[1, 3], #[1, 3, 6]⟩
def fixture9CheckH : Except String Unit :=
  t4run "T4.9 coupled H" coupledScan coupledScanInputs "H" ⟨[1, 3], #[2, 3, 6]⟩
run_cmd match fixture9CheckG with | .ok _ => pure () | .error m => throwError m
run_cmd match fixture9CheckH with | .ok _ => pure () | .error m => throwError m

/-! ### Fixture 10 — exact capture order after a nonlinear logical statement
`T := relu(S[l]·A[l])`; `S[l+1] := T·C[l]` — the external `C` is read in the statement AFTER the
nonlinear `T`. The step-block captures must be `S` (state), then `A`, then `C` in source order; a
capture set derived out of order (mutation 6) reorders them. -/
def p10l : AxisSpec := ⟨"l", 41001, .nat⟩
def captureOrderScan : ScheduledProgram :=
  { decls := [.iter p10l 3]
  , stmts := [.scan "S" [p10l]
      [.assign "S" [.iterAt p10l 0] (t4rhs "X" [])]
      [ .assign "T" [] (t4rhs2 "S" [.axis p10l] "A" [.axis p10l] (.pointwise .relu))
      , .assign "S" [.iterNext p10l] (t4rhs2 "T" [] "C" [.axis p10l]) ]
      false]
  , env := {}, extNames := insert "X" (insert "A" (insert "C" (∅ : Finset String)))
  , explicitSizes := ({} : HashMap UID Nat).insert p10l.uid 3 }
def captureOrderInputs : HashMap String DenseTensor :=
  ((({} : HashMap String DenseTensor).insert "X" ⟨[], #[1]⟩).insert "A" ⟨[3], #[2, -3, 4]⟩).insert
    "C" ⟨[3], #[1, 1, 1]⟩
def fixture10Check : Except String Unit :=
  withPrepared "T4.10 captureOrder" captureOrderScan captureOrderInputs (fun p => do
    match scanAt p 0 with
    | none => .error "T4.10: step 0 is not a scan"
    | some s =>
        expectEq "T4.10: step capture sources"
          (s.stepCaptures.map (·.source)) #[.state 0, .external 1, .external 2])
run_cmd match fixture10Check with | .ok _ => pure () | .error m => throwError m

/-! ### Fixtures 14-15 — masked axiswise scan (Slice 5.3: rejection → ACCEPT + value)

Formerly negative (`maskedAxiswiseNotSupported`); Slice 5.3 lowers a scan-block mask through
`lowerMaskPredicate` (local NON-SEEDED output basis, empty pins; exception: a step-aware mask over
the statement's own scan axis takes the live step coordinate, see the step-mask pins) so both are now accepted and
value-checked, source→checked differential. Both `t4mask`s below are trivially true, so the value
equals the unmasked reduction — what they pin is that a masked base / masked recurrence COMPILES and
RUNS through the checked path (mask width check, non-seeded basis) and agrees with the reference. -/

def t4mask : BoolExpr := .rel .eq (.embed (.const 0)) (.embed (.const 0))

/-- Fixture 14 — masked axiswise BASE, now accepted. `normalize(where 0=0)(X)` over `i`, then
    `S[i,l+1] := S[i,l]·A[i]`. `X=[1,3]`→base `normalize([1,3])=[0.25,0.75]`; `A=[2,-1]` ⇒ history
    (row-major `S[i][l]`) `[0.25,0.5,1.0, 0.75,-0.75,0.75]`. -/
def p14i : AxisSpec := ⟨"i", 41401, .real⟩
def p14l : AxisSpec := ⟨"l", 41402, .nat⟩
def maskedAxiswiseBase : ScheduledProgram :=
  { decls := [.iter p14l 3]
  , stmts := [.scan "S" [p14l]
      [.assign "S" [.freeNorm p14i, .iterAt p14l 0]
        (t4rhs "X" [.axis p14i] (.axiswise .normalize (some t4mask)))]
      [.assign "S" [.free p14i, .iterNext p14l]
        (t4rhs2 "S" [.axis p14i, .axis p14l] "A" [.axis p14i])]
      false]
  , env := {}, extNames := {"X", "A"}
  , explicitSizes := ({} : HashMap UID Nat).insert p14l.uid 3 }
def maskedAxiswiseBaseInputs : HashMap String DenseTensor :=
  (({} : HashMap String DenseTensor).insert "X" ⟨[2], #[1, 3]⟩).insert "A" ⟨[2], #[2, -1]⟩
def maskedAxiswiseBaseCheck : Except String Unit :=
  t4diff "T5.3 maskedAxiswiseBase" maskedAxiswiseBase maskedAxiswiseBaseInputs "S"
    ⟨[2, 3], #[0.25, 0.5, 1.0, 0.75, -0.75, 0.75]⟩
run_cmd match maskedAxiswiseBaseCheck with | .ok _ => pure () | .error m => throwError m

/-- Fixture 15 — masked axiswise RECURRENCE, now accepted. `S[l+1,i] := normalize(where 0=0)(S[l,i])`
    over `i`; `S[0]=X=[1,3]` ⇒ history (row-major `S[l][i]`) `[1,3, 0.25,0.75, 0.25,0.75]`. -/
def p15i : AxisSpec := ⟨"i", 41501, .real⟩
def p15l : AxisSpec := ⟨"l", 41502, .nat⟩
def maskedAxiswiseRecur : ScheduledProgram :=
  { decls := [.iter p15l 3]
  , stmts := [.scan "S" [p15l]
      [.assign "S" [.iterAt p15l 0, .free p15i] (t4rhs "X" [.axis p15i])]
      [.assign "S" [.iterNext p15l, .freeNorm p15i]
        (t4rhs "S" [.axis p15l, .axis p15i] (.axiswise .normalize (some t4mask)))]
      false]
  , env := {}, extNames := {"X"}
  , explicitSizes := ({} : HashMap UID Nat).insert p15l.uid 3 }
def maskedAxiswiseRecurInputs : HashMap String DenseTensor :=
  ({} : HashMap String DenseTensor).insert "X" ⟨[2], #[1, 3]⟩
def maskedAxiswiseRecurCheck : Except String Unit :=
  t4diff "T5.3 maskedAxiswiseRecur" maskedAxiswiseRecur maskedAxiswiseRecurInputs "S"
    ⟨[3, 2], #[1, 3, 0.25, 0.75, 0.25, 0.75]⟩
run_cmd match maskedAxiswiseRecurCheck with | .ok _ => pure () | .error m => throwError m

/-! ### Fixture — Seeded-axis step-aware mask (Slice 5.3 fixture, restated for step-aware masks)

The recurrence donor (fixture 15) with `where l = 0`. `l` is the SEEDED scan axis (`.iterNext`), so
it is absent from the mask's output basis `[i]`; the step statement's mask reads the LIVE step
coordinate instead (`lowerMaskPredicate` appends the context uids, `maskContextRank = 1`; the
reference passes the step seed as `maskContext`). Hence `l = 0` is TRUE at step `l = 0` (row 1 =
`normalize([1,3]) = [0.25,0.75]`) and FALSE at step `l = 1`, all-masking that step's row → zeros:
`[1,3,0.25,0.75,0,0]`. The former coordinate-0 reading kept `l = 0` true at EVERY step and gave
`[1,3,0.25,0.75,0.25,0.75]` (fixture 15's unmasked value) instead. -/
def p9i : AxisSpec := ⟨"i", 41901, .real⟩
def p9l : AxisSpec := ⟨"l", 41902, .nat⟩
def seededAxisZeroMask : BoolExpr := .rel .eq (.embed (.axis p9l)) (.embed (.const 0))
def seededAxisZero : ScheduledProgram :=
  { decls := [.iter p9l 3]
  , stmts := [.scan "S" [p9l]
      [.assign "S" [.iterAt p9l 0, .free p9i] (t4rhs "X" [.axis p9i])]
      [.assign "S" [.iterNext p9l, .freeNorm p9i]
        (t4rhs "S" [.axis p9l, .axis p9i] (.axiswise .normalize (some seededAxisZeroMask)))]
      false]
  , env := {}, extNames := {"X"}
  , explicitSizes := ({} : HashMap UID Nat).insert p9l.uid 3 }
def seededAxisZeroInputs : HashMap String DenseTensor :=
  ({} : HashMap String DenseTensor).insert "X" ⟨[2], #[1, 3]⟩
-- Expected value independently simulated in `papers/step_mask_files/expected_step_mask.py`
-- (entry `seededAxisZero`, plain Python).
def seededAxisZeroCheck : Except String Unit :=
  t4diff "T5.3 seededAxisZero" seededAxisZero seededAxisZeroInputs "S"
    ⟨[3, 2], #[1, 3, 0.25, 0.75, 0, 0]⟩
run_cmd match seededAxisZeroCheck with | .ok _ => pure () | .error m => throwError m

/-! ### Plan-level step-aware mask pins (hand-built, no source)

`maskContextRank` is checked against the enclosing context: 0 or the WHOLE block context, nothing
else; a top-level node has context rank 0. A block axiswise mask of rank `contextShape.size` reads
the block's live `ctx` appended after the tensor coordinate. -/

-- Block: `Y[o] := X[ctx,o]` (`BlockTest.stepBlock`'s assignment), then `softmax` over `o` masked by
-- `o ≤ ctx`. Mask leaves are `shape.size + 1 = 2` wide over `[o, ctx]`.
def smSigs (dt : ScalarDType) : Array TensorSignature :=
  #[{ shape := #[2,3], dtype := dt }, { shape := #[3], dtype := dt }, { shape := #[3], dtype := dt }]
def smRead : ReadPlan :=
  { sourceSlot := 0, map := { coeffs := #[#[1,0], #[0,1]], «bias» := #[0,0] }
  , sourceShape := #[2,3], oobPolicy := .zeroPad }
def smAssign : AssignPlan :=
  { contextShape := #[2], destinationSlot := 1, outputShape := #[3]
  , terms := #[{ iterationShape := #[2,3], contextPos := #[0], outputPos := #[1], reductionPos := #[]
               , factors := #[.read smRead] }]
  , algebra := admittedAlgebra }
def smMask : PosBoolExpr := .rel .le (.affine ⟨#[1,0], 0⟩) (.affine ⟨#[0,1], 0⟩)
def smAxiswise (rank : Nat) : RawAxiswisePlan :=
  { sourceSlot := 1, destinationSlot := 2, shape := #[3], axisPos := 0, fn := .softmax
  , mask := some (match rank with
      | 0 => .rel .le (.affine ⟨#[1], 0⟩) (.affine ⟨#[0], 0⟩)
      | 2 => .rel .le (.affine ⟨#[1,0,0], 0⟩) (.affine ⟨#[0,1,0], 0⟩)
      | _ => smMask)
  , maskContextRank := rank }
def smBlock (dt : ScalarDType) (rank : Nat) : RawPlanBlock :=
  { contextShape := #[2], tensorSigs := smSigs dt, inputs := #[0]
  , steps := #[.assign (if dt == .f32 then { smAssign with algebra := admittedAlgebraF32 } else smAssign),
      .axiswise (smAxiswise rank)], outputs := #[2] }

-- (a) rank mismatch: block context rank 1, mask rank 2 → refused with both ranks; a top-level node
-- (context rank 0, `checkAxiswise`'s default, the `EvalPlan` caller) refuses rank 1.
#guard match checkPlanBlock (smBlock .f64 2) with
  | .error (.nonlin 1 (.maskContextRankMismatch 1 2)) => true
  | _ => false
#guard match checkAxiswise (smSigs .f64) (smAxiswise 1) with
  | .error (.maskContextRankMismatch 0 1) => true
  | _ => false
-- accept neighbours: rank 0 and rank = context rank.
#guard (checkPlanBlock (smBlock .f64 0)).toOption.isSome
#guard (checkPlanBlock (smBlock .f64 1)).toOption.isSome

-- (a') a plan with NO mask reads no context, so its rank must be 0: in a block of context rank 1 a
-- maskless step with rank 1 passes the `0 ∨ contextRank` test, and is refused by the maskless arm
-- with expected rank 0. (At top level the first test already refuses it, so only a block pins the
-- maskless arm.) Accept neighbour: the same maskless step at rank 0.
def smMaskless (rank : Nat) : RawPlanBlock :=
  { smBlock .f64 0 with
    steps := #[.assign smAssign, .axiswise { smAxiswise 0 with mask := none, maskContextRank := rank }] }
#guard match checkPlanBlock (smMaskless 1) with
  | .error (.nonlin 1 (.maskContextRankMismatch 0 1)) => true
  | _ => false
#guard (checkPlanBlock (smMaskless 0)).toOption.isSome

-- (b) the live ctx decides the mask. `X = [[1,2,3],[4,5,6]]`. ctx=0: `o ≤ 0` keeps only `o=0` →
-- `[1,0,0]`. ctx=1: `o ≤ 1` keeps `[4,5]` → `[1/(1+e), e/(1+e), 0]`. Reading ctx as 0 at ctx=1 would
-- give `[1,0,0]` again. Values cross-checked by `papers/step_mask_files/expected_step_mask.py`.
def smX : DenseTensor := { shape := [2,3], data := #[1,2,3,4,5,6] }
def smAt1 : Array Float := #[0.2689414213699951, 0.7310585786300049, 0]
def smApprox (a b : Array Float) (tol : Float) : Bool :=
  a.size == b.size && (a.zip b).all (fun (x, y) => (x - y).abs ≤ tol)
run_cmd do
  match checkPlanBlock (smBlock .f64 1) with
  | .error e => throwError s!"step-aware block rejected: {repr e}"
  | .ok c =>
      match runDenseBlock c [0] #[smX], runDenseBlock c [1] #[smX] with
      | .ok s0, .ok s1 =>
          unless smApprox s0[2]!.data #[1, 0, 0] 1e-12 && smApprox s1[2]!.data smAt1 1e-12 do
            throwError s!"step-aware block: ctx0 {repr s0[2]!.data}, ctx1 {repr s1[2]!.data}"
      | _, _ => throwError "step-aware block: run failed"
  -- binary32 sibling: same block retagged f32, same answer to binary32 rounding.
  match checkPlanBlockF32 (smBlock .f32 1) with
  | .error e => throwError s!"step-aware f32 block rejected: {repr e}"
  | .ok c =>
      let x32 : DenseTensor32 := { shape := [2,3], data := smX.data.map Float.toFloat32 }
      match runDenseBlock32 c [0] #[x32], runDenseBlock32 c [1] #[x32] with
      | .ok s0, .ok s1 =>
          let d0 := s0[2]!.data.map Float32.toFloat
          let d1 := s1[2]!.data.map Float32.toFloat
          unless smApprox d0 #[1, 0, 0] 1e-7 && smApprox d1 smAt1 1e-7 do
            throwError s!"step-aware f32 block: ctx0 {repr d0}, ctx1 {repr d1}"
      | _, _ => throwError "step-aware f32 block: run failed"

/-! (c) Base parity. A base mask over its pinned scan axis is refused at the source; a hand-built
schedule can only pin a base at the BOUNDARY literal 0 (a base at literal 1 is refused by the plan
compiler, `baseWriteNotAtBoundary`, pinned here), and at 0 "reads 0" and "reads the literal" coincide.
So the only distinguishing base case is unreachable on the plan. -/
def pbi : AxisSpec := ⟨"i", 41951, .real⟩
def pbl : AxisSpec := ⟨"l", 41952, .nat⟩
def baseParityMask : BoolExpr := .rel .eq (.embed (.axis pbl)) (.embed (.const 0))
def baseParity : ScheduledProgram :=
  { decls := [.iter pbl 3]
  , stmts := [.scan "S" [pbl]
      [.assign "S" [.iterAt pbl 1, .freeNorm pbi]
        (t4rhs "X" [.axis pbi] (.axiswise .normalize (some baseParityMask)))]
      [.assign "S" [.iterNext pbl, .free pbi] (t4rhs "S" [.axis pbl, .axis pbi])]
      false]
  , env := {}, extNames := {"X"}
  , explicitSizes := ({} : HashMap UID Nat).insert pbl.uid 3 }
def baseParityInputs : HashMap String DenseTensor :=
  ({} : HashMap String DenseTensor).insert "X" ⟨[2], #[1, 3]⟩
-- Only the REFUSAL is pinned (no value exists to compare: the plan refuses before running).
run_cmd do
  let sig := InputSignature.ofDenseInputs baseParityInputs
  match prepareEvalPlan (explicitF64Sched baseParity) sig with
  | .ok _ => throwError "base parity: a base at literal 1 was unexpectedly accepted"
  | .error e =>
      let msg := PlanCompileCause.render e.cause
      unless (msg.splitOn "baseWriteNotAtBoundary").length > 1 do
        throwError s!"base parity: wrong refusal {msg}"

/-! ### Fixture — Eliminated `.free` scan coordinate (Slice 5.3, template6-derived)

A `c`-scan whose base reduces over a SEPARATE `.freeNorm i` while retaining a non-seeded `.free r`,
with base mask `where r ≠ 0`. `r` is NOT the reduction axis, yet it is a non-seeded output axis, so
it keeps its own column in the mask basis `[r, i]` and the mask sees its ACTUAL coordinate. With
`Z=[[1,3],[2,6]]`: the `r=0` face is all-masked (`0≠0` false) → zeros; the `r=1` face includes and
`normalize([2,6])=[0.25,0.75]`. The recurrence copies each `c=0` face forward to `c=1`. Substituting
0 for `r`'s coordinate during lowering (mutation 5) would all-mask the `r=1` face too → all zeros. -/
def p10r : AxisSpec := ⟨"r", 42010, .nat⟩
def p10i : AxisSpec := ⟨"i", 42011, .real⟩
def p10c : AxisSpec := ⟨"c", 42012, .nat⟩
def elimFreeMask : BoolExpr := .rel .ne (.embed (.axis p10r)) (.embed (.const 0))
def eliminatedFree : ScheduledProgram :=
  { decls := [.iter p10c 2]
  , stmts := [.scan "G" [p10c]
      [.assign "G" [.free p10r, .freeNorm p10i, .iterAt p10c 0]
        (t4rhs "Z" [.axis p10r, .axis p10i] (.axiswise .normalize (some elimFreeMask)))]
      [.assign "G" [.free p10r, .free p10i, .iterNext p10c]
        (t4rhs "G" [.axis p10r, .axis p10i, .axis p10c])]
      false]
  , env := {}, extNames := {"Z"}
  , explicitSizes := ((({} : HashMap UID Nat).insert p10r.uid 2).insert p10i.uid 2).insert p10c.uid 2 }
def eliminatedFreeInputs : HashMap String DenseTensor :=
  ({} : HashMap String DenseTensor).insert "Z" ⟨[2,2], #[1, 3, 2, 6]⟩
def eliminatedFreeCheck : Except String Unit :=
  t4diff "T5.3 eliminatedFree" eliminatedFree eliminatedFreeInputs "G"
    ⟨[2, 2, 2], #[0, 0, 0, 0, 0.25, 0.25, 0.75, 0.75]⟩
run_cmd match eliminatedFreeCheck with | .ok _ => pure () | .error m => throwError m

/-! ### Fixture — Eliminated `.freeNorm` scan coordinate (Slice 5.3, exact source)

`iter r = 2, c = 2; tensor Z(r); G[r., 0] := normalize(where r ≠ 0)(Z[r]); G[r+1, c+1] := G[r, c]`,
`Z=[1,3]`. Here the ELIMINATED (reduction, `.freeNorm`) axis `r` is itself the mask's only basis
axis: `normalize(where r≠0)` over `r` excludes `r=0` and keeps `r=1` (`Z=3`) ⇒ base column
`G[:,0]=[0,1]`; the diagonal recurrence copies `G[0,0]→G[1,1]`. Source == checked == hand-expected
`[0,0,1,0]` (shape `[2,2]`). Zeroing `r`'s coordinate during lowering (mutation 6) makes `r≠0` false
everywhere → all-masked → `G[:,0]=[0,0]` → all zeros. Pinned HERE, NOT by the Task 5.4 oracle. -/
def p11r : AxisSpec := ⟨"r", 42110, .nat⟩
def p11rNorm : AxisSpec := { p11r with kind := .real }
def p11c : AxisSpec := ⟨"c", 42111, .nat⟩
def elimFreeNormMask : BoolExpr := .rel .ne (.embed (.axis p11r)) (.embed (.const 0))
def eliminatedFreeNorm : ScheduledProgram :=
  { decls := [.iter p11r 2, .iter p11c 2]
  , stmts := [.scan "G" [p11r, p11c]
      [.assign "G" [.freeNorm p11rNorm, .iterAt p11c 0]
        (t4rhs "Z" [.axis p11r] (.axiswise .normalize (some elimFreeNormMask)))]
      [.assign "G" [.iterNext p11r, .iterNext p11c]
        (t4rhs "G" [.axis p11r, .axis p11c])]
      false]
  , env := {}, extNames := {"Z"}
  , explicitSizes := (({} : HashMap UID Nat).insert p11r.uid 2).insert p11c.uid 2 }
def eliminatedFreeNormInputs : HashMap String DenseTensor :=
  ({} : HashMap String DenseTensor).insert "Z" ⟨[2], #[1, 3]⟩
def eliminatedFreeNormCheck : Except String Unit :=
  t4diff "T5.3 eliminatedFreeNorm" eliminatedFreeNorm eliminatedFreeNormInputs "G"
    ⟨[2, 2], #[0, 0, 1, 0]⟩
run_cmd match eliminatedFreeNormCheck with | .ok _ => pure () | .error m => throwError m

/-! ### Negative fixtures 16-19 -/

/-- Fixture 16 — `.freeNorm` marker on a `.pointwise` statement (inconsistent): rejected as
    `unmarkedReductionAxis` at `resolveNonlinAxis`. -/
def p16l : AxisSpec := ⟨"l", 41601, .nat⟩
def p16j : AxisSpec := ⟨"j", 41602, .real⟩
def freeNormPointwise : ScheduledProgram :=
  { decls := [.iter p16l 3]
  , stmts := [.scan "S" [p16l]
      [.assign "S" [.iterAt p16l 0, .free p16j] (t4rhs "X" [.axis p16j])]
      [.assign "S" [.iterNext p16l, .freeNorm p16j]
        (t4rhs "S" [.axis p16l, .axis p16j] (.pointwise .relu))]
      false]
  , env := {}, extNames := {"X"}
  , explicitSizes := ({} : HashMap UID Nat).insert p16l.uid 3 }
def freeNormPointwiseInputs : HashMap String DenseTensor :=
  ({} : HashMap String DenseTensor).insert "X" ⟨[2], #[1, 3]⟩
#guard t4cause freeNormPointwise freeNormPointwiseInputs
  == some (.nonlin (.unmarkedReductionAxis "S" 1))

/-- Fixture 17 — `.freeNorm` on a scan CONTEXT axis in a scratch: rejected as
    `contextAxisAsFreeOutput`. A scratch `T` normalizes over the scan's own iteration axis `l`, which
    is never a legal retained output axis. This is the locator for the scratch context-axis
    `.freeNorm` guard (mutation 5). -/
def p17l : AxisSpec := ⟨"l", 41701, .nat⟩
def p17lNorm : AxisSpec := { p17l with kind := .real }
def freeNormContextAxis : ScheduledProgram :=
  { decls := [.iter p17l 3]
  , stmts := [.scan "S" [p17l]
      [.assign "S" [.iterAt p17l 0] (t4rhs "X" [])]
      [ .assign "T" [.freeNorm p17lNorm] (t4rhs "S" [.axis p17l] (.axiswise .normalize none))
      , .assign "S" [.iterNext p17l] (t4rhs "T" [.axis p17l]) ]
      false]
  , env := {}, extNames := {"X"}
  , explicitSizes := ({} : HashMap UID Nat).insert p17l.uid 3 }
def freeNormContextAxisInputs : HashMap String DenseTensor :=
  ({} : HashMap String DenseTensor).insert "X" ⟨[], #[1]⟩
#guard t4cause freeNormContextAxis freeNormContextAxisInputs
  == some (.scan (.contextAxisAsFreeOutput "S" "T" 0 p17l.uid))

/-- Fixture 18 — a state write map that targets the PREACTIVATION slot instead of the published
    result slot is rejected by `checkScanPlan` as `writeSourceNotBlockOutput`, because the
    preactivation is never a block output. Built by compiling a real nonlinear scan
    (`persistentNonlinRecur`) and repointing its step write at the nonlinear step's source (the
    preactivation), which the compiler itself never does. -/
def fixture18Check : Except String Unit :=
  withPrepared "T4.18 stateWriteToPreact" persistentNonlinRecur persistentNonlinRecurInputs (fun p => do
    match scanAt p 0 with
    | none => .error "T4.18: step 0 is not a scan"
    | some raw =>
        let preacts := raw.stepBlock.steps.filterMap (fun st => match st with
          | .pointwise q => some q.sourceSlot | .axiswise a => some a.sourceSlot | .assign _ | .scatter _ => none)
        match preacts[0]?, raw.stepWrites[0]? with
        | some preSlot, some w0 =>
            let bad := { raw with
              stepWrites := raw.stepWrites.set! 0 { w0 with outputSlot := preSlot } }
            match checkScanPlan p.plan.raw.tensorSigs bad with
            | .error (.writeSourceNotBlockOutput false 0 s) =>
                if s == preSlot then .ok ()
                else .error s!"T4.18: rejected slot {s}, expected preactivation {preSlot}"
            | other => .error s!"T4.18: expected writeSourceNotBlockOutput, got {repr other}"
        | _, _ => .error "T4.18: no preactivation step or step write found")
run_cmd match fixture18Check with | .ok _ => pure () | .error m => throwError m

/-- Fixture 19 — mixed identity + nonlinear state outputs: the block outputs hold each state's RESULT
    slot and no preactivation. `G` advances by an identity recurrence, `H` by a pointwise nonlinear
    one; the step block publishes exactly the two result slots. This is the sharper witness for the
    `Array.range`-outputs regression (Task 1 mutation 3, re-confirmed here). -/
def m19j : AxisSpec := ⟨"j", 41901, .real⟩
def m19l : AxisSpec := ⟨"l", 41902, .nat⟩
def mixedIdentityNonlinear : ScheduledProgram :=
  { decls := [.iter m19l 3]
  , stmts := [.scan "G" [m19l]
      [ .assign "G" [.free m19j, .iterAt m19l 0] (t4rhs "X" [.axis m19j])
      , .assign "H" [.free m19j, .iterAt m19l 0] (t4rhs "Y" [.axis m19j]) ]
      [ .assign "G" [.free m19j, .iterNext m19l] (t4rhs2 "G" [.axis m19j, .axis m19l] "A" [.axis m19j])
      , .assign "H" [.free m19j, .iterNext m19l]
          (t4rhs2 "H" [.axis m19j, .axis m19l] "B" [.axis m19j] (.pointwise .relu)) ]
      false]
  , env := {}, extNames := insert "X" (insert "Y" (insert "A" (insert "B" (∅ : Finset String))))
  , explicitSizes := ({} : HashMap UID Nat).insert m19l.uid 3 }
def mixedIdentityNonlinearInputs : HashMap String DenseTensor :=
  (((({} : HashMap String DenseTensor).insert "X" ⟨[1], #[1]⟩).insert "Y" ⟨[1], #[-1]⟩).insert
    "A" ⟨[1], #[2]⟩).insert "B" ⟨[1], #[-3]⟩
def fixture19Check : Except String Unit :=
  withPrepared "T4.19 mixedIdentityNonlinear" mixedIdentityNonlinear mixedIdentityNonlinearInputs
    (fun p => do
      match scanAt p 0 with
      | none => .error "T4.19: step 0 is not a scan"
      | some s => do
          -- two states published, each its own result slot; no preactivation leaks in.
          expectEq "T4.19: step output count" s.stepBlock.outputs.size 2
          expectEq "T4.19: materialized names" (p.bindings.materializedNames.map (·.name)) #["G", "H"])
run_cmd match fixture19Check with | .ok _ => pure () | .error m => throwError m

/-! ### Structural facts for the four freshly-authored oracle groups (§3.6)

The values of groups 1, 2, 4, 5 exist nowhere else, so asserting the number alone would pin a number
without pinning the shape it came from. These guards pin the shape each group's value must come from,
so a fixture that ran and returned the right number while exercising the wrong shape cannot pass. -/

-- group 1 (leadingPointwiseScratch): scratch `T`'s local axis is at slot index 0 with no `.iterAt`
-- slot, and `T` has exactly one writing statement.
#guard match leadingPointwiseScratch.stmts with
  | [.scan _ _ base recur _] =>
      (recur.filterMap (fun s => match s with | .assign "T" sl _ => some sl | _ => none)) == [[.free p4i]]
      && ((base ++ recur).filter (fun s => match s with | .assign "T" _ _ => true | _ => false)).length == 1
  | _ => false
-- group 2 (interleavedAxiswise): the `.freeNorm` slot sits at index 1, strictly between iteration
-- slots 0 and 2; unmasked normalize.
#guard match interleavedAxiswise.stmts with
  | [.scan _ _ _ [.assign _ slots rhs] _] =>
      slots == [.iterNext p2l, .freeNorm p2i, .iterNext p2m] && rhs.nonlin == .axiswise .normalize none
  | _ => false
-- group 4 (nonlinearBase): the base statement's nonlin is pointwise and the recurrence's is identity
-- — the opposite of groups 1/3.
#guard match nonlinearBase.stmts with
  | [.scan _ _ [.assign _ _ base] [.assign _ _ recur] _] =>
      base.nonlin == .pointwise .relu && recur.nonlin == .identity
  | _ => false
-- group 5 (scratchToScratchToState): three destinations `T`, `U`, `S` in dependency order; the two
-- scratches have no base write while the state does.
#guard match scratchToScratchToState.stmts with
  | [.scan _ _ base recur _] =>
      (recur.filterMap (fun s => match s with | .assign nm _ _ => some nm | _ => none)) == ["T", "U", "S"]
      && !(base.any (fun s => match s with | .assign "T" _ _ => true | _ => false))
      && !(base.any (fun s => match s with | .assign "U" _ _ => true | _ => false))
      && base.any (fun s => match s with | .assign "S" _ _ => true | _ => false)
  | _ => false

/-! ## Part 6: S-B affine scan-write lowering -/

def s6l : AxisSpec := ⟨"s6l", 6001, .nat⟩
def s6j : AxisSpec := ⟨"s6j", 6002, .real⟩
def s6k : AxisSpec := ⟨"s6k", 6003, .real⟩
def s6q : AxisSpec := ⟨"s6q", 6004, .real⟩
def s6m : AxisSpec := ⟨"s6m", 6005, .real⟩

def s6rhs (name : String) (idxs : List IdxExpr) : RHSExpr :=
 { body := { terms := [{ factors := [.read name idxs] }] }, nonlin := .identity }

def s6Inputs : HashMap String DenseTensor :=
 (((({} : HashMap String DenseTensor).insert "X3" ⟨[3], #[1, 2, 3]⟩).insert
   "X6" ⟨[6], #[1, 2, 3, 4, 5, 6]⟩).insert
   "Y3" ⟨[3], #[4, 5, 6]⟩).insert "Z32" ⟨[3, 2], #[0, 0, 0, 0, 0, 0]⟩

def s6Decls : List Decl :=
 [.iter s6l 3, .axis s6j (some 3), .axis s6k (some 6),
  .axis s6q (some 2), .axis s6m (some 4)]

def s6Schedule (name := "S") (base recur : List Stmt) : ScheduledProgram :=
 explicitF64Sched
 { decls := s6Decls, stmts := [.scan name [s6l] base recur false]
 , env := {}, extNames := {"X3", "X6", "Y3", "Z32"}, explicitSizes := {} }

/-- `explicitF64Sched` declares an undeclared scratch `T` over its first write's SOURCE axis, which is
    not the extent its image lands in. A pin that is about the image staying within `T`'s extent
    (`scratchImageLimit`) re-targets that synthesized declaration to the intended extent axis. -/
def retargetT (ax : AxisSpec) (sched : ScheduledProgram) : ScheduledProgram :=
  { sched with decls := sched.decls.map fun
      | .typedTensor ty "T" _ => .typedTensor ty "T" [ax]
      | d => d }

def s6AllAssign (steps : Array BlockStep) : Bool :=
 steps.all (fun s => match s with | .assign _ => true | .pointwise _ | .axiswise _ | .scatter _ => false)

def s6Accept (label : String) (sched : ScheduledProgram) (scanIndex : Nat)
   (stateSig : TensorSignature) (baseShapes stepShapes : Array (Array Nat))
   (baseMaps stepMaps : Array AffineMap) (outName : String) (expected : DenseTensor) :
   Except String Unit := do
 let p ← match prepareEvalPlan (explicitF64Sched sched) (InputSignature.ofDenseInputs s6Inputs) with
   | .ok p => pure p
   | .error e => throw s!"{label}: expected acceptance, got {PlanCompileCause.render e.cause}"
 let s ← match scanAt p scanIndex with
   | some s => pure s
   | none => throw s!"{label}: selected step is not a scan"
 let stateSlot := (s.states.getD 0 default).destSlot
 expectEq s!"{label}: state signature"
   (p.plan.raw.tensorSigs.getD stateSlot { shape := #[], dtype := .f64 }) stateSig
 expectEq s!"{label}: base dense shapes"
   (s.baseBlock.steps.filterMap BlockStep.assign? |>.map (·.outputShape)) baseShapes
 expectEq s!"{label}: step dense shapes"
   (s.stepBlock.steps.filterMap BlockStep.assign? |>.map (·.outputShape)) stepShapes
 expectEq s!"{label}: base block-step kind" (s6AllAssign s.baseBlock.steps) true
 expectEq s!"{label}: step block-step kind" (s6AllAssign s.stepBlock.steps) true
 expectEq s!"{label}: base write maps" (s.baseWrites.map (·.map)) baseMaps
 expectEq s!"{label}: step write maps" (s.stepWrites.map (·.map)) stepMaps
 checkerAgrees label p scanIndex
 match runPreparedDense p s6Inputs with
 | .error e => throw s!"{label}: run failed: {repr e.cause}"
 | .ok report =>
     match report.env[outName]? with
     | none => throw s!"{label}: no materialized {outName}"
     | some actual =>
         unless DenseTensor.approxEq actual expected do
           throw s!"{label}: got {repr actual.shape}/{repr actual.data}"

def s6BaseStride : ScheduledProgram := s6Schedule
  (base := [.scatter "S" [.affine (.scale 2 s6j), .iterAt s6l 0]
    (s6rhs "X3" [.axis s6j])])
  (recur := [.assign "S" [.free s6k, .iterNext s6l] (s6rhs "S" [.axis s6k, .axis s6l])])

def s6BaseStrideCheck : Except String Unit :=
 s6Accept "S-B/base stride" s6BaseStride 0 { shape := #[6, 3], dtype := .f64 }
   #[#[3]] #[#[6]]
   #[{ coeffs := #[#[2], #[0]], «bias» := #[0, 0] }]
   #[{ coeffs := #[#[0, 1], #[1, 0]], «bias» := #[0, 1] }]
   "S" ⟨[6, 3], #[1, 1, 1, 0, 0, 0, 2, 2, 2, 0, 0, 0, 3, 3, 3, 0, 0, 0]⟩
run_cmd match s6BaseStrideCheck with | .ok _ => pure () | .error m => throwError m

def s6StepStride : ScheduledProgram := s6Schedule
  (base := [.assign "S" [.free s6k, .iterAt s6l 0] (s6rhs "X6" [.axis s6k])])
  (recur := [.scatter "S" [.affine (.affine 1 [(2, s6j)]), .iterNext s6l]
    (s6rhs "S" [.scale 2 s6j, .axis s6l])])

def s6StepStrideCheck : Except String Unit :=
 s6Accept "S-B/step stride" s6StepStride 0 { shape := #[6, 3], dtype := .f64 }
   #[#[6]] #[#[3]]
   #[{ coeffs := #[#[1], #[0]], «bias» := #[0, 0] }]
   #[{ coeffs := #[#[0, 2], #[1, 0]], «bias» := #[1, 1] }]
   "S" ⟨[6, 3], #[1, 0, 0, 2, 1, 0, 3, 0, 0, 4, 3, 0, 5, 0, 0, 6, 5, 0]⟩
run_cmd match s6StepStrideCheck with | .ok _ => pure () | .error m => throwError m

def s6Interleave : ScheduledProgram := s6Schedule
  (base :=
    [ .scatter "S" [.affine (.scale 2 s6j), .iterAt s6l 0] (s6rhs "X3" [.axis s6j])
    , .scatter "S" [.affine (.affine 1 [(2, s6j)]), .iterAt s6l 0]
        (s6rhs "Y3" [.axis s6j]) ])
  (recur := [.assign "S" [.free s6k, .iterNext s6l] (s6rhs "S" [.axis s6k, .axis s6l])])

def s6InterleaveCheck : Except String Unit :=
 s6Accept "S-B/interleave" s6Interleave 0 { shape := #[6, 3], dtype := .f64 }
   #[#[3], #[3]] #[#[6]]
   #[ { coeffs := #[#[2], #[0]], «bias» := #[0, 0] }
    , { coeffs := #[#[2], #[0]], «bias» := #[1, 0] } ]
   #[{ coeffs := #[#[0, 1], #[1, 0]], «bias» := #[0, 1] }]
   "S" ⟨[6, 3], #[1, 1, 1, 4, 4, 4, 2, 2, 2, 5, 5, 5, 3, 3, 3, 6, 6, 6]⟩
run_cmd match s6InterleaveCheck with | .ok _ => pure () | .error m => throwError m

def s6ContractBase : ScheduledProgram := s6Schedule
  (base := [.scatter "S" [.affine (.scale 2 s6j), .iterAt s6l 0]
    { body := { terms := [{ factors := [.read "Z32" [.axis s6j, .axis s6q]] }] }
    , nonlin := .identity }])
  (recur := [.assign "S" [.free s6k, .iterNext s6l] (s6rhs "S" [.axis s6k, .axis s6l])])

def s6ContractBaseCheck : Except String Unit :=
 s6Accept "S-B/contract before place" s6ContractBase 0 { shape := #[6, 3], dtype := .f64 }
   #[#[3]] #[#[6]]
   #[{ coeffs := #[#[2], #[0]], «bias» := #[0, 0] }]
   #[{ coeffs := #[#[0, 1], #[1, 0]], «bias» := #[0, 1] }]
   "S" ⟨[6, 3], Array.replicate 18 0⟩
run_cmd match s6ContractBaseCheck with | .ok _ => pure () | .error m => throwError m

def s6ScanFirst : ScheduledProgram := s6Schedule
  (base := [.scatter "S" [.iterAt s6l 0, .affine (.scale 2 s6j)]
    (s6rhs "X3" [.axis s6j])])
  (recur := [.assign "S" [.iterNext s6l, .free s6k] (s6rhs "S" [.axis s6l, .axis s6k])])

def s6ScanFirstCheck : Except String Unit :=
 s6Accept "S-B/scan first" s6ScanFirst 0 { shape := #[3, 6], dtype := .f64 }
   #[#[3]] #[#[6]]
   #[{ coeffs := #[#[0], #[2]], «bias» := #[0, 0] }]
   #[{ coeffs := #[#[1, 0], #[0, 1]], «bias» := #[1, 0] }]
   "S" ⟨[3, 6], #[1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 3, 0]⟩
run_cmd match s6ScanFirstCheck with | .ok _ => pure () | .error m => throwError m

def s6ScanLastCheck : Except String Unit :=
 s6Accept "S-B/scan last" s6BaseStride 0 { shape := #[6, 3], dtype := .f64 }
   #[#[3]] #[#[6]]
   #[{ coeffs := #[#[2], #[0]], «bias» := #[0, 0] }]
   #[{ coeffs := #[#[0, 1], #[1, 0]], «bias» := #[0, 1] }]
   "S" ⟨[6, 3], #[1, 1, 1, 0, 0, 0, 2, 2, 2, 0, 0, 0, 3, 3, 3, 0, 0, 0]⟩
run_cmd match s6ScanLastCheck with | .ok _ => pure () | .error m => throwError m

def s6TwoAffine : ScheduledProgram := s6Schedule
  (base := [.scatter "S"
   [.affine (.affine 1 [(2, s6q)]), .affine (.scale 2 s6j), .iterAt s6l 0]
    (s6rhs "Z32" [.axis s6j, .axis s6q])])
 (recur := [.assign "S" [.free s6m, .free s6k, .iterNext s6l]
   (s6rhs "S" [.axis s6m, .axis s6k, .axis s6l])])

def s6TwoAffineCheck : Except String Unit :=
 s6Accept "S-B/two affine dims" s6TwoAffine 0 { shape := #[4, 6, 3], dtype := .f64 }
   #[#[2, 3]] #[#[4, 6]]
   #[{ coeffs := #[#[2, 0], #[0, 2], #[0, 0]], «bias» := #[1, 0, 0] }]
   #[{ coeffs := #[#[0, 1, 0], #[0, 0, 1], #[1, 0, 0]], «bias» := #[0, 0, 1] }]
   "S" ⟨[4, 6, 3], Array.replicate 72 0⟩
run_cmd match s6TwoAffineCheck with | .ok _ => pure () | .error m => throwError m

def s6TwoScans : ScheduledProgram :=
 { s6BaseStride with
     stmts := selfRecurSched.stmts ++
       [.scan "T" [s6l]
         [.scatter "T" [.affine (.scale 2 s6j), .iterAt s6l 0]
           (s6rhs "X3" [.axis s6j])]
         [.assign "T" [.free s6k, .iterNext s6l]
           (s6rhs "T" [.axis s6k, .axis s6l])] false]
   , decls := .iter axL 3 :: s6Decls
   , extNames := {"S0", "X", "X3", "X6", "Y3", "Z32"} }
def s6TwoScanInputs : HashMap String DenseTensor :=
 (s6Inputs.insert "S0" ⟨[], #[5]⟩).insert "X" ⟨[3], #[1, 2, 3]⟩
def s6TwoScansCheck : Except String Unit := do
 let p ← match prepareEvalPlan (explicitF64Sched s6TwoScans) (InputSignature.ofDenseInputs s6TwoScanInputs) with
   | .ok p => pure p | .error e => throw s!"S-B/two scans: {PlanCompileCause.render e.cause}"
 let s ← match scanAt p 1 with | some s => pure s | none => throw "S-B/two scans: missing scan"
 expectEq "S-B/two scans: state signature"
   (p.plan.raw.tensorSigs.getD (s.states.getD 0 default).destSlot
     { shape := #[], dtype := .f64 })
   { shape := #[6, 3], dtype := .f64 }
 expectEq "S-B/two scans: dense base shape"
   (((s.baseBlock.steps.getD 0 default).assign?).map (·.outputShape)) (some #[3])
 expectEq "S-B/two scans: dense step shape"
   (((s.stepBlock.steps.getD 0 default).assign?).map (·.outputShape)) (some #[6])
 expectEq "S-B/two scans: block kind" (s6AllAssign s.baseBlock.steps && s6AllAssign s.stepBlock.steps) true
 expectEq "S-B/two scans: base map" (s.baseWrites.getD 0 default).map
   { coeffs := #[#[2], #[0]], «bias» := #[0, 0] }
 expectEq "S-B/two scans: step map" (s.stepWrites.getD 0 default).map
   { coeffs := #[#[0, 1], #[1, 0]], «bias» := #[0, 1] }
 checkerAgrees "S-B/two scans" p 1
 match runPreparedDense p s6TwoScanInputs with
 | .error e => throw s!"S-B/two scans run: {repr e.cause}"
 | .ok r =>
     expectEq "S-B/two scans value" (r.env["T"]?.map (·.data))
       (some (#[1, 1, 1, 0, 0, 0, 2, 2, 2, 0, 0, 0, 3, 3, 3, 0, 0, 0] :
         Array Float))
run_cmd match s6TwoScansCheck with | .ok _ => pure () | .error m => throwError m

def s6Cause (base recur : List Stmt) : Option PlanCompileCause :=
  causeOf (prepareEvalPlan (s6Schedule "bad" base recur)
    (InputSignature.ofDenseInputs s6Inputs))

def s6Scatter (nm : String) (slot adv : LHSSlot) (source : String)
    (idxs : List IdxExpr) : Stmt :=
  .scatter nm [slot, adv] (s6rhs source idxs)

def s6ZeroBase := s6Scatter "S" (.affine (.scale 0 s6j)) (.iterAt s6l 0) "X3" [.axis s6j]
def s6ZeroStep :=
  s6Scatter "S" (.affine (.scale 0 s6j)) (.iterNext s6l) "S" [.scale 0 s6j, .axis s6l]
#guard s6Cause [s6ZeroBase] [s6ZeroStep] ==
  some (.scan (.scanWriteRowNotAdmitted "bad" "S" true 0 0 #[] 0))

def s6NegBase := s6Scatter "S" (.affine (.scale (-2) s6j)) (.iterAt s6l 0) "X3" [.axis s6j]
def s6NegStep :=
  s6Scatter "S" (.affine (.scale (-2) s6j)) (.iterNext s6l) "S"
    [.scale (-2) s6j, .axis s6l]
#guard s6Cause [s6NegBase] [s6NegStep] ==
  some (.scan (.scanWriteRowNotAdmitted "bad" "S" true 0 0 #[-2] 0))

def s6NegBiasBase :=
  s6Scatter "S" (.affine (.affine (-1) [(2, s6j)])) (.iterAt s6l 0) "X3" [.axis s6j]
def s6NegBiasStep :=
  s6Scatter "S" (.affine (.affine (-1) [(2, s6j)])) (.iterNext s6l) "S"
    [.affine (-1) [(2, s6j)], .axis s6l]
#guard s6Cause [s6NegBiasBase] [s6NegBiasStep] ==
  some (.scan (.scanWriteRowNotAdmitted "bad" "S" true 0 0 #[2] (-1)))

def s6MultiAxis : Stmt :=
  .scatter "S" [.affine (.affine 0 [(1, s6j), (1, s6q)]), .iterAt s6l 0]
    (s6rhs "Z32" [.axis s6j, .axis s6q])
#guard s6Cause [s6MultiAxis]
    [.assign "S" [.free s6k, .iterNext s6l] (s6rhs "S" [.axis s6k, .axis s6l])] ==
  some (.capability (.multiAxisScatterLhs "S: affine LHS slot"))

def s6Diagonal : Stmt :=
  .scatter "S" [.affine (.scale 2 s6j), .free s6j, .iterAt s6l 0]
    (s6rhs "X3" [.axis s6j])
#guard s6Cause [s6Diagonal]
    [.assign "S" [.free s6k, .free s6j, .iterNext s6l]
      (s6rhs "S" [.axis s6k, .axis s6j, .axis s6l])] ==
  some (.scan (.duplicateAxisInLhs "bad" "S" true 0 s6j.uid))

def s6ContextAffine : Stmt :=
  .scatter "S" [.affine (.scale 2 s6l), .iterAt s6l 0] (s6rhs "X3" [.axis s6j])
#guard s6Cause [s6ContextAffine]
    [.assign "S" [.free s6k, .iterNext s6l]
      (s6rhs "S" [.axis s6k, .axis s6l])] ==
  some (.scan (.contextAxisAsAffineOutput "bad" "S" true 0 s6l.uid))

def s6ScratchScatter : Stmt :=
  .scatter "T" [.affine (.scale 2 s6j)] (s6rhs "X3" [.axis s6j])
-- A real (sum) scatter into step-local scratch is admitted (`BlockStep.scatter`) ...
#guard (prepareEvalPlan (retargetT s6k (s6Schedule "bad"
    [.assign "S" [.iterAt s6l 0] (s6rhs "X3" [.const 0])]
    [s6ScratchScatter, .assign "S" [.iterNext s6l] (s6rhs "S" [.axis s6l])]))
    (InputSignature.ofDenseInputs s6Inputs)).isOk
-- ... and so is a tropical one (slice 1b): it lowers to the same `BlockStep.scatter` in its own algebra.
def s6ScratchScatterMax : Stmt :=
  .scatter "T" [.affine (.scale 2 s6j)] { s6rhs "X3" [.axis s6j] with agg := .max }
#guard (prepareEvalPlan (retargetT s6k (s6Schedule "bad"
    [.assign "S" [.iterAt s6l 0] (s6rhs "X3" [.const 0])]
    [s6ScratchScatterMax, .assign "S" [.iterNext s6l] (s6rhs "S" [.axis s6l])]))
    (InputSignature.ofDenseInputs s6Inputs)).isOk

def s6ExtentMismatchBase :=
  s6Scatter "S" (.affine (.scale 2 s6j)) (.iterAt s6l 0) "X3" [.axis s6j]
def s6ExtentMismatchStep :=
  s6Scatter "S" (.affine (.affine 3 [(2, s6j)])) (.iterNext s6l) "S"
    [.scale 2 s6j, .axis s6l]
#guard s6Cause [s6ExtentMismatchBase] [s6ExtentMismatchStep] ==
  some (.scan (.inconsistentStateExtent "bad" "S" 0 6 8))
#guard s6Cause [s6ExtentMismatchBase] [s6NegStep] ==
  some (.scan (.scanWriteRowNotAdmitted "bad" "S" false 0 0 #[0, -2] 0))

def s6SameResidueBase :=
  s6Scatter "S" (.affine (.scale 2 s6j)) (.iterAt s6l 0) "Y3" [.axis s6j]
#guard s6Cause [s6ExtentMismatchBase, s6SameResidueBase]
    [.assign "S" [.free s6k, .iterNext s6l]
      (s6rhs "S" [.axis s6k, .axis s6l])] ==
  some (.scan (.baseWritesOverlap "bad" "S" 0 1))

def s6ScaleThreeBase :=
  s6Scatter "S" (.affine (.scale 3 s6q)) (.iterAt s6l 0) "Z32" [.axis s6j, .axis s6q]
#guard s6Cause [s6ExtentMismatchBase, s6ScaleThreeBase]
    [.assign "S" [.free s6k, .iterNext s6l]
      (s6rhs "S" [.axis s6k, .axis s6l])] ==
  some (.scan (.baseWritesOverlap "bad" "S" 0 1))

def s6LocatorSchedule : ScheduledProgram := s6Schedule "loc"
  [ s6ExtentMismatchBase
  , .assign "T" [.iterAt s6l 0] (s6rhs "X3" [.const 0])
  , s6SameResidueBase ]
  [ .assign "S" [.free s6k, .iterNext s6l] (s6rhs "S" [.axis s6k, .axis s6l])
  , .assign "T" [.iterNext s6l] (s6rhs "T" [.axis s6l]) ]
#guard causeOf (prepareEvalPlan (explicitF64Sched s6LocatorSchedule) (InputSignature.ofDenseInputs s6Inputs)) ==
  some (.scan (.baseWritesOverlap "loc" "S" 0 2))

def s6z : AxisSpec := ⟨"s6z", 6006, .real⟩
def s6GeometryBeforeCausal : ScheduledProgram :=
  { s6Schedule "order"
      [s6Scatter "S" (.affine (.scale 2 s6z)) (.iterAt s6l 0) "X3" [.const 0]]
      [s6Scatter "S" (.affine (.scale (-2) s6j)) (.iterNext s6l) "S"
        [.scale (-2) s6j, .shift s6l 1]] with
    decls := .axis s6z (some 0) :: s6Decls }
#guard causeOf (prepareEvalPlan (explicitF64Sched s6GeometryBeforeCausal)
    (InputSignature.ofDenseInputs s6Inputs)) ==
  some (.scan (.scanWriteRowNotAdmitted "order" "S" false 0 0 #[0, -2] 0))

-- Capability remains earlier than missing-input validation for a malformed scan scatter.
#guard causeOf (prepareEvalPlan
    (rejSchedRaw [okBase] [capabilityBeforeInputScatter]) emptySig) ==
  some (.capability (.multiAxisScatterLhs "S: affine LHS slot"))

/-! ### S3b T6: `StateSlot.initValue` well-formedness (`stateInitNotAdmitted`)

A tropical `0_K` (`-inf`/`+inf`) is a float value, so a BOOLEAN state cannot start at it. Donor:
`selfRecurExpected` (A) with its one state's `initValue` replaced; the outer signature table is A's
(`S` = slot 2). The rule fires in the per-state loop, before any block is checked, so a bool state
signature over A's f64 blocks isolates it. Accept neighbours: all three inits on the f64 state; the
`zero` init on the bool state is NOT this rule's rejection. -/

def withInit (i : StateInit) : RawScanPlan :=
  { selfRecurExpected with states := #[{ selfRecurExpected.states[0]! with initValue := i }] }

def sigsF64State : Array TensorSignature :=
  #[{ shape := #[], dtype := .f64 }, { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .f64 }]

def sigsBoolState : Array TensorSignature :=
  #[{ shape := #[], dtype := .f64 }, { shape := #[3], dtype := .f64 }, { shape := #[3], dtype := .bool }]

def initAccepted (sigs : Array TensorSignature) (i : StateInit) : Bool :=
  match checkScanPlan sigs (withInit i) with | .ok _ => true | .error _ => false

def initRejected (sigs : Array TensorSignature) (i : StateInit) : Bool :=
  match checkScanPlan sigs (withInit i) with
  | .error (.stateInitNotAdmitted 0 j .bool) => j == i
  | _ => false

/-- T6 (e), donor `scratchPredicateSched`: the block-local scratch `T` is a genuine max-plus
    statement (two factors, `agg := .max`) while the state `S` is written only by neutral statements
    (`S0`, `T[]`), so `S` stays real: a tropical scratch does not make the state tropical. -/
def scratchMaxSched : ScheduledProgram :=
  { decls := [.iter axM 3]
  , stmts := [.scan "S" [axM]
      [ .assign "S" [.iterAt axM 0]
          { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity } ]
      [ .assign "T"
          [] { body := { terms := [{ factors := [.read "S" [.axis axM], .read "K" [.axis axM]] }] }
             , nonlin := .identity, agg := .max }
      , .assign "S" [.iterNext axM]
          { body := { terms := [{ factors := [.read "T" []] }] }, nonlin := .identity } ]
      false ]
  , env := {}, extNames := insert "S0" (insert "K" (∅ : Finset String))
  , explicitSizes := (({} : HashMap UID Nat).insert axM.uid 3) }

def scratchMaxCheck : Except String Unit :=
  withPrepared "T6/scratchMax" scratchMaxSched scratchInputs (fun p => do
    match scanAt p 0 with
    | none => .error "T6/scratchMax: step 0 is not a scan"
    | some s => do
        expectEq "T6/scratchMax: scratch statement is max-plus"
          (((s.stepBlock.steps.getD 0 default).assign?.getD default).algebra) admittedAlgebraMax
        expectEq "T6/scratchMax: the state stays real" (s.states.map (·.initValue)) #[.zero]
        checkerAgrees "T6/scratchMax" p 0)

run_cmd match scratchMaxCheck with | .ok _ => pure () | .error m => throwError m

#guard initAccepted sigsF64State .zero
#guard initRejected sigsBoolState .negInf
#guard initRejected sigsBoolState .posInf
#guard !initRejected sigsBoolState .zero
-- `initRejected` matches only the bool rule: a real state with `negInf` is not rejected BY IT
-- (the tie rule below rejects it: `tieRejected`).
#guard !initRejected sigsF64State .negInf

/-! ### S3b follow-up: a raw state's `initValue` must match the algebra of its writers
(`stateInitAlgebraMismatch`)

`checkScanCore` ties a state's `initValue` to the `0_K` of every assignment that writes it: a state
cell no write has reached must hold the identity of the algebra later writes fold into, so max-plus
needs `negInf`, min-plus `posInf`, real `zero`. Compiled plans always satisfy this (`compileScan`
fills `initValue` from `scanStateAlgebra`). The rule fires after the write checks, so the donor
(`selfRecurExpected`, real algebra, `zero` init) isolates it by swapping the algebra on one or both
blocks' assignments and the init. The three inits on a REAL state used to be accepted unconditionally
here; `negInf`/`posInf` under a real writer are now the rejections of this rule. -/

def withAlg (alg : ContractionAlgebra) (blocks : Bool × Bool) (r : RawScanPlan) : RawScanPlan :=
  let swap : RawPlanBlock → RawPlanBlock := fun b =>
    { b with steps := b.steps.map (fun | .assign a => .assign { a with algebra := alg } | s => s) }
  { r with baseBlock := if blocks.1 then swap r.baseBlock else r.baseBlock
         , stepBlock := if blocks.2 then swap r.stepBlock else r.stepBlock }

def asF32Sigs (xs : Array TensorSignature) : Array TensorSignature :=
  xs.map (fun s => { s with dtype := if s.dtype == .f64 then .f32 else s.dtype })

def asF32Raw (r : RawScanPlan) : RawScanPlan :=
  { r with baseBlock := { r.baseBlock with tensorSigs := asF32Sigs r.baseBlock.tensorSigs }
         , stepBlock := { r.stepBlock with tensorSigs := asF32Sigs r.stepBlock.tensorSigs } }

def tieRaw (alg : ContractionAlgebra) (blocks : Bool × Bool) (i : StateInit) (f32 : Bool) :
    Except ScanPlanError CheckedScanPlan :=
  let r := withAlg alg blocks (withInit i)
  if f32 then checkScanPlanF32 (asF32Sigs sigsF64State) (asF32Raw r)
  else checkScanPlan sigsF64State r

def tieAccepted (alg : ContractionAlgebra) (blocks : Bool × Bool) (i : StateInit) (f32 : Bool) :
    Bool :=
  match tieRaw alg blocks i f32 with | .ok _ => true | .error _ => false

def tieRejected (alg : ContractionAlgebra) (blocks : Bool × Bool) (i expected : StateInit)
    (f32 : Bool) : Bool :=
  match tieRaw alg blocks i f32 with
  | .error (.stateInitAlgebraMismatch 0 j e) => j == i && e == expected
  | _ => false

-- binary64. accept: each algebra with its own `0_K`
#guard tieAccepted admittedAlgebra (true, true) .zero false
#guard tieAccepted admittedAlgebraMax (true, true) .negInf false
#guard tieAccepted admittedAlgebraMin (true, true) .posInf false
-- reject: a tropical writer over the default `zero` init (the case the compiler never produces)
#guard tieRejected admittedAlgebraMax (true, true) .zero .negInf false
#guard tieRejected admittedAlgebraMin (true, true) .zero .posInf false
-- reject: a real writer over a tropical init; the wrong tropical direction
#guard tieRejected admittedAlgebra (true, true) .negInf .zero false
#guard tieRejected admittedAlgebra (true, true) .posInf .zero false
#guard tieRejected admittedAlgebraMax (true, true) .posInf .negInf false
#guard tieRejected admittedAlgebraMin (true, true) .negInf .posInf false
-- reject: ONE block disagrees (base real / step real, init agreeing with the other block)
#guard tieRejected admittedAlgebraMax (false, true) .zero .negInf false
#guard tieRejected admittedAlgebraMax (true, false) .zero .negInf false
#guard tieRejected admittedAlgebraMax (false, true) .negInf .zero false
#guard tieRejected admittedAlgebraMax (true, false) .negInf .zero false
-- binary32: the same table over `admittedAlgebraF32*`
#guard tieAccepted admittedAlgebraF32 (true, true) .zero true
#guard tieAccepted admittedAlgebraF32Max (true, true) .negInf true
#guard tieAccepted admittedAlgebraF32Min (true, true) .posInf true
#guard tieRejected admittedAlgebraF32Max (true, true) .zero .negInf true
#guard tieRejected admittedAlgebraF32Min (true, true) .zero .posInf true
#guard tieRejected admittedAlgebraF32 (true, true) .negInf .zero true
#guard tieRejected admittedAlgebraF32 (true, true) .posInf .zero true

/-! ### S3b follow-up: the neutral-writer rule at the scan boundary (raw schedules)

Donor `scratchMaxSched` (`S[m+1]` recurrence, `S0` scalar, `K = [2, 3, 4]`).

(a) CONTRACTED-AXIS condition. A statement is sort-neutral only if every axis its read names is on
    the LHS. The base `S[m@0] := X[c]` contracts `c`, so it is NOT neutral and its annotation
    votes: `sum` against a max-plus recurrence is `scanStateAlgebraMismatch`, `max` agrees. The
    nearest neutral base (`S[m@0] := S0[]`, no contraction) keeps the SAME `sum` annotation and is
    accepted, the annotation ignored: the state runs max-plus (`[1, 3, 6]`, where a real state would
    give `[1, 2, 6]`). Removing the contracted-axis condition from `isSortNeutral` turns the
    mismatch fixture red (the base becomes neutral and is accepted).

(b) A neutral SCRATCH statement carrying a tropical annotation. `T[j] := X0[j+1]` is one bare read
    with every axis on the LHS, so it is neutral, and `T` has no non-neutral statement: its sort is
    voted by its non-sum annotation (S3b-ii D2; it was real whatever its annotation before),
    applied through `scanStateStmts`. The read `X0[2]` at `j = 1` is out of bounds and pads the
    sort's zero: `S = [[3, 4, 4], [4, 0, 0]]` for `sum`, `[[3, 4, 4], [4, -inf, -inf]]` for `max`
    and `+inf` tails for `min`. Both the checked plan and
    the reference evaluator (`t4diff`). (A scalar `T[] := K[m+2]` is NOT neutral: the iteration axis
    `m` is contracted, so it keeps its own tropical sort; the first draft of this fixture used it.) -/
def axC2a : AxisSpec := ⟨"c", 2201, .nat⟩

def contractBaseSched (contracted : Bool) (baseAg : AggOp) : ScheduledProgram :=
  { decls := [.iter axM 3] ++ (if contracted then [.axis axC2a (some 2)] else [])
  , stmts := [.scan "S" [axM]
      [ .assign "S" [.iterAt axM 0]
          { body := { terms := [{ factors :=
              [if contracted then .read "X" [.axis axC2a] else .read "S0" []] }] }
          , nonlin := .identity, agg := baseAg } ]
      [ .assign "S" [.iterNext axM]
          { body := { terms := [{ factors := [.read "S" [.axis axM], .read "K" [.axis axM]] }] }
          , nonlin := .identity, agg := .max } ]
      false ]
  , env := {}, extNames := if contracted then {"X", "K"} else {"S0", "K"}
  , explicitSizes := ((({} : HashMap UID Nat).insert axM.uid 3).insert axC2a.uid 2) }

def s3bfInputs : HashMap String DenseTensor :=
  scratchInputs.insert "X" ⟨[2], #[1.0, 4.0]⟩

/-- Both entries refuse `sched` with `scanStateAlgebraMismatch "S"`. -/
def mismatchOnBoth (label : String) (sched : ScheduledProgram) : Except String Unit :=
  match evalScheduled (explicitF64Sched sched) s3bfInputs with
  | .ok _ => .error s!"{label}: evalScheduled accepted it"
  | .error f =>
      match f.error with
      | .compile c =>
          if c == .scanStateAlgebraMismatch "S" then
            match causeOf (prepareEvalPlan (explicitF64Sched sched)
                (InputSignature.ofDenseInputs s3bfInputs)) with
            | some (.sourceInvariant c') =>
                if c' == .scanStateAlgebraMismatch "S" then .ok ()
                else .error s!"{label}: checked cause {repr c'}"
            | _ => .error s!"{label}: prepareEvalPlan did not report a source invariant"
          else .error s!"{label}: reference cause {repr c}"
      | e => .error s!"{label}: reference cause {e}"

def okOrThrow (r : Except String Unit) : Lean.Elab.Command.CommandElabM Unit :=
  match r with | .ok _ => pure () | .error m => throwError m

def mkVec (xs : List Float) : DenseTensor := ⟨[xs.length], xs.toArray⟩

-- reject: a contracted `sum` base votes real against the max-plus recurrence
run_cmd okOrThrow (mismatchOnBoth "S3bF/contracted sum base" (contractBaseSched true .sum))
-- accept neighbour 1: the same contracted base annotated `max` agrees; it takes the max of X
run_cmd okOrThrow (t4diff "S3bF/contracted max base" (contractBaseSched true .max) s3bfInputs
    "S" (mkVec [4.0, 6.0, 9.0]))
-- accept neighbour 2: the nearest neutral base (no contraction) with the SAME `sum` annotation
run_cmd okOrThrow (t4diff "S3bF/neutral sum base" (contractBaseSched false .sum) s3bfInputs
    "S" (mkVec [1.0, 3.0, 6.0]))

def axJ2b : AxisSpec := ⟨"j", 2202, .real⟩

def neutralScratchSched (ag : AggOp) : ScheduledProgram :=
  { decls := [.iter axM 3, .axis axJ2b (some 2)]
  , stmts := [.scan "S" [axM]
      [ .assign "S" [.free axJ2b, .iterAt axM 0] (t4rhs "X0" [.axis axJ2b]) ]
      [ .assign "T" [.free axJ2b]
          { body := { terms := [{ factors := [.read "X0" [.shift axJ2b 1]] }] }
          , nonlin := .identity, agg := ag }
      , .assign "S" [.free axJ2b, .iterNext axM] (t4rhs "T" [.axis axJ2b]) ]
      false ]
  , env := {}, extNames := {"X0"}
  , explicitSizes := (({} : HashMap UID Nat).insert axM.uid 3).insert axJ2b.uid 2 }

def scratchX0 : HashMap String DenseTensor :=
  ({} : HashMap String DenseTensor).insert "X0" ⟨[2], #[3.0, 4.0]⟩

def mkMat (xs : List Float) : DenseTensor := ⟨[2, 3], xs.toArray⟩

run_cmd okOrThrow (t4diff "S3bF/neutral scratch sum" (neutralScratchSched .sum) scratchX0
    "S" (mkMat [3.0, 4.0, 4.0, 4.0, 0.0, 0.0]))
-- S3b-ii D2: an all-neutral scratch's tropical annotation now votes, so the out-of-range pad is
-- its `0_K` (these two tails were `0` while the all-neutral rule was "real").
run_cmd okOrThrow (t4diff "S3bF/neutral scratch max" (neutralScratchSched .max) scratchX0
    "S" (mkMat [3.0, 4.0, 4.0, 4.0, -1.0 / 0.0, -1.0 / 0.0]))
run_cmd okOrThrow (t4diff "S3bF/neutral scratch min" (neutralScratchSched .min) scratchX0
    "S" (mkMat [3.0, 4.0, 4.0, 4.0, 1.0 / 0.0, 1.0 / 0.0]))

/-! ### S3b-ii T1 (D2): an all-neutral scan STATE votes by its non-sum annotations

State `S[j,m]`: base `S[j,0] := X0[j+1]` and recurrence `S[j,m+1] := S[j,m]` are both neutral (one
bare read, every axis on the LHS), so there is no non-neutral writer and the annotations vote:
`max`/`max` is max-plus (pad `-inf`), `min`/`min` min-plus (pad `+inf`), `sum`/`sum` real (pad `0`),
`sum` beside `max` (or `min`) takes the non-sum sort (a `sum` abstains), and `max` against `min` is
a conflict, refused by BOTH entries as `scanStateAlgebraMismatch`. The mixed-state pins (a neutral
`max` base beside a non-neutral `min` recurrence is min-plus) are unchanged and live in
`CompileTest`. -/
def allNeutralStateSched (baseAg recurAg : AggOp) : ScheduledProgram :=
  { decls := [.iter axM 3, .axis axJ2b (some 2)]
  , stmts := [.scan "S" [axM]
      [ .assign "S" [.free axJ2b, .iterAt axM 0]
          { body := { terms := [{ factors := [.read "X0" [.shift axJ2b 1]] }] }
          , nonlin := .identity, agg := baseAg } ]
      [ .assign "S" [.free axJ2b, .iterNext axM]
          { body := { terms := [{ factors := [.read "S" [.axis axJ2b, .axis axM]] }] }
          , nonlin := .identity, agg := recurAg } ]
      false ]
  , env := {}, extNames := {"X0"}
  , explicitSizes := (({} : HashMap UID Nat).insert axM.uid 3).insert axJ2b.uid 2 }

def allNeutralTail (tail : Float) : DenseTensor := mkMat [4.0, 4.0, 4.0, tail, tail, tail]

run_cmd okOrThrow (t4diff "D2/all-neutral max" (allNeutralStateSched .max .max) scratchX0
    "S" (allNeutralTail (-1.0 / 0.0)))
run_cmd okOrThrow (t4diff "D2/all-neutral min" (allNeutralStateSched .min .min) scratchX0
    "S" (allNeutralTail (1.0 / 0.0)))
run_cmd okOrThrow (t4diff "D2/all-neutral sum stays real" (allNeutralStateSched .sum .sum) scratchX0
    "S" (allNeutralTail 0.0))
run_cmd okOrThrow (t4diff "D2/all-neutral sum base abstains beside max"
    (allNeutralStateSched .sum .max) scratchX0 "S" (allNeutralTail (-1.0 / 0.0)))
run_cmd okOrThrow (t4diff "D2/all-neutral sum base abstains beside min"
    (allNeutralStateSched .sum .min) scratchX0 "S" (allNeutralTail (1.0 / 0.0)))

/-- Both entries refuse the all-neutral `sched` with `scanStateAlgebraMismatch "S"`. -/
def allNeutralMismatch (label : String) (sched : ScheduledProgram) : Except String Unit :=
  match evalScheduled (explicitF64Sched sched) scratchX0 with
  | .ok _ => .error s!"{label}: evalScheduled accepted it"
  | .error f =>
      match f.error with
      | .compile c =>
          if c == .scanStateAlgebraMismatch "S" then
            match causeOf (prepareEvalPlan (explicitF64Sched sched)
                (InputSignature.ofDenseInputs scratchX0)) with
            | some (.sourceInvariant c') =>
                if c' == .scanStateAlgebraMismatch "S" then .ok ()
                else .error s!"{label}: checked cause {repr c'}"
            | _ => .error s!"{label}: prepareEvalPlan did not report a source invariant"
          else .error s!"{label}: reference cause {repr c}"
      | e => .error s!"{label}: reference cause {e}"

run_cmd okOrThrow (allNeutralMismatch "D2/all-neutral max vs min" (allNeutralStateSched .max .min))
run_cmd okOrThrow (allNeutralMismatch "D2/all-neutral min vs max" (allNeutralStateSched .min .max))


/-! ### S3b-ii review follow-up (rej F2): D2 also adds cast REFUSALS for all-neutral scratch

An all-neutral max scratch `T[j] := maxreduce(X0[j+1])` is max-plus since D2 (it was real), so the
casts out of and into it follow the tropical table, as for a top-level single neutral max writer:
a bool reader (`R[j] := T[j]`, `R` a predicate) and a min-plus reader (`Z[j] := minreduce(T[j])`) are
`sortCastUnsupported "R" "T"` / `"Z" "T"`, and a max scratch reading a min-plus tensor
(`N[j] := minreduce(X0[j])`, `T[j] := maxreduce(N[j])`) is `sortCastUnsupported "T" "N"`. All three
were accepted before D2 and are refused identically by the reference and the checked plan. Accept
neighbours (observed): the same bool reader of a `sum` scratch, a max or real reader of the max
scratch, a min reader of a `sum` scratch, and a `sum` or `min` scratch reading the min-plus `N`. -/
def d2Scratch (tAg : AggOp) (extraDecls : List Decl) (pre mid : List Stmt) (tSrc : String := "X0")
    (tIdx : IdxExpr := .shift axJ2b 1) : ScheduledProgram :=
  { decls := [.iter axM 3, .axis axJ2b (some 2)] ++ extraDecls
  , stmts := [.scan "S" [axM]
      [ .assign "S" [.free axJ2b, .iterAt axM 0] (t4rhs "X0" [.axis axJ2b]) ]
      (pre ++
       [ .assign "T" [.free axJ2b]
          { body := { terms := [{ factors := [.read tSrc [tIdx]] }] }
          , nonlin := .identity, agg := tAg } ] ++ mid ++
       [ .assign "S" [.free axJ2b, .iterNext axM] (t4rhs "T" [.axis axJ2b]) ])
      false ]
  , env := {}, extNames := {"X0"}
  , explicitSizes := (({} : HashMap UID Nat).insert axM.uid 3).insert axJ2b.uid 2 }

def d2Rd (dest : String) (ag : AggOp) : Stmt :=
  .assign dest [.free axJ2b]
    { body := { terms := [{ factors := [.read "T" [.axis axJ2b]] }] }, nonlin := .identity, agg := ag }

def d2RefusedOnBoth (label : String) (sched : ScheduledProgram) (c : CompileError) : Except String Unit :=
  match evalScheduled (explicitF64Sched sched) scratchX0 with
  | .ok _ => .error s!"{label}: evalScheduled accepted it"
  | .error f =>
      match f.error with
      | .compile c' =>
          if c' == c then
            match causeOf (prepareEvalPlan (explicitF64Sched sched)
                (InputSignature.ofDenseInputs scratchX0)) with
            | some (.sourceInvariant c'') =>
                if c'' == c then .ok () else .error s!"{label}: checked cause {repr c''}"
            | _ => .error s!"{label}: prepareEvalPlan did not report a source invariant"
          else .error s!"{label}: reference cause {repr c'}"
      | e => .error s!"{label}: reference cause {e}"

def d2AcceptedOnBoth (label : String) (sched : ScheduledProgram) : Except String Unit :=
  match evalScheduled (explicitF64Sched sched) scratchX0 with
  | .error _ => .error s!"{label}: evalScheduled refused it"
  | .ok _ =>
      match causeOf (prepareEvalPlan (explicitF64Sched sched) (InputSignature.ofDenseInputs scratchX0)) with
      | none => .ok ()
      | some c => .error s!"{label}: checked plan refused it: {PlanCompileCause.render c}"

def d2NStmt : Stmt :=
  .assign "N" [.free axJ2b]
    { body := { terms := [{ factors := [.read "X0" [.axis axJ2b]] }] }, nonlin := .identity, agg := .min }

run_cmd okOrThrow (d2RefusedOnBoth "D2/bool reader of max scratch"
  (d2Scratch .max [.predicate "R" [axJ2b]] [] [d2Rd "R" .sum]) (.sortCastUnsupported "R" "T"))
run_cmd okOrThrow (d2AcceptedOnBoth "D2/bool reader of sum scratch"
  (d2Scratch .sum [.predicate "R" [axJ2b]] [] [d2Rd "R" .sum]))
run_cmd okOrThrow (d2RefusedOnBoth "D2/min reader of max scratch"
  (d2Scratch .max [] [] [d2Rd "Z" .min]) (.sortCastUnsupported "Z" "T"))
run_cmd okOrThrow (d2AcceptedOnBoth "D2/max reader of max scratch" (d2Scratch .max [] [] [d2Rd "Z" .max]))
run_cmd okOrThrow (d2AcceptedOnBoth "D2/real reader of max scratch" (d2Scratch .max [] [] [d2Rd "Z" .sum]))
run_cmd okOrThrow (d2AcceptedOnBoth "D2/min reader of sum scratch" (d2Scratch .sum [] [] [d2Rd "Z" .min]))
run_cmd okOrThrow (d2RefusedOnBoth "D2/max scratch reads min-plus N"
  (d2Scratch .max [] [d2NStmt] [] "N" (.axis axJ2b)) (.sortCastUnsupported "T" "N"))
run_cmd okOrThrow (d2AcceptedOnBoth "D2/sum scratch reads min-plus N"
  (d2Scratch .sum [] [d2NStmt] [] "N" (.axis axJ2b)))
run_cmd okOrThrow (d2AcceptedOnBoth "D2/min scratch reads min-plus N"
  (d2Scratch .min [] [d2NStmt] [] "N" (.axis axJ2b)))

/-! ## Post-scan consumers through the real pipeline

`Zf[j] := S[j, 2]` reads the finished history of the scan state `S` at a pinned literal. `finalizeScans`
emits it as a `.plain` node after the scan (a pinned read is non-causal inside a recurrence body, so
the old classification made `prepareEvalPlan` reject it with `stateReadNotCausal`). The fixture goes
`tlprog!` → `compileToScheduled` → `prepareEvalPlan`, not a hand-built schedule, and must (a) compile
and (b) read `S`'s materialized outer slot, the same slot the scan publishes. -/

def postReadProg : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l] · W[j]
  Zf[j]      := S[j, 2] }

def postReadInputs : HashMap String DenseTensor :=
  (({} : HashMap String DenseTensor).insert "X" ⟨[2], #[1.0, 2.0]⟩).insert "W" ⟨[2], #[2.0, 3.0]⟩

def postReadSched : Option ScheduledProgram :=
  match postReadProg.explicitF64.compileToScheduled.run 0 with
  | .ok s _ => some s | .error _ _ => none

#guard (postReadSched.map fun s =>
    causeOf (prepareEvalPlan s (InputSignature.ofDenseInputs postReadInputs))) == some none

-- the scan is step 0 and the consumer is the assignment after it; the consumer's only read is the
-- scan's published state slot.
#guard (postReadSched.bind fun s => (prepared s postReadInputs).bind fun p =>
    (scanAt p 0).bind fun sc => (assignAt p 1).map fun a =>
      (a.terms.getD 0 default).factors.map (·.readOrDefault.sourceSlot)
        == sc.states.map (·.destSlot)) == some true

/-! ## Post-scan statements whose scan axis is an ordinary axis

A scan-dependent statement that nothing in the recurrence reads is POST-SCAN: it runs once after the
scan, and the scan axis `l` is an ordinary axis in it (summed if only on the right, ranging if on the
left, usable in a predicate or a mask). One program per extent, `iter l = 3` and `iter l = 4`, with a
scaling recurrence `S[j,l] = X[j]·G[j]^l` whose layers differ, so a wrong slice or a wrong extent is a
different number. The expectations are computed from the inputs by `postRoleExpected`, never read off
an evaluator; `DifferentialTest` compares both backends against them. -/

def postRoleProg3 : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l] · G[j]
  Zc[j]      := S[j, 2] · [l ≥ 1]
  Ysum[j]    := S[j, 2] · V[l]
  Yfree[j]   := S[j, l] · V[l]
  T[j, l]    := S[j, l] · V[l]
  Bc[j, l]   := S[j, 2]
  Sm[j, l.]  := softmax(where l ≤ 1)(S[j, l]) }

def postRoleProg4 : TLProgram := tlprog!{ iter l = 4
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l] · G[j]
  Zc[j]      := S[j, 2] · [l ≥ 1]
  Ysum[j]    := S[j, 2] · V[l]
  Yfree[j]   := S[j, l] · V[l]
  T[j, l]    := S[j, l] · V[l]
  Bc[j, l]   := S[j, 2]
  Sm[j, l.]  := softmax(where l ≤ 1)(S[j, l]) }

/-- The outputs checked by name. -/
def postRoleNames : List String := ["Zc", "Ysum", "Yfree", "T", "Bc", "Sm"]

private def postRoleX : List Float := [1.0, 2.0]
private def postRoleG : List Float := [2.0, 3.0]
private def postRoleV : List Float := [1.0, 10.0, 100.0, 1000.0]

/-- Inputs for extent `n`: `X = [1,2]`, `G = [2,3]`, `V = [1,10,100,1000]` truncated to `n`. -/
def postRoleInputs (n : Nat) : HashMap String DenseTensor :=
  (((({} : HashMap String DenseTensor).insert "X" ⟨[2], postRoleX.toArray⟩).insert "G"
    ⟨[2], postRoleG.toArray⟩).insert "V" ⟨[n], (postRoleV.take n).toArray⟩)

/-- Independent expectation, plain `Float` arithmetic from the inputs: layer `l` of the recurrence is
    `x · g^l`. -/
private def postRoleS (j l : Nat) : Float :=
  postRoleX.getD j 0.0 * (List.replicate l (postRoleG.getD j 0.0)).foldl (· * ·) 1.0

def postRoleExpected (n : Nat) (name : String) : Option DenseTensor :=
  let ls := List.range n
  let js := [0, 1]
  let v (l : Nat) : Float := postRoleV.getD l 0.0
  -- softmax over the allowed layers `l ≤ 1` only; a disallowed layer is exactly 0.
  let sm (j l : Nat) : Float :=
    if l ≤ 1 then Float.exp (postRoleS j l) / (Float.exp (postRoleS j 0) + Float.exp (postRoleS j 1))
    else 0.0
  match name with
  | "Zc"    => some ⟨[2], (js.map fun j =>
      postRoleS j 2 * ((ls.filter (· ≥ 1)).length).toFloat).toArray⟩
  | "Ysum"  => some ⟨[2], (js.map fun j =>
      postRoleS j 2 * (ls.foldl (fun a l => a + v l) 0.0)).toArray⟩
  | "Yfree" => some ⟨[2], (js.map fun j =>
      ls.foldl (fun a l => a + postRoleS j l * v l) 0.0).toArray⟩
  | "T"     => some ⟨[2, n], (js.flatMap fun j => ls.map fun l => postRoleS j l * v l).toArray⟩
  | "Bc"    => some ⟨[2, n], (js.flatMap fun j => ls.map fun _ => postRoleS j 2).toArray⟩
  | "Sm"    => some ⟨[2, n], (js.flatMap fun j => ls.map fun l => sm j l).toArray⟩
  | _       => none

private def postRoleCompiles (p : TLProgram) (n : Nat) : Bool :=
  match p.explicitF64.compileToScheduled.run 0 with
  | .ok s _ => causeOf (prepareEvalPlan s (InputSignature.ofDenseInputs (postRoleInputs n))) == none
  | .error _ _ => false

#guard postRoleCompiles postRoleProg3 3
#guard postRoleCompiles postRoleProg4 4

/-- A not-fed post statement reading the state at a POSITIVE SHIFT: `D[j,l] = S[j,l+1]·V[l]`. At the
    last step `l = 2` the read `S[j, 3]` is out of range and zero-pads (a free shifted read is not a
    pinned literal, so `plainStatePinOutOfRange` does not apply). -/
def postRoleShiftProg : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l] · G[j]
  D[j, l]    := S[j, l + 1] · V[l] }

/-- Independent expectation of `D` at extent 3: `S[j,l+1]·V[l]`, and exactly 0 at `l = 2`. -/
def postRoleShiftExpected : DenseTensor :=
  ⟨[2, 3], ([0, 1].flatMap fun j => [0, 1, 2].map fun l =>
    if l + 1 < 3 then postRoleS j (l + 1) * postRoleV.getD l 0.0 else 0.0).toArray⟩

#guard postRoleCompiles postRoleShiftProg 3

/-! ## A source-reachable seeded free slot, through the REFERENCE

`S[j, 0, l]` / `S[j., l +1, l]` carries the iteration axis `l` as a `.free` slot beside its own
`.iterAt`/`.iterNext` slot. It COMPILES from source text. The checked plan refuses it in
`compileScan` Phase 1 with `duplicateAxisInLhs` (asserted below), and the reference evaluator must
refuse it with `EvalError.scanSeededAxisAsOutput`: the reference seeds `l` for each statement and used
to drop the `.free l` slot, so the old reference ACCEPTED the program and returned a `[2, 3, 3]`-shaped
`S` whose base write landed only in cell `(0, 0)` of the base face. `ScanTest.lean` pins the same
refusal on a hand-built `Stmt` mirror (`SRC`); this is the same program as `tlprog!` source text, so
dropping the reference guard in `checkScanStructure` turns this pin red. -/

def seededSrcProg : TLProgram := tlprog!{ iter l = 3
  S[j, 0, l]     := X[j, l]
  S[j., l +1, l] := softmax(where l ≤ 0)(S[j, l, l]) }

def seededSrcInputs : HashMap String DenseTensor :=
  ({} : HashMap String DenseTensor).insert "X" ⟨[2, 3], #[1.0, 3.0, 5.0, 2.0, 4.0, 6.0]⟩

/-- Compiles from source; the plan refuses it (`duplicateAxisInLhs`) and the reference refuses it
    (`scanSeededAxisAsOutput`), both naming scan/state `S`, the BASE statement 0, and `l`'s uid. -/
def seededSrcCheck : Except String Unit :=
  match seededSrcProg.explicitF64.compileToScheduled.run 0 with
  | .error _ _ => .error "seededSrc: the source program no longer compiles"
  | .ok sched _ =>
    match sched.decls.findSome? (fun | .iter ax _ => some ax.uid | _ => none) with
    | none => .error "seededSrc: no `iter` declaration for l"
    | some u =>
      if causeOf (prepareEvalPlan (explicitF64Sched sched)
          (InputSignature.ofDenseInputs seededSrcInputs))
          != some (.scan (.duplicateAxisInLhs "S" "S" true 0 u)) then
        .error "seededSrc: the plan no longer refuses with duplicateAxisInLhs"
      else
        match evalScheduledF64 sched seededSrcInputs with
        | .ok rep => .error s!"seededSrc: the reference ACCEPTED it, S shape {repr (rep.env["S"]?.map (·.shape))}"
        | .error f =>
          match f.error with
          | .scanSeededAxisAsOutput "S" "S" true 0 v =>
              if v == u then .ok () else .error s!"seededSrc: refusal names uid {v}, expected {u}"
          | e => .error s!"seededSrc: wrong reference refusal: {e}"
run_cmd match seededSrcCheck with | .ok _ => pure () | .error m => throwError m

/-! ## Scan scratch scatter: reference == checked Dense, bitwise

A single-writer real (sum) scatter into step-local scratch is admitted on BOTH paths: the checked plan
(`BlockStep.scatter`, placed by the top-level `ScatterPlan` worker) and the reference
(`Eval/Scan.lean`: source basis `scanScatterSourceAxes`, ⊕ fold via `writeScanStmtSlice` onto a fresh
`0_K` tensor every step). The Python differential compares only the checked path with JAX, so these
pins are what tie the REFERENCE to it. Three shapes: `ssTconv` (transposed conv `Up[2p+k, d]` with a
summed RHS-only axis `f`), `ssNn` (nearest-neighbour multi-axis row, `k` on both sides), `ssCollide`
(`Up[p+j, d]`, overlapping rows: cells receive 1..3 distinct contributions, so overwrite instead of
⊕ changes the value). Each is run for 2 steps, so the scratch feeds the state. `ssTwoWriters` must
still be refused by both paths with `duplicateScratchProducer`. -/

def ssGen (seed : Float) (n : Nat) : Array Float :=
  (Array.range n).map fun i => Float.sin (seed + 0.7 * i.toFloat) * 0.5
def ssEnv (xs : List (String × List Nat)) : HashMap String DenseTensor :=
  HashMap.ofList (xs.zipIdx.map fun ((n, s), i) =>
    (n, ⟨s, ssGen (i.toFloat + 1.0) (s.foldl (· * ·) 1)⟩))
def ssSched (prog : TLProgram) : Except String ScheduledProgram :=
  match prog.compileToScheduled.run 0 with
  | .error _ _ => .error "source program no longer compiles"
  | .ok s _ => .ok s

/-- `prog` is ACCEPTED by `prepareEvalPlan`, runs on the checked Dense path, is accepted by the
    reference, and the two `Z` histories are bit-identical (same shape, same `Float.toBits`). -/
def ssRefEqDense (name : String) (prog : TLProgram) (env : HashMap String DenseTensor) :
    Except String Unit := do
  let sched ← ssSched prog
  let p ← match prepareEvalPlan sched (InputSignature.ofDenseInputs env) with
    | .error f => throw s!"{name}: expected acceptance, got {PlanCompileCause.render f.cause}"
    | .ok p => pure p
  let d ← match runPreparedDense p env with
    | .error f => throw s!"{name}: checked run failed: {repr f.cause}"
    | .ok r => match r.env["Z"]? with
      | some t => pure t | none => throw s!"{name}: checked path produced no Z"
  let r ← match evalScheduled sched env with
    | .error f => throw s!"{name}: reference refused: {f.error}"
    | .ok r => match r.env["Z"]? with
      | some t => pure t | none => throw s!"{name}: reference produced no Z"
  unless d.shape == r.shape && d.data.map Float.toBits == r.data.map Float.toBits do
    throw s!"{name}: reference != checked Dense\n ref   {repr r.data}\n dense {repr d.data}"

def ssTconv : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis p : ℕ = 4
  axis k : ℕ = 2
  tensor f64 X0(o, c), W1(d, c), Wt(d, k, f), Wo(c, d)
  tensor f64 Z(o, c, t), E2(p, f), Up(o, d), Y3(o, c)
  Z[o, c, 0] := X0[o, c]
  E2[p, f] := relu(W1[f, c] · Z[2 * p, c, t])
  Up[2 * p + k, d] := Wt[d, k, f] · E2[p, f]
  Y3[o, c] := Wo[c, d] · Up[o, d]
  Z[o, c, t +1] := Z[o, c, t] + Y3[o, c]
}
def ssTconvEnv := ssEnv [("X0", [8, 2]), ("W1", [3, 2]), ("Wt", [3, 2, 3]), ("Wo", [2, 3])]

def ssNn : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis p : ℕ = 4
  axis k : ℕ = 2
  tensor f64 X0(o, c), Wn(d, c), Gk(k), Wo(c, d)
  tensor f64 Z(o, c, t), Q(p, d), Up(o, d), Y3(o, c)
  Z[o, c, 0] := X0[o, c]
  Q[p, d] := Wn[d, c] · Z[2 * p, c, t]
  Up[2 * p + k, d] := Gk[k] · Q[p, d]
  Y3[o, c] := Wo[c, d] · Up[o, d]
  Z[o, c, t +1] := Z[o, c, t] + Y3[o, c]
}
def ssNnEnv := ssEnv [("X0", [8, 2]), ("Wn", [3, 2]), ("Gk", [2]), ("Wo", [2, 3])]

def ssCollide : TLProgram := tlprog!{
  iter t = 3
  axis p : ℕ = 4
  axis j : ℕ = 3
  tensor f64 X0(o, c), We(f, c), W(d, j, f), Wo(c, d)
  tensor f64 Z(o, c, t), E(p, f), Up(o, d), Y3(o, c)
  Z[o, c, 0] := X0[o, c]
  E[p, f] := We[f, c] · Z[p, c, t]
  Up[p + j, d] := W[d, j, f] · E[p, f]
  Y3[o, c] := Wo[c, d] · Up[o, d]
  Z[o, c, t +1] := Z[o, c, t] + Y3[o, c]
}
def ssCollideEnv := ssEnv [("X0", [6, 2]), ("We", [2, 2]), ("W", [2, 3, 2]), ("Wo", [2, 2])]

run_cmd match ssRefEqDense "ssTconv" ssTconv ssTconvEnv with
  | .ok _ => pure () | .error m => throwError m
run_cmd match ssRefEqDense "ssNn" ssNn ssNnEnv with
  | .ok _ => pure () | .error m => throwError m
run_cmd match ssRefEqDense "ssCollide" ssCollide ssCollideEnv with
  | .ok _ => pure () | .error m => throwError m

/-! A repeated axis in one scratch slot (`Up[2 * p, p]`, `Up[p + j, p + j]`) is a diagonal placement,
admitted on BOTH paths for scratch scatters (state rows keep `duplicateAxisInLhs`). `ssDiag` writes the
cells `(2p, p)`; `ssDiagCollide` writes `(p + j, p + j)`, so a cell on the diagonal receives 1..3
contributions and overwrite instead of the ⊕ fold changes the value. -/
def ssDiag : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis p : ℕ = 4
  tensor f64 X0(o, c), W1(f, c), V(f), Wo(c, d)
  tensor f64 Z(o, c, t), E2(p, f), Up(o, d), Y3(o, c)
  Z[o, c, 0] := X0[o, c]
  E2[p, f] := relu(W1[f, c] · Z[2 * p, c, t])
  Up[2 * p, p] := V[f] · E2[p, f]
  Y3[o, c] := Wo[c, d] · Up[o, d]
  Z[o, c, t +1] := Z[o, c, t] + Y3[o, c]
}
def ssDiagEnv := ssEnv [("X0", [8, 2]), ("W1", [3, 2]), ("V", [3]), ("Wo", [2, 4])]

def ssDiagCollide : TLProgram := tlprog!{
  iter t = 3
  axis p : ℕ = 4
  axis j : ℕ = 3
  tensor f64 X0(o, c), We(f, c), W(j, f), Wo(c, d)
  tensor f64 Z(o, c, t), E(p, f), Up(o, d), Y3(o, c)
  Z[o, c, 0] := X0[o, c]
  E[p, f] := We[f, c] · Z[p, c, t]
  Up[p + j, p + j] := W[j, f] · E[p, f]
  Y3[o, c] := Wo[c, d] · Up[o, d]
  Z[o, c, t +1] := Z[o, c, t] + Y3[o, c]
}
def ssDiagCollideEnv := ssEnv [("X0", [6, 2]), ("We", [2, 2]), ("W", [3, 2]), ("Wo", [2, 6])]

run_cmd match ssRefEqDense "ssDiag" ssDiag ssDiagEnv with
  | .ok _ => pure () | .error m => throwError m
run_cmd match ssRefEqDense "ssDiagCollide" ssDiagCollide ssDiagCollideEnv with
  | .ok _ => pure () | .error m => throwError m

def ssTwoWriters : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis p : ℕ = 4
  tensor f64 X0(o, c), Wn(d, c), Wo(c, d)
  tensor f64 Z(o, c, t), Q(p, d), Up(o, d), Y3(o, c)
  Z[o, c, 0] := X0[o, c]
  Q[p, d] := Wn[d, c] · Z[2 * p, c, t]
  Up[2 * p, d] := Q[p, d]
  Up[2 * p + 1, d] := Q[p, d]
  Y3[o, c] := Wo[c, d] · Up[o, d]
  Z[o, c, t +1] := Z[o, c, t] + Y3[o, c]
}
def ssTwoWritersEnv := ssEnv [("X0", [8, 2]), ("Wn", [3, 2]), ("Wo", [2, 3])]

/-- Two scatter writers of one scratch: refused by the plan AND the reference, by exact constructor
    (recurrence statements 1 and 2 both produce `Up`). -/
def ssTwoWritersCheck : Except String Unit := do
  let sched ← ssSched ssTwoWriters
  let cause := causeOf (prepareEvalPlan sched (InputSignature.ofDenseInputs ssTwoWritersEnv))
  unless cause == some (.scan (.duplicateScratchProducer "Q" "Up" 1 2)) do
    throw s!"ssTwoWriters: plan cause {(cause.map PlanCompileCause.render)}, expected duplicateScratchProducer Q Up 1 2"
  match evalScheduled sched ssTwoWritersEnv with
  | .ok _ => throw "ssTwoWriters: the reference ACCEPTED two scratch scatter writers"
  | .error f => match f.error with
    | .duplicateScratchProducer "Q" "Up" 1 2 => pure ()
    | e => throw s!"ssTwoWriters: wrong reference refusal: {e}"
run_cmd match ssTwoWritersCheck with | .ok _ => pure () | .error m => throwError m

/-! Review-A follow-ups. Cells no write covers hold the identity: `Up[2*p, d]` covers only the even
rows of `Up` (o = 8), so after one step the odd rows of `Z` are EXACTLY the previous odd rows (the
fresh scratch's `0` added), while every even row moved. -/
def ssUncovered : TLProgram := tlprog!{
  iter t = 3
  axis o : ℕ = 8
  axis p : ℕ = 4
  tensor f64 X0(o, d), Q(p, d)
  tensor f64 Z(o, d, t), Up(o, d)
  Z[o, d, 0] := X0[o, d]
  Up[2 * p, d] := Q[p, d]
  Z[o, d, t +1] := Z[o, d, t] + Up[o, d]
}
def ssUncoveredEnv := ssEnv [("X0", [8, 3]), ("Q", [4, 3])]
def ssUncoveredCheck : Except String Unit := do
  ssRefEqDense "ssUncovered" ssUncovered ssUncoveredEnv
  let sched ← ssSched ssUncovered
  let z ← match evalScheduled sched ssUncoveredEnv with
    | .ok r => match r.env["Z"]? with | some t => pure t | none => throw "ssUncovered: no Z"
    | .error f => throw s!"ssUncovered: reference refused: {f.error}"
  let at3 (o d t : Nat) := z.get! [o, d, t]
  for o in List.range 8 do
    for d in List.range 3 do
      let same := (at3 o d 1).toBits == (at3 o d 0).toBits
      if o % 2 == 1 && !same then throw s!"ssUncovered: uncovered row {o} changed"
      if o % 2 == 0 && same then throw s!"ssUncovered: covered row {o} did not change"
run_cmd match ssUncoveredCheck with | .ok _ => pure () | .error m => throwError m

/-- One scan `bad` over `s6l` (`n` entries) whose step holds the hand-built scratch statement. -/
def ssSchedOf (decls : List Decl) (stmts : List ScanStmt) : ScheduledProgram :=
  explicitF64Sched
    { decls, stmts, env := {}, extNames := {"X3", "X6", "Y3", "Z32"}, explicitSizes := {} }
def ssScratchSched (scratch : Stmt) (n : Nat := 3) : ScheduledProgram :=
  ssSchedOf (.iter s6l n :: s6Decls.drop 1)
    [.scan "bad" [s6l] [.assign "S" [.iterAt s6l 0] (s6rhs "X3" [.const 0])]
      [scratch, .assign "S" [.iterNext s6l] (s6rhs "S" [.axis s6l])] false]
def ssRefRefuses (sched : ScheduledProgram) (ok : EvalError → Bool) : Bool :=
  match evalScheduled sched s6Inputs with | .ok _ => false | .error f => ok f.error
def ssPlanCause (sched : ScheduledProgram) : Option PlanCompileCause :=
  causeOf (prepareEvalPlan sched (InputSignature.ofDenseInputs s6Inputs))

-- Scratch-slot discipline: each row the checked plan refuses, the reference now refuses too
-- (`checkScratchScatters`). Constant slot:
def ssConstSlot := ssScratchSched (.scatter "T" [.affine (.const 3), .free s6j] (s6rhs "X3" [.axis s6j]))
#guard ssPlanCause ssConstSlot == some (.capability (.scatterOrAffineLhs "T: constant affine LHS slot"))
#guard ssRefRefuses ssConstSlot (fun | .scanWriteRowNotAdmitted "bad" "T" false 0 0 => true | _ => false)
-- `.iterAt` / `.iterNext` slot on the scan axis:
def ssIterAtSlot := ssScratchSched (.scatter "T" [.affine (.scale 2 s6j), .iterAt s6l 0] (s6rhs "X3" [.axis s6j]))
#guard ssPlanCause ssIterAtSlot == some (.scan (.iterAtInStepBlock "bad" "T" 0 s6l.uid))
#guard ssRefRefuses ssIterAtSlot (fun | .scanSeededAxisAsOutput "bad" "T" false 0 u => u == s6l.uid | _ => false)
def ssIterNextSlot := ssScratchSched (.scatter "T" [.affine (.scale 2 s6j), .iterNext s6l] (s6rhs "X3" [.axis s6j]))
#guard ssPlanCause ssIterNextSlot == some (.scan (.orphanAdvancingResult "bad" "T" 0))
#guard ssRefRefuses ssIterNextSlot (fun | .scanSeededAxisAsOutput "bad" "T" false 0 u => u == s6l.uid | _ => false)
-- Out-of-range image with a history extent of 1 (no step runs): refused statically on both paths.
def ssRangeNoStep := retargetT s6q
  (ssScratchSched (.scatter "T" [.affine (.affine (-1) [(1, s6j)])] (s6rhs "X3" [.axis s6j])) 1)
#guard ssPlanCause ssRangeNoStep == some (.shape (.scatterImageOutOfRange "T" 0 (-1) 1 2))
#guard ssRefRefuses ssRangeNoStep (fun | .scatterWriteOutOfRange "T" [-1] [0] => true | _ => false)
-- A `.freeNorm` marker on an identity scratch scatter: refused by the plan (`resolveNonlinAxis`) as by
-- the reference (`checkNormMarkers`).
def ssFreeNormSlot := ssScratchSched
  (.scatter "T" [.affine (.scale 2 s6j), .freeNorm s6q] (s6rhs "Z32" [.axis s6j, .axis s6q]))
#guard ssPlanCause ssFreeNormSlot == some (.nonlin (.unmarkedReductionAxis "T" 1))
#guard ssRefRefuses ssFreeNormSlot (fun _ => true)

/-- A scratch scatter's compute reads an EARLIER scan's published state `G` at an out-of-range literal
    pin (`G[j, 7]`, history extent 3): the checked plan's block pin check covers the scatter's compute
    half (`checkScanBlockStatePins`), as the reference's `checkPlainStateReads` does. -/
def ssPinR : AxisSpec := ⟨"ssPinR", 6090, .nat⟩
def ssPinSched (pin : Int) : ScheduledProgram :=
  retargetT s6k <| ssSchedOf (.iter ssPinR 3 :: s6Decls)
    [.scan "A" [s6l] [.assign "G" [.free s6j, .iterAt s6l 0] (s6rhs "X3" [.axis s6j])]
        [.assign "G" [.free s6j, .iterNext s6l] (s6rhs "G" [.axis s6j, .axis s6l])] false,
      .scan "B" [ssPinR] [.assign "S" [.iterAt ssPinR 0] (s6rhs "X3" [.const 0])]
        [.scatter "T" [.affine (.scale 2 s6j)] (s6rhs "G" [.axis s6j, .const pin]),
         .assign "S" [.iterNext ssPinR] (s6rhs "S" [.axis ssPinR])] false]
#guard ssPlanCause (ssPinSched 7) == some (.scan (.plainStatePinOutOfRange "G" 1 0 0 1 7 3))
#guard ssRefRefuses (ssPinSched 7) (fun _ => true)
#guard ssPlanCause (ssPinSched 1) == none && !ssRefRefuses (ssPinSched 1) (fun _ => true)

/-! ### Reference-alignment: a plain read of a scan state pinned out of range on an advancing dimension

Reference-side twins of the checked-plan fixtures above (`plainReadAfterScans`, `plainReadAfterCoupled`,
whose doc states the geometry; they live here, not in `Eval/ScanTest`, so that file imports no other test
module and a mutant of `Eval/Scan.lean` is seen failing its own pins, not an upstream test's): a plain statement reading a scan state at a literal outside
`[0, extent)` on an ADVANCING dimension names a history slot that does not exist, so the reference
rejects it exactly where `prepareEvalPlan` does (`plainStatePinOutOfRange`). Free, shifted and
non-advancing-dimension reads keep the zero-pad. Each REJECT is pinned on both backends at once. -/

/-- The reference's outcome for `sched` against the explicit-f64 declarations. -/
private def refPlain (sched : ScheduledProgram) (inputs : HashMap String DenseTensor) :
    Except EvalFailure EvalReport :=
  evalScheduled (explicitF64Sched sched) inputs

/-- A REJECT row: the reference raises the wanted `EvalError` AND the checked plan the wanted cause. -/
private def rejectedOnBoth (what : String) (ref : Except EvalFailure EvalReport)
    (chk : Option Plan.PlanCompileCause) (wantRef : EvalError → Bool)
    (wantChk : Plan.PlanCompileCause) : Except String Unit :=
  match ref with
  | .ok _ => .error s!"{what}: the reference accepted a pinned out-of-range state read"
  | .error f =>
      if !wantRef f.error then .error s!"{what}: wrong reference rejection: {f.error}"
      else if chk != some wantChk then .error s!"{what}: the checked plan disagrees"
      else .ok ()

private def pinnedStateReadRejects : Except String Unit := do
  let one (lhs : List LHSSlot) (f : Factor) :=
    (refPlain (plainReadAfterScans lhs f) rejInputs,
     plainReadAfterScansCause lhs f)
  let coupled (lhs : List LHSSlot) (f : Factor) :=
    (refPlain (plainReadAfterCoupled lhs f) coupledInputs,
     plainReadAfterCoupledCause lhs f)
  -- one-axis state `S`, extent 3: pinned at the extent, pinned negative, through a unary factor.
  let (r, c) := one [] (.read "S" [.const 3])
  rejectedOnBoth "S[3]" r c
    (fun | .plainStatePinOutOfRange "S" "Y" 0 3 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 3 3))
  let (r, c) := one [] (.read "S" [.const (-1)])
  rejectedOnBoth "S[-1]" r c
    (fun | .plainStatePinOutOfRange "S" "Y" 0 (-1) 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 (-1) 3))
  let (r, c) := one [] (.unaryFn .exp "S" [.const 3])
  rejectedOnBoth "exp S[3]" r c
    (fun | .plainStatePinOutOfRange "S" "Y" 0 3 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 3 3))
  -- the same read through a top-level scatter (`Y[2l] += S[k] * X[l]`): both backends check it.
  let scat (k : Int) :=
    (refPlain (scatterReadAfterScans k) rejInputs,
     scatterReadAfterScansCause k)
  let (r, c) := scat 3
  rejectedOnBoth "scatter S[3]" r c
    (fun | .plainStatePinOutOfRange "S" "Y" 0 3 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 3 3))
  let (r, c) := scat (-1)
  rejectedOnBoth "scatter S[-1]" r c
    (fun | .plainStatePinOutOfRange "S" "Y" 0 (-1) 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 (-1) 3))
  -- two-axis state `G` (dims `(r, j, c)`, advancing 0 and 2), each advancing dim on its own.
  let (r, c) := coupled [.free axJ]
    (.read "G" [.const 3, .axis axJ, .const 2])
  rejectedOnBoth "G[3,j,2]" r c
    (fun | .plainStatePinOutOfRange "G" "Y" 0 3 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "G" 1 0 0 0 3 3))
  let (r, c) := coupled [.free axJ]
    (.read "G" [.const 0, .axis axJ, .const 3])
  rejectedOnBoth "G[0,j,3]" r c
    (fun | .plainStatePinOutOfRange "G" "Y" 2 3 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "G" 1 0 0 2 3 3))

run_cmd do
  match pinnedStateReadRejects with
  | .error m => throwError m
  | .ok () => pure ()

-- A LATER scan's base or step block reading an earlier scan's state `S` at a pinned out-of-range
-- literal is the same error on both backends (`laterScanReadsState`, third statement `T`; the
-- reference names the block statement's lhs `T` as the offender).
private def laterScanReadRejects : Except String Unit := do
  let one (inBase : Bool) (f : Factor) :=
    (refPlain (laterScanReadsState inBase f) rejInputs,
     laterScanReadCause inBase f)
  let (r, c) := one true (.read "S" [.const 3])
  rejectedOnBoth "base S[3]" r c
    (fun | .plainStatePinOutOfRange "S" "T" 0 3 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 3 3))
  let (r, c) := one true (.read "S" [.const (-1)])
  rejectedOnBoth "base S[-1]" r c
    (fun | .plainStatePinOutOfRange "S" "T" 0 (-1) 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 (-1) 3))
  let (r, c) := one false (.read "S" [.const 3])
  rejectedOnBoth "step S[3]" r c
    (fun | .plainStatePinOutOfRange "S" "T" 0 3 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 0 1 0 3 3))
  let (r, c) := one false (.read "S" [.const (-1)])
  rejectedOnBoth "step S[-1]" r c
    (fun | .plainStatePinOutOfRange "S" "T" 0 (-1) 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 0 1 0 (-1) 3))

run_cmd do
  match laterScanReadRejects with
  | .error m => throwError m
  | .ok () => pure ()

-- ACCEPT neighbours for a later scan's block: pinned in range reads `S`'s own slot (`S0 = 1`, so
-- the pad `0` and the slot value differ), and a shifted step read still zero-pads at `l = 0`.
run_cmd do
  let ax := axL
  let run (inBase : Bool) (f : Factor) :=
    match refPlain (laterScanReadsState inBase f) rejInputs with
    | .error e => throwError s!"later scan read: {e.error}"
    | .ok rep => match rep.env["S"]?, rep.env["T"]? with
        | some S, some T => pure (S, T)
        | _, _ => throwError "later scan read: no S or T in the report"
  let (S, T) ← run true (.read "S" [.const 2])
  unless S.data[2]! != 0 && T.shape == [3] && T.data == #[S.data[2]!, S.data[2]!, S.data[2]!] do
    throwError s!"base S[2] must read S's last slot: S {repr S.data}, T {repr T.data}"
  let (S, T) ← run false (.read "S" [.const 2])
  unless S.data[2]! != 0 && T.data == #[1.0, S.data[2]!, S.data[2]! * S.data[2]!] do
    throwError s!"step S[2] must read S's last slot: S {repr S.data}, T {repr T.data}"
  let (_, T) ← run false (.read "S" [.shift ax (-1)])
  unless T.data == #[1.0, 0.0, 0.0] do
    throwError s!"step S[l-1] must zero-pad at l = 0: T {repr T.data}"
  let (S, T) ← run false (.read "S" [.axis ax])
  unless T.data == #[1.0, S.data[0]!, S.data[0]! * S.data[1]!] do
    throwError s!"step S[l] must read S slice by slice: S {repr S.data}, T {repr T.data}"

-- ACCEPT neighbours, one-axis state `S`. A pin at the last slot reads `S`'s own slice; a free read
-- is the whole state; `l - 1` at `l = 0` and `l + 1` at `l = 2` still zero-pad (the pad is `0`).
run_cmd do
  let run (lhs : List LHSSlot) (f : Factor) :=
    refPlain (plainReadAfterScans lhs f) rejInputs
  let ax := axL
  let outs (what : String) (lhs : List LHSSlot) (f : Factor) : Except String (DenseTensor × DenseTensor) :=
    match run lhs f with
    | .error e => .error s!"{what}: {e.error}"
    | .ok rep => match rep.env["S"]?, rep.env["Y"]? with
        | some S, some Y => .ok (S, Y)
        | _, _ => .error s!"{what}: no S or Y in the report"
  let fail (m : String) : Lean.Elab.Command.CommandElabM Unit := throwError m
  match outs "S[2]" [] (.read "S" [.const 2]) with
  | .error m => fail m
  | .ok (S, Y) =>
      unless S.shape == [3] && Y.data == #[S.data[2]!] do
        fail s!"S[2] must read S's own last slot: S {repr S.data}, Y {repr Y.data}"
  match outs "S[l]" [.free ax] (.read "S" [.axis ax]) with
  | .error m => fail m
  | .ok (S, Y) => unless Y.data == S.data do fail s!"S[l] must equal S: {repr S.data} vs {repr Y.data}"
  match outs "S[l-1]" [.free ax] (.read "S" [.shift ax (-1)]) with
  | .error m => fail m
  | .ok (S, Y) =>
      unless Y.data == #[(0 : Float), S.data[0]!, S.data[1]!] do
        fail s!"S[l-1] must zero-pad at l = 0: S {repr S.data}, Y {repr Y.data}"
  match outs "S[l+1]" [.free ax] (.read "S" [.shift ax 1]) with
  | .error m => fail m
  | .ok (S, Y) =>
      unless Y.data == #[S.data[1]!, S.data[2]!, (0 : Float)] do
        fail s!"S[l+1] must zero-pad at l = 2: S {repr S.data}, Y {repr Y.data}"

-- ACCEPT neighbour through a scatter: `Y[2l] += S[2] * X[l]` reads `S`'s own last slot, so
-- `Y[2l] = S[2] * X[l]` (X = [1, 2, 3]) and the odd destination slots stay zero (extent 6).
run_cmd do
  match refPlain (scatterReadAfterScans 2) rejInputs with
  | .error e => throwError s!"scatter S[2]: {e.error}"
  | .ok rep => match rep.env["S"]?, rep.env["Y"]? with
      | some S, some Y =>
          unless Y.data == #[S.data[2]! * 1.0, 0.0, S.data[2]! * 2.0, 0.0, S.data[2]! * 3.0, 0.0] do
            throwError s!"scatter S[2] must read S's own last slot: S {repr S.data}, Y {repr Y.data}"
      | _, _ => throwError "scatter S[2]: no S or Y in the report"

-- ACCEPT neighbours, two-axis state `G`: in range on both advancing dims reads the state's slice;
-- an out-of-range pin on the NON-advancing dimension `j` (extent 2, pinned at 5) zero-pads.
run_cmd do
  let axR := axR; let axC := axC
  let axJ := axJ
  let run (lhs : List LHSSlot) (f : Factor) :=
    refPlain (plainReadAfterCoupled lhs f) coupledInputs
  match run [.free axJ] (.read "G" [.const 2, .axis axJ, .const 2]) with
  | .error e => throwError s!"G[2,j,2]: {e.error}"
  | .ok rep => match rep.env["G"]?, rep.env["Y"]? with
      | some G, some Y =>
          unless G.shape == [3, 2, 3] && Y.data == #[G.data[14]!, G.data[17]!] do
            throwError s!"G[2,j,2] must read G's slice: G {repr G.data}, Y {repr Y.data}"
      | _, _ => throwError "G[2,j,2]: no G or Y in the report"
  match run [.free axR, .free axC] (.read "G" [.axis axR, .const 5, .axis axC]) with
  | .error e => throwError s!"G[r,5,c]: a non-advancing pin must keep the zero-pad, got {e.error}"
  | .ok rep => match rep.env["Y"]? with
      | some Y => unless Y.data == Array.replicate 9 (0 : Float) do
          throwError s!"G[r,5,c] must read zeros: {repr Y.data}"
      | none => throwError "G[r,5,c]: no Y in the report"

-- The offending read in a later TERM (`Y[l] := X[l] + S[k]`) is the same error on both backends,
-- and the checked plan reports term 1. Each REJECT row asserts both backends on the SAME schedule.
private def laterTermReadRejects : Except String Unit := do
  let one (k : Int) :=
    (refPlain (twoTermReadAfterScans k) rejInputs,
     twoTermReadAfterScansCause k)
  let (r, c) := one 3
  rejectedOnBoth "X[l] + S[3]" r c
    (fun | .plainStatePinOutOfRange "S" "Y" 0 3 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 1 0 0 3 3))
  let (r, c) := one (-1)
  rejectedOnBoth "X[l] + S[-1]" r c
    (fun | .plainStatePinOutOfRange "S" "Y" 0 (-1) 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 1 0 0 (-1) 3))

-- Two advancing dims of one state with DIFFERENT extents (`coupledSched4`: `G` is `[3, 2, 4]`):
-- each is checked against its own extent, on both backends.
private def mixedExtentRejects : Except String Unit := do
  let coupled (f : Factor) :=
    (refPlain (plainReadAfterCoupled4 [.free axJ] f)
       coupledInputs,
     plainReadAfterCoupled4Cause [.free axJ] f)
  let (r, c) := coupled (.read "G" [.const 3, .axis axJ, .const 0])
  rejectedOnBoth "G4[3,j,0]" r c
    (fun | .plainStatePinOutOfRange "G" "Y" 0 3 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "G" 1 0 0 0 3 3))
  let (r, c) := coupled (.read "G" [.const 1, .axis axJ, .const 4])
  rejectedOnBoth "G4[1,j,4]" r c
    (fun | .plainStatePinOutOfRange "G" "Y" 2 4 4 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "G" 1 0 0 2 4 4))

run_cmd do
  match laterTermReadRejects with
  | .error m => throwError m
  | .ok () => pure ()
  match mixedExtentRejects with
  | .error m => throwError m
  | .ok () => pure ()

-- ACCEPT neighbours: the later-term read at the last slot is `X[l] + S[2]` slice-wise; `G[0,j,3]`
-- is out of range of dim 0 (extent 3) but in range of dim 2 (extent 4), so it reads G's slice
-- (flat index `r*8 + j*4 + c`: 3 and 7; both are 0 here, the observed diagonal state leaves column
-- `c = 3` of row `r = 0` unwritten, so acceptance, not the value, is the pin); an out-of-range pin on an INPUT (`X[9]`) or on an earlier
-- plain statement's destination (`Z[9]`) keeps the zero-pad, so `Y[l] = pad * X[l] = 0`.
run_cmd do
  match refPlain (twoTermReadAfterScans 2) rejInputs with
  | .error e => throwError s!"X[l] + S[2]: {e.error}"
  | .ok rep => match rep.env["S"]?, rep.env["Y"]? with
      | some S, some Y =>
          unless S.data[2]! != 0 && Y.data == #[1.0 + S.data[2]!, 2.0 + S.data[2]!, 3.0 + S.data[2]!] do
            throwError s!"X[l] + S[2] must be X + S's last slot: S {repr S.data}, Y {repr Y.data}"
      | _, _ => throwError "X[l] + S[2]: no S or Y in the report"
  match refPlain (plainReadAfterCoupled4 [.free axJ]
      (.read "G" [.const 0, .axis axJ, .const 3])) coupledInputs with
  | .error e => throwError s!"G4[0,j,3]: {e.error}"
  | .ok rep => match rep.env["G"]?, rep.env["Y"]? with
      | some G, some Y =>
          unless G.shape == [3, 2, 4] && Y.shape == [2] && Y.data == #[G.data[3]!, G.data[7]!] do
            throwError s!"G4[0,j,3] must read G's slice: G {repr G.data}, Y {repr Y.data}"
      | _, _ => throwError "G4[0,j,3]: no G or Y in the report"
  for viaPlainDest in [false, true] do
    match refPlain (nonStateReadAfterScans viaPlainDest)
        rejInputs with
    | .error e => throwError s!"non-state pinned read (plain dest {viaPlainDest}): {e.error}"
    | .ok rep => match rep.env["Y"]? with
        | some Y => unless Y.shape == [3] && Y.data == #[0.0, 0.0, 0.0] do
            throwError s!"non-state pinned read (plain dest {viaPlainDest}) must zero-pad: {repr Y.data}"
        | none => throwError s!"non-state pinned read (plain dest {viaPlainDest}): no Y"

/-! ## Order of the compile phases, and `analyzeScan` (D2)

`compileScan` is `analyzeScan`, then the base block, then the step block, then the source-facing write checks, then
assembly with the causality locator. A program with two defects, one per adjacent phase, reports the EARLIER phase's
error. Each single-defect donor is pinned above (2.4, 2.6, 2.7); these fixtures violate both conditions at once. -/

-- the 2.4 base-state-read statement, and the 2.4 forward scratch read (statement `U` reads `T` before its producer)
private def baseReadsState : Stmt := .assign "S" [.iterAt axL 1]
  { body := { terms := [{ factors := [.read "S" [.axis axL]] }] }, nonlin := .identity }
private def forwardReadU : Stmt :=
  .assign "U" [] { body := { terms := [{ factors := [.read "T" []] }] }, nonlin := .identity }

-- P1 base block before step block: both blocks have a read-availability defect; the base one is reported.
#guard rej [okBase, baseReadsState] [forwardReadU, scratchT, okRecur]
  == some (.scan (.stateReadInBaseBlock "sc" 1 "S"))
-- P1' accept-neighbour (clone P1, base defect removed): the step block's defect is reported.
#guard rej [okBase] [forwardReadU, scratchT, okRecur]
  == some (.scan (.blockReadNotAvailable "sc" false 0 "T" .forwardReference))

-- P2 write checks before causality: an interior-only base write AND a look-ahead step read; the write check wins.
private def lookAheadRecur : Stmt := .assign "S" [.iterNext axL]
  { body := { terms := [{ factors := [.read "S" [.shift axL 1]] }] }, nonlin := .identity }
#guard rej [.assign "S" [.iterAt axL 1]
      { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }] [lookAheadRecur]
  == some (.scan (.baseWriteNotAtBoundary "sc" "S" 0))
-- P2' accept-neighbour (clone P2, boundary base write): the causality violation is reported.
#guard rej [okBase] [lookAheadRecur] == some (.scan (.stateReadNotCausal "sc" "S" 0 0 0))

-- `analyzeScan` alone, with no emission: it accepts a scan whose base block has an EMISSION-phase defect
-- (`baseReadsState`), and reports the state `S` with the shapes, advancing dimension and `0_K` the emitter will use.
private def analysisOf (base recur : List Stmt) : Except PlanCompileCause ScanSourceAnalysis :=
  let s := rejSched base recur
  analyzeScan s.explicitSizes ((buildDeclEnv s.decls).toOption.getD {}) ⟨"sc", [axL], base, recur, false⟩
#guard match analysisOf [okBase, baseReadsState] [okRecur] with
  | .ok a => a.stateNames == #["S"] && a.historyExtents == #[3] && a.stepExtents == #[2]
      && a.states.map (·.shape) == #[#[3]] && a.states.map (·.advDims) == #[#[0]]
  | .error _ => false
-- ... and rejects a classification defect (two producers of one scratch name), as `compileScan` does.
#guard match analysisOf [okBase] [scratchT, scratchT, okRecur] with
  | .error e => e == .scan (.duplicateScratchProducer "sc" "T" 0 1)
  | .ok _ => false

end LeanNCD.Eval.Plan.ScanCompileTest
