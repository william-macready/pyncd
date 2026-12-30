import LeanNCD.Eval.Entry
import LeanNCD.Eval.Plan.Adapter
import Eval.ExplicitF64

/-!
# Thread 4 (nonlinearity) Task 3 — source compiler tests

`prepareEvalPlan`'s new two-step chaining (`.assign → .pointwise`/`.axiswise`), `resolveNonlinAxis`'s
five compile-tier cases run through the REAL `prepareEvalPlan` (not the standalone function),
end-to-end compiled examples for every nonlin function against their real Portfolio donors, explicit
slot-count/step-count regression pins for the `.identity` (byte-for-byte unchanged) vs. nonlin-bearing
(two-step) branches, and the two deliberate legacy-narrowing fixtures (§3) proving `evalScheduled`
accepts what `prepareEvalPlan` now rejects.

`CompileTest.lean` covers the capability-preflight-level admission (`.pointwise`/`.axiswise` now
passing `capabilityPreflight` at the top level; scan-block `.pointwise`/`.axiswise` still rejected) —
this file is compile-tier only, downstream of preflight.
-/

namespace LeanNCD.Eval.Plan.NonlinCompileTest
open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan LeanNCD.Eval.ExplicitF64
open Std

/-- Local tensor-literal helper, mirroring `Eval/Portfolio/Harness.lean`'s `tl` (not imported here
    to avoid pulling in LSpec — this file follows `CompileTest.lean`/`DifferentialTest.lean`'s own
    `#guard`/`run_cmd` convention, not the Portfolio suite's `#lspec` one). -/
def tl (shape : List Nat) (xs : List Float) : DenseTensor := ⟨shape, xs.toArray⟩

/-- Extract `prepareEvalPlan`'s failure cause, `none` on success. -/
def compileCauseOf (r : Except PlanCompileFailure PreparedPlan) : Option PlanCompileCause :=
  match r with | .ok _ => none | .error e => some e.cause

/-- Compile one `TLProgram` all the way to `PlanCompileCause` (or `none` on success), threading
    `compileToScheduled` and `prepareEvalPlan` together — a source-text-level counterpart to
    `compileCauseOf` above, for the legacy-narrowing fixtures which need a real parsed marker rather
    than a hand-built `ScheduledProgram`. A `compileToScheduled` failure also reports `none`: no
    fixture below is expected to fail source compilation itself. -/
def sourceCompileCauseOf (p : TLProgram) (inputs : HashMap String DenseTensor) :
    Option PlanCompileCause :=
  match p.explicitF64.compileToScheduled.run 0 with
  | .error _ _ => none
  | .ok sched _ => compileCauseOf (prepareEvalPlan sched (InputSignature.ofDenseInputs inputs))

/-- Whether the LEGACY evaluator (`TLProgram.eval`, through `evalScheduled`/`resolveNonlin`) accepts
    a program — used by the legacy-narrowing fixtures, which need to show `evalScheduled` accepts
    what `prepareEvalPlan` now rejects. -/
def legacyAccepts (p : TLProgram) (inputs : HashMap String DenseTensor) : Bool :=
  match TLProgram.eval p.explicitF64 inputs with
  | .ok _ => true
  | .error _ => false

/-- The legacy evaluator's typed rejection of a program, `none` if it accepts it. -/
def legacyErrorOf (p : TLProgram) (inputs : HashMap String DenseTensor) : Option EvalError :=
  match TLProgram.eval p.explicitF64 inputs with
  | .ok _ => none
  | .error f => some f.error

/-- Compile one `TLProgram` through the Thread-4 pipeline (source → `ScheduledProgram` →
    `prepareEvalPlan` → `runPreparedDense`) and compare one named output against `expect` via
    `DenseTensor.approxEq`. Mirrors `Harness.lean`'s `evalEqB`, but through the compiled-plan path
    instead of `evalScheduled` — this is what actually exercises Task 3's real
    `.assign → .pointwise`/`.axiswise` chain end-to-end, not just that it type-checks. -/
def compiledEqB (p : TLProgram) (inputs : HashMap String DenseTensor) (key : String)
    (expect : DenseTensor) : Bool :=
  match p.explicitF64.compileToScheduled.run 0 with
  | .error _ _ => false
  | .ok sched _ =>
      match prepareEvalPlan sched (InputSignature.ofDenseInputs inputs) with
      | .error _ => false
      | .ok prepared =>
          match runPreparedDense prepared inputs with
          | .error _ => false
          | .ok report =>
              match report.env[key]? with
              | none => false
              | some t => DenseTensor.approxEq t expect

/-! ## Section 1 — `resolveNonlinAxis`'s five compile-tier cases, through real `prepareEvalPlan`

The same five cases §3's `check-snippet.sh` pass verified against the standalone function directly,
re-run here through `prepareEvalPlan` end-to-end: a hand-built two-axis `Y[·] := A[q, s]`-shaped
`ScheduledProgram` (mirrors `CompileTest.lean`'s own hand-built-schedule convention), varied only in
LHS slots and `Nonlin`. -/

def axQ1 : AxisSpec := { name := "q", uid := 101 }
def axS1 : AxisSpec := { name := "s", uid := 102 }

def axiswiseSched (slots : List LHSSlot) (nonlin : Nonlin) : ScheduledProgram :=
  let stmt : Stmt := .assign "Y" slots
    { body := { terms := [{ factors := [.read "A" [.axis axQ1, .axis axS1]] }] }, nonlin }
  -- `A`/`Y` are declared `f64` explicitly: undeclared names are binary32 since the default flip,
  -- while `axiswiseSig` (the `Float` carrier) is binary64.
  { decls := explicitF64Decls [.axis axQ1 (some 2), .axis axS1 (some 2)] [stmt]
  , stmts := [.plain stmt]
  , env := {}, extNames := insert "A" (∅ : Finset String)
  , explicitSizes := ((({} : HashMap UID Nat).insert axQ1.uid 2).insert axS1.uid 2) }

def axiswiseSig : InputSignature :=
  InputSignature.ofDenseInputs
    (({} : HashMap String DenseTensor).insert "A" (tl [2,2] [0, 0, 0, Float.log 3]))

-- 1a. Valid single-marker axiswise: `Y[q, s.] := softmax(A[q, s])` — compiles successfully.
#guard (prepareEvalPlan (axiswiseSched [.free axQ1, .freeNorm axS1] (.axiswise .softmax none))
    axiswiseSig).toOption.isSome

-- 1b. Unmarked identity pass-through: no `.freeNorm` marker, `.identity` nonlin — compiles
-- successfully (the trivial, always-should-succeed case).
#guard (prepareEvalPlan (axiswiseSched [.free axQ1, .free axS1] .identity) axiswiseSig).toOption.isSome

-- 1c. No-marker rejection: `.axiswise` with no `.freeNorm` marker anywhere on the LHS.
#guard compileCauseOf
    (prepareEvalPlan (axiswiseSched [.free axQ1, .free axS1] (.axiswise .softmax none)) axiswiseSig)
  == some (.nonlin (.noMarkedReductionAxis "Y"))

-- 1d. Masked-axiswise ADMISSION (Slice 5.3): a masked `.axiswise` is now lowered, not rejected.
-- `resolveNonlinAxis` resolves its marked axis like any axiswise; the mask lowers via
-- `lowerMaskPredicate` (local non-seeded output basis, empty pins; exception: a step-aware mask over the
-- statement's own scan axis reads the live step coordinate, not exercised here). `sampleMask` (always-true,
-- width-2 over the `[q,s]` basis) satisfies `checkAxiswise`'s mask width check, so it compiles.
def sampleMask : BoolExpr := .rel .eq (.embed (.const 0)) (.embed (.const 0))
#guard (prepareEvalPlan
      (axiswiseSched [.free axQ1, .freeNorm axS1] (.axiswise .softmax (some sampleMask)))
      axiswiseSig).toOption.isSome

-- 1e. Marker-present-but-pointwise rejection: a `.freeNorm` marker with no `.axiswise` to belong to.
#guard compileCauseOf
    (prepareEvalPlan (axiswiseSched [.free axQ1, .freeNorm axS1] (.pointwise .relu)) axiswiseSig)
  == some (.nonlin (.unmarkedReductionAxis "Y" 1))

/-! ## Section 2 — end-to-end compiled examples (donors named per the task brief)

Every fixture below is the EXACT source program and tensors from its named donor, run through the
Thread-4 compiled pipeline instead of the donor's own `evalScheduled` path. -/

-- relu: donor `FeedforwardTest.lean` FF2 (`W=[[1,-1],[-2,1]]`, `x=[1,1]` → `H=[0,0]`).
#guard compiledEqB (tlprog!{ H[i] := relu(W[i, j] · x[j]) })
    (HashMap.ofList [("W", tl [2,2] [1,-1, -2,1]), ("x", tl [2] [1,1])])
    "H" (tl [2] [0,0])

-- sigmoid: donor FF5 (`W=I₂`, `x=[-2,2]`).
#guard compiledEqB (tlprog!{ H[i] := sigmoid(W[i, j] · x[j]) })
    (HashMap.ofList [("W", tl [2,2] [1,0, 0,1]), ("x", tl [2] [-2,2])])
    "H" (tl [2] [0.11920292202211755, 0.8807970779778823])

-- tanh: donor FF6.
#guard compiledEqB (tlprog!{ H[i] := tanh(W[i, j] · x[j]) })
    (HashMap.ofList [("W", tl [2,2] [1,0, 0,1]), ("x", tl [2] [-2,2])])
    "H" (tl [2] [-0.9640275800758169, 0.9640275800758169])

-- gelu: donor FF7 (tanh approximation).
#guard compiledEqB (tlprog!{ H[i] := gelu(W[i, j] · x[j]) })
    (HashMap.ofList [("W", tl [2,2] [1,0, 0,1]), ("x", tl [2] [-2,2])])
    "H" (tl [2] [-0.045402305912, 1.954597694088])

-- leakyrelu: donor FF8.
#guard compiledEqB (tlprog!{ H[i] := leakyrelu(W[i, j] · x[j]) })
    (HashMap.ofList [("W", tl [2,2] [1,0, 0,1]), ("x", tl [2] [-2,2])])
    "H" (tl [2] [-0.02, 2])

-- normalize: donor `NormTest.lean` NM1 (`A=[[1,3],[2,2]]`).
#guard compiledEqB (tlprog!{ Y[q, s.] := normalize(A[q, s]) })
    (HashMap.ofList [("A", tl [2,2] [1,3, 2,2])])
    "Y" (tl [2,2] [0.25,0.75, 0.5,0.5])

-- softmax: donor NM2 (`A=[[0,0],[0,ln3]]`).
#guard compiledEqB (tlprog!{ Y[q, s.] := softmax(A[q, s]) })
    (HashMap.ofList [("A", tl [2,2] [0, 0, 0, Float.log 3])])
    "Y" (tl [2,2] [0.5,0.5, 0.25,0.75])

-- l2normalize: donor `GenerativeTest.lean` CL3 (`Z1=[[3,4]] → [0.6,0.8]`, cosine similarity).
#guard compiledEqB (tlprog!{
    Z1n[i, d.] := l2normalize(Z1[i, d])
    Z2n[j, d.] := l2normalize(Z2[j, d])
    S[i, j] := Z1n[i, d] · Z2n[j, d]
  })
    (HashMap.ofList [("Z1", tl [1,2] [3,4]), ("Z2", tl [1,2] [1,0])])
    "S" (tl [1,1] [0.6])

-- l2normalize, degenerate all-zero row: donor CL3b.
#guard compiledEqB (tlprog!{ Y[i, d.] := l2normalize(X[i, d]) })
    (HashMap.ofList [("X", tl [1,2] [0,0])])
    "Y" (tl [1,2] [0,0])

/-! ## Section 3 — regression pins: `.identity`'s single-slot/single-step shape vs. a nonlin
    statement's two internal-slot/two-step shape.

No existing `CompileTest.lean` fixture pins `raw.tensorSigs.size`/`raw.steps.size` directly (checked
by grep before writing these) — the mutation check that "always allocate an internal slot, even for
`.identity`" is a silent regression needs a fixture that actually counts slots/steps, not merely
`.toOption.isSome`.

**Historical note, kept because the fixture numbers below moved because of it**: a
source-text-authored nonlin statement used to compile through TWO independent splitting layers.
`splitNonlins` (now `test/DSL/Pipeline/SplitRegression.lean`) split any non-`.identity` statement into a linear
step (`%nl{uid}`) plus a nonlin step reading it BEFORE `ScheduledProgram`/`prepareEvalPlan` ever
saw it, and `prepareEvalPlan`'s own two-step chain (this task) then split the nonlin step's OWN
body a second time. The logical-schedule flip
(`papers/nonlinearity_split_pair_direct_lowering.md` §2.1) removed the first layer from the
production chain: `compileToScheduled` now hands Eval the LOGICAL schedule (one statement per
source statement, zero generated names) and the private producer/consumer pair is built inside
`route`, which the Eval path never calls. So there is exactly ONE splitting layer today — this
task's. The isolated fixtures right below use a hand-built `ScheduledProgram` (via `axiswiseSched`
from Section 1) to pin TASK 3's OWN two-slot/two-step contribution cleanly; the TLProgram-sourced
fixtures further down pin what real source text now produces end to end. -/

/-- `PlanStep` field-access helper for pinning the exact step-kind sequence a nonlin-bearing
    statement compiles to. -/
def stepKind : PlanStep → String
  | .local (.assign _) => "assign" | .local (.scatter _) => "scatter" | .scan _ => "scan"
  | .local (.pointwise _) => "pointwise" | .local (.axiswise _) => "axiswise"

-- Task 3's own contribution in isolation (no `splitNonlins` involved): `.identity` allocates
-- exactly 2 slots (A input, Y destination — no internal slot) and 1 step.
def identityIsolatedPrepared : Option PreparedPlan :=
  (prepareEvalPlan (axiswiseSched [.free axQ1, .free axS1] .identity) axiswiseSig).toOption
#guard identityIsolatedPrepared.map (fun p => p.plan.raw.tensorSigs.size) == some 2
#guard identityIsolatedPrepared.map (fun p => p.plan.raw.steps.size) == some 1
#guard identityIsolatedPrepared.map (fun p => p.bindings.materializedNames.map (·.name)) == some #["Y"]

-- `.pointwise` in isolation: 3 slots (A input; internal; published Y) and 2 steps
-- (`.assign` → `.pointwise`) — one MORE slot and one MORE step than `.identity` above, and only the
-- PUBLISHED slot is materialized under "Y" (the internal slot is never named).
def pointwiseIsolatedPrepared : Option PreparedPlan :=
  (prepareEvalPlan (axiswiseSched [.free axQ1, .free axS1] (.pointwise .relu)) axiswiseSig).toOption
#guard pointwiseIsolatedPrepared.map (fun p => p.plan.raw.tensorSigs.size) == some 3
#guard pointwiseIsolatedPrepared.map (fun p => p.plan.raw.steps.size) == some 2
#guard pointwiseIsolatedPrepared.map (fun p => p.plan.raw.steps.map stepKind) == some #["assign", "pointwise"]
#guard pointwiseIsolatedPrepared.map (fun p => p.bindings.materializedNames.map (·.name)) == some #["Y"]

-- `.axiswise` in isolation: same 3-slot/2-step shape as `.pointwise` above.
def axiswiseIsolatedPrepared : Option PreparedPlan :=
  (prepareEvalPlan (axiswiseSched [.free axQ1, .freeNorm axS1] (.axiswise .softmax none)) axiswiseSig).toOption
#guard axiswiseIsolatedPrepared.map (fun p => p.plan.raw.tensorSigs.size) == some 3
#guard axiswiseIsolatedPrepared.map (fun p => p.plan.raw.steps.size) == some 2
#guard axiswiseIsolatedPrepared.map (fun p => p.plan.raw.steps.map stepKind) == some #["assign", "axiswise"]

/-! #### Fixture 4.4 (F32-B Task 4), axiswise half: binary64 byte-identity

`axiswiseSched`'s own declarations name no `.typedTensor`/`.tensor` at all for `A`/`Y`, so both would
be undeclared and default to `.f32` (`dtypeOfDecl none = .f32`); `explicitF64Decls` declares them
`f64` — `axiswiseIsolatedPrepared` just above
is therefore ALREADY the binary64 control this task's six-site fix needs for the `.axiswise` arm: its
preactivation step's algebra is exactly `admittedAlgebra` (never the f32 `admittedAlgebraF32`) and
every one of its three signatures is `.f64`. The pointwise half of this same control lives in
`CompileTest.lean`'s `f64PointwisePrepared`. -/
#guard axiswiseIsolatedPrepared.map
    (fun p => match p.plan.raw.steps[0]! with
      | .local (.assign a) => a.algebra
      | _ => admittedAlgebraF32)   -- unreachable: step 0 is always the preactivation `.assign`
  == some admittedAlgebra
#guard axiswiseIsolatedPrepared.map (fun p => p.plan.raw.tensorSigs.map (·.dtype))
  == some #[ScalarDType.f64, ScalarDType.f64, ScalarDType.f64]

-- The reality for real source text. There is now exactly ONE splitting layer, not two: the
-- schedule `compileToScheduled` hands to `prepareEvalPlan` is LOGICAL (§2.1 — `splitNonlins` left
-- the production chain; the private producer/consumer pair is built inside `route`, which the Eval
-- path never calls), so the only split here is Task 3's own two-step chain. The relu program's
-- total is therefore `.identity`-isolated's 2-slot/1-step PLUS Task 3's own 1 extra slot/step,
-- PLUS one more input than the isolated fixtures (this program has two external tensors, W and x)
-- = 4 slots / 2 steps. Before the logical-schedule flip this read 5 slots / 3 steps, the extra
-- slot/step being the `%nl{uid}` linear statement `splitNonlins` manufactured.
def reluProg : TLProgram := tlprog!{ H[i] := relu(W[i, j] · x[j]) }
def reluProgInputs : HashMap String DenseTensor :=
  HashMap.ofList [("W", tl [2,2] [1,-1, -2,1]), ("x", tl [2] [1,1])]
def reluProgPrepared : Option PreparedPlan := Id.run do
  match reluProg.explicitF64.compileToScheduled.run 0 with
  | .error _ _ => none
  | .ok sched _ => (prepareEvalPlan sched (InputSignature.ofDenseInputs reluProgInputs)).toOption

#guard reluProgPrepared.map (fun p => p.plan.raw.tensorSigs.size) == some 4
#guard reluProgPrepared.map (fun p => p.plan.raw.steps.size) == some 2
#guard reluProgPrepared.map (fun p => p.plan.raw.steps.map stepKind) == some #["assign", "pointwise"]
-- Only "H" (the final published name) is materialized under a name — Task 3's OWN internal slot
-- (this task's two-step chain's middle slot) is never named, exactly as the isolated fixtures
-- above already pin. §2.1 property: NO generated name reaches the Plan compiler at all now, so
-- there is no `%nl…` materialized name beside it either — pinned exactly below.
#guard reluProgPrepared.map (fun p => (p.bindings.materializedNames.map (·.name)).contains "H")
  == some true
#guard reluProgPrepared.map (fun p => p.bindings.materializedNames.map (·.name)) == some #["H"]

def softmaxProg : TLProgram := tlprog!{ Y[q, s.] := softmax(A[q, s]) }
def softmaxProgInputs : HashMap String DenseTensor :=
  HashMap.ofList [("A", tl [2,2] [0, 0, 0, Float.log 3])]
def softmaxProgPrepared : Option PreparedPlan := Id.run do
  match softmaxProg.explicitF64.compileToScheduled.run 0 with
  | .error _ _ => none
  | .ok sched _ => (prepareEvalPlan sched (InputSignature.ofDenseInputs softmaxProgInputs)).toOption

-- Same shape as `relu` above, but with only ONE external input (A): 3 slots, 2 steps.
-- (Was 4 slots / 3 steps before the logical-schedule flip.)
#guard softmaxProgPrepared.map (fun p => p.plan.raw.tensorSigs.size) == some 3
#guard softmaxProgPrepared.map (fun p => p.plan.raw.steps.size) == some 2
#guard softmaxProgPrepared.map (fun p => p.plan.raw.steps.map stepKind) == some #["assign", "axiswise"]

/-! ## Section 4 — deliberate legacy-narrowing fixtures (§3)

Two program shapes the legacy evaluator (`evalScheduled`/`resolveNonlin`) once silently accepted
and `prepareEvalPlan` rejected — a deliberate delta. Reference-alignment (shapes 3/11) closed it:
the legacy leg below now asserts the reference's own typed rejection (`checkNormMarkers`), the
checked leg is unchanged. The prose in each fixture's comment describes the OLD behaviour. -/

-- Legacy-narrowing #1: a spurious `.freeNorm` marker on an otherwise-`.pointwise` statement
-- (clones the `relu` fixture above, marking `i`). `resolveNonlin`'s `.pointwise` branch never
-- inspects `slots` (`Nonlin.lean:124-133`) — `evalScheduled` executes this exactly as the unmarked
-- `relu` fixture above. `prepareEvalPlan` rejects it: the marker has no `.axiswise` to belong to.
def spuriousMarkerPointwise : TLProgram := tlprog!{ H[i.] := relu(W[i, j] · x[j]) }
def spuriousMarkerPointwiseInputs : HashMap String DenseTensor :=
  HashMap.ofList [("W", tl [2,2] [1,-1, -2,1]), ("x", tl [2] [1,1])]

-- FLIPPED (reference-alignment, shapes 3/11): the reference used to ACCEPT this (`legacyAccepts`);
-- it now rejects it with the typed `checkNormMarkers` error, and the checked leg is unchanged.
#guard match legacyErrorOf spuriousMarkerPointwise spuriousMarkerPointwiseInputs with
  | some (.unmarkedReductionAxis "H" 0) => true
  | _ => false
#guard sourceCompileCauseOf spuriousMarkerPointwise spuriousMarkerPointwiseInputs
  == some (.nonlin (.unmarkedReductionAxis "H" 0))

-- Legacy-narrowing #2: a second `.freeNorm` marker on an unrelated output axis of an axiswise
-- statement (clones the `normalize` fixture above, additionally marking `q`). `normAxisUidOf` is
-- `slots.findSome?` (`Slots.lean:23-24`) — first match wins, so `evalScheduled` silently reduces
-- over `q` (the FIRST marked axis) instead of `s`, no error. `prepareEvalPlan` rejects the ambiguity
-- outright.
def doubleMarkerAxiswise : TLProgram := tlprog!{ Y[q., s.] := normalize(A[q, s]) }
def doubleMarkerAxiswiseInputs : HashMap String DenseTensor :=
  HashMap.ofList [("A", tl [2,2] [1,3, 2,2])]

-- FLIPPED (reference-alignment, shapes 3/11): was `legacyAccepts`; the reference now rejects the
-- ambiguity with the typed `checkNormMarkers` error, and the checked leg is unchanged.
#guard match legacyErrorOf doubleMarkerAxiswise doubleMarkerAxiswiseInputs with
  | some (.multipleMarkedReductionAxes "Y" 0 1) => true
  | _ => false
#guard sourceCompileCauseOf doubleMarkerAxiswise doubleMarkerAxiswiseInputs
  == some (.nonlin (.multipleMarkedReductionAxes "Y" 0 1))

/-! ## Section 5 — Slice 5.3 masked-axiswise fixtures (source→checked differential)

Each fixture below carries a source `(where …)` mask through the WHOLE compiled pipeline
(`runPreparedDense`, the checked path — `compiledEqB`) AND through the legacy reference evaluator
(`TLProgram.eval` — `sourceEvalOf`), asserting BOTH agree with the same hand/spike value. That makes
each a source→checked differential, not a one-sided pin: the checked mask (`lowerMaskPredicate` +
`RawAxiswisePlan.mask` + `runDenseAxiswise`) reproduces the reference masked reduction exactly.

Inclusion polarity: a mask TRUE at a coordinate INCLUDES it. An all-masked row → zeros (never a
uniform row). Softmax excludes masked entries from the row MAXIMUM as well as the sum. -/

/-- The legacy reference evaluator's output tensor for one named key, `none` on any failure. -/
def sourceEvalOf (p : TLProgram) (inputs : HashMap String DenseTensor) (key : String) :
    Option DenseTensor :=
  match TLProgram.eval p.explicitF64 inputs with
  | .error _ => none
  | .ok report => report.env[key]?

/-- Source→checked differential: BOTH the checked pipeline and the legacy reference evaluator
    approx-equal `expect`. -/
def diffEqB (p : TLProgram) (inputs : HashMap String DenseTensor) (key : String)
    (expect : DenseTensor) : Bool :=
  compiledEqB p inputs key expect &&
    (match sourceEvalOf p inputs key with
     | some t => DenseTensor.approxEq t expect
     | none => false)

def nm4Inputs : HashMap String DenseTensor := HashMap.ofList [("A", tl [2,3] [1,2,3, 4,1,1])]

-- Fixture: Top-level masked normalize (donor NM4, unchanged). Mask `s ≠ 0` keeps the survivors and
-- renormalizes; masked column → 0. row0 [1,2,3]→[0,0.4,0.6], row1 [4,1,1]→[0,0.5,0.5].
#guard diffEqB (tlprog!{ Y[q, s.] := normalize(where s ≠ 0)(A[q, s]) })
    nm4Inputs "Y" (tl [2,3] [0, 0.4, 0.6, 0, 0.5, 0.5])

-- Fixture: Masked softmax (NM4, function changed to softmax). Masked entries leave BOTH the row sum
-- and the row maximum. row0 survivors [2,3]→[0, e^{-1}/(1+e^{-1}), 1/(1+e^{-1})]; row1 [1,1]→[0,½,½].
#guard diffEqB (tlprog!{ Y[q, s.] := softmax(where s ≠ 0)(A[q, s]) })
    nm4Inputs "Y"
    (tl [2,3] [0, 0.2689414213699951, 0.7310585786300049, 0, 0.5, 0.5])

-- Fixture: Masked L2 normalize (NM4, function changed to l2normalize). row0 survivors [2,3] →
-- [0, 2/√13, 3/√13]; row1 [1,1] → [0, 1/√2, 1/√2].
#guard diffEqB (tlprog!{ Y[q, s.] := l2normalize(where s ≠ 0)(A[q, s]) })
    nm4Inputs "Y"
    (tl [2,3] [0, 0.5547001962252291, 0.8320502943378437, 0, 0.7071067811865475, 0.7071067811865475])

-- Fixture: Three all-masked rows — one per axiswise function — `where s < 0` masks EVERY entry, so
-- each row is zeros (NOT a uniform distribution). One `#guard` per function.
def allMaskedInputs : HashMap String DenseTensor := HashMap.ofList [("A", tl [2,3] [1,2,3, 4,1,1])]
#guard diffEqB (tlprog!{ Y[q, s.] := normalize(where s < 0)(A[q, s]) })
    allMaskedInputs "Y" (tl [2,3] [0,0,0, 0,0,0])
#guard diffEqB (tlprog!{ Y[q, s.] := softmax(where s < 0)(A[q, s]) })
    allMaskedInputs "Y" (tl [2,3] [0,0,0, 0,0,0])
#guard diffEqB (tlprog!{ Y[q, s.] := l2normalize(where s < 0)(A[q, s]) })
    allMaskedInputs "Y" (tl [2,3] [0,0,0, 0,0,0])

-- Fixture: Masked extreme — softmax, with `1000` planted in the already-excluded `s=0` entry
-- (mask `s ≠ 0`). The `1000` must NEVER enter the row maximum: max over the unmasked survivors of
-- row0 is `max(2,3)=3`, so row0 = [0, e^{-1}/(1+e^{-1}), 1/(1+e^{-1})] ≈ [0,.269,.731]. Were `1000`
-- admitted to the max, `exp(2-1000)=exp(3-1000)=0` would collapse the row to all-zeros/NaN.
#guard diffEqB (tlprog!{ Y[q, s.] := softmax(where s ≠ 0)(A[q, s]) })
    (HashMap.ofList [("A", tl [2,3] [1000,2,3, 4,1,1])]) "Y"
    (tl [2,3] [0, 0.2689414213699951, 0.7310585786300049, 0, 0.5, 0.5])

-- Fixture: Non-last mask basis (donor NM5, adding the asymmetric `where s < q`). The reduction axis
-- is `s` (`A[s., q]`), so the mask basis is the OUTPUT order `[s, q]`. Q=K=I₂ ⇒ scores S[s,q]=[s=q].
-- column q=0: mask `s<0` excludes both ⇒ zeros; column q=1: mask `s<1` keeps only s=0 (value 0) ⇒
-- softmax of the single survivor = 1. Result (row-major A[s][q]) = [0,1, 0,0]. Swapping the two
-- mask basis positions would compute `q<s` and yield [0,0, 1,0] instead — mutation 7's target.
#guard diffEqB (tlprog!{ A[s., q] := softmax(where s < q)(Q[q, d] · K[s, d]) })
    (HashMap.ofList [("Q", tl [2,2] [1,0, 0,1]), ("K", tl [2,2] [1,0, 0,1])])
    "A" (tl [2,2] [0,1, 0,0])

-- Fixture: Unmasked nonlinear unchanged — the `included?`-callback refactor changes no unmasked
-- value. Re-pins the Section-2 donors' exact values through the same differential harness.
#guard diffEqB (tlprog!{ Y[q, s.] := normalize(A[q, s]) })
    (HashMap.ofList [("A", tl [2,2] [1,3, 2,2])]) "Y" (tl [2,2] [0.25,0.75, 0.5,0.5])
#guard diffEqB (tlprog!{ Y[q, s.] := softmax(A[q, s]) })
    (HashMap.ofList [("A", tl [2,2] [0, 0, 0, Float.log 3])]) "Y" (tl [2,2] [0.5,0.5, 0.25,0.75])

-- Fixture: the Iverson FACTOR is a step-dependent form (a `where` mask over the scan axis is the other
-- one, step-aware: Section 6 below). `Mx[s] := H[s, t] · [s ≤ t]` keeps row
-- `s` of the state only once `t ≥ s`: with `H0 = [1,1,1]`, `Bi = [1,10,100]` the rows are
-- `s=0: 1,2,3,4`, `s=1: 1,10,20,30`, `s=2: 1,100,100,200` (final column `[4,30,200]`). A factor that read
-- `t` as coordinate 0 at every step would give a final column `[4,10,100]`. Source and checked agree.
#guard diffEqB (tlprog!{ iter t = 4
      H[s, 0]    := H0[s]
      Mx[s]      := H[s, t] · [s ≤ t]
      H[s, t +1] := Mx[s] + Bi[s] })
    (HashMap.ofList [("H0", tl [3] [1,1,1]), ("Bi", tl [3] [1,10,100])])
    "H" (tl [3,4] [1,2,3,4, 1,10,20,30, 1,100,100,200])

-- Both orderings sum the current and previous slots, with zero padding before slot zero.
#guard diffEqB (tlprog!{ iter t = 5
      axis j : ℕ = 2
      tensor f64 H0(d), F(d, t)
      F[d, 0]     := H0[d]
      F[d, t +1]  := F[d, t + j - 1] })
    (HashMap.ofList [("H0", tl [3] [1, 2, 3])])
    "F" (tl [3, 5] [1,1,2,3,5, 2,2,4,6,10, 3,3,6,9,15])

#guard diffEqB (tlprog!{ iter t = 5
      axis j : ℕ = 2
      tensor f64 H0(d), F(d, t)
      F[d, 0]     := H0[d]
      F[d, t +1]  := F[d, t - j] })
    (HashMap.ofList [("H0", tl [3] [1, 2, 3])])
    "F" (tl [3, 5] [1,1,2,3,5, 2,2,4,6,10, 3,3,6,9,15])

/-! ## Section 6 — step-aware `where` masks inside a scan (source→checked differential)

Inside a recurrence body (a state's step statement or a per-step intermediate) a mask over the
statement's own scan axis reads the LIVE step coordinate, on the checked plan and the reference
alike. Every expected tensor below was computed independently by
`papers/step_mask_files/expected_step_mask.py` (plain Python, no Lean) and observed in a real run.
Each docstring names what a coordinate-0 reading of the scan axis would have given instead. -/

-- (i) Per-step intermediate `Pa[j.] := softmax(where j ≤ l)(S[j, l])`, `X = 0`. Step `l` spreads the
-- mass over `j ≤ l`: column 1 `[1,0,0]`, column 2 `softmax([1,0]) = [.731,.269,0]`, column 3
-- `softmax([.731,.269,0])`. A coordinate-0 reading keeps `[1,0,0]` in every column.
def stepMaskInter : TLProgram := tlprog!{ iter l = 4
  S[j, 0]    := X[j]
  Pa[j.]     := softmax(where j ≤ l)(S[j, l])
  S[j, l +1] := Pa[j] }
#guard diffEqB stepMaskInter (HashMap.ofList [("X", tl [3] [0, 0, 0])]) "S"
    (tl [3,4] [0, 1, 0.7310585786300049, 0.4736311417473898,
               0, 0, 0.2689414213699951, 0.2983632427253241,
               0, 0, 0, 0.22800561552728602])

-- (ii) Step statement `S[j., l +1] := softmax(where l ≤ 1)(S[j, l])`, `X = [0, ln 3]`: steps 0 and 1
-- softmax, step 2 is all-masked → zeros. A coordinate-0 reading would softmax at step 2 too.
def stepMaskStep : TLProgram := tlprog!{ iter l = 4
  S[j, 0]      := X[j]
  S[j., l +1]  := softmax(where l ≤ 1)(S[j, l]) }
#guard diffEqB stepMaskStep (HashMap.ofList [("X", tl [2] [0, Float.log 3])]) "S"
    (tl [2,4] [0, 0.25, 0.37754066879814546, 0,
               Float.log 3, 0.75, 0.6224593312018546, 0])

-- (iii) Slot-cache attention in the natural spelling (the `kv_cache` fixture of
-- `jax_emit/EvalPlanNonlinSmoke.lean` at 3 slots, 3 steps, no V cache, no additive
-- mask input): step `t` writes key `Kn[t]` into slot `t` and attends with `Qr[t]` over slots `s ≤ t`.
-- `Yh[s, t+1]` records the attention weights. A coordinate-0 reading gives `[1,0,0]` at every step.
def kvMaskIn : HashMap String DenseTensor := HashMap.ofList
  [("Kz", tl [3,2] [0,0, 0,0, 0,0]), ("Y0", tl [3] [0,0,0]),
   ("Oh", tl [3,4] [1,0,0,0, 0,1,0,0, 0,0,1,0]),
   ("Kn", tl [4,2] [1,0, 0,1, 1,1, 0,0]), ("Qr", tl [4,2] [1,0, 2,1, 1,-1, 0,0])]
def kvMaskCausal : TLProgram := tlprog!{ iter t = 4
  Kc[s, k, 0]    := Kz[s, k]
  Yh[s, 0]       := Y0[s]
  Kw[s, k]       := Kc[s, k, t] + Oh[s, t] · Kn[t, k]
  Pa[s.]         := softmax(where s ≤ t)(Kw[s, k] · Qr[t, k])
  Kc[s, k, t +1] := Kw[s, k]
  Yh[s, t +1]    := Pa[s] }
#guard diffEqB kvMaskCausal kvMaskIn "Yh"
    (tl [3,4] [0, 1, 0.7310585786300049, 0.6652409557748218,
               0, 0, 0.2689414213699951, 0.09003057317038046,
               0, 0, 0, 0.24472847105479764])

-- (iv) Sliding window `s ≤ t ∧ s > t - 2` (width 2) on the same cache: at step 2 slot 0 falls out of
-- the window (the EDGE), so column 3 is `softmax([-1, 0])` over slots 1, 2 with slot 0 at 0.
def kvMaskWindow : TLProgram := tlprog!{ iter t = 4
  Kc[s, k, 0]    := Kz[s, k]
  Yh[s, 0]       := Y0[s]
  Kw[s, k]       := Kc[s, k, t] + Oh[s, t] · Kn[t, k]
  Pa[s.]         := softmax(where s ≤ t ∧ s > t - 2)(Kw[s, k] · Qr[t, k])
  Kc[s, k, t +1] := Kw[s, k]
  Yh[s, t +1]    := Pa[s] }
#guard diffEqB kvMaskWindow kvMaskIn "Yh"
    (tl [3,4] [0, 1, 0.7310585786300049, 0,
               0, 0, 0.2689414213699951, 0.2689414213699951,
               0, 0, 0, 0.7310585786300049])

/-- Every MASKED axiswise node inside a scan STEP block of the compiled plan, as
    `(maskContextRank, step-block context rank)`, in plan order; `none` if the program does not
    compile. Lets a pin state the rank the compiler chose directly, not only its numeric effect. -/
def stepMaskRanks (p : TLProgram) (inputs : HashMap String DenseTensor) : Option (List (Nat × Nat)) :=
  match p.explicitF64.compileToScheduled.run 0 with
  | .error _ _ => none
  | .ok sched _ =>
      match prepareEvalPlan sched (InputSignature.ofDenseInputs inputs) with
      | .error _ => none
      | .ok prepared => some <| prepared.plan.raw.steps.toList.flatMap fun
          | .scan s => s.stepBlock.steps.toList.filterMap fun
              | .axiswise a =>
                  if a.mask.isSome then some (a.maskContextRank, s.stepBlock.contextShape.size)
                  else none
              | _ => none
          | _ => []

-- (v) Multi-axis context ORDER. A two-axis scan with DIFFERENT extents (`r = 3`, `c = 4`; live context
-- `(r, c)` over `[0,2) × [0,3)`), whose step statement masks over BOTH scan axes asymmetrically:
-- `where r ≤ c`. The mask basis is `[j, r, c]` (tensor coordinate, then the context in block-context
-- order), so the compiled node has rank 2 in a rank-2 block. `X[j, r] = [[0,1,5],[ln 3,2,7]]` fills the
-- `c = 0` column; cells `(0, c ≥ 1)` are never written (real zero). Context `(1,0)` is the only one
-- with `r > c`, so `G[:,2,1]` is zeros; `(0,1)`, `(0,2)`, `(1,2)` softmax a zero column to `[½,½]`.
-- Read with the context order SWAPPED (`(c, r)`, i.e. `c ≤ r`) the same program gives
-- `[0,0,0,0, 1,.25,0,0, 5,.2689414213699951,.37754066879814546,0,
--   ln 3,0,0,0, 2,.75,0,0, 7,.7310585786300049,.6224593312018546,0]` instead (mutant M6).
def stepMaskGrid : TLProgram := tlprog!{ iter r = 3, c = 4
  G[j, r, 0]          := X[j, r]
  G[j., r +1, c +1]   := softmax(where r ≤ c)(G[j, r, c]) }
def stepMaskGridIn : HashMap String DenseTensor :=
  HashMap.ofList [("X", tl [2,3] [0, 1, 5, Float.log 3, 2, 7])]
#guard diffEqB stepMaskGrid stepMaskGridIn "G"
    (tl [2,3,4] [0, 0, 0, 0,
                 1, 0.25, 0.5, 0.5,
                 5, 0, 0.37754066879814546, 0.5,
                 Float.log 3, 0, 0, 0,
                 2, 0.75, 0.5, 0.5,
                 7, 0, 0.6224593312018546, 0.5])
#guard stepMaskRanks stepMaskGrid stepMaskGridIn == some [(2, 2)]

-- (vi) A mask over the EARLIER scan's axis inside a later scan (donor `maskOtherScanAxisFree`,
-- `StructuralTest`). In the `l` scan, `t` is an ordinary free output axis of `Zz` (the earlier `t`
-- scan's history, read post-scan), so the mask is NOT step-aware: rank 0 in a rank-1 block, and it
-- reads `t`'s real coordinate. `H0 = [0,1]`, `A = [1,2]` give `H[:,t] = [0,1],[0,2],[0,4]`; rows
-- `t = 0, 1` softmax, row `t = 2` is all-masked → zeros. A reading of `t` as 0 (or as the live `l`
-- coordinate, which is 0 at the only step) would softmax row 2 too: `[.017986209962091555,
-- .9820137900379085]`.
def stepMaskOtherScan : TLProgram := tlprog!{ iter t = 3
  iter l = 2
  H[d, 0]         := H0[d]
  H[d, t +1]      := H[d, t] · A[d]
  Zz[t, d, 0]     := H[d, t]
  Zz[t, d., l +1] := softmax(where t ≤ 1)(Zz[t, d, l]) }
def stepMaskOtherScanIn : HashMap String DenseTensor :=
  HashMap.ofList [("H0", tl [2] [0, 1]), ("A", tl [2] [1, 2])]
#guard diffEqB stepMaskOtherScan stepMaskOtherScanIn "Zz"
    (tl [3,2,2] [0, 0.2689414213699951, 1, 0.7310585786300049,
                 0, 0.11920292202211755, 2, 0.8807970779778823,
                 0, 0, 4, 0])
#guard stepMaskRanks stepMaskOtherScan stepMaskOtherScanIn == some [(0, 1)]

/-! ## Guarded causality, source level

A FREE-axis history read (`Kh[k, s]`: no `t` in the slot index) is causal only where a guard bounds
`s` by `t`: the step's exclusion mask when the read's assignment has that masked softmax as its SOLE
consumer, or an Iverson factor of the read's own term (bare reads only). Every ACCEPT pin is a
source→checked differential (`diffEqB`: reference AND compiled plan) against values computed
independently by `papers/guarded_causality_files/expected_guarded.py` (the declarative reading, plain
Python), so a guard that certified a program the plan then evaluated wrongly would fail. Every REFUSE
pin names `stateReadNotCausal scan state stmt term factor` (the scan is named after its first state)
and sits next to an ACCEPTED program differing in one place: the reference evaluator accepts every
refused program, so only the certificate stands between it and a plan that reads unwritten slots. -/

def gcNinf : Float := -1.0 / 0.0

def gcKvIn : HashMap String DenseTensor := HashMap.ofList
  [("K0", tl [2] [0.5, -1]), ("Y0", tl [4] [0, 0, 0, 0]),
   ("Kn", tl [4,2] [1,0, 0,1, 1,1, 0,0]), ("Qr", tl [4,2] [1,0, 2,1, 1,-1, 0,0])]

-- ACCEPT `kv_hist` (the natural history spelling: write slot `t + 1`, attend over slots `s ≤ t`):
-- the mask is the read's only guard; this is the program the slice exists to admit.
def gcKvHist : TLProgram := tlprog!{ iter t = 4
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Yh[s, 0]    := Y0[s]
  Pa[s.]      := softmax(where s ≤ t)(Kh[k, s] · Qr[t, k])
  Yh[s, t +1] := Pa[s] }
#guard diffEqB gcKvHist gcKvIn "Yh"
    (tl [4,4] [0, 1, 0.11920292202211755, 0.5922010701861591,
               0, 0, 0.8807970779778823, 0.3591881057825386,
               0, 0, 0, 0.04861082403130227,
               0, 0, 0, 0])

-- ACCEPT `where s < t` (the `lt` leaf, offset -1): step 0 is all-masked (zeros), so a mutant that
-- read `<` as `≤` would softmax slot 0 at step 0.
def gcWhereLt : TLProgram := tlprog!{ iter t = 4
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Yh[s, 0]    := Y0[s]
  Pa[s.]      := softmax(where s < t)(Kh[k, s] · Qr[t, k])
  Yh[s, t +1] := Pa[s] }
#guard diffEqB gcWhereLt gcKvIn "Yh"
    (tl [4,4] [0, 0, 1, 0.6224593312018546,
               0, 0, 0, 0.37754066879814546,
               0, 0, 0, 0,
               0, 0, 0, 0])

-- ACCEPT `where s = t` (the `eq` leaf certifies through its `t - s ≥ 0` direction): one-hot rows.
def gcWhereEq : TLProgram := tlprog!{ iter t = 4
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Yh[s, 0]    := Y0[s]
  Pa[s.]      := softmax(where s = t)(Kh[k, s] · Qr[t, k])
  Yh[s, t +1] := Pa[s] }
#guard diffEqB gcWhereEq gcKvIn "Yh"
    (tl [4,4] [0, 1, 0, 0,  0, 0, 1, 0,  0, 0, 0, 1,  0, 0, 0, 0])

-- ACCEPT the window MASK `s ≤ t ∧ s > t - 2` (an `and` certifies through ANY conjunct; the second
-- conjunct alone does not bound `s` above): at step 2 slot 0 leaves the window.
def gcWindowMask : TLProgram := tlprog!{ iter t = 4
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Yh[s, 0]    := Y0[s]
  Pa[s.]      := softmax(where s ≤ t ∧ s > t - 2)(Kh[k, s] · Qr[t, k])
  Yh[s, t +1] := Pa[s] }
#guard diffEqB gcWindowMask gcKvIn "Yh"
    (tl [4,4] [0, 1, 0.11920292202211755, 0,
               0, 0, 0.8807970779778823, 0.8807970779778823,
               0, 0, 0, 0.11920292202211755,
               0, 0, 0, 0])

-- ACCEPT an `exp` history read under the mask: the bare-read restriction is Iverson-only, because an
-- excluded cell never reaches the result whatever function it went through.
def gcUnaryMask : TLProgram := tlprog!{ iter t = 4
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Yh[s, 0]    := Y0[s]
  Pa[s.]      := softmax(where s ≤ t)(exp(Kh[k, s]) · Qr[t, k])
  Yh[s, t +1] := Pa[s] }
#guard diffEqB gcUnaryMask gcKvIn "Yh"
    (tl [4,4] [0, 1, 0.05889815079291173, 0.3848273226480794,
               0, 0, 0.9411018492070883, 0.5959964555619095,
               0, 0, 0, 0.019176221790011074,
               0, 0, 0, 0])

-- d1 REFUSE look-ahead `where s ≤ t + 1` (reads slot `t + 1`, unwritten at step `t`); neighbour
-- `gcKvHist` (bias 0).
#guard sourceCompileCauseOf (tlprog!{ iter t = 4
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Yh[s, 0]    := Y0[s]
  Pa[s.]      := softmax(where s ≤ t + 1)(Kh[k, s] · Qr[t, k])
  Yh[s, t +1] := Pa[s] }) gcKvIn == some (.scan (.stateReadNotCausal "Kh" "Kh" 1 0 0))

-- d2 REFUSE `where s ≤ t ∨ s = 0`: an `or` certifies only when BOTH sides do, and `s = 0` has no `t`
-- coefficient (it is in fact causal, slot 0 is the base: a known completeness gap, the "sink leaf" is
-- parked). A rule letting EITHER side certify would also pass `s ≤ t ∨ s = t + 1`. Neighbour:
-- `s < t ∨ s = t` (both sides certify) is ACCEPTED with exactly `gcKvHist`'s value.
#guard sourceCompileCauseOf (tlprog!{ iter t = 4
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Yh[s, 0]    := Y0[s]
  Pa[s.]      := softmax(where s ≤ t ∨ s = 0)(Kh[k, s] · Qr[t, k])
  Yh[s, t +1] := Pa[s] }) gcKvIn == some (.scan (.stateReadNotCausal "Kh" "Kh" 1 0 0))
#guard diffEqB (tlprog!{ iter t = 4
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Yh[s, 0]    := Y0[s]
  Pa[s.]      := softmax(where s < t ∨ s = t)(Kh[k, s] · Qr[t, k])
  Yh[s, t +1] := Pa[s] }) gcKvIn "Yh"
    (tl [4,4] [0, 1, 0.11920292202211755, 0.5922010701861591,
               0, 0, 0.8807970779778823, 0.3591881057825386,
               0, 0, 0, 0.04861082403130227,
               0, 0, 0, 0])

-- d3 REFUSE a DATA mask (`+ Mk[s, t]`, -inf above the diagonal): data is not a guard, the certificate
-- cannot read tensor values. Neighbour `gcKvHist` (the same exclusion as a `where` mask).
#guard sourceCompileCauseOf (tlprog!{ iter t = 4
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Yh[s, 0]    := Y0[s]
  Pa[s.]      := softmax(Kh[k, s] · Qr[t, k] + Mk[s, t])
  Yh[s, t +1] := Pa[s] })
    (gcKvIn.insert "Mk" (tl [4,4] [0, 0, 0, 0, gcNinf, 0, 0, 0, gcNinf, gcNinf, 0, 0,
                                   gcNinf, gcNinf, gcNinf, 0]))
  == some (.scan (.stateReadNotCausal "Kh" "Kh" 1 0 0))

-- d4a REFUSE `where s ≥ 0` (no `t`: bounds nothing); neighbour `gcKvHist`.
#guard sourceCompileCauseOf (tlprog!{ iter t = 4
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Yh[s, 0]    := Y0[s]
  Pa[s.]      := softmax(where s ≥ 0)(Kh[k, s] · Qr[t, k])
  Yh[s, t +1] := Pa[s] }) gcKvIn == some (.scan (.stateReadNotCausal "Kh" "Kh" 1 0 0))

def gcLinIn : HashMap String DenseTensor := HashMap.ofList
  [("K0", tl [2] [0.5, -1]), ("V0", tl [2] [1, 2]), ("Y0", tl [2] [0, 0]),
   ("Kn", tl [4,2] [1,0, 0,1, 1,1, 0,0]), ("Qr", tl [4,2] [1,0, 2,1, 1,-1, 0,0]),
   ("Vn", tl [4,2] [3,1, -1,2, 0,5, 1,1])]

-- ACCEPT `lin_hist` (real Iverson history sum, linear attention over the history): the Iverson factor
-- of the read's own term is its guard.
def gcLinHist : TLProgram := tlprog!{ iter t = 4
  axis s : ℕ = 4
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Y[v, t +1]  := Kh[k, s] · Qr[t, k] · [s ≤ t] · Vh[v, s] }
#guard diffEqB gcLinHist gcLinIn "Y" (tl [2,4] [0, 0.5, 6, 5.5, 0, 1, 2, 2])

-- d4b REFUSE Iverson `[0 = 0]` (constant true, no `t`); neighbour `gcLinHist`.
#guard sourceCompileCauseOf (tlprog!{ iter t = 4
  axis s : ℕ = 4
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Y[v, t +1]  := Kh[k, s] · Qr[t, k] · [0 = 0] · Vh[v, s] }) gcLinIn
  == some (.scan (.stateReadNotCausal "Kh" "Kh" 2 0 0))

-- d6 REFUSE Iverson look-ahead `[s ≤ t + 1]`; neighbour `gcLinHist`.
#guard sourceCompileCauseOf (tlprog!{ iter t = 4
  axis s : ℕ = 4
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Y[v, t +1]  := Kh[k, s] · Qr[t, k] · [s ≤ t + 1] · Vh[v, s] }) gcLinIn
  == some (.scan (.stateReadNotCausal "Kh" "Kh" 2 0 0))

def gcLinZIn : HashMap String DenseTensor := gcLinIn.insert "Z" (tl [2,4] [1,2,3,4, 5,6,7,8])

-- d5 REFUSE a guard on ANOTHER term (`… + [s ≤ t] · Z[v, s]`): an Iverson factor annihilates only
-- its own term. Neighbour: the guard on BOTH terms is ACCEPTED with the independent value.
#guard sourceCompileCauseOf (tlprog!{ iter t = 4
  axis s : ℕ = 4
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Y[v, t +1]  := Kh[k, s] · Qr[t, k] · Vh[v, s] + [s ≤ t] · Z[v, s] }) gcLinZIn
  == some (.scan (.stateReadNotCausal "Kh" "Kh" 2 0 0))
#guard diffEqB (tlprog!{ iter t = 4
  axis s : ℕ = 4
  Kh[k, 0]    := K0[k]
  Kh[k, t +1] := Kn[t, k]
  Vh[v, 0]    := V0[v]
  Vh[v, t +1] := Vn[t, v]
  Y[v, 0]     := Y0[v]
  Y[v, t +1]  := Kh[k, s] · Qr[t, k] · [s ≤ t] · Vh[v, s] + [s ≤ t] · Z[v, s] }) gcLinZIn "Y"
    (tl [2,4] [0, 1.5, 9, 11.5, 0, 6, 13, 20])

-- ACCEPT the max-plus prefix DP `D[t+1] = max_{s ≤ t} D[s] + W[s, t]` (Iverson guard, tropical).
def gcDpPrefix : TLProgram := tlprog!{ iter t = 4
  D[j, 0]    := D0[j]
  D[j, t +1] := maxreduce(D[j, s] · W[s, t] · [s ≤ t]) }
#guard diffEqB gcDpPrefix
    (HashMap.ofList [("D0", tl [1] [0]), ("W", tl [4,4] [1,5,2,7, 0,3,1,2, 0,0,4,1, 0,0,0,6])])
    "D" (tl [1,4] [0, 1, 5, 9])

-- ACCEPT `dp_segment`: an Iverson `∧` window certifies through its first conjunct; row 1 starts at
-- -inf and stays there (absorption), so a guard-false cell never leaks a finite value.
def gcDpSegment : TLProgram := tlprog!{ iter t = 7
  axis s : ℕ = 5
  tensor f64 D0(j), W(s, t), D(j, t)
  D[j, 0]    := D0[j]
  D[j, t +1] := maxreduce(D[j, s] · W[s, t] · [s ≤ t ∧ s > t - 3]) }
#guard diffEqB gcDpSegment
    (HashMap.ofList [("D0", tl [2] [0, gcNinf]),
      ("W", tl [5,7] [1,5,2,7,3,0,2, 0,3,1,2,gcNinf,4,1, 2,0,4,1,0,2,3, 1,1,0,6,2,gcNinf,5,
                      0,2,3,1,4,1,2])])
    "D" (tl [2,7] [0, 1, 5, 9, 15, 19, 16,
                   gcNinf, gcNinf, gcNinf, gcNinf, gcNinf, gcNinf, gcNinf])

def gcUIn : HashMap String DenseTensor := HashMap.ofList
  [("D0", tl [1] [1]), ("W", tl [4,4] [1,1,1,1, 1,1,1,1, 1,1,1,1, 1,1,1,1])]

-- REFUSE an Iverson-guarded history read under a UNARY (`sin`, max-plus): a unary is evaluated on the
-- unwritten slot's init value before the guard selects, so a domain error there (`log`, `recip`) would
-- still fail. The Iverson adapter therefore certifies BARE reads only. The reference evaluates this
-- program, and a false guard discards `sin(-inf)`: `D = [1, sin 1 + 1, ..]`.
-- Neighbour: the bare read is ACCEPTED (`D = [1, 2, 3, 4]`).
def gcUnaryIverson : TLProgram := tlprog!{ iter t = 4
  D[j, 0]    := D0[j]
  D[j, t +1] := maxreduce(sin(D[j, s]) · W[s, t] · [s ≤ t]) }
#guard sourceCompileCauseOf gcUnaryIverson gcUIn
  == some (.scan (.stateReadNotCausal "D" "D" 0 0 0))
#guard (sourceEvalOf gcUnaryIverson gcUIn "D").map (fun t =>
    let s1 := Float.sin 1 + 1
    let s2 := Float.sin s1 + 1
    DenseTensor.approxEq t (tl [1,4] [1, s1, s2, s2])) == some true
#guard diffEqB (tlprog!{ iter t = 4
  D[j, 0]    := D0[j]
  D[j, t +1] := maxreduce(D[j, s] · W[s, t] · [s ≤ t]) }) gcUIn "D" (tl [1,4] [1, 2, 3, 4])

/-! ## Cross-algebra initialization in source-level Iverson causality

A real reader of a tropical history is a legal source cast. Its completed H is finite, and its unwritten
cells hold an infinity that a guard-false term never uses. In the rows below a leaked cell would change
the value: added (`+inf`), times a negative weight (`+inf`), or times `0` (NaN). -/

def gcInitSourceIn : HashMap String DenseTensor := HashMap.ofList
  [("H0", tl [1] [1]), ("D0", tl [1] [0]), ("W", tl [1,3] [2,3,4])]

def gcInitMinSource : TLProgram := tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t), D(j, t)
  H[j, 0]    := minreduce(H0[j])
  H[j, t +1] := minreduce(W[j, t])
  D[j, 0]    := D0[j]
  D[j, t +1] := H[j, s] · [s ≤ t] }
#guard diffEqB gcInitMinSource gcInitSourceIn "D" (tl [1,3] [0,1,3])

-- The nearest refusal: the guard admits slot `t + 1`, which is not written yet.
#guard sourceCompileCauseOf (tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t), D(j, t)
  H[j, 0]    := minreduce(H0[j])
  H[j, t +1] := minreduce(W[j, t])
  D[j, 0]    := D0[j]
  D[j, t +1] := H[j, s] · [s ≤ t + 1] }) gcInitSourceIn ==
  some (.scan (.stateReadNotCausal "H" "H" 1 0 0))

-- A max-plus history (`-inf` cells) with weights `2, -1, 0`.
#guard diffEqB (tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t), D(j, t), V(s)
  H[j, 0]    := maxreduce(H0[j])
  H[j, t +1] := maxreduce(W[j, t])
  D[j, 0]    := D0[j]
  D[j, t +1] := H[j, s] · [s ≤ t] · V[s] }) (gcInitSourceIn.insert "V" (tl [3] [2,-1,0]))
  "D" (tl [1,3] [0,2,0])

-- Two scan axes: whether a guard-false cell is written yet depends on the visit order.
#guard diffEqB (tlprog!{ iter r = 3, c = 3
  axis s : ℕ = 3
  tensor f64 Z(r), A(r, c), H(r, c), D(r, c), V(s)
  H[r, 0]       := maxreduce(Z[r])
  H[r +1, c +1] := maxreduce(H[r, c] · A[r, c])
  D[r, 0]       := Z[r]
  D[r +1, c +1] := H[s, c] · [s ≤ r ∧ s > 0] · V[s] }) (HashMap.ofList
    [("Z", tl [3] [1,2,3]), ("A", tl [3,3] [1,1,1, 1,1,1, 1,1,1]), ("V", tl [3] [0,3,-1])])
  "D" (tl [3,3] [1,0,0, 2,0,0, 3,6,6])

-- Changing only H's writing algebra preserves the value.
def gcInitRealSource : TLProgram := tlprog!{ iter t = 3
  axis s : ℕ = 3
  tensor f64 H0(j), D0(j), W(j, t), H(j, t), D(j, t)
  H[j, 0]    := H0[j]
  H[j, t +1] := W[j, t]
  D[j, 0]    := D0[j]
  D[j, t +1] := H[j, s] · [s ≤ t] }
#guard diffEqB gcInitRealSource gcInitSourceIn "D" (tl [1,3] [0,1,3])

/-! ## Reference and plan agree on guard-false cells whatever they hold

A term with a false Iverson factor is `reduceId`, whatever its read holds. The checked plan reads the
PRE-step snapshot, so an unwritten future cell still holds the initializer; the reference publishes
each state write into the step's own environment, so the same cell holds the freshly written value.
`gcLinHist` with `Kn[0, 0] = +inf` writes `Kh[0, 1] = inf` at step 0, where `Y[., 1]` reads it under
the false guard `[1 ≤ 0]`. The finite neighbour is `gcLinHist` on `gcLinIn` above. -/

def gcInfinity : Float := 1.0 / 0.0

def gcLinInfIn : HashMap String DenseTensor :=
  gcLinIn.insert "Kn" (tl [4,2] [gcInfinity,0, 0,1, 1,1, 0,0])

/-- The checked plan's output tensor for one named key, `none` on any failure. -/
def planEvalOf (p : TLProgram) (inputs : HashMap String DenseTensor) (key : String) :
    Option DenseTensor :=
  match p.explicitF64.compileToScheduled.run 0 with
  | .error _ _ => none
  | .ok sched _ =>
      match prepareEvalPlan sched (InputSignature.ofDenseInputs inputs) with
      | .error _ => none
      | .ok prepared =>
          match runPreparedDense prepared inputs with
          | .error _ => none
          | .ok report => report.env[key]?

-- Both executors are finite where the guard is false (`Y[., 1]` is the finite neighbour's `[0.5, 1]`)
-- and agree on every cell.
#guard (planEvalOf gcLinHist gcLinInfIn "Y").map (·.data) ==
  some #[0, 0.5, gcInfinity, gcInfinity, 0, 1, gcInfinity, gcInfinity]
#guard (sourceEvalOf gcLinHist gcLinInfIn "Y").map (·.data) ==
  some #[0, 0.5, gcInfinity, gcInfinity, 0, 1, gcInfinity, gcInfinity]

end LeanNCD.Eval.Plan.NonlinCompileTest