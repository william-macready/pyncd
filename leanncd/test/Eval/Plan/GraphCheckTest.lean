import LeanNCD.Eval.Plan.EvalPlan
import Common.Except

/-!
# Wave C C3 graph checker tests

Reference graphs plus mutation coverage for `checkPlan`'s wiring invariants (slot availability,
production order) on top of `checkAssign`'s already-tested local invariants.

Migrated (Wave F F3, Task 4) to `RawEvalPlan`'s current shape: no `version` field (removed §2.3),
`steps : Array PlanStep` (every entry wrapped in `.local (.assign _)`), and `checkPlan`'s error type
`Located StepCause` (every `PlanError`-shaped expectation below is a `.plan` cause at its path).
-/

namespace LeanNCD.Eval.Plan.GraphCheckTest
open LeanNCD.Eval.Plan TestCommon

/-- An identity read: `Y[i] := X[slot][i]`. -/
def idRead (slot : TensorSlot) : ReadPlan :=
  { sourceSlot := slot, map := { coeffs := #[#[1]], bias := #[0] }
  , sourceShape := #[2], oobPolicy := .zeroPad }

/-- An identity node: destination `dest` copies `src` verbatim. -/
def idNode (dest src : TensorSlot) : AssignPlan :=
  { contextShape := #[], destinationSlot := dest, outputShape := #[2]
  , terms := #[{ iterationShape := #[2], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read (idRead src)] }]
  , algebra := admittedAlgebra }

/-!
## Chain: X -> Y -> Z
-/

def chainSigs : Array TensorSignature :=
  #[ { shape := #[2], dtype := .f64 }   -- 0 = X (input)
   , { shape := #[2], dtype := .f64 }   -- 1 = Y
   , { shape := #[2], dtype := .f64 } ] -- 2 = Z

def chainPlan : RawEvalPlan :=
  { tensorSigs := chainSigs, inputSlots := #[0]
  , steps := #[.local (.assign (idNode 1 0)), .local (.assign (idNode 2 1))] }

-- the chain is accepted
#guard isOk (checkPlan chainPlan)

/-!
## Diamond / fan-out with an unused input: X -> A, X -> B, {A, B} -> C; slot 4 (`W`) is a second
input never read by any node.
-/

def diamondSigs : Array TensorSignature :=
  #[ { shape := #[2], dtype := .f64 }   -- 0 = X (input)
   , { shape := #[2], dtype := .f64 }   -- 1 = A
   , { shape := #[2], dtype := .f64 }   -- 2 = B
   , { shape := #[2], dtype := .f64 }   -- 3 = C
   , { shape := #[2], dtype := .f64 } ] -- 4 = W (input, unused)

/-- `C[i] := A[i] + B[i]`: two single-factor terms, folded by `reduceOp = add`. -/
def nodeC : AssignPlan :=
  { contextShape := #[], destinationSlot := 3, outputShape := #[2]
  , terms := #[ { iterationShape := #[2], contextPos := #[], outputPos := #[0], reductionPos := #[]
                , factors := #[.read (idRead 1)] }
              , { iterationShape := #[2], contextPos := #[], outputPos := #[0], reductionPos := #[]
                , factors := #[.read (idRead 2)] } ]
  , algebra := admittedAlgebra }

def diamondPlan : RawEvalPlan :=
  { tensorSigs := diamondSigs, inputSlots := #[0, 4]
  , steps := #[.local (.assign (idNode 1 0)), .local (.assign (idNode 2 0)), .local (.assign nodeC)]
   }

-- the diamond (fan-out + convergence + an unused input) is accepted
#guard isOk (checkPlan diamondPlan)

/-!
## Mutations
-/

-- duplicate input slot
#guard errOf (checkPlan { diamondPlan with inputSlots := #[0, 0] })
  == some (Located.mk [] (.plan (.duplicateInputSlot 0)))

-- input slots not ordered (decreasing, not equal)
#guard errOf (checkPlan { diamondPlan with inputSlots := #[4, 0] })
  == some (Located.mk [] (.plan (.inputSlotsNotOrdered 0)))

-- input slot out of range
#guard errOf (checkPlan { diamondPlan with inputSlots := #[0, 99] })
  == some (Located.mk [] (.plan (.slotOutOfRange 99 5)))

-- node-level destination slot out of range: nodeA (index 0) targets slot 99, which doesn't exist
-- in the 5-slot table. The path carries the node, matching every other per-node failure in this
-- loop.
#guard errOf (checkPlan
    { diamondPlan with steps := #[.local (.assign (idNode 99 0)), .local (.assign (idNode 2 0)),
      .local (.assign nodeC)] })
  == some (Located.mk [.node 0] (.plan (.slotOutOfRange 99 5)))

-- node-level source slot out of range: nodeC (index 2) reads slot 99 via its first term/first
-- factor instead of slot 1. The path carries the node only, same as the destination case above.
#guard errOf (checkPlan
  { diamondPlan with steps := #[.local (.assign (idNode 1 0)), .local (.assign (idNode 2 0)),
      .local (.assign { nodeC with terms := #[{ nodeC.terms[0]! with factors := #[.read (idRead 99)] }, nodeC.terms[1]!] })] })
  == some (Located.mk [.node 2] (.plan (.slotOutOfRange 99 5)))

-- invalid forward read: nodeC (index 2) reads slot 3 (its own not-yet-produced destination) via
-- its first term/first factor instead of slot 1
#guard errOf (checkPlan
  { diamondPlan with steps := #[.local (.assign (idNode 1 0)), .local (.assign (idNode 2 0)),
      .local (.assign { nodeC with terms := #[{ nodeC.terms[0]! with factors := #[.read (idRead 3)] }, nodeC.terms[1]!] })] })
  == some (Located.mk [.node 2, .term 0, .factor 0] (.plan (.forwardRead 3)))

-- reordering a DEPENDENT node is rejected outright, not merely "a different but valid result":
-- moving nodeC (which reads slots 1 and 2) before the nodes that produce them is a
-- forwardRead, not a permitted reordering — "reordering preserves results only when
-- dependencies permit it" (A.7) is enforced by rejection here, not by computing a wrong answer.
#guard errOf (checkPlan
    { diamondPlan with steps := #[.local (.assign nodeC), .local (.assign (idNode 1 0)),
      .local (.assign (idNode 2 0))] })
  == some (Located.mk [.node 0, .term 0, .factor 0] (.plan (.forwardRead 1)))

-- duplicate destination: nodeB (index 1) overwritten to also target slot 1 (nodeA's destination);
-- the path names the later writer, the cause the first
#guard errOf (checkPlan
    { diamondPlan with steps := #[.local (.assign (idNode 1 0)), .local (.assign (idNode 1 0)),
      .local (.assign nodeC)] })
  == some (Located.mk [.node 1] (.plan (.duplicateDestination 1 0)))

-- input slot overwritten: a node targets input slot 4 (W)
#guard errOf (checkPlan
    { diamondPlan with steps := #[.local (.assign (idNode 4 0)), .local (.assign (idNode 2 0)),
      .local (.assign nodeC)] })
  == some (Located.mk [.node 0] (.plan (.inputSlotOverwritten 4)))

-- missing production: drop nodeC, so slot 3 (C) is declared in tensorSigs but never produced
#guard errOf (checkPlan { diamondPlan with
    steps := #[.local (.assign (idNode 1 0)), .local (.assign (idNode 2 0))] })
  == some (Located.mk [] (.plan (.missingProduction 3)))

-- local error propagated with node context: nodeA's own outputShape is mutated to disagree with
-- its destination signature, which checkAssign already rejects (destinationShapeMismatch),
-- located here at the node index that produced it
#guard errOf (checkPlan
  { diamondPlan with steps :=
      #[.local (.assign { idNode 1 0 with outputShape := #[3] }), .local (.assign (idNode 2 0)),
        .local (.assign nodeC)] })
  == some (Located.mk [.node 0] (.plan (.destinationShapeMismatch #[3] #[2])))

/-!
## Thread 4 (Task 2) regressions: `sourceSlot == destinationSlot` unreachability inside
`checkPointwise`/`checkAxiswise` relies on `checkPlan`'s own availability discipline — these two
fixtures pin that reliance at the `checkPlan` level, not by adding a redundant guard inside the
Nonlin checkers themselves.
-/

/-- Minimal 2-slot table shared by both self-aliasing fixtures below. -/
def selfAliasSigs : Array TensorSignature :=
  #[ { shape := #[2], dtype := .f64 }, { shape := #[2], dtype := .f64 } ]

/-- Never-produced case: the only step reads and writes slot 1, which is neither an input slot
    nor produced by any earlier step. `available[1]` starts `false`, so the destination-check
    (which only rejects an ALREADY-produced destination) passes, and the source-check then finds
    slot 1 unavailable — `forwardRead`, not `duplicateDestination`. -/
def neverProducedSelfAliasPlan : RawEvalPlan :=
  { tensorSigs := selfAliasSigs, inputSlots := #[]
  , steps := #[.local (.pointwise
      { sourceSlot := 1, destinationSlot := 1, shape := #[2], fn := .relu })]
   }

#guard errOf (checkPlan neverProducedSelfAliasPlan)
  == some (Located.mk [.node 0] (.plan (.forwardRead 1)))

/-- Already-produced case: an `.assign` produces slot 1 first, then a `.pointwise` step reads and
    writes that same slot 1. `available[1]` is already `true` by the time this step's own checks
    run, so the destination-check fires first — `duplicateDestination`, not `forwardRead`. -/
def duplicateSelfAliasPlan : RawEvalPlan :=
  { tensorSigs := selfAliasSigs, inputSlots := #[0]
  , steps := #[.local (.assign (idNode 1 0))
              , .local (.pointwise
                  { sourceSlot := 1, destinationSlot := 1, shape := #[2], fn := .relu })]
   }

#guard errOf (checkPlan duplicateSelfAliasPlan)
  == some (Located.mk [.node 1] (.plan (.duplicateDestination 1 0)))

/-!
## Read sites per step kind: scatter and axiswise forward reads

`checkPlan` checks each local step's reads through `BlockStep.reads`; each kind's refusal below sits
beside its legal neighbour, which differs in the one read slot (or the step order).
-/

/-- `nodeC` scattered through the identity placement into slot 3, with a second read factor
    `Y[src]` in its SECOND term: `C[i] := A[i] + B[i] * Y[i]`. -/
def readSiteScatter (src : TensorSlot) : ScatterPlan :=
  { compute := { nodeC with terms := #[nodeC.terms[0]!,
      { nodeC.terms[1]! with factors := #[.read (idRead 2), .read (idRead src)] }] }
  , destShape := #[2], outCoeffs := #[#[1]], outBias := #[0] }

def readSiteScatterPlan (src : TensorSlot) : RawEvalPlan :=
  { diamondPlan with steps := #[.local (.assign (idNode 1 0)), .local (.assign (idNode 2 0)),
      .local (.scatter (readSiteScatter src))] }

-- Scatter forward read: the compute half reads slot 3 (its own not-yet-produced destination) at
-- term 1, factor 1. A flattened slot list would place it at term 0 (factor 2 or 0).
#guard errOf (checkPlan (readSiteScatterPlan 3))
  == some (Located.mk [.node 2, .term 1, .factor 1] (.plan (.forwardRead 3)))

-- Legal neighbour: the same scatter reading slot 1, produced by node 0.
#guard isOk (checkPlan (readSiteScatterPlan 1))

/-- `chainPlan`'s second node as an axiswise softmax, `Z := softmax(Y)`. -/
def readSiteAxiswise : RawAxiswisePlan :=
  { sourceSlot := 1, destinationSlot := 2, shape := #[2], axisPos := 0, fn := .softmax }

-- Axiswise forward read, located at the node alone (no term/factor): the axiswise node placed
-- before the producer of its source.
#guard errOf (checkPlan { chainPlan with
    steps := #[.local (.axiswise readSiteAxiswise), .local (.assign (idNode 1 0))] })
  == some (Located.mk [.node 0] (.plan (.forwardRead 1)))

-- Legal neighbour: producer first.
#guard isOk (checkPlan { chainPlan with
    steps := #[.local (.assign (idNode 1 0)), .local (.axiswise readSiteAxiswise)] })

/-!
## `checkPointwise` failure surfacing as `StepCause.nonlin` (review finding, Important #2)

Mirrors `EvalPlanTest.lean`'s `scanFailPlan`/`.scan` fixture for the sibling `.nonlin`
constructor: pins that a `checkPointwise`/`checkAxiswise` failure surfaces as `.nonlin cause`
located at the step, rather than being swallowed or mis-wrapped as a `.plan` cause.
-/

def nonlinFailSigs : Array TensorSignature :=
  #[ { shape := #[2], dtype := .f64 }, { shape := #[2], dtype := .f64 } ]

-- The step's declared `shape := #[3]` disagrees with slot 0's actual signature shape `#[2]`;
-- `checkNonlinIO` catches this as `sourceShapeMismatch` before any dense evaluation is possible.
def nonlinFailPlan : RawEvalPlan :=
  { tensorSigs := nonlinFailSigs, inputSlots := #[0]
  , steps := #[.local (.pointwise
      { sourceSlot := 0, destinationSlot := 1, shape := #[3], fn := .relu })]
   }

#guard errOf (checkPlan nonlinFailPlan)
  == some (Located.mk [.node 0] (.nonlin (.sourceShapeMismatch #[3] #[2])))

/-!
## `CheckedEvalPlan` privacy (compile-time check, folded into this file per A.3's module list —
no separate privacy-test module for C3)
-/

-- normal construction via the checker succeeds
#guard (checkPlan diamondPlan).toOption.isSome

-- must NOT compile: def smuggled : CheckedEvalPlan := ⟨diamondPlan, #[], .float64⟩

/-! ## f32 slice Task 2: graph-level storage kind, mixed tables, and the binary32 step-kind fragment

Fixtures 6, 7, 8, 14's `f32UnsupportedStepOrder` half, and 16. All built from `chainPlan` /
`nonlinFailPlan` above, changing only the fields each case names. F32-B Task 3 admitted the two
nonlinearity step kinds in a binary32 graph: fixture 8 and fixture 16's axiswise case are now
acceptances (F32-B fixture 3.10), and `f32UnsupportedStepOrder` is re-pointed at a scatter (F32-B
fixture 3.11). -/

def storageOf : Except (Located StepCause) CheckedEvalPlan → Option LeanNCD.StorageKind
  | .ok c => some c.storageKind | .error _ => none

/-! ### Fixture 6: an accepted one-node f32 graph, and a located mixed-table rejection -/

/-- `chainPlan` reduced to its FIRST step (`.local (.assign (idNode 1 0))`) and its first two
    signatures, both retagged `f32`, with the binary32 sum-product algebra. Everything else — shapes, the
    identity read, `inputSlots` — is `chainPlan`'s own. -/
def f32OneNodePlan : RawEvalPlan :=
  { tensorSigs := #[ { shape := #[2], dtype := .f32 }, { shape := #[2], dtype := .f32 } ]
  , inputSlots := #[0]
  , steps := #[.local (.assign { idNode 1 0 with algebra := admittedAlgebraF32 })] }

#guard isOk (checkPlan f32OneNodePlan)
#guard storageOf (checkPlan f32OneNodePlan) == some LeanNCD.StorageKind.float32

-- Control: the ORIGINAL binary64 chain records `.float64`, so fixture 6's acceptance is not an
-- implementation that stamps `.float32` on everything.
#guard storageOf (checkPlan chainPlan) == some LeanNCD.StorageKind.float64

/-- `chainPlan` with a fourth signature appended that is NOT added to `inputSlots`, and dtypes
    `[f32, f32, f64, f64]`. Two trailing mismatches, so first-offending-slot and
    last-offending-slot are distinguishable; four entries, so the reported slot `2` is distinct from
    the table-size count `4`. The unused non-input slot 3 also makes the plan wiring-invalid
    (`missingProduction 3`), which is deliberate: it gives the "storage derivation runs BEFORE outer
    graph wiring" claim a fixture that can fail if the order is ever reversed. -/
def f32MixedTablePlan : RawEvalPlan :=
  { chainPlan with
    tensorSigs := #[ { shape := #[2], dtype := .f32 }
                   , { shape := #[2], dtype := .f32 }
                   , { shape := #[2], dtype := .f64 }
                   , { shape := #[2], dtype := .f64 } ] }

#guard errOf (checkPlan f32MixedTablePlan)
  == some (Located.mk [] (.plan (.mixedStorageKinds 2 .f32 .f64)))

/-! ### Fixture 7: mixed real/Boolean graphs, in BOTH precisions

These fail if the implementation compares concrete dtypes instead of storage kinds, or permanently
assigns `bool` to Float64 storage. -/

-- f64 case: input slot 0 alone retagged `bool`; both f64 destination nodes read that Boolean
-- source, which `checkAssign` admits (gathering is dtype-blind).
def f64BoolChainPlan : RawEvalPlan :=
  { chainPlan with
    tensorSigs := #[ { shape := #[2], dtype := .bool }
                   , { shape := #[2], dtype := .f64 }
                   , { shape := #[2], dtype := .f64 } ] }

#guard isOk (checkPlan f64BoolChainPlan)
#guard storageOf (checkPlan f64BoolChainPlan) == some LeanNCD.StorageKind.float64

-- f32 case: signatures `[f32, bool, f32]`. Node 1 writes the Boolean slot (Boolean algebra) reading
-- the f32 slot 0; node 2 writes the f32 slot 2 reading that Boolean slot 1 — so BOTH an f32→bool
-- and a bool→f32 read occur, in one graph whose derived carrier is `.float32`.
def f32BoolChainPlan : RawEvalPlan :=
  { tensorSigs := #[ { shape := #[2], dtype := .f32 }
                   , { shape := #[2], dtype := .bool }
                   , { shape := #[2], dtype := .f32 } ]
  , inputSlots := #[0]
  , steps := #[ .local (.assign { idNode 1 0 with algebra := admittedAlgebraBool })
              , .local (.assign { idNode 2 1 with algebra := admittedAlgebraF32 }) ] }

#guard isOk (checkPlan f32BoolChainPlan)
#guard storageOf (checkPlan f32BoolChainPlan) == some LeanNCD.StorageKind.float32

/-! ### Fixture 8: a structurally valid pointwise step in an f32 graph

`nonlinFailPlan` with its deliberately mismatched pointwise `shape` corrected from `#[3]` to `#[2]`
and both signatures retagged `f32`. Originally a CAPABILITY rejection (a binary32 graph could not
hold a pointwise step); since F32-B Task 3 (fixture 3.10) it is ACCEPTED, and the graph records `.float32` —
which only `checkPointwiseF32` can produce here, since the binary64 `checkPointwise` refuses an
`.f32` destination (`dtypeNotAdmitted 1 .f32`). -/
def f32PointwiseStep : RawPointwisePlan :=
  { sourceSlot := 0, destinationSlot := 1, shape := #[2], fn := .relu }

def f32PointwisePlan : RawEvalPlan :=
  { tensorSigs := #[ { shape := #[2], dtype := .f32 }, { shape := #[2], dtype := .f32 } ]
  , inputSlots := #[0]
  , steps := #[.local (.pointwise f32PointwiseStep)] }

#guard isOk (checkPlan f32PointwisePlan)
#guard storageOf (checkPlan f32PointwisePlan) == some LeanNCD.StorageKind.float32

-- Control: the SAME shape-corrected pointwise node in a BINARY64 table is accepted and records
-- `.float64`, so fixture 8's `.float32` is the table's kind and not a constant.
#guard storageOf (checkPlan { f32PointwisePlan with
  tensorSigs := #[ { shape := #[2], dtype := .f64 }, { shape := #[2], dtype := .f64 } ] })
  == some LeanNCD.StorageKind.float64

/-! ### Fixture 14 (second half): `f32UnsupportedStepOrder`

A VALID f32 assignment at step 0, a VALID f32 pointwise node at step 1, and a scatter at step 2
(F32-B fixture 3.11 re-pointed this from the `[assign, pointwise]` graph that reported index 1,
now that pointwise is admitted; F32-D now admits the scatter too). The graph is therefore ACCEPTED
as `.float32` outright — there is no step kind a binary32 graph refuses. The outer-index claim moves
to `f32StepOrderWithScan` below (Fixture 14's index witness, re-pointed), which appends scan steps
this graph still lacks.

The scatter is `f32Scatter`'s shape (fixture 16 below) renumbered to read the pointwise destination
(slot 2, `[2]`) and write a fresh `f32` slot 3 (`[4]`, `Out[2*i] := Z[i]`). Acceptance now requires
the whole graph to pass wiring and local checks too, not just the capability loop; the binary64
control below pins that it is well-formed. -/
def stepOrderScatter (alg : ContractionAlgebra) : ScatterPlan :=
  { compute := { contextShape := #[], destinationSlot := 3, outputShape := #[2]
               , terms := #[{ iterationShape := #[2], contextPos := #[], outputPos := #[0]
                            , reductionPos := #[], factors := #[.read (idRead 2)] }]
               , algebra := alg }
  , destShape := #[4], outCoeffs := #[#[2]], outBias := #[0] }

def f32UnsupportedStepOrder : RawEvalPlan :=
  { tensorSigs := #[ { shape := #[2], dtype := .f32 }
                   , { shape := #[2], dtype := .f32 }
                   , { shape := #[2], dtype := .f32 }
                   , { shape := #[4], dtype := .f32 } ]
  , inputSlots := #[0]
  , steps := #[ .local (.assign { idNode 1 0 with algebra := admittedAlgebraF32 })
              , .local (.pointwise
                  { sourceSlot := 1, destinationSlot := 2, shape := #[2], fn := .relu })
              , .local (.scatter (stepOrderScatter admittedAlgebraF32)) ] }

#guard storageOf (checkPlan f32UnsupportedStepOrder) == some LeanNCD.StorageKind.float32

-- Control: the same graph in binary64 (signatures and both algebras retagged) is ACCEPTED, so the
-- scatter above is well-formed.
#guard isOk (checkPlan
  { tensorSigs := #[ { shape := #[2], dtype := .f64 }
                   , { shape := #[2], dtype := .f64 }
                   , { shape := #[2], dtype := .f64 }
                   , { shape := #[4], dtype := .f64 } ]
  , inputSlots := #[0]
  , steps := #[ .local (.assign (idNode 1 0))
              , .local (.pointwise
                  { sourceSlot := 1, destinationSlot := 2, shape := #[2], fn := .relu })
              , .local (.scatter (stepOrderScatter admittedAlgebra)) ] })

/-! ### Fixture 16: every remaining non-assignment `PlanStep` constructor, through outer `checkPlan`

One raw graph per remaining step kind, each with a HOMOGENEOUS f32 signature context and the step
shape cloned from that kind's own accepted donor elsewhere in this suite — `ScatterCheckTest`'s
`upScatter` (`Out[2*i] := X[i]`, `X : [3]`, extent 6), `ScanTest`'s `linearScan` (`S[iterAt l 0] :=
S0`; `S[iterNext l] := S[l] + X[l]`), and `NonlinCheckTest`'s `baselineAxiswise` (softmax over axis
0). Together with fixture 8's pointwise case these exhaust `PlanStep`'s four non-assignment
constructors.

The scatter case is an acceptance since F32-D; the scan case is ALSO an acceptance, since F32-C. The
axiswise case is an ACCEPTANCE since F32-B Task 3 (fixture 3.10). -/

-- Scatter. `upScatter`'s geometry verbatim, with the compute half's algebra and the coherent `fill`
-- moved to the binary32 table so the plan is f32 throughout rather than half-converted.
def f32ScatterCompute : AssignPlan :=
  { contextShape := #[], destinationSlot := 1, outputShape := #[3]
  , terms := #[{ iterationShape := #[3], contextPos := #[], outputPos := #[0], reductionPos := #[]
               , factors := #[.read { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }
                                    , sourceShape := #[3], oobPolicy := .zeroPad }] }]
  , algebra := admittedAlgebraF32 }

def f32Scatter : ScatterPlan :=
  { compute := f32ScatterCompute, destShape := #[6], outCoeffs := #[#[2]], outBias := #[0] }

def f32ScatterPlan : RawEvalPlan :=
  { tensorSigs := #[ { shape := #[3], dtype := .f32 }, { shape := #[6], dtype := .f32 } ]
  , inputSlots := #[0], steps := #[.local (.scatter f32Scatter)] }

#guard storageOf (checkPlan f32ScatterPlan) == some LeanNCD.StorageKind.float32

-- Scan. `linearScan`'s geometry verbatim: outer slots `0 = S0` (scalar), `1 = X : [3]`,
-- `2 = S : [3]`; `historyExtents := #[3]`, so `stepExtents = #[2]`.
def f32ScanState : StateSlot :=
  { destSlot := 2, advancingDims := #[0], materialization := .completeHistory }

def f32ScanBaseBlock : RawPlanBlock :=
  { contextShape := #[], tensorSigs := #[{ shape := #[], dtype := .f32 }]
  , inputs := #[0], steps := #[], outputs := #[0] }

def f32ScanStepAssign : AssignPlan :=
  { contextShape := #[2], destinationSlot := 2, outputShape := #[]
  , terms := #[ { iterationShape := #[2], contextPos := #[0], outputPos := #[], reductionPos := #[]
                , factors := #[.read { sourceSlot := 0, map := { coeffs := #[#[1]], bias := #[0] }
                                     , sourceShape := #[3], oobPolicy := .zeroPad }] }
              , { iterationShape := #[2], contextPos := #[0], outputPos := #[], reductionPos := #[]
                , factors := #[.read { sourceSlot := 1, map := { coeffs := #[#[1]], bias := #[0] }
                                     , sourceShape := #[3], oobPolicy := .zeroPad }] } ]
  , algebra := admittedAlgebraF32 }

def f32ScanStepBlock : RawPlanBlock :=
  { contextShape := #[2]
  , tensorSigs := #[ { shape := #[3], dtype := .f32 }, { shape := #[3], dtype := .f32 }
                   , { shape := #[], dtype := .f32 } ]
  , inputs := #[0, 1], steps := #[.assign f32ScanStepAssign], outputs := #[2] }

def f32Scan : RawScanPlan :=
  { states := #[f32ScanState]
  , baseBlock := f32ScanBaseBlock
  , baseCaptures := #[{ inputSlot := 0, source := .external 0 }]
  , baseWrites := #[{ outputSlot := 0, stateIndex := 0, map := { coeffs := #[#[]], bias := #[0] } }]
  , stepBlock := f32ScanStepBlock
  , stepCaptures := #[{ inputSlot := 0, source := .external 1 }, { inputSlot := 1, source := .state 0 }]
  , stepWrites := #[{ outputSlot := 2, stateIndex := 0, map := { coeffs := #[#[1]], bias := #[1] } }]
  , historyExtents := #[3]
  , iterationOrder := .axisZeroFastest, boundaryPolicy := .zeroThenBaseOverlay
  , snapshotPolicy := .immutablePreStep }

def f32ScanPlan : RawEvalPlan :=
  { tensorSigs := #[ { shape := #[], dtype := .f32 }, { shape := #[3], dtype := .f32 }
                   , { shape := #[3], dtype := .f32 } ]
  , inputSlots := #[0, 1], steps := #[.scan f32Scan] }

-- F32-C: admitted.
#guard errOf (checkPlan f32ScanPlan) == none
#guard storageOf (checkPlan f32ScanPlan) == some LeanNCD.StorageKind.float32

/-- Fixture 14's index witness, re-pointed by F32-D and again by F32-C: `f32UnsupportedStepOrder`
    (now accepted) with `f32Scan` appended TWICE, at outer indices 3 and 4. With no capability
    refusal left to fire (F32-C admits `.scan` outright), both scans instead write the same
    destination slot 2, so `checkStepGraph`'s wiring check reports
    a `duplicateDestination` for slot 2 located at node 3 (the later writer) and naming node 1 as the
    first — a genuinely different failure than the old capability verdict, reached only because
    nothing upstream of wiring rejects the step first. -/
def f32StepOrderWithScan : RawEvalPlan :=
  { f32UnsupportedStepOrder with
    steps := f32UnsupportedStepOrder.steps ++ #[.scan f32Scan, .scan f32Scan] }

-- F32-C: no capability refusal remains; the two scans' shared destination is now what fires.
#guard errOf (checkPlan f32StepOrderWithScan)
  == some (Located.mk [.node 3] (.plan (.duplicateDestination 2 1)))

-- Axiswise. `baselineAxiswise`'s own field values (`softmax` over axis 0, shape `#[2]`).
def f32AxiswiseStep : RawAxiswisePlan :=
  { sourceSlot := 0, destinationSlot := 1, shape := #[2], axisPos := 0, fn := .softmax }

def f32AxiswisePlan : RawEvalPlan :=
  { tensorSigs := #[ { shape := #[2], dtype := .f32 }, { shape := #[2], dtype := .f32 } ]
  , inputSlots := #[0], steps := #[.local (.axiswise f32AxiswiseStep)] }

#guard isOk (checkPlan f32AxiswisePlan)
#guard storageOf (checkPlan f32AxiswisePlan) == some LeanNCD.StorageKind.float32

-- Control: the binary64 twin is accepted as `.float64`.
#guard storageOf (checkPlan
  { f32AxiswisePlan with
    tensorSigs := #[ { shape := #[2], dtype := .f64 }, { shape := #[2], dtype := .f64 } ] })
  == some LeanNCD.StorageKind.float64

/-!
## A node lists each destination once

The within-node form of the "duplicate destination" fixture above. No real step lists a slot
twice: an assignment, a scatter, a pointwise and an axiswise step each have one destination, and a
scan's own checker refuses repeated state destinations (`duplicateStateDestSlot`) before the graph
looks. So the node is built by hand and `checkStepGraph` is called directly; the graph reports the
node as both first and second writer.
-/

/-- One node with no context, read or local obligation, writing `dests`. -/
def destsNode (dests : Array TensorSlot) : WiringNode PlanError Unit :=
  { contextCheck := pure (), destinationSlots := dests, sourceCheck := fun _ => pure ()
  , localCheck := pure () }

-- One slot, listed twice by node 0.
#guard errOf (checkStepGraph 1 #[] id #[destsNode #[0, 0]])
  == some (Located.mk [.node 0] (.duplicateDestination 0 0))

-- Legal neighbour: the same node listing two distinct slots of a two-slot table is accepted.
#guard isOk (checkStepGraph 2 #[] id #[destsNode #[0, 1]])

/-!
## One path per failing site, with indices that cannot coincide

A path is `[node n]`, `[node n, term t]` or `[node n, term t, factor f]`. Each fixture below fails
at node 3, term 1 or factor 2 of a four-node graph, so a swapped, dropped or off-by-one segment
differs from the right one. The legal neighbour of every fixture is `gPlan`, which differs from it
in the one field the fixture names.
-/

def gSigs : Array TensorSignature := Array.replicate 5 { shape := #[2], dtype := .f64 }

/-- One single-read term over a two-element iteration domain. -/
def gTerm (reads : Array ReadPlan) : TermPlan :=
  { iterationShape := #[2], contextPos := #[], outputPos := #[0], reductionPos := #[]
  , factors := reads.map .read }

def gAssign (dest : TensorSlot) (terms : Array TermPlan) : AssignPlan :=
  { contextShape := #[], destinationSlot := dest, outputShape := #[2], terms := terms
  , algebra := admittedAlgebra }

/-- Term 0 reads slot 3; term 1 is a three-factor product whose last factor is `f2`. -/
def gLastTerms (f2 : ReadPlan) : Array TermPlan :=
  #[gTerm #[idRead 3], gTerm #[idRead 3, idRead 3, f2]]

/-- The step at index 3: it writes slot 4 from slot 3, produced by the identity chain before it. -/
def gLast : AssignPlan := gAssign 4 (gLastTerms (idRead 3))

def gPlanOf (last : PlanStep) : RawEvalPlan :=
  { tensorSigs := gSigs, inputSlots := #[0]
  , steps := #[.local (.assign (idNode 1 0)), .local (.assign (idNode 2 1))
              , .local (.assign (idNode 3 2)), last] }

def gPlan : RawEvalPlan := gPlanOf (.local (.assign gLast))

#guard isOk (checkPlan gPlan)

def gTerm1 : TermPlan := (gLastTerms (idRead 3))[1]!

/-- `gPlan` with its last step's second term replaced. -/
def gPlanTerm1 (t : TermPlan) : RawEvalPlan :=
  gPlanOf (.local (.assign (gAssign 4 #[gTerm #[idRead 3], t])))

-- node 3, term 1, factor 2: the third factor of the second term reads slot 4, its own destination
#guard errOf (checkPlan (gPlanOf (.local (.assign (gAssign 4 (gLastTerms (idRead 4)))))))
  == some (Located.mk [.node 3, .term 1, .factor 2] (.plan (.forwardRead 4)))

-- the same forward read through a scatter's compute half
#guard errOf (checkPlan (gPlanOf (.local (.scatter
    { compute := gAssign 4 (gLastTerms (idRead 4)), destShape := #[2]
    , outCoeffs := #[#[1]], outBias := #[0] }))))
  == some (Located.mk [.node 3, .term 1, .factor 2] (.plan (.forwardRead 4)))

-- legal neighbour: the scatter reading slot 3
#guard isOk (checkPlan (gPlanOf (.local (.scatter
    { compute := gLast, destShape := #[2], outCoeffs := #[#[1]], outBias := #[0] }))))

-- node 3, term 1, factor 2: a declared source shape that disagrees with the slot's signature
#guard errOf (checkPlan (gPlanOf (.local (.assign
    (gAssign 4 (gLastTerms { idRead 3 with sourceShape := #[7] }))))))
  == some (Located.mk [.node 3, .term 1, .factor 2] (.plan (.sourceShapeMismatch #[7] #[2])))

-- node 3, term 1: the term's positions no longer partition its iteration basis
#guard errOf (checkPlan (gPlanTerm1 { gTerm1 with outputPos := #[] }))
  == some (Located.mk [.node 3, .term 1] (.plan .positionsNotPartition))

-- node 3, term 1: the term's output projection disagrees with the declared output shape
#guard errOf (checkPlan (gPlanTerm1 { gTerm1 with iterationShape := #[5] }))
  == some (Located.mk [.node 3, .term 1] (.plan (.outputProjectionMismatch #[5] #[2])))

-- node 3: the destination is an input slot
#guard errOf (checkPlan (gPlanOf (.local (.assign (idNode 0 3)))))
  == some (Located.mk [.node 3] (.plan (.inputSlotOverwritten 0)))

-- node 3 is the later writer of slot 2, node 1 the first: the path carries the second, the cause the first
#guard errOf (checkPlan (gPlanOf (.local (.assign (idNode 2 3)))))
  == some (Located.mk [.node 3] (.plan (.duplicateDestination 2 1)))

-- node 3: a nonlinear step whose declared shape disagrees with its source slot
#guard errOf (checkPlan (gPlanOf (.local (.pointwise
    { sourceSlot := 3, destinationSlot := 4, shape := #[5], fn := .relu }))))
  == some (Located.mk [.node 3] (.nonlin (.sourceShapeMismatch #[5] #[2])))

-- legal neighbour: the same step with the slot's own shape
#guard isOk (checkPlan (gPlanOf (.local (.pointwise
    { sourceSlot := 3, destinationSlot := 4, shape := #[2], fn := .relu }))))

-- node 3: an outer step with a nonempty context
#guard errOf (checkPlan (gPlanOf (.local (.assign { gLast with contextShape := #[2] }))))
  == some (Located.mk [.node 3] (.plan .topLevelContextNotEmpty))

end LeanNCD.Eval.Plan.GraphCheckTest
