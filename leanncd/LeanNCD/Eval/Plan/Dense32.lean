import LeanNCD.Eval.Plan.EvalPlan

/-!
# Native binary32 graph door (f32 slice, Task 3; D7)

This module owns exactly ONE definition: the binary32 name of the graph-level worker,
`runDensePlan32`, an alias of `runDensePlanOf` (`EvalPlan.lean`) over `Float32`. Every other binary32
door lives beside its binary64 sibling and is an alias of the same `…Of` core, so the two precisions
cannot drift in graph step order, input-slot placement, shape/storage checks, guard order, fold order,
out-of-range behavior, or predicate handling, and no second unchecked public execution door exists.

It sits HERE, downstream of `EvalPlan.lean`, for the same import-order reason `runDensePlan` does:
`CheckedEvalPlan` is defined there. `Adapter32.lean` (Task 4) imports this module, which is what
makes it reachable from the top-level `LeanNCD` import without a cycle.
-/

namespace LeanNCD.Eval.Plan

/-- Execute a checked BINARY32 graph over positional native `Float32` inputs: `runDensePlanOf` over
    `Float32`, retaining its graph step order, input-slot placement, destination replacement,
    shape/storage checks, and exact store arity.

    **The storage-kind guard is first, before the arity check and before any input is read.** A
    binary64 checked graph executed here would silently answer a binary64 question in binary32; a
    guard placed after the arity check would instead report `arityMismatch` for a plan whose
    buffers this worker must never touch.

    **Every step kind runs natively, since F32-C.** Each arm calls the step kind's `…Of` core, which
    re-checks its own evidence's storage kind as its first statement. Matched arm by arm rather than
    through a catch-all, so a future admission remains a deliberate edit at its own arm.

    Signature dtypes are not re-examined here, exactly as `runDensePlan` does not re-examine its own:
    `checkPlan` already committed the WHOLE table to `.float32` (through `deriveStorageKind`, or —
    for a bool-only table — through its scan blocks' first real slot), which admits `f32` and
    `bool` signatures and nothing else, and that commitment is what `c.storageKind` records. Only
    the shape and the native buffer length are runtime facts, and both are checked. -/
def runDensePlan32 (c : CheckedEvalPlan) (inputs : Array DenseTensor32) :
    Except PositionalInputError (Array DenseTensor32) :=
  runDensePlanOf c inputs

end LeanNCD.Eval.Plan
