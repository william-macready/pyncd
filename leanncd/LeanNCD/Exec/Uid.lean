namespace LeanNCD

/-- Human-readable, LaTeX-renderable display name for an axis/array. Display-only and out of scope
    (§13) — a thin `String` wrapper kept so `UData.name` typechecks. -/
abbrev DynamicName := String

/-- A unique identity for a symbolic axis. Carries no semantic content — only equality/inequality
    of two UIDs matters. -/
abbrev UID := Nat

/-- A UID paired with its optional display name. -/
structure UData where
  uid  : UID
  name : Option DynamicName := none
  deriving Repr, DecidableEq, Inhabited

/-- Errors that `FreshM` compilation can throw (the §7.4 / §12 validation failures). -/
inductive CompileError
  | shapeMismatch        : String → String → CompileError   -- expected shape, actual shape
  | missingBaseCase      : String → CompileError            -- tensor name missing iterAt stmt
  | causalityViolation   : String → CompileError            -- l+1 on RHS for iteration axis l
  | overlappingScatter   : String → CompileError            -- producer-less since F3-b stage 1 (no code raises it; kept on purpose, see the Eval/Plan AGENTS.md pitfall on producer-less constructors): a constant LHS slot, top-level or in a scan, lowers to a unit-axis scatter
  | linearWeightAmbiguous : String → CompileError           -- linear weight in ≠1 product factors
  | undeclaredName       : String → CompileError            -- name used but not declared
  | rankMismatch         : String → Nat → Nat → CompileError -- tensor name, expected rank, actual rank
  | iterAxisNotNat       : String → CompileError            -- axis used in iterAt/iterNext but kind is ℝ
  | normAxisNotReal      : String → CompileError            -- axis used in freeNorm but kind is ℕ
  | predicateNonlin      : String → CompileError            -- predicate tensor with non-identity nonlin
  | predicateAgg         : String → CompileError            -- predicate tensor with non-sum aggregation
  | predicateNonBoolean  : String → String → CompileError   -- predicate tensor (name) fed by a unary-function or
                                                             -- division factor (rendered, e.g. `exp(E)`): its value is not 0/1
  | tropicalNonlin       : String → CompileError            -- tropical-sort statement (destination not a
                                                             -- predicate, `agg` max/min) with non-identity nonlin
  | scanStateAlgebraMismatch : String → CompileError        -- the statements of one scan state vote conflicting
                                                             -- sorts (non-neutral ones; all-neutral max vs min)
                                                             -- (base and recurrence) carry different sorts
  | sortCastUnsupported  : String → String → CompileError   -- destination, source: a bare read whose source sort
                                                             -- has no legal cast into the statement's sort
                                                             -- (tropical -> bool, max-plus <-> min-plus)
  | cyclicDataflow       : String → CompileError            -- cyclic dataflow (topoSort cycle fallback)
  | inconsistentScanAxes : String → CompileError            -- coupled scan outputs disagree on shared axis order
  | emptyScanOutputs     : String → CompileError            -- scan step with no true outputs (empty base∩recur)
  | scanProjectionUnsupported : String → CompileError       -- per-step stmt inside a scan (one that feeds the
                                                             -- recurrence, or is written under a state's name)
                                                             -- references the iteration axis on its own LHS with
                                                             -- no base case; a statement that does NOT feed the
                                                             -- recurrence is moved after the scan automatically
  | readsPerStepIntermediate : String → String → CompileError  -- statement, intermediate: a statement that does not
                                                             -- feed the recurrence (so it is evaluated after the scan)
                                                             -- reads the per-step intermediate `T` of a scan; `T` is
                                                             -- never published, so the statement could be evaluated
                                                             -- only inside a step, where its other reads are unavailable
  | maskAxisNotOutput : String → String → CompileError      -- statement, axis: a `(where …)` mask mentions an axis that is
                                                             -- not one of the statement's own `.free`/`.freeNorm`
                                                             -- output axes, except the statement's own enclosing-scan
                                                             -- axes in a recurrence body (a contracted axis, an axis it does not
                                                             -- carry, or a BASE statement's pinned scan axis; a step
                                                             -- statement's own scan axis is allowed); the mask has no column for it and it would
                                                             -- read coordinate 0, so it is refused, not misread
                                                             -- (also a statement of ANOTHER scan reading it, from its
                                                             -- step or its base case: `T` belongs to one scan's body)
  | unsupportedRecurMorphism : String → CompileError        -- Wave-A policy: the §12.2 `recurMorphism`
                                                             -- escape hatch has NO semantics anywhere —
                                                             -- `toBrBaseP` discards the supplied
                                                             -- `ThreadedComposed` and emits an empty
                                                             -- `.scanPre` step, and every evaluator entry
                                                             -- rejects it. Accepted-then-discarded was the
                                                             -- worst state, so `compile` now rejects it
                                                             -- outright (audit finding #4)
  | unsupportedNonlinScatter : String → CompileError        -- Spike-3 Stage-0 short-term policy: a scatter
                                                             -- (affine/diagonal LHS) write may only carry the
                                                             -- identity nonlinearity — `evalScatter` never applied
                                                             -- one (silent-erasure bug), and supporting one needs a
                                                             -- semantic decision (activation before
                                                             -- collision-reduction, or after fill/reduce?) that is
                                                             -- out of scope for now; see `checkScatterNonlin`
                                                             -- (Structural.lean) and `splitStmt`'s `.scatter` arm
                                                             -- (Lowering.lean)
  | unsupportedNonlinIterSlot : String → CompileError        -- the third class-6 door: a nonlinear
                                                               -- `.plain (.assign …)`'s LHS carries a
                                                               -- scan iteration slot (`.iterAt`/
                                                               -- `.iterNext`) at the route boundary.
                                                               -- `finalizeScans` always groups such a
                                                               -- statement into a `.scan` node, so
                                                               -- this shape is reachable only from a
                                                               -- hand-built `ScheduledProgram` that
                                                               -- bypasses that grouping — see
                                                               -- `RouteFragments.lean`'s header and
                                                               -- `slotsCarryIterSlot`
  | scanAxisNotIter      : String → CompileError            -- #5b: an axis used as a scan recurrence
                                                             -- (an LHS slot shifted by exactly 1) is not
                                                             -- declared `iter` — `iter l = N` is required;
                                                             -- both `l +1` and `l + 1` mean the same thing
                                                             -- and neither is a plain shifted write anymore
  | scatterInScan        : String → CompileError            -- producerless compatibility constructor:
                                                             -- retained for serialized diagnostics from
                                                             -- the former pre-lowering scan-scatter guard;
                                                             -- scan-scatter capability failures now use
                                                             -- their specific downstream error families
  | duplicateTensorDecl : String → CompileError             -- one tensor-bearing name
                                                             -- (`tensor`/`linear`/`predicate`) is
                                                             -- declared twice. The declaration
                                                             -- environment used to be built by
                                                             -- last-wins insertion, so a second
                                                             -- declaration silently replaced the
                                                             -- first and the two consumers of a
                                                             -- name's declaration (`DeclEnv`
                                                             -- lookup vs. a linear scan over
                                                             -- `decls`) could disagree about its
                                                             -- kind. Names the duplicated tensor
                                                             -- only — no declaration index
  | unsupportedElementType : String → String → CompileError  -- declaration name, SPELLED element
                                                             -- type (`"complex64"`/`"complex128"`).
                                                             -- A complex scalar DOMAIN is spelled
                                                             -- but has no semantics anywhere, and
                                                             -- the categorical branch erases the
                                                             -- element type (sound only for real
                                                             -- precisions), so every complex
                                                             -- declaration — used or not — is
                                                             -- rejected by `buildDeclEnv`
                                                             -- (`DSL/Ast.lean`). Strings, not
                                                             -- `TensorElementType`: this module
                                                             -- cannot import the AST
  -- Additive collection (`desugarMultiWriters`, `DSL/Pipeline/Collect.lean`; wrapped by
  -- `collectDefinitions`, `DSL/Pipeline/ScheduledValidation.lean`): the multi-writer sets the
  -- collector does not admit yet. Each names the destination tensor `T`.
  | multiWriterScatter   : String → CompileError            -- outside bounded B5: predicate
                                                             -- destination, raw constant scatter,
                                                             -- or unlowered scatter-shaped assign
  | multiWriterNeedsDeclaredShape : String → CompileError
  | multiWriterRepeatedBasis : String → CompileError
  | routeUnsupportedMultiWriter : String → CompileError    -- `route` only: a bounded B5 group
                                                             -- (valid for collection and the
                                                             -- native backends, not routable)
  | multiWriterAlgebra   : String → CompileError            -- the writers of a multi-writer `T`
                                                             -- conflict in sort (max vs min, or a non-neutral
                                                             -- sum writer beside a tropical one)
  | multiWriterScan      : String → CompileError            -- `T` is written by two or more nodes
                                                             -- and at least one is a scan node
                                                             -- (plain + scan, or scan + scan)
  | writerShapeMismatch  : String → Nat → Nat → CompileError -- `T`, 1-based writer `k`, 0-based
                                                             -- slot position: writer `k`'s slot is
                                                             -- not a bare free slot on writer 1's
                                                             -- axis UID (or the slot counts differ)
  | reservedNameCollision : String → CompileError           -- a generated private name `T#k` is
                                                             -- already a source name
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Combined error + UID-counter monad (`EStateM ε σ α = σ → Result ε σ α`, Lean core). Mints fresh
    UIDs and validates structure; the executable side of the seam (it computes, proves nothing). -/
abbrev FreshM := EStateM CompileError Nat

/-- Mint a fresh UID (a counter, not random ints — reproducible and testable). -/
def freshUData : FreshM UData := do
  let n ← get
  set (n + 1)
  return ⟨n, none⟩

end LeanNCD
