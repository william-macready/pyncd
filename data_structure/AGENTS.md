# data_structure

## Purpose
Owns: the category-theoretic core of pyncd — `Term`/`UID` identity machinery, the `BroadcastedCategory` (objects = `Array[Datatype, Axis]`, morphisms = `Broadcasted`), the affine `StrideCategory` (reindexing: identity/transpose/diagonal/convolution), concrete NN operators (`Linear`, `SoftMax`, `ReLU`, `Normalize`, ...), and the `TensorLogic`/`TensorDSL` einsum-like DSL that compiles into these same categorical objects.
Does not own: operator overloading (`@`/`*`/`>>`, see `construction_helpers/AGENTS.md`), PyTorch codegen (see `torch_compile/AGENTS.md`), rendering (see `display/AGENTS.md`), or ACSet/CSV serialization (see `acset/AGENTS.md`) — all of those import from here, never the reverse.

## Code Map

### Find It Fast
| Looking for... | Go to |
|---|---|
| `Term`/`UTerm`/`UID`/`Context`/`EqualityClass` base machinery | `Term.py` |
| Numeric literals & symbolic sizes (`FreeNumeric`, `Integer`) | `Numeric.py` |
| `Axis`, `RawAxis`, `StrideMorphism` (affine reindexing) | `StrideCategory.py` |
| `NormAxis` (softmax axis), `NatAxis` (ℕ index) semantic tags | `AxisAnnotations.py` |
| `Datatype`, `Array`, `Weave`, `Broadcasted`, `Operator` | `BroadcastedCategory.py` |
| `Morphism`, `Composed`, `ThreadedComposed`, `ProductOfMorphisms`, `Rearrangement`, `Block` | `ProductCategory.py` |
| Umbrella re-export — **import this, not the leaves** | `Category.py` |
| Concrete NN operators: `Linear`, `Embedding`, `SoftMax`, `MaskedSoftMax`, `Normalize`, `MaskedNormalize`, `ReLU`, `Einops` | `Operators.py` |
| Iverson-bracket predicate trees, affine-index normalization | `TensorExpr.py` |
| `TensorEquation`, `TensorProgram`, topological sort | `TensorLogic.py` |
| `TL` DSL, `Scan`/`Slice`/`Reindex`/`Scatter` compiler entries | `TensorDSL.py` |

### Key Relationships
Import order (leaf → root): `Term.py` → `Numeric.py` → `StrideCategory.py`/`AxisAnnotations.py` → `ProductCategory.py` → `BroadcastedCategory.py` → `Category.py` (umbrella) → `Operators.py` → `TensorExpr.py` → `TensorLogic.py` → `TensorDSL.py`.
`Category.py` lazily re-exports `TensorEquation`/`TensorProgram` via `__getattr__` (PEP 562) instead of an eager import, to break the cycle `TensorLogic → Operators → Category → TensorLogic`.

## Public API

### Key Exports
| Export | Used By | Change Impact |
|---|---|---|
| `Category.py` (`Array`, `Broadcasted`, `Weave`, `StrideCategory`, `Morphism`, `Composed`, ...) | every other top-level package | Highest — renaming a re-exported name breaks the whole codebase |
| `TensorDSL.TL`, `axes`, `relu`, `softmax`, `normalize` | user-facing model-authoring (notebooks, `minimum_working_example_tl*.py`) | High — primary authoring surface |
| `TensorDSL.Scan`/`Slice`/`Reindex`/`Scatter` | `torch_compile/` (runtime lowering), `display/` (`Reindex` rendering) | High — compiler IR consumed directly downstream |
| `TensorExpr` private helpers (`_factor_axes`, `_serialize_iverson`) | `torch_compile/`, `acset/convert.py` | Medium — underscore-prefixed but imported across package boundaries |

### Core Types
- **`Term`/`UTerm`/`UID`** — every term is a frozen dataclass; `UTerm` adds identity via `UID`. Two axes are the *same axis* iff they share a UID — never compare by name.
- **`Axis`/`RawAxis`** — carries a symbolic `_size: Numeric`; `StrideMorphism` maps domain axes to `(axis, coefficient)` pairs (the affine engine).
- **`Array[B: Datatype, A: Axis]`** — object in `BroadcastedCategory`.
- **`Weave[B, A]`** — shape where each slot is a concrete `Axis` or `TILED` (filled at runtime from the shared "degree").
- **`Broadcasted`** — an `Operator` + `input_weaves`/`output_weaves`/`reindexings`.
- **`TensorEquation`** — one einsum-shaped RHS; `bc_signature()` derives the whole `Broadcasted` purely from axis UID identity.

## Contracts
- **UID identity is the only source of truth for "same axis"** — never rely on axis names for equality.
- **`lhs_indices` UIDs = retained axes; any UID only in `rhs` is summed over** — nothing statically prevents an axis appearing nowhere.
- **Softmax and sum-normalization lower over the trailing LHS axis** (the trailing per-step axis for scans). An unmarked LHS is valid; a non-trailing `NormAxis` raises `ValueError` when lowering.
- **`where` predicates use only LHS axes, by UID** — a contracted, unrelated or scan-iteration axis raises `ValueError` during mask alignment. For named equations, the error includes the output tensor's name, including for scan steps and bases. The same rule holds for einsum, sum, scan-sum and declared linear bodies: `_nonlinearity_template` (`TensorLogic.py`) is the one place a nonlinearity becomes a template, and `_compute_mask_alignment` returns `(perm, missing)`, where `missing` lists the LHS positions the predicate does not mention (the mask gets a size-1 dim at each, so the predicate's axes may sit anywhere in the LHS).
- **Stored-tensor axis alignment cannot merge two distinct UIDs used in the same equation.** `TL` and `TensorProgram` both raise `ValueError` for such reads. Same-position reuse is valid; use fresh axes in the consuming equation for a permuted read.
- **`.scatter(reduce='sum')` requires zero fill** — accumulation starts from the fill value, so nonzero fill is rejected at declaration time. Custom fill is allowed without reduction.
- **`Broadcasted.degree()` requires all `reindexings` to share the same domain** (`util.iallequals`); hand-built `Broadcasted`s must maintain this themselves.
- **`FreeNumeric` equality is by `uid._id`, not the `UID` object** (fix `d146fb6`: hashing the full `UID` broke round-trip equality after acset serialization — see `acset/AGENTS.md`). Any new `Numeric` subclass must hash a primitive, never a nested `Term`. `Numeric.__eq__` is exact on leaves (`Integer` by value, `FreeNumeric` by `uid._id`, never equal to each other); only composites (`Addition`/`Multiplication`/`Power`) compare by evaluating `numeric_hash()` modulo the prime `HASH_MODULO`, which is probabilistic, not structural (it is what makes `a*b == b*a` and `a + a == 2*a` hold). Do not use `numeric_hash()` to test a leaf for a unit value: compare with `Integer(0)`/`Integer(1)` (`Power.template` does).
- **`Scan` base case must be at literal index `l=0`**; no `l+1` (next-step) reference is allowed on a recurrence RHS (`_check_no_lnext_on_rhs`).
- **Each scan base takes one input per distinct tensor, in first-read order.** `_build_scan_base` uses `_slot_names` and `ThreadedComposed` to fill each base morphism slot when a tensor is read more than once.
- **Multiplicative Iverson factors in scan bodies cannot reference the iteration axis.** `_strip_iter_axis_from_value` rejects them before lowering the per-step expression.
- **A scan state may be read at most once per recurrence** (`H*H`, `H + H`, `H*A + H*B` raise `NotImplementedError` in `_strip_iter_axis_from_value`): the scan feeds each state to the step once, so a repeated read cannot be wired, and it used to be silently collapsed to one read. Supporting it needs the state passed once per occurrence (`Scan` + `ConstructedScan`). A nonlinearity wrapping a sum (`relu(H + Delta)`) is kept by `_apply_sum_nonlinearity` and takes the sequential path, never the affine fast path. A scan reserves its state proxy names (e.g. `H_state` for `H`): `_check_scan_proxy_names` rejects user tensor reads with these names in both base and step equations.
- **A scan step receives each argument in the slot its body reads it from.** `_slot_names` (`TensorDSL.py`) owns the order of a step body's caller slots: factor order across all terms, one slot per read (a step input read twice fills two slots), no slot for a LINEAR weight (its layer's own parameter) or an Iverson factor. Both scan construction sites record that order as `Scan.step_args` (per step morphism: a state, or one of its step inputs), so a state term may sit anywhere in a sum. `Scan.step_x_l_positions` gives each step input's `l` position as written, or `None` for a loop-invariant input (a weight `W[x, y]` with no `l`), which every step reads whole. `_l_position` owns that position and raises `ValueError` when two reads of one input in a scan body place `l` differently (including one read with `l` and one without). The uncoupled scan's step inputs are the body's distinct non-state tensors; a coupled step's are its own non-state slots in domain order.
- **`_recognize_affine` decomposes only a body with exactly one state-reading term, no LINEAR weight, and free state axes aligned with the step output by position and UID**; otherwise the scan runs sequentially. A body that never reads its state is legal: each step's output is the next state, with no accumulation of the previous one. A LINEAR weight would become a separate parameter in each of the step, A and b modules. `ScanAffine.a_positions`/`b_positions` index the Scan's step inputs, one per caller slot of the A/b module.
- **The recognizer classifies every state position once, from axis UIDs, into `AffineRole`** (`ScanAffine.roles`): SHARED (same axis in state and step output, carried by the coefficient), FREE (same axis, absent from the coefficient: A is broadcast), PAIRED (distinct out/in axes, both in the coefficient: A contracts the in axis), ROW (only the out axis in the coefficient: the in axis is summed on its own). `in_axis_of` lets positions reading one axis share a label (`H[j,j]` takes the diagonal); `_affine_a_dims` is the one owner of A's layout (the recognizer builds A over it, `ScanAffine.a_dims` hands it to `torch_compile`); `a_unit_input` marks an Iverson-only coefficient, whose A module takes one extra rank-0 input fed 1. Two cases still return `None`, so the sequential loop runs them: a state read of the wrong rank (the step refuses it, so the error is identical), and a state term lacking an output axis (`a[j,l]*H[j,l]+b[i,l]`; the step broadcasts it, but no role lays A out over that axis, so it stays O(N) steps). **A is materialised dense** over its own axes, so a Kronecker-style coefficient (`B[i,j]*C[k,m]*H[j,m]`) costs more than its inputs; no guard exists (rank-1 invariant matrices already behave this way).
- **The norm-axis shift pre-pass in `_register_entry` is softmax-only** (`softmax(f + c) = softmax(f)`). A sum term that lacks an output axis (`A[j,x] + C[j]`, `a[j]*X[j] + b[i]`) is broadcast along it, as the Lean evaluator's per-term Einstein scoping does (`ConstructedTensorEquation` expands the einsum result; an axis with no concrete size raises). So `normalize(A[j,x] + C[j])` is `(A + C) / sum(A + C)`, never `A / sum(A)`; do not re-widen the pre-pass to hide that.
- **`TensorLogic.topological_sort` raises `ValueError` on a short result** (cycle), not silently returning a partial order (fix `c379cfe`) — a partial order fails later with a confusing `IndexError` instead. **`TensorDSL._topo_sort_entries` (the `Scan`/coupled-iteration compile path) does NOT have this fix** — on a cycle it silently falls back to the original entry order (`return entries  # cycle (unexpected) — leave as-is`), which can produce wrong compiled output rather than a clean error. Latent gap, not yet covered by `c379cfe`.

## Entry Points
| Task | Start Here |
|------|------------|
| Author a model with the TL DSL | `TensorDSL.py` (`TL`, `axes`, `relu`, `softmax`, `normalize`) |
| Add a new NN operator (e.g. a new nonlinearity) | `Operators.py` — then register it in `torch_compile/AGENTS.md`'s `add_function`/`operation_registry` |
| Add a new `Axis`/`RawAxis` subclass | `AxisAnnotations.py` — then register it in `acset/AGENTS.md`'s UID type registry |
| Understand how `@`/`*`/`>>` are wired onto these types | `construction_helpers/AGENTS.md` (this dir defines the types, that dir defines the operators) |

## Patterns
- **Build a model with TL**: `TL()` → axes via `axes('i j k')`/`real_axis`/`norm_axis` → declare tensors (`tl.W.linear(...)`) → write equations `tl.Y[i,j] = tl.W[i,k]*tl.X[k,j]` → wrap nonlinearities `relu()`/`softmax(..., where=pred)` → `to_morphism()` (multi-equation) or `to_equation()` (single equation only).
- **Recurrences**: `tl.H[x,0] = base`, `tl.H[x,l+1] = recur` — DSL auto-detects base vs. recur shape; `_recognize_affine` tries an associative-scan decomposition (see Contracts for when it declines). Multiple tensors sharing an iteration axis compile as one *coupled* Jacobi-style `Scan`.
- **Masked softmax/normalize**: `where=predicate` built from axis comparisons (monkey-patched onto `RawAxis` in `TensorExpr.py`); repeated-axis predicates are diagonal-collapsed (`_iverson_diagonal`) before alignment.

## Pitfalls
- **`Elementwise.template()` calls `cls()`, not `Elementwise()`** (fixes `d2efcef`, `3523d95`) so `ReLU`/`Dropout` subclasses keep their own operator name through composition — hardcoding `Elementwise()` at a new call site silently relabels every nonlinearity as generic sigma.
- **Scan step position tracking is easy to get backwards** (fixes `2853807`, `c9f09ac`): `Scan.step_x_l_positions` records where the iteration axis `l` appears in each step input (`None` for a loop-invariant one), and the runtime indexes each input at exactly that position (`_at_step` in the loops, `vmap` `in_dims` on the affine path); a wrong position silently reads the wrong axis during unrolling.
- **Repeated-UID axes in one Iverson predicate need diagonal collapse** (fix `d4c28d6`) — skipping `_iverson_diagonal` before alignment silently produces a mask with the wrong rank.
- **`NormAxis`/`NatAxis` intentionally widen to `RawAxis` in `EqualityClass`** (fix `ffee350`) — this looks like it should require exact type match but doesn't; the annotation subclasses are purely semantic tags, treated identically to `RawAxis` by `bc_signature()`.
- **No dedicated `causal_softmax` operator exists** — one was tried and reverted (`e29fdac`). Causal masking is expressed via `softmax(expr, where=predicate)` (`MaskedSoftMax`). Check this history before re-adding one.
- **`ThreadedComposed` routing numbering is load-bearing**: indices `0..n_external-1` are caller inputs, `n_external+i` is step `i`'s output — any manual `ThreadedComposed` construction must match this exact convention or `torch_compile` feeds the wrong tensor into a step.
- **Coupled scans (`n_states > 1`) must be the terminal computation in a TL session** — `ThreadedComposed` feeds *all* of a step's outputs to the next module, so downstream equations consuming only a subset can't be chained correctly (documented limitation in `_finalize_iter_group`).
