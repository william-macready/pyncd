"""Ordered affine reference runtime of the JAX backend.

It owns execution only. It interprets the static plan data that `EvalPlanCodegen.lean` lowers from a checked
LeanNCD plan and computes no affine address of its own: every safe index, validity mask, Iverson or axiswise
include table and scatter placement table is in the record.

* **Entry points.** `run_named` (a prepared plan, inputs by source name), `run_plan_positional` (positional
  inputs) and `run_assign` (one assignment node against a positional store).
* **Precision.** The caller picks `dtype`: `jnp.float64` (the default, which needs x64) or `jnp.float32`
  (which does not). Every floating tensor, constant and accumulator of a run is in it.
* **Order.** Nodes run in record order. Within a node, factor products, reductions, term sums, row sums and
  the ordered scatter are sequential left folds (`fori_loop`) in the Dense worker's order, not XLA tree
  reductions.
* **Derivatives.** Results are differentiable in the floating inputs.

Input grammar: the records of `PlanRec.lean`. The scan record's contract is also spelled out on
`lowerScanNode` in `EvalPlanCodegen.lean`.

Refusals (`ValueError` unless said otherwise):

* a `dtype` or a plan `storage` other than those two; a tensor not in `dtype`, or a plan whose `storage` is
  the other one (`TypeError`); `jnp.float64` without x64 (`RuntimeError`);
* a plan without input signatures or with inconsistent input bindings, or inputs that do not match them by
  count, shape or name;
* an unknown node kind, algebra, semantics marker, factor tag, unary or nonlinearity name, or `scatter_mode`.
  Two names are checked only where they are applied: a unary name not in a term with a zero output or
  reduction extent, on a tropical read of an empty source or in a zero-step scan's step block, and an axiswise
  name not on an empty source outside a scan step block;
* factor metadata that does not fit the node's algebra, an include, scatter or scan-step table of the wrong
  size, a gather or placement index out of range, a shape or axis that contradicts its tensor, and malformed
  scan metadata (extents, initial values, captures, writes, step positions);
* a slot written twice, a materialized output never written, `context_pos` on an assignment or scatter node
  outside a scan step block, a node other than an assignment given to `run_assign`, and
  `scatter_mode="fast"` on a non-real scatter node that runs;
* a key that the record holding it does not have (`_KEYS`): plan, block, node, term, factor, capture or
  write. A scan step block is held to this even when it has no step to run.

These checks do not validate a whole record: its meaning rests on the Lean checker, and unary domains
(`log`, `sqrt`, reciprocal) are unchecked. A missing input name, and most missing record keys, surface as
`KeyError`.
"""

from __future__ import annotations

import math
from typing import Any, NamedTuple

import jax
import jax.numpy as jnp
import numpy as np

# The verifiers in this directory use these private names, a supported test surface: `_algebra`,
# `_check_factors`, `_exec_node`, `_run_block` (called and patched), `_run_scan_node`, `_ordered_min`,
# `_ordered_max`, `_ordered_add`, `_NONLIN_FNS` and `_nonlin_const`. Change one only together with its callers.

def require_x64() -> None:
    """Fail loud if JAX x64 is not enabled before reference execution. No float64 value is created at import,
    so a caller may enable x64 after importing this module; float32 needs no x64."""
    if not jax.config.read("jax_enable_x64"):
        raise RuntimeError(
            "jax_enable_x64 must be enabled before running the affine reference runtime; "
            "the reference64 mode requires exact float64 arithmetic."
        )


_STORAGE_DTYPES = {"float64": jnp.float64, "float32": jnp.float32}
_DTYPES = tuple(_STORAGE_DTYPES.values())
SCATTER_MODES = ("ordered", "fast")

# The keys of each record, keyed by the name error messages give it: the grammar `PlanRec.lean` owns.
# Any other key is refused, so a feature Lean emits and this runtime lacks cannot pass as a no-op.
_ASSIGN_KEYS = frozenset({"kind", "dest", "output_shape", "terms", "algebra", "semantics", "context_pos"})
_BLOCK_KEYS = frozenset({"num_slots", "input_slots", "nodes"})
_KEYS = {
    "plan": _BLOCK_KEYS | {"storage", "input_shapes", "required_inputs", "materialized"},
    "block": _BLOCK_KEYS,  # a scan's base or step block
    "assign node": _ASSIGN_KEYS,
    "scatter node": _ASSIGN_KEYS | {"dest_shape", "dest_flat_index"},
    "pointwise node": frozenset({"kind", "source", "dest", "shape", "fn"}),
    "axiswise node": frozenset({"kind", "source", "dest", "shape", "axis_pos", "fn", "include",
                                "mask_context_rank"}),
    "scan node": frozenset({"kind", "dests", "state_shapes", "state_init", "semantics", "step_count",
                            "step_extents", "base", "base_captures", "base_writes", "step", "step_captures",
                            "step_writes"}),
    "term": frozenset({"iteration_shape", "output_pos", "reduction_pos", "factors"}),
    "read factor": frozenset({"source_slot", "safe_index", "mask", "unary", "tag", "bool_to_tropical",
                              "real_to_bool"}),
    "iverson factor": frozenset({"tag", "include"}),
    "external capture": frozenset({"input_slot", "external"}),
    "state capture": frozenset({"input_slot", "state"}),
    "write": frozenset({"output_slot", "state", "index"}),
}


def _known_keys(record: dict[str, Any], what: str) -> None:
    """Refuse a key the `what` record does not have. A check that names one key's fault more precisely (a
    cast key, `include` on a read, a step-mask marker) runs before this."""
    unknown = record.keys() - _KEYS[what]
    if unknown:
        raise ValueError(f"{what} record has unknown keys {sorted(unknown)}")


def _kind(node: dict[str, Any]) -> Any:
    return node.get("kind", "assign")  # an assignment record carries no "kind"


def _known_node_keys(node: dict[str, Any]) -> None:
    what = f"{_kind(node)} node"
    if what in _KEYS:  # an unknown kind is its dispatcher's refusal
        _known_keys(node, what)


def _is_iverson(factor: dict[str, Any]) -> bool:
    return factor.get("tag") == "iverson"  # a read carries `tag: "read"` or no tag


def _require_scatter_mode(scatter_mode: Any) -> None:
    if scatter_mode not in SCATTER_MODES:
        raise ValueError(f"unsupported scatter_mode {scatter_mode!r}; expected one of {SCATTER_MODES}")


def _require_dtype(dtype: Any, tensors: Any) -> None:
    """Fail loud on an unsupported precision or on any tensor not already in it — never cast."""
    if dtype not in _DTYPES:
        raise ValueError(f"unsupported reference dtype {dtype!r}; expected one of {_DTYPES}")
    if dtype == jnp.float64:
        require_x64()
    for t in tensors:
        if t is not None and t.dtype != dtype:
            raise TypeError(f"reference dtype is {jnp.dtype(dtype)}, but a tensor has {t.dtype}")


def _require_signature(plan: dict[str, Any], dtype: Any, bound: Any) -> None:
    """Assert the record's checked input signatures: `dtype` is the plan's `storage`, and each bound
    `(slot, label, tensor)` has the shape the plan was checked for at that input slot. The record is a
    specialization: its flat index tables are valid only for those shapes, so a tensor of any other shape
    is refused, never reinterpreted (the shapes are static, so this also holds under `jax.jit`). A record
    without either key is refused, not guessed at. `input_slots` must not repeat
    a slot (a second input would overwrite the first): the one owner of that check, for both entry points."""
    for key in ("storage", "input_shapes"):
        if key not in plan:
            raise ValueError(f"plan record has no {key!r}: it predates input signatures and must be regenerated")
    storage = plan["storage"]
    if storage not in _STORAGE_DTYPES:
        raise ValueError(f"unknown plan storage {storage!r}; expected one of {tuple(_STORAGE_DTYPES)}")
    if _STORAGE_DTYPES[storage] != dtype:
        raise TypeError(f"plan storage is {storage}, but dtype is {jnp.dtype(dtype)}")
    if len(plan["input_slots"]) != len(plan["input_shapes"]):
        raise ValueError(f"plan has {len(plan['input_slots'])} input slots but "
                         f"{len(plan['input_shapes'])} input shapes")
    slots = list(plan["input_slots"])
    if len(set(slots)) != len(slots):
        raise ValueError(f"input_slots {slots} repeat a slot")
    shapes = dict(zip(plan["input_slots"], plan["input_shapes"]))
    for slot, label, tensor in bound:
        want = tuple(shapes[slot])
        if tuple(tensor.shape) != want:
            raise ValueError(f"input {label} expected shape {want}, got {tuple(tensor.shape)}")


def _require_named_inputs(plan: dict[str, Any], inputs_by_name: dict[str, Any]) -> None:
    """The named entry's binding hygiene: `required_inputs` binds each of `input_slots` exactly once (no
    unbound one, no binding to a non-input slot; a repeated input slot is `_require_signature`'s), no input
    name is repeated, and the supplied names are
    exactly the required names, so no tensor is dropped. A missing name is the caller's `KeyError`."""
    slots = list(plan["input_slots"])
    bound = sorted(slot for _, slot in plan["required_inputs"])
    if bound != sorted(slots):
        raise ValueError(f"required_inputs bind slots {bound} but input_slots are {slots}")
    names = [name for name, _ in plan["required_inputs"]]
    repeated = [name for i, name in enumerate(names) if name in names[:i]]
    if repeated:
        raise ValueError(f"required_inputs repeat the input name {repeated[0]!r}")
    required = set(names)
    extra = sorted(set(inputs_by_name) - required)
    if extra:
        raise ValueError(f"unexpected input names {extra}; plan takes {sorted(required)}")


def _index_dtype() -> Any:
    # Safe indices are exact small integers; int64 under x64 (unchanged binary64 path), int32
    # otherwise, so a float32 caller never needs x64 just to gather.
    return jnp.int64 if jax.config.read("jax_enable_x64") else jnp.int32


def _prod(xs: list[int]) -> int:
    return math.prod(xs) if xs else 1


def _apply_unary(op: str, x: jax.Array, dtype: Any) -> jax.Array:
    """An inline unary read's function (`LeanNCD.UnaryOp`), applied to the gathered value (0 at an absent
    read of a real or Boolean node).

    Domain violations (log of v <= 0, sqrt of v < 0, recip of 0) are an UNCHECKED precondition here:
    Lean rejects them with a typed error, this runtime does not check and promises no NaN/inf, so it
    agrees with Lean only where Lean returns ok. Transcendentals match Dense within tolerance, not
    bit for bit (libm vs XLA); `recip` is `1.0 / x` in the carrier dtype.
    """
    if op == "log":
        return jnp.log(x)
    if op == "sqrt":
        return jnp.sqrt(x)
    if op == "exp":
        return jnp.exp(x)
    if op == "sin":
        return jnp.sin(x)
    if op == "cos":
        return jnp.cos(x)
    if op == "recip":
        return dtype(1.0) / x
    raise ValueError(f"unknown unary op {op!r}")


def _ordered_max(a, b):
    return jnp.where(jnp.isnan(a), a, jnp.where(jnp.isnan(b), b, jnp.where(a <= b, b, a)))


def _ordered_min(a, b):
    # Lean's `minNaN`: the first NaN wins, and a tie keeps the FIRST operand (min(+0,-0) = +0).
    # `jnp.minimum` is not safe: it does not follow the Lean tie and NaN order.
    return jnp.where(jnp.isnan(a), a, jnp.where(jnp.isnan(b), b, jnp.where(a <= b, a, b)))


@jax.custom_jvp
def _ordered_add(a, b):
    # XLA may erase a literal +0 seed. Preserve IEEE zeros without erasing its derivative.
    zero = jnp.zeros_like(a + b)
    zeros = jnp.where(jnp.signbit(a) & jnp.signbit(b), -zero, zero)
    return jnp.where((a == 0) & (b == 0), zeros, a + b)


@_ordered_add.defjvp
def _ordered_add_jvp(primals, tangents):
    a, b = primals
    da, db = tangents
    return _ordered_add(a, b), da + db


# Tropical algebras by tag: (required semantics, reduce op, reduce identity, name in error messages).
# Every tropical algebra shares factor op `_ordered_add` seeded `0`; only the reduction side varies.
_TROPICAL = {"max_plus": ("ordered_max_plus_v1", _ordered_max, -math.inf, "max-plus"),
             "min_plus": ("ordered_min_plus_v1", _ordered_min, math.inf, "min-plus")}
# Scan `state_init` marker -> initial value of every state element it names.
_STATE_INIT = {"zero": 0, "neg_inf": -math.inf, "pos_inf": math.inf}


def _row(table, key):
    """The row of the first table key equal to `key`, else `None`. Matching is by `==`, never by hashing: a
    0-d numpy string `np.array("max_plus")` equals the tag, and an unhashable unknown tag or marker still
    reaches the ValueError."""
    return next((row for k, row in table.items() if bool(key == k)), None)


class _Algebra(NamedTuple):
    """One algebra's fold. `reads` is its rule for reads, `"none"`, `"tropical"` or `"boolean"`: which cast
    keys a read carries (`_check_factors`), and whether an absent inline-unary read is `f(0)`, as for every
    rule but `"tropical"` (`_absent_is_f0`). A new rule is decided in both places."""
    name: str  # as error messages give it
    reads: str
    factor_op: Any
    factor_id: Any
    reduce_op: Any
    reduce_id: Any


def _algebra(node, dtype):
    """The node's `_Algebra`. An empty factor array yields `factor_id`; an empty term array, a zero reduction
    extent and an unwritten scatter cell yield `reduce_id`.

    * `"real"`, or no `"algebra"` key (no `"semantics"` either): `multiply` from 1, `add` from 0.
    * `"max_plus"` / `"min_plus"` (`_TROPICAL`): `_ordered_add` from 0, then `_ordered_max` from -inf /
      `_ordered_min` from +inf.
    * `"boolean"`, over the real carrier: `_ordered_min` from 1, `_ordered_max` from 0. Values are not
      normalised to {0, 1}, as in Lean: 0.5 propagates, 2.0 clamps, NaN spreads.
    """
    tag = node.get("algebra", "real")
    if tag == "real":
        if "semantics" in node:
            raise ValueError("real nodes use the legacy metadata-free format")
        return _Algebra("real", "none", jnp.multiply, dtype(1), jnp.add, dtype(0))
    row = _row(_TROPICAL, tag)
    if row is not None:
        semantics, reduce_op, reduce_id, name = row
        if node.get("semantics") != semantics:
            raise ValueError(f"{name} requires {semantics} semantics")
        return _Algebra(name, "tropical", _ordered_add, dtype(0), reduce_op, dtype(reduce_id))
    if tag == "boolean":
        if node.get("semantics") != "ordered_boolean_v1":
            raise ValueError("boolean requires ordered_boolean_v1 semantics")
        return _Algebra("boolean", "boolean", _ordered_min, dtype(1), _ordered_max, dtype(0))
    raise ValueError(f"unknown algebra {tag!r}")


def _is_true(x, dtype):
    """Lean's truth test (`Carrier.isTrue`, "not equal to zero"): any bit below the sign bit is set, so NaN
    and a subnormal are true and both zeros false. Read from the bits because XLA compares a subnormal
    equal to zero."""
    bits = jnp.int64 if dtype == jnp.float64 else jnp.int32
    return (jax.lax.bitcast_convert_type(x, bits) << 1) != 0


def _check_factors(terms, algebra, store=None):
    """Factor metadata for `algebra`; with `store`, also each read's `safe_index` range over its source:
    every entry, masked or not, lies inside a nonempty source. An empty source is never gathered.

    A real node's reads carry no cast key. A tropical node's are `tag: "read"` with a boolean
    `bool_to_tropical` (false with a unary) and `real_to_bool: False`. A Boolean node's are `tag: "read"` with
    a boolean `real_to_bool` (false with a unary) and no `bool_to_tropical`. A `tag: "iverson"` factor,
    admitted under every algebra, is a 0/1 `include` table over the term's full iteration shape."""
    boolean = algebra.reads == "boolean"
    tropical = algebra.reads == "tropical"
    for term in terms:
        for f in term["factors"]:
            tag = f.get("tag", "read")
            if tag not in ("read", "iverson"):
                raise ValueError(f"unknown factor tag {f['tag']!r}")
            if tag == "iverson":
                include = f.get("include")
                if (not isinstance(include, list) or len(include) != _prod(list(term["iteration_shape"]))
                        or any(type(e) is not int or e not in (0, 1) for e in include)):
                    raise ValueError("iverson include must be one 0/1 entry per iteration coordinate")
                _known_keys(f, "iverson factor")
                continue
            if "include" in f:
                raise ValueError("include is only valid on an iverson factor")
            if tropical:
                if f.get("tag") != "read" or type(f.get("bool_to_tropical")) is not bool:
                    raise ValueError(f"{algebra.name} read requires explicit cast metadata")
                if f.get("real_to_bool") is not False:
                    raise ValueError("real_to_bool is not supported")
                if f["bool_to_tropical"] and "unary" in f:  # the unary would win and the cast be dropped
                    raise ValueError("a tropical read with a unary cannot be cast: bool_to_tropical must be false")
            elif boolean:
                cast = f.get("real_to_bool")
                if f.get("tag") != "read" or type(cast) is not bool or (cast and "unary" in f) or "bool_to_tropical" in f:
                    raise ValueError("boolean read requires explicit tag read, a boolean real_to_bool "
                                     "(false with a unary), no bool_to_tropical")
            elif algebra.reads != "none":
                raise ValueError(f"unknown read rule {algebra.reads!r}")
            elif any(k in f for k in ("bool_to_tropical", "real_to_bool")):
                raise ValueError("real read cast metadata is not supported")
            _known_keys(f, "read factor")
            if store is not None:
                size = store[f["source_slot"]].size
                if size:
                    _check_index(f["safe_index"], size, "gather table")
        _known_keys(term, "term")


def _absent_is_f0(f: dict[str, Any], tropical: bool) -> bool:
    """Whether read `f`'s absent points are the value `f(0)` rather than discarded: an inline-unary read of a
    real or Boolean node."""
    return "unary" in f and not tropical


def _run_term(
    term: dict[str, Any], store: list[jax.Array], dtype: Any, slicer: Any, shift: int,
    algebra: Any, include: Any,
) -> jax.Array:
    """One term over its iteration box. `slicer`/`shift` serve a scan step block only: `shift = n` drops
    the leading step axes (never output or reduction axes) from the shape and the position lists, and
    `slicer(factor)` returns that factor's `(safe_index, mask)` for the current step, already sliced to
    the local box. Without them (`slicer is None`, `shift = 0`) the tables are the record's own lists.
    `include` (a masked axiswise step's table for the current step, over the output box) guards the term as an
    Iverson factor does: it is false at every point of an excluded output cell.

    At an iteration point where any Iverson factor is false or any read is absent, the factor product is
    `reduce_id` whatever the other reads hold (inf, NaN); every read is still gathered. A read is absent
    where its `mask` is false, except that an inline-unary read of a real or Boolean node is `f(0)` there and
    discards nothing. `guard` is the one place that decides this; it is the rule of Dense's `termProduct`,
    held by the real-JAX differential. Such a point also puts no NaN in the backward pass: each read's
    factor is `factor_id` there and no inline unary is differentiated at a read value (its input is 1, or
    a padding constant whose gradient the mask drops), so no zero cotangent meets an infinity.

    A read gathers only through its `safe_index`, never relying on JAX's own out-of-bounds gather, which may
    clamp. Iverson predicates are decided in Lean: the runtime sees only their tables."""
    iter_shape = tuple(term["iteration_shape"][shift:])
    output_pos = [p - shift for p in term["output_pos"]]
    reduction_pos = [p - shift for p in term["reduction_pos"]]
    if min(output_pos + reduction_pos, default=0) < 0:
        raise ValueError(f"term uses one of the first {shift} step positions as an output or reduction axis")
    factors = term["factors"]
    factor_op, factor_id = algebra.factor_op, algebra.factor_id
    reduce_op, reduce_id = algebra.reduce_op, algebra.reduce_id
    tropical = algebra.reads == "tropical"

    out_extents = [iter_shape[p] for p in output_pos]
    red_extents = [iter_shape[p] for p in reduction_pos]
    output_size = _prod(out_extents)
    reduction_size = _prod(red_extents)

    # A zero output extent yields empty storage; a zero reduction extent yields `reduce_id` at every
    # output coordinate (the reduction fold never runs). Both return a `reduce_id`-filled array of the
    # output shape, without any size-0 gather or index, matching Dense's `runDenseAssign`.
    if output_size == 0 or reduction_size == 0:
        return jnp.full(tuple(out_extents), reduce_id, dtype=dtype)

    # --- the guard: every Iverson factor and every absent read, conjoined before any read is gathered ---
    guard = None  # flat over the iteration box; None for a term that discards no point
    if include is not None:  # its axes are the output axes in `output_pos` order; the reduction axes broadcast
        axes = sorted(range(len(output_pos)), key=output_pos.__getitem__)
        spread = [n if p in output_pos else 1 for p, n in enumerate(iter_shape)]
        guard = jnp.ravel(jnp.broadcast_to(jnp.reshape(jnp.transpose(include, axes), spread), iter_shape))
    for f in factors:
        if _is_iverson(f):
            table = "include"  # a static 0/1 table decided in Lean (no predicate here)
        elif all(f["mask"]) or _absent_is_f0(f, tropical):
            continue  # in range everywhere, or f(0) where it is not
        else:
            table = "mask"
        live = jnp.asarray(f[table], dtype=bool) if slicer is None else slicer(f)[1]
        guard = live if guard is None else guard & live

    # --- gather one full iteration-space tensor per read ----------------------------------------
    factor_tensors: list[jax.Array] = []
    for f in factors:
        if _is_iverson(f):
            continue
        source = store[f["source_slot"]]
        src_flat = jnp.reshape(source, (-1,))
        if int(src_flat.shape[0]) == 0:
            # Empty source storage: no index access. The guard is false at every point, except under a
            # real or Boolean unary read, which is f(0) everywhere.
            value = jnp.zeros(iter_shape, dtype=dtype)
            if _absent_is_f0(f, tropical):
                value = _apply_unary(f["unary"], value, dtype)
            factor_tensors.append(value)
            continue
        if slicer is None:
            safe = jnp.asarray(f["safe_index"], dtype=_index_dtype())
            mask = jnp.asarray(f["mask"], dtype=bool)
        else:
            safe, mask = slicer(f)
        value = src_flat[safe]  # an absent read's placeholder cell: discarded by the guard or by a unary's 0
        if "unary" in f:
            if guard is not None:
                value = jnp.where(guard, value, dtype(1))  # 1: finite derivative for every unary
            if _absent_is_f0(f, tropical):
                value = jnp.where(mask, value, dtype(0))
            value = _apply_unary(f["unary"], value, dtype)
        elif f.get("bool_to_tropical", False) or f.get("real_to_bool", False):
            # the two sort casts: a true value becomes the factor identity, a false one the reduction identity
            value = jnp.where(_is_true(value, dtype), factor_id, reduce_id)
        factor_tensors.append(jnp.reshape(value, iter_shape))

    keep = None if guard is None else jnp.reshape(guard, iter_shape)
    if keep is not None:
        factor_tensors = [jnp.where(keep, t, factor_id) for t in factor_tensors]

    # --- fold the factor product from `factor_id` in factor-array order (empty ⇒ `factor_id`) ---
    factor_ids = jnp.full(iter_shape, factor_id, dtype=dtype)
    if not factor_tensors:
        product = factor_ids
    else:
        stacked = jnp.stack(factor_tensors, axis=0)

        def factor_body(k, acc):
            return factor_op(acc, stacked[k])

        product = jax.lax.fori_loop(0, len(factor_tensors), factor_body, factor_ids)
    if keep is not None:
        product = jnp.where(keep, product, reduce_id)

    # --- transpose into outputPos ++ reductionPos, reshape to (outputSize, reductionSize) -------
    perm = output_pos + reduction_pos
    transposed = jnp.transpose(product, perm) if perm else product
    mat = jnp.reshape(transposed, (output_size, reduction_size))

    # --- per-row sequential reduction fold from `reduce_id` in reduction-coordinate order -------
    def reduce_row(row):
        def red_body(k, acc):
            return reduce_op(acc, row[k])

        return jax.lax.fori_loop(0, reduction_size, red_body, reduce_id)

    reduced = jax.vmap(reduce_row)(mat)
    return jnp.reshape(reduced, tuple(out_extents))


def _run_node(
    node: dict[str, Any], store: list[jax.Array], dtype: Any, slicer: Any = None, shift: int = 0,
    include: Any = None,
) -> jax.Array:
    output_shape = tuple(node["output_shape"])
    terms = node["terms"]
    algebra = _algebra(node, dtype)
    reduce_op, reduce_id = algebra.reduce_op, algebra.reduce_id
    _check_factors(terms, algebra, store)
    if not terms:
        # An empty term array yields the reduction identity everywhere.
        return jnp.full(output_shape, reduce_id, dtype=dtype)

    term_results = [_run_term(t, store, dtype, slicer, shift, algebra, include) for t in terms]
    stacked = jnp.stack(term_results, axis=0)

    def term_body(k, acc):
        return reduce_op(acc, stacked[k])

    reduce_ids = jnp.full(output_shape, reduce_id, dtype=dtype)
    return jax.lax.fori_loop(0, len(terms), term_body, reduce_ids)


def _run_compute(
    node: dict[str, Any], store: list[jax.Array], dtype: Any, slicer: Any = None, include: Any = None
) -> jax.Array:
    """An assignment, or a scatter's compute half. With `context_pos` (a scan STEP block node) its
    tables are stacked step-major with the n step axes at positions 0..n-1, and row r is taken by `slicer`.
    `include` guards every term (see `_run_term`): an excluded output cell is the reduction identity."""
    if "context_pos" in node:
        if slicer is None:
            raise ValueError(f"context_pos {node['context_pos']!r} marks a scan step node: there is no step slicer "
                             "outside a scan step block")
        return _run_node(node, store, dtype, slicer, _step_axes(node), include)
    return _run_node(node, store, dtype, include=include)


def _step_axes(node: dict[str, Any]) -> int:
    """The number n of scan step axes of a step block node: its `context_pos` must be exactly [0, .., n-1]
    (the step axes lead the iteration basis, in `stepExtents` order), n >= 1."""
    # The checker rejects zero-axis scans with noAdvancingAxes.
    pos = node.get("context_pos")
    if (not isinstance(pos, list) or not pos or any(type(i) is not int for i in pos)
            or pos != list(range(len(pos)))):
        raise ValueError(f"a scan step node's context_pos must be range(n) with n >= 1, got {pos!r}")
    return len(pos)


def _run_scatter_node(
    node: dict[str, Any], store: list[jax.Array], dtype: Any, scatter_mode: str = "ordered", slicer: Any = None
) -> jax.Array:
    """One scatter node: source-shaped compute half, then the ordered (default) or fast placement fold.

    The collision op and the unwritten-cell seed are the node algebra's `reduce_op`/`reduce_id` (the same
    pair `_run_node` folds with): real sums from 0, max-plus / min-plus fold from -inf / +inf, a Boolean
    destination ORs (`_ordered_max`) from 0, so a collision of two true writes stays 1. Ordered mode absorbs
    the source values one at a time in `dest_flat_index` order (one entry per source coordinate, `allCoords`
    order), the left fold `runDenseScatter`/`runDenseScatter32` perform.

    Fast mode replaces only that fold with one `.at[].add` over the same table. It is real-only: a tropical or
    Boolean scatter raises under it. It matches ordered mode bit for bit when no two source coordinates share a
    cell or every partial sum is exact, and otherwise only within rounding, XLA's accumulation order being
    unspecified. Placement indices are range-checked under either fold.

    In a scan step block (a scratch scatter, `context_pos` present) the compute half reads row r through
    `slicer`; the placement table is context-free and the destination is rebuilt from `reduce_id` on every
    step."""
    algebra = node.get("algebra", "real")
    if scatter_mode == "fast" and algebra != "real":
        raise ValueError(f"scatter_mode='fast' is real-only; {algebra} scatter needs scatter_mode='ordered'")
    chosen = _algebra(node, dtype)  # `algebra` stays the tag, as the messages above print it
    reduce_op, reduce_id = chosen.reduce_op, chosen.reduce_id
    source = jnp.reshape(_run_compute(node, store, dtype, slicer), (-1,))
    dest_shape = tuple(node["dest_shape"])
    idx = node["dest_flat_index"]
    if int(source.shape[0]) != len(idx):
        raise ValueError(f"scatter table has {len(idx)} entries for {int(source.shape[0])} sources")
    _check_index(idx, _prod(list(dest_shape)), "scatter table")
    dest = jnp.full((_prod(list(dest_shape)),), reduce_id, dtype=dtype)  # unwritten cells hold reduceId
    if not idx:
        return jnp.reshape(dest, dest_shape)  # empty source box: nothing is written
    idx_arr = jnp.asarray(idx, dtype=_index_dtype())
    if scatter_mode == "fast":
        # The static table is range-checked above, so "promise_in_bounds" is a fact, not a hope; JAX's
        # default would silently DROP an out-of-range update.
        out = dest.at[idx_arr].add(source, mode="promise_in_bounds")
        return jnp.reshape(out, dest_shape)

    def body(k, acc):
        c = idx_arr[k]
        return acc.at[c].set(reduce_op(acc[c], source[k]))

    return jnp.reshape(jax.lax.fori_loop(0, len(idx), body, dest), dest_shape)


# --- Pointwise / axiswise nonlinearities (tolerance-compared, not bit-exact) -----------------------
#
# Each formula mirrors `LeanNCD.Eval.Nonlin` (`pointwiseWith`, `softmaxRowWith`, `normalizeRowWith`,
# `l2normalizeRowWith`) operation for operation and association for association. Row sums and the
# softmax row maximum are sequential left folds (`fori_loop` over the row axis, vectorised across
# rows), so the only expected difference from the Lean worker is the libm-vs-XLA implementation of
# `exp`/`tanh`/`pow`/`sqrt`. Lean's `max a b` is `if a <= b then b else a`, so relu is
# `where(0 <= x, x, 0)`, never `jnp.maximum`. Row reductions see only the unmasked entries (the include
# table is decided in Lean), and an all-masked, zero-sum or all-zero row is exactly zero.

# binary32 constants are the exact bit patterns of `float32NonlinOps` (not a rounded Python literal).
_F32_CONST_BITS = {"gelu_scale": 0x3F4C422A, "gelu_cubic": 0x3D372713, "leak_slope": 0x3C23D70A}
_F64_CONST = {"gelu_scale": 0.7978845608028654, "gelu_cubic": 0.044715, "leak_slope": 0.01}


def _nonlin_const(name: str, dtype: Any) -> jax.Array:
    if dtype == jnp.float32:
        return jnp.asarray(np.array([_F32_CONST_BITS[name]], dtype=np.uint32).view(np.float32)[0])
    if dtype == jnp.float64:
        return jnp.asarray(_F64_CONST[name], dtype=dtype)
    raise ValueError(f"no {name} constant for dtype {jnp.dtype(dtype)}")


_NONLIN_FNS = {
    "pointwise": ("relu", "sigmoid", "tanh", "gelu", "leakyrelu"),
    "axiswise": ("softmax", "normalize", "l2normalize"),
}


def _check_fn(kind: str, fn: str) -> None:
    if fn not in _NONLIN_FNS[kind]:
        raise ValueError(f"unsupported {kind} fn {fn!r}")


def _pointwise(fn: str, x: jax.Array, dtype: Any) -> jax.Array:
    _check_fn("pointwise", fn)
    zero = jnp.zeros((), dtype)
    one = jnp.ones((), dtype)
    if fn == "relu":
        return jnp.where(zero <= x, x, zero)
    if fn == "sigmoid":
        return one / (one + jnp.exp(-x))
    if fn == "tanh":
        return jnp.tanh(x)
    if fn == "gelu":
        half, three = jnp.asarray(0.5, dtype), jnp.asarray(3.0, dtype)
        cube = jnp.power(x, three)  # float exponent: `powf`/`pow`, not the integer-power x*x*x
        inner = _nonlin_const("gelu_scale", dtype) * (x + _nonlin_const("gelu_cubic", dtype) * cube)
        return (half * x) * (one + jnp.tanh(inner))
    if fn == "leakyrelu":
        return jnp.where(zero <= x, x, _nonlin_const("leak_slope", dtype) * x)
    raise ValueError(f"no pointwise formula for fn {fn!r}")


def _run_pointwise_node(node: dict[str, Any], store: list[jax.Array], dtype: Any) -> jax.Array:
    x = store[node["source"]]
    if tuple(x.shape) != tuple(node["shape"]):
        raise ValueError(f"pointwise source has shape {tuple(x.shape)}, record says {tuple(node['shape'])}")
    return _pointwise(node["fn"], x, dtype)


def _row_fold(n: int, init: jax.Array, step: Any) -> jax.Array:
    """Sequential left fold over the last axis' `n` entries, vectorised across the other axes."""
    return jax.lax.fori_loop(0, n, step, init)


def _axiswise(fn: str, xm: jax.Array, inc: jax.Array, dtype: Any) -> jax.Array:
    """Rows are the last axis of `xm`; `inc` is the static include table (bool, same shape)."""
    _check_fn("axiswise", fn)
    n = xm.shape[-1]
    zero = jnp.zeros((), dtype)
    one = jnp.ones((), dtype)
    row0 = jnp.zeros(xm.shape[:-1], dtype)
    if fn == "softmax":
        def max_step(i, carry):
            m, seen = carry
            xi, ii = xm[..., i], inc[..., i]
            folded = jnp.where(seen, jnp.where(m <= xi, xi, m), xi)  # Lean max a b = if a <= b then b else a
            return jnp.where(ii, folded, m), seen | ii
        m, seen = _row_fold(n, (row0, jnp.zeros(xm.shape[:-1], bool)), max_step)
        m = jnp.where(seen, m, row0)  # no unmasked entry: 0
        e = jnp.exp(jnp.where(inc, xm - m[..., None], zero))
        e = jnp.where(inc, e, zero)
        s = _row_fold(n, row0, lambda i, acc: acc + e[..., i])
        ok = inc & (s != zero)[..., None]
        return jnp.where(ok, e / jnp.where(s != zero, s, one)[..., None], zero)
    # An excluded entry reaches no arithmetic: divided or squared, an infinite one would meet the backward
    # pass's zero cotangent as 0 * inf, although the output discards it.
    live = jnp.where(inc, xm, zero)
    if fn == "normalize":
        s = _row_fold(n, row0, lambda i, acc: acc + live[..., i])
        ok = inc & (s != zero)[..., None]
        return jnp.where(ok, live / jnp.where(s != zero, s, one)[..., None], zero)
    if fn == "l2normalize":
        ss = _row_fold(n, row0, lambda i, acc: acc + live[..., i] * live[..., i])
        nz = ss != zero  # sqrt(ss) == 0 exactly when ss == 0
        s = jnp.sqrt(jnp.where(nz, ss, one))
        return jnp.where(inc & nz[..., None], live / s[..., None], zero)
    raise ValueError(f"no axiswise formula for fn {fn!r}")


def _run_axiswise_node(
    node: dict[str, Any], store: list[jax.Array], dtype: Any, slicer: Any = None, producer: Any = None
) -> jax.Array:
    """`producer` is the assignment node that wrote the source slot, if one did. A MASKED step does not read
    that slot: it evaluates the assignment again under its own include table, so an excluded cell's reads get
    no cotangent (an infinite one would meet the zero cotangent as 0 * inf). The included cells are the same
    values. The slot itself keeps its unmasked tensor, so whatever else reads, publishes or commits it is
    unaffected; if nothing does, the first evaluation is dead code under `jax.jit`."""
    x = store[node["source"]]
    shape, axis = tuple(node["shape"]), node["axis_pos"]
    if tuple(x.shape) != shape:
        raise ValueError(f"axiswise source has shape {tuple(x.shape)}, record says {shape}")
    if not 0 <= axis < len(shape):
        raise ValueError(f"axiswise axis_pos {axis} out of range for shape {shape}")
    table = node.get("include")  # static row-major 0/1 table; absent for an unmasked step
    if "mask_context_rank" in node:  # step-aware mask: stacked step-major, row r sliced per step
        if slicer is None or table is None:
            raise ValueError("a step-aware axiswise mask needs a step slicer and an include table")
        inc = jnp.reshape(slicer(node)[1], shape)
    elif table is None:
        inc = np.ones(shape, dtype=bool)
    else:
        if len(table) != _prod(list(shape)):
            raise ValueError(f"axiswise include table has {len(table)} entries for shape {shape}")
        inc = np.array(table, dtype=bool).reshape(shape)
    if x.size == 0:
        return x
    if table is not None and producer is not None:
        x = _run_compute(producer, store, dtype, slicer, include=jnp.asarray(inc))
    out = _axiswise(node["fn"], jnp.moveaxis(x, axis, -1), jnp.moveaxis(jnp.asarray(inc), axis, -1), dtype)
    return jnp.moveaxis(out, -1, axis)


def _exec_node(
    node: dict[str, Any],
    store: list[jax.Array],
    dtype: Any,
    scatter_mode: str = "ordered",
    slicer: Any = None,
    producer: Any = None,
):
    """Dispatch one positional node on its `kind` (absent ⇒ assignment).
    A scan returns a LIST of state tensors (one per `dests`); every other kind returns one tensor.
    `slicer` is passed only while executing a scan's step block (see `_run_scan_node`), and `producer` only
    to an axiswise node (see `_run_axiswise_node`)."""
    kind = _kind(node)
    _known_node_keys(node)
    if kind == "assign":
        return _run_compute(node, store, dtype, slicer)
    if kind == "scan":
        return _run_scan_node(node, store, dtype, scatter_mode)
    if kind == "scatter":
        return _run_scatter_node(node, store, dtype, scatter_mode, slicer)
    if kind == "pointwise":
        return _run_pointwise_node(node, store, dtype)
    if kind == "axiswise":
        return _run_axiswise_node(node, store, dtype, slicer, producer)
    raise ValueError(f"unsupported node kind {kind!r}")


def _run_nodes(
    nodes: list[dict[str, Any]], store: list[Any], dtype: Any, scatter_mode: str = "ordered", slicer: Any = None
) -> None:
    """Run a plan's or a scan block's nodes in checked graph order, each committing its slots before any later
    node reads them. `_store_result` refuses a second write to a slot, so the assignment that wrote an axiswise
    node's source can still be evaluated from `store` when that node runs."""
    assigned: dict[int, dict[str, Any]] = {}  # slot -> the assignment node that wrote it
    for node in nodes:
        producer = assigned.get(node["source"]) if _kind(node) == "axiswise" else None
        _store_result(store, node, _exec_node(node, store, dtype, scatter_mode, slicer, producer))
        if _kind(node) == "assign":
            assigned[node["dest"]] = node


# --- Scan (`lax.scan`) ------------------------------------------------------------------------------------
#
# One scan record = several state tensors. Mirrors `runDenseScanOf`: each state starts at the `_STATE_INIT`
# value of its `state_init` marker (0 in a record without the key); the base block runs once and its writes
# place into the states; then the step block runs once per step row, r = 0 .. T-1, on the PRE-step states
# (the scan carry) and its writes place into a copy of the carry, which is the next carry.
# Dense visits a multi-axis scan in another order (axis 0 fastest); the forward
# values agree because a checked plan's step observes only state slots componentwise at or before it (or
# discarded by a guard or mask), and both orders run componentwise-earlier steps first.


def _check_index(index: list[int], size: int, what: str) -> None:
    if index and (min(index) < 0 or max(index) >= size):
        raise ValueError(f"{what}: index outside [0, {size})")  # static table: promise_in_bounds is then a fact


def _place(state: jax.Array, index: jax.Array, values: jax.Array) -> jax.Array:
    flat = jnp.reshape(state, (-1,))
    out = flat.at[index].set(jnp.reshape(values, (-1,)), mode="promise_in_bounds")
    return jnp.reshape(out, state.shape)


def _check_slot(slot: int, size: int, what: str) -> None:
    if type(slot) is not int or not 0 <= slot < size:
        raise ValueError(f"{what} outside [0, {size}): {slot!r}")


def _bind_captures(
    block: dict[str, Any], captures: list[dict[str, Any]], outer: list[jax.Array], states: Any
) -> list[Any]:
    local: list[Any] = [None] * block["num_slots"]
    inputs = set(block["input_slots"])
    seen = set()
    for c in captures:
        slot = c["input_slot"]
        _check_slot(slot, len(local), "scan capture input_slot")
        if slot not in inputs:
            raise ValueError("scan capture input_slot is not a block input")
        if slot in seen:
            raise ValueError("duplicate scan capture input_slot")
        seen.add(slot)
        if "external" in c:
            _check_slot(c["external"], len(outer), "scan capture external")
            local[slot] = outer[c["external"]]
        elif states is None:
            raise ValueError("a base block cannot capture a scan state")
        else:
            _check_slot(c["state"], len(states), "scan capture state")
            local[slot] = states[c["state"]]
        _known_keys(c, "external capture" if "external" in c else "state capture")
    if seen != inputs:
        raise ValueError("scan captures must cover block inputs")
    _known_keys(block, "block")
    return local


def _run_block(
    block: dict[str, Any], local: list[Any], dtype: Any, scatter_mode: str, slicer: Any = None
) -> list[Any]:
    _run_nodes(block["nodes"], local, dtype, scatter_mode, slicer)
    return local


def _check_write_slots(write: dict[str, Any], block: dict[str, Any], states: list[Any], what: str) -> None:
    _check_slot(write["state"], len(states), what + " state")
    # A block output may be a captured input; no node producer is required.
    _check_slot(write["output_slot"], block["num_slots"], what + " output_slot")
    _known_keys(write, "write")


def _run_scan_node(
    node: dict[str, Any], store: list[jax.Array], dtype: Any, scatter_mode: str = "ordered"
) -> list[jax.Array]:
    steps = int(node["step_count"])
    extents = node.get("step_extents")
    if extents is None:
        raise ValueError("scan record has no 'step_extents': it predates per-axis step extents and must be regenerated")
    if (not isinstance(extents, list) or not extents or any(type(e) is not int or e < 0 for e in extents)
            or _prod(extents) != steps):
        raise ValueError(f"scan step_extents {extents!r} are not the per-axis extents of {steps} steps")
    if "state_init" in node:
        if node.get("semantics") != "ordered_scan_v1":
            raise ValueError("state_init requires ordered_scan_v1 semantics")
        inits = node["state_init"]
        if len(inits) != len(node["state_shapes"]) or any(_row(_STATE_INIT, i) is None for i in inits):
            raise ValueError("invalid state_init metadata")
    else:
        if "semantics" in node:
            raise ValueError("unknown scan semantics")
        inits = ["zero"] * len(node["state_shapes"])
    states = [jnp.full(tuple(s), dtype(_row(_STATE_INIT, i)), dtype=dtype)
              for s, i in zip(node["state_shapes"], inits)]

    # Base block: once, no context.
    local = _run_block(node["base"], _bind_captures(node["base"], node["base_captures"], store, None), dtype,
                       scatter_mode)
    for w in node["base_writes"]:
        _check_write_slots(w, node["base"], states, "base write")
        i = w["state"]
        out = local[w["output_slot"]]
        if len(w["index"]) != int(out.size):
            raise ValueError(f"base write has {len(w['index'])} entries for {int(out.size)} values")
        _check_index(w["index"], int(states[i].size), "base write")
        if w["index"]:
            states[i] = _place(states[i], jnp.asarray(w["index"], dtype=_index_dtype()), out)
    step = node["step"]
    _bind_captures(step, node["step_captures"], store, states)
    for n in step["nodes"]:  # validate metadata without evaluating a hypothetical step
        kind = _kind(n)
        if kind not in ("assign", "pointwise", "axiswise", "scatter"):
            raise ValueError(f"unsupported scan step node kind {kind!r}")
        if kind == "scatter":  # a scratch scatter: static placement table, checked as at top level
            if len(n["dest_flat_index"]) != _prod(list(n["output_shape"])):
                raise ValueError("scan step scatter table is not one entry per source coordinate")
            _check_index(n["dest_flat_index"], _prod(list(n["dest_shape"])), "scan step scatter")
        _check_slot(n["dest"], step["num_slots"], "scan step dest")
        if kind in _NONLIN_FNS:
            _check_fn(kind, n["fn"])
            _check_slot(n["source"], step["num_slots"], "scan step source")
        if "mask_context_rank" in n:  # step-aware mask marker: only a stacked step-major axiswise table carries it
            rank = n["mask_context_rank"]
            if kind != "axiswise":
                raise ValueError("step-mask marker on a node that is not axiswise")
            if isinstance(rank, bool) or not isinstance(rank, int) or rank < 1:
                raise ValueError(f"step-mask marker mask_context_rank {rank!r} is not an int >= 1")
            if "include" not in n or len(n["include"]) != steps * _prod(list(n["shape"])):
                raise ValueError("step-aware axiswise include table is not steps * prod(shape) entries")
        if kind in ("assign", "scatter"):
            _check_factors(n["terms"], _algebra(n, dtype))
            for term in n["terms"]:
                for factor in term["factors"]:
                    if not _is_iverson(factor):
                        _check_slot(factor["source_slot"], step["num_slots"], "scan step factor source_slot")
        _known_node_keys(n)

    # Step block: the carry is the pre-step snapshot. Tables are STACKED step-major, so they are reshaped
    # to (T, local) once, closed over (constants of the trace), and row r is taken inside the body.
    stacked: dict[int, tuple[jax.Array, jax.Array]] = {}
    for n in step["nodes"]:
        if "mask_context_rank" in n and steps:  # validated above; avoid the ambiguous reshape (0, -1)
            stacked[id(n)] = (None, jnp.reshape(jnp.asarray(n["include"], dtype=bool), (steps, -1)))
        if _kind(n) not in ("assign", "scatter"):
            continue
        axes = _step_axes(n)
        if axes != len(extents):
            raise ValueError(f"scan step node binds {axes} step axes, step_extents is {extents}")
        for t in n["terms"]:
            local_size = _prod(list(t["iteration_shape"][axes:]))
            if list(t["iteration_shape"][:axes]) != extents:  # per axis: 3x2 rows are not 2x3 rows
                raise ValueError(f"step term iteration_shape {t['iteration_shape']} does not lead with step_extents {extents}")
            for f in t["factors"]:
                if _is_iverson(f):  # include table, stacked step-major like safe_index/mask
                    if len(f["include"]) != steps * local_size:
                        raise ValueError("step factor table is not steps * local entries")
                    if steps:
                        stacked[id(f)] = (None, jnp.reshape(jnp.asarray(f["include"], dtype=bool), (steps, local_size)))
                    continue
                if len(f["safe_index"]) != steps * local_size or len(f["mask"]) != steps * local_size:
                    raise ValueError("step factor table is not steps * local entries")
                if steps:
                    stacked[id(f)] = (
                        jnp.reshape(jnp.asarray(f["safe_index"], dtype=_index_dtype()), (steps, local_size)),
                        jnp.reshape(jnp.asarray(f["mask"], dtype=bool), (steps, local_size)),
                    )
    write_idx: list[jax.Array | None] = []
    for w in node["step_writes"]:
        _check_write_slots(w, step, states, "step write")
        idx = w["index"]
        if steps == 0:
            if idx:
                raise ValueError("zero-step write index must be empty")
            continue
        out_size = len(idx) // steps
        if out_size * steps != len(idx):
            raise ValueError(f"step write index has {len(idx)} entries, not a multiple of {steps}")
        _check_index(idx, int(states[w["state"]].size), "step write")
        write_idx.append(jnp.reshape(jnp.asarray(idx, dtype=_index_dtype()), (steps, out_size)) if idx else None)

    if steps == 0:
        return states

    def body(carry, r):
        def slicer(f):
            safe, mask = stacked[id(f)]
            if safe is None:  # an Iverson include table: no source index
                return None, jax.lax.dynamic_index_in_dim(mask, r, 0, keepdims=False)
            return (
                jax.lax.dynamic_index_in_dim(safe, r, 0, keepdims=False),
                jax.lax.dynamic_index_in_dim(mask, r, 0, keepdims=False),
            )

        blk = _run_block(step, _bind_captures(step, node["step_captures"], store, carry), dtype, scatter_mode, slicer)
        nxt = list(carry)  # writes land on a copy; `carry` itself stays the pre-step snapshot
        for w, tbl in zip(node["step_writes"], write_idx):
            if tbl is not None:
                row = jax.lax.dynamic_index_in_dim(tbl, r, 0, keepdims=False)
                nxt[w["state"]] = _place(nxt[w["state"]], row, blk[w["output_slot"]])
        return tuple(nxt), None

    xs = jnp.arange(steps)
    final, _ = jax.lax.scan(body, tuple(states), xs)
    return list(final)


def _store_result(store: list[Any], node: dict[str, Any], result: Any) -> None:
    """Commit one node's result: a scan fills each of its `dests` (one per state), every other kind its one
    `dest`. A filled slot (an input, or an earlier write) is refused: a checked plan writes each slot once."""
    scan = _kind(node) == "scan"
    for d, t in zip(node["dests"] if scan else [node["dest"]], result if scan else [result], strict=True):
        if store[d] is not None:
            raise ValueError(f"destination slot {d} is already filled: a checked plan writes each slot once")
        store[d] = t


def run_assign(node: dict[str, Any], store: list[jax.Array], dtype: Any = jnp.float64) -> jax.Array:
    """Execute one positional checked-assignment node against a positional store, returning one
    result tensor — the direct parallel of `runDenseAssign` (`runDenseAssign32` for float32). Any other
    kind, and a scan step node (`context_pos`), is refused."""
    _require_dtype(dtype, store)
    kind = _kind(node)
    if kind != "assign":
        raise ValueError(f"run_assign executes an assignment node, got kind {kind!r}")
    _known_node_keys(node)
    return _run_compute(node, store, dtype)


def run_plan_positional(
    plan: dict[str, Any],
    inputs: list[jax.Array],
    dtype: Any = jnp.float64,
    scatter_mode: str = "ordered",
) -> list[jax.Array]:
    """Execute a positional `CheckedEvalPlan` over positional inputs (in `input_slots` order),
    returning the full positional slot store after every node has run in checked graph order.
    `scatter_mode` selects the scatter fold only: `"ordered"` (default, bit-exact) or `"fast"`.
    The input count must equal `len(plan["input_slots"])`: a missing input would leave its slot
    `None` and an extra one would be dropped, so either is refused before any binding."""
    _require_scatter_mode(scatter_mode)
    if len(inputs) != len(plan["input_slots"]):
        raise ValueError(
            f"positional plan takes {len(plan['input_slots'])} inputs, got {len(inputs)}")
    num_slots = plan["num_slots"]
    store: list[Any] = [None] * num_slots
    _require_dtype(dtype, inputs)
    _require_signature(plan, dtype, [(s, f"at position {i}", t)
                                     for i, (s, t) in enumerate(zip(plan["input_slots"], inputs))])
    _known_keys(plan, "plan")
    for slot, tensor in zip(plan["input_slots"], inputs):
        store[slot] = tensor
    _run_nodes(plan["nodes"], store, dtype, scatter_mode)
    return store


def run_named(
    plan: dict[str, Any],
    inputs_by_name: dict[str, jax.Array],
    dtype: Any = jnp.float64,
    scatter_mode: str = "ordered",
) -> dict[str, jax.Array]:
    """Execute a named `PreparedPlan`: place inputs by source-name binding, run every node in graph
    order, then reconstruct each materialized name (later writes overwrite earlier ones, matching
    `Adapter.unpack`). `scatter_mode` as in `run_plan_positional`."""
    _require_scatter_mode(scatter_mode)
    num_slots = plan["num_slots"]
    store: list[Any] = [None] * num_slots
    _require_dtype(dtype, inputs_by_name.values())
    _require_named_inputs(plan, inputs_by_name)
    _require_signature(plan, dtype, [(slot, name, inputs_by_name[name])
                                     for name, slot in plan["required_inputs"]])
    _known_keys(plan, "plan")
    for name, slot in plan["required_inputs"]:
        store[slot] = inputs_by_name[name]
    _run_nodes(plan["nodes"], store, dtype, scatter_mode)
    outputs: dict[str, jax.Array] = {}
    for name, slot in plan["materialized"]:
        if store[slot] is None:
            raise ValueError(f"materialized {name!r}: slot {slot} was never written")
        outputs[name] = store[slot]
    return outputs
