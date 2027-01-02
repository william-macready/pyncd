"""Curated affine JAX reference verifier (`docs/superpowers/plans/2026-08-10-jax-full-affine-semantics.md`, Task 2).

Loads the Lean-generated static plan data + Dense expected bits (`generated_evalplan_affine_smoke.py`),
runs every hand fixture through the committed generic runtime (`evalplan_affine_runtime.py`) both
eagerly and under `jax.jit`, and requires exact dtype/shape/`UInt64`-bit agreement with Dense.
Additional gradient and fold-order low-bit assertions pin the semantics the exactly-representable
corpus cannot.
"""

from __future__ import annotations

import copy
import functools
import math
import os
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any

import jax

# Item: enable x64 at the caller boundary BEFORE importing jnp or the runtime. The reference64 mode
# is exact float64; anything narrower silently corrupts the bit fixtures.
jax.config.update("jax_enable_x64", True)

import jax.numpy as jnp  # noqa: E402  (must follow the x64 config update above)
import numpy as np  # noqa: E402

_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE))

import evalplan_affine_runtime as rt  # noqa: E402
from verify_common import (expect_refusal, load_module, matches_bits, require_asserts, require_bits,  # noqa: E402
                           require_inventory, require_outputs)
from verify_common import reconstruct as reconstruct_as  # noqa: E402

require_asserts()

# The hand fixtures `EvalPlanAffineSmoke.lean` emits, by kind.
HAND_FIXTURES = {
    "named": ("shift", "scale", "lookback", "multiAxis", "termScope", "zeroCoeffRow", "reductionOrder",
              "zeroOutput", "zeroReduction"),
    "assign": ("ptc", "efp", "eta", "zerd", "zoe", "fos", "permuted", "factorOrder", "factorOrderReordered",
               "emptySourceGuard"),
    "positional": ("positionalGraph",),
}


def reconstruct(entry: dict, placeholder: bool = False) -> jax.Array:
    """An exact float64 tensor from a `{"shape": .., "bits": ..}` entry. `placeholder` marks an assignment
    fixture's destination slot: declared shape, empty data, never read by the runtime."""
    return reconstruct_as(entry, np.float64, placeholder=placeholder)


def require_bit_identical(actual: jax.Array, entry: dict, label: str) -> None:
    require_bits(actual, entry, np.float64, label)


def run_named_fixture(f: dict) -> None:
    plan = f["plan"]
    inputs = {name: reconstruct(e) for name, e in f["inputs"].items()}
    eager = rt.run_named(plan, inputs)
    jitted = jax.jit(lambda inp: rt.run_named(plan, inp))(inputs)
    require_outputs(eager, f["expected"], f"{f['name']} eager")
    require_outputs(jitted, f["expected"], f"{f['name']} jit")
    for name, exp in f["expected"].items():
        require_bit_identical(eager[name], exp, f"{f['name']} eager {name}")
        require_bit_identical(jitted[name], exp, f"{f['name']} jit {name}")


def run_assign_fixture(f: dict) -> None:
    node = f["assign"]
    store = [reconstruct(e, placeholder=i == node["dest"]) for i, e in enumerate(f["store"])]
    eager = rt.run_assign(node, store)
    jitted = jax.jit(lambda s: rt.run_assign(node, s))(store)
    require_bit_identical(eager, f["expected"], f"{f['name']} eager")
    require_bit_identical(jitted, f["expected"], f"{f['name']} jit")


def run_positional_fixture(f: dict) -> None:
    plan = f["plan"]
    inputs = [reconstruct(e) for e in f["inputs"]]
    eager = rt.run_plan_positional(plan, inputs)
    jitted = jax.jit(lambda xs: rt.run_plan_positional(plan, xs))(inputs)
    require_outputs(range(len(eager)), range(len(f["expected_store"])), f"{f['name']} eager slots")
    require_outputs(range(len(jitted)), range(len(f["expected_store"])), f"{f['name']} jit slots")
    for slot, exp in enumerate(f["expected_store"]):
        require_bit_identical(eager[slot], exp, f"{f['name']} eager slot {slot}")
        require_bit_identical(jitted[slot], exp, f"{f['name']} jit slot {slot}")


def check_positional_arity(f: dict) -> None:
    """`run_plan_positional` refuses a wrong input count before binding, for a graph with nodes and
    for a zero-node plan (where nothing downstream would otherwise notice a missing or extra input)."""
    one = jnp.zeros((1,), dtype=jnp.float64)
    empty = {"num_slots": 1, "input_slots": [0], "storage": "float64", "input_shapes": [[1]], "nodes": []}
    rt.run_plan_positional(empty, [one])  # positive control: the exact count is accepted
    want = len(f["plan"]["input_slots"])
    cases = [(f"{f['name']} one missing", f["plan"], [reconstruct(e) for e in f["inputs"]][:-1]),
             (f"{f['name']} one extra", f["plan"], [reconstruct(e) for e in f["inputs"]] + [one]),
             ("zero-node none supplied", empty, []),
             ("zero-node two supplied", empty, [one, one])]
    for label, plan, xs in cases:
        expect_refusal(ValueError, "positional plan takes", f"{label} (plan takes {want})",
                       lambda plan=plan, xs=xs: rt.run_plan_positional(plan, xs))


def check_input_signatures(f: dict) -> None:
    """Both entry points assert the record's checked signatures: a tensor of the right element count but
    another shape (and an empty buffer where data is expected) is refused, never reinterpreted, and the
    caller's `dtype` must be the record's `storage`. Zero-node records are the bare form: no node's index
    tables would notice. Accepted neighbours are interleaved with the refusals."""
    two = {"num_slots": 1, "input_slots": [0], "storage": "float64", "input_shapes": [[2]], "nodes": []}
    f64 = lambda *shape: jnp.zeros(shape, dtype=jnp.float64)  # noqa: E731
    rt.run_plan_positional(two, [f64(2)])
    expect_refusal(ValueError, "input at position 0 expected shape (2,), got (1, 2)",
                   "zero-node same element count", lambda: rt.run_plan_positional(two, [f64(1, 2)]))
    rt.run_plan_positional({**two, "input_shapes": [[0]]}, [f64(0)])
    expect_refusal(ValueError, "input at position 0 expected shape (2,), got (0,)",
                   "zero-node empty buffer", lambda: rt.run_plan_positional(two, [f64(0)]))
    expect_refusal(TypeError, "plan storage is float64, but dtype is float32",
                   "binary32 call on a binary64 record",
                   lambda: rt.run_plan_positional(two, [jnp.zeros((2,), jnp.float32)], dtype=jnp.float32))
    named = {"num_slots": 1, "input_slots": [0], "storage": "float64", "input_shapes": [[2]],
             "required_inputs": [("X", 0)], "materialized": [("X", 0)], "nodes": []}
    rt.run_named(named, {"X": f64(2)})
    expect_refusal(ValueError, "input X expected shape (2,), got (1, 2)",
                   "named zero-node same element count", lambda: rt.run_named(named, {"X": f64(1, 2)}))
    expect_refusal(ValueError, "input X expected shape (2,), got (1, 2)",
                   "named under jit", lambda: jax.jit(lambda i: rt.run_named(named, i))({"X": f64(1, 2)}))
    # Named bindings need not be in slot order, and the shapes are keyed by slot: this record's
    # `required_inputs` lists slot 1 first, while its `input_shapes` follow `input_slots`.
    permuted = {"num_slots": 2, "input_slots": [0, 1], "storage": "float64", "input_shapes": [[2], [3]],
                "required_inputs": [("B", 1), ("A", 0)], "materialized": [], "nodes": []}
    rt.run_named(permuted, {"A": f64(2), "B": f64(3)})
    expect_refusal(ValueError, "input B expected shape (3,), got (2,)",
                   "named permuted bindings, wrong second input",
                   lambda: rt.run_named(permuted, {"A": f64(2), "B": f64(2)}))
    expect_refusal(ValueError, "input A expected shape (2,), got (2, 1)",
                   "named permuted bindings, wrong first input",
                   lambda: rt.run_named(permuted, {"A": f64(2, 1), "B": f64(3)}))
    # Dimension order matters: the flat index tables are row-major over the recorded shape.
    rect = {**two, "input_shapes": [[2, 3]]}
    rt.run_plan_positional(rect, [f64(2, 3)])
    expect_refusal(ValueError, "input at position 0 expected shape (2, 3), got (3, 2)",
                   "transposed shape", lambda: rt.run_plan_positional(rect, [f64(3, 2)]))
    # The named entry compares the call's dtype with the record's storage too.
    expect_refusal(TypeError, "plan storage is float64, but dtype is float32",
                   "named binary32 call on a binary64 record",
                   lambda: rt.run_named(named, {"X": jnp.zeros((2,), jnp.float32)}, dtype=jnp.float32))
    # Binary32 record: its own dtype is accepted at both entry points, a binary64 call is refused.
    named32 = {**named, "storage": "float32"}
    f32 = lambda *shape: jnp.zeros(shape, dtype=jnp.float32)  # noqa: E731
    rt.run_plan_positional({**two, "storage": "float32"}, [f32(2)], dtype=jnp.float32)
    rt.run_named(named32, {"X": f32(2)}, dtype=jnp.float32)
    expect_refusal(TypeError, "plan storage is float32, but dtype is float64",
                   "binary64 call on a binary32 record", lambda: rt.run_named(named32, {"X": f64(2)}))
    expect_refusal(ValueError, "input X expected shape (2,), got (1, 2)",
                   "binary32 record, wrong shape", lambda: rt.run_named(named32, {"X": f32(1, 2)}, dtype=jnp.float32))
    # A record whose shape list does not match its slot list is refused, not truncated.
    expect_refusal(ValueError, "plan has 2 input slots but 1 input shapes", "fewer shapes than slots",
                   lambda: rt.run_plan_positional({**two, "input_slots": [0, 1], "num_slots": 2}, [f64(2), f64(2)]))
    # A repeated input slot is refused at the positional entry too (the second input would overwrite the
    # first); the accepted neighbour is the zero-node `two` record above.
    expect_refusal(ValueError, "input_slots [0, 0] repeat a slot", "positional duplicated input slot",
                   lambda: rt.run_plan_positional({**two, "input_slots": [0, 0], "input_shapes": [[2], [2]]},
                                                  [f64(2), f64(2)]))
    # A record that predates the signature contract (no `storage` / no `input_shapes`) is refused with
    # a defined error naming the missing key, at both entry points; the full record is the neighbour.
    for key in ("storage", "input_shapes"):
        old_two = {k: v for k, v in two.items() if k != key}
        old_named = {k: v for k, v in named.items() if k != key}
        text = f"plan record has no {key!r}: it predates input signatures and must be regenerated"
        expect_refusal(ValueError, text, f"positional record without {key}",
                       lambda old_two=old_two: rt.run_plan_positional(old_two, [f64(2)]))
        expect_refusal(ValueError, text, f"named record without {key}",
                       lambda old_named=old_named: rt.run_named(old_named, {"X": f64(2)}))
    # Named input hygiene: the supplied names are exactly the record's `required_inputs` names (the exact
    # set is the neighbour, accepted above), and `required_inputs` binds each `input_slots` slot once.
    expect_refusal(ValueError, "unexpected input names ['Y']; plan takes ['X']", "named extra input name",
                   lambda: rt.run_named(named, {"X": f64(2), "Y": f64(2)}))
    expect_refusal(ValueError, "unexpected input names ['C']; plan takes ['A', 'B']",
                   "named swapped input name (same count)",
                   lambda: rt.run_named(permuted, {"A": f64(2), "C": f64(3)}))
    omits = {**permuted, "required_inputs": [("A", 0)]}
    expect_refusal(ValueError, "required_inputs bind slots [0] but input_slots are [0, 1]",
                   "named required_inputs omits an input slot", lambda: rt.run_named(omits, {"A": f64(2)}))
    foreign = {**named, "required_inputs": [("X", 0), ("Y", 1)]}
    expect_refusal(ValueError, "required_inputs bind slots [0, 1] but input_slots are [0]",
                   "named required_inputs binds a slot that is not an input slot",
                   lambda: rt.run_named(foreign, {"X": f64(2), "Y": f64(2)}))
    shared = {**named, "required_inputs": [("X", 0), ("Y", 0)]}
    expect_refusal(ValueError, "required_inputs bind slots [0, 0] but input_slots are [0]",
                   "named required_inputs binds one slot twice",
                   lambda: rt.run_named(shared, {"X": f64(2), "Y": f64(2)}))
    twice = {**named, "input_slots": [0, 0], "input_shapes": [[2], [2]],
             "required_inputs": [("X", 0), ("Y", 0)]}
    expect_refusal(ValueError, "input_slots [0, 0] repeat a slot",
                   "named duplicated input slot", lambda: rt.run_named(twice, {"X": f64(2), "Y": f64(2)}))
    # One name bound to two input slots: the cover check passes (slots 0 and 1) and so does the extra-name
    # check; the accepted neighbour is `permuted` (names A, B).
    renamed = {**permuted, "required_inputs": [("A", 0), ("A", 1)]}
    expect_refusal(ValueError, "required_inputs repeat the input name 'A'", "named repeated input name",
                   lambda: rt.run_named(renamed, {"A": f64(2)}))
    elsewhere = {**named, "required_inputs": [("X", 1)]}
    expect_refusal(ValueError, "required_inputs bind slots [1] but input_slots are [0]",
                   "named required_inputs binds another slot than the input slot (same count)",
                   lambda: rt.run_named(elsewhere, {"X": f64(2)}))
    expect_refusal(KeyError, "'B'", "named missing input name",
                   lambda: rt.run_named(permuted, {"A": f64(2)}))
    # A real graph: the checked fixture accepts its own inputs and refuses each reshaped one.
    plan, xs = f["plan"], [reconstruct(e) for e in f["inputs"]]
    for i, x in enumerate(xs):
        bad = xs[:i] + [jnp.reshape(x, (1,) + tuple(x.shape))] + xs[i + 1:]
        expect_refusal(ValueError, f"input at position {i} expected shape {tuple(x.shape)}",
                       f"{f['name']} input {i} reshaped", lambda bad=bad: rt.run_plan_positional(plan, bad))


def check_gather_table_range() -> None:
    """A read of a nonempty source needs every `safe_index` entry inside it, live or masked, in a scan step
    block's stacked table too; a read of an empty source is never gathered, so its placeholder entries are
    accepted."""
    def run(cells: int, safe_index: list[int], mask: list[bool]) -> list[float]:
        node = {"dest": 1, "output_shape": [2], "terms": [{
            "iteration_shape": [2], "output_pos": [0], "reduction_pos": [],
            "factors": [{"source_slot": 0, "safe_index": safe_index, "mask": mask}]}]}
        source = jnp.arange(1, cells + 1, dtype=jnp.float64)
        return np.asarray(rt.run_assign(node, [source, None])).tolist()

    assert run(3, [0, 2], [True, True]) == [1.0, 3.0]  # first and last cells
    assert run(3, [2, 0], [True, False]) == [3.0, 0.0]  # a masked position's placeholder
    assert run(0, [0, 0], [False, False]) == [0.0, 0.0]  # an empty source's placeholders
    for safe_index, mask in (([0, 3], [True, True]), ([-1, 0], [True, True]), ([0, 3], [True, False])):
        expect_refusal(ValueError, "gather table: index outside [0, 3)", f"safe_index {safe_index} {mask}",
                       lambda safe_index=safe_index, mask=mask: run(3, safe_index, mask))

    def run_step(safe_index: list[int]) -> list[float]:  # two steps of two cells each, reading `A`
        node = {"dest": 1, "context_pos": [0], "output_shape": [2], "terms": [{
            "iteration_shape": [2, 2], "output_pos": [1], "reduction_pos": [],
            "factors": [{"source_slot": 0, "safe_index": safe_index, "mask": [True] * 4}]}]}
        return run_hand_scan({"step_count": 2, "step_extents": [2],
                              "step": {"num_slots": 2, "input_slots": [0], "nodes": [node]},
                              "step_captures": [{"input_slot": 0, "external": 0}],
                              "step_writes": [{"state": 0, "output_slot": 1, "index": [0, 1, 2, 3]}]})

    assert run_step([0, 1, 1, 0]) == [1.0, 2.0, 2.0, 1.0]
    expect_refusal(ValueError, "gather table: index outside [0, 2)", "scan step safe_index",
                   lambda: run_step([0, 1, 1, 2]))


def check_every_result_lands() -> None:
    """A materialized slot that no node wrote is refused, never returned as `None`, and a scan pairs its
    `dests` with its states one to one, so no state is dropped."""
    def run(dests: list[int], materialized: list[tuple[str, int]]) -> dict:
        empty = {"num_slots": 0, "input_slots": [], "nodes": []}
        scan = {"kind": "scan", "dests": dests, "step_count": 0, "step_extents": [0], "state_shapes": [[1], [2]],
                "base": empty, "base_captures": [], "base_writes": [],
                "step": empty, "step_captures": [], "step_writes": []}
        return rt.run_named({"num_slots": 3, "input_slots": [], "storage": "float64", "input_shapes": [],
                             "required_inputs": [], "materialized": materialized, "nodes": [scan]}, {})

    out = run([0, 1], [("S", 0), ("T", 1)])
    assert {name: t.shape for name, t in out.items()} == {"S": (1,), "T": (2,)}, out
    expect_refusal(ValueError, "materialized 'U': slot 2 was never written", "unwritten materialized slot",
                   lambda: run([0, 1], [("S", 0), ("U", 2)]))
    for dests in ([0], [0, 1, 2]):
        expect_refusal(ValueError, "zip() argument 2 is", f"two states, dests {dests}",
                       lambda dests=dests: run(dests, [("S", 0)]))


def check_run_assign_refusals() -> None:
    """`run_assign` runs the compute half only, with no step context: a scatter node would come back
    unplaced and a step node's `context_pos` would go unread, so both are refused."""
    node = {"dest": 1, "output_shape": [2], "terms": [{
        "iteration_shape": [2], "output_pos": [0], "reduction_pos": [],
        "factors": [{"source_slot": 0, "safe_index": [0, 1], "mask": [True, True]}]}]}
    store = [jnp.arange(1, 3, dtype=jnp.float64), None]
    for accepted in (node, {**node, "kind": "assign"}):
        assert np.asarray(rt.run_assign(accepted, store)).tolist() == [1.0, 2.0]
    scatter = {**node, "kind": "scatter", "dest_shape": [4], "dest_flat_index": [1, 3]}
    expect_refusal(ValueError, "run_assign executes an assignment node, got kind 'scatter'",
                   "scatter node to run_assign", lambda: rt.run_assign(scatter, store))
    expect_refusal(ValueError, "context_pos [0] marks a scan step node", "context_pos to run_assign",
                   lambda: rt.run_assign({**node, "context_pos": [0]}, store))
    expect_refusal(ValueError, "assign node record has unknown keys ['extra']", "unknown key to run_assign",
                   lambda: rt.run_assign({**node, "extra": 1}, store))


def check_placeholders(by_name: dict[str, dict]) -> None:
    """Empty data stands for a tensor only in an assignment's destination slot: a named input, an assignment
    source and a positional input are each refused with their data emptied."""
    def emptied(entry: dict) -> dict:
        return {**entry, "bits": []}

    named, assign, positional = by_name["zeroReduction"], by_name["ptc"], by_name["positionalGraph"]
    dest = assign["assign"]["dest"]
    assert assign["store"][dest]["bits"] == [] and dest != 0, assign["store"]
    run_assign_fixture(assign)  # its destination is a placeholder; slot 0 is a source
    cases = [
        ("named input", named["inputs"]["A"], lambda: run_named_fixture(
            {**named, "inputs": {**named["inputs"], "A": emptied(named["inputs"]["A"])}})),
        ("assignment source", assign["store"][0], lambda: run_assign_fixture(
            {**assign, "store": [emptied(assign["store"][0]), *assign["store"][1:]]})),
        ("positional input", positional["inputs"][0], lambda: run_positional_fixture(
            {**positional, "inputs": [emptied(positional["inputs"][0]), *positional["inputs"][1:]]})),
    ]
    for label, entry, call in cases:
        expect_refusal(AssertionError, f"entry holds 0 values for shape {tuple(entry['shape'])}",
                       f"emptied {label}", call)


def run_hand_scan(scan: dict, **run_args: Any) -> list[float]:
    """`run_named` over one hand-built scan with one 4-cell state, over the input `A = [1, 2]`. `scan` gives
    the record fields that differ from a scan with no steps and two empty blocks."""
    empty = {"num_slots": 0, "input_slots": [], "nodes": []}
    record = {"kind": "scan", "dests": [1], "step_count": 0, "step_extents": [0], "state_shapes": [[4]],
              "base": empty, "base_captures": [], "base_writes": [],
              "step": empty, "step_captures": [], "step_writes": [], **scan}
    plan = {"num_slots": 2, "input_slots": [0], "storage": "float64", "input_shapes": [[2]],
            "required_inputs": [("A", 0)], "materialized": [("S", 1)], "nodes": [record]}
    out = rt.run_named(plan, {"A": jnp.asarray([1.0, 2.0], dtype=jnp.float64)}, **run_args)
    return np.asarray(out["S"]).tolist()


def check_scan_base_scatter_mode() -> None:
    """A scan's base block runs its scatter under the caller's `scatter_mode`: `"fast"` places a real one and
    refuses a max-plus one, which `"ordered"` places."""
    def run(algebra: dict, cast: dict, mode: str) -> list[float]:
        scatter = {"kind": "scatter", "dest": 1, "output_shape": [2], "dest_shape": [4], "dest_flat_index": [1, 3],
                   "terms": [{"iteration_shape": [2], "output_pos": [0], "reduction_pos": [], "factors": [
                       {"source_slot": 0, "safe_index": [0, 1], "mask": [True, True], **cast}]}], **algebra}
        return run_hand_scan({"base": {"num_slots": 2, "input_slots": [0], "nodes": [scatter]},
                              "base_captures": [{"input_slot": 0, "external": 0}],
                              "base_writes": [{"state": 0, "output_slot": 1, "index": [0, 1, 2, 3]}]},
                             scatter_mode=mode)

    assert run({}, {}, "fast") == [0.0, 1.0, 0.0, 2.0]
    max_plus = {"algebra": "max_plus", "semantics": "ordered_max_plus_v1"}
    cast = {"tag": "read", "bool_to_tropical": False, "real_to_bool": False}
    assert run(max_plus, cast, "ordered") == [-math.inf, 1.0, -math.inf, 2.0]
    expect_refusal(ValueError, "max_plus scatter needs scatter_mode='ordered'",
                   "max-plus scatter in a scan base block", lambda: run(max_plus, cast, "fast"))


def every_record_kind(steps: int) -> dict:
    """A legal plan holding every record kind and every optional key the runtime reads, with a scan of the
    given number of steps (at 0 its step block is validated but never traced)."""
    def read(cells: int = 2, **cast: Any) -> dict:
        return {"source_slot": 0, "safe_index": [0, 1] * (cells // 2), "mask": [True] * cells, **cast}

    def assign(dest: int, factors: list[dict], shape: tuple = (2,), **extra: Any) -> dict:
        term = {"iteration_shape": list(shape), "output_pos": [len(shape) - 1], "reduction_pos": [],
                "factors": factors}
        return {"dest": dest, "output_shape": [2], "terms": [term], **extra}

    def iverson(cells: int) -> dict:
        return {"tag": "iverson", "include": [1] * cells}

    def step_assign(dest: int, factors: list[dict], **extra: Any) -> dict:
        return assign(dest, factors, (steps, 2), context_pos=[0], **extra)

    pointwise = {"kind": "pointwise", "source": 0, "dest": 5, "shape": [2], "fn": "relu"}
    axiswise = {"kind": "axiswise", "source": 0, "dest": 6, "shape": [2], "axis_pos": 0, "fn": "softmax",
                "include": [1, 1]}
    scatter = {"kind": "scatter", "dest_shape": [4], "dest_flat_index": [1, 3]}
    step = {"num_slots": 6, "input_slots": [0, 1], "nodes": [
        step_assign(2, [read(2 * steps, unary="exp"), iverson(2 * steps)]),
        step_assign(3, [read(2 * steps)], kind="scatter", dest_shape=[2], dest_flat_index=[0, 1]),
        {**pointwise, "source": 2, "dest": 4},
        {**axiswise, "source": 2, "dest": 5, "include": [1] * (2 * steps), "mask_context_rank": 1},
    ]}
    scan = {"kind": "scan", "dests": [7], "state_shapes": [[4]], "state_init": ["zero"],
            "semantics": "ordered_scan_v1", "step_count": steps, "step_extents": [steps],
            "base": {"num_slots": 2, "input_slots": [0], "nodes": [assign(1, [read()])]},
            "base_captures": [{"input_slot": 0, "external": 0}],
            "base_writes": [{"state": 0, "output_slot": 1, "index": [0, 1]}],
            "step": step,
            "step_captures": [{"input_slot": 0, "external": 0}, {"input_slot": 1, "state": 0}],
            "step_writes": [{"state": 0, "output_slot": 5, "index": list(range(2 * steps))}]}
    tropical = {"tag": "read", "bool_to_tropical": False, "real_to_bool": False}
    nodes = [
        assign(1, [read(), iverson(2)], kind="assign"),
        assign(2, [read(tag="read", real_to_bool=True)], algebra="boolean", semantics="ordered_boolean_v1"),
        assign(3, [read(**tropical)], algebra="max_plus", semantics="ordered_max_plus_v1"),
        # non-real here, real in the step block: both of a scatter node's algebra keys are held legal
        {**assign(4, [read(**tropical)], algebra="max_plus", semantics="ordered_max_plus_v1"), **scatter},
        pointwise, axiswise, scan,
    ]
    return {"num_slots": 8, "input_slots": [0], "storage": "float64", "input_shapes": [[2]],
            "required_inputs": [("A", 0)], "materialized": [("S", 7)], "nodes": nodes}


def dict_paths(x: Any, path: tuple = ()) -> Any:
    if isinstance(x, dict):
        yield path
    if isinstance(x, (dict, list)):
        for key, value in x.items() if isinstance(x, dict) else enumerate(x):
            yield from dict_paths(value, path + (key,))


def check_unknown_record_keys() -> None:
    """A key the runtime does not read is refused in every record, never ignored, whether or not the scan step
    block it sits in ever runs. A key that only another kind of record reads is unknown too."""
    inputs = {"A": jnp.asarray([1.0, 2.0], dtype=jnp.float64)}
    want = {"plan": 1, "block": 2, "assign node": 5, "scatter node": 2, "pointwise node": 2,
            "axiswise node": 2, "scan node": 1, "term": 7, "read factor": 7, "iverson factor": 2,
            "external capture": 2, "state capture": 1, "write": 2}
    with jax.disable_jit():  # the refusals are Python-level checks: skip compiling a plan once per key
        for steps in (2, 0):
            plan = every_record_kind(steps)
            assert rt.run_named(plan, inputs)["S"].shape == (4,)  # the legal neighbour of every case
            seen: Counter = Counter()
            for path in dict_paths(plan):
                bad = copy.deepcopy(plan)
                functools.reduce(lambda x, key: x[key], path, bad)["extra"] = 1
                try:
                    rt.run_named(bad, inputs)
                except ValueError as e:
                    what, found, keys = str(e).partition(" record has unknown keys ")
                    assert found and keys == "['extra']", (steps, path, str(e))
                    seen[what] += 1
                else:
                    raise AssertionError(f"{steps} steps, unknown key at {path}: accepted")
            assert seen == want, (steps, seen)

        plan = every_record_kind(2)
        pointwise = next(n for n in plan["nodes"] if n.get("kind") == "pointwise")
        expect_refusal(ValueError, "pointwise node record has unknown keys ['context_pos']",
                       "context_pos on a pointwise node", lambda: rt.run_named(
                           {**plan, "nodes": [{**pointwise, "context_pos": [0]}]}, inputs))
        plan["nodes"][-1]["step_captures"][0]["state"] = 0
        expect_refusal(ValueError, "external capture record has unknown keys ['state']",
                       "capture naming both sources", lambda: rt.run_named(plan, inputs))
        # The positional entry is a second reader of the plan record; the bare record is its neighbour.
        bare = {"num_slots": 0, "input_slots": [], "storage": "float64", "input_shapes": [], "nodes": []}
        rt.run_plan_positional(bare, [])
        expect_refusal(ValueError, "plan record has unknown keys ['extra']", "unknown key, positional entry",
                       lambda: rt.run_plan_positional({**bare, "extra": 1}, []))


def check_unknown_dtypes() -> None:
    """A precision the runtime has no facts for is refused by name, never given the binary64 ones."""
    plan = {"num_slots": 0, "input_slots": [], "storage": "float16", "input_shapes": [], "nodes": []}
    expect_refusal(ValueError, "unknown plan storage 'float16'", "unknown storage",
                   lambda: rt.run_plan_positional(plan, []))
    expect_refusal(ValueError, "no gelu_scale constant for dtype", "float16 constant",
                   lambda: rt._nonlin_const("gelu_scale", jnp.float16))


def check_algebra_read_rules() -> None:
    """Which cast keys a read carries follows what its algebra declares (`reads`), never which operators it
    folds with, and a read rule the check does not know is refused, not read as a real node's."""
    dt = jnp.float64
    terms = [{"iteration_shape": [2], "output_pos": [0], "reduction_pos": [], "factors": [
        {"source_slot": 0, "safe_index": [0, 1], "mask": [True, True]}]}]  # a read with no cast key
    real = rt._algebra({}, dt)
    rt._check_factors(terms, real._replace(factor_op=rt._ordered_min))  # the Boolean factor op, real reads
    boolean = rt._algebra({"algebra": "boolean", "semantics": "ordered_boolean_v1"}, dt)
    expect_refusal(ValueError, "boolean read requires explicit tag read", "Boolean reads under another factor op",
                   lambda: rt._check_factors(terms, boolean._replace(factor_op=jnp.multiply)))
    expect_refusal(ValueError, "unknown read rule 'parity'", "unknown read rule",
                   lambda: rt._check_factors(terms, real._replace(reads="parity")))


def check_shared_checks() -> None:
    """The comparison, decoding, refusal and inventory helpers every verifier shares refuse what they claim to,
    and accept the nearest legal neighbour of each refusal."""
    def refused(text: str, label: str, call: Any) -> None:
        try:
            call()
        except AssertionError as e:
            if text not in str(e):
                raise AssertionError(f"shared checks, {label}: wrong failure: {e}") from e
        else:
            raise AssertionError(f"shared checks, {label}: accepted")

    def raises(kind: type, message: str) -> Any:
        def call() -> None:
            raise kind(message)
        return call

    zero = {"shape": [1], "bits": [0]}  # +0.0
    require_bits(np.zeros(1), zero, np.float64, "x")
    refused("bits differ", "-0.0 for +0.0", lambda: require_bits(np.array([-0.0]), zero, np.float64, "x"))
    refused("expected float64, got float32", "another dtype",
            lambda: require_bits(np.zeros(1, np.float32), zero, np.float64, "x"))
    refused("shape (1, 1) != (1,)", "another shape", lambda: require_bits(np.zeros((1, 1)), zero, np.float64, "x"))
    refused("entry holds 0 values for shape (1,)", "emptied entry",
            lambda: require_bits(np.zeros(1), {**zero, "bits": []}, np.float64, "x"))

    assert matches_bits(np.zeros(1), zero, np.float64), "shared checks: +0.0 does not match itself"
    # an int64 zero has the bytes of +0.0, so only the dtype comparison tells them apart
    for label, other in (("-0.0", np.array([-0.0])), ("dtype", np.zeros(1, np.int64)), ("shape", np.zeros((1, 1)))):
        assert not matches_bits(other, zero, np.float64), f"shared checks: another {label} matches"

    assert expect_refusal(ValueError, ("one", "two"), "x", raises(ValueError, "one and two")) == "one and two"
    refused("x: accepted", "nothing raised", lambda: expect_refusal(ValueError, "one", "x", lambda: None))
    refused("x: wrong refusal: two", "another message",
            lambda: expect_refusal(ValueError, "one", "x", raises(ValueError, "two")))
    refused("x: wrong refusal: one", "one text of two missing",
            lambda: expect_refusal(ValueError, ("one", "two"), "x", raises(ValueError, "one")))
    for empty in ("", (), ("one", "")):
        refused("no refusal text to check", f"text {empty!r}",
                lambda empty=empty: expect_refusal(ValueError, empty, "x", raises(ValueError, "one")))
    try:
        expect_refusal(ValueError, "one", "x", raises(TypeError, "one"))
    except TypeError:
        pass
    else:
        raise AssertionError("shared checks, another exception type: accepted")

    require_inventory(["b", "a"], ["a", "b"], "x")
    for label, names in (("missing", ["a"]), ("unexpected", ["a", "b", "c"]), ("repeated", ["a", "b", "b"]),
                         ("replaced", ["a", "c"])):
        refused("x: fixtures missing", f"{label} name",
                lambda names=names: require_inventory(names, ["a", "b"], "x"))


def check_import_before_x64() -> None:
    """A fresh process imports the runtime with x64 disabled, then enables it and executes eager/JIT."""
    code = """
import jax
assert not jax.config.read("jax_enable_x64")
import evalplan_affine_runtime as rt
jax.config.update("jax_enable_x64", True)
rt.require_x64()
import jax.numpy as jnp
node = {"dest": 1, "output_shape": [1], "terms": [{
    "iteration_shape": [1], "output_pos": [0], "reduction_pos": [],
    "factors": [{"source_slot": 0, "safe_index": [0], "mask": [False]}],
}]}
store = [jnp.asarray([7.0], dtype=jnp.float64), jnp.zeros((1,), dtype=jnp.float64)]
for actual in (rt.run_assign(node, store), jax.jit(lambda s: rt.run_assign(node, s))(store)):
    assert actual.dtype == jnp.float64
    assert int(actual.view(jnp.uint64)[0]) == 0
"""
    env = dict(os.environ)
    env["JAX_ENABLE_X64"] = "0"
    env["PYTHONPATH"] = str(_HERE)
    subprocess.run([sys.executable, "-c", code], check=True, env=env)


def check_grad_named(f: dict, wrt: str, expected_grad: list[float]) -> None:
    plan = f["plan"]
    inputs = {name: reconstruct(e) for name, e in f["inputs"].items()}
    out_name = next(iter(f["expected"]))

    def loss(a: jax.Array) -> jax.Array:
        call_inputs = dict(inputs)
        call_inputs[wrt] = a
        return jnp.sum(rt.run_named(plan, call_inputs)[out_name])

    grad = np.asarray(jax.grad(loss)(inputs[wrt]))
    if grad.dtype != np.float64:
        raise AssertionError(f"{f['name']} grad wrt {wrt}: expected float64, got {grad.dtype}")
    if not np.array_equal(grad, np.array(expected_grad, dtype=np.float64)):
        raise AssertionError(
            f"{f['name']} grad wrt {wrt}: got {grad.tolist()}, expected {expected_grad}"
        )


def main() -> None:
    if len(sys.argv) not in (2, 3):  # the optional leading PRECISION is the mutation runner's convention
        raise SystemExit(f"usage: {Path(sys.argv[0]).name} [PRECISION] GENERATED_MODULE")
    if len(sys.argv) == 3 and sys.argv[1] != "float64":  # this smoke checks binary64 records only
        raise SystemExit(f"{Path(sys.argv[0]).name}: PRECISION must be float64, got {sys.argv[1]!r}")

    # x64 dtype gate at the caller boundary, before any bit comparison.
    rt.require_x64()
    check_shared_checks()
    check_import_before_x64()
    check_gather_table_range()
    check_every_result_lands()
    check_run_assign_refusals()
    check_scan_base_scatter_mode()

    module = load_module(sys.argv[-1])
    fixtures = module.FIXTURES
    by_name = {f["name"]: f for f in fixtures}
    check_placeholders(by_name)

    named = [f for f in fixtures if f["kind"] == "named"]
    assign = [f for f in fixtures if f["kind"] == "assign"]
    positional = [f for f in fixtures if f["kind"] == "positional"]
    for kind, names in HAND_FIXTURES.items():
        require_inventory([f["name"] for f in fixtures if f["kind"] == kind], names, f"affine {kind}")

    # Eager + JIT bit-exact agreement for every hand fixture; a kind with no entry here fails the run.
    checks = {
        "named": (run_named_fixture,),
        "assign": (run_assign_fixture,),
        "positional": (run_positional_fixture, check_positional_arity, check_input_signatures),
    }
    for f in fixtures:
        for check in checks[f["kind"]]:
            check(f)

    # Gradient checks through the ordered runtime.
    check_grad_named(by_name["shift"], "A", [0.0, 1.0, 1.0])
    check_grad_named(by_name["scale"], "A", [1.0, 0.0, 1.0])

    # Reduction-order low-bit distinction: forward sequential fold of [1e16, 1, 1] lands on 1e16
    # (0x4341c37937e08000), NOT the reversed 1.0000000000000002e16 (0x4341c37937e08001). The eager
    # bit check above already pins this against Dense; assert the discriminating bit explicitly.
    ro_bits = by_name["reductionOrder"]["expected"]["Y"]["bits"][0]
    if ro_bits != 0x4341C37937E08000:
        raise AssertionError(f"reductionOrder expected bits {ro_bits:#018x} != 0x4341c37937e08000")

    # Term-order low-bit distinction: folding [1e16, 1, -1e16] in array order lands on 0.0, NOT the
    # reassociated 1.0 that grouping the ±1e16 terms first would give.
    fos_bits = by_name["fos"]["expected"]["bits"][0]
    if fos_bits != 0:
        raise AssertionError(f"fos expected bits {fos_bits:#018x} != 0x0 (0.0)")

    # Factor-order mutation: the exact finite, normal input bit patterns in the Lean fixture produce
    # adjacent binary64 outputs when `[a,b,c]` is reordered to `[b,c,a]`.
    factor_bits = by_name["factorOrder"]["expected"]["bits"][0]
    reordered_bits = by_name["factorOrderReordered"]["expected"]["bits"][0]
    if factor_bits != 0x52ACE21080787DC7 or reordered_bits != 0x52ACE21080787DC6:
        raise AssertionError(
            f"factor-order bits {factor_bits:#018x}, reordered {reordered_bits:#018x}"
        )

    # Last, so that a fault in the runtime is reported by the narrower check above that finds it.
    check_unknown_record_keys()
    check_unknown_dtypes()
    check_algebra_read_rules()

    print(f"JAX {jax.__version__} on {jax.default_backend()}: {jax.devices()}")
    print(
        f"affine reference: {len(named)} named + {len(assign)} checked-assignment"
        f" + {len(positional)} positional graph fixtures"
    )
    print("eager + jit bit-identical to Dense for every fixture")
    print("shared checks: wrong bits, dtype, shape, data, refusal and fixture inventory are all refused")
    print("positional arity: missing/extra inputs refused, graph and zero-node plans")
    print("unknown keys: refused in every record kind, with and without scan steps")
    print("input signatures: wrong shape, empty buffer and wrong storage refused at both entry points")
    print("runtime import before x64 enable: eager + jit float64 zero bits passed")
    print("grad(sum(Y), A): shift=[0,1,1], scale=[1,0,1]")
    print("reduction-order bits 0x4341c37937e08000 (forward), term-order bits 0x0 (array order)")
    print("factor-order bits 0x52ace21080787dc7 (declared), 0x52ace21080787dc6 (reordered)")
    print("Lean checked plan -> affine lookup tables -> ordered JAX reference -> Dense agreement passed")


if __name__ == "__main__":
    main()
