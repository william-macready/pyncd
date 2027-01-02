"""Compare generated einsumOnly forwards with Lean Dense on real binary64 JAX."""

from __future__ import annotations

import ast
import os
import sys
import time
from collections import Counter
from pathlib import Path

import jax

jax.config.update("jax_enable_x64", True)

import jax.numpy as jnp  # noqa: E402  (must follow the x64 config update above)
import numpy as np  # noqa: E402

from evalplan_affine_runtime import require_x64  # noqa: E402
from verify_common import load_module, matches_bits, reconstruct, require_asserts, require_outputs  # noqa: E402

require_asserts()

EXPECTED_TIERS = {1: 225, 2: 1800, 3: 1800, 4: 100, 5: 3}


def structural_class(case):
    info = case["structure"]
    factors = tuple(tuple(node) for node in info["terms"])
    return (
        case["tier"],
        tuple(map(len, factors)),
        factors,
        any(any(node) for node in info["broadcasts"]),
        info["contracts"],
        info["permutes"],
    )


def broadcast_count(tree: ast.AST) -> int:
    return sum(
        isinstance(node, ast.Call)
        and isinstance(node.func, ast.Attribute)
        and isinstance(node.func.value, ast.Name)
        and node.func.value.id == "jnp"
        and node.func.attr == "broadcast_to"
        for node in ast.walk(tree)
    )


def check_structure(tree: ast.Module, broadcasts: list[list[bool]]) -> str | None:
    stores = {
        node.targets[0].id: node.value
        for node in ast.walk(tree)
        if isinstance(node, ast.Assign)
        and len(node.targets) == 1
        and isinstance(node.targets[0], ast.Name)
    }
    for ni, node in enumerate(broadcasts):
        for ti, expected in enumerate(node):
            name = f"n{ni}_term{ti}"
            if name not in stores:
                return f"missing emitted assignment {name}"
            actual = broadcast_count(stores[name])
            if actual != expected:
                return f"{name}: expected {int(expected)} broadcast_to calls, got {actual}"
    expected_total = sum(map(sum, broadcasts))
    actual_total = broadcast_count(tree)
    if actual_total != expected_total:
        return f"expected {expected_total} total broadcast_to calls, got {actual_total}"
    return None


def describe_expected(entry: dict) -> str:
    arr = np.asarray(entry["bits"], dtype=np.uint64).view(np.float64)
    return f"float64 {tuple(entry['shape'])} {arr.tolist()} bits={entry['bits']}"


def compare(case: dict, forward, inputs: dict) -> str | None:
    try:
        actual = forward(inputs)
    except (TypeError, ValueError) as exc:
        return f"forward raised {type(exc).__name__}: {exc}"
    try:
        require_outputs(actual, case["expected"], "forward")
    except AssertionError as exc:
        return str(exc)
    for name, expected in case["expected"].items():
        if not matches_bits(actual[name], expected, np.float64):
            arr = np.asarray(actual[name])
            values = f"{arr.dtype} {arr.shape} {arr.reshape(-1).tolist()}"
            bits = f" bits={arr.reshape(-1).view(np.uint64).tolist()}" if arr.dtype == np.float64 else ""
            return f"{name}: expected {describe_expected(expected)}; got {values}{bits}"
    return None


def reproduction(case: dict) -> str:
    inputs = "\n".join(
        f"  {name}: {describe_expected(entry)}" for name, entry in case["inputs"].items()
    )
    return f"{case['program']}\nInputs:\n{inputs}\nEmitted source:\n{case['source']}"


def main() -> None:
    if len(sys.argv) != 2:
        raise SystemExit(f"usage: {Path(sys.argv[0]).name} CORPUS_MODULE")
    require_x64()
    module = load_module(sys.argv[1])
    cases = module.CASES
    allowed = module.ALLOWED_REFUSALS
    tiers = Counter(case["tier"] for case in cases)
    if tiers != EXPECTED_TIERS or [case["index"] for case in cases] != list(range(len(cases))):
        raise SystemExit(f"invalid corpus tier counts or indices: {dict(tiers)}")
    if not allowed.keys() <= set(range(len(cases))):
        raise SystemExit(f"out-of-range refusal allow-list entries: {allowed}")

    if os.environ.get("EINSUM_CORPUS_CORRUPT") == "1":
        for case in cases:
            if case["source"] is not None and len(case["expected"]) >= 2:
                # Check an earlier materialized output, not just the final one.
                name, entry = next(iter(case["expected"].items()))
                entry["bits"][0] ^= 1
                print(f"negative control: flipped one expected bit in case {case['index']} output {name}")
                break
        else:
            raise SystemExit("negative control needs an accepted case with two materialized outputs")

    classes: Counter = Counter()
    coverage: Counter = Counter()
    failures: dict[str, dict[int, str]] = {}
    representatives = {}
    eager = allowed_count = 0
    started = time.perf_counter()
    for case in cases:
        index = case["index"]
        source = case["source"]
        if source is None:
            print(f"case {index} refused ({case['cause']}): {case['refusal']}\n{case['program']}")
            if index not in allowed or allowed[index] != case["cause"]:
                failures.setdefault("acceptance", {})[index] = case["refusal"]
            else:
                allowed_count += 1
            continue
        if index in allowed:
            failures.setdefault("acceptance", {})[index] = f"now accepted; remove {allowed[index]} from allow-list"

        key = structural_class(case)
        tier, terms, factors, broadcasts, contracts, permutes = key
        classes[key] += 1
        for feature, present in (
            ("broadcast", broadcasts),
            ("contraction", contracts),
            ("permuted output", permutes),
            ("multi-term", max(terms) > 1),
            ("multi-factor", max(n for node in factors for n in node) > 1),
            ("two-node", len(terms) == 2),
        ):
            coverage[feature] += present

        tree = ast.parse(source, filename=f"<case {index}>")
        error = check_structure(tree, case["structure"]["broadcasts"])
        if error is not None:
            failures.setdefault("structure", {})[index] = error
        scope = {"jnp": jnp}
        exec(compile(tree, f"<case {index}>", "exec"), scope)
        forward = scope["forward"]
        inputs = {name: reconstruct(entry, np.float64) for name, entry in case["inputs"].items()}
        eager += 1
        error = compare(case, forward, inputs)
        if error is not None:
            failures.setdefault("eager", {})[index] = error
        representatives.setdefault(key, (case, forward, inputs))

    eager_seconds = time.perf_counter() - started
    jit_started = time.perf_counter()
    for case, forward, inputs in representatives.values():
        error = compare(case, jax.jit(forward), inputs)
        if error is not None:
            failures.setdefault("jit", {})[case["index"]] = error
    jit_seconds = time.perf_counter() - jit_started

    print(f"tiers: {dict(sorted(tiers.items()))}")
    print(f"accepted structural classes ({len(classes)}):")
    for key, count in sorted(classes.items()):
        print(f"  {key}: {count}")
    print(f"coverage: {dict(coverage)}")
    print(f"real JAX: eager {eager} ({eager_seconds:.2f}s), JIT {len(representatives)} "
          f"({jit_seconds:.2f}s), allow-listed refusals {allowed_count}")
    uncovered = [name for name in (
        "broadcast", "contraction", "permuted output", "multi-term", "multi-factor", "two-node"
    ) if coverage[name] == 0]
    if uncovered:
        print(f"FAIL coverage: no accepted cases for {', '.join(uncovered)}")
    for phase, errors in failures.items():
        index = min(errors)
        print(f"FAIL {phase}: {len(errors)} cases; first case {index}: {errors[index]}")
        if phase != "acceptance" or cases[index]["source"] is not None:
            print(reproduction(cases[index]))
    if failures or uncovered:
        print(f"FAIL einsumOnly corpus: {len(set().union(*failures.values()))} failing cases")
        raise SystemExit(1)
    print(f"PASS einsumOnly corpus: {len(cases)} cases")


if __name__ == "__main__":
    main()
