"""Helpers shared by the verifier entry scripts: module loading, strict decoding, bit comparison, refusal,
inventory and output checks.

Standard library only at import time: the logic verifier runs without numpy or JAX, and each entry script chooses
the precision before JAX is used. The tensor helpers import numpy and JAX themselves.

Nothing here computes an expected value. Oracles stay in the verifier that uses them.
"""
from __future__ import annotations

import importlib.util
import math
from pathlib import Path

# Size of `PropertyOracle.enumPrograms`, the corpus the affine verifiers draw their cases from.
AFFINE_CORPUS_CASES = 3832


def load_module(path):
    """Execute a generated fixture module from its file."""
    path = Path(path).resolve()
    spec = importlib.util.spec_from_file_location(path.stem, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load generated module from {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def decode(entry, dtype, *, placeholder: bool = False):
    """The numpy array of `dtype` that a `{"shape": .., "bits": ..}` entry encodes. The entry holds one bit pattern
    per element of its shape. With `placeholder` (a slot the runtime never reads, emitted with a shape and no
    data), empty data is zeros of the shape."""
    import numpy as np
    shape = tuple(entry["shape"])
    size = math.prod(shape)
    arr = np.array(entry["bits"], dtype=f"uint{8 * np.dtype(dtype).itemsize}").view(dtype)
    if arr.shape[0] == 0 and placeholder:
        arr = np.zeros(size, dtype=dtype)
    if arr.shape[0] != size:
        raise AssertionError(f"entry holds {arr.shape[0]} values for shape {shape}")
    return arr.reshape(shape)


def reconstruct(entry, dtype, *, placeholder: bool = False):
    """`decode` as a JAX array. JAX must already be at a precision that holds `dtype`."""
    import jax.numpy as jnp
    return jnp.asarray(decode(entry, dtype, placeholder=placeholder))


def bit_views(actual, entry, dtype, label):
    """The flat bit patterns `(got, want)` of a result and of its expected entry, after refusing a result of
    another dtype or shape."""
    import numpy as np
    a, want = np.asarray(actual), decode(entry, dtype)
    if a.dtype != want.dtype:
        raise AssertionError(f"{label}: expected {want.dtype}, got {a.dtype}")
    if a.shape != want.shape:
        raise AssertionError(f"{label}: shape {a.shape} != {want.shape}")
    uint = f"uint{8 * want.itemsize}"
    return a.reshape(-1).view(uint), want.reshape(-1).view(uint)


def require_bits(actual, entry, dtype, label) -> None:
    """Refuse a result that is not bit for bit its expected entry."""
    import numpy as np
    got, exp = bit_views(actual, entry, dtype, label)
    if not np.array_equal(got, exp):
        raise AssertionError(f"{label}: bits differ from Lean: {got.tolist()} vs {exp.tolist()}")


def matches_bits(actual, entry, dtype) -> bool:
    """Whether a result has its expected entry's dtype, shape and bits, for a verifier that counts mismatches."""
    import numpy as np
    a, want = np.asarray(actual), decode(entry, dtype)
    return a.dtype == want.dtype and a.shape == want.shape and a.tobytes() == want.tobytes()


def expect_refusal(kind: type, text, label, call) -> str:
    """Require `call()` to raise `kind` with `text` (a string, or a tuple of them) in its message, and return the
    message. An empty text is refused: every message contains it."""
    texts = (text,) if isinstance(text, str) else tuple(text)
    if not texts or not all(texts):
        raise AssertionError(f"{label}: no refusal text to check")
    try:
        call()
    except kind as e:
        message = str(e)
        if not all(t in message for t in texts):
            raise AssertionError(f"{label}: wrong refusal: {message}") from e
        return message
    raise AssertionError(f"{label}: accepted")


def require_inventory(names, expected, label) -> None:
    """Refuse a fixture list unless its names are exactly the expected ones, each once."""
    got, want = sorted(names), sorted(expected)
    if got != want:
        raise AssertionError(f"{label}: fixtures missing {sorted(set(want) - set(got))}, unexpected"
                             f" {sorted(set(got) - set(want))}, {len(got)} found, {len(want)} expected")


def require_asserts() -> None:
    """Refuse to run when `assert` statements are compiled away: a verifier would check less and still pass."""
    if not __debug__:
        raise SystemExit("verifier checks include assert statements; run without -O and PYTHONOPTIMIZE")


def require_outputs(actual, expected, label) -> None:
    """Refuse a result unless its output keys are exactly the expected ones and there is at least one.
    `actual` and `expected` are any collections of keys (mappings, names, slot ranges)."""
    got, want = set(actual), set(expected)
    if not want or got != want:
        raise AssertionError(f"{label}: outputs missing {sorted(want - got)}, unexpected {sorted(got - want)},"
                             f" {len(want)} expected")
