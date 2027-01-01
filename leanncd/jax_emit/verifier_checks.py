"""Checks shared by the verifier entry scripts (stdlib only)."""
from __future__ import annotations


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
