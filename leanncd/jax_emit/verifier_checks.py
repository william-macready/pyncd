"""Checks shared by the verifier entry scripts (stdlib only)."""
from __future__ import annotations

# Size of `PropertyOracle.enumPrograms`, the corpus the affine verifiers draw their cases from.
AFFINE_CORPUS_CASES = 3832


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
