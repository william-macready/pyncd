"""Checks shared by the verifier entry scripts (stdlib only)."""
from __future__ import annotations


def require_asserts() -> None:
    """Refuse to run when `assert` statements are compiled away: a verifier would check less and still pass."""
    if not __debug__:
        raise SystemExit("verifier checks include assert statements; run without -O and PYTHONOPTIMIZE")
