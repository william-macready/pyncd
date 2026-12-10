"""Compute the numbers quoted in Chapter 6 (scans as recursion schemes).

Scalar case d = 1, exact arithmetic. A step function returns None where it is
undefined; results are None when any step is undefined (strict, Chapter 3).
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from typing import Callable

Step = Callable[[Fraction], "Fraction | None"]


def slice_fold(x: Fraction, z: Fraction, f: Step, n: int) -> list[Fraction] | None:
    """H[0] = x + z, H[l+1] = x + f(H[l]); n+1 slices."""
    h = [x + z]
    for _ in range(n):
        v = f(h[-1])
        if v is None:
            return None
        h.append(x + v)
    return h


def slice_iteration(
    x: Fraction, z: Fraction, f: Step, n: int, start: list[Fraction], k: int
) -> list[Fraction] | None:
    """Apply the equation operator k times to the history `start`."""
    h = list(start)
    for _ in range(k):
        new = [x + z]
        for l in range(n):
            v = f(h[l])
            if v is None:
                return None
            new.append(x + v)
        h = new
    return h


def slice_dep_recursion(x: Fraction, z: Fraction, f: Step, n: int) -> list[Fraction] | None:
    """Solve by increasing rank over the explicit dependency map."""
    dep = {0: []} | {l + 1: [l] for l in range(n)}
    value: dict[int, Fraction] = {}
    for l in range(n + 1):  # rank order: l has rank l + 1
        if not dep[l]:
            value[l] = x + z
        else:
            (prev,) = dep[l]
            v = f(value[prev])
            if v is None:
                return None
            value[l] = x + v
    return [value[l] for l in range(n + 1)]


def prefix_sum(xs: list[Fraction]) -> list[Fraction]:
    """C[l] = xs[l] + sum of all earlier C[m] (unbounded read depth)."""
    c: list[Fraction] = []
    for l, v in enumerate(xs):
        c.append(v + sum(c))
    return c


def window_recurrence(xs: list[Fraction], w: int) -> list[Fraction]:
    """W[l] = xs[l] + the previous w values of W (read depth w)."""
    out: list[Fraction] = []
    for l, v in enumerate(xs):
        out.append(v + sum(out[max(0, l - w):l]))
    return out


def iterate(rule: Callable[[Fraction], Fraction], start: Fraction, k: int) -> list[Fraction]:
    """[t0, ..., tk] with t_{i+1} = rule(t_i)."""
    ts = [start]
    for _ in range(k):
        ts.append(rule(ts[-1]))
    return ts


def longest_defined_chain(dep: dict[str, list[str]], defined: set[str]) -> int:
    """Number of defined addresses in the longest Dep-chain among defined addresses."""

    @lru_cache(maxsize=None)
    def chain(a: str) -> int:
        return 1 + max((chain(b) for b in dep[a] if b in defined), default=0)

    return max((chain(a) for a in defined), default=0)


if __name__ == "__main__":
    X, Z, N = Fraction(2), Fraction(3), 2
    print("fold          ", [str(v) for v in slice_fold(X, Z, lambda h: 2 * h, N)])
    print("prefix_sum    ", [str(v) for v in prefix_sum([Fraction(1)] * 4)])
    print("window 2      ", [str(v) for v in window_recurrence([Fraction(1)] * 4, 2)])
