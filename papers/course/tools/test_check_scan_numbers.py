"""Tests for check_scan_numbers: the numbers quoted in Chapter 6."""
import itertools
import sys
from fractions import Fraction as Fr
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))

from check_scan_numbers import (  # noqa: E402
    iterate,
    longest_defined_chain,
    prefix_sum,
    slice_dep_recursion,
    slice_fold,
    slice_iteration,
    window_recurrence,
)

# Example 1.5 with d = 1, N = 2, X = 2, Z = 3, F(h) = 2h.
X, Z, N = Fr(2), Fr(3), 2


def double(h):
    return 2 * h


MODEL = [Fr(5), Fr(12), Fr(26)]


def test_fold_and_dep_recursion_give_example_1_5():
    assert slice_fold(X, Z, double, N) == MODEL
    assert slice_dep_recursion(X, Z, double, N) == MODEL


def test_iteration_from_zero_start_needs_L_applications():
    zero = [Fr(0)] * 3
    assert slice_iteration(X, Z, double, N, zero, 3) == MODEL


def test_first_iterate_from_zero_start():
    zero = [Fr(0)] * 3
    assert slice_iteration(X, Z, double, N, zero, 1) == [Fr(5), Fr(2), Fr(2)]


def test_iteration_one_short_is_wrong():
    zero = [Fr(0)] * 3
    assert slice_iteration(X, Z, double, N, zero, 2) == [Fr(5), Fr(12), Fr(6)]


def test_every_start_converges_at_L():
    for start in itertools.product([Fr(0), Fr(7), Fr(-4)], repeat=3):
        assert slice_iteration(X, Z, double, N, list(start), 3) == MODEL


def test_longest_chain_example_1_5():
    dep = {"X": [], "Z": [], "H0": ["X", "Z"], "H1": ["X", "H0"], "H2": ["X", "H1"]}
    assert longest_defined_chain(dep, {"H0", "H1", "H2"}) == 3


def test_prefix_sum_is_unbounded_course_of_values():
    assert prefix_sum([Fr(1)] * 4) == [1, 2, 4, 8]


def test_window_two_recurrence():
    assert window_recurrence([Fr(1)] * 4, 2) == [1, 2, 4, 7]


def test_partial_step_is_undefined():
    def f(h):
        return None if h == 5 else 1 / (h - 5)

    assert slice_fold(X, Z, f, N) is None


def test_partial_start_says_nothing():
    # F undefined at 2: the zero start is admissible, the first iterate (5, 2, 2)
    # is not (its step at slice 2 evaluates F(2)), yet the model exists.
    def f(h):
        return None if h == 2 else 2 * h

    zero = [Fr(0)] * 3
    assert slice_iteration(X, Z, f, N, zero, 1) == [5, 2, 2]
    assert slice_iteration(X, Z, f, N, zero, 2) is None
    assert slice_fold(X, Z, f, N) == MODEL


def test_unranked_programs_from_example_5_36():
    # T = X + 2T with X = 3: one model, T = -3, reached only from -3.
    rule = lambda t: 3 + 2 * t  # noqa: E731
    assert iterate(rule, Fr(0), 3) == [0, 3, 9, 21]
    assert iterate(rule, Fr(-3), 3) == [-3, -3, -3, -3]
    # T = T: every start is stationary (every real is a model).
    assert iterate(lambda t: t, Fr(5), 2) == [5, 5, 5]
    # T = T + 1: never stationary (no model).
    assert iterate(lambda t: t + 1, Fr(0), 3) == [0, 1, 2, 3]


def test_defined_address_with_empty_dependencies_has_chain_length_one():
    # r may be 0 there, so the chain number is at most max r + 1, not max r.
    assert longest_defined_chain({"a": []}, {"a"}) == 1
