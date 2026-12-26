"""Numeric equality is exact on leaves and evaluation-based on composites.

Leaves (Integer, FreeNumeric) must never be conflated through a hash collision:
equality is the value for an Integer and ``uid._id`` for a FreeNumeric (the display
``_name`` is ignored, as the ACSet round trip requires). Composites (Addition,
Multiplication, Power) compare by evaluating a hash at the leaves, so ``a*b == b*a``
and ``a + a == 2*a`` hold; that comparison is probabilistic, not structural.
"""
from __future__ import annotations

import data_structure.Term as fd
from data_structure.Numeric import (
    Addition,
    FreeNumeric,
    Integer,
    Multiplication,
    Power,
    division,
)


def _free_with_id(_id: int, name: str | None = None) -> FreeNumeric:
    dn = fd.DynamicName.from_str(name) if name else None
    return FreeNumeric(uid=fd.UID(FreeNumeric, _id, dn))


# --- leaves compare exactly ----------------------------------------------------

def test_integers_that_differ_by_the_old_modulus_are_distinct():
    assert Integer(1) != Integer(65536)
    assert Integer(0) != Integer(65535)
    assert Integer(65535) != Integer(131070)


def test_integer_equality_still_holds_for_equal_values():
    assert Integer(7) == Integer(7)
    assert Integer(-3) == Integer(-3)
    assert Integer(-1) != Integer(1)


def test_free_numerics_compare_by_uid_id_not_by_residue():
    a = FreeNumeric()
    assert a != _free_with_id(a.uid._id + 65535)
    assert a == _free_with_id(a.uid._id)


def test_free_numeric_equality_ignores_display_name():
    # The ACSet CSV round trip serializes `_id` only; a named and an unnamed copy must match.
    named = _free_with_id(12345, 'n')
    unnamed = _free_with_id(12345)
    assert named == unnamed
    assert unnamed == named


def test_free_numeric_is_never_an_integer():
    a = FreeNumeric()
    assert a != Integer(a.uid._id + 12435)
    assert a != Integer(a.uid._id)


# --- structural identities the design relies on ---------------------------------

def test_commutativity_and_repeated_addition_still_hold():
    a, b = FreeNumeric(), FreeNumeric()
    assert a * b == b * a
    assert a + b == b + a
    assert a + a == 2 * a


def test_distinct_free_numerics_remain_distinct_after_arithmetic():
    a, b = FreeNumeric(), FreeNumeric()
    assert a + b != a * b
    assert a * b != a
    assert a + 1 != a


# --- division and powers must distinguish their operands -------------------------

def test_integer_division_distinguishes_denominators():
    assert Integer(6) / Integer(2) != Integer(6) / Integer(3)


def test_free_division_distinguishes_denominators():
    a, b, c = FreeNumeric(), FreeNumeric(), FreeNumeric()
    assert a / b != a / c
    assert a / b == a / b


def test_power_distinguishes_base_and_exponent():
    a, b = FreeNumeric(), FreeNumeric()
    assert Power(a, Integer(2)) != Power(b, Integer(3))
    assert Power(a, Integer(2)) != Power(a, Integer(3))
    assert Power(a, Integer(2)) != Power(b, Integer(2))
    assert Power(a, Integer(2)) == Power(a, Integer(2))


def test_free_exponents_distinguish_too():
    a, k, m = FreeNumeric(), FreeNumeric(), FreeNumeric()
    assert Power(a, k) != Power(a, m)
    assert Power(a, k) == Power(a, k)


def test_division_by_zero_is_constructible_and_comparable():
    # A zero denominator has no inverse; equality must not raise.
    p = division(Integer(1), Integer(0))
    assert p == division(Integer(1), Integer(0))
    assert p != division(Integer(2), Integer(0))


# --- templates use exact equality for their unit tests ---------------------------

def test_addition_template_keeps_a_term_equal_to_the_unit_only_modulo_the_old_modulus():
    a = FreeNumeric()
    s = Addition.template(a, Integer(65535))
    assert isinstance(s, Addition)
    assert len(s.content) == 2


def test_multiplication_template_keeps_a_factor_equal_to_the_unit_only_modulo_the_old_modulus():
    a = FreeNumeric()
    m = Multiplication.template(a, Integer(65536))
    assert isinstance(m, Multiplication)
    assert len(m.content) == 2


def test_power_template_exponent_collisions_do_not_collapse():
    a = FreeNumeric()
    assert a ** 65535 != Integer(1)
    assert isinstance(a ** 65535, Power)
    assert a ** 65536 is not a


def test_power_template_exponent_units_still_collapse():
    a = FreeNumeric()
    assert a ** 0 == Integer(1)
    assert a ** 1 is a
