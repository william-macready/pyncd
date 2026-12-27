"""Public-DSL lowering regressions: each case compiles through TL -> morphism -> torch and
is checked against a value computed by hand or by a plain torch loop, so a lowering that
silently changes the program (rather than failing) is caught."""
from __future__ import annotations

from dataclasses import replace

import pytest
import torch

from data_structure.TensorDSL import Scan, TL, axes, norm_axis, real_axis, relu, normalize, softmax
from data_structure.Numeric import Integer
from data_structure.TensorExpr import IversonConst
from data_structure.TensorLogic import TensorProgram
from torch_compile.torch_compile import ConstructedModule


def _run(tl: TL | TensorProgram, *inputs: torch.Tensor) -> torch.Tensor:
    mod = ConstructedModule.construct(tl.to_morphism())
    out = mod(*inputs)
    return out[0] if isinstance(out, tuple) else out


def _module(tl: TL) -> ConstructedModule:
    return ConstructedModule.construct(tl.to_morphism())


@pytest.mark.parametrize('op', [softmax, normalize])
@pytest.mark.parametrize('mark_last', [False, True], ids=['one_mark', 'two_marks'])
def test_normalization_rejects_non_trailing_norm_axis(op, mark_last):
    x = norm_axis('x', 2)
    j = norm_axis('j', 3) if mark_last else real_axis('j', 3)
    tl = TL()
    with pytest.raises(ValueError, match=r'Y.*x.*trailing'):
        tl.Y[x, j] = op(tl.X[x, j])
        _run(tl.to_program(), torch.ones(2, 3))


@pytest.mark.parametrize('body', ['sum', 'linear', 'scan sum'])
def test_non_trailing_norm_axis_is_rejected_outside_equation_path(body):
    x, j = norm_axis('x', 2), real_axis('j', 3)
    tl = TL()
    with pytest.raises(ValueError, match=r'Y.*x.*trailing'):
        if body == 'scan sum':
            l = real_axis('l', 2)
            tl.Y[x, j, 0] = tl.X[x, j]
            tl.Y[x, j, l + 1] = softmax(tl.Y[x, j, l] + tl.Delta[x, j, l])
            _module(tl)
        elif body == 'linear':
            k = real_axis('k', 4)
            tl.W.linear(j, k)
            tl.Y[x, j] = softmax(tl.W[j, k] * tl.X[x, k])
            _module(tl)
        else:
            tl.Y[x, j] = softmax(tl.A[x, j] + tl.B[x, j])
            _module(tl)


@pytest.mark.parametrize('op', [softmax, normalize])
@pytest.mark.parametrize('axis', [real_axis, norm_axis], ids=['unmarked', 'trailing_mark'])
def test_normalization_over_trailing_axis_is_unchanged(op, axis):
    j, x = real_axis('j', 3), axis('x', 2)
    tl = TL()
    tl.Y[j, x] = op(tl.X[j, x])
    a = torch.ones(3, 2)
    torch.testing.assert_close(_run(tl.to_program(), a), torch.full_like(a, 0.5))


# --- the norm-axis shift rule belongs to softmax only ---------------------------------

_A = torch.tensor([[1.0, 3.0]] * 3)
_C = torch.ones(3)


def test_normalize_does_not_silently_drop_a_term_constant_along_the_norm_axis():
    # Sum-normalisation is not shift invariant: the answer is (A + C) / sum(A + C) = [1/3, 2/3],
    # never A / sum(A) = [.25, .75]. C[j] has no x, so it is broadcast along the norm axis.
    j = real_axis('j', 3)
    x = norm_axis('x', 2)
    tl = TL()
    tl.Y[j, x] = normalize(tl.A[j, x] + tl.C[j])
    shifted = _A + _C[:, None]
    torch.testing.assert_close(_run(tl, _A, _C), shifted / shifted.sum(-1, keepdim=True))


def test_plain_sum_with_a_norm_axis_lhs_does_not_silently_drop_a_term():
    # Before the broadcast this returned A unchanged ([1, 3]) with C silently dropped, then it
    # was refused; the answer is A + C[j] = [2, 4].
    j = real_axis('j', 3)
    x = norm_axis('x', 2)
    tl = TL()
    tl.Y[j, x] = tl.A[j, x] + tl.C[j]
    torch.testing.assert_close(_run(tl, _A, _C), _A + _C[:, None])


def test_normalize_over_terms_that_all_carry_the_norm_axis_is_exact():
    # Nearest legal neighbour: both terms are indexed by the norm axis, so nothing is dropped.
    j = real_axis('j', 3)
    x = norm_axis('x', 2)
    tl = TL()
    tl.Y[j, x] = normalize(tl.A[j, x] + tl.B[j, x])
    b = torch.tensor([[2.0, 2.0]] * 3)
    total = _A + b
    assert torch.allclose(_run(tl, _A, b), total / total.sum(-1, keepdim=True))


def test_softmax_still_ignores_a_term_constant_along_the_norm_axis():
    # The shift identity softmax(f + c) = softmax(f) is the reason the rule exists.
    j = real_axis('j', 3)
    x = norm_axis('x', 2)
    shifted = TL()
    shifted.Y[j, x] = softmax(shifted.A[j, x] + shifted.C[j])
    plain = TL()
    plain.Y[j, x] = softmax(plain.A[j, x])
    assert torch.allclose(_run(shifted, _A, _C), _run(plain, _A))
    assert torch.allclose(_run(plain, _A), torch.softmax(_A, dim=-1))


# --- a scan executes the recurrence it was written with -------------------------------

def _scan_loop(x0: torch.Tensor, step) -> torch.Tensor:
    hs = [x0]
    for l in range(2):
        hs.append(step(hs[-1], l))
    return torch.stack(hs, dim=-1)


def test_scan_state_squared_is_refused_not_collapsed():
    # H[l]*H[l] used to compile as a single read of H and return [[2, 2, 2]] for X = [2] (the
    # recurrence is [[2, 4, 16]]). The scan feeds each state to the step once, so a repeated state
    # factor cannot be wired; it must be refused. Supporting it needs the state passed once per
    # occurrence (Scan + the torch worker); replace this with a value assertion when that lands.
    i, l = real_axis('i', 1), real_axis('l', 2)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.H[i, l] * tl.H[i, l]
    with pytest.raises(NotImplementedError, match='more than once'):
        _module(tl)


def test_scan_state_plus_itself_is_refused():
    i, l = real_axis('i', 1), real_axis('l', 2)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.H[i, l] + tl.H[i, l]
    with pytest.raises(NotImplementedError, match='more than once'):
        _module(tl)


def test_scan_relu_over_a_sum_keeps_the_outer_operator():
    i, l = real_axis('i', 1), real_axis('l', 2)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.H[i, l] + tl.Delta[i, l])
    x = torch.tensor([1.0])
    delta = torch.tensor([[-3.0, 1.0]])
    expected = _scan_loop(x, lambda h, s: torch.relu(h + delta[:, s]))   # [[1, 0, 1]]
    assert torch.allclose(_run(tl, x, delta), expected)


def test_scan_affine_recurrence_still_takes_the_fast_path_and_matches():
    i, l = real_axis('i', 1), real_axis('l', 2)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.H[i, l] + tl.Delta[i, l]
    x = torch.tensor([1.0])
    delta = torch.tensor([[-3.0, 1.0]])
    mod = _module(tl)
    assert any(getattr(m, '_has_affine', False) for m in mod.modules())
    out = mod(x, delta)
    out = out[0] if isinstance(out, tuple) else out
    assert torch.allclose(out, _scan_loop(x, lambda h, s: h + delta[:, s]))  # [[1, -2, -1]]


def test_scan_relu_over_a_product_is_unchanged():
    i, l = real_axis('i', 1), real_axis('l', 2)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.W[i, l] * tl.H[i, l])
    x = torch.tensor([1.0])
    w = torch.tensor([[-3.0, 1.0]])
    assert torch.allclose(_run(tl, x, w), _scan_loop(x, lambda h, s: torch.relu(w[:, s] * h)))


_ZERO = IversonConst(Integer(0))


@pytest.mark.parametrize('op', [softmax, normalize])
@pytest.mark.parametrize('cause', ['no concrete size', 'Unknown Iverson node type'])
def test_unmaterializable_where_is_rejected(op, cause):
    unsized = cause == 'no concrete size'
    x = real_axis('x') if unsized else real_axis('x', 2)
    # A bare int is an unsupported Iverson node even when its axis has a size.
    predicate = (x > _ZERO) if unsized else (x > 0)
    tl = TL()
    tl.Y[x] = op(tl.X[x], where=predicate)
    with pytest.raises(ValueError, match=rf'{op.__name__}.*x.*{cause}') as error:
        _run(tl, torch.ones(2))
    assert isinstance(error.value.__cause__, ValueError)


@pytest.mark.parametrize('op', [softmax, normalize])
def test_sized_where_is_applied(op):
    x = real_axis('x', 2)
    tl = TL()
    tl.Y[x] = op(tl.X[x], where=(x > _ZERO))
    torch.testing.assert_close(_run(tl, torch.ones(2)), torch.tensor([0.0, 1.0]))


# --- addition is n-ary ----------------------------------------------------------------

def test_three_term_sum_adds_every_operand():
    i = real_axis('i', 2)
    tl = TL()
    tl.Y[i] = tl.A[i] + tl.B[i] + tl.C[i]
    out = _run(tl, torch.tensor([1.0, 2.0]), torch.tensor([10.0, 20.0]), torch.tensor([100.0, 200.0]))
    assert out.tolist() == [111.0, 222.0]


def test_two_term_sum_is_unchanged():
    i = real_axis('i', 2)
    tl = TL()
    tl.Y[i] = tl.A[i] + tl.B[i]
    assert _run(tl, torch.tensor([1.0, 2.0]), torch.tensor([10.0, 20.0])).tolist() == [11.0, 22.0]


# --- a negative affine read is refused, not wrapped -----------------------------------

def test_read_before_the_first_cell_is_refused():
    # Y[i] = X[i-1] reads X[-1] at i = 0; it must not wrap to the last element.
    i = real_axis('i', 4)
    tl = TL()
    tl.Y[i] = tl.X[i - 1]
    with pytest.raises(Exception, match=r'(?i)out of range|out-of-range|negative|bounds'):
        _run(tl, torch.tensor([10.0, 20.0, 30.0, 40.0]))


def test_in_range_affine_reads_are_unchanged():
    i = real_axis('i', 3)
    tl = TL()
    tl.Y[i] = tl.X[i + 1]
    assert _run(tl, torch.tensor([10.0, 20.0, 30.0, 40.0])).tolist() == [20.0, 30.0, 40.0]


@pytest.mark.parametrize('op', [softmax, normalize])
@pytest.mark.parametrize('extent', [2, 3], ids=['equal_extent', 'different_extent'])
def test_where_rejects_contracted_axis_even_with_same_name(op, extent):
    q, x, k = real_axis('q', 2), real_axis('x', 2), real_axis('x', extent)
    tl = TL()
    with pytest.raises(ValueError, match=r'x.*LHS.*Y'):
        tl.Y[q, x] = op(tl.Q[q, k] * tl.K[x, k], where=(k > _ZERO))
        _run(tl, torch.ones(2, extent), torch.ones(2, extent))


@pytest.mark.parametrize('op', [softmax, normalize])
def test_causal_where_on_contraction_retains_lhs_shape_and_values(op):
    q, x, k = real_axis('q', 2), real_axis('x', 2), real_axis('k', 3)
    tl = TL()
    tl.Y[q, x] = op(tl.Q[q, k] * tl.K[x, k], where=(x <= q))
    torch.testing.assert_close(
        _run(tl, torch.ones(2, 3), torch.ones(2, 3)),
        torch.tensor([[1.0, 0.0], [0.5, 0.5]]),
    )


# --- a mask aligns by LHS position, wherever the predicate's axes sit -----------------

def _masked_reference(op, x, mask):
    """Plain-torch masked normalization over the trailing dim; `mask` broadcasts against x."""
    if op is softmax:
        return x.masked_fill(~mask, float('-inf')).softmax(dim=-1)
    kept = x * mask
    return kept / kept.sum(dim=-1, keepdim=True).clamp(min=1e-8)


def _arange(*shape):
    # Distinct, positive and asymmetric: a row mask and a column mask give different outputs.
    return torch.arange(1, 1 + torch.Size(shape).numel(), dtype=torch.float32).reshape(shape) ** 0.5


def _mask_case(case):
    """(lhs axes, where predicate, input shape, reference mask) for one predicate placement."""
    if case in ('square_row_mask', 'rect_row_mask'):
        width = 3 if case == 'square_row_mask' else 2
        i, j = real_axis('i', 3), norm_axis('j', width)
        return (i, j), (i > _ZERO), (3, width), (torch.arange(3) > 0)[:, None]
    if case == 'middle_axis_missing':
        a, b, c = real_axis('a', 3), real_axis('b', 2), norm_axis('c', 3)
        rows = torch.arange(3)
        return (a, b, c), (a >= c), (3, 2, 3), (rows[:, None] >= rows[None, :])[:, None, :]
    if case == 'two_axes_missing':
        # Y[a, b, c, d]: a and c are absent from the predicate, so the mask needs
        # size-1 dims at positions 0 and 2, inserted ascending.
        a, b, c, d = real_axis('a', 2), real_axis('b', 3), real_axis('c', 2), norm_axis('d', 3)
        rows = torch.arange(3)
        return (a, b, c, d), (b >= d), (2, 3, 2, 3), (rows[:, None] >= rows[None, :])[None, :, None, :]
    if case == 'trailing_mask_only':
        q, k = real_axis('q', 3), norm_axis('k', 3)
        return (q, k), (k > _ZERO), (3, 3), (torch.arange(3) > 0)[None, :]
    q, k = real_axis('q', 3), norm_axis('k', 3)   # causal
    rows = torch.arange(3)
    return (q, k), (q >= k), (3, 3), rows[:, None] >= rows[None, :]


@pytest.mark.parametrize('op', [softmax, normalize])
@pytest.mark.parametrize('case', ['square_row_mask', 'rect_row_mask', 'middle_axis_missing',
                                  'two_axes_missing', 'trailing_mask_only', 'causal'])
def test_where_mask_aligns_by_lhs_position(op, case):
    lhs, where, shape, mask = _mask_case(case)
    x = _arange(*shape)
    tl = TL()
    tl.Y[lhs] = op(tl.X[lhs], where=where)
    # A fully masked softmax row is NaN in torch; both sides must agree on where.
    torch.testing.assert_close(_run(tl, x), _masked_reference(op, x, mask), equal_nan=True)


@pytest.mark.parametrize('op', [softmax, normalize])
def test_masked_template_broadcasts_over_leading_batch_dims(op):
    # The mask holds one dim per LHS axis, so a score with extra leading dims (a lifted
    # batch) still lines up from the right.
    i, j = real_axis('i', 3), norm_axis('j', 3)
    tl = TL()
    tl.Y[i, j] = op(tl.X[i, j], where=(i > _ZERO))
    template = ConstructedModule.construct(tl.bc_signature().content[-1])
    score = _arange(2, 3, 3)
    expected = _masked_reference(op, score, (torch.arange(3) > 0)[:, None])
    torch.testing.assert_close(template(score), expected, equal_nan=True)


# --- stored-tensor reads preserve distinct equation axes ------------------------------

@pytest.fixture(params=[False, True], ids=['tl', 'tensor_program'])
def stored_tensor_path(request):
    def lower(x, *, fresh=False, permuted=True):
        i, j = axes('i j')
        producer = TL()
        producer.A[i, j] = producer.X[i, j]
        # Lower the equations separately so TL cannot perform the program's merge.
        consumer = TL() if request.param else producer
        if fresh:
            i, j = axes('i j')
        read = consumer.A[j, i] if permuted else consumer.A[i, j]
        if x.shape[0] == x.shape[1]:
            consumer.Y[i] = read
        else:
            consumer.Y[i, j] = read
        if request.param:
            return _run(TensorProgram(producer.to_program().equations
                                      + consumer.to_program().equations), x)
        return _run(producer, x)

    return lower


@pytest.mark.parametrize('width', [3, 2], ids=['column_sums', 'rectangular_transpose'])
def test_permuted_stored_axes_cannot_merge_distinct_indices(stored_tensor_path, width):
    x = torch.arange(3 * width, dtype=torch.float32).reshape(3, width)
    with pytest.raises(ValueError, match=r'intermediate A.*axes i and j'):
        stored_tensor_path(x)


@pytest.mark.parametrize('width', [3, 2], ids=['column_sums', 'rectangular_transpose'])
def test_permuted_stored_read_with_fresh_axes(stored_tensor_path, width):
    x = torch.arange(3 * width, dtype=torch.float32).reshape(3, width)
    expected = x.sum(dim=0) if width == 3 else x.T
    torch.testing.assert_close(stored_tensor_path(x, fresh=True), expected)


def test_stored_read_with_same_axes_in_same_order(stored_tensor_path):
    x = torch.arange(9, dtype=torch.float32).reshape(3, 3)
    torch.testing.assert_close(stored_tensor_path(x, permuted=False), x.sum(dim=1))


@pytest.mark.parametrize('op', [softmax, normalize])
@pytest.mark.parametrize('body', ['sum', 'linear', 'scan sum'])
def test_where_free_body_normalization_is_unchanged(op, body):
    j, x = real_axis('j', 2), real_axis('x', 2)
    tl = TL()
    if body == 'scan sum':
        l = real_axis('l', 2)
        tl.H[x, 0] = tl.X[x]
        tl.H[x, l + 1] = op(tl.H[x, l] + tl.Delta[x, l])
        out = _run(tl, torch.ones(2), torch.ones(2, 2))
    elif body == 'linear':
        tl.W.linear(x, j)
        tl.Y[x] = op(tl.W[x, j] * tl.X[j])
        mod = _module(tl)
        with torch.no_grad():
            for parameter in mod.parameters():
                parameter.fill_(1.0)
        out = mod(torch.ones(2))[0]
    else:
        tl.Y[j, x] = op(tl.A[j, x] + tl.B[j, x])
        out = _run(tl, torch.ones(2, 2), torch.ones(2, 2))
    expected = {
        'sum': torch.full((2, 2), 0.5),
        'linear': torch.full((2,), 0.5),
        'scan sum': torch.tensor([[1.0, 0.5, 0.5]] * 2),
    }
    torch.testing.assert_close(out, expected[body])


@pytest.mark.parametrize('body', ['sum', 'linear'])
def test_relu_on_sum_and_linear_bodies_is_unchanged(body):
    j, x = real_axis('j', 2), real_axis('x', 3)
    tl = TL()
    if body == 'sum':
        tl.Y[j, x] = relu(tl.A[j, x] + tl.B[j, x])
        a, b = _arange(2, 3) - 2.0, _arange(2, 3) - 1.0
        torch.testing.assert_close(_run(tl, a, b), torch.relu(a + b))
    else:
        tl.W.linear(x, j)
        tl.Y[x] = relu(tl.W[x, j] * tl.X[j])
        mod = _module(tl)
        weight = _arange(2, 3) - 1.5
        with torch.no_grad():
            next(mod.parameters()).copy_(weight)
        v = _arange(2)
        torch.testing.assert_close(mod(v)[0], torch.relu(v @ weight))


# --- `where` on a sum, scan-sum or linear body is applied to the equation's LHS axes ----

@pytest.mark.parametrize('op', [softmax, normalize])
@pytest.mark.parametrize('mask', ['norm_axis', 'row', 'both'])
def test_where_on_sum_body_matches_plain_torch(op, mask):
    j, x = real_axis('j', 2), norm_axis('x', 3)
    where = {'norm_axis': x > _ZERO, 'row': j > _ZERO, 'both': (j > _ZERO) & (x > _ZERO)}[mask]
    keep = {'norm_axis': (torch.arange(3) > 0)[None, :],
            'row': (torch.arange(2) > 0)[:, None],
            'both': (torch.arange(2) > 0)[:, None] & (torch.arange(3) > 0)[None, :]}[mask]
    a, b = _arange(2, 3), _arange(2, 3).flip(-1)
    tl = TL()
    tl.Y[j, x] = op(tl.A[j, x] + tl.B[j, x], where=where)
    torch.testing.assert_close(_run(tl, a, b), _masked_reference(op, a + b, keep), equal_nan=True)


@pytest.mark.parametrize('op', [softmax, normalize])
@pytest.mark.parametrize('mask', ['trailing', 'leading'])
def test_where_inside_a_scan_sum_matches_plain_torch(op, mask):
    # The per-step LHS is [j, x]; the iteration axis l is not part of it.
    j, x, l = real_axis('j', 2), norm_axis('x', 3), real_axis('l', 2)
    where, keep = ((x > _ZERO), (torch.arange(3) > 0)[None, :]) if mask == 'trailing' else \
                  ((j > _ZERO), (torch.arange(2) > 0)[:, None])
    tl = TL()
    tl.H[j, x, 0] = tl.X[j, x]
    tl.H[j, x, l + 1] = op(tl.H[j, x, l] + tl.Delta[j, x, l], where=where)
    x0, delta = _arange(2, 3), _arange(2, 3, 2).flip(0)
    expected = _scan_loop(x0, lambda h, s: _masked_reference(op, h + delta[..., s], keep))
    torch.testing.assert_close(_run(tl, x0, delta), expected, equal_nan=True)


@pytest.mark.parametrize('op', [softmax, normalize])
def test_where_inside_a_scan_single_expression_masks_the_step_row(op):
    # A scan whose step body is one expression lowers through _split_nonlinearity, not the sum
    # path. The predicate is over the step axis j; the norm axis x is the axis it does not mention.
    j, x, l = real_axis('j', 2), norm_axis('x', 3), real_axis('l', 2)
    keep = (torch.arange(2) > 0)[:, None]
    tl = TL()
    tl.H[j, x, 0] = tl.X[j, x]
    tl.H[j, x, l + 1] = op(tl.H[j, x, l], where=(j > _ZERO))
    x0 = _arange(2, 3)
    expected = _scan_loop(x0, lambda h, s: _masked_reference(op, h, keep))
    torch.testing.assert_close(_run(tl, x0), expected, equal_nan=True)


@pytest.mark.parametrize('op', [softmax, normalize])
def test_where_over_the_scan_iteration_axis_is_rejected(op):
    x, l = norm_axis('x', 3), real_axis('l', 2)
    tl = TL()
    tl.H[x, 0] = tl.X[x]
    with pytest.raises(ValueError, match=r"l.*not an LHS axis"):
        tl.H[x, l + 1] = op(tl.H[x, l] + tl.Delta[x, l], where=(l > _ZERO))
        _run(tl, torch.ones(3), torch.ones(3, 2))


@pytest.mark.parametrize('op', [softmax, normalize])
@pytest.mark.parametrize('mask', ['trailing', 'batch_row'])
def test_where_on_linear_body_matches_plain_torch(op, mask):
    # batch_row masks the lifted batch axis b, which sits before the norm axis x: x is the
    # axis the predicate does not mention.
    j, x, b = real_axis('j', 2), norm_axis('x', 3), real_axis('b', 2)
    tl = TL()
    tl.W.linear(x, j)
    if mask == 'trailing':
        keep, v = torch.arange(3) > 0, _arange(2)
        tl.Y[x] = op(tl.W[x, j] * tl.X[j], where=(x > _ZERO))
    else:
        keep, v = (torch.arange(2) > 0)[:, None], _arange(2, 2)
        tl.Y[b, x] = op(tl.W[x, j] * tl.X[b, j], where=(b > _ZERO))
    mod = _module(tl)
    weight = _arange(2, 3) - 1.0
    with torch.no_grad():
        next(mod.parameters()).copy_(weight)
    torch.testing.assert_close(mod(v)[0], _masked_reference(op, v @ weight, keep), equal_nan=True)


@pytest.mark.parametrize('op', [softmax, normalize])
@pytest.mark.parametrize('body', ['sum', 'scan_sum', 'scan_single', 'linear'])
def test_where_rejects_unrelated_axis(op, body):
    j, x, k = real_axis('j', 2), norm_axis('x', 3), real_axis('k', 2)
    tl = TL()
    where = k > _ZERO
    with pytest.raises(ValueError, match=r"'k' is not an LHS axis"):
        if body == 'sum':
            tl.Y[j, x] = op(tl.A[j, x] + tl.B[j, x], where=where)
        elif body == 'linear':
            tl.W.linear(x, j)
            tl.Y[x] = op(tl.W[x, j] * tl.X[j], where=where)
        else:
            l = real_axis('l', 2)
            tl.H[j, x, 0] = tl.X[j, x]
            step = tl.H[j, x, l]
            if body == 'scan_sum':
                step = step + tl.Delta[j, x, l]
            tl.H[j, x, l + 1] = op(step, where=where)
        tl.to_morphism()


@pytest.mark.parametrize('op', [softmax, normalize])
def test_where_over_the_scan_single_expression_iteration_axis_is_rejected(op):
    x, l = norm_axis('x', 3), real_axis('l', 2)
    tl = TL()
    tl.H[x, 0] = tl.X[x]
    with pytest.raises(ValueError, match=r"'l' is not an LHS axis"):
        tl.H[x, l + 1] = op(tl.H[x, l], where=(l > _ZERO))
        tl.to_morphism()


@pytest.mark.parametrize('op', [softmax, normalize])
@pytest.mark.parametrize('body', ['sum', 'single'])
def test_scan_where_error_names_the_tensor(op, body):
    j, x, k, l = real_axis('j', 2), norm_axis('x', 3), real_axis('k', 2), real_axis('l', 2)
    tl = TL()
    tl.H[j, x, 0] = tl.X[j, x]
    step = tl.H[j, x, l]
    if body == 'sum':
        step = step + tl.Delta[j, x, l]
    with pytest.raises(ValueError, match=r"'k' is not an LHS axis of equation H$"):
        tl.H[j, x, l + 1] = op(step, where=(k > _ZERO))
        tl.to_morphism()


# --- scatter fill is not a contribution to occupied cells ----------------------------

def test_scatter_sum_rejects_nonzero_fill_at_declaration():
    tl = TL()
    with pytest.raises(ValueError, match='fill would be summed into occupied cells'):
        tl.Y.scatter(fill=-1.0, reduce='sum')


def test_scatter_sum_with_zero_fill_accumulates_only_the_writes():
    i, j = real_axis('i', 2), real_axis('j', 2)
    tl = TL()
    tl.Y.scatter(fill=0.0, reduce='sum')
    tl.Y[i + j] = tl.X[i, j]
    torch.testing.assert_close(_run(tl, torch.ones(2, 2)), torch.tensor([1.0, 2.0, 1.0]))


def test_scatter_without_reduction_fills_only_uncovered_cells():
    i = real_axis('i', 2)
    tl = TL()
    tl.Y.scatter(fill=-1.0)
    tl.Y[2 * i] = tl.X[i]
    torch.testing.assert_close(_run(tl, torch.ones(2)), torch.tensor([1.0, -1.0, 1.0]))


# --- a scan step receives each argument in the slot the step body reads it from ---------
# The step's caller slots follow the body's factor order, so a state term may sit anywhere in
# a sum; an input without the iteration axis l is read whole at every step; a .linear() weight
# is the layer's own parameter and takes no slot. Same-shaped arguments in swapped slots give
# wrong values without an error, so every case checks values against a plain torch loop.

def _call(mod: ConstructedModule, *inputs: torch.Tensor) -> torch.Tensor:
    out = mod(*inputs)
    return out[0] if isinstance(out, tuple) else out


def _set_the_one_weight(mod: ConstructedModule, weight: torch.Tensor) -> None:
    params = list(mod.parameters())
    assert len(params) == 1   # a .linear() weight is one learned parameter, wherever it is read
    with torch.no_grad():
        params[0].copy_(weight)


@pytest.mark.parametrize('op', [softmax, normalize])
@pytest.mark.parametrize('order', ['state_first', 'state_last'])
def test_linear_scan_routes_the_state_wherever_its_term_sits(op, order):
    j, x, l = real_axis('j', 2), norm_axis('x', 3), real_axis('l', 2)
    tl = TL()
    tl.W.linear(x, j)
    tl.H[x, 0] = tl.X[x]
    if order == 'state_first':
        tl.H[x, l + 1] = op(tl.H[x, l] + tl.W[x, j] * tl.G[j, l])
    else:
        tl.H[x, l + 1] = op(tl.W[x, j] * tl.G[j, l] + tl.H[x, l])
    mod = _module(tl)
    weight = _arange(2, 3) - 1.0
    _set_the_one_weight(mod, weight)
    x0, g = _arange(3), _arange(2, 2).flip(0)
    keep = torch.ones(3, dtype=torch.bool)
    expected = _scan_loop(x0, lambda h, s: _masked_reference(op, h + g[:, s] @ weight, keep))
    torch.testing.assert_close(_call(mod, x0, g), expected)


@pytest.mark.parametrize('order', ['state_first', 'state_last'])
def test_scan_state_term_after_a_product_term_reaches_the_state_slot(order):
    i, l = real_axis('i', 3), real_axis('l', 2)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    if order == 'state_first':
        tl.H[i, l + 1] = relu(tl.H[i, l] + tl.A[i, l] * tl.G[i, l])
    else:
        tl.H[i, l + 1] = relu(tl.A[i, l] * tl.G[i, l] + tl.H[i, l])
    x0, a, g = _arange(3), _arange(3, 2) / 3.0, _arange(3, 2).flip(0) - 3.0
    expected = _scan_loop(x0, lambda h, s: torch.relu(h + a[:, s] * g[:, s]))
    torch.testing.assert_close(_run(tl, x0, a, g), expected)


def test_scan_step_reading_one_input_twice_gets_it_in_both_slots():
    i, l = real_axis('i', 3), real_axis('l', 2)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.H[i, l] + tl.G[i, l] + tl.A[i, l] * tl.G[i, l])
    x0, g, a = _arange(3), _arange(3, 2).flip(0) - 2.0, _arange(3, 2) / 3.0
    expected = _scan_loop(x0, lambda h, s: torch.relu(h + g[:, s] + a[:, s] * g[:, s]))
    torch.testing.assert_close(_run(tl, x0, g, a), expected)


@pytest.mark.parametrize('body', ['rnn', 'rnn_linear', 'affine_matrix', 'affine_diag', 'affine_bias'])
def test_scan_reads_a_loop_invariant_input_whole_at_every_step(body):
    # rnn_linear is the neighbour: its invariant weight is a parameter, never a step input.
    x, y, l = real_axis('x', 3), real_axis('y', 3), real_axis('l', 2)
    tl = TL()
    tl.H[x, 0] = tl.X[x]
    x0, g = _arange(3), _arange(3, 2).flip(0) - 2.0
    u, c = _arange(3, 3) / 4.0, _arange(3)
    if body == 'rnn':
        tl.H[x, l + 1] = relu(tl.U[x, y] * tl.H[y, l] + tl.G[x, l])
        inputs, step = (x0, u, g), lambda h, s: torch.relu(u @ h + g[:, s])
    elif body == 'rnn_linear':
        tl.U.linear(y, x)
        tl.H[x, l + 1] = relu(tl.U[x, y] * tl.H[y, l] + tl.G[x, l])
        inputs, step = (x0, g), lambda h, s: torch.relu(h @ u + g[:, s])
    elif body == 'affine_matrix':
        tl.H[x, l + 1] = tl.U[x, y] * tl.H[y, l] + tl.G[x, l]
        inputs, step = (x0, u, g), lambda h, s: u @ h + g[:, s]
    elif body == 'affine_diag':
        tl.H[x, l + 1] = tl.C[x] * tl.H[x, l] + tl.G[x, l]
        inputs, step = (x0, c, g), lambda h, s: c * h + g[:, s]
    else:
        tl.H[x, l + 1] = tl.H[x, l] + tl.C[x]
        inputs, step = (x0, c), lambda h, s: h + c
    mod = _module(tl)
    if body == 'rnn_linear':
        _set_the_one_weight(mod, u)
    # The affine bodies must keep the associative fast path, not dodge it.
    assert any(getattr(m, '_has_affine', False) for m in mod.modules()) == body.startswith('affine')
    torch.testing.assert_close(_call(mod, *inputs), _scan_loop(x0, step))


@pytest.mark.parametrize('body', ['product_before_state', 'two_coefficient_terms', 'invariant',
                                  'l_first'])
def test_coupled_scan_routes_each_step_argument_to_its_slot(body):
    # H and K advance together; the group's caller passes both bases, then H's step inputs in the
    # order its body reads them (K's step reads no input).
    i, l = real_axis('i', 3), real_axis('l', 2)
    h0, k0 = _arange(3), _arange(3).flip(0)
    a, b, c = _arange(3, 2) / 3.0, _arange(3, 2) / 5.0 + 0.1, _arange(3)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.K[i, 0] = tl.Y[i]
    if body == 'product_before_state':
        tl.H[i, l + 1] = relu(tl.A[i, l] * tl.B[i, l] + tl.H[i, l])
        inputs, h_step = (a, b), lambda h, k, s: torch.relu(a[:, s] * b[:, s] + h)
    elif body == 'two_coefficient_terms':
        tl.H[i, l + 1] = tl.A[i, l] * tl.H[i, l] + tl.B[i, l] * tl.K[i, l]
        inputs, h_step = (a, b), lambda h, k, s: a[:, s] * h + b[:, s] * k
    elif body == 'invariant':
        tl.H[i, l + 1] = tl.H[i, l] + tl.C[i]
        inputs, h_step = (c,), lambda h, k, s: h + c
    else:
        tl.H[i, l + 1] = tl.H[i, l] + tl.A[l, i]
        inputs, h_step = (a.T.contiguous(),), lambda h, k, s: h + a[:, s]
    tl.K[i, l + 1] = tl.K[i, l] * tl.H[i, l]
    hs, ks = [h0], [k0]
    for s in range(2):
        hs, ks = hs + [h_step(hs[-1], ks[-1], s)], ks + [ks[-1] * hs[-1]]
    out = _module(tl)(h0, k0, *inputs)
    torch.testing.assert_close(tuple(out), (torch.stack(hs, -1), torch.stack(ks, -1)))


# --- a scan whose step never reads its state is legal: each step's output is the next state --

@pytest.mark.parametrize('op', [softmax, normalize])
@pytest.mark.parametrize('mask', ['none', 'trailing'])
def test_state_free_linear_scan_matches_plain_torch(op, mask):
    j, x, l = real_axis('j', 2), norm_axis('x', 3), real_axis('l', 2)
    keep = torch.arange(3) > 0 if mask == 'trailing' else torch.ones(3, dtype=torch.bool)
    tl = TL()
    tl.W.linear(x, j)
    tl.H[x, 0] = tl.X[x]
    kw = {'where': (x > _ZERO)} if mask == 'trailing' else {}
    tl.H[x, l + 1] = op(tl.W[x, j] * tl.G[j, l], **kw)
    mod = _module(tl)
    weight = _arange(2, 3) - 1.0
    _set_the_one_weight(mod, weight)
    x0, g = _arange(3), _arange(2, 2).flip(0)
    expected = _scan_loop(x0, lambda h, s: _masked_reference(op, g[:, s] @ weight, keep))
    torch.testing.assert_close(_call(mod, x0, g), expected, equal_nan=True)


@pytest.mark.parametrize('op', [softmax, normalize])
def test_state_free_scan_with_a_caller_weight_matches_plain_torch(op):
    j, x, l = real_axis('j', 2), norm_axis('x', 3), real_axis('l', 2)
    tl = TL()
    tl.H[x, 0] = tl.X[x]
    tl.H[x, l + 1] = op(tl.W[x, j] * tl.G[j, l])
    x0, w, g = _arange(3), _arange(3, 2) - 1.0, _arange(2, 2).flip(0)
    keep = torch.ones(3, dtype=torch.bool)
    expected = _scan_loop(x0, lambda h, s: _masked_reference(op, w @ g[:, s], keep))
    torch.testing.assert_close(_run(tl, x0, w, g), expected)


@pytest.mark.parametrize('body', ['step_input', 'invariant_times_step_input'])
def test_state_free_scan_does_not_accumulate_the_previous_state(body):
    i, l = real_axis('i', 3), real_axis('l', 2)
    x0, g, c = _arange(3), _arange(3, 2).flip(0), _arange(3)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    if body == 'step_input':
        tl.H[i, l + 1] = tl.G[i, l]
        inputs, step = (x0, g), lambda h, s: g[:, s]
    else:
        tl.H[i, l + 1] = tl.C[i] * tl.G[i, l]
        inputs, step = (x0, c, g), lambda h, s: c * g[:, s]
    torch.testing.assert_close(_run(tl, *inputs), _scan_loop(x0, step))


# --- the affine fast path reads each coefficient and bias input from its own slot ---------

@pytest.mark.parametrize('where', ['state_coefficient', 'bias'])
def test_linear_weight_in_an_affine_shaped_scan_is_one_parameter(where):
    x, y, l = real_axis('x', 3), real_axis('y', 3), real_axis('l', 2)
    tl = TL()
    tl.W.linear(y, x)
    tl.H[x, 0] = tl.X[x]
    if where == 'state_coefficient':
        tl.H[x, l + 1] = tl.W[x, y] * tl.H[y, l] + tl.G[x, l]
        step = lambda h, s: h @ weight + g[:, s]   # noqa: E731
    else:
        tl.H[x, l + 1] = tl.H[x, l] + tl.W[x, y] * tl.G[y, l]
        step = lambda h, s: h + g[:, s] @ weight   # noqa: E731
    mod = _module(tl)
    weight = _arange(3, 3) / 4.0 - 0.5
    _set_the_one_weight(mod, weight)
    x0, g = _arange(3), _arange(3, 2).flip(0) - 2.0
    torch.testing.assert_close(_call(mod, x0, g), _scan_loop(x0, step))


@pytest.mark.parametrize('body', ['bias_before_coefficient', 'repeated_coefficient',
                                  'two_bias_terms'])
def test_affine_scan_batches_each_input_into_its_slot(body):
    # bias_before_coefficient is the neighbour that passes on main: the coefficient is not the
    # first step input, so reading A from slot 0 would read G.
    i, l = real_axis('i', 3), real_axis('l', 2)
    x0, a, b, g = _arange(3), _arange(3, 2) / 3.0, _arange(3, 2) / 5.0 + 0.1, _arange(3, 2).flip(0)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    if body == 'bias_before_coefficient':
        tl.H[i, l + 1] = tl.G[i, l] + tl.A[i, l] * tl.H[i, l]
        inputs, step = (x0, g, a), lambda h, s: g[:, s] + a[:, s] * h
    elif body == 'repeated_coefficient':
        tl.H[i, l + 1] = tl.A[i, l] * tl.H[i, l] + tl.A[i, l] * tl.G[i, l]
        inputs, step = (x0, a, g), lambda h, s: a[:, s] * h + a[:, s] * g[:, s]
    else:
        tl.H[i, l + 1] = tl.H[i, l] + tl.B[i, l] * tl.G[i, l] + tl.A[i, l]
        inputs, step = (x0, b, g, a), lambda h, s: h + b[:, s] * g[:, s] + a[:, s]
    mod = _module(tl)
    assert any(getattr(m, '_has_affine', False) for m in mod.modules())
    torch.testing.assert_close(_call(mod, *inputs), _scan_loop(x0, step))


# --- a scan slices each step input at one position of the iteration axis -------------------

@pytest.mark.parametrize('body', ['sequential', 'affine', 'coupled', 'with_and_without_l'])
def test_scan_input_read_with_the_iteration_axis_at_two_positions_is_rejected(body):
    # Every read of G would be fed the slice taken at the first read's position of l, so
    # G[i, l] + G[l, i] would compute G[:, s] + G[:, s].  Square G keeps both reads well-typed.
    i, m, l = real_axis('i', 4), real_axis('m', 4), real_axis('l', 4)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    with pytest.raises(ValueError, match=r"Scan 'H' reads input 'G' .*same position"):
        if body == 'sequential':
            tl.H[i, l + 1] = relu(tl.H[i, l] + tl.G[i, l] + tl.G[l, i])
        elif body == 'affine':
            tl.H[i, l + 1] = tl.G[i, l] * tl.H[i, l] + tl.G[l, i]
        elif body == 'coupled':
            tl.K[i, 0] = tl.Y[i]
            tl.H[i, l + 1] = tl.H[i, l] + tl.G[i, l] + tl.G[l, i] * tl.K[i, l]
            tl.K[i, l + 1] = tl.K[i, l] * tl.H[i, l]
        else:
            tl.H[i, l + 1] = relu(tl.H[i, l] + tl.G[i, l] + tl.G[i, m] * tl.V[m])
        tl.to_morphism()


@pytest.mark.parametrize('body', ['invariant_twice', 'coupled_l_first_twice'])
def test_scan_input_read_twice_at_one_iteration_axis_position_is_legal(body):
    # Neighbours of the rejection above: both reads agree on where l sits (or both omit it).
    i, l = real_axis('i', 3), real_axis('l', 2)
    x0, k0, c, g = _arange(3), _arange(3).flip(0), _arange(3) / 3.0, _arange(2, 3) / 5.0 - 0.5
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    if body == 'invariant_twice':
        tl.H[i, l + 1] = relu(tl.H[i, l] + tl.C[i] + tl.C[i] * tl.G[l, i])
        expected = _scan_loop(x0, lambda h, s: torch.relu(h + c + c * g[s]))
        torch.testing.assert_close(_run(tl, x0, c, g), expected)
        return
    tl.K[i, 0] = tl.Y[i]
    tl.H[i, l + 1] = tl.H[i, l] + tl.G[l, i] * tl.G[l, i] * tl.K[i, l]
    tl.K[i, l + 1] = tl.K[i, l] * tl.H[i, l]
    hs, ks = [x0], [k0]
    for s in range(2):
        hs, ks = hs + [hs[-1] + g[s] * g[s] * ks[-1]], ks + [ks[-1] * hs[-1]]
    out = _module(tl)(x0, k0, g, g)
    torch.testing.assert_close(tuple(out), (torch.stack(hs, -1), torch.stack(ks, -1)))


# --- the state proxy name is reserved inside a scan step ----------------------------------

@pytest.mark.parametrize('body', ['uncoupled', 'coupled_other_state'])
def test_scan_input_named_like_the_state_proxy_is_rejected(body):
    # The step reads state H as H_state, so a user tensor H_state would be fed the state:
    # relu(h + H_state) would compute relu(h + h).
    i, l = real_axis('i', 3), real_axis('l', 2)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    with pytest.raises(ValueError, match=r"Tensor 'H_state' .*state of scan 'H'"):
        if body == 'uncoupled':
            tl.H[i, l + 1] = relu(tl.H[i, l] + tl.H_state[i, l])
        else:
            tl.K[i, 0] = tl.Y[i]
            tl.H[i, l + 1] = tl.H[i, l] * tl.K[i, l]
            tl.K[i, l + 1] = tl.K[i, l] + tl.H_state[i, l]
        tl.to_morphism()


def test_scan_input_named_near_the_state_proxy_is_a_step_input():
    i, l = real_axis('i', 3), real_axis('l', 2)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.H[i, l] + tl.H_state2[i, l])
    x0, g = _arange(3), _arange(3, 2).flip(0) - 3.0
    torch.testing.assert_close(_run(tl, x0, g), _scan_loop(x0, lambda h, s: torch.relu(h + g[:, s])))


def test_scan_base_input_named_like_the_state_proxy_is_rejected():
    i, l = real_axis('i', 3), real_axis('l', 2)
    tl = TL()
    tl.H[i, 0] = tl.H_state[i]
    tl.H[i, l + 1] = relu(tl.H[i, l] + tl.G[i, l])
    with pytest.raises(ValueError, match=r"Tensor 'H_state'.*state of scan 'H'.*base"):
        tl.to_morphism()


def test_scan_base_input_named_near_the_state_proxy_is_legal():
    i, l = real_axis('i', 3), real_axis('l', 2)
    tl = TL()
    tl.H[i, 0] = tl.H_state2[i]
    tl.H[i, l + 1] = relu(tl.H[i, l] + tl.G[i, l])
    x0, g = _arange(3), _arange(3, 2) - 2
    torch.testing.assert_close(_run(tl, x0, g), _scan_loop(x0, lambda h, s: torch.relu(h + g[:, s])))


def test_scan_iverson_factor_over_the_iteration_axis_is_rejected():
    i, l = real_axis('i', 3), real_axis('l', 4)
    zero = IversonConst(Integer(0))
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.H[i, l] + (l > zero) * tl.G[i, l]
    with pytest.raises(ValueError, match=r"Scan 'H'.*Iverson factor over the iteration axis"):
        tl.to_morphism()


def test_scan_iverson_factor_over_a_state_axis_is_legal():
    i, l = real_axis('i', 3), real_axis('l', 2)
    zero = IversonConst(Integer(0))
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.H[i, l] + (i > zero) * tl.G[i, l]
    x0, g = _arange(3), _arange(3, 2) + 1
    mask = torch.arange(3) > 0
    torch.testing.assert_close(_run(tl, x0, g), _scan_loop(x0, lambda h, s: h + mask * g[:, s]))


def test_scan_transposed_state_read_preserves_the_transpose():
    i, k, l = real_axis('i', 3), real_axis('k', 3), real_axis('l', 4)
    tl = TL()
    tl.H[i, k, 0] = tl.X[i, k]
    tl.H[i, k, l + 1] = tl.H[k, i, l] + tl.G[i, k, l]
    rng = torch.Generator().manual_seed(601)
    x0 = torch.randn(3, 3, generator=rng)
    g = torch.randn(3, 3, 4, generator=rng)
    history = [x0]
    for delta in g.unbind(-1):
        history.append(history[-1].T + delta)
    torch.testing.assert_close(_run(tl, x0, g), torch.stack(history, dim=-1))


def test_scan_contracted_state_axis_keeps_the_affine_fast_path():
    i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', 2)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.A[i, j, l] * tl.H[j, l]
    x0 = _arange(3) + 1
    a = _arange(3, 3, 2) / 16
    mod = _module(tl)
    assert any(getattr(m, '_has_affine', False) for m in mod.modules())
    torch.testing.assert_close(_call(mod, x0, a), _scan_loop(x0, lambda h, s: a[..., s] @ h))


def test_scan_recur_runs_the_prebuilt_step_from_the_base_equation():
    x, l = real_axis('x', 3), real_axis('l', 2)
    step = TL()
    step.Y[x] = relu(step.S[x])
    tl = TL()
    tl.H[x, 0] = tl.X[x] * tl.C[x]
    tl.H.recur(l, step.to_morphism())
    x0, c = _arange(3) - 2, _arange(3) + 1
    torch.testing.assert_close(_run(tl, x0, c), _scan_loop(x0 * c, lambda h, s: torch.relu(h)))


def test_scan_recur_prebuilt_linear_step_uses_one_parameter():
    x, y, l = real_axis('x', 3), real_axis('y', 3), real_axis('l', 2)
    step = TL()
    step.W.linear(x, y)
    step.Y[x] = relu(step.W[x, y] * step.S[y])
    tl = TL()
    tl.H[x, 0] = tl.X[x]
    tl.H.recur(l, step.to_morphism())
    x0, weight = _arange(3) + 1, _arange(3, 3) / 8
    mod = _module(tl)
    _set_the_one_weight(mod, weight)
    torch.testing.assert_close(_call(mod, x0), _scan_loop(x0, lambda h, s: torch.relu(h @ weight)))


@pytest.mark.parametrize('route_count', [None, 0, 1], ids=['recorded', 'empty', 'short'])
def test_coupled_scan_requires_step_args_per_step_module(route_count):
    i, l = real_axis('i', 3), real_axis('l', 2)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.K[i, 0] = tl.Y[i]
    tl.H[i, l + 1] = tl.K[i, l]
    tl.K[i, l + 1] = tl.H[i, l]
    scan = tl.to_morphism()
    assert isinstance(scan, Scan)
    x, y = _arange(3), _arange(3) + 2
    if route_count is None:
        mod = ConstructedModule.construct(scan)
        hs, ks = [x], [y]
        for _ in range(2):
            hs, ks = hs + [ks[-1]], ks + [hs[-1]]
        torch.testing.assert_close(mod(x, y), (torch.stack(hs, -1), torch.stack(ks, -1)))
    else:
        with pytest.raises(ValueError, match=r'coupled Scan must record step_args per step module'):
            ConstructedModule.construct(replace(scan, step_args=scan.step_args[:route_count]))


def test_scan_base_reading_one_input_twice_gets_it_in_both_slots():
    i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL()
    tl.H[i, 0] = tl.X[i] * tl.X[i]
    tl.H[i, l + 1] = relu(tl.H[i, l] + tl.G[i, l])
    rng = torch.Generator().manual_seed(46)
    x, g = torch.randn(3, generator=rng), torch.randn(3, 4, generator=rng)
    hs = [x * x]
    for delta in g.unbind(-1):
        hs.append(torch.relu(hs[-1] + delta))
    torch.testing.assert_close(_run(tl, x, g), torch.stack(hs, -1))


def test_coupled_scan_base_reading_one_input_twice_gets_it_in_both_slots():
    i, l = real_axis('i', 3), real_axis('l', 2)
    tl = TL()
    tl.H[i, 0] = tl.X[i] * tl.X[i]
    tl.K[i, 0] = tl.Y[i]
    tl.H[i, l + 1] = relu(tl.H[i, l] + tl.G[i, l])
    tl.K[i, l + 1] = tl.K[i, l] * tl.H[i, l]
    x, y, g = _arange(3) - 2, _arange(3) + 1, _arange(3, 2) - 1
    hs, ks = [x * x], [y]
    for delta in g.unbind(-1):
        hs, ks = hs + [torch.relu(hs[-1] + delta)], ks + [ks[-1] * hs[-1]]
    torch.testing.assert_close(_module(tl)(x, y, g), (torch.stack(hs, -1), torch.stack(ks, -1)))


# --- the affine scan fast path covers every legal state/coefficient role layout -------------
#
# Each case is a recurrence H[l+1] = A_l . H[l] + b_l, run through the compiled module and a
# plain-torch loop.  Sizes: i = j = 3, k = m = 2, b = 4, and 5 steps, so a step count never lines
# up with a state size and an unbroadcast axis errors instead of passing.  The id names the role
# layout; a case without "(failed before)" already took the fast path before the roles existed
# (the nearest legal neighbours) and must keep it.

_STEPS = 5
_AFFINE_CASES: dict[str, tuple] = {}


def _affine_case(neighbour: bool = False):
    def register(build):
        _AFFINE_CASES[build.__name__.removeprefix('_case_')] = (build, neighbour)
        return build
    return register


def _randn(seed):
    g = torch.Generator().manual_seed(seed)
    return lambda *shape: torch.randn(*shape, generator=g)


def _recurrence(h0: torch.Tensor, step) -> torch.Tensor:
    hs = [h0]
    for s in range(_STEPS):
        hs.append(step(hs[-1], s))
    return torch.stack(hs, dim=-1)


_ein = torch.einsum
_LOWER = torch.tril(torch.ones(3, 3), -1)
_MASK = (torch.arange(3) > 0).float()


@_affine_case(neighbour=True)
def _case_rank0_state():
    R = _randn(1)
    k, l = real_axis('k', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[0] = tl.V[k] * tl.W[k]
    tl.H[l + 1] = tl.a[l] * tl.H[l] + tl.c[l]
    return tl, [R(3), R(3), R(_STEPS) * .8, R(_STEPS)], \
        lambda V, W, a, c: _recurrence(V @ W, lambda h, s: a[s] * h + c[s])


@_affine_case(neighbour=True)
def _case_shared_diagonal():
    R = _randn(2)
    i, l = real_axis('i', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[i, l] * tl.H[i, l] + tl.b[i, l]
    return tl, [R(3), R(3, _STEPS) * .8, R(3, _STEPS)], \
        lambda X, a, b: _recurrence(X, lambda h, s: a[:, s] * h + b[:, s])


@_affine_case()  # corpus u18_affine_scalar_coef: the coefficient lacks the state axis
def _case_free_axis_scalar_coefficient():
    R = _randn(3)
    i, l = real_axis('i', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[l] * tl.H[i, l] + tl.b[i, l]
    return tl, [R(3), R(_STEPS) * .8, R(3, _STEPS)], \
        lambda X, a, b: _recurrence(X, lambda h, s: a[s] * h + b[:, s])


@_affine_case(neighbour=True)
def _case_invariant_vector():
    R = _randn(4)
    i, l = real_axis('i', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[i] * tl.H[i, l] + tl.b[i, l]
    return tl, [R(3), R(3) * .8, R(3, _STEPS)], \
        lambda X, a, b: _recurrence(X, lambda h, s: a * h + b[:, s])


@_affine_case(neighbour=True)
def _case_rank2_diagonal():
    R = _randn(5)
    i, k, l = real_axis('i', 3), real_axis('k', 2), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, k, 0] = tl.X[i, k]
    tl.H[i, k, l + 1] = tl.a[i, k, l] * tl.H[i, k, l] + tl.G[i, k, l]
    return tl, [R(3, 2), R(3, 2, _STEPS) * .8, R(3, 2, _STEPS)], \
        lambda X, a, G: _recurrence(X, lambda h, s: a[..., s] * h + G[..., s])


@_affine_case()  # corpus t03_affine_rank2_state_matrix_left: a free axis beside a paired one
def _case_free_axis_beside_matrix():
    R = _randn(6)
    i, j, k, l = real_axis('i', 3), real_axis('j', 3), real_axis('k', 2), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, k, 0] = tl.X[i, k]
    tl.H[i, k, l + 1] = tl.A[i, j] * tl.H[j, k, l] + tl.G[i, k, l]
    return tl, [R(3, 2), R(3, 3) * .5, R(3, 2, _STEPS)], \
        lambda X, A, G: _recurrence(X, lambda h, s: A @ h + G[..., s])


@_affine_case()  # corpus u24_rank2_state_batch_matrix: the free axis comes first
def _case_free_axis_before_matrix():
    R = _randn(7)
    b, i, j, l = real_axis('b', 2), real_axis('i', 3), real_axis('j', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[b, i, 0] = tl.X[b, i]
    tl.H[b, i, l + 1] = tl.A[i, j] * tl.H[b, j, l] + tl.G[b, i, l]
    return tl, [R(2, 3), R(3, 3) * .5, R(2, 3, _STEPS)], \
        lambda X, A, G: _recurrence(X, lambda h, s: h @ A.T + G[..., s])


@_affine_case()  # corpus v26_affine_batch_coef_missing_axis
def _case_free_axis_before_shared_diagonal():
    R = _randn(8)
    b, i, l = real_axis('b', 2), real_axis('i', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[b, i, 0] = tl.X[b, i]
    tl.H[b, i, l + 1] = tl.a[i, l] * tl.H[b, i, l] + tl.G[b, i, l]
    return tl, [R(2, 3), R(3, _STEPS), R(2, 3, _STEPS)], \
        lambda X, a, G: _recurrence(X, lambda h, s: a[:, s] * h + G[..., s])


@_affine_case()  # A has rank 3 or more: the combine's two-index einsum cannot take it
def _case_shared_beside_paired():
    R = _randn(9)
    b, i, j, l = real_axis('b', 4), real_axis('i', 3), real_axis('j', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[b, i, 0] = tl.X[b, i]
    tl.H[b, i, l + 1] = tl.A[b, i, j, l] * tl.H[b, j, l] + tl.G[b, i, l]
    return tl, [R(4, 3), R(4, 3, 3, _STEPS) * .5, R(4, 3, _STEPS)], \
        lambda X, A, G: _recurrence(X, lambda h, s: _ein('bij,bj->bi', A[..., s], h) + G[..., s])


@_affine_case()
def _case_paired_then_shared():
    R = _randn(10)
    i, j, k, l = real_axis('i', 3), real_axis('j', 3), real_axis('k', 2), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, k, 0] = tl.X[i, k]
    tl.H[i, k, l + 1] = tl.A[i, k, j] * tl.H[j, k, l] + tl.G[i, k, l]
    return tl, [R(3, 2), R(3, 2, 3) * .5, R(3, 2, _STEPS)], \
        lambda X, A, G: _recurrence(X, lambda h, s: _ein('ikj,jk->ik', A, h) + G[..., s])


@_affine_case()
def _case_two_paired_positions():
    R = _randn(11)
    i, j, k, m, l = (real_axis(n, s) for n, s in
                     (('i', 3), ('j', 3), ('k', 2), ('m', 2), ('l', _STEPS)))
    tl = TL()
    tl.H[i, k, 0] = tl.X[i, k]
    tl.H[i, k, l + 1] = tl.A[i, k, j, m, l] * tl.H[j, m, l] + tl.G[i, k, l]
    return tl, [R(3, 2), R(3, 2, 3, 2, _STEPS) * .3, R(3, 2, _STEPS)], \
        lambda X, A, G: _recurrence(X, lambda h, s: _ein('ikjm,jm->ik', A[..., s], h) + G[..., s])


@_affine_case(neighbour=True)
def _case_iverson_beside_tensor():
    R = _randn(12)
    i, l = real_axis('i', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = (i > _ZERO) * tl.a[i, l] * tl.H[i, l] + tl.G[i, l]
    return tl, [R(3), R(3, _STEPS) * .8, R(3, _STEPS)], \
        lambda X, a, G: _recurrence(X, lambda h, s: _MASK * a[:, s] * h + G[:, s])


@_affine_case()  # corpus v09_iverson_in_coefficient: no tensor factor, so A has no input to size it
def _case_iverson_only_coefficient():
    R = _randn(13)
    i, l = real_axis('i', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = (i > _ZERO) * tl.H[i, l] + tl.G[i, l]
    return tl, [R(3), R(3, _STEPS)], lambda X, G: _recurrence(X, lambda h, s: _MASK * h + G[:, s])


@_affine_case()  # the coefficient carries the out axis only: the in axis is summed on its own
def _case_row_coefficient():
    R = _randn(14)
    i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.c[i, l] * tl.H[j, l] + tl.b[i, l]
    return tl, [R(3) * .3, R(3, _STEPS) * .5, R(3, _STEPS)], \
        lambda X, c, b: _recurrence(X, lambda h, s: c[:, s] * h.sum() + b[:, s])


@_affine_case(neighbour=True)
def _case_invariant_matrix():
    R = _randn(15)
    i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.A[i, j] * tl.H[j, l] + tl.G[i, l]
    return tl, [R(3), R(3, 3) * .5, R(3, _STEPS)], \
        lambda X, A, G: _recurrence(X, lambda h, s: A @ h + G[:, s])


@_affine_case(neighbour=True)
def _case_time_varying_matrix():
    R = _randn(16)
    i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.A[i, j, l] * tl.H[j, l] + tl.G[i, l]
    return tl, [R(3), R(3, 3, _STEPS) * .5, R(3, _STEPS)], \
        lambda X, A, G: _recurrence(X, lambda h, s: A[..., s] @ h + G[:, s])


@_affine_case(neighbour=True)
def _case_no_bias_diagonal():
    R = _randn(17)
    i, l = real_axis('i', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[i, l] * tl.H[i, l]
    return tl, [R(3), R(3, _STEPS) * .8], lambda X, a: _recurrence(X, lambda h, s: a[:, s] * h)


@_affine_case(neighbour=True)
def _case_no_bias_matrix():
    R = _randn(18)
    i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.A[i, j, l] * tl.H[j, l]
    return tl, [R(3), R(3, 3, _STEPS) * .5], lambda X, A: _recurrence(X, lambda h, s: A[..., s] @ h)


@_affine_case()
def _case_shared_free_paired():
    R = _randn(19)
    b, i, j, k, l = (real_axis(n, s) for n, s in
                     (('b', 4), ('i', 3), ('j', 3), ('k', 2), ('l', _STEPS)))
    tl = TL()
    tl.H[b, i, k, 0] = tl.X[b, i, k]
    tl.H[b, i, k, l + 1] = tl.A[b, i, j] * tl.H[b, j, k, l] + tl.G[b, i, k, l]
    return tl, [R(4, 3, 2), R(4, 3, 3) * .5, R(4, 3, 2, _STEPS)], \
        lambda X, A, G: _recurrence(X, lambda h, s: _ein('bij,bjk->bik', A, h) + G[..., s])


@_affine_case()
def _case_free_before_paired_with_scalar():
    R = _randn(20)
    i, j, k, l = real_axis('i', 3), real_axis('j', 3), real_axis('k', 2), real_axis('l', _STEPS)
    tl = TL()
    tl.H[k, i, 0] = tl.X[k, i]
    tl.H[k, i, l + 1] = tl.a[l] * tl.A[i, j] * tl.H[k, j, l] + tl.G[k, i, l]
    return tl, [R(2, 3), R(_STEPS) * .8, R(3, 3) * .5, R(2, 3, _STEPS)], \
        lambda X, a, A, G: _recurrence(X, lambda h, s: a[s] * _ein('ij,kj->ki', A, h) + G[..., s])


@_affine_case()  # an Iverson-only coefficient over a paired out/in pair
def _case_iverson_only_paired_pair():
    R = _randn(21)
    i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = (j > _ZERO) * tl.c[i] * tl.H[j, l] + tl.G[i, l]
    return tl, [R(3) * .3, R(3) * .5, R(3, _STEPS)], \
        lambda X, c, G: _recurrence(X, lambda h, s: c * (_MASK @ h) + G[:, s])


@_affine_case()
def _case_iverson_only_rank2_diagonal():
    R = _randn(22)
    i, k, l = real_axis('i', 3), real_axis('k', 2), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, k, 0] = tl.X[i, k]
    tl.H[i, k, l + 1] = (k > _ZERO) * tl.H[i, k, l] + tl.G[i, k, l]
    keep = (torch.arange(2) > 0).float()
    return tl, [R(3, 2), R(3, 2, _STEPS)], \
        lambda X, G: _recurrence(X, lambda h, s: keep * h + G[..., s])


@_affine_case()  # an Iverson-only coefficient whose out and in axes differ: strictly lower triangle
def _case_iverson_only_lower_triangle():
    R = _randn(23)
    i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = (i > j) * tl.H[j, l] + tl.G[i, l]
    return tl, [R(3), R(3, _STEPS)], lambda X, G: _recurrence(X, lambda h, s: _LOWER @ h + G[:, s])


@_affine_case()  # H[j, j] reads one in axis twice: the diagonal of the state
def _case_repeated_in_axis():
    R = _randn(24)
    i, j, k, l = real_axis('i', 3), real_axis('j', 3), real_axis('k', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, k, 0] = tl.X[i, k]
    tl.H[i, k, l + 1] = tl.A[i, k, j] * tl.H[j, j, l] + tl.G[i, k, l]
    return tl, [R(3, 3), R(3, 3, 3) * .3, R(3, 3, _STEPS)], \
        lambda X, A, G: _recurrence(
            X, lambda h, s: _ein('ikj,j->ik', A, torch.diagonal(h)) + G[..., s])


@_affine_case()  # a bias term with no state axis is broadcast along it
def _case_bias_lacking_the_state_axis():
    R = _randn(25)
    i, l = real_axis('i', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[i, l] * tl.H[i, l] + tl.s[l]
    return tl, [R(3), R(3, _STEPS) * .8, R(_STEPS)], \
        lambda X, a, s: _recurrence(X, lambda h, st: a[:, st] * h + s[st])


@_affine_case()
def _case_matrix_with_a_bias_lacking_the_state_axis():
    R = _randn(26)
    i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.A[i, j] * tl.H[j, l] + tl.s[l]
    return tl, [R(3), R(3, 3) * .5, R(_STEPS)], \
        lambda X, A, s: _recurrence(X, lambda h, st: A @ h + s[st])


def _affine_params():
    return [pytest.param(build, id=name + ('' if neighbour else ' (failed before)'))
            for name, (build, neighbour) in _AFFINE_CASES.items()]


@pytest.mark.parametrize('build', _affine_params())
def test_affine_scan_takes_the_fast_path_and_matches_a_plain_loop(build):
    tl, inputs, reference = build()
    mod = _module(tl)
    assert any(getattr(m, '_has_affine', False) for m in mod.modules())
    xs = [t.clone().requires_grad_(True) for t in inputs]
    ys = [t.clone().requires_grad_(True) for t in inputs]
    out, want = mod(*xs), reference(*ys)
    out = out[0] if isinstance(out, tuple) else out
    torch.testing.assert_close(out, want, atol=1e-4, rtol=1e-4)
    w = torch.randn(out.shape, generator=torch.Generator().manual_seed(7))
    got_grads = torch.autograd.grad((out * w).sum(), xs, allow_unused=True)
    want_grads = torch.autograd.grad((want * w).sum(), ys, allow_unused=True)
    for g, wg in zip(got_grads, want_grads):
        assert (g is None) == (wg is None)
        if g is not None:
            torch.testing.assert_close(g, wg, atol=1e-4, rtol=1e-4)


# A program the sequential step refuses: the fast path must not accept it, so it reports the
# very error the loop does (a recognised role layout must not turn a refusal into a value).

def _refused_state_read_of_the_wrong_rank():
    i, j, k, l = real_axis('i', 3), real_axis('j', 3), real_axis('k', 2), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.A[i, j, k] * tl.H[j, k, l] + tl.b[i, l]
    return tl, [torch.randn(3), torch.randn(3, 3, 2), torch.randn(3, _STEPS)]


def _outcome(build_module, inputs):
    try:
        build_module()(*inputs)
    except Exception as e:  # noqa: BLE001 - the message is what is compared
        return f'{type(e).__name__}: {str(e)[:60]}'
    return 'VALUE'


def test_affine_scan_refuses_what_the_sequential_step_refuses(monkeypatch):
    inputs = _refused_state_read_of_the_wrong_rank()[1]
    got = _outcome(lambda: _module(_refused_state_read_of_the_wrong_rank()[0]), inputs)
    with monkeypatch.context() as m:
        m.setattr(TL, '_recognize_affine', lambda *a, **k: None)
        want = _outcome(lambda: _module(_refused_state_read_of_the_wrong_rank()[0]), inputs)
    assert want != 'VALUE'
    assert got == want


# --- a sum term that lacks an output axis is broadcast along it --------------------------------
#
# `Y[i] := a[j]*X[j] + b[i]`: the first term contracts j and has no i, so the same value is added
# at every i (the Lean evaluator's per-term Einstein scoping, and the JAX affine reference, give
# the same numbers).  Sizes differ per axis so a broadcast placed on the wrong axis errors.

_BROADCAST_CASES: dict[str, tuple] = {}


def _broadcast_case(build):
    _BROADCAST_CASES[build.__name__.removeprefix('_bcast_')] = build
    return build


@_broadcast_case
def _bcast_sum_with_a_contracted_term():
    R = _randn(30)
    i, j = real_axis('i', 3), real_axis('j', 5)
    tl = TL()
    tl.Y[i] = tl.a[j] * tl.X[j] + tl.b[i]
    return tl, [R(5), R(5), R(3)], lambda a, X, b: (a * X).sum() + b


@_broadcast_case
def _bcast_single_term_without_the_output_axis():
    R = _randn(31)
    i, j = real_axis('i', 3), real_axis('j', 5)
    tl = TL()
    tl.Y[i] = tl.a[j] * tl.X[j]
    return tl, [R(5), R(5)], lambda a, X: (a * X).sum().expand(3)


@_broadcast_case
def _bcast_middle_axis_missing():
    R = _randn(32)
    i, k, m = real_axis('i', 3), real_axis('k', 2), real_axis('m', 4)
    tl = TL()
    tl.Y[i, k, m] = tl.P[i, m] + tl.Q[i, k, m]
    return tl, [R(3, 4), R(3, 2, 4)], lambda P, Q: P[:, None, :] + Q


@_broadcast_case
def _bcast_two_axes_missing():
    R = _randn(33)
    i, k, j = real_axis('i', 3), real_axis('k', 2), real_axis('j', 5)
    tl = TL()
    tl.Y[i, k] = tl.a[j] * tl.X[j] + tl.B[i, k]
    return tl, [R(5), R(5), R(3, 2)], lambda a, X, B: (a * X).sum() + B


@_broadcast_case
def _bcast_scan_state_term_without_the_output_axis():
    R = _randn(34)
    i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[j, l] * tl.H[j, l] + tl.b[i, l]
    return tl, [R(3), R(3, _STEPS) * .3, R(3, _STEPS)], \
        lambda X, a, b: _recurrence(X, lambda h, s: (a[:, s] * h).sum() + b[:, s])


@_broadcast_case
def _bcast_scan_state_sum_without_the_output_axis():
    R = _randn(35)
    i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', _STEPS)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.H[j, l] + tl.b[i, l]
    return tl, [R(3), R(3, _STEPS)], lambda X, b: _recurrence(X, lambda h, s: h.sum() + b[:, s])


@pytest.mark.parametrize('build', _BROADCAST_CASES.values(), ids=_BROADCAST_CASES.keys())
def test_a_sum_term_lacking_an_output_axis_is_broadcast(build):
    tl, inputs, reference = build()
    xs = [t.clone().requires_grad_(True) for t in inputs]
    ys = [t.clone().requires_grad_(True) for t in inputs]
    out, want = _module(tl)(*xs), reference(*ys)
    out = out[0] if isinstance(out, tuple) else out
    torch.testing.assert_close(out, want, atol=1e-4, rtol=1e-4)
    w = torch.randn(out.shape, generator=torch.Generator().manual_seed(7))
    got_grads = torch.autograd.grad((out * w).sum(), xs, allow_unused=True)
    want_grads = torch.autograd.grad((want * w).sum(), ys, allow_unused=True)
    for g, wg in zip(got_grads, want_grads):
        torch.testing.assert_close(g, wg, atol=1e-4, rtol=1e-4)


def test_a_broadcast_counts_its_axis_from_the_end_under_leading_batch_dims():
    # The batch size equals the size of the missing axis i, so an axis counted from the front
    # would lay the batch along i and still produce a tensor of the right shape.
    R = _randn(36)
    i, k = real_axis('i', 3), real_axis('k', 4)
    tl = TL()
    tl.Y[i, k] = tl.P[k] + tl.Q[i, k]
    P, Q = R(3, 4), R(3, 3, 4)
    out = _module(tl)(P, Q)
    out = out[0] if isinstance(out, tuple) else out
    torch.testing.assert_close(out, P[:, None, :] + Q, atol=1e-5, rtol=1e-5)


def test_a_broadcast_along_an_unsized_axis_is_refused():
    # Nothing says how long the axis is, so the broadcast cannot be built; a size-1 axis would be
    # silently wrong when no other term supplies the extent.
    i, j = real_axis('i'), real_axis('j', 5)
    tl = TL()
    tl.Y[i] = tl.a[j] * tl.X[j]
    with pytest.raises(ValueError, match='concrete size'):
        _module(tl)(torch.ones(5), torch.ones(5))
