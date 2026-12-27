"""Differential scan-routing probe. Usage: python probe.py <repo root> <tag> [name prefixes]
Writes out_<tag>.pt next to this file; classify two such files with compare.py."""
import os
import sys
import traceback

root, tag = os.path.realpath(sys.argv[1]), sys.argv[2]
sys.path.insert(0, root)

import torch  # noqa: E402

from data_structure.TensorDSL import (  # noqa: E402
    TL, real_axis, norm_axis, relu, softmax, normalize, _live_entries, _topo_sort_entries)
from data_structure.Numeric import Integer  # noqa: E402
from data_structure.TensorExpr import IversonConst  # noqa: E402
from torch_compile.torch_compile import ConstructedModule  # noqa: E402

from torch_compile import torch_compile as _tc  # noqa: E402
if not os.path.realpath(_tc.__file__).startswith(root + os.sep):  # editable-install trap
    raise SystemExit(f'ABORT: {_tc.__file__} is not under {root}')

torch.set_default_dtype(torch.float32)
ZERO = IversonConst(Integer(0))
PROGRAMS = {}


def prog(fn):
    PROGRAMS[fn.__name__] = fn
    return fn


def gen(seed):
    g = torch.Generator().manual_seed(seed)
    return lambda *s: torch.randn(*s, generator=g)


def wval(shape):
    g = torch.Generator().manual_seed(1000 + 37 * len(shape) + sum((k + 1) * s for k, s in enumerate(shape)))
    return torch.randn(*shape, generator=g) * 0.5


def loop(h0, N, step):
    hs = [h0]
    for s in range(N):
        hs.append(step(hs[-1], s))
    return torch.stack(hs, dim=-1)


def cloop(states0, N, steps):
    hist = [[s] for s in states0]
    st = list(states0)
    for s in range(N):
        st = [f(*st, s) for f in steps]
        for h, v in zip(hist, st):
            h.append(v)
    return tuple(torch.stack(h, dim=-1) for h in hist)


def smx(x):
    return x.softmax(-1)


def nrm(x):
    return x / x.sum(-1, keepdim=True).clamp(min=1e-8)


# ---------------------------------------------------------------- uncoupled
@prog
def u01_rnn_invariant_U():
    R = gen(1); x, y, l = real_axis('x', 3), real_axis('y', 3), real_axis('l', 4)
    tl = TL(); tl.H[x, 0] = tl.X[x]
    tl.H[x, l + 1] = relu(tl.U[x, y] * tl.H[y, l] + tl.G[x, l])
    X, U, G = R(3), R(3, 3) * .5, R(3, 4)
    return tl, dict(X=X, U=U, G=G), loop(X, 4, lambda h, s: torch.relu(U @ h + G[:, s]))


@prog
def u02_rnn_G_first():
    R = gen(2); x, y, l = real_axis('x', 3), real_axis('y', 3), real_axis('l', 4)
    tl = TL(); tl.H[x, 0] = tl.X[x]
    tl.H[x, l + 1] = relu(tl.G[x, l] + tl.U[x, y] * tl.H[y, l])
    X, U, G = R(3), R(3, 3) * .5, R(3, 4)
    return tl, dict(X=X, U=U, G=G), loop(X, 4, lambda h, s: torch.relu(U @ h + G[:, s]))


@prog
def u03_rnn_perstep_W_last_inv_bias():
    R = gen(3); x, y, l = real_axis('x', 3), real_axis('y', 3), real_axis('l', 4)
    tl = TL(); tl.H[x, 0] = tl.X[x]
    tl.H[x, l + 1] = relu(tl.W[x, y, l] * tl.H[y, l] + tl.B[x])
    X, W, B = R(3), R(3, 3, 4) * .5, R(3)
    return tl, dict(X=X, W=W, B=B), loop(X, 4, lambda h, s: torch.relu(W[:, :, s] @ h + B))


@prog
def u04_rnn_W_lfirst():
    R = gen(4); x, y, l = real_axis('x', 3), real_axis('y', 3), real_axis('l', 4)
    tl = TL(); tl.H[x, 0] = tl.X[x]
    tl.H[x, l + 1] = relu(tl.W[l, x, y] * tl.H[y, l])
    X, W = R(3), R(4, 3, 3) * .7
    return tl, dict(X=X, W=W), loop(X, 4, lambda h, s: torch.relu(W[s] @ h))


@prog
def u05_l_middle_G_jlk_inv_V():
    R = gen(5); j, k, l = real_axis('j', 3), real_axis('k', 2), real_axis('l', 4)
    tl = TL(); tl.H[j, 0] = tl.X[j]
    tl.H[j, l + 1] = relu(tl.H[j, l] + tl.G[j, l, k] * tl.V[k])
    X, G, V = R(3), R(3, 4, 2), R(2)
    return tl, dict(X=X, G=G, V=V), loop(X, 4, lambda h, s: torch.relu(h + G[:, s, :] @ V))


@prog
def u06_affine_matrix_perstep_N16():
    R = gen(6); i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', 16)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.A[i, j, l] * tl.H[j, l] + tl.b[i, l]
    X, A, b = R(3), R(3, 3, 16) * .4, R(3, 16)
    return tl, dict(X=X, A=A, b=b), loop(X, 16, lambda h, s: A[:, :, s] @ h + b[:, s])


@prog
def u07_affine_matrix_invariant_N16():
    R = gen(7); i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', 16)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.A[i, j] * tl.H[j, l] + tl.b[i, l]
    X, A, b = R(3), R(3, 3) * .4, R(3, 16)
    return tl, dict(X=X, A=A, b=b), loop(X, 16, lambda h, s: A @ h + b[:, s])


@prog
def u08_affine_diag_N16():
    R = gen(8); i, l = real_axis('i', 3), real_axis('l', 16)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[i, l] * tl.H[i, l] + tl.b[i, l]
    X, a, b = R(3), R(3, 16) * .8, R(3, 16)
    return tl, dict(X=X, a=a, b=b), loop(X, 16, lambda h, s: a[:, s] * h + b[:, s])


@prog
def u09_affine_bias_before_coef_N16():
    R = gen(9); i, l = real_axis('i', 3), real_axis('l', 16)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.b[i, l] + tl.a[i, l] * tl.H[i, l]
    X, a, b = R(3), R(3, 16) * .8, R(3, 16)
    return tl, dict(X=X, a=a, b=b), loop(X, 16, lambda h, s: a[:, s] * h + b[:, s])


@prog
def u10_affine_coef_reused_by_bias_N16():
    R = gen(10); i, l = real_axis('i', 3), real_axis('l', 16)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[i, l] * tl.H[i, l] + tl.a[i, l] * tl.g[i, l]
    X, a, g = R(3), R(3, 16) * .8, R(3, 16)
    return tl, dict(X=X, a=a, g=g), loop(X, 16, lambda h, s: a[:, s] * h + a[:, s] * g[:, s])


@prog
def u11_affine_two_term_bias_inv_N16():
    R = gen(11); i, l = real_axis('i', 3), real_axis('l', 16)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.H[i, l] + tl.b[i, l] * tl.g[i, l] + tl.c[i]
    X, b, g, c = R(3), R(3, 16), R(3, 16), R(3)
    return tl, dict(X=X, b=b, g=g, c=c), loop(X, 16, lambda h, s: h + b[:, s] * g[:, s] + c)


@prog
def u12_affine_all_invariant_N16():
    R = gen(12); i, l = real_axis('i', 3), real_axis('l', 16)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.c[i] * tl.H[i, l] + tl.d[i]
    X, c, d = R(3), R(3) * .8, R(3)
    return tl, dict(X=X, c=c, d=d), loop(X, 16, lambda h, s: c * h + d)


@prog
def u13_affine_matrix_all_invariant_N16():
    R = gen(13); i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', 16)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.A[i, j] * tl.H[j, l] + tl.d[i]
    X, A, d = R(3), R(3, 3) * .4, R(3)
    return tl, dict(X=X, A=A, d=d), loop(X, 16, lambda h, s: A @ h + d)


@prog
def u14_affine_bias_mixed_inv_perstep_shared_axes():
    # invariant A[i,j] and per-step B[i,j,l] share axis names; bias B*G with G invariant
    R = gen(14); i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', 16)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.A[i, j] * tl.H[j, l] + tl.B[i, j, l] * tl.G[j]
    X, A, B, G = R(3), R(3, 3) * .4, R(3, 3, 16), R(3)
    return tl, dict(X=X, A=A, B=B, G=G), loop(X, 16, lambda h, s: A @ h + B[:, :, s] @ G)


@prog
def u15_affine_coef_product_mixed():
    R = gen(15); i, l = real_axis('i', 3), real_axis('l', 16)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[i, l] * tl.c[i] * tl.H[i, l] + tl.b[i, l]
    X, a, c, b = R(3), R(3, 16) * .8, R(3), R(3, 16)
    return tl, dict(X=X, a=a, c=c, b=b), loop(X, 16, lambda h, s: a[:, s] * c * h + b[:, s])


@prog
def u16_affine_coef_c_before_a():
    R = gen(16); i, l = real_axis('i', 3), real_axis('l', 16)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.c[i] * tl.a[i, l] * tl.H[i, l] + tl.b[l, i]
    X, a, c, b = R(3), R(3, 16) * .8, R(3), R(16, 3)
    return tl, dict(X=X, a=a, c=c, b=b), loop(X, 16, lambda h, s: a[:, s] * c * h + b[s])


@prog
def u17_affine_lfirst_coef_N16():
    R = gen(17); i, l = real_axis('i', 3), real_axis('l', 16)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[l, i] * tl.H[i, l] + tl.b[i, l]
    X, a, b = R(3), R(16, 3) * .8, R(3, 16)
    return tl, dict(X=X, a=a, b=b), loop(X, 16, lambda h, s: a[s] * h + b[:, s])


@prog
def u18_affine_scalar_coef():
    R = gen(18); i, l = real_axis('i', 3), real_axis('l', 6)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[l] * tl.H[i, l] + tl.b[i, l]
    X, a, b = R(3), R(6) * .8, R(3, 6)
    return tl, dict(X=X, a=a, b=b), loop(X, 6, lambda h, s: a[s] * h + b[:, s])


@prog
def u19_rnn_N1():
    R = gen(19); x, y, l = real_axis('x', 3), real_axis('y', 3), real_axis('l', 1)
    tl = TL(); tl.H[x, 0] = tl.X[x]
    tl.H[x, l + 1] = relu(tl.U[x, y] * tl.H[y, l] + tl.G[x, l])
    X, U, G = R(3), R(3, 3), R(3, 1)
    return tl, dict(X=X, U=U, G=G), loop(X, 1, lambda h, s: torch.relu(U @ h + G[:, s]))


@prog
def u20_affine_N1():
    R = gen(20); i, l = real_axis('i', 3), real_axis('l', 1)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.b[i, l] + tl.a[i, l] * tl.H[i, l]
    X, a, b = R(3), R(3, 1), R(3, 1)
    return tl, dict(X=X, a=a, b=b), loop(X, 1, lambda h, s: a[:, s] * h + b[:, s])


@prog
def u21_affine_N3_invariant_bias():
    R = gen(21); i, l = real_axis('i', 3), real_axis('l', 3)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[i, l] * tl.H[i, l] + tl.c[i]
    X, a, c = R(3), R(3, 3), R(3)
    return tl, dict(X=X, a=a, c=c), loop(X, 3, lambda h, s: a[:, s] * h + c)


@prog
def u22_rank2_state_relu():
    R = gen(22); i, k, l = real_axis('i', 3), real_axis('k', 2), real_axis('l', 4)
    tl = TL(); tl.H[i, k, 0] = tl.X[i, k]
    tl.H[i, k, l + 1] = relu(tl.H[i, k, l] + tl.G[k, l, i])
    X, G = R(3, 2), R(2, 4, 3)
    return tl, dict(X=X, G=G), loop(X, 4, lambda h, s: torch.relu(h + G[:, s, :].T))


@prog
def u23_rank2_state_affine_diag():
    R = gen(23); i, k, l = real_axis('i', 3), real_axis('k', 2), real_axis('l', 16)
    tl = TL(); tl.H[i, k, 0] = tl.X[i, k]
    tl.H[i, k, l + 1] = tl.a[i, k, l] * tl.H[i, k, l] + tl.G[k, i, l]
    X, a, G = R(3, 2), R(3, 2, 16) * .8, R(2, 3, 16)
    return tl, dict(X=X, a=a, G=G), loop(X, 16, lambda h, s: a[:, :, s] * h + G[:, :, s].T)


@prog
def u24_rank2_state_batch_matrix():
    R = gen(24); b, i, j, l = real_axis('b', 2), real_axis('i', 3), real_axis('j', 3), real_axis('l', 5)
    tl = TL(); tl.H[b, i, 0] = tl.X[b, i]
    tl.H[b, i, l + 1] = tl.A[i, j] * tl.H[b, j, l] + tl.G[b, i, l]
    X, A, G = R(2, 3), R(3, 3) * .5, R(2, 3, 5)
    return tl, dict(X=X, A=A, G=G), loop(X, 5, lambda h, s: h @ A.T + G[:, :, s])


@prog
def u25_rank0_state_affine():
    R = gen(25); k, l = real_axis('k', 3), real_axis('l', 5)
    tl = TL(); tl.H[0] = tl.V[k] * tl.W[k]
    tl.H[l + 1] = tl.a[l] * tl.H[l] + tl.c[l]
    V, W, a, c = R(3), R(3), R(5) * .8, R(5)
    return tl, dict(V=V, W=W, a=a, c=c), loop(V @ W, 5, lambda h, s: a[s] * h + c[s])


@prog
def u26_repeated_read_GG():
    R = gen(26); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.H[i, l] + tl.G[i, l] * tl.G[i, l] - 0 * tl.G[i, l]) if False else \
        relu(tl.H[i, l] + tl.G[i, l] * tl.G[i, l])
    X, G = R(3), R(3, 4)
    return tl, dict(X=X, G=G), loop(X, 4, lambda h, s: torch.relu(h + G[:, s] * G[:, s]))


@prog
def u27_two_index_patterns_invariant():
    R = gen(27); x, y, l = real_axis('x', 3), real_axis('y', 3), real_axis('l', 4)
    tl = TL(); tl.H[x, 0] = tl.X[x]
    tl.H[x, l + 1] = relu(tl.U[x, y] * tl.H[y, l] + tl.U[y, x] * tl.G[y, l])
    X, U, G = R(3), R(3, 3) * .5, R(3, 4)
    return tl, dict(X=X, U=U, G=G), loop(X, 4, lambda h, s: torch.relu(U @ h + U.T @ G[:, s]))


@prog
def u28_state_second_factor_product():
    R = gen(28); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.G[i, l] * tl.H[i, l] + tl.C[i])
    X, G, C = R(3), R(3, 4), R(3)
    return tl, dict(X=X, G=G, C=C), loop(X, 4, lambda h, s: torch.relu(G[:, s] * h + C))


@prog
def u29_softmax_state():
    R = gen(29); j, x, l = real_axis('j', 2), norm_axis('x', 3), real_axis('l', 4)
    tl = TL(); tl.H[j, x, 0] = tl.X[j, x]
    tl.H[j, x, l + 1] = softmax(tl.D[j, x, l] + tl.W[j, x] * tl.H[j, x, l])
    X, D, W = R(2, 3), R(2, 3, 4), R(2, 3)
    return tl, dict(X=X, D=D, W=W), loop(X, 4, lambda h, s: smx(D[:, :, s] + W * h))


@prog
def u30_normalize_state_inv():
    R = gen(30); j, x, l = real_axis('j', 2), norm_axis('x', 3), real_axis('l', 4)
    tl = TL(); tl.H[j, x, 0] = tl.X[j, x]
    tl.H[j, x, l + 1] = normalize(tl.C[j, x] * tl.H[j, x, l] + tl.D[l, j, x])
    X, C, D = R(2, 3).abs() + .1, R(2, 3).abs() + .1, R(4, 2, 3).abs() + .1
    return tl, dict(X=X, C=C, D=D), loop(X, 4, lambda h, s: nrm(C * h + D[s]))


@prog
def u31_quadratic_two_state_terms():
    R = gen(31); i, l = real_axis('i', 3), real_axis('l', 3)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.H[i, l] + tl.A[i, l] * tl.H[i, l]
    X, A = R(3), R(3, 3)
    return tl, dict(X=X, A=A), loop(X, 3, lambda h, s: h + A[:, s] * h)


@prog
def u32_iverson_factor():
    R = gen(32); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.H[i, l] + tl.G[i, l] * (i > ZERO)
    X, G = R(3), R(3, 4)
    m = (torch.arange(3) > 0).float()
    return tl, dict(X=X, G=G), loop(X, 4, lambda h, s: h + G[:, s] * m)


@prog
def u33_iverson_factor_nonaffine_first():
    R = gen(33); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu((i > ZERO) * tl.G[i, l] + tl.C[i] * tl.H[i, l])
    X, G, C = R(3), R(3, 4), R(3)
    m = (torch.arange(3) > 0).float()
    return tl, dict(X=X, G=G, C=C), loop(X, 4, lambda h, s: torch.relu(m * G[:, s] + C * h))


@prog
def u34_where_step_axis_softmax_inv():
    R = gen(34); j, x, l = real_axis('j', 2), norm_axis('x', 3), real_axis('l', 3)
    tl = TL(); tl.H[j, x, 0] = tl.X[j, x]
    tl.H[j, x, l + 1] = softmax(tl.C[j, x] + tl.H[j, x, l] + tl.D[x, l, j], where=(j > ZERO))
    X, C, D = R(2, 3), R(2, 3), R(3, 3, 2)
    keep = (torch.arange(2) > 0)[:, None]
    return tl, dict(X=X, C=C, D=D), loop(
        X, 3, lambda h, s: (C + h + D[:, s, :].T).masked_fill(~keep, float('-inf')).softmax(-1))


@prog
def u35_where_norm_axis_normalize():
    R = gen(35); j, x, l = real_axis('j', 2), norm_axis('x', 3), real_axis('l', 3)
    tl = TL(); tl.H[j, x, 0] = tl.X[j, x]
    tl.H[j, x, l + 1] = normalize(tl.D[j, x, l] * tl.H[j, x, l], where=(x > ZERO))
    X, D = R(2, 3).abs() + .1, R(2, 3, 3).abs() + .1
    keep = (torch.arange(3) > 0)[None, :]
    return tl, dict(X=X, D=D), loop(X, 3, lambda h, s: nrm(D[:, :, s] * h * keep))


@prog
def u36_where_with_l_rejected():
    R = gen(36); x, l = norm_axis('x', 3), real_axis('l', 3)
    tl = TL(); tl.H[x, 0] = tl.X[x]
    tl.H[x, l + 1] = softmax(tl.H[x, l] + tl.D[x, l], where=(l > ZERO))
    X, D = R(3), R(3, 3)
    return tl, dict(X=X, D=D), loop(X, 3, lambda h, s: smx(h + D[:, s]))


@prog
def u37_linear_affine_shaped_second_use():
    R = gen(37); x, y, l = real_axis('x', 3), real_axis('y', 3), real_axis('l', 4)
    tl = TL(); tl.W.linear(y, x)
    tl.H[x, 0] = tl.W[x, y] * tl.Z[y]
    tl.H[x, l + 1] = tl.W[x, y] * tl.H[y, l] + tl.G[x, l]
    Z, G = R(3), R(3, 4)
    W = wval((3, 3))
    return tl, dict(Z=Z, G=G), loop(Z @ W, 4, lambda h, s: h @ W + G[:, s])


@prog
def u38_linear_nonaffine():
    R = gen(38); x, y, l = real_axis('x', 3), real_axis('y', 4), real_axis('l', 4)
    tl = TL(); tl.W.linear(x, y)
    tl.H[x, 0] = tl.X[x]
    tl.H[x, l + 1] = relu(tl.W[x, y] * tl.G[y, l] + tl.H[x, l])
    X, G = R(3), R(4, 4)
    W = wval((4, 3))
    return tl, dict(X=X, G=G), loop(X, 4, lambda h, s: torch.relu(G[:, s] @ W + h))


@prog
def u39_linear_bias_lfirst_and_downstream_use():
    R = gen(39); x, y, l = real_axis('x', 3), real_axis('y', 4), real_axis('l', 4)
    tl = TL(); tl.W.linear(x, y)
    tl.H[x, 0] = tl.X[x]
    tl.H[x, l + 1] = tl.H[x, l] + tl.W[x, y] * tl.G[l, y]
    tl.H.iteration_axis(l)
    tl.Y[x] = tl.W[x, y] * tl.Q[y] + tl.H[x, 4]
    X, G, Q = R(3), R(4, 4), R(4)
    W = wval((4, 3))
    h = loop(X, 4, lambda h, s: h + G[s] @ W)[:, 4]
    return tl, dict(X=X, G=G, Q=Q), Q @ W + h


@prog
def u40_scan_feeds_downstream_and_two_scans():
    R = gen(40); i, j, l, m = real_axis('i', 3), real_axis('j', 3), real_axis('l', 4), real_axis('m', 3)
    tl = TL()
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.U[i, j] * tl.H[j, l] + tl.G[i, l])
    tl.H.iteration_axis(l)
    tl.K[i, 0] = tl.Y[i]
    tl.K[i, m + 1] = tl.a[i, m] * tl.K[i, m] + tl.b[m, i]
    tl.K.iteration_axis(m)
    tl.Out[i] = tl.V[i, j] * tl.H[j, 4] + tl.K[i, 3]
    X, U, G, Y, a, b, V = R(3), R(3, 3) * .5, R(3, 4), R(3), R(3, 3), R(3, 3), R(3, 3)
    h = loop(X, 4, lambda h, s: torch.relu(U @ h + G[:, s]))[:, 4]
    k = loop(Y, 3, lambda k, s: a[:, s] * k + b[s])[:, 3]
    return tl, dict(X=X, U=U, G=G, Y=Y, a=a, b=b, V=V), V @ h + k


@prog
def u41_state_free_relu_inv():
    R = gen(41); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.G[i, l] * tl.C[i])
    X, G, C = R(3), R(3, 4), R(3)
    return tl, dict(X=X, G=G, C=C), loop(X, 4, lambda h, s: torch.relu(G[:, s] * C))


@prog
def u42_state_free_lfirst_plain():
    R = gen(42); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.G[l, i]
    X, G = R(3), R(4, 3)
    return tl, dict(X=X, G=G), loop(X, 4, lambda h, s: G[s])


@prog
def u43_state_free_sum_two_terms():
    R = gen(43); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.G[i, l] + tl.C[i]
    X, G, C = R(3), R(3, 4), R(3)
    return tl, dict(X=X, G=G, C=C), loop(X, 4, lambda h, s: G[:, s] + C)


@prog
def u44_invariant_only_nonaffine():
    R = gen(44); i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.U[i, j] * tl.H[j, l])
    X, U = R(3), R(3, 3)
    return tl, dict(X=X, U=U), loop(X, 4, lambda h, s: torch.relu(U @ h))


@prog
def u45_input_in_base_and_step():
    R = gen(45); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.C[i]
    tl.H[i, l + 1] = relu(tl.H[i, l] * tl.C[i] + tl.G[i, l])
    C, G = R(3), R(3, 4)
    return tl, dict(C=C, G=G), loop(C, 4, lambda h, s: torch.relu(h * C + G[:, s]))


@prog
def u46_base_reads_twice():
    R = gen(46); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i] * tl.X[i]
    tl.H[i, l + 1] = relu(tl.H[i, l] + tl.G[i, l])
    X, G = R(3), R(3, 4)
    return tl, dict(X=X, G=G), loop(X * X, 4, lambda h, s: torch.relu(h + G[:, s]))


@prog
def u47_lookahead_input_read():
    R = gen(47); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.H[i, l] + tl.G[i, l + 1])
    X, G = R(3), R(3, 5)
    return tl, dict(X=X, G=G), loop(X, 4, lambda h, s: torch.relu(h + G[:, s + 1]))


@prog
def u48_invariant_size_equals_N():
    R = gen(48); i, m, l = real_axis('i', 4), real_axis('m', 4), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.V[i, m] * tl.Q[m] + tl.H[i, l] * tl.G[i, l])
    X, V, Q, G = R(4), R(4, 4), R(4), R(4, 4)
    return tl, dict(X=X, V=V, Q=Q, G=G), loop(X, 4, lambda h, s: torch.relu(V @ Q + h * G[:, s]))


@prog
def u49_affine_invariant_square_matrix_size_N():
    R = gen(49); i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', 3)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.A[i, j] * tl.H[j, l] + tl.B[i, j] * tl.G[j, l]
    X, A, B, G = R(3), R(3, 3) * .5, R(3, 3), R(3, 3)
    return tl, dict(X=X, A=A, B=B, G=G), loop(X, 3, lambda h, s: A @ h + B @ G[:, s])


@prog
def u50_affine_state_in_contraction_order():
    # coefficient written after the state: H[j,l]*A[i,j,l]
    R = gen(50); i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', 16)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.b[l, i] + tl.H[j, l] * tl.A[j, i, l]
    X, A, b = R(3), R(3, 3, 16) * .4, R(16, 3)
    return tl, dict(X=X, A=A, b=b), loop(X, 16, lambda h, s: A[:, :, s].T @ h + b[s])


@prog
def u51_relu_inv_twice_perstep_mid():
    R = gen(51); j, k, l = real_axis('j', 3), real_axis('k', 2), real_axis('l', 3)
    tl = TL(); tl.H[j, 0] = tl.X[j]
    tl.H[j, l + 1] = relu(tl.C[j] * tl.H[j, l] + tl.G[j, l, k] * tl.V[k] + tl.C[j] * tl.E[k, l, j] * tl.V[k])
    X, C, G, V, E = R(3), R(3), R(3, 3, 2), R(2), R(2, 3, 3)
    return tl, dict(X=X, C=C, G=G, V=V, E=E), loop(
        X, 3, lambda h, s: torch.relu(C * h + G[:, s, :] @ V + C * (E[:, s, :].T @ V)))


# ---------------------------------------------------------------- coupled
# call order: bases (sorted state names, base factor order), then each state's non-state step
# slots in its body's factor order (state factors removed).
@prog
def c01_jacobi_no_inputs():
    R = gen(101); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H.iteration_axis(l); tl.G.iteration_axis(l)
    tl.H[i, 0] = tl.X[i]; tl.G[i, 0] = tl.Y[i]
    tl.H[i, l + 1] = tl.H[i, l] + tl.G[i, l]
    tl.G[i, l + 1] = tl.G[i, l] * tl.H[i, l]
    X, Y = R(3), R(3)
    ref = cloop((Y, X), 4, [lambda g, h, s: g * h, lambda g, h, s: h + g])
    return tl, dict(X=X, Y=Y), ref, ['Y', 'X']


@prog
def c02_states_both_orders_second_factor():
    R = gen(102); x, l = real_axis('x', 3), real_axis('l', 4)
    tl = TL(); tl.A.iteration_axis(l); tl.B.iteration_axis(l)
    tl.A[x, 0] = tl.X[x]; tl.B[x, 0] = tl.Y[x]
    tl.A[x, l + 1] = tl.P[x, l] * tl.B[x, l] + tl.A[x, l]
    tl.B[x, l + 1] = tl.A[x, l] + tl.Q[x, l] * tl.B[x, l]
    X, Y, P, Q = R(3), R(3), R(3, 4) * .7, R(3, 4) * .7
    ref = cloop((X, Y), 4, [lambda a, b, s: P[:, s] * b + a, lambda a, b, s: a + Q[:, s] * b])
    return tl, dict(X=X, Y=Y, P=P, Q=Q), ref, ['X', 'Y', 'P', 'Q']


@prog
def c03_state_free_member():
    R = gen(103); x, l = real_axis('x', 3), real_axis('l', 4)
    tl = TL(); tl.A.iteration_axis(l); tl.B.iteration_axis(l)
    tl.A[x, 0] = tl.X[x]; tl.B[x, 0] = tl.Y[x]
    tl.A[x, l + 1] = tl.G[x, l]
    tl.B[x, l + 1] = tl.B[x, l] + tl.A[x, l]
    X, Y, G = R(3), R(3), R(3, 4)
    ref = cloop((X, Y), 4, [lambda a, b, s: G[:, s], lambda a, b, s: b + a])
    return tl, dict(X=X, Y=Y, G=G), ref, ['X', 'Y', 'G']


@prog
def c04_shared_input():
    R = gen(104); x, l = real_axis('x', 3), real_axis('l', 4)
    tl = TL(); tl.A.iteration_axis(l); tl.B.iteration_axis(l)
    tl.A[x, 0] = tl.X[x]; tl.B[x, 0] = tl.Y[x]
    tl.A[x, l + 1] = tl.A[x, l] + tl.G[x, l] * tl.B[x, l]
    tl.B[x, l + 1] = tl.G[x, l] * tl.B[x, l]
    X, Y, G = R(3), R(3), R(3, 4)
    ref = cloop((X, Y), 4, [lambda a, b, s: a + G[:, s] * b, lambda a, b, s: G[:, s] * b])
    return tl, dict(X=X, Y=Y, G=G), ref, ['X', 'Y', 'G', 'G']


@prog
def c05_invariant_one_member():
    R = gen(105); x, y, l = real_axis('x', 3), real_axis('y', 3), real_axis('l', 4)
    tl = TL(); tl.A.iteration_axis(l); tl.B.iteration_axis(l)
    tl.A[x, 0] = tl.X[x]; tl.B[x, 0] = tl.Y[x]
    tl.A[x, l + 1] = tl.U[x, y] * tl.B[y, l]
    tl.B[x, l + 1] = tl.B[x, l] + tl.G[x, l]
    X, Y, U, G = R(3), R(3), R(3, 3), R(3, 4)
    ref = cloop((X, Y), 4, [lambda a, b, s: U @ b, lambda a, b, s: b + G[:, s]])
    return tl, dict(X=X, Y=Y, U=U, G=G), ref, ['X', 'Y', 'U', 'G']


@prog
def c06_member_l_positions_differ():
    R = gen(106); x, l = real_axis('x', 3), real_axis('l', 4)
    tl = TL(); tl.A.iteration_axis(l); tl.B.iteration_axis(l)
    tl.A[x, 0] = tl.X[x]; tl.B[x, 0] = tl.Y[x]
    tl.A[x, l + 1] = tl.A[x, l] + tl.G[l, x] * tl.B[x, l]
    tl.B[x, l + 1] = tl.B[x, l] * tl.P[x, l]
    X, Y, G, P = R(3), R(3), R(4, 3), R(3, 4)
    ref = cloop((X, Y), 4, [lambda a, b, s: a + G[s] * b, lambda a, b, s: b * P[:, s]])
    return tl, dict(X=X, Y=Y, G=G, P=P), ref, ['X', 'Y', 'G', 'P']


@prog
def c07_l_middle_member():
    R = gen(107); j, k, l = real_axis('j', 3), real_axis('k', 2), real_axis('l', 3)
    tl = TL(); tl.A.iteration_axis(l); tl.B.iteration_axis(l)
    tl.A[j, 0] = tl.X[j]; tl.B[j, 0] = tl.Y[j]
    tl.A[j, l + 1] = tl.A[j, l] + tl.G[j, l, k] * tl.V[k]
    tl.B[j, l + 1] = tl.A[j, l] * tl.B[j, l]
    X, Y, G, V = R(3), R(3), R(3, 3, 2), R(2)
    ref = cloop((X, Y), 3, [lambda a, b, s: a + G[:, s, :] @ V, lambda a, b, s: a * b])
    return tl, dict(X=X, Y=Y, G=G, V=V), ref, ['X', 'Y', 'G', 'V']


@prog
def c08_relu_member_input_first():
    R = gen(108); x, l = real_axis('x', 3), real_axis('l', 4)
    tl = TL(); tl.A.iteration_axis(l); tl.B.iteration_axis(l)
    tl.A[x, 0] = tl.X[x]; tl.B[x, 0] = tl.Y[x]
    tl.A[x, l + 1] = relu(tl.G[x, l] * tl.B[x, l] + tl.A[x, l])
    tl.B[x, l + 1] = relu(tl.Q[x, l] + tl.A[x, l])
    X, Y, G, Q = R(3), R(3), R(3, 4), R(3, 4)
    ref = cloop((X, Y), 4, [lambda a, b, s: torch.relu(G[:, s] * b + a),
                            lambda a, b, s: torch.relu(Q[:, s] + a)])
    return tl, dict(X=X, Y=Y, G=G, Q=Q), ref, ['X', 'Y', 'G', 'Q']


@prog
def c09_repeated_input_read():
    R = gen(109); x, l = real_axis('x', 3), real_axis('l', 3)
    tl = TL(); tl.A.iteration_axis(l); tl.B.iteration_axis(l)
    tl.A[x, 0] = tl.X[x]; tl.B[x, 0] = tl.Y[x]
    tl.A[x, l + 1] = tl.A[x, l] + tl.G[x, l] * tl.G[x, l]
    tl.B[x, l + 1] = tl.B[x, l] + tl.A[x, l]
    X, Y, G = R(3), R(3), R(3, 3)
    ref = cloop((X, Y), 3, [lambda a, b, s: a + G[:, s] * G[:, s], lambda a, b, s: b + a])
    return tl, dict(X=X, Y=Y, G=G), ref, ['X', 'Y', 'G', 'G']


@prog
def c10_linear_member():
    R = gen(110); x, y, l = real_axis('x', 3), real_axis('y', 3), real_axis('l', 3)
    tl = TL(); tl.W.linear(x, y)
    tl.A.iteration_axis(l); tl.B.iteration_axis(l)
    tl.A[x, 0] = tl.X[x]; tl.B[y, 0] = tl.Y[y]
    tl.A[x, l + 1] = tl.W[x, y] * tl.B[y, l]
    tl.B[y, l + 1] = tl.B[y, l] + tl.G[y, l]
    X, Y, G = R(3), R(3), R(3, 3)
    W = wval((3, 3))
    ref = cloop((X, Y), 3, [lambda a, b, s: b @ W, lambda a, b, s: b + G[:, s]])
    return tl, dict(X=X, Y=Y, G=G), ref, ['X', 'Y', 'G']


@prog
def c11_three_states():
    R = gen(111); x, l = real_axis('x', 3), real_axis('l', 4)
    tl = TL()
    for t in (tl.A, tl.B, tl.C):
        t.iteration_axis(l)
    tl.A[x, 0] = tl.X[x]; tl.B[x, 0] = tl.Y[x]; tl.C[x, 0] = tl.Z[x]
    tl.A[x, l + 1] = tl.P[x, l] + tl.C[x, l]
    tl.B[x, l + 1] = tl.C[x, l] * tl.Q[l, x] + tl.A[x, l]
    tl.C[x, l + 1] = tl.B[x, l] * tl.C[x, l] * 0.5 if False else tl.B[x, l] + tl.U[x]
    X, Y, Z, P, Q, U = R(3), R(3), R(3), R(3, 4), R(4, 3), R(3)
    ref = cloop((X, Y, Z), 4, [lambda a, b, c, s: P[:, s] + c,
                               lambda a, b, c, s: c * Q[s] + a,
                               lambda a, b, c, s: b + U])
    return tl, dict(X=X, Y=Y, Z=Z, P=P, Q=Q, U=U), ref, ['X', 'Y', 'Z', 'P', 'Q', 'U']


@prog
def c12_lstm_like():
    R = gen(112); x, y, l = real_axis('x', 3), real_axis('y', 3), real_axis('l', 4)
    tl = TL(); tl.C.iteration_axis(l); tl.H.iteration_axis(l)
    tl.C[x, 0] = tl.C0[x]; tl.H[x, 0] = tl.H0[x]
    tl.C[x, l + 1] = tl.F[x, l] * tl.C[x, l] + tl.U[x, y] * tl.H[y, l]
    tl.H[x, l + 1] = relu(tl.Wc[x, y] * tl.C[y, l] + tl.G[x, l])
    C0, H0, F, U, Wc, G = R(3), R(3), R(3, 4) * .8, R(3, 3) * .5, R(3, 3) * .5, R(3, 4)
    ref = cloop((C0, H0), 4, [lambda c, h, s: F[:, s] * c + U @ h,
                              lambda c, h, s: torch.relu(Wc @ c + G[:, s])])
    return tl, dict(C0=C0, H0=H0, F=F, U=U, Wc=Wc, G=G), ref, ['C0', 'H0', 'F', 'U', 'Wc', 'G']


@prog
def c13_N1():
    R = gen(113); x, l = real_axis('x', 3), real_axis('l', 1)
    tl = TL(); tl.A.iteration_axis(l); tl.B.iteration_axis(l)
    tl.A[x, 0] = tl.X[x]; tl.B[x, 0] = tl.Y[x]
    tl.A[x, l + 1] = tl.G[x, l] + tl.B[x, l]
    tl.B[x, l + 1] = tl.A[x, l] * tl.B[x, l]
    X, Y, G = R(3), R(3), R(3, 1)
    ref = cloop((X, Y), 1, [lambda a, b, s: G[:, s] + b, lambda a, b, s: a * b])
    return tl, dict(X=X, Y=Y, G=G), ref, ['X', 'Y', 'G']


@prog
def c14_invariant_same_shape_as_perstep():
    # U[x,l'] invariant with second axis size == N but a different axis; main slices it per step
    R = gen(114); x, m, l = real_axis('x', 3), real_axis('m', 3), real_axis('l', 3)
    tl = TL(); tl.A.iteration_axis(l); tl.B.iteration_axis(l)
    tl.A[x, 0] = tl.X[x]; tl.B[x, 0] = tl.Y[x]
    tl.A[x, l + 1] = tl.A[x, l] + tl.U[x, m] * tl.V[m] * tl.B[x, l]
    tl.B[x, l + 1] = tl.B[x, l] + tl.G[x, l]
    X, Y, U, V, G = R(3), R(3), R(3, 3), R(3), R(3, 3)
    ref = cloop((X, Y), 3, [lambda a, b, s: a + (U @ V) * b, lambda a, b, s: b + G[:, s]])
    return tl, dict(X=X, Y=Y, U=U, V=V, G=G), ref, ['X', 'Y', 'U', 'V', 'G']


# ---------------------------------------------------------------- batch 2: adversarial
@prog
def v01_same_tensor_two_l_positions():
    R = gen(201); i, l = real_axis('i', 4), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.H[i, l] + tl.G[i, l] + tl.G[l, i])
    X, G = R(4), R(4, 4)
    return tl, dict(X=X, G=G), loop(X, 4, lambda h, s: torch.relu(h + G[:, s] + G[s, :]))


@prog
def v02_same_tensor_with_and_without_l():
    R = gen(202); i, m, l = real_axis('i', 3), real_axis('m', 4), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.H[i, l] + tl.G[i, l] + tl.G[i, m] * tl.V[m])
    X, G, V = R(3), R(3, 4), R(4)
    return tl, dict(X=X, G=G, V=V), loop(X, 4, lambda h, s: torch.relu(h + G[:, s] + G @ V))


@prog
def v03_affine_same_tensor_two_l_positions():
    R = gen(203); i, l = real_axis('i', 4), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[i, l] * tl.H[i, l] + tl.a[l, i]
    X, a = R(4), R(4, 4) * .8
    return tl, dict(X=X, a=a), loop(X, 4, lambda h, s: a[:, s] * h + a[s, :])


@prog
def v04_affine_coef_perstep_bias_same_tensor_whole():
    R = gen(204); i, m, l = real_axis('i', 3), real_axis('m', 4), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[i, l] * tl.H[i, l] + tl.a[i, m] * tl.V[m]
    X, a, V = R(3), R(3, 4) * .8, R(4)
    return tl, dict(X=X, a=a, V=V), loop(X, 4, lambda h, s: a[:, s] * h + a @ V)


@prog
def v05_coupled_same_tensor_two_l_positions():
    R = gen(205); i, l = real_axis('i', 4), real_axis('l', 4)
    tl = TL(); tl.A.iteration_axis(l); tl.B.iteration_axis(l)
    tl.A[i, 0] = tl.X[i]; tl.B[i, 0] = tl.Y[i]
    tl.A[i, l + 1] = tl.A[i, l] + tl.G[i, l] + tl.G[l, i] * tl.B[i, l]
    tl.B[i, l + 1] = tl.B[i, l] * tl.A[i, l]
    X, Y, G = R(4), R(4), R(4, 4) * .5
    ref = cloop((X, Y), 4, [lambda a, b, s: a + G[:, s] + G[s, :] * b, lambda a, b, s: b * a])
    return tl, dict(X=X, Y=Y, G=G), ref, ['X', 'Y', 'G', 'G']


@prog
def v06_produced_perstep_intermediate():
    R = gen(206); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL()
    tl.P[i, l] = relu(tl.Q[i, l])
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.C[i] * tl.H[i, l] + tl.P[i, l])
    X, Q, C = R(3), R(3, 4), R(3)
    P = torch.relu(Q)
    return tl, dict(X=X, Q=Q, C=C), loop(X, 4, lambda h, s: torch.relu(C * h + P[:, s]))


@prog
def v07_produced_intermediate_lfirst_affine():
    R = gen(207); i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', 6)
    tl = TL()
    tl.P[l, j] = relu(tl.Q[l, j])
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[i, l] * tl.H[i, l] + tl.U[i, j] * tl.P[l, j]
    X, Q, a, U = R(3), R(6, 3), R(3, 6) * .8, R(3, 3)
    P = torch.relu(Q)
    return tl, dict(X=X, Q=Q, a=a, U=U), loop(X, 6, lambda h, s: a[:, s] * h + U @ P[s])


@prog
def v09_iverson_in_coefficient():
    R = gen(209); i, l = real_axis('i', 3), real_axis('l', 6)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = (i > ZERO) * tl.H[i, l] + tl.G[i, l]
    X, G = R(3), R(3, 6)
    msk = (torch.arange(3) > 0).float()
    return tl, dict(X=X, G=G), loop(X, 6, lambda h, s: msk * h + G[:, s])


@prog
def v10_iverson_over_l():
    R = gen(210); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.H[i, l] + (l > ZERO) * tl.G[i, l]
    X, G = R(3), R(3, 4)
    return tl, dict(X=X, G=G), loop(X, 4, lambda h, s: h + float(s > 0) * G[:, s])


@prog
def v11a_identity_recurrence():
    R = gen(211); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.H[i, l]
    X = R(3)
    return tl, dict(X=X), loop(X, 4, lambda h, s: h)


@prog
def v11b_state_plus_invariant_only():
    R = gen(212); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.c[i] + tl.H[i, l]
    X, c = R(3), R(3)
    return tl, dict(X=X, c=c), loop(X, 4, lambda h, s: h + c)


@prog
def v12_coef_only_no_bias_N16():
    R = gen(213); i, l = real_axis('i', 3), real_axis('l', 16)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.H[i, l] * tl.a[l, i]
    X, a = R(3), R(16, 3) * .3 + 1
    return tl, dict(X=X, a=a), loop(X, 16, lambda h, s: h * a[s])


@prog
def v13_gather_in_step():
    R = gen(214); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.H[i, l] + tl.G[i + 1, l])
    X, G = R(3), R(4, 4)
    return tl, dict(X=X, G=G), loop(X, 4, lambda h, s: torch.relu(h + G[1:, s]))


@prog
def v14_scan_reads_other_scan_history_same_l():
    R = gen(215); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H.iteration_axis(l); tl.K.iteration_axis(l)
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.H[i, l] + tl.G[i, l])
    tl.K[i, 0] = tl.Y[i]
    tl.K[i, l + 1] = tl.K[i, l] + tl.H[i, l]
    tl.Out[i] = tl.K[i, 4] + tl.H[i, 4]
    X, G, Y = R(3), R(3, 4), R(3)
    hh = loop(X, 4, lambda h, s: torch.relu(h + G[:, s]))
    kk = loop(Y, 4, lambda k, s: k + hh[:, s])
    return tl, dict(X=X, G=G, Y=Y), kk[:, 4] + hh[:, 4]


@prog
def v15_linear_step_and_downstream():
    R = gen(216); x, y, l = real_axis('x', 3), real_axis('y', 3), real_axis('l', 4)
    tl = TL(); tl.W.linear(x, y)
    tl.H[y, 0] = tl.X[y]
    tl.H[x, l + 1] = relu(tl.W[x, y] * tl.H[y, l])
    tl.H.iteration_axis(l)
    tl.Out[x] = tl.W[x, y] * tl.H[y, 4]
    X = R(3)
    W = wval((3, 3))
    h = loop(X, 4, lambda h, s: torch.relu(h @ W))[:, 4]
    return tl, dict(X=X), h @ W


@prog
def v16_affine_l_middle_matrix_N16():
    R = gen(217); i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', 16)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.A[i, l, j] * tl.H[j, l] + tl.b[i, l]
    X, A, b = R(3), R(3, 16, 3) * .4, R(3, 16)
    return tl, dict(X=X, A=A, b=b), loop(X, 16, lambda h, s: A[:, s, :] @ h + b[:, s])


@prog
def v17_affine_coef_same_tensor_twice():
    R = gen(218); i, l = real_axis('i', 3), real_axis('l', 16)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[i, l] * tl.a[i, l] * tl.H[i, l] + tl.b[i, l]
    X, a, b = R(3), R(3, 16) * .9, R(3, 16)
    return tl, dict(X=X, a=a, b=b), loop(X, 16, lambda h, s: a[:, s] * a[:, s] * h + b[:, s])


@prog
def v18_affine_bias_reads_base_input():
    R = gen(219); i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', 8)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[i, l] * tl.H[i, l] + tl.U[i, j] * tl.X[j]
    X, a, U = R(3), R(3, 8) * .8, R(3, 3)
    return tl, dict(X=X, a=a, U=U), loop(X, 8, lambda h, s: a[:, s] * h + U @ X)


@prog
def v19_affine_bias_3d_lfirst():
    R = gen(220); i, k, l = real_axis('i', 3), real_axis('k', 2), real_axis('l', 8)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.H[i, l] * tl.c[i] + tl.G[l, i, k] * tl.V[k]
    X, c, G, V = R(3), R(3) * .8, R(8, 3, 2), R(2)
    return tl, dict(X=X, c=c, G=G, V=V), loop(X, 8, lambda h, s: h * c + G[s] @ V)


@prog
def v21_invariant_two_patterns_base_and_step():
    R = gen(221); i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.U[i, j] * tl.X[j]
    tl.H[i, l + 1] = relu(tl.G[i, l] + tl.U[j, i] * tl.H[j, l])
    X, U, G = R(3), R(3, 3) * .5, R(3, 4)
    return tl, dict(X=X, U=U, G=G), loop(U @ X, 4, lambda h, s: torch.relu(G[:, s] + U.T @ h))


@prog
def v22_softmax_where_state_second_lfirst():
    R = gen(222); j, x, l = real_axis('j', 2), norm_axis('x', 3), real_axis('l', 3)
    tl = TL(); tl.H[j, x, 0] = tl.X[j, x]
    tl.H[j, x, l + 1] = softmax(tl.D[l, j, x] * tl.H[j, x, l], where=(j > ZERO))
    X, D = R(2, 3), R(3, 2, 3)
    keep = (torch.arange(2) > 0)[:, None]
    return tl, dict(X=X, D=D), loop(
        X, 3, lambda h, s: (D[s] * h).masked_fill(~keep, float('-inf')).softmax(-1))


@prog
def v24_two_independent_scans_same_l():
    R = gen(223); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H.iteration_axis(l); tl.K.iteration_axis(l)
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[i, l] * tl.H[i, l] + tl.G[l, i]
    tl.K[i, 0] = tl.Y[i]
    tl.K[i, l + 1] = relu(tl.P[i, l] + tl.K[i, l] * tl.c[i])
    tl.Out[i] = tl.H[i, 4] + tl.K[i, 4]
    X, a, G, Y, P, c = R(3), R(3, 4), R(4, 3), R(3), R(3, 4), R(3)
    hh = loop(X, 4, lambda h, s: a[:, s] * h + G[s])
    kk = loop(Y, 4, lambda k, s: torch.relu(P[:, s] + k * c))
    return tl, dict(X=X, a=a, G=G, Y=Y, P=P, c=c), hh[:, 4] + kk[:, 4]


@prog
def v25_batch_axis_l_middle():
    R = gen(224); b, i, l = real_axis('b', 2), real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H[b, i, 0] = tl.X[b, i]
    tl.H[b, i, l + 1] = relu(tl.H[b, i, l] + tl.G[b, l, i])
    X, G = R(2, 3), R(2, 4, 3)
    return tl, dict(X=X, G=G), loop(X, 4, lambda h, s: torch.relu(h + G[:, s, :]))


@prog
def v26_affine_batch_coef_missing_axis():
    R = gen(225); b, i, l = real_axis('b', 2), real_axis('i', 3), real_axis('l', 6)
    tl = TL(); tl.H[b, i, 0] = tl.X[b, i]
    tl.H[b, i, l + 1] = tl.a[i, l] * tl.H[b, i, l] + tl.G[b, i, l]
    X, a, G = R(2, 3), R(3, 6), R(2, 3, 6)
    return tl, dict(X=X, a=a, G=G), loop(X, 6, lambda h, s: a[:, s] * h + G[:, :, s])


@prog
def v27_normalize_invariant_state_only():
    R = gen(226); j, x, l = real_axis('j', 2), norm_axis('x', 3), real_axis('l', 3)
    tl = TL(); tl.H[j, x, 0] = tl.X[j, x]
    tl.H[j, x, l + 1] = normalize(tl.C[j, x] * tl.H[j, x, l])
    X, C = R(2, 3).abs() + .1, R(2, 3).abs() + .1
    return tl, dict(X=X, C=C), loop(X, 3, lambda h, s: nrm(C * h))


@prog
def d01_coupled_invariant_two_patterns():
    R = gen(301); x, y, l = real_axis('x', 3), real_axis('y', 3), real_axis('l', 4)
    tl = TL(); tl.A.iteration_axis(l); tl.B.iteration_axis(l)
    tl.A[x, 0] = tl.X[x]; tl.B[x, 0] = tl.Y[x]
    tl.A[x, l + 1] = tl.U[x, y] * tl.B[y, l] + tl.A[x, l]
    tl.B[x, l + 1] = tl.U[y, x] * tl.A[y, l]
    X, Y, U = R(3), R(3), R(3, 3) * .6
    ref = cloop((X, Y), 4, [lambda a, b, s: U @ b + a, lambda a, b, s: U.T @ a])
    return tl, dict(X=X, Y=Y, U=U), ref, ['X', 'Y', 'U', 'U']


@prog
def d02_coupled_linear_both_members():
    R = gen(302); x, y, l = real_axis('x', 3), real_axis('y', 3), real_axis('l', 3)
    tl = TL(); tl.W.linear(x, y)
    tl.A.iteration_axis(l); tl.B.iteration_axis(l)
    tl.A[x, 0] = tl.X[x]; tl.B[y, 0] = tl.Y[y]
    tl.A[x, l + 1] = relu(tl.W[x, y] * tl.B[y, l])
    tl.B[x, l + 1] = relu(tl.W[x, y] * tl.A[y, l])
    X, Y = R(3), R(3)
    W = wval((3, 3))
    ref = cloop((X, Y), 3, [lambda a, b, s: torch.relu(b @ W), lambda a, b, s: torch.relu(a @ W)])
    return tl, dict(X=X, Y=Y), ref, ['X', 'Y']


@prog
def d03_coupled_softmax_member():
    R = gen(303); j, x, l = real_axis('j', 2), norm_axis('x', 3), real_axis('l', 3)
    tl = TL(); tl.A.iteration_axis(l); tl.B.iteration_axis(l)
    tl.A[j, x, 0] = tl.X[j, x]; tl.B[j, x, 0] = tl.Y[j, x]
    tl.A[j, x, l + 1] = softmax(tl.D[x, l, j] + tl.B[j, x, l], where=(x > ZERO))
    tl.B[j, x, l + 1] = tl.B[j, x, l] + tl.A[j, x, l]
    X, Y, D = R(2, 3), R(2, 3), R(3, 3, 2)
    keep = (torch.arange(3) > 0)[None, :]
    ref = cloop((X, Y), 3, [
        lambda a, b, s: (D[:, s, :].T + b).masked_fill(~keep, float('-inf')).softmax(-1),
        lambda a, b, s: b + a])
    return tl, dict(X=X, Y=Y, D=D), ref, ['X', 'Y', 'D']


@prog
def d04_coupled_state_mid_term_invariant_after():
    R = gen(304); x, l = real_axis('x', 3), real_axis('l', 4)
    tl = TL(); tl.A.iteration_axis(l); tl.B.iteration_axis(l)
    tl.A[x, 0] = tl.X[x]; tl.B[x, 0] = tl.Y[x]
    tl.A[x, l + 1] = tl.G[x, l] * tl.P[l, x] + tl.Q[x, l] * tl.B[x, l] * tl.Rv[x]
    tl.B[x, l + 1] = tl.Rv[x] * tl.A[x, l] + tl.B[x, l]
    X, Y, G, P, Q, Rv = R(3), R(3), R(3, 4), R(4, 3), R(3, 4), R(3) * .7
    ref = cloop((X, Y), 4, [lambda a, b, s: G[:, s] * P[s] + Q[:, s] * b * Rv,
                            lambda a, b, s: Rv * a + b])
    return tl, dict(X=X, Y=Y, G=G, P=P, Q=Q, Rv=Rv), ref, ['X', 'Y', 'G', 'P', 'Q', 'Rv', 'Rv']


@prog
def d05_coupled_base_reads_two_inputs():
    R = gen(305); x, y, l = real_axis('x', 3), real_axis('y', 3), real_axis('l', 3)
    tl = TL(); tl.A.iteration_axis(l); tl.B.iteration_axis(l)
    tl.A[x, 0] = tl.U[x, y] * tl.X[y]; tl.B[x, 0] = tl.Y[x]
    tl.A[x, l + 1] = tl.A[x, l] + tl.G[x, l]
    tl.B[x, l + 1] = tl.B[x, l] * tl.A[x, l]
    X, Y, U, G = R(3), R(3), R(3, 3), R(3, 3)
    ref = cloop((U @ X, Y), 3, [lambda a, b, s: a + G[:, s], lambda a, b, s: b * a])
    return tl, dict(X=X, Y=Y, U=U, G=G), ref, ['U', 'X', 'Y', 'G']


@prog
def w01_two_scans_same_l_terminal_group():
    R = gen(401); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H.iteration_axis(l); tl.K.iteration_axis(l)
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[i, l] * tl.H[i, l] + tl.G[l, i]
    tl.K[i, 0] = tl.Y[i]
    tl.K[i, l + 1] = relu(tl.P[i, l] + tl.K[i, l] * tl.c[i])
    X, a, G, Y, P, c = R(3), R(3, 4), R(4, 3), R(3), R(3, 4), R(3)
    ref = cloop((X, Y), 4, [lambda h, k, s: a[:, s] * h + G[s],
                            lambda h, k, s: torch.relu(P[:, s] + k * c)])
    return tl, dict(X=X, a=a, G=G, Y=Y, P=P, c=c), ref, ['X', 'Y', 'a', 'G', 'P', 'c']


@prog
def w02_scan_reads_other_history_terminal_group():
    R = gen(402); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H.iteration_axis(l); tl.K.iteration_axis(l)
    tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.H[i, l] + tl.G[i, l])
    tl.K[i, 0] = tl.Y[i]
    tl.K[i, l + 1] = tl.K[i, l] + tl.H[i, l]
    X, G, Y = R(3), R(3, 4), R(3)
    ref = cloop((X, Y), 4, [lambda h, k, s: torch.relu(h + G[:, s]), lambda h, k, s: k + h])
    return tl, dict(X=X, G=G, Y=Y), ref, ['X', 'Y', 'G']


@prog
def w03_input_named_like_state_proxy():
    R = gen(403); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.H[i, l] + tl.H_state[i, l])
    X, Hs = R(3), R(3, 4)
    return tl, {'X': X, 'H_state': Hs}, loop(X, 4, lambda h, s: torch.relu(h + Hs[:, s]))


@prog
def w04_affine_bias_term_with_relu():
    R = gen(404); i, l = real_axis('i', 3), real_axis('l', 8)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.a[i, l] * tl.H[i, l] + relu(tl.G[l, i])
    X, a, G = R(3), R(3, 8) * .8, R(8, 3)
    return tl, dict(X=X, a=a, G=G), loop(X, 8, lambda h, s: a[:, s] * h + torch.relu(G[s]))


@prog
def w05_scalar_perstep_input():
    R = gen(405); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.H[i, l] * tl.V[l] + tl.C[i])
    X, V, C = R(3), R(4), R(3)
    return tl, dict(X=X, V=V, C=C), loop(X, 4, lambda h, s: torch.relu(h * V[s] + C))


@prog
def w06_perstep_input_diagonal_ll():
    R = gen(406); i, l = real_axis('i', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = relu(tl.H[i, l] + tl.C[i] * tl.G[l, l])
    X, C, G = R(3), R(3), R(4, 4)
    return tl, dict(X=X, C=C, G=G), loop(X, 4, lambda h, s: torch.relu(h + C * G[s, s]))


@prog
def w07_affine_matrix_bias_before_coef_lfirst_N16():
    R = gen(407); i, j, l = real_axis('i', 3), real_axis('j', 3), real_axis('l', 16)
    tl = TL(); tl.H[i, 0] = tl.X[i]
    tl.H[i, l + 1] = tl.b[l, i] + tl.c[i] + tl.A[l, i, j] * tl.H[j, l]
    X, b, c, A = R(3), R(16, 3), R(3), R(16, 3, 3) * .4
    return tl, dict(X=X, b=b, c=c, A=A), loop(X, 16, lambda h, s: b[s] + c + A[s] @ h)


@prog
def r01_prebuilt_recur_linear():
    R = gen(501); x, y, l = real_axis('x', 3), real_axis('y', 3), real_axis('l', 4)
    st = TL(); st.W.linear(x, y)
    st.Y[x] = relu(st.W[x, y] * st.S[y])
    tl = TL(); tl.H[x, 0] = tl.X[x]
    tl.H.recur(l, st.to_morphism())
    X = R(3)
    W = wval((3, 3))
    return tl, dict(X=X), loop(X, 4, lambda h, s: torch.relu(h @ W)), ['X']


@prog
def r02_prebuilt_recur_plain():
    R = gen(502); x, l = real_axis('x', 3), real_axis('l', 4)
    st = TL()
    st.Y[x] = relu(st.S[x])
    tl = TL(); tl.H[x, 0] = tl.X[x] * tl.C[x]
    tl.H.recur(l, st.to_morphism())
    X, C = R(3), R(3)
    return tl, dict(X=X, C=C), loop(X * C, 4, lambda h, s: torch.relu(h)), ['X', 'C']


@prog
def t01_affine_transposed_state_read():
    R = gen(601); i, k, l = real_axis('i', 3), real_axis('k', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, k, 0] = tl.X[i, k]
    tl.H[i, k, l + 1] = tl.H[k, i, l] + tl.G[i, k, l]
    X, G = R(3, 3), R(3, 3, 4)
    return tl, dict(X=X, G=G), loop(X, 4, lambda h, s: h.T + G[:, :, s])


@prog
def t02_nonaffine_transposed_state_read():
    R = gen(602); i, k, l = real_axis('i', 3), real_axis('k', 3), real_axis('l', 4)
    tl = TL(); tl.H[i, k, 0] = tl.X[i, k]
    tl.H[i, k, l + 1] = relu(tl.H[k, i, l] + tl.G[i, k, l])
    X, G = R(3, 3), R(3, 3, 4)
    return tl, dict(X=X, G=G), loop(X, 4, lambda h, s: torch.relu(h.T + G[:, :, s]))


@prog
def t03_affine_rank2_state_matrix_left():
    R = gen(603); i, j, k, l = real_axis('i', 3), real_axis('j', 3), real_axis('k', 2), real_axis('l', 4)
    tl = TL(); tl.H[i, k, 0] = tl.X[i, k]
    tl.H[i, k, l + 1] = tl.A[i, j] * tl.H[j, k, l] + tl.G[i, k, l]
    X, A, G = R(3, 2), R(3, 3) * .5, R(3, 2, 4)
    return tl, dict(X=X, A=A, G=G), loop(X, 4, lambda h, s: A @ h + G[:, :, s])


# ---------------------------------------------------------------- runner
def external_order(tl):
    entries = _live_entries(_topo_sort_entries(tl._entries))
    internal = {lhs for lhs, _, _, _ in entries if lhs is not None}
    order, seen = [], set()
    for _, _, _, names in entries:
        for n in names:
            if n is not None and n not in internal and n not in seen:
                order.append(n); seen.add(n)
    return [n.body for n in order]


def set_params(mod):
    with torch.no_grad():
        for name, p in mod.named_parameters():
            if 'bias' in name:
                p.zero_()
            else:
                p.copy_(wval(tuple(p.shape)))


def close(a, b):
    if isinstance(b, tuple):
        if not isinstance(a, tuple) or len(a) != len(b):
            return False
        return all(close(x, y) for x, y in zip(a, b))
    if isinstance(a, tuple):
        a = a[0]
    return a.shape == b.shape and torch.allclose(a, b, atol=1e-4, rtol=1e-4, equal_nan=True)


results = {}
only = sys.argv[3:] or None
for name, fn in (PROGRAMS.items() if __name__ == '__main__' else ()):
    if only and not any(name.startswith(p) for p in only):
        continue
    rec = {}
    try:
        built = fn()
        tl, inputs, ref = built[:3]
        call = built[3] if len(built) > 3 else None
        rec['ref'] = ref
        m = tl.to_morphism()
        order = call if call is not None else external_order(tl)
        rec['order'] = order
        mod = ConstructedModule.construct(m)
        set_params(mod)
        rec['affine'] = any(getattr(s, '_has_affine', False) for s in mod.modules())
        rec['nparams'] = sum(1 for _ in mod.parameters())
        out = mod(*[inputs[k] for k in order])
        if isinstance(out, tuple) and not isinstance(ref, tuple):
            out = out[0]
        rec['out'] = tuple(o.detach() for o in out) if isinstance(out, tuple) else out.detach()
        rec['status'] = 'match' if close(rec['out'], ref) else 'MISMATCH'
    except Exception as e:  # noqa: BLE001
        rec['status'] = 'error'
        rec['err'] = f'{type(e).__name__}: {e}'.splitlines()[0][:200]
        rec['tb'] = traceback.format_exc()[-1500:]
    results[name] = rec
    print(f"{name:48s} {rec['status']:8s} affine={rec.get('affine')} params={rec.get('nparams')} "
          f"{rec.get('err', '')}")
if __name__ == '__main__':
    torch.save(results, os.path.join(os.path.dirname(os.path.abspath(__file__)), f'out_{tag}.pt'))
