"""Universal affine fast-path probe. Usage: u.py <root> check|pins|time [names...]"""
import os
import sys
import time

root = os.path.realpath(sys.argv[1])
mode = sys.argv[2]
sys.path.insert(0, root)
import data_structure.TensorDSL as T  # noqa: E402
import torch_compile.torch_compile as TC  # noqa: E402

for mod in (T, TC):
    path = os.path.realpath(mod.__file__)
    print('module:', path)
    if not path.startswith(root + os.sep):
        raise SystemExit(f'ABORT: {path} not under {root}')

src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'probe.py')).read()
sys.argv = ['probe.py', root, 'unused']
ns = {'__name__': 'probe'}
exec(compile(src, 'probe.py', 'exec'), ns)
import torch  # noqa: E402

TL, ax, gen, ZERO = ns['TL'], ns['real_axis'], ns['gen'], ns['ZERO']
E = torch.einsum


def rloop(h0, N, step):
    hs = [h0]
    for s in range(N):
        hs.append(step(hs[-1], s))
    return torch.stack(hs, dim=-1)


CASES = {}


def case(fn):
    CASES[fn.__name__] = fn
    return fn


# Each case returns (tl, inputs, ref_fn(*inputs)). Sizes: i=j=3, k=m=2, b=4; steps l=5.
@case
def E01_rank0_state():
    R = gen(1); l, k = ax('l', 5), ax('k', 3)
    tl = TL(); tl.H[0] = tl.V[k] * tl.W[k]; tl.H[l + 1] = tl.a[l] * tl.H[l] + tl.c[l]
    return tl, [R(3), R(3), R(5) * .8, R(5)], lambda V, W, a, c: rloop(V @ W, 5, lambda h, s: a[s] * h + c[s])


@case
def E02_rank1_diag():
    R = gen(2); i, l = ax('i', 3), ax('l', 5)
    tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = tl.a[i, l] * tl.H[i, l] + tl.b[i, l]
    return tl, [R(3), R(3, 5) * .8, R(3, 5)], lambda X, a, b: rloop(X, 5, lambda h, s: a[:, s] * h + b[:, s])


@case
def E03_perstep_scalar():
    R = gen(3); i, l = ax('i', 3), ax('l', 5)
    tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = tl.a[l] * tl.H[i, l] + tl.b[i, l]
    return tl, [R(3), R(5) * .8, R(3, 5)], lambda X, a, b: rloop(X, 5, lambda h, s: a[s] * h + b[:, s])


@case
def E04_invariant_vector():
    R = gen(4); i, l = ax('i', 3), ax('l', 5)
    tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = tl.a[i] * tl.H[i, l] + tl.b[i, l]
    return tl, [R(3), R(3) * .8, R(3, 5)], lambda X, a, b: rloop(X, 5, lambda h, s: a * h + b[:, s])


@case
def E05_rank2_diag():
    R = gen(5); i, k, l = ax('i', 3), ax('k', 2), ax('l', 5)
    tl = TL(); tl.H[i, k, 0] = tl.X[i, k]; tl.H[i, k, l + 1] = tl.a[i, k, l] * tl.H[i, k, l] + tl.G[i, k, l]
    return tl, [R(3, 2), R(3, 2, 5) * .8, R(3, 2, 5)], \
        lambda X, a, G: rloop(X, 5, lambda h, s: a[..., s] * h + G[..., s])


@case
def E06_free_axis_matrix():
    R = gen(6); i, j, k, l = ax('i', 3), ax('j', 3), ax('k', 2), ax('l', 5)
    tl = TL(); tl.H[i, k, 0] = tl.X[i, k]; tl.H[i, k, l + 1] = tl.A[i, j] * tl.H[j, k, l] + tl.G[i, k, l]
    return tl, [R(3, 2), R(3, 3) * .5, R(3, 2, 5)], \
        lambda X, A, G: rloop(X, 5, lambda h, s: A @ h + G[..., s])


@case
def E07_shared_paired():
    R = gen(7); b, i, j, l = ax('b', 4), ax('i', 3), ax('j', 3), ax('l', 5)
    tl = TL(); tl.H[b, i, 0] = tl.X[b, i]
    tl.H[b, i, l + 1] = tl.A[b, i, j, l] * tl.H[b, j, l] + tl.G[b, i, l]
    return tl, [R(4, 3), R(4, 3, 3, 5) * .5, R(4, 3, 5)], \
        lambda X, A, G: rloop(X, 5, lambda h, s: E('bij,bj->bi', A[..., s], h) + G[..., s])


@case
def E08_paired_shared_last():
    R = gen(8); i, j, k, l = ax('i', 3), ax('j', 3), ax('k', 2), ax('l', 5)
    tl = TL(); tl.H[i, k, 0] = tl.X[i, k]; tl.H[i, k, l + 1] = tl.A[i, k, j] * tl.H[j, k, l] + tl.G[i, k, l]
    return tl, [R(3, 2), R(3, 2, 3) * .5, R(3, 2, 5)], \
        lambda X, A, G: rloop(X, 5, lambda h, s: E('ikj,jk->ik', A, h) + G[..., s])


@case
def E09_paired_rank2_operator():
    R = gen(9); i, j, k, m, l = ax('i', 3), ax('j', 3), ax('k', 2), ax('m', 2), ax('l', 5)
    tl = TL(); tl.H[i, k, 0] = tl.X[i, k]
    tl.H[i, k, l + 1] = tl.A[i, k, j, m, l] * tl.H[j, m, l] + tl.G[i, k, l]
    return tl, [R(3, 2), R(3, 2, 3, 2, 5) * .3, R(3, 2, 5)], \
        lambda X, A, G: rloop(X, 5, lambda h, s: E('ikjm,jm->ik', A[..., s], h) + G[..., s])


@case
def E10_iverson_and_tensor():
    R = gen(10); i, l = ax('i', 3), ax('l', 5)
    tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = (i > ZERO) * tl.a[i, l] * tl.H[i, l] + tl.G[i, l]
    msk = (torch.arange(3) > 0).float()
    return tl, [R(3), R(3, 5) * .8, R(3, 5)], \
        lambda X, a, G: rloop(X, 5, lambda h, s: msk * a[:, s] * h + G[:, s])


@case
def E11_iverson_only():
    R = gen(11); i, l = ax('i', 3), ax('l', 5)
    tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = (i > ZERO) * tl.H[i, l] + tl.G[i, l]
    msk = (torch.arange(3) > 0).float()
    return tl, [R(3), R(3, 5)], lambda X, G: rloop(X, 5, lambda h, s: msk * h + G[:, s])


@case
def E12_coef_lacks_contracted():
    R = gen(12); i, j, l = ax('i', 3), ax('j', 3), ax('l', 5)
    tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = tl.c[i, l] * tl.H[j, l] + tl.b[i, l]
    return tl, [R(3) * .3, R(3, 5) * .5, R(3, 5)], \
        lambda X, c, b: rloop(X, 5, lambda h, s: c[:, s] * h.sum() + b[:, s])


@case
def E13_matrix_invariant():
    R = gen(13); i, j, l = ax('i', 3), ax('j', 3), ax('l', 5)
    tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = tl.A[i, j] * tl.H[j, l] + tl.G[i, l]
    return tl, [R(3), R(3, 3) * .5, R(3, 5)], lambda X, A, G: rloop(X, 5, lambda h, s: A @ h + G[:, s])


@case
def E14_matrix_timevarying():
    R = gen(14); i, j, l = ax('i', 3), ax('j', 3), ax('l', 5)
    tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = tl.A[i, j, l] * tl.H[j, l] + tl.G[i, l]
    return tl, [R(3), R(3, 3, 5) * .5, R(3, 5)], \
        lambda X, A, G: rloop(X, 5, lambda h, s: A[..., s] @ h + G[:, s])


@case
def E15_no_bias_diag():
    R = gen(15); i, l = ax('i', 3), ax('l', 5)
    tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = tl.a[i, l] * tl.H[i, l]
    return tl, [R(3), R(3, 5) * .8], lambda X, a: rloop(X, 5, lambda h, s: a[:, s] * h)


@case
def E16_no_bias_matrix():
    R = gen(16); i, j, l = ax('i', 3), ax('j', 3), ax('l', 5)
    tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = tl.A[i, j, l] * tl.H[j, l]
    return tl, [R(3), R(3, 3, 5) * .5], lambda X, A: rloop(X, 5, lambda h, s: A[..., s] @ h)


@case
def E17_shared_free_paired():
    R = gen(17); b, i, j, k, l = ax('b', 4), ax('i', 3), ax('j', 3), ax('k', 2), ax('l', 5)
    tl = TL(); tl.H[b, i, k, 0] = tl.X[b, i, k]
    tl.H[b, i, k, l + 1] = tl.A[b, i, j] * tl.H[b, j, k, l] + tl.G[b, i, k, l]
    return tl, [R(4, 3, 2), R(4, 3, 3) * .5, R(4, 3, 2, 5)], \
        lambda X, A, G: rloop(X, 5, lambda h, s: E('bij,bjk->bik', A, h) + G[..., s])


@case
def E18_free_before_paired_scalar():
    R = gen(18); i, j, k, l = ax('i', 3), ax('j', 3), ax('k', 2), ax('l', 5)
    tl = TL(); tl.H[k, i, 0] = tl.X[k, i]
    tl.H[k, i, l + 1] = tl.a[l] * tl.A[i, j] * tl.H[k, j, l] + tl.G[k, i, l]
    return tl, [R(2, 3), R(5) * .8, R(3, 3) * .5, R(2, 3, 5)], \
        lambda X, a, A, G: rloop(X, 5, lambda h, s: a[s] * E('ij,kj->ki', A, h) + G[..., s])


@case
def E19_iverson_only_paired_pair():
    R = gen(19); i, j, l = ax('i', 3), ax('j', 3), ax('l', 5)
    tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = (j > ZERO) * tl.c[i] * tl.H[j, l] + tl.G[i, l]
    msk = (torch.arange(3) > 0).float()
    return tl, [R(3) * .3, R(3) * .5, R(3, 5)], \
        lambda X, c, G: rloop(X, 5, lambda h, s: c * (msk @ h) + G[:, s])


@case
def E20_iverson_only_rank2():
    R = gen(20); i, k, l = ax('i', 3), ax('k', 2), ax('l', 5)
    tl = TL(); tl.H[i, k, 0] = tl.X[i, k]; tl.H[i, k, l + 1] = (k > ZERO) * tl.H[i, k, l] + tl.G[i, k, l]
    msk = (torch.arange(2) > 0).float()
    return tl, [R(3, 2), R(3, 2, 5)], lambda X, G: rloop(X, 5, lambda h, s: msk * h + G[..., s])


@case
def E21_iverson_only_paired_lower():
    R = gen(21); i, j, l = ax('i', 3), ax('j', 3), ax('l', 5)
    tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = (i > j) * tl.H[j, l] + tl.G[i, l]
    L = torch.tril(torch.ones(3, 3), -1)
    return tl, [R(3), R(3, 5)], lambda X, G: rloop(X, 5, lambda h, s: L @ h + G[:, s])


@case
def E22_repeated_in_axis():
    R = gen(22); i, j, k, l = ax('i', 3), ax('j', 3), ax('k', 3), ax('l', 5)
    tl = TL(); tl.H[i, k, 0] = tl.X[i, k]
    tl.H[i, k, l + 1] = tl.A[i, k, j] * tl.H[j, j, l] + tl.G[i, k, l]
    return tl, [R(3, 3), R(3, 3, 3) * .3, R(3, 3, 5)], \
        lambda X, A, G: rloop(X, 5, lambda h, s: E('ikj,j->ik', A, torch.diagonal(h)) + G[..., s])


REFUSE = {}  # programs the sequential step refuses: the fast path must refuse them too


def refuse(fn):
    REFUSE[fn.__name__] = fn
    return fn


@refuse
def R01_no_coef_contract():
    i, j, l = ax('i', 3), ax('j', 3), ax('l', 5)
    tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = tl.H[j, l] + tl.b[i, l]
    return tl, [torch.randn(3), torch.randn(3, 5)]


@refuse
def R02_out_missing_in_present():
    i, j, l = ax('i', 3), ax('j', 3), ax('l', 5)
    tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = tl.a[j, l] * tl.H[j, l] + tl.b[i, l]
    return tl, [torch.randn(3), torch.randn(3, 5), torch.randn(3, 5)]


@refuse
def R03_rank_mismatch():
    i, j, k, l = ax('i', 3), ax('j', 3), ax('k', 2), ax('l', 5)
    tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = tl.A[i, j, k] * tl.H[j, k, l] + tl.b[i, l]
    return tl, [torch.randn(3), torch.randn(3, 3, 2), torch.randn(3, 5)]


def run_refusals():
    fails = 0
    def err(build_module, inputs):
        try:
            first(build_module()(*inputs))
            return 'VALUE'
        except Exception as e:  # noqa: BLE001
            return f'{type(e).__name__}: {str(e)[:60]}'
    for name, fn in REFUSE.items():
        inputs = fn()[1]
        got = err(lambda: TC.ConstructedModule.construct(fn()[0].to_morphism()), inputs)
        want = err(lambda: seq_module(lambda: fn()[0]), inputs)
        ok = got != 'VALUE' and got == want
        fails += not ok
        print(f'{name:36s} {"refused as sequential" if ok else "FAIL"}: {got} | seq {want}')
    print(f'refusals: {len(REFUSE) - fails}/{len(REFUSE)} pass')


def route(m):
    return any(getattr(s, '_has_affine', False) for s in m.modules())


def first(o):
    return o[0] if isinstance(o, tuple) else o


def build(name):
    if name in CASES:
        tl, inputs, ref_fn = CASES[name]()
        return tl, inputs, ref_fn
    tl, d, ref = ns['PROGRAMS'][name]()[:3]
    tl.to_morphism()  # external_order reads the entries as to_morphism leaves them
    return tl, [d[k] for k in ns['external_order'](tl)], None


FIVE = ['u18_affine_scalar_coef', 'u24_rank2_state_batch_matrix', 'v09_iverson_in_coefficient',
        'v26_affine_batch_coef_missing_axis', 't03_affine_rank2_state_matrix_left']


def seq_module(factory):
    """Build the module from a FRESH program with the recognizer patched to decline."""
    saved = T.TL._recognize_affine
    T.TL._recognize_affine = lambda *a, **k: None
    try:
        mod = TC.ConstructedModule.construct(factory().to_morphism())
    finally:
        T.TL._recognize_affine = saved
    assert not route(mod)
    return mod


def check(name):
    """(fast, value_ok, grad_ok, msg). The reference is the plain-torch loop for E-cases and the
    stored corpus reference (value) plus the sequential module (gradient) for the corpus five."""
    tl, inputs, ref_fn = build(name)
    mod = TC.ConstructedModule.construct(tl.to_morphism())
    fast = route(mod)
    xs = [t.clone().requires_grad_(True) for t in inputs]
    out = first(mod(*xs))
    if ref_fn is not None:
        ys = [t.clone().requires_grad_(True) for t in inputs]
        ref = ref_fn(*ys)
    else:
        ref = ns['PROGRAMS'][name]()[2]
        ref = first(ref)
        smod = seq_module(lambda: ns['PROGRAMS'][name]()[0])
        ys = [t.clone().requires_grad_(True) for t in inputs]
        sref = first(smod(*ys))
        assert torch.allclose(sref, ref, atol=1e-4, rtol=1e-4), 'sequential disagrees with reference'
        ref = sref
    vok = out.shape == ref.shape and torch.allclose(out, ref, atol=1e-4, rtol=1e-4)
    gok = False
    if vok:
        w = torch.randn(out.shape, generator=torch.Generator().manual_seed(7))
        gi = [x for x in xs]
        g1 = torch.autograd.grad((out * w).sum(), gi, allow_unused=True)
        g2 = torch.autograd.grad((ref * w).sum(), ys, allow_unused=True)
        gok = all((a is None and b is None) or (a is not None and b is not None and
                  torch.allclose(a, b, atol=1e-4, rtol=1e-4)) for a, b in zip(g1, g2))
    return fast, vok, gok


def run_check():
    names = sys.argv[3:] or (FIVE + list(CASES))
    fails = 0
    for name in names:
        try:
            fast, vok, gok = check(name)
            ok = fast and vok and gok
            fails += not ok
            print(f'{name:36s} fast={fast!s:5s} value={vok!s:5s} grad={gok!s:5s} {"OK" if ok else "FAIL"}')
        except Exception as e:  # noqa: BLE001
            fails += 1
            print(f'{name:36s} ERROR {type(e).__name__}: {(str(e).splitlines() or [""])[0][:140]}')
    print(f'pins: {len(names) - fails}/{len(names)} pass')


def timeit(mod, xs_src):
    ts = []
    for _ in range(6):
        xs = [t.clone().requires_grad_(True) for t in xs_src]
        t0 = time.perf_counter()
        out = first(mod(*xs))
        t1 = time.perf_counter()
        out.sum().backward()
        t2 = time.perf_counter()
        ts.append((t1 - t0, t2 - t1))
    fw = sorted(x[0] for x in ts[1:])[2] * 1e3
    bw = sorted(x[1] for x in ts[1:])[2] * 1e3
    return fw, bw


def run_time():
    torch.manual_seed(0)
    i, j, k, l = ax('i', 64), ax('j', 64), ax('k', 4), ax('l', 512)
    def p18():
        tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = tl.a[l] * tl.H[i, l] + tl.b[i, l]; return tl

    def p20():
        tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = tl.a[i, l] * tl.H[i, l] + tl.b[i, l]; return tl

    def pmat():
        tl = TL(); tl.H[i, 0] = tl.X[i]; tl.H[i, l + 1] = tl.A[i, j, l] * tl.H[j, l] + tl.b[i, l]; return tl

    def pfree():
        tl = TL(); tl.H[i, k, 0] = tl.X[i, k]
        tl.H[i, k, l + 1] = tl.A[i, j] * tl.H[j, k, l] + tl.G[i, k, l]; return tl
    progs = {
        'u18 a[l]*H[i]': (p18, [torch.randn(64), torch.rand(512), torch.randn(64, 512)]),
        'u20 a[i,l]*H[i]': (p20, [torch.randn(64), torch.rand(64, 512), torch.randn(64, 512)]),
        'matrix A[i,j,l]*H[j]': (pmat, [torch.randn(64), torch.randn(64, 64, 512) * .1, torch.randn(64, 512)]),
        'free A[i,j]*H[j,k]': (pfree, [torch.randn(64, 4), torch.randn(64, 64) * .1, torch.randn(64, 4, 512)]),
    }
    only = sys.argv[3:]
    for label, (fac, xs) in progs.items():
        if only and not any(label.startswith(p) for p in only):
            continue
        for kind in ('fast', 'seq'):
            try:
                mod = (TC.ConstructedModule.construct(fac().to_morphism()) if kind == 'fast' else seq_module(fac))
                if route(mod) != (kind == 'fast'):
                    print(f'{label:24s} {kind}: route={route(mod)} (not the path asked for)')
                    continue
                fw, bw = timeit(mod, xs)
                print(f'{label:24s} {kind:4s} fwd {fw:8.2f} ms  bwd {bw:8.2f} ms')
            except Exception as e:  # noqa: BLE001
                print(f'{label:24s} {kind} ERROR {type(e).__name__}: {str(e)[:120]}')


if mode == 'time':
    run_time()
else:
    run_check()
    run_refusals()
