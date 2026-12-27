"""Classify each probe program. Usage: python compare.py <main out .pt> <branch out .pt>
(both written by ``probe.py <root> <tag>``)."""
import sys

import torch

m = torch.load(sys.argv[1], weights_only=False)
b = torch.load(sys.argv[2], weights_only=False)


def same(x, y):
    if isinstance(x, tuple) != isinstance(y, tuple):
        return False
    if isinstance(x, tuple):
        return len(x) == len(y) and all(same(p, q) for p, q in zip(x, y))
    return x.shape == y.shape and torch.allclose(x, y, atol=1e-5, rtol=1e-5, equal_nan=True)


counts = {}
for name in b:
    rm, rb = m.get(name, {'status': 'absent'}), b[name]
    sm, sb = rm['status'], rb['status']
    if sm == 'match' and sb == 'match':
        cls = 'same'
    elif sb == 'match':
        cls = 'fixed'
    elif sm == 'match':
        cls = 'REGRESSION'
    elif sm == 'error' and sb == 'error':
        cls = 'error-on-both'
    elif sb == 'MISMATCH' and sm == 'MISMATCH' and same(rm['out'], rb['out']):
        cls = 'still-wrong-on-both(same)'
    elif sb == 'MISMATCH':
        cls = 'SILENT-WRONG-ON-BRANCH' + ('' if sm != 'match' else '+REGRESSION')
    else:
        cls = 'branch-error-main-wrong'
    counts[cls] = counts.get(cls, 0) + 1
    print(f"{name:48s} {cls:28s} main={sm:8s} branch={sb:8s} order={rb.get('order')}")
    if cls not in ('same', 'fixed'):
        print(f"    main:   {rm.get('err', '')}\n    branch: {rb.get('err', '')}")
print(counts)
