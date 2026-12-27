"""Apply each hand mutant to the repo, run the affine pins in tests/test_dsl_lowering_regressions.py,
report which pins kill it, restore.  Usage: mutants2.py [M1 M7 ...]   (a SURVIVED line is a gap)"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
P = os.path.realpath(os.path.join(HERE, '..', '..')) + os.sep
DSL, TCF = P + 'data_structure/TensorDSL.py', P + 'torch_compile/torch_compile.py'

MUTANTS = [
    ('M1 role: SHARED/FREE swapped', DSL,
     'AffineRole.SHARED if out_ax.uid in coef_uids else AffineRole.FREE',
     'AffineRole.FREE if out_ax.uid in coef_uids else AffineRole.SHARED'),
    ('M2 role: ROW classified PAIRED', DSL,
     'AffineRole.PAIRED if in_ax.uid in coef_uids else AffineRole.ROW', 'AffineRole.PAIRED'),
    ('M3 torch: ROW not split (in label = out label)', TCF,
     'split = [r in (AffineRole.PAIRED, AffineRole.ROW) for r in roles]',
     'split = [r is AffineRole.PAIRED for r in roles]'),
    ('M4 unit input fed 0 instead of 1', TCF,
     'A = to_tuple(self.A_module(H0.new_ones(())))[0]', 'A = to_tuple(self.A_module(H0.new_zeros(())))[0]'),
    ('M5 unit factor not appended', DSL,
     'A_factors_stripped.append(IndexedTensor(_AFFINE_UNIT, ()))', 'pass'),
    ('M6 combine operands swapped (A1·A2)', TCF,
     'return torch.einsum(eq_a, A2, A1), torch.einsum(eq_b, A2, b1) + b2',
     'return torch.einsum(eq_a, A1, A2), torch.einsum(eq_b, A2, b1) + b2'),
    ('M7 a_left/a_right mid labels swapped', TCF,
     "a_left = ''.join(mid[p] if is_in else out[p] for p, is_in in a_dims)",
     "a_left = ''.join(inn[p] if is_in else mid[p] for p, is_in in a_dims)"),
    ('M8 FREE axes kept in A (no broadcast)', DSL,
     'tuple((p, False) for p, r in enumerate(roles) if r is not AffineRole.FREE)',
     'tuple((p, False) for p, r in enumerate(roles))'),
    ('M9 b1 read on out labels (no middle sum)', TCF,
     "f'{a_left},{m}->{o}'", "f'{a_left},{o}->{o}'"),
    ('M10 diagonal: in labels not shared', TCF,
     'inn = [inn[first[p]] for p in range(len(roles))]', 'pass'),
    ('M11 diagonal: in axis repeated in A', DSL,
     'if r is AffineRole.PAIRED and in_axis_of[p] == p))', 'if r is AffineRole.PAIRED))'),
    ('M12 uncovered output axis accepted as ROW', DSL,
     'return None  # the state term lacks this output axis; the step module refuses it',
     'roles.append(AffineRole.ROW)'),
    ('M13 rank check dropped', DSL,
     'return None  # a state read of the wrong rank; the step module refuses it', 'pass'),
    ('M14 alignment compared by name (not UID)', DSL,
     'if out_ax.uid == in_ax.uid:', 'if out_ax.name == in_ax.name:'),
]

for label, path, old, new in MUTANTS:
    if sys.argv[1:] and label.split()[0] not in sys.argv[1:]:
        continue
    src = open(path).read()
    assert src.count(old) == 1, (label, src.count(old))
    open(path, 'w').write(src.replace(old, new))
    try:
        r = subprocess.run(
            [sys.executable, '-m', 'pytest', '-q', '-p', 'no:cacheprovider', '--tb=no', '-rf',
             'tests/test_dsl_lowering_regressions.py', '-k', 'affine_scan'],
            capture_output=True, text=True, timeout=900, cwd=P)
        killers = [re.sub(r'.*\[(.*)\].*', r'\1', ln.split(' - ')[0]) for ln in r.stdout.splitlines()
                   if ln.startswith('FAILED')]
        print('==', label, '|', 'KILLED by' if killers else 'SURVIVED', len(killers), 'pin(s)')
        for k in killers:
            print('    ' + k)
    finally:
        open(path, 'w').write(src)
