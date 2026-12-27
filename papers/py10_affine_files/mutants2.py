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
     'return None  # the state term lacks this output axis: the step broadcasts it',
     'roles.append(AffineRole.ROW)'),
    ('M13 rank check dropped', DSL,
     'return None  # a state read of the wrong rank; the step module refuses it', 'pass'),
    ('M14 alignment compared by name (not UID)', DSL,
     'if out_ax.uid == in_ax.uid:', 'if out_ax.name == in_ax.name:'),
    # Broadcast of an output axis no operand carries (ConstructedTensorEquation).
    ('B1 broadcast skipped (axis left out of the result)', TCF,
     '        if self._broadcast:\n            shape = list(result.shape)',
     '        if False:\n            shape = list(result.shape)'),
    ('B2 unsqueeze in ascending order', TCF,
     'for k, _ in reversed(self._broadcast):', 'for k, _ in self._broadcast:'),
    ('B3 unsqueeze at the end instead of position k', TCF,
     'result = result.unsqueeze(k - self._degree_rank)', 'result = result.unsqueeze(-1)'),
    ('B4 broadcast to extent 1', TCF,
     'shape[k - self._degree_rank] = extent', 'shape[k - self._degree_rank] = 1'),
    ('B5 uncovered axes never detected', TCF,
     'return tuple(k for k, tag in enumerate(degree_tags) if tag not in used)', 'return ()'),
    ('B6 uncovered axis kept in the einsum output', TCF,
     "output_signature = ' '.join(tag for k, tag in enumerate(degree_tags) if k not in uncovered)",
     "output_signature = ' '.join(degree_tags)"),
    ('B7 unsized axis skipped instead of refused', TCF,
     '''                raise ValueError(
                    f"output axis {degree[k]} appears on no operand of this equation, so its "
                    f"values are broadcast along it, which needs a concrete size")''',
     '                continue'),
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
             'tests/test_dsl_lowering_regressions.py'],
            capture_output=True, text=True, timeout=900, cwd=P)
        killers = [ln.split(' - ')[0].split('::', 1)[-1] for ln in r.stdout.splitlines()
                   if ln.startswith('FAILED')]
        print('==', label, '|', 'KILLED by' if killers else 'SURVIVED', len(killers), 'pin(s)')
        for k in killers:
            print('    ' + k)
    finally:
        open(path, 'w').write(src)
