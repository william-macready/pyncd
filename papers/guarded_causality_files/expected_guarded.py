"""Independent expected values for the guarded-causality source pins (NonlinCompileTest).

Plain Python, no numpy, no Lean. Each function evaluates the DECLARATIVE reading of one pinned
program: the scan `iter t = N` has history extent N (slots 0..N-1); slot 0 is the base write and step
t = 0..N-2 writes slot t + 1, reading only slots it may legally see. A guard-false cell is removed
(Iverson factor: the term contributes the algebra's zero; mask: the entry leaves the softmax). An
all-masked softmax row is zeros. Output layout: row-major [state coordinate, slot].

Run: python3 papers/guarded_causality_files/expected_guarded.py
"""
import math

NINF = -math.inf

K0 = [0.5, -1.0]
KN = [[1, 0], [0, 1], [1, 1], [0, 0]]
QR = [[1, 0], [2, 1], [1, -1], [0, 0]]
V0 = [1.0, 2.0]
VN = [[3, 1], [-1, 2], [0, 5], [1, 1]]
Z = [[1, 2, 3, 4], [5, 6, 7, 8]]


def key_history(n):
    """Kh[k, 0] := K0[k]; Kh[k, t + 1] := Kn[t, k] -> slot -> key vector."""
    return [K0] + [KN[t] for t in range(n - 1)]


def softmax_masked(scores, keep):
    live = [x for x, m in zip(scores, keep) if m]
    if not live:
        return [0.0] * len(scores)
    mx = max(live)
    den = sum(math.exp(x - mx) for x in live)
    return [math.exp(x - mx) / den if m else 0.0 for x, m in zip(scores, keep)]


def kv_hist(mask, unary=lambda x: x, n=4, s_ext=4):
    """Pa[s.] := softmax(where mask(s, t))(unary(Kh[k, s]) . Qr[t, k]); Yh[s, t + 1] := Pa[s]."""
    kh = key_history(n)
    y = [[0.0] * n for _ in range(s_ext)]
    for t in range(n - 1):
        keep = [mask(s, t) for s in range(s_ext)]
        # A kept slot must already be written (s <= t); the masks pinned here never keep s > t.
        assert all(not m or s <= t for s, m in enumerate(keep))
        scores = [sum(unary(kh[s][k]) * QR[t][k] for k in range(2)) if keep[s] else 0.0
                  for s in range(s_ext)]
        pa = softmax_masked(scores, keep)
        for s in range(s_ext):
            y[s][t + 1] = pa[s]
    return [x for row in y for x in row]


def lin_hist(extra_z=False, n=4, s_ext=4):
    """Y[v, t + 1] := Kh[k, s] . Qr[t, k] . [s <= t] . Vh[v, s] (+ [s <= t] . Z[v, s])."""
    kh = key_history(n)
    vh = [V0] + [VN[t] for t in range(n - 1)]
    y = [[0.0] * n for _ in range(2)]
    for t in range(n - 1):
        for v in range(2):
            acc = 0.0
            for s in range(s_ext):
                if s <= t:
                    acc += sum(kh[s][k] * QR[t][k] for k in range(2)) * vh[s][v]
                    if extra_z:
                        acc += Z[v][s]
            y[v][t + 1] = acc
    return [x for row in y for x in row]


def maxplus_dp(d0, w, guard, n, s_ext):
    """D[j, t + 1] := maxreduce(D[j, s] . W[s, t] . [guard(s, t)]) in max-plus (. is +)."""
    out = []
    for init in d0:
        d = [init] + [NINF] * (n - 1)
        for t in range(n - 1):
            cands = [d[s] + w[s][t] for s in range(s_ext) if guard(s, t)]
            assert all(s <= t for s in range(s_ext) if guard(s, t))
            d[t + 1] = max(cands) if cands else NINF
        out.extend(d)
    return out


W_PREFIX = [[1, 5, 2, 7], [0, 3, 1, 2], [0, 0, 4, 1], [0, 0, 0, 6]]
W_SEG = [[1, 5, 2, 7, 3, 0, 2], [0, 3, 1, 2, NINF, 4, 1], [2, 0, 4, 1, 0, 2, 3],
         [1, 1, 0, 6, 2, NINF, 5], [0, 2, 3, 1, 4, 1, 2]]
W_ONES = [[1] * 4 for _ in range(4)]

RESULTS = [
    ("gcKvHist      where s <= t", kv_hist(lambda s, t: s <= t)),
    ("gcWhereLt     where s < t", kv_hist(lambda s, t: s < t)),
    ("gcWhereEq     where s = t", kv_hist(lambda s, t: s == t)),
    ("gcWindowMask  where s <= t and s > t - 2", kv_hist(lambda s, t: s <= t and s > t - 2)),
    ("gcUnaryMask   exp(Kh) under where s <= t", kv_hist(lambda s, t: s <= t, unary=math.exp)),
    ("gcLinHist", lin_hist()),
    ("gcGuardBoth   (d5 neighbour)", lin_hist(extra_z=True)),
    ("gcDpPrefix", maxplus_dp([0.0], W_PREFIX, lambda s, t: s <= t, 4, 4)),
    ("gcDpSegment   [s <= t and s > t - 3]",
     maxplus_dp([0.0, NINF], W_SEG, lambda s, t: s <= t and s > t - 3, 7, 5)),
    ("gcDpBare      (gcUnaryIverson neighbour)", maxplus_dp([1.0], W_ONES, lambda s, t: s <= t, 4, 4)),
]

if __name__ == "__main__":
    for name, vals in RESULTS:
        print(f"{name}: [{', '.join(repr(v) for v in vals)}]")
