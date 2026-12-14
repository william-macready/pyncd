#!/usr/bin/env python3
"""Independent oracles for the CTC example (`ctc_shift` / `ctc_k`), NOT the pipeline.

Two instances over the vocabulary {0 = blank, 1, 2}:

  * MAIN    target [1, 1, 2] (a REPEATED label, so exactly one skip transition is forbidden), T = 6 frames, softmax of `LOGITS`.
            l' = [0, 1, 0, 1, 0, 2, 0] (S = 7). The values are checked against `torch.nn.functional.ctc_loss`.
  * DYADIC  target [1, 2, 1] (two allowed skips), T = 6, probabilities that are powers of two, so every product and sum is exact in binary32 and binary64:
            a hand-checkable value pin that does not depend on summation order (the two program forms add in different orders).

  * `alpha_*`  : the textbook CTC alpha recursion in three semirings (sum, max-plus / Viterbi, Boolean), independent of the model's
                 pre-emission formulation; `brute_sum` sums over every length-T frame labelling that collapses to the target.
  * torch      : `ctc_loss` value and the gradient with respect to the LOGITS through `log_softmax` (PyTorch's `ctc_loss` backward is
                 defined for a `log_softmax` output, so the logits gradient is the comparable object).

`python3 ctc_reference.py` asserts numpy == brute force == torch and prints the constants that the Lean pins and the JAX pins embed
(`--lean` prints Lean array literals, `--frozen` prints the Python constants for `evalplan_nonlin_smoke.py`). It needs torch; nothing
imports it at test time, except `evalplan_nonlin_smoke.py` and `evalplan_maxplus_smoke.py` for the numpy oracles (torch-free).
"""
import itertools
import sys

import numpy as np

C = 3


def extended(target):
    return [0] + [x for t in target for x in (t, 0)]


class Instance:
    def __init__(self, target, P):
        self.target, self.P = list(target), np.asarray(P, dtype=np.float64)
        self.LP = extended(target)
        self.S = len(self.LP)
        self.T = self.P.shape[1]
        assert self.P.shape[0] == C

    def skip_ok(self, s):
        """CTC: the skip s-2 -> s is allowed iff l'_s is not blank and differs from l'_{s-2}."""
        return s >= 2 and self.LP[s] != 0 and self.LP[s] != self.LP[s - 2]

    def skip_mask(self):
        """Indexed by the SOURCE r of the skip r -> r+2 (what both program forms consume)."""
        return [int(self.skip_ok(r + 2)) for r in range(self.S - 2)]

    def alpha(self, table, plus, times, zero, one):
        """Textbook alpha over the emission `table[c, t]`; returns alpha_{T-1}(S-1) (+) alpha_{T-1}(S-2)."""
        a = self.alpha_vec(table, plus, times, zero, one)
        return plus(a[self.S - 1], a[self.S - 2])

    def alpha_vec(self, table, plus, times, zero, one):
        """The whole last forward column alpha_{T-1}(s), s = 0 .. S-1."""
        LP, S = self.LP, self.S
        a = [zero] * S
        a[0] = times(one, table[LP[0], 0])
        a[1] = times(one, table[LP[1], 0])
        for t in range(1, self.T):
            n = [zero] * S
            for s in range(S):
                acc = a[s]
                if s >= 1:
                    acc = plus(acc, a[s - 1])
                if self.skip_ok(s):
                    acc = plus(acc, a[s - 2])
                n[s] = times(acc, table[LP[s], t])
            a = n
        return a

    def alpha_sum(self):
        return self.alpha(self.P, lambda x, y: x + y, lambda x, y: x * y, 0.0, 1.0)

    def alpha_max(self):
        return self.alpha(np.log(self.P), max, lambda x, y: x + y, -np.inf, 0.0)

    def alpha_bool(self, allow):
        return self.alpha(np.asarray(allow, dtype=bool), lambda x, y: bool(x or y), lambda x, y: bool(x and y), False, True)

    def alpha_score(self, scores):
        """Max-plus alpha over an explicit additive score table `scores[c, t]` (not necessarily `log P`)."""
        return self.alpha(np.asarray(scores, dtype=float), max, lambda x, y: x + y, -np.inf, 0.0)

    def accepting_bool(self, allow):
        """The Boolean `Closed[o]` vector: the accepting end states (S-2, S-1) that are reachable; 0 elsewhere."""
        a = self.alpha_vec(np.asarray(allow, dtype=bool), lambda x, y: bool(x or y), lambda x, y: bool(x and y), False, True)
        return [int(a[o]) if o >= self.S - 2 else 0 for o in range(self.S)]

    def brute_sum(self):
        total = 0.0
        for path in itertools.product(range(C), repeat=self.T):
            out, prev = [], None
            for c in path:
                if c != prev and c != 0:
                    out.append(c)
                prev = c
            if out == self.target:
                total += float(np.prod([self.P[c, t] for t, c in enumerate(path)]))
        return total

    def table(self, M):
        """The emission table gathered per extended position: E[o, t] = M[l'_o, t]."""
        return np.asarray(M)[self.LP, :]


LOGITS = np.array([[0.5, -0.25, 1.0, 0.0, -0.5, 0.75],
                   [1.0, 0.5, -0.5, 1.5, 0.25, -1.0],
                   [-0.5, 1.0, 0.25, -0.75, 1.25, 0.5]])


def softmax(x):
    """Over the class axis: axis 0 of a (C, T) array, and the same axis (-2) of a batched (B, C, T) one."""
    e = np.exp(x - x.max(axis=-2, keepdims=True))
    return e / e.sum(axis=-2, keepdims=True)


MAIN = Instance([1, 1, 2], softmax(LOGITS))
# Boolean: a frame may emit class c iff its probability exceeds 0.3 (MAIN); BLOCKED additionally forbids the label 2 in the last two frames,
# so the target (which ends in 2) is unreachable.
MAIN_ALLOW = MAIN.P > 0.3
BLOCKED_ALLOW = MAIN_ALLOW.copy()
BLOCKED_ALLOW[2, 4:] = False
# ... and LASTONLY forbids the label 2 in the LAST frame only: the target can still end on a trailing blank (state S-1) but not on its last label (S-2).
LASTONLY_ALLOW = MAIN_ALLOW.copy()
LASTONLY_ALLOW[2, 5] = False
# TRAP instances, built so that a FORBIDDEN skip (over the blank between the repeated label 1, 1) would win. Max-plus: the blank scores -10 and the
# labels -1 in every frame, so the valid best path pays for one blank (-15 over six frames) while the forbidden skip avoids it (-6). Boolean: no frame
# may emit the blank, so the target is unreachable, unless the repeated-label skip is wrongly allowed.
TRAP_SCORES = np.array([[-10.0] * 6, [-1.0] * 6, [-1.0] * 6])
TRAP_ALLOW = np.array([[False] * 6, [True] * 6, [True] * 6])
DYADIC = Instance([1, 2, 1], [[0.5, 0.25, 0.5, 0.25, 0.125, 0.5],
                              [0.25, 0.5, 0.125, 0.5, 0.5, 0.25],
                              [0.25, 0.25, 0.25, 0.125, 0.25, 0.5]])
# Every entry is a power of two, so every product and sum above is exact in binary32 and binary64, and `log2` of it is an integer.


class Batch:
    """Ragged sequences padded to one extended length `S` and one frame count `T`: what the batched programs consume. Sequence b has its own target
    (so its own `S_b = 2 L_b + 1` extended positions) and its own input length `T_b`. Every per-sequence quantity is computed by the SAME `Instance`
    methods the single-sequence programs use; this class only stacks and pads them. Padding: extended positions past `S_b` are blank, unreachable
    as sources of an accepted path and never read (`Fm`), the skip mask is 0 there, and the frames past `T_b` are never read (the readout gate `Gt`
    is one-hot at `T_b - 1`), so their content is arbitrary (finite: 0 * inf is NaN): the logits carry a fixed junk column there to prove it."""

    def __init__(self, targets, P, logits=None):
        self.P = np.asarray(P, dtype=np.float64)  # (B, C, T); the columns past T_b are junk
        self.logits = None if logits is None else np.asarray(logits, dtype=np.float64)  # the same, before the softmax (for torch)
        self.targets = [list(t) for t in targets]
        self.B, _, self.T = self.P.shape
        self.lengths = [self.T] * self.B
        self.S = max(2 * len(t) + 1 for t in self.targets)

    @classmethod
    def from_logits(cls, targets, logits):
        logits = np.asarray(logits, dtype=np.float64)
        return cls(targets, np.stack([softmax(lg) for lg in logits]), logits)

    def with_lengths(self, lengths):
        self.lengths = list(lengths)
        return self

    def inst(self, b):
        """The unbatched instance of sequence b (its own S_b and T_b)."""
        return Instance(self.targets[b], self.P[b][:, :self.lengths[b]])

    def pad_vec(self, rows, fill=0.0, width=None):
        width = self.S if width is None else width
        return np.array([list(r) + [fill] * (width - len(r)) for r in rows], dtype=np.float64)

    def sel(self):
        return np.stack([np.eye(C)[self.inst(b).LP + [0] * (self.S - self.inst(b).S)] for b in range(self.B)])  # (B, S, C)

    def skip_mask(self):
        return self.pad_vec([self.inst(b).skip_mask() for b in range(self.B)], width=self.S - 2)  # (B, S - 2), 0 past a sequence's own S_b - 2

    def table(self, M):
        """Per-sequence emission tables gathered per extended position, (B, S, T); `M` is (B, C, T)."""
        return np.stack([np.asarray(M[b])[self.inst(b).LP + [0] * (self.S - self.inst(b).S), :] for b in range(self.B)])

    def fm(self):
        return self.pad_vec([[1 if o >= self.inst(b).S - 2 else 0 for o in range(self.inst(b).S)] for b in range(self.B)])

    def gt(self):
        return np.array([[1.0 if t == self.lengths[b] - 1 else 0.0 for t in range(self.T)] for b in range(self.B)])

    def x0(self, pad=0):
        return np.array([[1.0, 1.0] + [0.0] * (self.S - 2 + pad)] * self.B)

    def alpha_sum(self):
        return [self.inst(b).alpha_sum() for b in range(self.B)]

    def alpha_max(self):
        return [self.inst(b).alpha_max() for b in range(self.B)]


# The batched instance: sequence 0 is MAIN (target [1, 1, 2], six frames); sequence 1 is shorter in BOTH ways: target [2, 1] (S = 5, padded to 7)
# and five input frames (column 5 of its logits is junk, a confident blank, so a readout that is not gated at frame T_b - 1 moves the value).
LOGITS_B = np.array([[0.25, 1.0, -0.5, 0.75, 0.0, 3.0],
                     [-1.0, 0.25, 1.25, -0.25, 0.5, -3.0],
                     [0.5, -0.5, 0.0, 1.0, -0.75, 0.0]])
BATCH = Batch.from_logits([[1, 1, 2], [2, 1]], np.stack([LOGITS, LOGITS_B])).with_lengths([6, 5])
# MAIN as a batch of one: the max-plus / Boolean JAX pins run ONE code path over `SINGLE` and `BATCH`.
SINGLE = Batch([MAIN.target], MAIN.P[None])
BATCH_ALLOW = BATCH.P > 0.3
# Sequence 1's junk frame (column 5) allows NOTHING: a Boolean readout taken at that frame instead of at frame 4 reads the zero vector, and an ungated readout
# (an OR over every frame) reads a different one (`[0,0,0,1,1]` against the gated `[0,0,0,0,1]`).
BATCH_ALLOW[1, :, 5] = False
# TRAP for the batch, one per direction of the skip mask. Sequence 0 takes the single-sequence trap tables: the FORBIDDEN skip (over the repeated label 1, 1) would win
# (max-plus -6 against -15; Boolean reachable only through it). Sequence 1 (target [2, 1], no repeated label) takes the same tables over five frames: its ALLOWED skip
# 2 -> 1 across the blank is the winning path and the only one (max-plus -5 against -14 without the skip; Boolean `[0,0,0,1,0]` against all zeros), so a mask that
# forbids too much is caught on sequence 1 and one that allows too much on sequence 0.
BATCH_TRAP_SCORES = np.stack([TRAP_SCORES, TRAP_SCORES])
_trap1 = TRAP_ALLOW.copy()
_trap1[:, 5] = False
BATCH_TRAP_ALLOW = np.stack([TRAP_ALLOW, _trap1])
# DYADIC batch: powers of two (exact in both precisions); sequence 1 is ragged like BATCH.
DYADIC_B_P = np.array([[0.5, 0.25, 0.5, 0.25, 0.5, 0.25],
                       [0.25, 0.5, 0.25, 0.5, 0.25, 0.5],
                       [0.25, 0.25, 0.25, 0.25, 0.25, 0.25]])
BATCH_DY = Batch([[1, 2, 1], [2, 1]], np.stack([DYADIC.P, DYADIC_B_P])).with_lengths([6, 5])


# FROZEN `torch.nn.functional.ctc_loss` results on MAIN (float64, reduction="sum"): the loss and its gradient with respect to the LOGITS through
# `log_softmax`, shape (C, T). The JAX environment has no torch; `main()` re-derives them with torch (when installed) and asserts they still agree.
TORCH_LOSS = 2.0402569867386666
TORCH_GRAD_LOGITS = [[0.056088323083858686, -0.12131777090257265, -0.34550414504684246, 0.1272415350070365, 0.05297391526105879, 0.07092632439414523],
                     [-0.17803997539358754, -0.40693435270551503, 0.06690345585056941, -0.20226740583241617, 0.08252850006103116, 0.08899733315712385],
                     [0.12195165230972885, 0.5282521236080877, 0.278600689196273, 0.07502587082537968, -0.13550241532208993, -0.15992365755126908]]


def torch_batch_values(targets, logits, lengths):
    """`ctc_loss` (reduction "sum") over a padded batch: `logits` (B, C, T), the valid frame counts `lengths`. Returns the summed loss and its
    gradient with respect to the logits, (B, C, T) (zero in the padded frames)."""
    import torch
    import torch.nn.functional as F
    lg = torch.tensor(np.transpose(np.asarray(logits), (2, 0, 1)), dtype=torch.float64, requires_grad=True)  # (T, B, C)
    lp = F.log_softmax(lg, dim=2)
    width = max(len(t) for t in targets)
    padded = torch.tensor([list(t) + [0] * (width - len(t)) for t in targets])
    loss = F.ctc_loss(lp, padded, torch.tensor(list(lengths)), torch.tensor([len(t) for t in targets]), blank=0,
                      reduction="sum", zero_infinity=False)
    loss.backward()
    return float(loss.detach()), lg.grad.numpy().transpose(1, 2, 0).copy()


def torch_values(inst, logits):
    loss, grad = torch_batch_values([inst.target], np.asarray(logits)[None], [inst.T])
    return loss, grad[0]  # gradient as (C, T)


def neg_log_prob_grad_fd(inst_target, logits, h=1e-6):
    """Central differences of -log(alpha_sum) with respect to the logits (an independent check of torch's gradient)."""
    fd = np.zeros_like(logits)
    for i in range(C):
        for j in range(logits.shape[1]):
            d = np.zeros_like(logits)
            d[i, j] = h
            up, dn = Instance(inst_target, softmax(logits + d)), Instance(inst_target, softmax(logits - d))
            fd[i, j] = (-np.log(up.alpha_sum()) + np.log(dn.alpha_sum())) / (2 * h)
    return fd


# FROZEN batched `ctc_loss` (reduction "sum") on BATCH: the summed loss and the gradient with respect to the logits, (B, C, T).
TORCH_LOSS_BATCH = 3.915035451793903
TORCH_GRAD_LOGITS_BATCH = [[[0.056088323083858686, -0.12131777090257265, -0.34550414504684246, 0.1272415350070365, 0.05297391526105879, 0.07092632439414523], [-0.17803997539358754, -0.40693435270551503, 0.06690345585056941, -0.20226740583241617, 0.08252850006103116, 0.08899733315712385], [0.12195165230972885, 0.5282521236080877, 0.278600689196273, 0.07502587082537968, -0.13550241532208993, -0.15992365755126908]], [[0.07080395597222341, -0.010006716260424662, -0.040761865098029454, -0.08486380003349407, -0.13285793907461915, 0.0], [0.1114574710502028, 0.11734656456075594, 0.09829841195808724, -0.24047539938221982, -0.018488828290680083, 0.0], [-0.18226142702242623, -0.10733984830033128, -0.05753654686005778, 0.3253391994157139, 0.15134676736529923, 0.0]]]


def lean_arr(a):
    return "#[" + ", ".join(repr(float(x)) if float(x) != int(float(x)) else str(int(float(x))) for x in np.asarray(a).reshape(-1)) + "]"


def main():
    np.set_printoptions(precision=17, linewidth=140)
    inst = MAIN
    prob = inst.alpha_sum()
    assert abs(prob - inst.brute_sum()) < 1e-15, (prob, inst.brute_sum())
    best = inst.alpha_max()
    reach, blocked = inst.alpha_bool(MAIN_ALLOW), inst.alpha_bool(BLOCKED_ALLOW)
    assert reach is True and blocked is False, (reach, blocked)
    assert MAIN.alpha_score(TRAP_SCORES) == -15.0 and MAIN.accepting_bool(TRAP_ALLOW) == [0] * 7
    # with the forbidden skip allowed the trap values change: -6 and reachable (this is what the trap pins guard)
    free = Instance(MAIN.target, MAIN.P)
    free.skip_ok = lambda s: s >= 2 and free.LP[s] != 0
    assert free.alpha_score(TRAP_SCORES) == -6.0 and free.accepting_bool(TRAP_ALLOW)[5:] == [1, 0]
    d = DYADIC
    assert d.alpha_sum() == d.brute_sum(), (d.alpha_sum(), d.brute_sum())
    # the batch: every per-sequence value is the single-sequence oracle on that sequence's own (target, frames); batched torch agrees
    bt = BATCH
    for b in range(bt.B):
        ib = bt.inst(b)
        assert abs(ib.alpha_sum() - ib.brute_sum()) < 1e-15, (b, ib.alpha_sum(), ib.brute_sum())
    for bd in range(BATCH_DY.B):
        assert BATCH_DY.inst(bd).alpha_sum() == BATCH_DY.inst(bd).brute_sum(), bd
    # the batched traps: sequence 0 needs the mask to forbid, sequence 1 needs it to allow (its one allowed skip is the only path / the best path)
    for b, (best, free_best) in enumerate(((-15.0, -6.0), (-5.0, -14.0))):
        ib = bt.inst(b)
        assert ib.alpha_score(BATCH_TRAP_SCORES[b][:, :bt.lengths[b]]) == best, (b, ib.alpha_score(BATCH_TRAP_SCORES[b][:, :bt.lengths[b]]))
        no_skip, all_skip = Instance(ib.target, ib.P), Instance(ib.target, ib.P)
        no_skip.skip_ok = lambda s: False
        all_skip.skip_ok = lambda s, i=all_skip: s >= 2 and i.LP[s] != 0
        assert (no_skip if b else all_skip).alpha_score(BATCH_TRAP_SCORES[b][:, :bt.lengths[b]]) == free_best, b
    assert bt.inst(0).accepting_bool(BATCH_TRAP_ALLOW[0][:, :6]) == [0] * 7
    assert bt.inst(1).accepting_bool(BATCH_TRAP_ALLOW[1][:, :5]) == [0, 0, 0, 1, 0]
    no_skip1 = Instance(bt.targets[1], bt.inst(1).P)
    no_skip1.skip_ok = lambda s: False
    assert no_skip1.accepting_bool(BATCH_TRAP_ALLOW[1][:, :5]) == [0] * 5
    if "--lean" in sys.argv:
        print("MAIN  Pr (C,T)   =", lean_arr(MAIN.P))
        print("MAIN  Sel (S,C)  =", lean_arr(np.eye(C)[MAIN.LP]))
        print("MAIN  skip mask  =", MAIN.skip_mask())
        print("MAIN  E (S,T)    =", lean_arr(MAIN.table(MAIN.P)))
        print("MAIN  logE (S,T) =", lean_arr(MAIN.table(np.log(MAIN.P))))
        print("MAIN  allowE     =", lean_arr(MAIN.table(MAIN_ALLOW)))
        print("BLOCK allowE     =", lean_arr(MAIN.table(BLOCKED_ALLOW)))
        print("DYAD  Pr (C,T)   =", lean_arr(DYADIC.P), " E(S,T) =", lean_arr(DYADIC.table(DYADIC.P)), " skip =", DYADIC.skip_mask())
        print("DYAD  sum =", repr(d.alpha_sum()), " max log =", repr(d.alpha_max()), " Sel =", lean_arr(np.eye(C)[DYADIC.LP]))
        for label, bb in (("BATCH", BATCH), ("BATCH_DY", BATCH_DY)):
            print(f"{label}  Pr (B,C,T) =", lean_arr(bb.P), " Sel (B,S,C) =", lean_arr(bb.sel()), " skip (B,S-2) =", lean_arr(bb.skip_mask()),
                  " Fm (B,S) =", lean_arr(bb.fm()), " Gt (B,T) =", lean_arr(bb.gt()), " X (B,S) =", lean_arr(bb.x0()))
        print("BATCH logE =", lean_arr(BATCH.table(np.log(BATCH.P))), " allowE =", lean_arr(BATCH.table(BATCH_ALLOW.astype(float))),
              " trapScoresE =", lean_arr(BATCH.table(BATCH_TRAP_SCORES)), " trapAllowE =", lean_arr(BATCH.table(BATCH_TRAP_ALLOW.astype(float))))
        print("BATCH_DY log2E =", lean_arr(BATCH_DY.table(np.log2(BATCH_DY.P))))
        return
    print("MAIN  l' =", inst.LP, " S =", inst.S, " skip mask (source r -> r+2) =", inst.skip_mask())
    print("MAIN  sum prob =", repr(prob), " -log =", repr(-np.log(prob)))
    print("MAIN  max-plus best log-score =", repr(best), " exp =", repr(float(np.exp(best))))
    print("MAIN  Boolean reachable =", reach, " blocked variant =", blocked)
    print("DYAD  l' =", d.LP, " sum prob =", repr(d.alpha_sum()), " skip mask =", d.skip_mask())
    try:
        tl, tg = torch_values(inst, LOGITS)
    except ImportError:
        sys.exit("torch is not installed here: the numpy values above are unchecked against ctc_loss")
    assert abs(tl + np.log(prob)) < 1e-12, (tl, -np.log(prob))
    assert abs(tl - TORCH_LOSS) < 1e-13 and np.abs(tg - np.asarray(TORCH_GRAD_LOGITS)).max() < 1e-13, "frozen torch constants are stale"
    fd = neg_log_prob_grad_fd(inst.target, LOGITS)
    assert np.abs(fd - tg).max() < 1e-8, np.abs(fd - tg).max()
    if "--frozen" in sys.argv:
        print("TORCH_LOSS =", repr(tl))
        print("TORCH_GRAD_LOGITS =", repr(tg.tolist()))
    btl, btg = torch_batch_values(bt.targets, bt.logits, bt.lengths)
    assert abs(btl + sum(np.log(v) for v in bt.alpha_sum())) < 1e-12, (btl, bt.alpha_sum())
    assert np.abs(btg[:, :, bt.lengths[1]:][1]).max() == 0.0, "padded frames must have zero gradient"
    for b in range(bt.B):  # the batched gradient is the stack of the single-sequence gradients (finite differences)
        fdb = neg_log_prob_grad_fd(bt.targets[b], bt.logits[b][:, :bt.lengths[b]])
        assert np.abs(fdb - btg[b][:, :bt.lengths[b]]).max() < 1e-8, (b, np.abs(fdb - btg[b][:, :bt.lengths[b]]).max())
    assert abs(btl - TORCH_LOSS_BATCH) < 1e-13 and np.abs(btg - np.asarray(TORCH_GRAD_LOGITS_BATCH)).max() < 1e-13, "frozen batched torch constants are stale"
    if "--frozen" in sys.argv:
        print("TORCH_LOSS_BATCH =", repr(btl))
        print("TORCH_GRAD_LOGITS_BATCH =", repr(btg.tolist()))
    print("OK: torch ctc_loss == numpy alpha == brute-force path sum; torch logits gradient == numpy finite differences (single and batched)")


if __name__ == "__main__":
    main()
