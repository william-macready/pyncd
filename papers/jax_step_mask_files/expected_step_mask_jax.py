"""Independent numpy models of the step-aware-mask JAX fixtures `kv_where` and `kv_slide`
(experiments/jax_bridge/EvalPlanNonlinSmoke.lean). Plain full-prefix recomputation from the inputs'
DEFINITIONS: no plan, no cache recurrence, no include/skew/mask table, no Lean output.

At step t (0..4) slot s holds key Wk X[s] and value Wv X[s] once written (s <= t), else 0 (Kz = Vz = 0).
`kv_where` attends over s <= t; `kv_slide` over t - 3 < s <= t (window 3). Masked slots get weight
EXACTLY 0. Outputs: Yh[:, t+1] (attention output), Ph[:, t+1] (weights, kv_slide only), Kc, Vc.

Run: python expected_step_mask_jax.py
"""
import numpy as np

T, S, K, I, V = 6, 5, 4, 3, 2  # extents t, s, k, i, v (pairwise distinct)


def gen(seed: float, n: int) -> np.ndarray:
    """The fixtures' `gqaGen seed n`: 0.6 * sin(seed + 1.7 j)."""
    return np.array([0.6 * np.sin(seed + 1.7 * j) for j in range(n)])


def inputs() -> dict:
    return {"X": gen(1.0, T * I).reshape(T, I), "Wq": gen(2.0, K * I).reshape(K, I),
            "Wk": gen(3.0, K * I).reshape(K, I), "Wv": gen(4.0, V * I).reshape(V, I)}


def model(inp: dict, window: int | None) -> dict:
    """window None: causal `s <= t`; window W: `t - W < s <= t`."""
    X, Wq, Wk, Wv = (np.asarray(inp[n], dtype=np.float64) for n in ("X", "Wq", "Wk", "Wv"))
    yh, ph = np.zeros((V, T)), np.zeros((S, T))
    kc, vc = np.zeros((S, K, T)), np.zeros((S, V, T))
    for t in range(T - 1):
        q = Wq @ X[t]
        for s in range(S):
            if s <= t:  # written at step s
                kc[s, :, t + 1], vc[s, :, t + 1] = Wk @ X[s], Wv @ X[s]
        live = [s for s in range(S) if s <= t and (window is None or s > t - window)]
        scores = np.array([q @ (Wk @ X[s]) for s in live])
        e = np.exp(scores - scores.max())
        p = e / e.sum()
        for s, w in zip(live, p):
            ph[s, t + 1] = w
            yh[:, t + 1] += w * (Wv @ X[s])
    return {"Yh": yh, "Ph": ph, "Kc": kc, "Vc": vc}


if __name__ == "__main__":
    np.set_printoptions(precision=17, linewidth=140)
    inp = inputs()
    for name, w in (("kv_where", None), ("kv_slide", 3)):
        out = model(inp, w)
        print(f"{name} Yh =\n{out['Yh']}")
        if w is not None:
            print(f"{name} Ph =\n{out['Ph']}")
    # Non-vacuity: the old coordinate-0 reading (slot 0 only), no mask, and a non-sliding window differ.
    base = model(inp, None)["Yh"]
    slide = model(inp, 3)["Yh"]
    print("max |kv_where - kv_slide| over Yh:", float(np.max(np.abs(base - slide))))
