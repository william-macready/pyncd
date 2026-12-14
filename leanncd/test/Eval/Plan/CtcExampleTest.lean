import Eval.Plan.ScatterSurfaceTest

/-!
# The CTC forward algorithm as a scan, in two forms

Connectionist temporal classification sums the probability of every frame labelling that collapses to a target. With the extended label
sequence `l'` (the target with a blank around every label, `S = 2L + 1` positions) the forward variable moves by THREE transitions: stay
`s → s`, advance `s → s + 1`, and skip a blank `s → s + 2`, the skip allowed only into a non-blank label that differs from `l'[s]`.
This module writes that recurrence two ways in `tlprog!` and pins both against independent oracles, in three semirings:

* **sum** (the CTC probability), **max-plus** (the Viterbi / best-alignment score, in log or any additive score) and **Boolean** (is the
  target reachable under a per-frame allowed-label table), each with the same recurrence (the declarations, `maxreduce`, the emission copy `E := Et` and the readout differ);
* **trigger form** (`ctcShift*`): the three transitions are three writers to the one state, `Z[o, t +1]` (stay), `Z[1 * q + 1, t +1]`
  (advance) and `Z[1 * r + 2, t +1]` (skip, masked by `Sk[r]`). Neither shifted row has a multi-axis slot, so it is the GROUP trigger of
  `desugarStateScatter` (record section 41) that rewrites them, one scratch per shifted writer and ONE commit;
* **k-axis form** (`ctcK*`): one writer `Z[s + k, t +1] := W[s, k] · E[s, t] · Z[s, t]` over a transition axis `k = 0, 1, 2` with a
  weight matrix `W[s, k]` (stay and advance always 1, skip = `Sk[s]`, zero for the last two sources). The row `s + k` names two axes, so it
  is the multi-axis trigger (one scratch scatter, one commit). Its destination must hold `s + k ≤ S + 1`, so the state has `S + 2` rows and
  the last two are padding that no source reads.

**Emission convention.** The state holds the PRE-emission forward variable `A_t(s) = alpha_t(s) / y_t(l'_s)`, so each step multiplies by the
emission of its SOURCE position, `Z[·, t +1] ⊕= E[s, t] · Z[s, t]`: causal, no look-ahead into the emission table. `A_0 = [1, 1, 0, …]` and the
result is `alpha_{T-1}(S-1) ⊕ alpha_{T-1}(S-2) = (Z[S-1] ⊕ Z[S-2]) · E` at the last frame. `E[o, t] = P[l'_o, t]` is gathered by a one-hot `Sel`
inside the sum programs (so the JAX gradient reaches `P`), and is an input of the tropical and Boolean ones (a one-hot gather is not a
max-plus contraction).

**Oracles** (`experiments/jax_bridge/ctc_reference.py`, which also asserts they agree with `torch.nn.functional.ctc_loss`): the textbook alpha
recursion per semiring, a brute-force sum over every length-T labelling, and `ctc_loss` itself. Two instances: MAIN (target `[1, 1, 2]`, T = 6,
a softmax of fixed logits; the repeated label forbids one skip) and DYADIC (target `[1, 2, 1]`, powers of two, so every sum and product is
exact in binary32 and binary64: a value pin that does not depend on the summation order, which differs between the two forms).
The reference evaluator, the checked binary64 plan and the checked binary32 plan are all compared. The JAX runtime and the gradient against
`ctc_loss` are pinned in `experiments/jax_bridge` (`ctc_pins`).
-/

namespace LeanNCD.Eval.Plan.CtcExampleTest
open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan LeanNCD.Eval.Plan.B5NativeTest LeanNCD.Eval.Plan.ScatterSurfaceTest Std

/-! ### The programs -/

/-- Sum, trigger form. -/
def ctcShiftSum : TLProgram := tlprog!{
  iter t = 6
  axis o : ℕ = 7
  axis q : ℕ = 6
  axis r : ℕ = 5
  tensor f32 Z(o, t), X(o), E(o, t), Pr(c, t), Sel(o, c), Sk(r), Fm(o), Prob()
  Prob[] := Fm[o] · Z[o, 5] · E[o, 5]
  Z[o, 0] := X[o]
  E[o, t] := Sel[o, c] · Pr[c, t]
  Z[o, t +1] := E[o, t] · Z[o, t]
  Z[1 * q + 1, t +1] := E[q, t] · Z[q, t]
  Z[1 * r + 2, t +1] := Sk[r] · E[r, t] · Z[r, t]
}

/-- Sum, k-axis form: the state has `S + 2 = 9` rows (the last two are padding). -/
def ctcKSum : TLProgram := tlprog!{
  iter t = 6
  axis o : ℕ = 9
  axis s : ℕ = 7
  axis k : ℕ = 3
  tensor f32 Z(o, t), X(o), E(s, t), Pr(c, t), Sel(s, c), W(s, k), Fm(s), Prob()
  Prob[] := Fm[s] · Z[s, 5] · E[s, 5]
  Z[o, 0] := X[o]
  E[s, t] := Sel[s, c] · Pr[c, t]
  Z[s + k, t +1] := W[s, k] · E[s, t] · Z[s, t]
}

/-- Max-plus (Viterbi), trigger form: the mask is additive (`0` allowed, `-inf` forbidden) and the emission table `Et` is an input that a copy `E := Et` turns into a produced tensor (a read `E[q, t]` of an INPUT table would tie `q` to the table's own axis `o`, 6 vs 7). -/
def ctcShiftMax : TLProgram := tlprog!{
  iter t = 6
  axis o : ℕ = 7
  axis q : ℕ = 6
  axis r : ℕ = 5
  tensor f32 Z(o, t), X(o), E(o, t), Et(o, t), Sk(r), Fm(o), Prob()
  Prob[] := maxreduce(Fm[o] · Z[o, 5] · E[o, 5])
  Z[o, 0] := X[o]
  E[o, t] := maxreduce(Et[o, t])
  Z[o, t +1] := maxreduce(E[o, t] · Z[o, t])
  Z[1 * q + 1, t +1] := maxreduce(E[q, t] · Z[q, t])
  Z[1 * r + 2, t +1] := maxreduce(Sk[r] · E[r, t] · Z[r, t])
}

/-- Max-plus, k-axis form. -/
def ctcKMax : TLProgram := tlprog!{
  iter t = 6
  axis o : ℕ = 9
  axis s : ℕ = 7
  axis k : ℕ = 3
  tensor f32 Z(o, t), X(o), E(s, t), Et(s, t), W(s, k), Fm(s), Prob()
  Prob[] := maxreduce(Fm[s] · Z[s, 5] · E[s, 5])
  Z[o, 0] := X[o]
  E[s, t] := maxreduce(Et[s, t])
  Z[s + k, t +1] := maxreduce(W[s, k] · E[s, t] · Z[s, t])
}

/-- Boolean (reachability under an allowed-label table), trigger form. `Closed` is the one `f32` tensor that makes the schedule binary32
(as in `boolGroup`); it carries the two accepting end states, `Fm[o] ∧ Z[o, 5] ∧ E[o, 5]`. -/
def ctcShiftBool : TLProgram := tlprog!{
  iter t = 6
  axis o : ℕ = 7
  axis q : ℕ = 6
  axis r : ℕ = 5
  predicate Z(o, t), X(o), E(o, t), Et(o, t), Sk(r), Fm(o)
  tensor f32 Closed(o)
  Closed[o] := Fm[o] · Z[o, 5] · E[o, 5]
  Z[o, 0] := X[o]
  E[o, t] := Et[o, t]
  Z[o, t +1] := E[o, t] · Z[o, t]
  Z[1 * q + 1, t +1] := E[q, t] · Z[q, t]
  Z[1 * r + 2, t +1] := Sk[r] · E[r, t] · Z[r, t]
}

/-- Boolean, k-axis form. -/
def ctcKBool : TLProgram := tlprog!{
  iter t = 6
  axis o : ℕ = 9
  axis s : ℕ = 7
  axis k : ℕ = 3
  predicate Z(o, t), X(o), E(s, t), Et(s, t), W(s, k), Fm(s)
  tensor f32 Closed(s)
  Closed[s] := Fm[s] · Z[s, 5] · E[s, 5]
  Z[o, 0] := X[o]
  E[s, t] := Et[s, t]
  Z[s + k, t +1] := W[s, k] · E[s, t] · Z[s, t]
}

/-! ### The data (the values of `ctc_reference.py`) -/

def ctcShiftSumMainX : Array Float := #[1, 1, 0, 0, 0, 0, 0]
def ctcShiftSumMainExtra : List (String × List Nat × Array Float) :=
  [("Pr", [3, 6], #[0.3314989604240915, 0.1513467673652992, 0.5897976636568125, 0.16795274738848678, 0.11271920470830459, 0.5121442915433586, 0.5465493872661796, 0.320401109026613, 0.13160164714691433, 0.7527119923042312, 0.23862655824004825, 0.08899733315712388, 0.12195165230972885, 0.5282521236080877, 0.278600689196273, 0.07933526030728197, 0.6486542370516473, 0.3988583752995175]),
   ("Sel", [7, 3], #[1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0]),
   ("Sk", [5], #[0, 0, 0, 1, 0]),
   ("Fm", [7], #[0, 0, 0, 0, 0, 1, 1])]
def ctcShiftSumDyX : Array Float := #[1, 1, 0, 0, 0, 0, 0]
def ctcShiftSumDyExtra : List (String × List Nat × Array Float) :=
  [("Pr", [3, 6], #[0.5, 0.25, 0.5, 0.25, 0.125, 0.5, 0.25, 0.5, 0.125, 0.5, 0.5, 0.25, 0.25, 0.25, 0.25, 0.125, 0.25, 0.5]),
   ("Sel", [7, 3], #[1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0]),
   ("Sk", [5], #[0, 1, 0, 1, 0]),
   ("Fm", [7], #[0, 0, 0, 0, 0, 1, 1])]
def ctcShiftMaxMainX : Array Float := #[0, 0, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf]
def ctcShiftMaxMainExtra : List (String × List Nat × Array Float) :=
  [("Et", [7, 6], #[-1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -0.6041306053367282, -1.1381816024124847, -2.02797574385531, -0.28407260468617146, -1.432855466878769, -2.4191488742256406, -1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -0.6041306053367282, -1.1381816024124847, -2.02797574385531, -0.28407260468617146, -1.432855466878769, -2.4191488742256406, -1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -2.1041306053367284, -0.6381816024124846, -1.2779757438553099, -2.5340726046861715, -0.4328554668787688, -0.9191488742256407, -1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406]),
   ("Sk", [5], #[tsNegInf, tsNegInf, tsNegInf, 0, tsNegInf]),
   ("Fm", [7], #[tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, 0, 0])]
def ctcShiftMaxDyX : Array Float := #[0, 0, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf]
def ctcShiftMaxDyExtra : List (String × List Nat × Array Float) :=
  [("Et", [7, 6], #[-1, -2, -1, -2, -3, -1, -2, -1, -3, -1, -1, -2, -1, -2, -1, -2, -3, -1, -2, -2, -2, -3, -2, -1, -1, -2, -1, -2, -3, -1, -2, -1, -3, -1, -1, -2, -1, -2, -1, -2, -3, -1]),
   ("Sk", [5], #[tsNegInf, 0, tsNegInf, 0, tsNegInf]),
   ("Fm", [7], #[tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, 0, 0])]
def ctcShiftBoolMainX : Array Float := #[1, 1, 0, 0, 0, 0, 0]
def ctcShiftBoolMainExtra : List (String × List Nat × Array Float) :=
  [("Et", [7, 6], #[1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1]),
   ("Sk", [5], #[0, 0, 0, 1, 0]),
   ("Fm", [7], #[0, 0, 0, 0, 0, 1, 1])]
def ctcShiftBoolBlockedX : Array Float := #[1, 1, 0, 0, 0, 0, 0]
def ctcShiftBoolBlockedExtra : List (String × List Nat × Array Float) :=
  [("Et", [7, 6], #[1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1]),
   ("Sk", [5], #[0, 0, 0, 1, 0]),
   ("Fm", [7], #[0, 0, 0, 0, 0, 1, 1])]
def ctcShiftBoolLastX : Array Float := #[1, 1, 0, 0, 0, 0, 0]
def ctcShiftBoolLastExtra : List (String × List Nat × Array Float) :=
  [("Et", [7, 6], #[1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1]),
   ("Sk", [5], #[0, 0, 0, 1, 0]),
   ("Fm", [7], #[0, 0, 0, 0, 0, 1, 1])]
def ctcShiftMaxTrapX : Array Float := #[0, 0, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf]
def ctcShiftMaxTrapExtra : List (String × List Nat × Array Float) :=
  [("Et", [7, 6], #[-10, -10, -10, -10, -10, -10, -1, -1, -1, -1, -1, -1, -10, -10, -10, -10, -10, -10, -1, -1, -1, -1, -1, -1, -10, -10, -10, -10, -10, -10, -1, -1, -1, -1, -1, -1, -10, -10, -10, -10, -10, -10]),
   ("Sk", [5], #[tsNegInf, tsNegInf, tsNegInf, 0, tsNegInf]),
   ("Fm", [7], #[tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, 0, 0])]
def ctcShiftBoolTrapX : Array Float := #[1, 1, 0, 0, 0, 0, 0]
def ctcShiftBoolTrapExtra : List (String × List Nat × Array Float) :=
  [("Et", [7, 6], #[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
   ("Sk", [5], #[0, 0, 0, 1, 0]),
   ("Fm", [7], #[0, 0, 0, 0, 0, 1, 1])]
def ctcKSumMainX : Array Float := #[1, 1, 0, 0, 0, 0, 0, 0, 0]
def ctcKSumMainExtra : List (String × List Nat × Array Float) :=
  [("Pr", [3, 6], #[0.3314989604240915, 0.1513467673652992, 0.5897976636568125, 0.16795274738848678, 0.11271920470830459, 0.5121442915433586, 0.5465493872661796, 0.320401109026613, 0.13160164714691433, 0.7527119923042312, 0.23862655824004825, 0.08899733315712388, 0.12195165230972885, 0.5282521236080877, 0.278600689196273, 0.07933526030728197, 0.6486542370516473, 0.3988583752995175]),
   ("Sel", [7, 3], #[1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0]),
   ("W", [7, 3], #[1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0]),
   ("Fm", [7], #[0, 0, 0, 0, 0, 1, 1])]
def ctcKSumDyX : Array Float := #[1, 1, 0, 0, 0, 0, 0, 0, 0]
def ctcKSumDyExtra : List (String × List Nat × Array Float) :=
  [("Pr", [3, 6], #[0.5, 0.25, 0.5, 0.25, 0.125, 0.5, 0.25, 0.5, 0.125, 0.5, 0.5, 0.25, 0.25, 0.25, 0.25, 0.125, 0.25, 0.5]),
   ("Sel", [7, 3], #[1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0]),
   ("W", [7, 3], #[1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0]),
   ("Fm", [7], #[0, 0, 0, 0, 0, 1, 1])]
def ctcKMaxMainX : Array Float := #[0, 0, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf]
def ctcKMaxMainExtra : List (String × List Nat × Array Float) :=
  [("Et", [7, 6], #[-1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -0.6041306053367282, -1.1381816024124847, -2.02797574385531, -0.28407260468617146, -1.432855466878769, -2.4191488742256406, -1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -0.6041306053367282, -1.1381816024124847, -2.02797574385531, -0.28407260468617146, -1.432855466878769, -2.4191488742256406, -1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406, -2.1041306053367284, -0.6381816024124846, -1.2779757438553099, -2.5340726046861715, -0.4328554668787688, -0.9191488742256407, -1.1041306053367284, -1.8881816024124847, -0.52797574385531, -1.7840726046861715, -2.1828554668787685, -0.6691488742256406]),
   ("W", [7, 3], #[0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, 0, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, tsNegInf]),
   ("Fm", [7], #[tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, 0, 0])]
def ctcKMaxDyX : Array Float := #[0, 0, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf]
def ctcKMaxDyExtra : List (String × List Nat × Array Float) :=
  [("Et", [7, 6], #[-1, -2, -1, -2, -3, -1, -2, -1, -3, -1, -1, -2, -1, -2, -1, -2, -3, -1, -2, -2, -2, -3, -2, -1, -1, -2, -1, -2, -3, -1, -2, -1, -3, -1, -1, -2, -1, -2, -1, -2, -3, -1]),
   ("W", [7, 3], #[0, 0, tsNegInf, 0, 0, 0, 0, 0, tsNegInf, 0, 0, 0, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, tsNegInf]),
   ("Fm", [7], #[tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, 0, 0])]
def ctcKBoolMainX : Array Float := #[1, 1, 0, 0, 0, 0, 0, 0, 0]
def ctcKBoolMainExtra : List (String × List Nat × Array Float) :=
  [("Et", [7, 6], #[1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1]),
   ("W", [7, 3], #[1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0]),
   ("Fm", [7], #[0, 0, 0, 0, 0, 1, 1])]
def ctcKBoolBlockedX : Array Float := #[1, 1, 0, 0, 0, 0, 0, 0, 0]
def ctcKBoolBlockedExtra : List (String × List Nat × Array Float) :=
  [("Et", [7, 6], #[1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1]),
   ("W", [7, 3], #[1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0]),
   ("Fm", [7], #[0, 0, 0, 0, 0, 1, 1])]
def ctcKBoolLastX : Array Float := #[1, 1, 0, 0, 0, 0, 0, 0, 0]
def ctcKBoolLastExtra : List (String × List Nat × Array Float) :=
  [("Et", [7, 6], #[1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1]),
   ("W", [7, 3], #[1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0]),
   ("Fm", [7], #[0, 0, 0, 0, 0, 1, 1])]
def ctcKMaxTrapX : Array Float := #[0, 0, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf]
def ctcKMaxTrapExtra : List (String × List Nat × Array Float) :=
  [("Et", [7, 6], #[-10, -10, -10, -10, -10, -10, -1, -1, -1, -1, -1, -1, -10, -10, -10, -10, -10, -10, -1, -1, -1, -1, -1, -1, -10, -10, -10, -10, -10, -10, -1, -1, -1, -1, -1, -1, -10, -10, -10, -10, -10, -10]),
   ("W", [7, 3], #[0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, 0, 0, 0, tsNegInf, 0, 0, tsNegInf, 0, 0, tsNegInf]),
   ("Fm", [7], #[tsNegInf, tsNegInf, tsNegInf, tsNegInf, tsNegInf, 0, 0])]
def ctcKBoolTrapX : Array Float := #[1, 1, 0, 0, 0, 0, 0, 0, 0]
def ctcKBoolTrapExtra : List (String × List Nat × Array Float) :=
  [("Et", [7, 6], #[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
   ("W", [7, 3], #[1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0]),
   ("Fm", [7], #[0, 0, 0, 0, 0, 1, 1])]

/-- Oracle values (`experiments/jax_bridge/ctc_reference.py`: numpy alpha == brute force == `torch ctc_loss`). -/
def oracleSumMain : Float := 0.1299952995174065
def oracleSumDy : Float := 0.083984375
def oracleMaxMain : Float := -3.656364897395104
def oracleMaxDy : Float := -7.0
/-- The accepting end states `Closed[o]` (`o = S-2, S-1`) of the Boolean oracle, for the three allowed-label tables. -/
def oracleClosedMain : Array Float := #[0, 0, 0, 0, 0, 1, 1]
def oracleClosedLast : Array Float := #[0, 0, 0, 0, 0, 0, 1]
def oracleMaxTrap : Float := -15.0
def oracleClosedTrap : Array Float := #[0, 0, 0, 0, 0, 0, 0]
def oracleClosedBlocked : Array Float := #[0, 0, 0, 0, 0, 0, 0]

/-! ### The pins -/

/-- `x` equals `y` (including equal infinities), or is within `tol` relative to `max 1 |y|`. -/
def near (x y tol : Float) : Bool := x == y || (x - y).abs ≤ tol * (max 1 y.abs)

/-- The cells of tensor `nm` in the reference, the binary64 plan and the binary32 plan (widened). -/
def legs (p : TLProgram) (nm : String) (i64 : NamedDenseEnv) (i32 : NamedDenseEnv32) :
    Option (Array Float × Array Float × Array Float) := do
  let a ← (ref64 p i64).bind fun e => e[nm]?.map (·.data)
  let b ← (run64 p i64).bind fun e => e[nm]?.map (·.data)
  let c ← (run32 p i32).bind fun e => e[nm]?.map fun t => t.data.map Float32.toFloat
  some (a, b, c)

/-- `legs` for a program with `predicate` declarations: the binary64 plan leg is `runDecl64` (as in `boolGroup`). -/
def legsBool (p : TLProgram) (nm : String) (i64 : NamedDenseEnv) (i32 : NamedDenseEnv32) :
    Option (Array Float × Array Float × Array Float) := do
  let a ← (ref64 p i64).bind fun e => e[nm]?.map (·.data)
  let b ← (runDecl64 p i64).bind fun e => e[nm]?.map (·.data)
  let c ← (run32 p i32).bind fun e => e[nm]?.map fun t => t.data.map Float32.toFloat
  some (a, b, c)

/-- Every leg holds the single value `want`: the two binary64 legs within `tol64`, the binary32 leg within `tol32`. -/
def scalarNear (p : TLProgram) (xs : Array Float) (extra : List (String × List Nat × Array Float))
    (want tol64 tol32 : Float) : Bool :=
  match legs p "Prob" (gsIn64 xs extra) (gsIn32 xs extra) with
  | some (r, d, f) =>
      r.size == 1 && d.size == 1 && f.size == 1 &&
      near (r[0]!) want tol64 && near (d[0]!) want tol64 && near (f[0]!) want tol32
  | none => false

/-- The `Closed` cells are exactly `want` in every leg (the accepting end states, 0/1). -/
def closedIs (p : TLProgram) (xs : Array Float) (extra : List (String × List Nat × Array Float)) (want : Array Float) : Bool :=
  match legsBool p "Closed" (gsIn64 xs extra) (gsIn32 xs extra) with
  | some (r, d, f) => r == want && d == want && f == want
  | none => false

-- Every program compiles through the production schedule and the capability preflight.
#guard compErr ctcShiftSum == none
#guard compErr ctcKSum == none
#guard compErr ctcShiftMax == none
#guard compErr ctcKMax == none
#guard compErr ctcShiftBool == none
#guard compErr ctcKBool == none

-- SUM, DYADIC: exact in every leg and in both forms (`0.083984375`, brute force over the 3^6 labellings).
#guard scalarNear ctcShiftSum ctcShiftSumDyX ctcShiftSumDyExtra oracleSumDy 0 0
#guard scalarNear ctcKSum ctcKSumDyX ctcKSumDyExtra oracleSumDy 0 0
-- SUM, MAIN: against `torch ctc_loss` (`-log` of this value) to binary64 rounding, binary32 to its own.
#guard scalarNear ctcShiftSum ctcShiftSumMainX ctcShiftSumMainExtra oracleSumMain 1e-13 1e-6
#guard scalarNear ctcKSum ctcKSumMainX ctcKSumMainExtra oracleSumMain 1e-13 1e-6

-- MAX-PLUS: the best alignment score. DYADIC scores are integers (`log2` of powers of two): exact. MAIN is `log P`.
#guard scalarNear ctcShiftMax ctcShiftMaxDyX ctcShiftMaxDyExtra oracleMaxDy 0 0
#guard scalarNear ctcKMax ctcKMaxDyX ctcKMaxDyExtra oracleMaxDy 0 0
#guard scalarNear ctcShiftMax ctcShiftMaxMainX ctcShiftMaxMainExtra oracleMaxMain 1e-13 1e-5
#guard scalarNear ctcKMax ctcKMaxMainX ctcKMaxMainExtra oracleMaxMain 1e-13 1e-5

-- The TRAP instances: a FORBIDDEN skip (over the blank between the repeated label 1, 1) would win. Max-plus: the blank scores -10, the labels -1, so the
-- valid best alignment pays one blank (-15), the forbidden skip would give -6. Boolean: no frame may emit the blank, so the target is unreachable
-- (all zeros), reachable if the skip were wrongly allowed. A pin that only the skip mask can pass.
#guard scalarNear ctcShiftMax ctcShiftMaxTrapX ctcShiftMaxTrapExtra oracleMaxTrap 0 0
#guard scalarNear ctcKMax ctcKMaxTrapX ctcKMaxTrapExtra oracleMaxTrap 0 0
#guard closedIs ctcShiftBool ctcShiftBoolTrapX ctcShiftBoolTrapExtra oracleClosedTrap
#guard closedIs ctcKBool ctcKBoolTrapX ctcKBoolTrapExtra oracleClosedTrap

-- BOOLEAN: under `P > 0.3` both accepting end states are reachable; forbidding the label 2 in the LAST frame keeps only the trailing blank
-- (a pin that tells the two end states apart); forbidding it in the last two frames makes the target unreachable.
#guard closedIs ctcShiftBool ctcShiftBoolMainX ctcShiftBoolMainExtra oracleClosedMain
#guard closedIs ctcKBool ctcKBoolMainX ctcKBoolMainExtra oracleClosedMain
#guard closedIs ctcShiftBool ctcShiftBoolLastX ctcShiftBoolLastExtra oracleClosedLast
#guard closedIs ctcKBool ctcKBoolLastX ctcKBoolLastExtra oracleClosedLast
#guard closedIs ctcShiftBool ctcShiftBoolBlockedX ctcShiftBoolBlockedExtra oracleClosedBlocked
#guard closedIs ctcKBool ctcKBoolBlockedX ctcKBoolBlockedExtra oracleClosedBlocked

/-! ### What the pipeline does with each form

The trigger form is the group trigger (record section 41): the stay writer is a commit TERM (no scratch), the advance and the skip each get a scratch
scatter, and ONE commit follows. The k-axis form is the multi-axis trigger: one scratch scatter, one commit. -/

private def scratchNames (p : TLProgram) : Option (List String) :=
  match p.compileToScheduled.run 0 with
  | .ok sp _ => some ((sp.decls.map Decl.name).filter (·.startsWith "Z__scatter"))
  | .error _ _ => none

#guard scratchNames ctcShiftSum == some ["Z__scatter", "Z__scatter2"]
#guard scratchNames ctcShiftMax == some ["Z__scatter", "Z__scatter2"]
#guard scratchNames ctcShiftBool == some ["Z__scatter", "Z__scatter2"]
#guard scratchNames ctcKSum == some ["Z__scatter"]
#guard scratchNames ctcKMax == some ["Z__scatter"]
#guard scratchNames ctcKBool == some ["Z__scatter"]

end LeanNCD.Eval.Plan.CtcExampleTest
