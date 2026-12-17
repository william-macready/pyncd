import LeanNCD.Semantics.Plan.Step

/- Successful-step simulation and failure matching (spec 31.2-31.3) for
   boundary-injective typed allocations. Each kernel is proved against the logical
   post-state `postAnn`; `refState` is advanced one annotation at a time. -/

namespace LeanNCD.Semantics.Program.Plan

open Executor

variable {K : S → Type} {σ : Declarations S} {r : Registry K}
variable {P : Program K σ r} (π : P.Plan)

/-! ### Prefix sets one command later -/

theorem prefixAnn_succ {pc : Nat} {cmd : Command P} (h : π.commands[pc]? = some cmd) :
    π.prefixAnn (pc + 1) = π.prefixAnn pc ++ cmd := by
  simp [prefixAnn, List.take_add_one, h]

section Succ

variable {π} {pc : Nat} {a : Ann P} (h : π.commands[pc]? = some [a])
include h

theorem cons_succ (x : OccRef P) : π.Cons (pc + 1) x ↔ π.Cons pc x ∨ x ∈ a.groups := by
  simp [Cons, consList, π.prefixAnn_succ h]

theorem pub_succ (b : Address σ) :
    π.Pub (pc + 1) b ↔ π.Pub pc b ∨ b ∈ a.blocks.map DefAddr.addr := by
  simp only [Pub, pubList, π.prefixAnn_succ h, List.flatMap_append, List.map_append,
    List.mem_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, or_assoc]

theorem mat_succ (x : DefAddr P) : π.Mat (pc + 1) x ↔ π.Mat pc x ∨ x ∈ a.inits := by
  simp [Mat, matList, π.prefixAnn_succ h]

theorem ret_succ (b : Address σ) :
    π.Ret (pc + 1) b ↔ π.Ret pc b ∨ b ∈ a.rets.map DefAddr.addr := by
  simp only [Ret, retList, π.prefixAnn_succ h, List.flatMap_append, List.map_append,
    List.mem_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- An annotation that publishes nothing leaves `Pub` unchanged. -/
theorem pub_succ_of (hb : a.blocks = []) (b : Address σ) : π.Pub (pc + 1) b ↔ π.Pub pc b := by
  simp [pub_succ h, hb]

/-- An annotation that retires nothing leaves `Ret` unchanged. -/
theorem ret_succ_of (hr : a.rets = []) (b : Address σ) : π.Ret (pc + 1) b ↔ π.Ret pc b := by
  simp [ret_succ h, hr]

/-- An annotation that neither publishes nor retires leaves `Live` unchanged. -/
theorem live_succ_of (hb : a.blocks = []) (hr : a.rets = []) (b : Address σ) :
    π.Live (pc + 1) b ↔ π.Live pc b := by
  simp only [Live, pub_succ_of h hb, ret_succ_of h hr]

end Succ

theorem slotView_pub [DecidableEq σ.Tensor] {pc : Nat} {b : Address σ} :
    π.SlotView pc (.pub b) = some (place π.allocation b) ↔ π.Live pc b := by
  simp only [SlotView]
  split_ifs with hb <;> simp [hb]

theorem slotView_acc [DecidableEq σ.Tensor] {pc : Nat} {x : DefAddr P} :
    π.SlotView pc (.acc x) = some (place π.allocation x.addr) ↔ π.Mat pc x ∧ ¬ π.Pub pc x.addr := by
  simp only [SlotView]
  split_ifs with hx <;> simp [hx]

/-! ### Side conditions of one step (not yet packaged as Definition 31.1) -/

/-- initZero: each member is unpublished and no consumed occurrence targets it,
    so its logical accumulator is still the identity. -/
def InitOK (pc : Nat) (S : List (DefAddr P)) : Prop :=
  ∀ x ∈ S, ¬ π.Pub pc x.addr ∧
    ∀ o : P.Occurrence x.1, π.Cons pc ⟨x.1, o⟩ → P.destination x.1 o.1 o.2 ≠ x.2

/-- acc: the group is duplicate-free, unconsumed, and every destination was
    materialised. (Readiness, spec 29.3 condition 3, is NOT needed here: a
    successful kernel run already read every footprint address from Live.) -/
def AccOK (pc : Nat) (G : List (OccRef P)) : Prop :=
  G.Nodup ∧ ∀ x ∈ G, ¬ π.Cons pc x ∧ π.Mat pc x.target

/-- pub: the block is duplicate-free, unpublished, materialised (N1), and
    every occurrence targeting a member was consumed (spec 29.3 condition 4). -/
def PubOK (pc : Nat) (B : List (DefAddr P)) : Prop :=
  B.Nodup ∧ ∀ x ∈ B, ¬ π.Pub pc x.addr ∧ π.Mat pc x ∧
    ∀ o : P.Occurrence x.1, P.destination x.1 o.1 o.2 = x.2 → π.Cons pc ⟨x.1, o⟩

/-- retire: each member is live and not an output. Both halves of Live are safety
    conditions: re-retiring after reuse could clear a different resource's slot.
    `Decode` needs every output live. That no remaining reader exists
    is NOT stated here: it is enforced at the reader (`ReadyOK` over `Live`). -/
def RetOK (pc : Nat) (B : List (DefAddr P)) : Prop :=
  ∀ x ∈ B, π.Live pc x.addr ∧ P.output x.1.val = false

def AnnOK (pc : Nat) : Ann P → Prop
  | .initZero S => π.InitOK pc S
  | .acc G => π.AccOK pc G
  | .pub B => π.PubOK pc B
  | .retire B => π.RetOK pc B

/-- The step's side conditions at `pc` (singleton commands). -/
def StepOK (pc : Nat) : Prop := ∀ a, π.commands[pc]? = some [a] → π.AnnOK pc a

/-- Spec 29.3 condition 4 in the singleton profile. -/
def Order4 : Prop :=
  ∀ pc a, π.commands[pc]? = some [a] → ∀ y ∈ a.blocks, ∀ o : P.Occurrence y.1,
    P.destination y.1 o.1 o.2 = y.2 → π.Cons pc ⟨y.1, o⟩

/-- D9: the union half of condition 1 follows from the union half of
    condition 2 and the order condition 4. -/
theorem accFlat_complete (single : π.Singleton) (pubs : ∀ y, y ∈ π.pubFlat)
    (order : π.Order4) (x : OccRef P) : x ∈ π.accFlat := by
  obtain ⟨a, ha, hy⟩ := List.mem_flatMap.mp (pubs x.target)
  obtain ⟨cmd, hcmd, hacmd⟩ := List.mem_flatten.mp ha
  obtain ⟨a', rfl⟩ := single cmd hcmd
  obtain rfl : a = a' := by simpa using hacmd
  obtain ⟨pc, hpc⟩ := List.mem_iff_getElem?.mp hcmd
  have hc : π.Cons pc x := order pc a hpc x.target hy x.2 rfl
  obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hc
  obtain ⟨cmd', hcmd', hbcmd⟩ := List.mem_flatten.mp hb
  exact List.mem_flatMap.mpr
    ⟨b, List.mem_flatten.mpr ⟨cmd', List.mem_of_mem_take hcmd', hbcmd⟩, hxb⟩

variable [DecidableEq σ.Tensor] [∀ t : P.Defined, AddCommMonoid (K (σ.signature t.val).sort)]
variable (ops : (s : S) → ScalarOps (K s))

/-! ### `refState` one command later (defect D4) -/

theorem refState_succ (η : P.Input) {pc : Nat} {cmd : Command P}
    (h : π.commands[pc]? = some cmd) :
    π.refState ops η (pc + 1) = (π.refState ops η pc).bind (fun c => cmd.foldlM (postAnn ops) c) := by
  simp only [refState, π.prefixAnn_succ h, List.foldlM_append]
  rfl

/-- D4: with singleton commands, the next related state is exactly the
    post-state of the command's one annotation. -/
theorem refState_succ_single (η : P.Input) {pc : Nat} {a : Ann P}
    (h : π.commands[pc]? = some [a]) :
    π.refState ops η (pc + 1) = (π.refState ops η pc).bind (fun c => postAnn ops c a) := by
  rw [π.refState_succ ops η h]
  congr 1
  funext c
  simp only [List.foldlM_cons, List.foldlM_nil]
  cases postAnn ops c a <;> rfl

/-! ### Published store after a block -/

omit [∀ t : P.Defined, AddCommMonoid (K (σ.signature t.val).sort)] in
theorem publish_published_ne (c : P.Running) (x : DefAddr P) {b : Address σ} (hne : x.addr ≠ b) :
    (Executor.publish P c x.1 x.2).published b = c.published b := by
  letI := addressEq (σ := σ)
  change Function.update c.published x.addr _ b = _
  exact Function.update_of_ne (Ne.symm hne) _ _

omit [∀ t : P.Defined, AddCommMonoid (K (σ.signature t.val).sort)] in
theorem publishBlock_published_not_mem (c : P.Running) (B : List (DefAddr P)) {b : Address σ}
    (h : ∀ y ∈ B, y.addr ≠ b) : (publishBlock P c B).published b = c.published b := by
  induction B generalizing c with
  | nil => rfl
  | cons x B ih =>
    change (publishBlock P (Executor.publish P c x.1 x.2) B).published b = _
    rw [ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      publish_published_ne c x (h x List.mem_cons_self)]

omit [∀ t : P.Defined, AddCommMonoid (K (σ.signature t.val).sort)] in
theorem publishBlock_published_mem (c : P.Running) (B : List (DefAddr P)) {y : DefAddr P}
    (hy : y ∈ B) : (publishBlock P c B).published y.addr = some (c.accumulators y.1 y.2) := by
  induction B generalizing c with
  | nil => cases hy
  | cons x B ih =>
    change (publishBlock P (Executor.publish P c x.1 x.2) B).published y.addr = _
    by_cases hB : y ∈ B
    · rw [ih _ hB]
      rfl
    · have hyx : y = x := by simpa [hB] using hy
      subst hyx
      rw [publishBlock_published_not_mem _ _ (fun z hz e => hB (by rw [← DefAddr.addr_injective e]; exact hz))]
      letI := addressEq (σ := σ)
      change Function.update c.published y.addr _ y.addr = _
      exact Function.update_self _ _ _

omit [∀ t : P.Defined, AddCommMonoid (K (σ.signature t.val).sort)] in
theorem publishBlock_isSome (c : P.Running) (B : List (DefAddr P)) (b : Address σ) :
    ((publishBlock P c B).published b).isSome = true ↔
      (c.published b).isSome = true ∨ b ∈ B.map DefAddr.addr := by
  by_cases hb : b ∈ B.map DefAddr.addr
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    refine ⟨fun _ => Or.inr hb, fun _ => ?_⟩
    rw [publishBlock_published_mem c B hy]
    rfl
  · have h : ∀ y ∈ B, y.addr ≠ b := fun y hy e => hb (List.mem_map.mpr ⟨y, hy, e⟩)
    simp [publishBlock_published_not_mem c B h, hb]

/-! ### R2 from `refState` success alone -/

theorem postAnn_bookkeeping {c d : P.Running} {a : Ann P} (h : postAnn ops c a = some d) :
    (∀ t o, o ∈ d.pending t ↔ o ∈ c.pending t ∧ (⟨t, o⟩ : OccRef P) ∉ a.groups) ∧
    (∀ b, (d.published b).isSome = true ↔
      (c.published b).isSome = true ∨ b ∈ a.blocks.map DefAddr.addr) := by
  cases a with
  | acc G =>
    simp only [postAnn, postAcc] at h
    split_ifs at h
    cases h
    exact ⟨fun t o => accumulateBatch_pending P c G _ t o,
      fun b => by simp [Ann.blocks, accumulateBatch_published]⟩
  | pub B =>
    simp only [postAnn, postPub] at h
    split_ifs at h
    cases h
    exact ⟨fun t o => by simp [Ann.groups, publishBlock_pending],
      fun b => publishBlock_isSome c B b⟩
  | initZero S =>
    cases h
    exact ⟨fun t o => by simp [Ann.groups], fun b => by simp [Ann.blocks]⟩
  | retire B =>
    cases h
    exact ⟨fun t o => by simp [Ann.groups], fun b => by simp [Ann.blocks]⟩

theorem foldlM_bookkeeping (anns : List (Ann P)) {c d : P.Running}
    (h : anns.foldlM (postAnn ops) c = some d) :
    (∀ t o, o ∈ d.pending t ↔ o ∈ c.pending t ∧ (⟨t, o⟩ : OccRef P) ∉ anns.flatMap Ann.groups) ∧
    (∀ b, (d.published b).isSome = true ↔
      (c.published b).isSome = true ∨ b ∈ (anns.flatMap Ann.blocks).map DefAddr.addr) := by
  induction anns generalizing c with
  | nil =>
    cases h
    simp
  | cons a as ih =>
    rw [List.foldlM_cons] at h
    cases hc : postAnn ops c a with
    | none => simp [hc] at h
    | some c' =>
      simp only [hc, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨p1, b1⟩ := postAnn_bookkeeping ops hc
      obtain ⟨p2, b2⟩ := ih h
      refine ⟨fun t o => ?_, fun b => ?_⟩
      · rw [p2, p1]
        simp only [List.flatMap_cons, List.mem_append, not_or]
        tauto
      · rw [b2, b1]
        simp only [List.flatMap_cons, List.map_append, List.mem_append]
        tauto

/-- R2 holds of every successful logical prefix state: no coverage hypothesis
    is needed (success of each `postAnn` already forces the disjointness). -/
theorem refState_R2 {η : P.Input} {pc : Nat} {c : P.Running}
    (h : π.refState ops η pc = some c) :
    (∀ t o, o ∈ c.pending t ↔ ¬ π.Cons pc ⟨t, o⟩) ∧
    (∀ b, (c.published b).isSome = true ↔ π.Pub pc b) := by
  obtain ⟨hp, hb⟩ := foldlM_bookkeeping ops _ h
  refine ⟨fun t o => ?_, fun b => ?_⟩
  · rw [hp]
    simp [Program.initial, Cons, consList]
  · rw [hb]
    simp only [Pub, pubList, Program.initial, Option.isSome_map]
    rw [η.property b.1]

/-! ### Reference facts used by the kernels (R1 via the conservation invariant) -/

/-- An unconsumed-into accumulator is still the identity (defect D1: only R1
    pins it). -/
theorem acc_zero_of_unconsumed {η : P.Input} {pc : Nat} {M : Memory K π.allocation} {c : P.Running}
    (hR : π.R ops η pc M c) (x : DefAddr P)
    (h : ∀ o : P.Occurrence x.1, π.Cons pc ⟨x.1, o⟩ → P.destination x.1 o.1 o.2 ≠ x.2) :
    c.accumulators x.1 x.2 = 0 := by
  obtain ⟨values, inv⟩ := P.reachable_invariant ops η hR.reach
  rw [inv.conservation]
  unfold Program.spent
  refine Finset.sum_eq_zero (fun o _ => ?_)
  by_cases hp : o ∈ c.pending x.1
  · simp [hp]
  · have hc : π.Cons pc ⟨x.1, o⟩ := by
      by_contra hn
      exact hp ((hR.pending x.1 o).mpr hn)
    simp [hp, h o hc]

/-- A pending occurrence never targets a published address. -/
theorem dest_not_pub {η : P.Input} {pc : Nat} {M : Memory K π.allocation} {c : P.Running}
    (hR : π.R ops η pc M c) {x : OccRef P} (hx : ¬ π.Cons pc x) : ¬ π.Pub pc x.dest := by
  intro hp
  obtain ⟨values, inv⟩ := P.reachable_invariant ops η hR.reach
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((hR.published _).mpr hp)
  exact (inv.published x.1 _ v hv).1 x.2 ((hR.pending x.1 x.2).mpr hx) rfl

/-- The read view never invents values: whatever it returns is the reference value. -/
theorem readPub_le {η : P.Input} {pc : Nat} {M : Memory K π.allocation} {c : P.Running}
    (hR : π.R ops η pc M c) (a : Address σ) (v : K (σ.signature a.1).sort)
    (h : π.readPub pc M a = some v) : c.published a = some v := by
  by_cases hl : π.Live pc a
  · rw [← π.readPub_eq ops hR hl]
    exact h
  · unfold readPub at h
    rw [if_neg hl] at h
    cases h

/-! ### Memory effects of the kernels -/

omit [∀ t : P.Defined, AddCommMonoid (K (σ.signature t.val).sort)] in
theorem writeDef_ne (M : Memory K π.allocation) (x : DefAddr P)
    (v : K (σ.signature x.1.val).sort) {ξ : Slot π.allocation}
    (h : place π.allocation x.addr ≠ ξ) : π.writeDef M x v ξ = M ξ :=
  Function.update_of_ne (Ne.symm h) _ _

omit [∀ t : P.Defined, AddCommMonoid (K (σ.signature t.val).sort)] in
theorem writeDef_self (M : Memory K π.allocation) (x : DefAddr P)
    (v : K (σ.signature x.1.val).sort) :
    readSlot π.allocation (π.writeDef M x v) x.addr = some v := by
  simp [readSlot_eq_cast, writeDef, Function.update_self]
  rfl

theorem execInit_not_mem (S : List (DefAddr P)) (M : Memory K π.allocation)
    {ξ : Slot π.allocation} (h : ∀ x ∈ S, place π.allocation x.addr ≠ ξ) :
    π.execInit S M ξ = M ξ := by
  induction S generalizing M with
  | nil => rfl
  | cons x S ih =>
    change π.execInit S (π.writeDef M x 0) ξ = _
    rw [ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      π.writeDef_ne _ _ _ (h x List.mem_cons_self)]

theorem execInit_mem (S : List (DefAddr P)) (M : Memory K π.allocation)
    {y : DefAddr P} (hy : y ∈ S)
    (safe : ∀ x ∈ S, place π.allocation x.addr = place π.allocation y.addr → x = y) :
    readSlot π.allocation (π.execInit S M) y.addr = some (0 : K (σ.signature y.1.val).sort) := by
  induction S generalizing M with
  | nil => cases hy
  | cons x S ih =>
    change readSlot π.allocation (π.execInit S (π.writeDef M x 0)) y.addr = _
    by_cases hS : y ∈ S
    · exact ih _ hS (fun z hz => safe z (List.mem_cons_of_mem _ hz))
    · have hyx : y = x := by simpa [hS] using hy
      subst hyx
      rw [readSlot_congr π.allocation (π.execInit_not_mem _ _
        (fun z hz e => hS (safe z (List.mem_cons_of_mem _ hz) e ▸ hz)))]
      exact π.writeDef_self _ _ _

omit [∀ t : P.Defined, AddCommMonoid (K (σ.signature t.val).sort)] in
theorem execRet_not_mem (B : List (DefAddr P)) (M : Memory K π.allocation)
    {ξ : Slot π.allocation} (h : ∀ x ∈ B, place π.allocation x.addr ≠ ξ) :
    π.execRet B M ξ = M ξ := by
  induction B generalizing M with
  | nil => rfl
  | cons x B ih =>
    change π.execRet B (Function.update M (place π.allocation x.addr) none) ξ = _
    rw [ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      Function.update_of_ne (Ne.symm (h x List.mem_cons_self)) _ _]

omit [∀ t : P.Defined, AddCommMonoid (K (σ.signature t.val).sort)] in
theorem execRet_none (B : List (DefAddr P)) (M : Memory K π.allocation)
    {ξ : Slot π.allocation} (h : M ξ = none) : π.execRet B M ξ = none := by
  induction B generalizing M with
  | nil => exact h
  | cons x B ih =>
    apply ih
    change Function.update M (place π.allocation x.addr) none ξ = none
    by_cases e : ξ = place π.allocation x.addr
    · subst ξ
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne e]
      exact h

omit [∀ t : P.Defined, AddCommMonoid (K (σ.signature t.val).sort)] in
theorem execRet_mem (B : List (DefAddr P)) (M : Memory K π.allocation)
    {y : DefAddr P} (hy : y ∈ B) : π.execRet B M (place π.allocation y.addr) = none := by
  induction B generalizing M with
  | nil => cases hy
  | cons x B ih =>
    change π.execRet B (Function.update M (place π.allocation x.addr) none)
      (place π.allocation y.addr) = _
    by_cases hB : y ∈ B
    · exact ih _ hB
    · have hyx : y = x := by simpa [hB] using hy
      subst hyx
      exact π.execRet_none _ _ (Function.update_self _ _ _)

theorem addAt_some {v : Values P} {M M₁ : Memory K π.allocation} {x : OccRef P}
    (h : π.addAt v M x = some M₁) :
    ∃ a, readSlot π.allocation M x.dest = some a ∧
      M₁ = π.writeDef M x.target (addVal x a (v x)) := by
  unfold addAt at h
  split at h
  · rename_i a ha
    cases h
    exact ⟨a, ha, rfl⟩
  · contradiction

theorem commit_other {v : Values P} (G : List (OccRef P)) {M M' : Memory K π.allocation}
    (h : G.foldlM (π.addAt v) M = some M') {ξ : Slot π.allocation}
    (hb : ∀ x ∈ G, place π.allocation x.dest ≠ ξ) : M' ξ = M ξ := by
  induction G generalizing M with
  | nil =>
    cases h
    rfl
  | cons x G ih =>
    rw [List.foldlM_cons] at h
    cases h₁ : π.addAt v M x with
    | none => simp [h₁] at h
    | some M₁ =>
      simp only [h₁, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨a, _, rfl⟩ := π.addAt_some h₁
      rw [ih h (fun y hy => hb y (List.mem_cons_of_mem _ hy))]
      exact π.writeDef_ne _ _ _ (hb x List.mem_cons_self)

theorem single_target (x : OccRef P) (w : K (σ.signature x.1.val).sort) :
    single P x w x.target.1 x.target.2 = w := by
  simp [single, OccRef.target]

theorem single_ne (x : OccRef P) (w : K (σ.signature x.1.val).sort) (y : DefAddr P)
    (h : y.addr ≠ x.dest) : single P x w y.1 y.2 = 0 := by
  obtain ⟨u, q⟩ := y
  obtain ⟨t, o⟩ := x
  by_cases hut : u = t
  · subst hut
    have hq : P.destination u o.1 o.2 ≠ q := fun e => h (by simp [DefAddr.addr, OccRef.dest, e])
    simp [single, hq]
  · simp [single, Pi.single_eq_of_ne hut]

/-- A committed group adds exactly `Δ_G` at every defined address. -/
theorem commit_def {v : Values P} (G : List (OccRef P)) {M M' : Memory K π.allocation}
    (h : G.foldlM (π.addAt v) M = some M') (y : DefAddr P)
    (safe : ∀ x ∈ G, place π.allocation x.dest = place π.allocation y.addr → x.target = y) :
    readSlot π.allocation M' y.addr =
      (readSlot π.allocation M y.addr).map (fun a => a + delta P G v y.1 y.2) := by
  induction G generalizing M with
  | nil =>
    cases h
    simp [delta]
    rfl
  | cons x G ih =>
    rw [List.foldlM_cons] at h
    cases h₁ : π.addAt v M x with
    | none => simp [h₁] at h
    | some M₁ =>
      simp only [h₁, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨a, ha, rfl⟩ := π.addAt_some h₁
      rw [ih h (fun z hz => safe z (List.mem_cons_of_mem _ hz))]
      have hd : delta P (x :: G) v y.1 y.2 = single P x (v x) y.1 y.2 + delta P G v y.1 y.2 := by
        simp only [delta, List.map_cons, List.sum_cons, Pi.add_apply]
      rw [hd]
      by_cases hy : y.addr = x.dest
      · obtain rfl : y = x.target := DefAddr.addr_injective hy
        change readSlot π.allocation M x.target.addr = some a at ha
        -- stated with `have` (checked at default transparency): `rw [π.writeDef_self]` cannot
        -- see through the `K (σ.signature x.dest.fst).sort` vs `K (σ.signature ↑x.fst).sort` mismatch.
        have e1 : readSlot π.allocation (π.writeDef M x.target (addVal x a (v x)))
            x.target.addr = some (addVal x a (v x)) := π.writeDef_self M x.target _
        rw [e1, ha, single_target]
        simp only [addVal, Option.map_some]
        exact congrArg some (add_assoc (G := K (σ.signature x.1.val).sort) a (v x) _)
      · have hne : place π.allocation x.dest ≠ place π.allocation y.addr := by
          intro e
          exact hy (congrArg DefAddr.addr (safe x List.mem_cons_self e)).symm
        have e2 : readSlot π.allocation (π.writeDef M x.target (addVal x a (v x))) y.addr =
            readSlot π.allocation M y.addr :=
          readSlot_congr π.allocation (π.writeDef_ne M x.target _ hne)
        rw [e2, single_ne x (v x) y hy, zero_add]

/-! ### The evaluation phase -/

omit [DecidableEq σ.Tensor] in
/-- Readiness is stable under extending the partial store. -/
theorem evalReady_of_le {Γ : Type} {τ : Ty S} (p q : PartialStore K σ)
    (hpq : ∀ a v, p a = some v → q a = some v) (e : Expr K σ r Γ τ) (γ : Γ)
    {w : Option (Value K τ)} (h : evalReady ops p e γ = .evaluated w) :
    evalReady ops q e γ = .evaluated w := by
  unfold evalReady at h ⊢
  split_ifs at h with hc
  · have hc' := (checkReads_iff p _).mp hc
    have hagree : ∀ a ∈ footprint e γ, p a = q a := fun a ha => by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hc' a ha)
      rw [hv, hpq a v hv]
    have hq : checkReads q (footprint e γ) = true :=
      (checkReads_iff q _).mpr (fun a ha => by rw [← hagree a ha]; exact hc' a ha)
    rw [if_pos hq]
    cases h
    exact congrArg ReadyResult.evaluated (evalWith_stable ops e γ q p (fun a ha => (hagree a ha).symm))

theorem delta_congr {G : List (OccRef P)} {v w : Values P} (h : ∀ x ∈ G, v x = w x) :
    delta P G v = delta P G w := by
  unfold delta
  congr 1
  exact List.map_congr_left (fun x hx => by rw [h x hx])

omit [DecidableEq σ.Tensor] [∀ t : P.Defined, AddCommMonoid (K (σ.signature t.val).sort)] in
theorem scanGroup_ne_ok (A : Allocation P) (p : PartialStore K σ)
    (G : List (OccRef P)) (M : Memory K A) :
    scanGroup ops A p G ≠ some (.ok M) := by
  induction G with
  | nil => simp [scanGroup]
  | cons x G ih =>
    unfold scanGroup
    split <;> simp_all

omit [DecidableEq σ.Tensor] in
theorem scanGroup_none {A : Allocation P} {p : PartialStore K σ} {G : List (OccRef P)}
    (h : scanGroup ops A p G = none) :
    ∀ x ∈ G, evalReady ops p (P.body x.1 x.2.1) x.2.2 = .evaluated (some (valuesOn ops p x)) := by
  induction G with
  | nil => simp
  | cons x G ih =>
    unfold scanGroup at h
    split at h
    · contradiction
    · contradiction
    · rename_i w hw
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [hw]
        simp [valuesOn, valueOn, hw]
      · exact ih h y hy

omit [DecidableEq σ.Tensor] [∀ t : P.Defined, AddCommMonoid (K (σ.signature t.val).sort)] in
theorem scanGroup_semFail {A : Allocation P} {p : PartialStore K σ}
    {G : List (OccRef P)} {o : OccRef P}
    (h : scanGroup ops A p G = some (.semFail o)) :
    o ∈ G ∧ evalReady ops p (P.body o.1 o.2.1) o.2.2 = .evaluated none := by
  induction G with
  | nil => simp [scanGroup] at h
  | cons x G ih =>
    unfold scanGroup at h
    split at h
    · simp at h
    · rename_i hx
      cases h
      exact ⟨List.mem_cons_self, hx⟩
    · obtain ⟨hm, he⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, he⟩

omit [DecidableEq σ.Tensor] [∀ t : P.Defined, AddCommMonoid (K (σ.signature t.val).sort)] in
theorem evalValue_eq (c : P.Running) (x : OccRef P) :
    evalValue ops c x = valueOn ops c.published x := rfl

/-! ### Step simulation, one kernel at a time -/

section Steps

variable {π} {η : P.Input} {pc : Nat} {M M' : Memory K π.allocation} {c : P.Running}

theorem step_init {S : List (DefAddr P)} (hR : π.R ops η pc M c)
    (hc : π.refState ops η pc = some c) (hcmd : π.commands[pc]? = some [.initZero S])
    (ok : π.InitOK pc S) (layout : π.LayoutOK (pc + 1)) :
    π.refState ops η (pc + 1) = some c ∧ π.R ops η (pc + 1) (π.execInit S M) c ∧
      Execution P ops [] (.running c) (.running c) := by
  have hc' : π.refState ops η (pc + 1) = some c := by
    rw [π.refState_succ_single ops η hcmd, hc]
    rfl
  obtain ⟨r2p, r2b⟩ := π.refState_R2 ops hc'
  have unpub : ∀ y : DefAddr P, ¬ π.Pub (pc + 1) y.addr → ¬ π.Pub pc y.addr :=
    fun y hn h => hn ((pub_succ hcmd _).mpr (.inl h))
  have initView : ∀ x ∈ S, π.SlotView (pc + 1) (.acc x) =
      some (place π.allocation x.addr) := fun x hx => (π.slotView_acc).mpr
    ⟨(mat_succ hcmd x).mpr (.inr hx),
      fun hp => (ok x hx).1 ((pub_succ_of hcmd rfl _).mp hp)⟩
  refine ⟨hc', ⟨hR.reach, r2p, r2b, ?_, ?_, ?_, ?_, ?_⟩, .nil _⟩
  · intro b hb
    have hl : π.Live pc b := (live_succ_of hcmd rfl rfl b).mp ((π.slotView_pub).mp hb)
    rw [readSlot_congr π.allocation (π.execInit_not_mem S M
      (fun x hx => layout.ne (initView x hx) hb (by intro e; cases e)))]
    exact hR.pubSlot b ((π.slotView_pub).mpr hl)
  · intro y hy
    obtain ⟨hm, hnp⟩ := (π.slotView_acc).mp hy
    by_cases hS : y ∈ S
    · have safe : ∀ x ∈ S, place π.allocation x.addr = place π.allocation y.addr → x = y := by
        intro x hx e
        exact Resource.acc.inj (layout _ _ _ (e ▸ initView x hx) hy)
      rw [π.execInit_mem S M hS safe, π.acc_zero_of_unconsumed ops hR y (ok y hS).2]
    · rw [readSlot_congr π.allocation (π.execInit_not_mem S M (fun x hx =>
        layout.ne (initView x hx) hy (fun e => hS (Resource.acc.inj e ▸ hx))))]
      have hm' : π.Mat pc y := by simpa [mat_succ hcmd, Ann.inits, hS] using hm
      exact hR.accSlot y ((π.slotView_acc).mpr ⟨hm', unpub y hnp⟩)
  · intro y hnp hcons
    have hcons' : ∃ o : P.Occurrence y.1, π.Cons pc ⟨y.1, o⟩ ∧ P.destination y.1 o.1 o.2 = y.2 := by
      simpa [cons_succ hcmd, Ann.groups] using hcons
    exact (mat_succ hcmd y).mpr (.inl (hR.retain y (unpub y hnp) hcons'))
  · intro ξ hu
    rw [π.execInit_not_mem S M (ξ := ξ)
      (fun x hx e => hu (.acc x) ((initView x hx).trans (congrArg some e)))]
    apply hR.dead ξ
    intro res hr
    apply hu res
    cases res with
    | pub b =>
      simpa only [SlotView, live_succ_of hcmd rfl rfl] using hr
    | acc y =>
      simp only [SlotView] at hr ⊢
      split_ifs at hr with hy
      rw [if_pos ⟨(mat_succ hcmd y).mpr (.inl hy.1),
        fun hp => hy.2 ((pub_succ_of hcmd rfl _).mp hp)⟩]
      exact hr
  · intro b hb
    exact (pub_succ hcmd b).mpr (.inl (hR.retPub b ((ret_succ_of hcmd rfl b).mp hb)))

theorem step_acc {G : List (OccRef P)} (hR : π.R ops η pc M c)
    (hc : π.refState ops η pc = some c) (hcmd : π.commands[pc]? = some [.acc G])
    (ok : π.AccOK pc G) (layout : π.LayoutOK pc) (h : π.execAcc ops pc G M = .ok M') :
    ∃ c', π.refState ops η (pc + 1) = some c' ∧ π.R ops η (pc + 1) M' c' ∧
      ∃ events, Execution P ops events (.running c) (.running c') := by
  unfold execAcc at h
  split at h
  · rename_i res hres
    subst h
    exact absurd hres (scanGroup_ne_ok ops π.allocation _ G M')
  rename_i hscan
  split at h
  swap
  · contradiction
  rename_i M'' hcommit
  cases h
  have ready0 := scanGroup_none ops hscan
  have ready : ∀ x ∈ G, evalReady ops c.published (P.body x.1 x.2.1) x.2.2 =
      .evaluated (some (valuesOn ops (π.readPub pc M) x)) :=
    fun x hx => evalReady_of_le ops _ _ (π.readPub_le ops hR) _ _ (ready0 x hx)
  have cond : G.Nodup ∧ ∀ x ∈ G, x.2 ∈ c.pending x.1 ∧ (evalValue ops c x).isSome = true := by
    refine ⟨ok.1, fun x hx => ⟨(hR.pending x.1 x.2).mpr (ok.2 x hx).1, ?_⟩⟩
    rw [evalValue_eq]
    simp [valueOn, ready x hx]
  have hvals : ∀ x ∈ G, valuesOn ops (π.readPub pc M) x = valuesOn ops c.published x := by
    intro x hx
    simp [valuesOn, valueOn, ready x hx]
  have hpost : postAnn ops c (.acc G) = some (accumulateBatch P c G (valuesOn ops c.published)) := by
    simp only [postAnn, postAcc]
    rw [if_pos cond]
    rfl
  have hc' : π.refState ops η (pc + 1) = some (accumulateBatch P c G (valuesOn ops c.published)) := by
    rw [π.refState_succ_single ops η hcmd, hc]
    exact hpost
  obtain ⟨r2p, r2b⟩ := π.refState_R2 ops hc'
  have unpub : ∀ y : DefAddr P, ¬ π.Pub (pc + 1) y.addr → ¬ π.Pub pc y.addr :=
    fun y hn h => hn ((pub_succ hcmd _).mpr (.inl h))
  have destView : ∀ x ∈ G, π.SlotView pc (.acc x.target) =
      some (place π.allocation x.dest) := fun x hx => (π.slotView_acc).mpr
    ⟨(ok.2 x hx).2, π.dest_not_pub ops hR (ok.2 x hx).1⟩
  refine ⟨_, hc', ⟨π.refState_reaches ops hc', r2p, r2b, ?_, ?_, ?_, ?_, ?_⟩,
    postAnn_execution ops hpost⟩
  · intro b hb
    have hl : π.Live pc b := (live_succ_of hcmd rfl rfl b).mp ((π.slotView_pub).mp hb)
    have hne : ∀ x ∈ G, place π.allocation x.dest ≠ place π.allocation b :=
      fun x hx => layout.ne (destView x hx) ((π.slotView_pub).mpr hl) (by intro e; cases e)
    rw [readSlot_congr π.allocation (π.commit_other G hcommit hne),
      hR.pubSlot b ((π.slotView_pub).mpr hl),
      accumulateBatch_published]
  · intro y hy
    obtain ⟨hm, hnp⟩ := (π.slotView_acc).mp hy
    have hm' : π.Mat pc y := by simpa [mat_succ hcmd, Ann.inits] using hm
    have yView := (π.slotView_acc).mpr ⟨hm', unpub y hnp⟩
    have safe : ∀ x ∈ G, place π.allocation x.dest = place π.allocation y.addr → x.target = y := by
      intro x hx e
      exact Resource.acc.inj (layout _ _ _ (e ▸ destView x hx) yView)
    rw [π.commit_def G hcommit y safe, delta_congr hvals,
      hR.accSlot y ((π.slotView_acc).mpr ⟨hm', unpub y hnp⟩), accumulateBatch_accumulators]
    rfl
  · intro y hnp hcons
    obtain ⟨o, hco, hd⟩ := hcons
    rcases (cons_succ hcmd _).mp hco with h1 | h1
    · exact (mat_succ hcmd y).mpr (.inl (hR.retain y (unpub y hnp) ⟨o, h1, hd⟩))
    · have ht : OccRef.target (⟨y.1, o⟩ : OccRef P) = y := by
        obtain ⟨y1, y2⟩ := y
        simp only [OccRef.target] at hd ⊢
        rw [hd]
      have hmat := (ok.2 _ h1).2
      rw [ht] at hmat
      exact (mat_succ hcmd y).mpr (.inl hmat)
  · intro ξ hu
    have same : ∀ res, π.SlotView (pc + 1) res = π.SlotView pc res := by
      intro res
      cases res with
      | pub b => simp only [SlotView, live_succ_of hcmd rfl rfl]
      | acc y => simp only [SlotView, mat_succ hcmd, Ann.inits, List.not_mem_nil,
          or_false, pub_succ_of hcmd rfl]
    have oldUnused : ∀ res, π.SlotView pc res ≠ some ξ := by
      intro res
      rw [← same res]
      exact hu res
    rw [π.commit_other G hcommit (ξ := ξ)
      (fun x hx e => oldUnused (.acc x.target) ((destView x hx).trans (congrArg some e)))]
    exact hR.dead ξ oldUnused
  · intro b hb
    exact (pub_succ hcmd b).mpr (.inl (hR.retPub b ((ret_succ_of hcmd rfl b).mp hb)))

theorem step_pub {B : List (DefAddr P)} (hR : π.R ops η pc M c)
    (hc : π.refState ops η pc = some c) (hcmd : π.commands[pc]? = some [.pub B])
    (ok : π.PubOK pc B) (h : π.execPub B M = .ok M') :
    ∃ c', π.refState ops η (pc + 1) = some c' ∧ π.R ops η (pc + 1) M' c' ∧
      ∃ events, Execution P ops events (.running c) (.running c') := by
  have hM : M' = M := by
    unfold execPub at h
    split_ifs at h
    cases h
    rfl
  subst hM
  have cond : B.Nodup ∧ ∀ x ∈ B, (c.published x.addr).isNone = true ∧ P.FiberEmpty c x.1 x.2 := by
    refine ⟨ok.1, fun x hx => ⟨?_, ?_⟩⟩
    · have hn := (hR.published x.addr).not.mpr (ok.2 x hx).1
      exact Option.isNone_iff_eq_none.mpr (Option.not_isSome_iff_eq_none.mp hn)
    · intro o ho hd
      exact ((hR.pending x.1 o).mp ho) ((ok.2 x hx).2.2 o hd)
  have hpost : postAnn ops c (.pub B) = some (publishBlock P c B) := by
    simp only [postAnn, postPub]
    rw [if_pos cond]
  have hc' : π.refState ops η (pc + 1) = some (publishBlock P c B) := by
    rw [π.refState_succ_single ops η hcmd, hc]
    exact hpost
  obtain ⟨r2p, r2b⟩ := π.refState_R2 ops hc'
  have unpub : ∀ y : DefAddr P, ¬ π.Pub (pc + 1) y.addr → ¬ π.Pub pc y.addr :=
    fun y hn h => hn ((pub_succ hcmd _).mpr (.inl h))
  refine ⟨_, hc', ⟨π.refState_reaches ops hc', r2p, r2b, ?_, ?_, ?_, ?_, ?_⟩,
    postAnn_execution ops hpost⟩
  · intro b hb
    have hl := (π.slotView_pub).mp hb
    have hnr : ¬ π.Ret pc b := fun h => hl.2 ((ret_succ_of hcmd rfl b).mpr h)
    rcases (pub_succ hcmd b).mp hl.1 with hp | hmem
    · have hne : ∀ y ∈ B, y.addr ≠ b := fun y hy e => (ok.2 y hy).1 (by rw [e]; exact hp)
      rw [publishBlock_published_not_mem c B hne]
      exact hR.pubSlot b ((π.slotView_pub).mpr ⟨hp, hnr⟩)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hmem
      rw [publishBlock_published_mem c B hy]
      exact hR.accSlot y ((π.slotView_acc).mpr ⟨(ok.2 y hy).2.1, (ok.2 y hy).1⟩)
  · intro y hy
    obtain ⟨hm, hnp⟩ := (π.slotView_acc).mp hy
    have hm' : π.Mat pc y := by simpa [mat_succ hcmd, Ann.inits] using hm
    rw [publishBlock_accumulators]
    exact hR.accSlot y ((π.slotView_acc).mpr ⟨hm', unpub y hnp⟩)
  · intro y hnp hcons
    have hcons' : ∃ o : P.Occurrence y.1, π.Cons pc ⟨y.1, o⟩ ∧ P.destination y.1 o.1 o.2 = y.2 := by
      simpa [cons_succ hcmd, Ann.groups] using hcons
    exact (mat_succ hcmd y).mpr (.inl (hR.retain y (unpub y hnp) hcons'))
  · intro ξ hu
    apply hR.dead ξ
    intro res hr
    cases res with
    | pub b =>
      apply hu (.pub b)
      simp only [SlotView] at hr ⊢
      split_ifs at hr with hl
      rw [if_pos ⟨(pub_succ hcmd b).mpr (.inl hl.1),
        fun hn => hl.2 ((ret_succ_of hcmd rfl b).mp hn)⟩]
      exact hr
    | acc y =>
      by_cases hy : y ∈ B
      · apply hu (.pub y.addr)
        have hl : π.Live (pc + 1) y.addr := by
          refine ⟨(pub_succ hcmd _).mpr (.inr (List.mem_map.mpr ⟨y, hy, rfl⟩)), ?_⟩
          intro hn
          exact (ok.2 y hy).1 (hR.retPub _ ((ret_succ_of hcmd rfl _).mp hn))
        have he : some (place π.allocation y.addr) = some ξ := by
          rw [SlotView, if_pos (show π.Mat pc y ∧ ¬ π.Pub pc y.addr from
            ⟨(ok.2 y hy).2.1, (ok.2 y hy).1⟩)] at hr
          exact hr
        exact (π.slotView_pub).mpr hl |>.trans he
      · apply hu (.acc y)
        simp only [SlotView] at hr ⊢
        split_ifs at hr with hold
        have hnp : ¬ π.Pub (pc + 1) y.addr := by
          intro hp
          rcases (pub_succ hcmd _).mp hp with hp | hp
          · exact hold.2 hp
          · obtain ⟨z, hz, e⟩ := List.mem_map.mp hp
            exact hy (DefAddr.addr_injective e ▸ hz)
        rw [if_pos ⟨(mat_succ hcmd y).mpr (.inl hold.1), hnp⟩]
        exact hr
  · intro b hb
    exact (pub_succ hcmd b).mpr (.inl (hR.retPub b ((ret_succ_of hcmd rfl b).mp hb)))

/-- Retirement: the reference state does not change; the retired slots are cleared. -/
theorem step_retire {B : List (DefAddr P)} (hR : π.R ops η pc M c)
    (hc : π.refState ops η pc = some c) (hcmd : π.commands[pc]? = some [.retire B])
    (ok : π.RetOK pc B) (layout : π.LayoutOK pc) :
    π.refState ops η (pc + 1) = some c ∧ π.R ops η (pc + 1) (π.execRet B M) c ∧
      Execution P ops [] (.running c) (.running c) := by
  have hc' : π.refState ops η (pc + 1) = some c := by
    rw [π.refState_succ_single ops η hcmd, hc]
    rfl
  obtain ⟨r2p, r2b⟩ := π.refState_R2 ops hc'
  have hpubEq : ∀ b, π.Pub (pc + 1) b ↔ π.Pub pc b := pub_succ_of hcmd rfl
  have hretEq : ∀ b, π.Ret (pc + 1) b ↔ π.Ret pc b ∨ b ∈ B.map DefAddr.addr := ret_succ hcmd
  have unpub : ∀ y : DefAddr P, ¬ π.Pub (pc + 1) y.addr → ¬ π.Pub pc y.addr :=
    fun y hn h => hn ((hpubEq _).mpr h)
  have retView : ∀ x ∈ B, π.SlotView pc (.pub x.addr) =
      some (place π.allocation x.addr) := fun x hx => (π.slotView_pub).mpr (ok x hx).1
  refine ⟨hc', ⟨hR.reach, r2p, r2b, ?_, ?_, ?_, ?_, ?_⟩, .nil _⟩
  · intro b hb
    have hl := (π.slotView_pub).mp hb
    have oldView := (π.slotView_pub).mpr ⟨(hpubEq b).mp hl.1,
      fun h => hl.2 ((hretEq b).mpr (.inl h))⟩
    have hnB : ∀ x ∈ B, place π.allocation x.addr ≠ place π.allocation b := by
      intro x hx
      apply layout.ne (retView x hx) oldView
      intro e
      exact hl.2 ((hretEq b).mpr (.inr
        (List.mem_map.mpr ⟨x, hx, Resource.pub.inj e⟩)))
    rw [readSlot_congr π.allocation (π.execRet_not_mem B M hnB)]
    exact hR.pubSlot b oldView
  · intro y hy
    obtain ⟨hm, hnp⟩ := (π.slotView_acc).mp hy
    have hm' : π.Mat pc y := by simpa [mat_succ hcmd, Ann.inits] using hm
    have oldView := (π.slotView_acc).mpr ⟨hm', unpub y hnp⟩
    rw [readSlot_congr π.allocation (π.execRet_not_mem B M
      (fun x hx => layout.ne (retView x hx) oldView (by intro e; cases e)))]
    exact hR.accSlot y oldView
  · intro y hnp hcons
    have hcons' : ∃ o : P.Occurrence y.1, π.Cons pc ⟨y.1, o⟩ ∧ P.destination y.1 o.1 o.2 = y.2 := by
      simpa [cons_succ hcmd, Ann.groups] using hcons
    exact (mat_succ hcmd y).mpr (.inl (hR.retain y (unpub y hnp) hcons'))
  · intro ξ hu
    by_cases hhit : ∃ x ∈ B, place π.allocation x.addr = ξ
    · obtain ⟨x, hx, rfl⟩ := hhit
      simp [π.execRet_mem B M hx]
    · rw [π.execRet_not_mem B M (fun x hx e => hhit ⟨x, hx, e⟩)]
      apply hR.dead ξ
      intro res hr
      cases res with
      | acc y =>
        apply hu (.acc y)
        simpa only [SlotView, mat_succ hcmd, Ann.inits, List.not_mem_nil,
          or_false, hpubEq] using hr
      | pub b =>
        simp only [SlotView] at hr
        split_ifs at hr with hl
        have hnb : b ∉ B.map DefAddr.addr := by
          intro hm
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
          exact hhit ⟨x, hx, Option.some.inj hr⟩
        apply hu (.pub b)
        have newView := (π.slotView_pub).mpr ⟨(hpubEq b).mpr hl.1,
          fun hn => ((hretEq b).mp hn).elim hl.2 hnb⟩
        exact newView.trans hr
  · intro b hb
    rcases (hretEq b).mp hb with h | h
    · exact (hpubEq b).mpr (hR.retPub b h)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact (hpubEq _).mpr (ok x hx).1.1

/-- Successful-step simulation at alias-safe pre- and post-command boundaries. -/
theorem step_R {a : Ann P} (hR : π.R ops η pc M c) (hc : π.refState ops η pc = some c)
    (hcmd : π.commands[pc]? = some [a]) (ok : π.AnnOK pc a)
    (layout : π.LayoutOK pc) (layout' : π.LayoutOK (pc + 1))
    (h : π.stepPlan ops pc M = .ok M') :
    ∃ c', π.refState ops η (pc + 1) = some c' ∧ π.R ops η (pc + 1) M' c' ∧
      ∃ events, Execution P ops events (.running c) (.running c') := by
  unfold stepPlan at h
  rw [hcmd] at h
  simp only [stepCommand_single] at h
  cases a with
  | initZero S =>
    cases h
    obtain ⟨h1, h2, h3⟩ := step_init ops hR hc hcmd ok layout'
    exact ⟨c, h1, h2, [], h3⟩
  | acc G => exact step_acc ops hR hc hcmd ok layout h
  | pub B => exact step_pub ops hR hc hcmd ok h
  | retire B =>
    cases h
    obtain ⟨h1, h2, h3⟩ := step_retire ops hR hc hcmd ok layout
    exact ⟨c, h1, h2, [], h3⟩

/-- Failure matching (spec 31.3): a semantic failure reported by the
    transactional kernel is an actual ready, undefined, pending occurrence of
    the related reference state. Only "members unconsumed" is needed. -/
theorem step_failed {a : Ann P} {o : OccRef P} (hR : π.R ops η pc M c)
    (hcmd : π.commands[pc]? = some [a])
    (ok : ∀ G, [a] = [.acc G] → ∀ x ∈ G, ¬ π.Cons pc x)
    (h : π.stepPlan ops pc M = .semFail o) :
    Execution P ops [.undefined o.1 o.2] (.running c) (.failed o.1 o.2 c) := by
  unfold stepPlan at h
  rw [hcmd] at h
  match a, h, ok with
  | .acc G, h, ok =>
    simp only [stepCommand_single, execAnn, execAcc] at h
    split at h
    · rename_i res hres
      subst h
      obtain ⟨hoG, hev⟩ := scanGroup_semFail ops hres
      have hev' := evalReady_of_le ops _ _ (π.readPub_le ops hR) _ _ hev
      exact .cons (e := .undefined o.1 o.2)
        ⟨(hR.pending o.1 o.2).mpr (ok G rfl o hoG), hev'⟩ (.nil _)
    · split at h <;> cases h
  | .pub B, h, _ =>
    simp only [stepCommand_single, execAnn, execPub] at h
    split_ifs at h
  | .initZero S, h, _ => simp only [stepCommand_single, execAnn] at h; cases h
  | .retire B, h, _ => simp only [stepCommand_single, execAnn] at h; cases h

/-- A reported plan failure is a reachable reference failure, so no model. -/
theorem step_failed_no_model {a : Ann P} {o : OccRef P} (hR : π.R ops η pc M c)
    (hcmd : π.commands[pc]? = some [a])
    (ok : ∀ G, [a] = [.acc G] → ∀ x ∈ G, ¬ π.Cons pc x)
    (h : π.stepPlan ops pc M = .semFail o) : ¬ ∃ ρ, P.Models ops η ρ :=
  P.failed_no_model ops η o.1 o.2 c
    (P.reaches_trans ops hR.reach ((step_failed ops hR hcmd ok h).reaches P ops))

end Steps

#print axioms refState_succ_single
#print axioms refState_R2
#print axioms accFlat_complete
#print axioms acc_zero_of_unconsumed
#print axioms writeDef_ne
#print axioms writeDef_self
#print axioms execInit_not_mem
#print axioms execInit_mem
#print axioms execRet_none
#print axioms commit_other
#print axioms commit_def
#print axioms live_succ_of
#print axioms ret_succ
#print axioms readPub_le
#print axioms execRet_not_mem
#print axioms execRet_mem
#print axioms evalReady_of_le
#print axioms delta_congr
#print axioms step_init
#print axioms step_acc
#print axioms step_pub
#print axioms step_retire
#print axioms step_R
#print axioms step_failed
#print axioms step_failed_no_model

end LeanNCD.Semantics.Program.Plan
