import LeanNCD.Semantics.Plan.Run

/- Terminal adequacy (Lemma 31.2) and plan correctness (Theorem 31.3) for the
   singleton profile with typed allocations. Lemma 31.2 consumes `Valid.coverage1` and
   `Valid.coverage2`: at pc = m the related reference state is complete, so the
   reference final store exists, every output coordinate is published, and
   Decode returns its output projection. Theorem 31.3 compares outcomes only
   (done/model, failed/no model), never the failing occurrence or the failure
   snapshot (defect D5). -/

namespace LeanNCD.Semantics.Program.Plan

open Executor

variable {K : S → Type} {σ : Declarations S} {r : Registry K}
variable {P : Program K σ r} {π : P.Plan}

/-- At pc = m the command prefix is the whole plan. -/
theorem prefixAnn_length (π : P.Plan) : π.prefixAnn π.commands.length = π.ann := by
  simp [prefixAnn, ann]

variable [DecidableEq σ.Tensor]

/-- Spec 29.3 condition 4 for every pub command, from `pubOK`. -/
theorem Valid.order4 (hv : π.Valid) : π.Order4 := by
  intro pc a ha y hy o hd
  cases a with
  | initZero S => cases hy
  | acc G => cases hy
  | retire B => cases hy
  | pub B => exact ((hv.pubOK pc B ha).2 y hy).2.2 o hd

/-- N6 (D9): the covering half of condition 1 follows from the covering half of
    condition 2 and condition 4 (here: `pubOK`), in the singleton profile. -/
theorem cov1_of_cov2_pubOrder (hv : π.Valid) (x : OccRef P) : x ∈ π.accFlat :=
  π.accFlat_complete hv.singleton hv.coverage2.2 hv.order4 x

/-- At pc = m every output address is live: published (inputs, or covered by `coverage2`) and
    not retired (no `retire` annotation of a valid plan retires an output, by `retOK`). -/
theorem live_output_of_valid (hv : π.Valid) (t : {t : σ.Tensor // P.output t = true})
    (p : Coord (σ.signature t.val).axes) : π.Live π.commands.length ⟨t.val, p⟩ := by
  obtain ⟨t, ht⟩ := t
  cases hin : P.input t
  · refine ⟨Or.inr ?_, fun hr => ?_⟩
    · simp only [pubList, prefixAnn_length, List.mem_map]
      exact ⟨⟨⟨t, hin⟩, p⟩, hv.coverage2.2 _, rfl⟩
    · simp only [Ret, retList, List.mem_map, List.mem_flatMap] at hr
      obtain ⟨x, ⟨z, hz, hxz⟩, hxa⟩ := hr
      obtain ⟨i, -, cmd, hc, hzc⟩ := (π.mem_prefixAnn).mp hz
      obtain ⟨z', rfl⟩ := hv.singleton cmd (List.mem_of_getElem? hc)
      obtain rfl : z = z' := by simpa using hzc
      cases z with
      | retire B =>
        have h1 := (hv.retOK i B hc x hxz).2
        have h2 : x.1.val = t := congrArg Sigma.fst hxa
        rw [h2, ht] at h1
        exact Bool.noConfusion h1
      | initZero S => simp [Ann.rets] at hxz
      | acc G => simp [Ann.rets] at hxz
      | pub B => simp [Ann.rets] at hxz
  · exact live_input π _ _ hin

variable [∀ t : P.Defined, AddCommMonoid (K (σ.signature t.val).sort)]
variable (ops : (s : S) → ScalarOps (K s))

/-- The reference state related to pc = m is complete: pending is empty by
    coverage1 (every occurrence is in some group), and every address is
    published by coverage2 (every defined address is in some block) or is an
    input. -/
theorem complete_of_refState (hv : π.Valid) {η : P.Input} {c : P.Running}
    (hc : π.refState ops η π.commands.length = some c) : P.Complete c := by
  obtain ⟨hp, hb⟩ := π.refState_R2 ops hc
  refine ⟨fun t => Finset.ext fun o => ?_, fun a => ?_⟩
  · rw [hp]
    have hx : (⟨t, o⟩ : OccRef P) ∈ π.accFlat := hv.coverage1.2 ⟨t, o⟩
    simp only [Cons, consList, prefixAnn_length, Finset.notMem_empty, iff_false, not_not]
    exact hx
  · rw [hb]
    obtain ⟨t, p⟩ := a
    cases ht : P.input t
    · right
      simp only [pubList, prefixAnn_length, List.mem_map]
      exact ⟨⟨⟨t, ht⟩, p⟩, hv.coverage2.2 _, rfl⟩
    · exact Or.inl ht

/-- **Lemma 31.2 (terminal adequacy).** If a valid plan's run from `Start η`
    is `done m M'`, then `m = commands.length`, the related reference state
    `c = refState m` exists and is R-related to `M'`, `c` is complete (so the
    reference run is successful), and Decode returns the output projection of
    the reference final store. -/
theorem terminal_adequacy (hv : π.Valid) (η : P.Input) {m : Nat}
    {M' : Memory K π.allocation} (hrun : π.runPlan ops (π.Start η) = .done m M') :
    m = π.commands.length ∧ ∃ c, π.refState ops η m = some c ∧ π.R ops η m M' c ∧
      ∃ complete : P.Complete c,
        π.Decode m M' = some (P.outputProjection (P.finalStore c complete)) := by
  rcases runPlan_R ops hv η with ⟨M₁, c, h, hc, hR, -⟩ | ⟨_, _, _, _, _, h, -⟩
  · rw [hrun] at h
    obtain ⟨rfl, rfl⟩ := PlanOutcome.done.inj h
    have complete := complete_of_refState ops hv hc
    obtain ⟨out, hd, hout⟩ := π.decode_of_R ops hR (live_output_of_valid hv)
    refine ⟨rfl, c, hc, hR, complete, ?_⟩
    rw [hd]
    congr 1
    funext t p
    have h1 := hout t p
    rw [P.finalStore_published c complete] at h1
    exact (Option.some.inj h1).symm
  · rw [hrun] at h
    cases h

/-- The conclusion of the run lemma (`runPlan_R`, and `runPlan_R_F` for fused plans): the run from
    `Start η` ends `done` at the last command with R holding there, or `failed` at an occurrence the
    reference execution also fails at. Theorem 31.3 below is proved ONCE from this and
    `TerminalAdequate`; each validity notion only supplies the two facts. -/
def RunDichotomy (π : P.Plan) (η : P.Input) : Prop :=
  (∃ M' c', π.runPlan ops (π.Start η) = .done π.commands.length M' ∧
      π.refState ops η π.commands.length = some c' ∧ π.R ops η π.commands.length M' c' ∧
      ∃ events, Execution P ops events (.running (P.initial η)) (.running c')) ∨
  (∃ o pc' M' c' events, π.runPlan ops (π.Start η) = .failed o pc' M' ∧
      Execution P ops events (.running (P.initial η)) (.failed o.1 o.2 c'))

/-- The conclusion of terminal adequacy (`terminal_adequacy`, `terminal_adequacy_F`). -/
def TerminalAdequate (π : P.Plan) (η : P.Input) : Prop :=
  ∀ {m : Nat} {M' : Memory K π.allocation}, π.runPlan ops (π.Start η) = .done m M' →
    m = π.commands.length ∧ ∃ c, π.refState ops η m = some c ∧ π.R ops η m M' c ∧
      ∃ complete : P.Complete c,
        π.Decode m M' = some (P.outputProjection (P.finalStore c complete))

/-- **Theorem 31.3 (a), from terminal adequacy.** A `done` run has exactly one model,
    the reference final store `ρ`; its decode is `ρ`'s output projection, which
    is also the denotation. -/
theorem done_correct_of {η : P.Input} (hT : TerminalAdequate ops π η) {m : Nat}
    {M' : Memory K π.allocation} (hrun : π.runPlan ops (π.Start η) = .done m M') :
    ∃ c, ∃ success : P.Successful ops η c,
      (∀ ρ, P.Models ops η ρ ↔ ρ = P.finalStore c success.2) ∧
      π.Decode m M' = some (P.outputProjection (P.finalStore c success.2)) ∧
      P.denotation ops η (P.successful_admInput ops η c success) =
        P.outputProjection (P.finalStore c success.2) := by
  obtain ⟨-, c, -, hR, complete, hd⟩ := hT hrun
  let success : P.Successful ops η c := ⟨hR.reach, complete⟩
  refine ⟨c, success, fun ρ => ⟨P.successful_unique ops η c success ρ, ?_⟩, hd,
    P.successful_denotation ops η c success⟩
  rintro rfl
  exact P.successful_model ops η c success

/-- **Theorem 31.3 (b), from the run dichotomy.** A `failed` run means no model exists.
    The failing occurrence and the memory are not compared (D5). -/
theorem failed_correct_of {η : P.Input} (hD : RunDichotomy ops π η) {o : OccRef P} {pc : Nat}
    {M' : Memory K π.allocation} (hrun : π.runPlan ops (π.Start η) = .failed o pc M') :
    ¬ ∃ ρ, P.Models ops η ρ := by
  rcases hD with ⟨_, _, h, -⟩ | ⟨o', _, _, c', _, _, hex⟩
  · rw [hrun] at h
    cases h
  · exact P.failed_no_model ops η o'.1 o'.2 c' (hex.reaches P ops)

/-- **Theorem 31.3 (c), error-free profile, from the run dichotomy.** The run is never
    `stuck`: it is `done` at `m = commands.length` or `failed`. -/
theorem done_or_failed_of {η : P.Input} (hD : RunDichotomy ops π η) :
    (∃ M', π.runPlan ops (π.Start η) = .done π.commands.length M') ∨
      ∃ o pc M', π.runPlan ops (π.Start η) = .failed o pc M' := by
  rcases hD with ⟨M', _, h, -⟩ | ⟨o, pc, M', _, _, h, -⟩
  · exact Or.inl ⟨M', h⟩
  · exact Or.inr ⟨o, pc, M', h⟩

/-- **Theorem 31.3 (c), converse, from both facts.** If a model exists, the run is
    `done` and decodes to that model's output projection. -/
theorem done_of_model_of {η : P.Input} (hD : RunDichotomy ops π η) (hT : TerminalAdequate ops π η)
    {ρ : Store K σ} (hρ : P.Models ops η ρ) :
    ∃ M', π.runPlan ops (π.Start η) = .done π.commands.length M' ∧
      π.Decode π.commands.length M' = some (P.outputProjection ρ) := by
  rcases done_or_failed_of ops hD with ⟨M', h⟩ | ⟨_, _, _, h⟩
  · obtain ⟨c, success, hmod, hd, -⟩ := done_correct_of ops hT h
    rw [(hmod ρ).mp hρ]
    exact ⟨M', h, hd⟩
  · exact absurd ⟨ρ, hρ⟩ (failed_correct_of ops hD h)

/-- (b) + (c), from both facts: the run is `done` iff a model exists. -/
theorem done_iff_model_of {η : P.Input} (hD : RunDichotomy ops π η)
    (hT : TerminalAdequate ops π η) :
    (∃ m M', π.runPlan ops (π.Start η) = .done m M') ↔ ∃ ρ, P.Models ops η ρ := by
  constructor
  · rintro ⟨m, M', h⟩
    obtain ⟨c, success, hmod, -⟩ := done_correct_of ops hT h
    exact ⟨_, (hmod _).mpr rfl⟩
  · rintro ⟨ρ, hρ⟩
    obtain ⟨M', h, -⟩ := done_of_model_of ops hD hT hρ
    exact ⟨_, M', h⟩

/-- **Theorem 31.3 (a).** The singleton-profile instance: `terminal_adequacy` supplies the facts. -/
theorem done_correct (hv : π.Valid) (η : P.Input) {m : Nat}
    {M' : Memory K π.allocation} (hrun : π.runPlan ops (π.Start η) = .done m M') :
    ∃ c, ∃ success : P.Successful ops η c,
      (∀ ρ, P.Models ops η ρ ↔ ρ = P.finalStore c success.2) ∧
      π.Decode m M' = some (P.outputProjection (P.finalStore c success.2)) ∧
      P.denotation ops η (P.successful_admInput ops η c success) =
        P.outputProjection (P.finalStore c success.2) :=
  done_correct_of ops (π := π) (η := η) (fun h => terminal_adequacy ops hv η h) hrun

/-- **Theorem 31.3 (b).** A `failed` run of a valid plan means no model exists. -/
theorem failed_correct (hv : π.Valid) (η : P.Input) {o : OccRef P} {pc : Nat}
    {M' : Memory K π.allocation} (hrun : π.runPlan ops (π.Start η) = .failed o pc M') :
    ¬ ∃ ρ, P.Models ops η ρ :=
  failed_correct_of ops (runPlan_R ops hv η) hrun

/-- **Theorem 31.3 (c), error-free profile.** A valid plan's run is never
    `stuck`: it is `done` at `m = commands.length` or `failed`. -/
theorem done_or_failed (hv : π.Valid) (η : P.Input) :
    (∃ M', π.runPlan ops (π.Start η) = .done π.commands.length M') ∨
      ∃ o pc M', π.runPlan ops (π.Start η) = .failed o pc M' :=
  done_or_failed_of ops (runPlan_R ops hv η)

/-- **Theorem 31.3 (c), converse.** If a model exists, a valid plan's run is
    `done` and decodes to that model's output projection. -/
theorem done_of_model (hv : π.Valid) (η : P.Input) {ρ : Store K σ}
    (hρ : P.Models ops η ρ) :
    ∃ M', π.runPlan ops (π.Start η) = .done π.commands.length M' ∧
      π.Decode π.commands.length M' = some (P.outputProjection ρ) :=
  done_of_model_of ops (runPlan_R ops hv η) (fun h => terminal_adequacy ops hv η h) hρ

/-- (b) + (c): a valid plan's run is `done` iff a model exists. -/
theorem done_iff_model (hv : π.Valid) (η : P.Input) :
    (∃ m M', π.runPlan ops (π.Start η) = .done m M') ↔ ∃ ρ, P.Models ops η ρ :=
  done_iff_model_of ops (runPlan_R ops hv η) (fun h => terminal_adequacy ops hv η h)

end LeanNCD.Semantics.Program.Plan
