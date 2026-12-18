import IndexedAffineScanCompilerExamples

/-! Shared support for the compiler certificates (split out of `IndexedAffineScanCompilerCertificates`
so that the eight heavy `cbv` proofs (`IndexedAffineScanCompilerCertificate{Shift,Stride,...}`) and
`IndexedAffineScanMixedCompilerCertificate` build in parallel instead of one after another).

Everything here is cheap: the helper lemmas, the donor lemmas and the `close_spatial_donor` macro.
`attribute [local ...]` is file-local, so each proof module re-declares the `cbv` attributes it needs. -/

namespace LeanNCD.Eval.Plan
open Std LeanNCD.Eval

/-- The bare sizing fixpoint over a static `InputSignature`: `inferAxisSizesCore` with
    `InputSignature.shapeOf` as the shape lookup. The certificates below unfold it. It lives here,
    not in the library: `prepareEvalPlan` sizes through `sizeSchedule`
    (`LeanNCD/Eval/CollectorShape.lean`), which adds the sizing view and the collector-shape check,
    so this wrapper had no production caller. Same fully qualified name as before the move, so the
    `cbv_opaque` attributes and `unfold`s in the proof modules are unchanged. -/
def inferAxisSizesFromSignature (seed : HashMap UID Nat) (sig : InputSignature)
    (stmts : List Stmt) : Except EvalFailure (HashMap UID Nat × List EvalWarning) :=
  inferAxisSizesCore seed sig.shapeOf stmts

end LeanNCD.Eval.Plan

namespace IndexedExecutionExperiment.AffineScan.CompilerExamples

open LeanNCD LeanNCD.Eval LeanNCD.Eval.Plan LeanNCD.Semantics
open LeanNCD.Eval.Plan.ScanCompileTest Std

attribute [local cbv_opaque] Std.HashMap.toList
attribute [local cbv_opaque] Std.HashMap.contains Std.HashMap.get? Std.HashMap.getD

@[local cbv_eval]
theorem string_beq_self (s : String) : (s == s) = true := by simp

@[local cbv_eval]
theorem word_beq_self (x : UInt64) : (x == x) = true := by simp

@[local cbv_eval]
theorem decide_eq_self {α : Type} [DecidableEq α] (x : α) : decide (x = x) = true := by simp

theorem perm_pair_cases {α : Type} {l : List α} {a b : α} (h : l.Perm [a, b]) :
    l = [a, b] ∨ l = [b, a] := by
  have hlen := h.length_eq
  cases l with
  | nil => simp at hlen
  | cons x xs =>
      cases xs with
      | nil => simp at hlen
      | cons y ys =>
          have hz : ys.length = 0 := by simpa using hlen
          have he : ys = [] := by simpa using hz
          subst ys
          have hx : x = a ∨ x = b := by
            simpa using h.mem_iff.mp (List.mem_cons_self)
          rcases hx with hx | hx
          · subst x
            have hy : y = b := by simpa using h.cons_inv.eq_singleton
            subst y
            exact Or.inl rfl
          · subst x
            have hs : [a, b].Perm [b, a] := .swap _ _ _
            have hy : y = a := by simpa using (h.trans hs).cons_inv.eq_singleton
            subst y
            exact Or.inr rfl

@[local cbv_eval]
theorem hashMap_toList_singleton {α β : Type} [BEq α] [Hashable α]
    [EquivBEq α] [LawfulHashable α] (k : α) (v : β) :
    ((∅ : Std.HashMap α β).insert k v).toList = [(k, v)] := by
  have h := Std.HashMap.toList_insert_perm (m := (∅ : Std.HashMap α β)) (k := k) (v := v)
  simp only [Std.HashMap.toList_empty, List.filter_nil] at h
  exact h.eq_singleton

@[local cbv_eval]
theorem hashMap_toList_singleton_capacity {α β : Type} [BEq α] [Hashable α]
    [EquivBEq α] [LawfulHashable α] (capacity : Nat) (k : α) (v : β) :
    ((Std.HashMap.emptyWithCapacity capacity : Std.HashMap α β).insert k v).toList = [(k, v)] := by
  have h := Std.HashMap.toList_insert_perm
    (m := (Std.HashMap.emptyWithCapacity capacity : Std.HashMap α β)) (k := k) (v := v)
  simp only [Std.HashMap.toList_emptyWithCapacity, List.filter_nil] at h
  exact h.eq_singleton

attribute [local cbv_eval] Std.HashMap.toList_emptyWithCapacity

theorem hashMap_toList_two {α β : Type} [BEq α] [Hashable α]
    [EquivBEq α] [LawfulHashable α] (k k' : α) (v v' : β)
    (hne : (k' == k) = false) :
    ((∅ : Std.HashMap α β).insert k v |>.insert k' v').toList = [(k', v'), (k, v)] ∨
    ((∅ : Std.HashMap α β).insert k v |>.insert k' v').toList = [(k, v), (k', v')] := by
  have h := Std.HashMap.toList_insert_perm
    (m := (∅ : Std.HashMap α β).insert k v) (k := k') (v := v')
  simp [hashMap_toList_singleton, hne] at h
  exact perm_pair_cases h

theorem compileExample_isOk (sched : ScheduledProgram) (inputs : HashMap String DenseTensor)
    (d n : Nat) :
    (compileExample sched inputs d n).isOk =
      match prepareEvalPlan (explicitF64Sched sched) (InputSignature.ofDenseInputs inputs) with
      | .error _ => false
      | .ok p =>
          match scanAt p 0 with
          | none => false
          | some raw => (certifyProfile p.plan.raw.tensorSigs raw d n).isOk := by
  dsimp only [compileExample]
  split <;> rename_i hp
  · simp only [hp, Except.isOk, Except.toBool]
  · simp only [hp]
    split <;> rename_i hs
    · simp only [hs, Except.isOk, Except.toBool]
    · simp only [hs]
      split <;> rename_i hc <;> simp only [hc, Except.isOk, Except.toBool]

theorem certifyProfile_isOk (sigs : Array TensorSignature) (raw : RawScanPlan) (d n : Nat) :
    (certifyProfile sigs raw d n).isOk =
      match checkScanPlan sigs raw with
      | .error _ => false
      | .ok c => profileOk c d n := by
  unfold certifyProfile
  split <;> rename_i hc
  · simp only [hc, Except.isOk, Except.toBool]
  · simp only [hc]
    split <;> simp_all [Except.isOk, Except.toBool]

def spatialDeclEnv : DeclEnv :=
  (({} : DeclEnv).insert "S" (.typedTensor .f64 "S" [axJ, axL])).insert
    "S0" (.typedTensor .f64 "S0" [axJ])

theorem vector_signature :
    InputSignature.ofDenseInputs vectorInputs =
      { tensors := ({} : HashMap String TensorSignature).insert "S0" { shape := #[4], dtype := .f64 } } := by
  simp only [InputSignature.ofDenseInputs, vectorInputs, hashMap_toList_singleton,
    List.foldl_cons, List.foldl_nil]
  rfl

attribute [local cbv_opaque] LeanNCD.scheduleAlgebras
attribute [local cbv_opaque] LeanNCD.checkSortCasts
attribute [local cbv_opaque] LeanNCD.Eval.Plan.inferAxisSizesFromSignature
attribute [local cbv_opaque] LeanNCD.collectDefinitions LeanNCD.collectorShapeObligations
attribute [local cbv_opaque] LeanNCD.Eval.Plan.InputSignature.ofDenseInputs
attribute [local cbv_opaque] certifyProfile

def successfulValue {ε α : Type} (result : Except ε α) (h : result.isOk = true) : α :=
  result.toOption.get (by cases result <;> simpa [Except.isOk, Except.toBool, Except.toOption] using h)

theorem successfulValue_origin {ε α : Type} (result : Except ε α) (h : result.isOk = true) :
    result = .ok (successfulValue result h) := by
  cases result with
  | error err => simp [Except.isOk, Except.toBool] at h
  | ok value => rfl

inductive SpatialDonor
  | shift | stride | reversal | deep | boundary22 | boundary20 | boundary02 | boundary00
  deriving Repr

def spatialDonorSched : SpatialDonor → ScheduledProgram
  | .shift => shiftSched
  | .stride => strideSched
  | .reversal => reversalSched
  | .deep => deepSched
  | .boundary22 => Prototype.spatialSched 2 2
  | .boundary20 => Prototype.spatialSched 2 0
  | .boundary02 => Prototype.spatialSched 0 2
  | .boundary00 => Prototype.spatialSched 0 0

def spatialDonorD : SpatialDonor → Nat
  | .boundary22 | .boundary20 => 2
  | .boundary02 | .boundary00 => 0
  | _ => 4

def spatialDonorN : SpatialDonor → Nat
  | .boundary22 | .boundary02 => 2
  | .boundary20 | .boundary00 => 0
  | _ => 3

def spatialDonorInputs (donor : SpatialDonor) : HashMap String DenseTensor :=
  match donor with
  | .boundary22 | .boundary20 => Prototype.spatialInputs 2
  | .boundary02 | .boundary00 => Prototype.spatialInputs 0
  | _ => vectorInputs

def spatialDonorSource (donor : SpatialDonor) : ScheduledProgram :=
  { explicitF64Sched (spatialDonorSched donor) with env := spatialDeclEnv }

def spatialDonorSizes (donor : SpatialDonor) : HashMap UID Nat :=
  declaredAxisSizes (spatialDonorSource donor).decls

def spatialDonorExample (donor : SpatialDonor) :=
  compileExample (spatialDonorSched donor) (spatialDonorInputs donor)
    (spatialDonorD donor) (spatialDonorN donor)

set_option maxHeartbeats 0 in
theorem spatialDonor_algebras (donor : SpatialDonor) :
    scheduleAlgebras spatialDeclEnv (spatialDonorSched donor).stmts =
      .ok (({} : HashMap String SortAlgebra).insert "S" .real) := by
  unfold scheduleAlgebras spatialDeclEnv
  have h := hashMap_toList_two "S" "S0"
    (Decl.typedTensor .f64 "S" [axJ, axL]) (Decl.typedTensor .f64 "S0" [axJ]) (by decide)
  rcases h with h | h <;> rw [h] <;> cases donor <;> cbv

set_option maxHeartbeats 0 in
theorem spatialDonor_casts (donor : SpatialDonor) :
    checkSortCasts spatialDeclEnv (({} : HashMap String SortAlgebra).insert "S" .real)
      (spatialDonorSched donor).stmts = .ok () := by
  unfold checkSortCasts
  cases donor <;> cbv

set_option maxHeartbeats 0 in
theorem spatialDonor_collection (donor : SpatialDonor) :
    collectDefinitions (spatialDonorSource donor) (spatialDonorSizes donor) =
      .ok (spatialDonorSource donor, []) := by
  unfold collectDefinitions
  cases donor <;> cbv

set_option maxHeartbeats 0 in
theorem spatialDonor_obligations (donor : SpatialDonor) :
    collectorShapeObligations (spatialDonorSource donor) (spatialDonorSizes donor) = .ok [] := by
  unfold collectorShapeObligations
  cases donor <;> cbv

set_option maxHeartbeats 0 in
theorem spatialDonor_signature (donor : SpatialDonor) :
    InputSignature.ofDenseInputs (spatialDonorInputs donor) =
      { tensors := ({} : HashMap String TensorSignature).insert "S0"
          { shape := #[spatialDonorD donor], dtype := .f64 } } := by
  cases donor <;> first
  | exact vector_signature
  | unfold InputSignature.ofDenseInputs; cbv

set_option maxHeartbeats 0 in
theorem spatialDonor_inferred (donor : SpatialDonor) :
    inferAxisSizesFromSignature (spatialDonorSizes donor)
      (InputSignature.ofDenseInputs (spatialDonorInputs donor))
      ((spatialDonorSource donor).stmts.flatMap ScanStmt.sourceStmts) =
      .ok (spatialDonorSizes donor, []) := by
  rw [spatialDonor_signature]
  unfold inferAxisSizesFromSignature
  cases donor <;> cbv

-- The literal-list `List.foldl` simproc shared by every proof module (each registers it locally under
-- its own name: `local cbv_simproc cbv_eval <name> (@List.foldl _ _ _ _ _) := foldLiteralList`).
local cbv_simproc cbv_eval foldLiteralList (@List.foldl _ _ _ _ _) := fun e => do
  let args := e.getAppArgs
  let xs := args[4]!.consumeMData
  let result :=
    if xs.isAppOf ``List.nil then
      args[3]!
    else if xs.isAppOf ``List.cons then
      let parts := xs.getAppArgs
      Lean.mkAppN e.getAppFn
        #[args[0]!, args[1]!, args[2]!, Lean.mkApp2 args[2]! args[3]! parts[1]!, parts[2]!]
    else
      e
  if result == e then return .rfl
  let result ← Lean.Meta.Sym.share result
  return .step result (← Lean.Meta.Sym.mkEqRefl result)

private def actualTableCbvLoop : Lean.Elab.Tactic.TacticM Unit := do
  for _ in [:4] do
    if (← Lean.Elab.Tactic.getGoals).isEmpty then return
    Lean.Elab.Tactic.evalTactic (← `(tactic| cbv))
    if (← Lean.Elab.Tactic.getGoals).isEmpty then return
    Lean.Elab.Tactic.evalTactic (← `(tactic| try simp only [List.foldl_cons, List.foldl_nil]))

elab "actual_table_cbv" : tactic => actualTableCbvLoop

macro "close_spatial_donor " donor:term : tactic =>
  `(tactic|
    (change (spatialDonorExample $donor).isOk = true
     unfold spatialDonorExample
     rw [compileExample_isOk]
     actual_table_cbv
     unfold validateScheduled
     actual_table_cbv
     have ha := spatialDonor_algebras $donor
     cbv at ha
     rw [ha]
     actual_table_cbv
     have hc := spatialDonor_casts $donor
     cbv at hc
     rw [hc]
     actual_table_cbv
     have hcollect := spatialDonor_collection $donor
     cbv at hcollect
     rw [hcollect]
     actual_table_cbv
     have ho := spatialDonor_obligations $donor
     cbv at ho
     rw [ho]
     actual_table_cbv
     have hs := spatialDonor_signature $donor
     cbv at hs
     rw [hs]
     try simp only [List.foldl_cons, List.foldl_nil]
     actual_table_cbv
     have hi := spatialDonor_inferred $donor
     rw [spatialDonor_signature] at hi
     cbv at hi
     rw [hi]
     actual_table_cbv
     change (certifyProfile _ _ _ _).isOk = true
     rw [certifyProfile_isOk]
     actual_table_cbv))

end IndexedExecutionExperiment.AffineScan.CompilerExamples
