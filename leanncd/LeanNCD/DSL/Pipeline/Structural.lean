-- LeanNCD/DSL/Pipeline/Structural.lean
import LeanNCD.DSL.Pipeline.Types
import LeanNCD.DSL.Traverse
import LeanNCD.DSL.TraverseAxes
import LeanNCD.Exec.Uid
import Std.Data.HashMap

/-!
# Structural source transformations and checks

Owns axis collection and UID assignment, declaration/read/output checks, arithmetic-LHS
lowering and scan grouping. The phases transform `TLProgram` through labeled, resolved and
lowered programs into `ScanProgram`; shared checks also accept scheduled statements.
Failures are typed `CompileError`s for invalid declarations, ranks, output semantics,
iteration slots, nonlinear scatters, scan structure, causality and mask visibility.
`ScanAnalysis.check` preserves first-failure order before assembly. Scheduling, routing,
state-scatter desugaring and numerical execution belong to their consuming modules.
-/

namespace LeanNCD
open Std

/-! ## Axis collectors

Axis identity in tensor logic is name-based within program scope (§12.1): a name appearing
in multiple places denotes the same axis. Every collector here is a `ConstL (List AxisSpec)`
instantiation of the per-node `traverseAxes` (`DSL/TraverseAxes.lean`), which is where the
exhaustiveness over AST constructors is enforced. The public collectors below are thin projections of
one traversal: by name (`TLProgram.axisNames`, de-duplicated) or by uid (`Stmt.uids`). -/

/-- Every `AxisSpec` occurring in a nonlinearity's optional mask (`softmax`/`normalize`/
    `l2normalize`); `[]` for mask-free variants. The `ConstL (List AxisSpec)` instantiation of
    `Nonlin.traverseAxes`. -/
private def specsNonlin (n : Nonlin) : List AxisSpec :=
  (Nonlin.traverseAxes (f := ConstL (List AxisSpec)) (fun a => ⟨[a]⟩) n).run

/-- Every `AxisSpec` occurring in a statement: its LHS slots and RHS. The
    `ConstL (List AxisSpec)` instantiation of `Stmt.traverseAxes`. -/
private def specsStmt (s : Stmt) : List AxisSpec :=
  (Stmt.traverseAxes (f := ConstL (List AxisSpec)) (fun a => ⟨[a]⟩) s).run

/-- Every `AxisSpec` occurring anywhere in the program, in program order (decls then stmts).
    The `ConstL (List AxisSpec)` instantiation of `TLProgram.traverseAxes`. -/
def TLProgram.axisSpecs (p : TLProgram) : List AxisSpec :=
  (TLProgram.traverseAxes (f := ConstL (List AxisSpec)) (fun a => ⟨[a]⟩) p).run

/-- The ordered, de-duplicated list of axis names occurring anywhere in the program. -/
-- Design note — the name-collecting "fourth direction" of `traverseAxes`. It *could* be a first-class
-- instantiation, `g := fun a => ⟨[a.name]⟩` at `f := ConstL (List String)`:
--   ((TLProgram.traverseAxes (f := ConstL (List String)) (fun a => ⟨[a.name]⟩) p).run).eraseDups
-- We keep it as a projection of `axisSpecs` instead: (1) it is a one-liner over `axisSpecs`
-- (itself the `ConstL (List AxisSpec)` instantiation), so its correctness rides on that certificate;
-- (2) `.eraseDups` is post-processing, not part of the traversal, so a direct instantiation would still
-- need it — it would add a fourth instantiation to maintain for no simplification.
def TLProgram.axisNames (p : TLProgram) : List String :=
  (p.axisSpecs.map (·.name)).eraseDups

theorem TLProgram.mem_axisNames_iff (p : TLProgram) (name : String) :
    name ∈ p.axisNames ↔ ∃ a ∈ p.axisSpecs, a.name = name := by
  simp only [TLProgram.axisNames, List.mem_eraseDups, List.mem_map]

theorem TLProgram.axisSpec_name_mem (p : TLProgram) (a : AxisSpec)
    (h : a ∈ p.axisSpecs) : a.name ∈ p.axisNames :=
  (p.mem_axisNames_iff a.name).mpr ⟨a, h, rfl⟩

/-! ## UID collectors (public — for tests and later phases) -/

/-- Every `AxisSpec.uid` reachable in a statement, in program order. -/
def Stmt.uids (s : Stmt) : List UID := (specsStmt s).map (·.uid)

/-! ## The `assignUIDs` phase -/

/-- Mint a fresh UID that is guaranteed non-zero. `0` is the "unassigned" sentinel
    (every emitted `AxisSpec.uid` starts at `0`); the §12 post-condition requires assigned
    UIDs to be distinguishable from it. `freshUData` is strictly increasing, so at most the
    first mint can be `0` — mint once more in that case. -/
private def freshNonZero : FreshM UID := do
  let d ← freshUData
  if d.uid == 0 then return (← freshUData).uid else return d.uid

/-- Mint one fresh non-zero UID per distinct axis name, keyed by source name. -/
private def assignUIDMemo (p : TLProgram) : FreshM (HashMap String UID) := do
  let mut memo : HashMap String UID := {}
  for nm in p.axisNames do
    let u ← freshNonZero
    memo := memo.insert nm u
  return memo

/-- A successful insert-only stateful loop covers its visited keys and retains coverage
    of its initial map. Values may be overwritten; no freshness assumption is needed. -/
theorem forIn_insert_coverage {κ ν ε σ : Type} [BEq κ] [Hashable κ]
    [LawfulBEq κ] [LawfulHashable κ]
    (body : κ → HashMap κ ν → EStateM ε σ (ForInStep (HashMap κ ν)))
    (step : ∀ key memo result start finish,
      body key memo start = .ok result finish →
      ∃ value, result = .yield (memo.insert key value))
    (keys : List κ) (init out : HashMap κ ν) (start finish : σ)
    (h : (forIn keys init body).run start = .ok out finish) :
    ∀ key, key ∈ keys ∨ (∃ value, init[key]? = some value) →
      ∃ value, out[key]? = some value := by
  induction keys generalizing init start with
  | nil =>
    simp only [List.forIn_nil, EStateM.run, pure, EStateM.pure,
      EStateM.Result.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro key hk
    simpa using hk
  | cons key keys ih =>
    rw [List.forIn_cons] at h
    cases hb : body key init start with
    | error e s =>
      simp [EStateM.run, bind, EStateM.bind, hb] at h
    | ok result s =>
      obtain ⟨value, rfl⟩ := step key init result start s hb
      simp only [EStateM.run, bind, EStateM.bind, hb] at h
      intro name hn
      apply ih (init.insert key value) s h name
      rcases hn with hn | ⟨old, ho⟩
      · rcases List.mem_cons.mp hn with rfl | hn
        · exact Or.inr ⟨value, HashMap.getElem?_insert_self⟩
        · exact Or.inl hn
      · right
        by_cases he : key = name
        · subst name
          exact ⟨value, HashMap.getElem?_insert_self⟩
        · exact ⟨old, by simp [HashMap.getElem?_insert, he, ho]⟩

theorem assignUIDMemo_covers (p : TLProgram) (start finish : Nat)
    (memo : HashMap String UID)
    (h : (assignUIDMemo p).run start = .ok memo finish) :
    ∀ name ∈ p.axisNames, ∃ uid, memo[name]? = some uid := by
  simp only [assignUIDMemo, EStateM.run, bind, EStateM.bind, pure, EStateM.pure] at h
  generalize hl : forIn (m := FreshM) p.axisNames ({} : HashMap String UID) _ start =
    result at h
  cases result with
  | error e n => simp at h
  | ok out n =>
    obtain ⟨rfl, rfl⟩ := h
    apply fun name hn => forIn_insert_coverage _ ?_ p.axisNames {} memo start finish hl
      name (Or.inl hn)
    intro key acc result s t hs
    simp only [EStateM.bind, EStateM.pure] at hs
    cases hf : freshNonZero s with
    | error e n => simp [hf] at hs
    | ok uid n =>
      simp [hf] at hs
      exact ⟨uid, hs.1.symm⟩

def sourceUIDRelabel (memo : HashMap String UID) (u : UData) : UData :=
  match u.name with
  | some nm => match memo[nm]? with | some v => { u with uid := v } | none => u
  | none => u

theorem AxisSpec.mapUID_sourceUIDRelabel (memo : HashMap String UID) (a : AxisSpec)
    (uid : UID) (h : memo[a.name]? = some uid) :
    AxisSpec.mapUID (sourceUIDRelabel memo) a = { a with uid := uid } := by
  simp [AxisSpec.mapUID, sourceUIDRelabel, h]

theorem AxisSpec.mapUID_sourceUIDRelabel_same_name (memo : HashMap String UID)
    (a b : AxisSpec) (hn : a.name = b.name)
    (hc : ∃ uid, memo[a.name]? = some uid) :
    (AxisSpec.mapUID (sourceUIDRelabel memo) a).uid =
      (AxisSpec.mapUID (sourceUIDRelabel memo) b).uid := by
  obtain ⟨uid, hu⟩ := hc
  rw [a.mapUID_sourceUIDRelabel memo uid hu,
    b.mapUID_sourceUIDRelabel memo uid (hn ▸ hu)]

/-- Relabel every `AxisSpec.uid` by source name after minting the name memo. -/
def assignUIDs (p : TLProgram) : FreshM LabeledProgram := do
  let memo ← assignUIDMemo p
  let p' := TLProgram.mapUID (sourceUIDRelabel memo) p
  return { decls := p'.decls, stmts := p'.stmts }

/-- Equality to the original inline computation, including errors and the final counter. -/
theorem assignUIDs_eq_inline (p : TLProgram) :
    assignUIDs p = (do
      let mut memo : HashMap String UID := {}
      for nm in p.axisNames do
        let u ← freshNonZero
        memo := memo.insert nm u
      let relabel : UData → UData := fun u =>
        match u.name with
        | some nm => match memo[nm]? with | some v => { u with uid := v } | none => u
        | none => u
      let p' := TLProgram.mapUID relabel p
      return { decls := p'.decls, stmts := p'.stmts } : FreshM LabeledProgram) := by
  simp [assignUIDs, assignUIDMemo]
  rfl

theorem assignUIDs_mapUID_covered (p : TLProgram) (start finish : Nat) (lp : LabeledProgram)
    (h : (assignUIDs p).run start = .ok lp finish) :
    ∃ memo : HashMap String UID,
      (∀ name ∈ p.axisNames, ∃ uid, memo[name]? = some uid) ∧
      lp.decls = (TLProgram.mapUID (sourceUIDRelabel memo) p).decls ∧
      lp.stmts = (TLProgram.mapUID (sourceUIDRelabel memo) p).stmts := by
  simp only [assignUIDs, EStateM.run, bind, pure, EStateM.bind, EStateM.pure] at h
  cases hm : assignUIDMemo p start with
  | error e n => simp [hm] at h
  | ok memo n =>
    simp [hm] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨memo, assignUIDMemo_covers p start n memo hm, rfl, rfl⟩

theorem assignUIDs_mapUID (p : TLProgram) (start finish : Nat) (lp : LabeledProgram)
    (h : (assignUIDs p).run start = .ok lp finish) :
    ∃ memo : HashMap String UID,
      lp.decls = (TLProgram.mapUID (sourceUIDRelabel memo) p).decls ∧
      lp.stmts = (TLProgram.mapUID (sourceUIDRelabel memo) p).stmts := by
  obtain ⟨memo, _, hd, hs⟩ := assignUIDs_mapUID_covered p start finish lp h
  exact ⟨memo, hd, hs⟩

/-! ## The `resolveDecls` phase

Builds the `DeclEnv` and classifies tensor names as external inputs vs internally produced.
Per the §12.1 contract this phase is purely constructive for USE sites: §12.1 example programs READ
names like `W`, `X`, `Q`, `K` with no `tensor` declaration, so an undeclared read is an external
input — not an error. Its one rejection is about the DECLARATIONS themselves: a tensor-bearing name
declared twice (`duplicateTensorDecl`, via `buildDeclEnv`). -/

-- `buildDeclEnv` owns tensor-declaration classification in `DSL/Ast.lean`, below all its callers.

/-- The one PINNED-AXIS-SIZE rule, shared by `schedule` (source pipeline, which caches its result as
    `ScheduledProgram.explicitSizes`) and `Eval.Plan.prepareEvalPlan` (checked backend, which
    re-derives it from a possibly hand-built `ScheduledProgram`'s own `decls` rather than trusting
    that cached field).

    `axis a : ℕ = n` and `iter a = n` pin `a` to `n`; an UNSIZED `axis a : ℕ` (`.axis _ none`) pins
    nothing and leaves `a` to be inferred from the input shapes, and a tensor-bearing declaration
    names no axis at all. Later declarations win over earlier ones for the same UID, which is
    `HashMap.insert`'s own behaviour and exactly what the fold this replaces already did — no
    duplicate rule is imposed here, because an axis UID is canonical by this phase and the DSL's own
    duplicate-axis handling belongs to `assignUIDs`, not to size collection.

    Shared for the same reason `buildDeclEnv` above is: two independent copies of a
    declaration-classification rule are exactly where a checked backend and its source pipeline
    silently drift apart. -/
def declaredAxisSizes (decls : List Decl) : Std.HashMap UID Nat :=
  decls.foldl (fun (m : Std.HashMap UID Nat) d => match d with
    | .axis ax (some n) => m.insert ax.uid n
    | .iter ax n        => m.insert ax.uid n
    | .tensor .. | .typedTensor .. | .predicate .. | .linear .. | .typedLinear ..
    | .axis _ none => m) {}

/-- The one EXTERNAL-NAME rule at `Stmt` granularity: a name READ by some statement and PRODUCED
    (written) by none. Shared by `resolveDecls` (source pipeline, which caches the result as
    `ResolvedProgram.extNames`) and by `checkScheduledReadRanks` below, which re-derives it over a
    possibly hand-built `ScheduledProgram`'s own flattened statements rather than trusting the
    cached `extNames` field — the same authority rule, and the same reason, as `buildDeclEnv`
    (which ignores `sched.env`) and `declaredAxisSizes` (which ignores `sched.explicitSizes`).

    Order-INSENSITIVE by construction ("produced by none" is a question about the whole list), which
    is exactly right for read-rank checking: an out-of-order schedule is rejected elsewhere
    (`isTopoOrdered`), and either classification — external or produced-but-undeclared — still puts
    the name under an arity rule here. `orderedExternalNames` (`ScheduledValidation.lean`) is the ORDERED
    `ScanStmt`-level sibling of this rule, needed where input-slot ORDER matters; this one answers
    only membership, so it stays a `Finset` and stays at `Stmt` granularity. -/
def externalReadNames (stmts : List Stmt) : Finset String :=
  let produced : List String := stmts.map Stmt.lhsName
  (stmts.flatMap Stmt.readNames).foldl
    (fun s n => if produced.contains n then s else insert n s) ∅

/-- Build the declaration environment and classify external-input names.
    `extNames` = names READ in some stmt but never PRODUCED (never a stmt LHS), via the shared
    `externalReadNames` rule above. Throws only what `buildDeclEnv` throws: `unsupportedElementType`
    (a complex declaration, checked first) or `duplicateTensorDecl`. -/
def resolveDecls (lp : LabeledProgram) : FreshM ResolvedProgram := do
  let env : DeclEnv ← liftExcept (buildDeclEnv lp.decls)
  return { decls := lp.decls, stmts := lp.stmts, env,
           extNames := externalReadNames lp.stmts }

/-! ## The `reclassifyIterSlots` phase (between `resolveDecls` and `checkReadRanks`/`checkDtypes`/
`checkScatterNonlin`/`lowerArith` — MUST run before all four, since each of those inspects LHS slot
shape and would otherwise either silently skip a slot that should become `.iterNext` or silently
misclassify it as a scatter (`checkScatterNonlin`/`lowerArith`'s
`slotsBecomeScatter`, which matches ANY `.affine` slot).

`l +1` and `l + 1` both elaborate to `LHSSlot.affine (IdxExpr.shift a 1)` (Elab.lean) — the
signal for "is this really a scan recurrence, or an ordinary shifted write?" is
whether `a`'s axis is declared `iter`. An offset of exactly 1 is ALWAYS presumed a recurrence
attempt under this design (that's the whole point of accepting both spacings for THIS `IdxExpr`
shape); an offset other than 1 is never touched here and stays an ordinary shifted write,
ambiguity-free. NOT exhaustive over all surface spellings of "shift by 1": `1*l+1` elaborates to
the distinct shape `IdxExpr.affine 1 [(1, l)]` (the `num "*" ident "+" num` LHS-slot production),
which this reclassifier does not match at all — it passes through untouched even if `l` is
declared `iter`, and compiles to a different `ThreadedComposed` than `l+1`/`l + 1` would. That
still fails loud at EVAL time (a genuine size mismatch), never silently wrong — just an
unreclassified extra spelling, not a gap in the affine-shift case this phase actually handles. -/

/-- Every axis-UID declared via `iter` in this program. -/
def iterDeclUids (decls : List Decl) : List UID :=
  decls.filterMap (fun d => match d with | .iter ax _ => some ax.uid | _ => none)

/-- Reclassify one LHS slot: an `.affine (.shift a 1)` write becomes `.iterNext` iff `a` is
    declared `iter` (setting its kind to `.nat` — `iter` carries no kind of its own, unlike
    `axis`; this field does not decide admission). Otherwise: reject. Every other slot shape passes
    through unchanged, including `.affine (.shift a n)` for any `n ≠ 1` (an ordinary shifted
    write — never ambiguous, never touched). -/
def reclassifyLHSSlot (iterUids : List UID) : LHSSlot → FreshM LHSSlot
  | .affine (.shift a 1) =>
      if a.uid ∈ iterUids then return .iterNext { a with kind := .nat }
      else throw (CompileError.scanAxisNotIter a.name)
  | sl => return sl

def reclassifyIterSlots (rp : ResolvedProgram) : FreshM ResolvedProgram := do
  let iterUids := iterDeclUids rp.decls
  let stmts' ← rp.stmts.mapM (fun s => match s with
    | .assign nm ls rhs      => return Stmt.assign nm (← ls.mapM (reclassifyLHSSlot iterUids)) rhs
    | .scatter nm ls rhs => return Stmt.scatter nm (← ls.mapM (reclassifyLHSSlot iterUids)) rhs)
  return { rp with stmts := stmts' }

/-! ## The `checkReadRanks` phase

Validates that every `read nm idxExprs` in the program uses a number of index positions consistent
with `nm`'s declaration. Two cases:
- **Declared tensors** (`nm ∈ env`): `idxExprs.length` must equal the decl's axis count.
- **External tensors** (`nm ∈ extNames`): no declaration exists, so we check internal consistency —
  all reads of the same external name must agree on arity (first read wins as the expected rank).
  Declared assignment and scatter destinations likewise require their raw LHS slot count to equal
  the declaration's axis count.
 -/

private def Decl.axisCount : Decl → Nat
  | .tensor _ ax | .typedTensor _ _ ax | .predicate _ ax | .linear _ ax _
  | .typedLinear _ _ ax _ => ax.length
  | .axis _ _ => 0   -- axis decls are excluded from DeclEnv; never reached via env lookup
  | .iter _ _ => 0   -- iter decls are ALSO excluded from DeclEnv; never reached via env lookup

private def stmtReads (s : Stmt) : List (String × Nat) :=
  s.readFactors.map (fun (nm, es) => (nm, es.length))

/-- The produced (published) rank of a stmt's LHS — what a reader's arity must match. A LHS that
    becomes a `scatter` (`slotsBecomeScatter`: affine `Out[2*i,2*j]` ⇒ 2, or diagonal `Y[i,i]` ⇒ 2)
    publishes its full placement rank (`ls.length`); otherwise it publishes the dedup'd free-axis
    count (what `tensorAxes` emits). Used to arity-check reads of produced-but-undeclared
    intermediates. -/
private def stmtLhsRank (s : Stmt) : Nat :=
  match s with
  | .assign _ ls _ | .scatter _ ls _ =>
      if slotsBecomeScatter ls then ls.length
      else (ls.filterMap (·.axisUID?)).eraseDups.length

/-- The read-arity rule itself, extracted as one pure function over an explicit `(env, extNames,
    stmts)` triple so the source pipeline (`checkReadRanks`, below) and the two direct
    `ScheduledProgram`-accepting entries (`Eval.Plan.prepareEvalPlan`'s Step 0 and
    `Eval.evalScheduled`, both through `checkScheduledReadRanks`) enforce the SAME invariant rather
    than two independently drifting copies — the same discipline `buildDeclEnv`,
    `declaredAxisSizes`, and `checkPredicateOutput`/`checkScheduledDtypes` already follow.

    Order of the three passes is preserved exactly as it was when this body lived inside
    `checkReadRanks`: declared tensors first (the DECLARATION is the strongest authority), then
    external names (first read establishes the expected arity), then produced-but-undeclared
    intermediates. A program violating more than one reports the first in that order. -/
def checkReadRanksIn (env : DeclEnv) (extNames : Finset String) (stmts : List Stmt) :
    Except CompileError Unit := do
  let reads : List (String × Nat) := stmts.flatMap stmtReads
  -- declared tensors: check against DeclEnv
  for (nm, arity) in reads do
    if let some decl := env[nm]? then
      let expected := decl.axisCount
      if arity != expected then throw (.rankMismatch nm expected arity)
  -- external tensors: check internal consistency (first read site establishes expected rank)
  let mut extRanks : HashMap String Nat := {}
  for (nm, arity) in reads do
    if nm ∈ extNames then
      match extRanks[nm]? with
      | none   => extRanks := extRanks.insert nm arity
      | some r => if arity != r then throw (.rankMismatch nm r arity)
  -- produced-but-undeclared intermediates: no declaration justifies over-indexing, so a read whose
  -- arity ≠ the produced (dedup'd) rank is malformed (Track A #1). FAIL LOUD rather than route an
  -- ill-typed reindexing / silently broadcast at eval.
  let producedRank : HashMap String Nat :=
    stmts.foldl (fun m s => m.insert s.lhsName (stmtLhsRank s)) {}
  for (nm, arity) in reads do
    unless env.contains nm || decide (nm ∈ extNames) do
      match producedRank[nm]? with
      | some r => if arity != r then throw (.rankMismatch nm r arity)
      | none   => pure ()
  -- A declared destination must have exactly the declaration's syntactic LHS positions. This is
  -- intentionally distinct from `stmtLhsRank`, which describes an undeclared producer's output.
  for s in stmts do
    match s with
    | .assign nm slots _ | .scatter nm slots _ =>
        match env[nm]? with
        | some decl =>
            let expected := decl.axisCount
            if slots.length != expected then throw (.rankMismatch nm expected slots.length)
        | none => pure ()

def checkReadRanks (rp : ResolvedProgram) : FreshM ResolvedProgram := do
  liftExcept (checkReadRanksIn rp.env rp.extNames rp.stmts)
  return rp

/-- `checkReadRanksIn` lifted to a whole SCHEDULED statement list — the shape both direct
    (`ScheduledProgram`-accepting) entries meet: `Eval.Plan.prepareEvalPlan`'s Step 0 and
    `Eval.evalScheduled`. The source pipeline reaches the rule through `checkReadRanks` instead,
    because that phase runs before `finalizeScans` has produced any `ScanStmt` at all.

    The TRAVERSAL is shared for the same reason the rule is, and it is deliberately the SAME
    traversal `checkScheduledDtypes` uses (`.plain` → its one statement; `.scan` → `base ++ recur`;
    every scan-block statement carries
    the read-arity obligation exactly as a top-level one does, and the flattened list is precisely
    what the source pipeline's own `checkReadRanks` saw before `finalizeScans` grouped those very
    statements into a scan node. Neither direct entry checked read ranks at all before this round,
    so a declared rank-2 `X` read with one index reached the checked backend — where source
    compilation rejects it as `rankMismatch` — and was resolved against a rank-1 input signature
    instead.

    `extNames` is RE-DERIVED (shared `externalReadNames`) from those flattened statements rather
    than read out of the cached `ScheduledProgram.extNames` field, on the same authority argument
    the rest of Step 0 already makes: on a hand-built schedule nothing ties the cached set to the
    statements, and a name wrongly listed there would be arity-checked as an external instead of
    against its producer's published rank. `env` is passed in (not re-derived) because both callers
    have already built it through the shared `buildDeclEnv` and its own failure —
    `duplicateTensorDecl` — must be reported BEFORE this, exactly as `resolveDecls` precedes
    `checkReadRanks` in the source pipeline. -/
def checkScheduledReadRanks (env : DeclEnv) (stmts : List ScanStmt) : Except CompileError Unit :=
  let flat : List Stmt := stmts.flatMap ScanStmt.sourceStmts
  checkReadRanksIn env (externalReadNames flat) flat

/-! ## The `checkDtypes` phase

Dtype invariants enforced after `checkReadRanks`.

**Predicate outputs must have `identity` nonlinearity.**
A stmt writing to a `predicate`-declared tensor carries {0,1} values; applying relu/softmax/normalize
to such an output is a semantic error. Reading a predicate tensor on the RHS is intentionally valid
(the indicator-function pattern); only the output-nonlin combination is rejected.

`.affine`/`.free` slots are unconstrained and pass through. -/

/-- Check B, extracted as one pure rule so the source pipeline (`checkDtypes`, below) and the
    checked backend's direct-schedule entry (`Eval.Plan.prepareEvalPlan`) enforce the SAME
    predicate-output invariant rather than two independently drifting copies.

    Order is nonlinearity BEFORE aggregation, matching `checkDtypes`'s original arm: a statement
    violating both reports `predicateNonlin`. After both, a unary-function factor (`exp/log/sin/cos/
    sqrt`, or the `recip` that `/` sugars to) is `predicateNonBoolean`: a predicate holds 0/1 and
    `Combine.bool`'s OR cannot make such a value one (`exp(-1)` would be stored as `0.3679`, `E / D`
    as `0.5`), so the program is refused rather than silently diverging from the declared sort; the
    rule is syntactic, so it also refuses the cases (`sqrt` of a 0/1 source) that happen to stay
    Boolean. -/
def checkPredicateOutput (env : DeclEnv) (s : Stmt) : Except CompileError Unit :=
  match s with
  | .assign nm _ rhs | .scatter nm _ rhs =>
      match env[nm]? with
      | some (.predicate _ _) =>
          if !(rhs.nonlin == .identity) then throw (CompileError.predicateNonlin nm)
          else if !(rhs.agg == .sum) then throw (CompileError.predicateAgg nm)
          else
            for t in rhs.body.terms do
              for f in t.factors do
                match f with
                | .unaryFn op src _ =>
                    let shown := match op with
                      | .log => s!"log({src})" | .exp => s!"exp({src})" | .sin => s!"sin({src})"
                      | .cos => s!"cos({src})" | .sqrt => s!"sqrt({src})" | .recip => s!"/ {src}"
                    throw (CompileError.predicateNonBoolean nm shown)
                | .read .. | .iverson _ => pure ()
      | none | some (.tensor ..) | some (.typedTensor ..) | some (.linear ..)
      | some (.typedLinear ..) | some (.axis ..) | some (.iter ..) => pure ()

/-- A tropical-sort statement (non-predicate destination with `agg` max/min, `Stmt.algebra`) may
    carry only the identity nonlinearity. Per-statement and map-free, so the two
    pipelines enforce it from the same call sites as `checkPredicateOutput`: `checkScheduledDtypes`
    and `checkDtypes`. A predicate destination is `bool`, never tropical, so it is not this rule's
    business (`checkPredicateOutput` reports it, and runs first). -/
def checkTropicalOutput (env : DeclEnv) (s : Stmt) : Except CompileError Unit :=
  match s with
  | .assign nm _ rhs | .scatter nm _ rhs =>
      if (s.algebra env).isTropical && !(rhs.nonlin == .identity) then
        throw (CompileError.tropicalNonlin nm)
      else pure ()

/-- The source `checkDtypes` statement checks lifted over a schedule: predicate-output semantics
    then the tropical rule for each statement, preserving top-level source order and each scan
    node's `base ++ recur` order. `validateScheduled` is the one caller, so `prepareEvalPlan` and
    `evalScheduled` reach it through that entry and report the same statement's violation. The
    source pipeline reaches the rule through `checkDtypes` instead, because it runs before
    `groupScans` has produced any `ScanStmt`. -/
def checkScheduledDtypes (env : DeclEnv) (stmts : List ScanStmt) : Except CompileError Unit := do
  for sc in stmts do
    for s in sc.sourceStmts do
      checkPredicateOutput env s
      checkTropicalOutput env s

def checkDtypes (rp : ResolvedProgram) : FreshM ResolvedProgram := do
  for s in rp.stmts do
    -- Predicate outputs must have identity nonlinearity and sum aggregation
    match s with
    | .assign _ _ _ | .scatter _ _ _ =>
        liftExcept (checkPredicateOutput rp.env s)
        liftExcept (checkTropicalOutput rp.env s)
  return rp

/-! ## The `checkScatterNonlin` phase

**Nonlinear-scatter policy:** a scatter write (an affine or diagonal
LHS — `slotsBecomeScatter`) may carry ONLY the `identity` nonlinearity; any other nonlinearity is
REJECTED here. `evalScatter` (`Eval/Scatter.lean`) evaluates a scatter's RHS body but does not
apply `rhs.nonlin`; admitting `Out[2*i] := relu(X[i])` would silently drop the `relu`.
Supporting a nonlinear scatter needs a semantic decision
(does the activation apply BEFORE collision-reduction, or AFTER the output is filled/reduced?)
that this phase does not make.

Runs here (pre-`lowerArith`), alongside `checkReadRanks`/`checkDtypes`, checking `r.nonlin ≠
Nonlin.identity`, NOT a match on `Nonlin`'s constructors, so every non-identity form is refused.
Checks BOTH shapes of the AST at
this point in the pipeline: an `.assign` whose LHS `slotsBecomeScatter` (the surface-compiled
case — `lowerArith`, Phase 4, is what reclassifies such an `.assign` into `Stmt.scatter`, and
that phase runs AFTER this one) and an already-`.scatter` stmt (a programmatic caller can build a
`Stmt.scatter` directly, bypassing the surface compiler entirely). -/
def checkScatterNonlin (rp : ResolvedProgram) : FreshM ResolvedProgram := do
  for s in rp.stmts do
    match s with
    | .assign nm ls rhs =>
        if slotsBecomeScatter ls && rhs.nonlin ≠ Nonlin.identity then
          throw (.unsupportedNonlinScatter nm)
    | .scatter nm _ rhs =>
        if rhs.nonlin ≠ Nonlin.identity then
          throw (.unsupportedNonlinScatter nm)
  return rp

/-! ## The `lowerArith` phase (Phase 4 — affine index arithmetic)

Affine *reads* (e.g.
`X[i+p, 2*j+r]`) are LEFT IN PLACE here — the later `route` phase absorbs each read's affine
`IdxExpr` into the consuming step's `reindexings` field (exactly where stride-maps live in
`BrBase`, §2.3). So `lowerArith` emits NO separate Slice/Reindex intermediate steps. Its
real job is the affine-LHS → `Stmt.scatter` reclassification. There is no injectivity guard: collisions
accumulate under the statement's aggregation, and a constant LHS coord (`Y[=3]`) is lowered to a
unit-axis placement (`lowerConstSlots`). A scan statement
(`iterAt`/`iterNext` slot) lowers its constant slot the same way: the unit-axis row
`n + 1·u` is a single-axis strided scan write that the reference and the checked scan path both place.
Base and step constants must agree (`inconsistentStateExtent` otherwise). A constant of `-1` is not
surface-spellable; hand-built, the reference refuses it with `scatterWriteOutOfRange` and the checked
plan with `scanWriteRowNotAdmitted`. Colliding multi-axis scan rows have reference semantics but
are not directly admitted by the checked scan path. -/

/-- A LHS slot that denotes an affine output coordinate (a Scatter write). Plain `free`
    axes and the scan slots (`iterAt`/`iterNext`) are NOT affine-scatter slots. -/
def LHSSlot.isAffine : LHSSlot → Bool
  | .affine _   => true
  | .free _     => false
  | .freeNorm _ => false
  | .iterAt _ _ => false
  | .iterNext _ => false

/-- A constant LHS slot `Y[=n]` is the single-axis placement
    `n + 1·u` over a FRESH synthetic axis `u` pinned to size 1 (named `#const<uid>` for display only:
    axis identity is the UID and nothing reads the name). The
    stride-aligned extent arm of `LHSSlot.outExtent` then gives `1·1 + n = n + 1`, the image is
    exactly `{n}`, and the reference's extent and the checked plan's derived extent agree. Returns the
    rewritten slots and the pinned axis declarations to append.

    A statement that carries a scan slot (`iterAt`/`iterNext`) is lowered the same way:
    the constant slot becomes a single-axis strided row over the size-1 synthetic axis, which the
    reference and the checked scan path both place (extent `n + 1`). -/
def lowerConstSlots (slots : List LHSSlot) : FreshM (List LHSSlot × List Decl) := do
  let mut out : List LHSSlot := []
  let mut ds : List Decl := []
  for sl in slots do
    match sl with
    | .affine (.const n) =>
        let u ← freshNonZero
        let ax : AxisSpec := ⟨"#const" ++ toString u, u, .nat⟩
        out := out ++ [.affine (.affine n [(1, ax)])]
        ds := ds ++ [.axis ax (some 1)]
    | .free _ | .freeNorm _ | .iterAt .. | .iterNext _
    | .affine (.axis _) | .affine (.scale ..) | .affine (.shift ..) | .affine (.affine ..) =>
        out := out ++ [sl]
  return (out, ds)

def lowerArith (rp : ResolvedProgram) : FreshM LoweredProgram := do
  let pairs ← rp.stmts.mapM (fun s => do
    match s with
    | .assign nm slots rhs =>
        -- Reclassify affine (Out[2*i,2*j]) OR diagonal (Y[i,i], a repeated free axis) LHS to a
        -- scatter that publishes its full placement rank — so declared/full-rank reads of it are
        -- sound. A constant slot is a scatter like any other; `lowerConstSlots` lowers it
        -- to a unit-axis placement, including in scan statements.
        if slotsBecomeScatter slots then
          let (slots', ds) ← lowerConstSlots slots
          return (Stmt.scatter nm slots' rhs, ds)
        else return (s, [])
    | .scatter nm slots rhs =>
        -- A hand-built `.scatter` gets the same constant-slot lowering; collisions ⊕-accumulate.
        let (slots', ds) ← lowerConstSlots slots
        return (Stmt.scatter nm slots' rhs, ds))
  return { decls := rp.decls ++ (pairs.map (·.2)).flatten, stmts := pairs.map (·.1), env := rp.env,
           extNames := rp.extNames }

/-! ## The `finalizeScans` phase (Phase 5 — recurrence → Scan nodes)

A scan is a base case (`LHSSlot.iterAt`, the `l = 0` slot) plus a recurrence step
(`LHSSlot.iterNext`, the `l+1` slot). Statements for DIFFERENT tensor names that share the SAME
iteration-axis UID form a COUPLED scan (the §12.1 example: `G` and `H` both recur over `l`), so
they are grouped into ONE `ScanStmt.scan`. Validation: every recur step needs a matching base
step of the same name (else `missingBaseCase`); and a recur step may not read its iteration axis
"ahead" (`l+1` look-ahead on the RHS — else `causalityViolation`).

The phase is three steps over one record: `analyzeScans` (pure: dependence, components, one `ScanRole` per statement),
`ScanAnalysis.check` (the refusals, in the order the tests pin), `ScanAnalysis.assemble` (the nodes). -/

/-- All `IdxExpr`s read on the RHS of a stmt (concatenated per factor, in order). -/
def Stmt.rhsReads (s : Stmt) : List IdxExpr := s.readFactors.flatMap (·.2)

/-- The scan STATES that advance over iteration axis `u`, each with the slot POSITIONS at which its recurrence
    (`iterNext`) advances on `u` (read off `Stmt.iterInfo`, the one owner of slot roles). A read of one of these at
    the step being computed sees only what the recurrence has already written, along the ADVANCING dimension: that
    dimension's index on `u` is held to the checked plan's rule (`readsIterAhead`). Another dimension of the same
    state is an ordinary read, as it is in the plan. -/
def scanStatesOver (stmts : List Stmt) (u : UID) : List (String × List Nat) :=
  stmts.filterMap fun s =>
    match (s.iterInfo.filter fun it => it.isRecur && it.axis.uid == u).map (·.pos) with
    | [] => none
    | ps => some (s.lhsName, ps)

/-- Causality check on the NET form of each RHS read of iteration axis `u` (`idxAffineForm` folded by
    `normalizeCoeffs`, so `U[o, 2*t - t + 1]` is the read `U[o, t + 1]`). A read whose net form is
    `c*u + n` in some dimension is refused when
    * it is `u + n` with `n > 0` (a look-ahead), for any tensor: external data is refused too, conservatively; or
    * the tensor is one of `states` (`scanStatesOver`), the dimension is one that state ADVANCES on, and `c ≠ 1`: the
      checked plan admits a state read only with coefficient exactly 1 on its advancing dimensions
      (`causalAdvancingRowIn`; a non-advancing dimension carries no obligation there), so `S[j, 2*t + 1]`, `S[j, 2*t]`,
      `S[j, 3 - t]` and `S[j, t + t + 1]` cannot reach that plan check through this phase.
      `S[2*t, l]` (`t` an ordinary index of a non-advancing dimension) is not refused. A read of an EXTERNAL tensor
      at a scaled index (`X[2*t]`, `X[2*t + 1]`) is a strided read of given data, which both backends admit and
      agree on, so it stays legal. A constant read (`A[=1]`, no axis) is not this shape and is never refused. -/
def readsIterAhead (states : List (String × List Nat)) (s : Stmt) (u : UID) : Bool :=
  s.readFactors.any fun (nm, es) =>
    let advancing := (states.filter (·.1 == nm)).flatMap (·.2)
    es.zipIdx.any fun (e, i) =>
      let (n, cf) := idxAffineForm e
      match normalizeCoeffs cf with
      | [(c, v)] => v == u && (if advancing.contains i then c != 1 || n > 0 else c == 1 && n > 0)
      | _ => false

/-- Map slot-position → iteration axis, read from a step (`iterNext`) stmt. -/
def Stmt.stepAxisAt (step : Stmt) : Nat → Option AxisSpec := fun p =>
  step.iterInfo.findSome? (fun it => if it.isRecur && it.pos == p then some it.axis else none)

/-- Rewrite a base stmt's `iterAt` slots so each adopts the step's iteration axis at the SAME
    slot position (the parser leaves base iter-axes as placeholders — `idxAxis ""` — so the
    slot's uid is the placeholder's, NOT the recurrence's). A base `iterAt` whose position has no
    matching step `iterNext` axis is left as-is. Each advancing slot of the step names one base slot,
    so positional recovery also handles multi-axis scans. -/
def Stmt.adoptBaseIterAxes (base step : Stmt) : Stmt :=
  let remap : List LHSSlot → List LHSSlot := fun ls =>
    ls.zipIdx.map (fun (sl, p) =>
      match sl with
      | .iterAt _ n =>
          match step.stepAxisAt p with
          | some a => .iterAt a n
          | none   => sl
      | .free _ | .freeNorm _ | .iterNext _ | .affine _ => sl)
  match base with
  | .assign nm ls r    => .assign  nm (remap ls) r
  | .scatter nm ls r => .scatter nm (remap ls) r

/-- The scan-dependency map of a statement list: each produced tensor name to the set of scan
    iteration-axis UIDs it (transitively) depends on. Every name written by a statement with an
    iteration slot is seeded with that statement's iteration axes, then the sets propagate through
    reads to a fixpoint (bounded: `dep` grows monotonically, capped by #stmts passes). A read of an
    EXTERNAL tensor adds nothing, even when it is indexed by an iteration axis. Used by `analyzeScans`
    (which statements are per-step intermediates of a scan). -/
def scanDependence (stmts : List Stmt) : HashMap String (List UID) := Id.run do
  let mut dep : HashMap String (List UID) := {}
  for s in stmts do
    unless s.iterInfo.isEmpty do
      dep := dep.insert s.lhsName ((dep.getD s.lhsName [] ++ s.iterInfo.map (·.axis.uid)).eraseDups)
  for _ in List.range (stmts.length + 1) do
    let mut changed := false
    for s in stmts do
      let cur := dep.getD s.lhsName []
      let merged := (cur ++ s.readNames.flatMap (fun r => dep.getD r [])).eraseDups
      if merged.length != cur.length then
        dep := dep.insert s.lhsName merged
        changed := true
    unless changed do break
  return dep

/-- Where a statement sits relative to the scans (`analyzeScans`). `i` indexes `ScanAnalysis.comps`. A role is a function
    of the program, computed once: the checks and the assembly below read it and re-derive nothing. -/
inductive ScanRole
  /-- no scan dependency: loop-invariant, evaluated once, before the scans -/
  | plain
  /-- an `iterAt` base case of component `i` -/
  | base (i : Nat)
  /-- a state recurrence (some `iterNext` slot) of component `i` -/
  | state (i : Nat)
  /-- a per-step intermediate of component `i`: it feeds the recurrence and is folded into its body -/
  | inter (i : Nat)
  /-- a per-step intermediate whose scan dependence spans several components: refused -/
  | straddle
  /-- scan-dependent but feeding no recurrence: emitted after the scans -/
  | post

/-- The analysis of a lowered program's scans: the statements (base cases having adopted their step's iteration axes),
    the scan-dependence map, the components (connected components over iteration-axis UIDs: two iteration statements are
    coupled iff their axis sets share a UID), and each statement's role (aligned with `stmts`). Pure data; every check
    and the assembly read it. -/
structure ScanAnalysis where
  stmts : List Stmt
  dep   : HashMap String (List UID)
  comps : List (List UID)
  roles : List ScanRole

/-- The iteration-axis UIDs of a statement, without duplicates. -/
def Stmt.iterAxisUids (s : Stmt) : List UID := (s.iterInfo.map (·.axis.uid)).eraseDups

/-- The analysis of `lp`'s scans: base-axis adoption, the dependence fixpoint, the components, the fed names, and one
    role per statement.

    BASE-AXIS ADOPTION: each recurrence (`iterNext`) carries the real iteration axis (name + uid); each base case
    (`iterAt`) carries only the placeholder axis (`idxAxis ""`). Before grouping, every base case adopts, BY SLOT
    POSITION, the axis of the same-name recurrence, so base and recurrence land in one component.

    DEPENDENCE: `scanDependence` maps each produced name to the iteration axes it transitively depends on.
    A non-iteration statement with an empty set is loop-invariant and stays plain (evaluated once);
    a nonempty set makes it a candidate for the per-component roles below.

    POST-SCAN CONSUMERS (role-based, PER COMPONENT). A name FEEDS a component's recurrence when it is a state of the
    component, is read by an iteration statement of the component, or is read by a fed scan-dependent non-iteration
    statement (closure by NAME: all writers of a fed name are fed). Only a component's OWN seeds count (`touches`), so a
    statement that does not depend on the component's axes (`Pc[j] := S[j, 2]` read by a LATER scan, `S` belonging to an
    earlier one) is a loop-invariant capture for it. A scan-dependent non-iteration statement fed by a component it
    depends on is a per-step intermediate of it; every other one is POST-SCAN, free to read states pinned or free, with
    the scan axis an ordinary axis, and may not read a per-step intermediate (`checkPostReads`). With ONE component
    every scan-dependent statement touches it. Fixpoints are bounded by `#stmts`. -/
def analyzeScans (lp : LoweredProgram) : ScanAnalysis := Id.run do
  let stepFor (nm : String) : Option Stmt :=
    lp.stmts.find? (fun s => s.lhsName == nm && s.iterInfo.any (fun t => t.isRecur == true))
  let stmts := lp.stmts.map (fun s =>
    if s.iterInfo.any (fun t => t.isRecur == false) && !s.iterInfo.any (fun t => t.isRecur == true) then
      match stepFor s.lhsName with
      | some step => s.adoptBaseIterAxes step
      | none      => s
    else s)
  let iterStmts := stmts.filter (fun s => !s.iterInfo.isEmpty)
  let dep := scanDependence stmts
  -- one component per connected class of axis-UID sets (bounded union-find: repeated merge)
  let mut comps : List (List UID) := iterStmts.map Stmt.iterAxisUids
  for _ in List.range (iterStmts.length + 1) do
    comps := comps.foldl (fun acc c =>
      match acc.find? (fun d => d.any (fun u => c.contains u)) with
      | some d => (acc.erase d) ++ [(d ++ c).eraseDups]
      | none   => acc ++ [c]) []
  let isScanDep : String → Bool := fun n => !(dep.getD n []).isEmpty
  let touches : List UID → String → Bool := fun comp n => (dep.getD n []).any (fun u => comp.contains u)
  let fedIn : List UID → List String := fun comp => Id.run do
    let inComp : Stmt → Bool := fun s => s.iterAxisUids.any (fun u => comp.contains u)
    let states : List String :=
      (stmts.filter (fun s => inComp s && s.iterInfo.any (·.isRecur))).map (·.lhsName)
    let mut fed : List String :=
      (states ++ (iterStmts.filter inComp).flatMap (·.readNames)).eraseDups
    for _ in List.range (stmts.length + 1) do
      let grown := (fed ++ stmts.flatMap (fun s =>
        if s.iterInfo.isEmpty && isScanDep s.lhsName && fed.contains s.lhsName
        then s.readNames else [])).eraseDups
      if grown.length == fed.length then break
      fed := grown
    return fed
  let fedPer : List (List UID × List String) := comps.map (fun c => (c, fedIn c))
  let isPost : Stmt → Bool := fun s => s.iterInfo.isEmpty && isScanDep s.lhsName &&
    !fedPer.any (fun cf => cf.2.contains s.lhsName && touches cf.1 s.lhsName)
  let roleOf : Stmt → ScanRole := fun s =>
    if !s.iterInfo.isEmpty then
      let i := (comps.findIdx? (fun c => s.iterAxisUids.any (fun u => c.contains u))).getD 0
      if s.iterInfo.any (·.isRecur) then .state i else .base i
    else
      let d := dep.getD s.lhsName []
      if d.isEmpty then .plain
      else if isPost s then .post
      else match comps.findIdx? (fun c => d.all (fun u => c.contains u)) with
        | some i => .inter i
        | none   => .straddle
  return { stmts, dep, comps, roles := stmts.map roleOf }

/-- A scan node from its axes, base cases and recurrence body: `name` is the first body (else base) statement's tensor.
    ScanAffine (Prop 8.7): affine only for a genuine 1-axis component (multi-axis ⇒ sequential) whose every
    recurrence statement (intermediates included) is identity-nonlin. -/
def ScanNode.ofParts (axes : List AxisSpec) (bases body : List Stmt) : ScanNode :=
  { name := ((body.head?.orElse (fun _ => bases.head?)).map Stmt.lhsName).getD ""
  , axes, base := bases, recur := body
  , isAffine := axes.length ≤ 1 && body.all (fun s => Stmt.nonlinOf s == Nonlin.identity) }

namespace ScanAnalysis

/-- Each statement with its role, in source order. -/
def tagged (a : ScanAnalysis) : List (ScanRole × Stmt) := a.roles.zip a.stmts

/-- The statements whose role satisfies `p`, in source order. -/
def stmtsWhere (a : ScanAnalysis) (p : ScanRole → Bool) : List Stmt :=
  (a.tagged.filter (fun rs => p rs.1)).map (·.2)

/-- The scan states: every name a state recurrence writes. -/
def stateNames (a : ScanAnalysis) : List String :=
  (a.stmtsWhere (fun | .state _ => true | _ => false)).map Stmt.lhsName

/-- Is this role a per-step intermediate (of one component, or spanning several)? -/
def isStepIntermediate : ScanRole → Bool
  | .inter _ | .straddle => true
  | .plain | .base _ | .state _ | .post => false

/-- The iteration axes a statement's mask may mention besides its own output axes: those of its OWN enclosing scan, for
    a step statement (a state recurrence or a per-step intermediate), both evaluators binding them to the live step
    coordinate. A base statement's pinned scan axis, and every other role, has none. -/
def stepScanAxes (a : ScanAnalysis) : ScanRole → List UID
  | .state i | .inter i => a.comps.getD i []
  | .plain | .base _ | .straddle | .post => []

/-- (1) A per-step intermediate whose scan-axis dependence spans more than ONE component is an unsupported cross-scan
    coupling (no §12.1 example needs it); fail loud. Within one (possibly multi-axis) component it is normal. -/
def checkNoStraddle (a : ScanAnalysis) : Except CompileError Unit := do
  for (r, s) in a.tagged do
    if let .straddle := r then
      throw (CompileError.shapeMismatch
        s!"{s.lhsName}: per-step intermediate spans multiple scan components"
        "a single scan component")

/-- (2)-(5) The checks of component `i`, in this order. -/
def checkComponent (a : ScanAnalysis) (i : Nat) : Except CompileError Unit := do
  let comp := a.comps.getD i []
  let states := a.stmtsWhere (fun | .state j => j == i | _ => false)
  let bases  := a.stmtsWhere (fun | .base j => j == i | _ => false)
  let inters := a.stmtsWhere (fun | .inter j => j == i | _ => false)
  -- FAIL LOUD (design §5): every state recurrence in a component MUST advance over the component's FULL axis set. A
  -- heterogeneous coupling (`H` over `{c}` coupled via `c` with `G` over `{r,c}`) would drop the non-head axes from the
  -- node's axis list and `evalScan` would silently mis-address the shorter tensor. Compared as UID sets.
  for r in states do
    let radv := ((r.iterInfo.filter (·.isRecur)).map (·.axis.uid)).eraseDups
    unless radv.length == comp.length && comp.all (fun u => radv.contains u) do
      throw (CompileError.inconsistentScanAxes
        s!"{r.lhsName}: coupled scan statements advance over different axis sets (each must advance over the component's full axis set)")
  -- Per state recurrence (per-step intermediates have no base case): a base case, then causality.
  for r in states do
    unless bases.any (fun b => b.lhsName == r.lhsName) do
      throw (CompileError.missingBaseCase r.lhsName)
    for u in comp do
      if readsIterAhead (scanStatesOver a.stmts u) r u then throw (CompileError.causalityViolation r.lhsName)
  -- The same causality rule holds for a per-step INTERMEDIATE: it is recomputed at the current step, so a look-ahead
  -- read (`E[o] := U[o, t + 1] · Z[o, t]`) has no value to see. (Only fed intermediates: a post statement ranges over
  -- the axis.)
  for s in inters do
    for u in comp do
      if readsIterAhead (scanStatesOver a.stmts u) s u then throw (CompileError.causalityViolation s.lhsName)
  -- FAIL LOUD (KG-scanprojection): an intermediate (no base case, or written under a state's name) whose OWN LHS
  -- references the component's iteration axis looks like a per-step read-out tracked across every `l`, which is not
  -- materialized (only same-step scratch intermediates, which never reference `l` on their own LHS, are supported).
  -- Reject rather than silently discard. A statement that does not feed the recurrence is post-scan and never reaches
  -- this loop.
  for s in inters do
    if (s.slots.filterMap (·.axisUID?)).any (fun u => comp.contains u) then
      throw (CompileError.scanProjectionUnsupported s.lhsName)

/-- (6) A post statement may not read a per-step intermediate. Checked after the component loop so a program with a scan
    defect (`missingBaseCase`, `causalityViolation`, ...) reports that first. -/
def checkPostReads (a : ScanAnalysis) : Except CompileError Unit := do
  let states := a.stateNames
  for (r, s) in a.tagged do
    if let .post := r then
      for n in s.readNames do
        if !states.contains n && a.tagged.any (fun (t, w) => isStepIntermediate t && w.lhsName == n) then
          throw (CompileError.readsPerStepIntermediate s.lhsName n)

/-- (7) A statement with an iteration slot may not read a per-step intermediate of ANOTHER component: the intermediate
    is block-local to its own scan and never published, so there is no value for the reader to see. (`schedule`'s
    readiness rule would refuse it anyway, but as a generic `cyclicDataflow`; this reports the cause.) Its own
    component's intermediates and the state names are fine. -/
def checkCrossReads (a : ScanAnalysis) : Except CompileError Unit := do
  let states := a.stateNames
  let owner : String → Option Nat := fun n =>
    if a.tagged.any (fun (t, w) => isStepIntermediate t && w.lhsName == n)
    then a.comps.findIdx? (fun c => (a.dep.getD n []).all (fun u => c.contains u)) else none
  for (r, s) in a.tagged do
    let mine? := match r with | .base i | .state i => some i | _ => none
    for n in s.readNames do
      unless states.contains n do
        match mine?, owner n with
        | some mine, some theirs =>
            if mine != theirs then throw (CompileError.readsPerStepIntermediate s.lhsName n)
        | _, _ => pure ()

/-- (8) A `(where …)` mask may only mention the statement's OWN output axes (its `.free`/`.freeNorm` slots): that is the
    basis the mask is evaluated over, on the reference evaluator and the checked plan alike, and any other axis has no
    column and reads coordinate 0. So `where k ≥ 1` over a contracted `k` masked everything, `where k ≤ 5` masked
    nothing, and inside a scan `where s ≤ t` meant `s ≤ 0` (a seeded scan axis is an `.iterAt`/`.iterNext` slot, not an
    output axis). Refuse rather than misread. The one exception is a STEP statement (`stepScanAxes`). A BASE
    statement's pinned scan axis stays refused. A POST-SCAN statement that ranges over the scan axis
    (`Sm[j, l.] := softmax(where l ≤ 1)(S[j, l])`) is fine: there it is an output axis. An EARLIER scan's axis as a free
    axis of a later scan's state is fine for the same reason. -/
def checkMasks (a : ScanAnalysis) : Except CompileError Unit := do
  for (r, s) in a.tagged do
    let outs : List UID := s.slots.filterMap LHSSlot.freeUID?
    let visible := outs ++ a.stepScanAxes r
    match (specsNonlin s.nonlinOf).find? (fun x => !visible.contains x.uid) with
    | some x => throw (CompileError.maskAxisNotOutput s.lhsName x.name)
    | none => pure ()

/-- Every check, in the precedence the tests pin: (1) the straddling intermediate; then COMPONENT BY COMPONENT in
    order of first appearance, (2) inconsistent axes, (3) per state its base case then its causality, (4) causality of
    the intermediates, (5) scan projection; then (6) post reads, (7) cross-component reads, (8) masks. The first
    failure wins. -/
def check (a : ScanAnalysis) : Except CompileError Unit := do
  a.checkNoStraddle
  for i in List.range a.comps.length do a.checkComponent i
  a.checkPostReads
  a.checkCrossReads
  a.checkMasks

/-- The scan program's statements: the plain (loop-invariant) ones, then one `ScanStmt.scan` per component (its base
    cases, and the recurrence body of per-step intermediates and state recurrences in source order, which is what
    `evalScan`'s step loop relies on: producers before consumers), then the post statements.
    A component without a state recurrence is refused rather than assigned empty axes. -/
def assemble (a : ScanAnalysis) : Except CompileError (List ScanStmt) := do
  let nodes ← (List.range a.comps.length).mapM fun i => do
    let bases  := a.stmtsWhere (fun | .base j => j == i | _ => false)
    let states := a.stmtsWhere (fun | .state j => j == i | _ => false)
    let body   := a.stmtsWhere (fun | .state j | .inter j => j == i | _ => false)
    -- axis list in step slot order, from a representative step (each advancing slot is one axis)
    let axes ← match states.head? with
      | some st => pure (((st.iterInfo.filter (·.isRecur)).mergeSort (fun x y => x.pos ≤ y.pos)).map (·.axis))
      | none =>
        match bases.head?.orElse (fun _ => body.head?) with
        | some s => throw (CompileError.emptyScanOutputs s.lhsName)
        | none => throw (CompileError.shapeMismatch
            s!"scan component {i} has no statements" "a representative scan statement")
    return ScanStmt.node (ScanNode.ofParts axes bases body)
  return (a.stmtsWhere (fun | .plain => true | _ => false)).map ScanStmt.plain ++ nodes ++
    (a.stmtsWhere (fun | .post => true | _ => false)).map ScanStmt.plain

end ScanAnalysis

/-- Group `iterAt`/`iterNext` statements by iteration-axis UID into (coupled) `ScanStmt.scan` nodes; pass everything else
    through as `ScanStmt.plain`. `analyzeScans`, then `ScanAnalysis.check` (base-case coverage, causality and the other
    refusals, in a fixed precedence), then `ScanAnalysis.assemble`. -/
def finalizeScans (lp : LoweredProgram) : FreshM ScanProgram := do
  let a := analyzeScans lp
  liftExcept a.check
  let stmts ← liftExcept a.assemble
  return { decls := lp.decls, stmts, env := lp.env, extNames := lp.extNames }

end LeanNCD
