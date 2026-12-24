import LeanNCD.Eval.Plan.EvalPlan

/-!
# Wave C prepared-plan bindings (C4)

Owns `SlotBinding`, `PlanBindings`, `PreparedPlan` — the source-name-keyed sidecar around a
`CheckedEvalPlan` (§5.4). No canonical bytes or fingerprint field (that's `Canonical.lean`, C5).

`PreparedPlan` is also the two-phase post-checked pipeline's own boundary: `CheckedEvalPlan` →
`PreparedPlan` (this file, production `LeanNCD`) → `JaxExecutableCandidate` → `JaxExecutable`
(`Executable.lean`, Thread 5, consumed only by the non-default `JaxEmit` library under
`jax_emit`). Thread 5's own plan named `Compile.lean` routing to the new
executable-creation entry point (`lowerCheckPlanToCandidate`) and a comment here on that account,
but that entry point lives in `JaxEmit`, not `LeanNCD` — wiring `Compile.lean` (production)
to call into it would be a wrong-direction dependency, so neither happened; this note records that
as a deliberate scope decision, not a silent omission.
-/

namespace LeanNCD.Eval.Plan

structure SlotBinding where
  name : String
  slot : TensorSlot
  deriving DecidableEq, BEq, Repr, Inhabited

/-- The subset of what used to be a plain `Array SlotBinding` that is checked, not merely assumed,
    to be a name-unique reordering of its OWN stored `inputSlots` field below: `bindings.map
    (·.slot)` is a `List.Perm` of `inputSlots` — deliberately NOT plain array/positional equality,
    because `Adapter.lean`'s `pack` resolves bindings by NAME, never by array position, and only a
    `Perm`-based proof lets a reordering of `bindings` (`AdapterTest.lean` Check 5) stay provably
    legal — and `bindings.map (·.name)` has no duplicates. IMPORTANT SCOPE NOTE: `aligned` proves
    the permutation against `inputSlots` as stored HERE, not against the enclosing
    `PreparedPlan.plan.raw.inputSlots` — nothing in this type ties the two together. The tie is
    `PreparedPlan.ofParts`, the only way to build a `PreparedPlan`: it checks `requiredInputs`
    against the plan's own `raw.inputSlots` (`checkPartsBindings`), so a validly-checked
    `RequiredBindings` paired with a mismatched `raw.inputSlots` is refused at construction. Private constructor:
    the only way to build one from outside this module is `checkBindings`, so a `RequiredBindings`
    misaligned against ITS OWN
    `inputSlots` field (duplicate/extra/missing slot, or a name bound twice) is unconstructable,
    not merely untested — that guarantee does not extend to alignment against some OTHER
    `inputSlots` array such as a differently-constructed `PreparedPlan`'s. No `BEq`/
    `DecidableEq`/`Inhabited`: same precedent as `PreparedPlan` itself (below) — compare through
    `.bindings` (a plain `Array SlotBinding`, which does derive `BEq`) rather than whole-struct
    equality. -/
structure RequiredBindings where private mk ::
  inputSlots : Array TensorSlot
  bindings   : Array SlotBinding
  aligned    : (bindings.map (·.slot)).toList.Perm inputSlots.toList
  deriving Repr

/-- First name in `names` that recurs later in the list, if any. Total and structurally recursive;
    used only to give `checkBindings`'s `.duplicateName` failure a concrete witness once
    `(bindings.map (·.name)).toList.Nodup` has already been decided false — that branch guarantees
    this returns `some`, never `none`; `checkBindings` unwraps with a self-documenting fallback
    string rather than an `Option`-shaped return type collapsing to a bare `""` sentinel that could
    be mistaken for a real (empty) name elsewhere. -/
private def firstDuplicateName : List String → Option String
  | [] => none
  | n :: rest => if rest.contains n then some n else firstDuplicateName rest

/-- The only public way to build a `RequiredBindings`. Reordering `bindings` is fine (`Perm`, not
    positional equality — see `RequiredBindings`'s doc comment for why), but the slot multiset must
    match `inputSlots` exactly and every name must be used at most once. -/
def checkBindings (inputSlots : Array TensorSlot) (bindings : Array SlotBinding) :
    Except BindingsError RequiredBindings :=
  if h : (bindings.map (·.slot)).toList.Perm inputSlots.toList then
    if (bindings.map (·.name)).toList.Nodup then
      .ok { inputSlots, bindings, aligned := h }
    else
      .error (.duplicateName
        ((firstDuplicateName (bindings.map (·.name)).toList).getD
          "<unreachable: checkBindings already confirmed a duplicate exists>"))
  else
    .error (.notAPermutation inputSlots (bindings.map (·.slot)))

/-- `materializedNames` is NOT deduplicated by name — one entry per PERSISTENT OUTPUT, in schedule
    order. That is one entry per persistent STATE for a `PlanStep.scan` (since Wave F F4 admitted
    source scans, a single coupled scan step publishes one complete history per state — see
    `Compile.lean`'s scan arm, which pushes one binding per `compiled.stateNames` entry, and
    `ScanCompileTest.lean`'s fixture B, where one scan step yields `#[G, H]`). For a top-level
    statement it is NOT simply "one entry per `PlanStep.local (.assign _)`" any more (Thread 4): an `.identity`
    statement still publishes its one name off its own `.assign` step, exactly as before, but a
    `.pointwise`/`.axiswise` statement compiles to a `.assign → .pointwise`/`.axiswise` chain whose
    INTERNAL `.assign` publishes no materialized name at all — only the trailing `.pointwise`/
    `.axiswise` step publishes the statement's one name (see `Compile.lean`'s `prepareEvalPlan`
    `.plain` branch, and `NonlinCompileTest.lean` Section 3, which pins this directly: the internal
    slot is never named). Block-local scratch inside a scan is deliberately NOT here — it never
    becomes an outer slot or a materialized name. Only hand-built bindings can repeat a name (then
    `unpack` (Task 3) inserts each in order, so the LAST entry for a repeated name is the one that
    survives); `prepareEvalPlan` never repeats one.

    Additive collection (decision note §C.8): the private per-writer tensors `T#k` that the
    collector introduces are NOT persistent outputs — `materializedNames` omits them, so a
    collected multi-writer name appears exactly once, under its public name (so the repeated-name
    entries and `unpack`'s "last write wins" above now only describe a hand-built `PlanBindings`;
    `prepareEvalPlan` never repeats a public name). Two further fields
    record what that omission would otherwise lose:

    * `privateSlots` — the publication slots of the omitted private names, in publication order.
      They are still published by the raw plan (`rawPublicationSlots`), so `checkPreparedBindings`
      expects `materializedNames`' slots to be exactly the publication sequence MINUS these. The
      hidden slots are trusted like the names are (nothing authenticates that they belong to
      generated `T#k` writers), and `prepareEvalPlan` is the only producer in practice (a
      `PreparedPlan` of any other origin is still validated by `ofParts`, but this trust is
      not); hardening (store the
      hidden `SlotBinding`s and require `<base>#<digits>` with a visible base whose slot is later)
      is parked.
    * `definedNames` — every name the schedule writes (public, private, and scan-local scratch),
      deduplicated in first-write order: the set a supplied input may not name (decision note B3,
      `InputBindingError.inputIsDefined`). Defaults to empty, i.e. no input is refused, for a
      hand-built `PlanBindings`. -/
structure PlanBindings where
  requiredInputs    : RequiredBindings
  materializedNames : Array SlotBinding
  privateSlots      : Array TensorSlot := #[]
  definedNames      : Array String := #[]
  deriving Repr

/-- The ONE defined-input rule: the first name (in `definedNames` order, the schedule's write
    order) that the caller supplied (`supplied`) although the plan defines it. `prepareEvalPlan`
    asks it of the signature's entries (`InputSignatureError.definedName`); `packBodyOf` and
    `unpackBodyOf` ask it of the named environment (`InputBindingError.inputIsDefined`). The two
    error types differ and stay separate; the rule that picks the offender does not. -/
def firstDefinedName (definedNames : Array String) (supplied : String → Bool) : Option String :=
  definedNames.find? supplied

/-- No `deriving` clause: `CheckedEvalPlan` (private constructor) has no `BEq`/`DecidableEq`/
    `Inhabited` of its own (same as `CheckedAssignPlan`'s established precedent), and
    `List EvalWarning` has no `Repr`. Tests compare through field projections (`.bindings`,
    `.plan.raw`, ...) rather than whole-struct equality — the same idiom already used elsewhere for
    private-constructor types. -/
structure PreparedPlan where private mk ::
  plan     : CheckedEvalPlan
  bindings : PlanBindings
  warnings : List EvalWarning

/-- Raw resolver used only behind `CheckedPreparedBindings`, pairing each already-validated binding's
    name with its slot value.  Metadata and execution share it after one whole-sidecar validation.
    the accessor failed loud on an out-of-range slot while `unpack` silently substituted an empty
    scalar tensor for it and published that under the binding's name, so the two boundaries could —
    and did — disagree about the same `PlanBindings`. Sharing the traversal is what stops them
    drifting again; a caller supplies the table, this function supplies the discipline.

    Order and repeats are `materializedNames`' own (see its doc comment: NOT deduplicated), so the
    result stays positionally parallel to it and `unpack`'s "later insertion wins" semantics for a
    repeated name is preserved exactly.

    Fails loud rather than defaulting: a slot outside `table` is `PlanError.slotOutOfRange` (the
    existing constructor every other slot-table lookup in this subsystem already raises —
    `Check.lean`, `Nonlin.lean`, `Block.lean`), carrying the offending slot and the table size.
    `mapM` short-circuits at the FIRST offending entry, so no prefix of a malformed binding list is
    ever handed back to a caller half-resolved. Neither fabricating a value nor filtering the entry
    out is acceptable: fabricating misdescribes the binding (a scalar `f64` signature for a Boolean
    destination, an empty tensor for a real result), and filtering silently breaks the positional
    correspondence with `materializedNames` that both consumers rely on. -/
private def rawMaterializedWith {α : Type} (bindings : Array SlotBinding) (table : Array α) :
    Except PlanError (Array (String × α)) :=
  bindings.mapM (fun sb =>
    match table[sb.slot]? with
    | some v => .ok (sb.name, v)
    | none   => .error (.slotOutOfRange sb.slot table.size))

/-- The output slots a raw plan actually publishes.  The adjacent nonlinearity rule is necessarily
    syntactic: raw IR records no compiler-provenance or identity/nonlinearity tag.

    A `.scatter` step publishes its one destination slot with no lookahead of its own: it carries
    its compute half INSIDE `ScatterPlan.compute` rather than as a separate preceding step, so there
    is no internal slot to suppress, and a non-identity nonlinearity on a scatter is rejected
    outright on the reference path (`unsupportedScatterNonlin`), so there is no
    `scatter → pointwise/axiswise` pair to fuse.  The `.assign` lookahead's catch-all therefore
    publishes an assignment that precedes a scatter, which is right if that assignment is a separate
    statement's result.  A single scatter statement never decomposes into an assign-then-scatter
    pair: `Compile.lean`'s scatter branch emits exactly one `.scatter` step with its compute half
    nested inside, so the only way an `.assign` precedes a `.scatter` here is when it is an earlier,
    distinct statement's result (S-A Tasks 5/6, the latter's SA5 corpus entry pinning exactly that
    adjacency). -/
private def rawPublicationSlots (raw : RawEvalPlan) : Array TensorSlot :=
  (Array.range raw.steps.size).foldl (fun acc i =>
    match (raw.steps[i]? : Option PlanStep) with
    | some (PlanStep.local (.assign a)) =>
        match (raw.steps[i + 1]? : Option PlanStep) with
        | some (PlanStep.local (.pointwise p)) =>
            if p.sourceSlot == a.destinationSlot then acc else acc.push a.destinationSlot
        | some (PlanStep.local (.axiswise p)) =>
            if p.sourceSlot == a.destinationSlot then acc else acc.push a.destinationSlot
        | none | some (PlanStep.local (.assign _)) | some (PlanStep.local (.scatter _))
        | some (PlanStep.scan _) => acc.push a.destinationSlot
    | some (PlanStep.local (.scatter s)) => acc.push s.compute.destinationSlot
    | some (PlanStep.local (.pointwise p)) => acc.push p.destinationSlot
    | some (PlanStep.local (.axiswise p)) => acc.push p.destinationSlot
    | some (PlanStep.scan s) => acc ++ s.states.map (·.destSlot)
    | none => acc) #[]

/-- Checked view of a `PreparedPlan`'s bindings.  Its constructor is private so public consumers
    cannot retain an unchecked raw binding list after crossing the prepared-plan boundary. -/
structure CheckedPreparedBindings where private mk ::
  requiredInputs : RequiredBindings
  materializedBindings : Array SlotBinding

/-- Validate the name sidecar against this plan's own raw slots.  Names remain deliberately
    unauthenticated: positional raw IR can prove slots and required-name uniqueness, not origins. -/
def checkPartsBindings (plan : CheckedEvalPlan) (bindings : PlanBindings) :
    Except PreparedBindingsError CheckedPreparedBindings := do
  let raw := plan.raw
  let requiredInputs ← match checkBindings raw.inputSlots bindings.requiredInputs.bindings with
    | .ok checked => pure checked
    | .error e => throw (.requiredInputs e)
  match rawMaterializedWith bindings.materializedNames raw.tensorSigs with
  | .error e => throw (.materializedSlot e)
  | .ok _ => pure ()
  let published := rawPublicationSlots raw
  -- A hidden (private) slot must be one the raw plan really publishes; the visible bindings then
  -- cover exactly the rest of the publication sequence, in order.
  for s in bindings.privateSlots do
    unless published.contains s do throw (.privateSlotUnpublished s)
  let expected := published.filter (fun s => !bindings.privateSlots.contains s)
  let actual := bindings.materializedNames.map (·.slot)
  unless actual == expected do
    throw (.publicationSlots expected actual)
  return { requiredInputs, materializedBindings := bindings.materializedNames }

/-- `checkPartsBindings` on a built `PreparedPlan`: the consumers (`pack`, `unpack`, the JAX gate)
    still call it for the `CheckedPreparedBindings` view, which `PreparedPlan.ofParts` discards.
    It cannot fail for a `PreparedPlan` (construction already ran it); keeping the redundant check
    is deliberate and its removal is parked. -/
def checkPreparedBindings (source : PreparedPlan) :
    Except PreparedBindingsError CheckedPreparedBindings :=
  checkPartsBindings source.plan source.bindings

/-- The only public way to build a `PreparedPlan`: the sidecar is validated against the plan's own raw
    slots first. -/
def PreparedPlan.ofParts (plan : CheckedEvalPlan) (bindings : PlanBindings)
    (warnings : List EvalWarning) : Except PreparedBindingsError PreparedPlan := do
  let _ ← checkPartsBindings plan bindings
  return { plan, bindings, warnings }

/-- The same prepared plan with its warnings rewritten (plan and bindings, hence validity, unchanged). -/
def PreparedPlan.mapWarnings (p : PreparedPlan) (f : EvalWarning → EvalWarning) : PreparedPlan :=
  { p with warnings := p.warnings.map f }

/-- Resolve the materialized bindings after `checkPreparedBindings` has established that their
    slots are exactly the raw plan's publication sequence. -/
def CheckedPreparedBindings.materializedWith {α : Type} (checked : CheckedPreparedBindings)
    (table : Array α) : Except PlanError (Array (String × α)) :=
  rawMaterializedWith checked.materializedBindings table

/-- Ordered materialized SIGNATURES (Task 4.3): pairs each `PlanBindings.materializedNames` entry
    with its own slot's `TensorSignature`, read from the checked plan's `raw.tensorSigs` table —
    same order, including repeats, as `materializedNames` itself (its own doc comment: NOT
    deduplicated; a name repeated in hand-built bindings appears twice here too, each with its own
    slot's signature). Exposes the destination dtype `prepareEvalPlan`'s Step D derives from the source
    declaration (`dtypeOfDecl`, `Signature.lean`) at the one boundary a caller can observe it without
    reaching into `plan.raw` and re-deriving the pairing by hand.

    This accessor validates the whole sidecar first, then uses the checked resolver against the
    signature table.  Its failure is a `PreparedBindingsError`, preserving the nested
    `PlanError.slotOutOfRange` when bounds are the first failed obligation.
    Out-of-range is unreachable for every `PreparedPlan`: its constructor is private and
    `PreparedPlan.ofParts` runs `checkPartsBindings` first, so the check here re-establishes what
    construction already guarantees and can only report the `ofParts` error family. -/
def PreparedPlan.materializedSignatures (p : PreparedPlan) :
    Except PreparedBindingsError (Array (String × TensorSignature)) := do
  let checked ← checkPreparedBindings p
  match checked.materializedWith p.plan.raw.tensorSigs with
  | .ok values => pure values
  | .error e => throw (.materializedSlot e)

end LeanNCD.Eval.Plan
