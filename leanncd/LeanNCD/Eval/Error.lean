import LeanNCD.Exec.Uid
import LeanNCD.DSL.Ast
import LeanNCD.Eval.Tensor

namespace LeanNCD.Eval

-- Owns every diagnostic the evaluator can produce: `ShapeError` (axis-sizing failures, whether
-- raised by `Contract`/`Scatter`/`Scan` directly or surfaced from the `SizeSolve` affine solver),
-- `EvalWarning` (non-fatal `inferAxisSizes` warnings), and the top-level `EvalError` that every
-- worker's `Except EvalError _` returns. This is a LEAF module in the Eval/ dependency graph:
-- it imports only `Exec.Uid` (for `UID`/`CompileError`) and `DSL.Ast` (for `UnaryOp`/`LHSSlot`),
-- never anything under `Eval/` itself — `Tensor.lean`, `Gather.lean`, `Contract.lean`, etc. all
-- import Error, never the reverse, so there is exactly one place a new diagnostic case can be
-- added without risking an import cycle.
--
-- Design (Wave E, 4h): errors are layered causes, not one flat stringly family —
-- `EvalError.shape` nests a `ShapeError`, `ShapeError.solveFailure` nests a `SolveDiagnostic`
-- (moved here verbatim from `SizeSolve.lean`, which now only CONSTRUCTS diagnostics and never
-- renders them), and `EvalError.compile` nests an already-typed `CompileError` rather than
-- flattening it to a string. Every constructor here is closed and specific to a real throw site
-- inventoried across `Gather`/`Contract`/`Nonlin`/`Scatter`/`Scan`/`SizeSolve`/`SizeInfer`/`Eval`
-- before this file was written — there is no generic `unsupported String` escape hatch, and no
-- speculative backend/phase taxonomy beyond what those real sites need.
--
-- `ToString` instances below are the ONLY renderers for each type (one per family, matching the
-- rule that errors propagate as typed values and are rendered solely at presentation/test
-- boundaries) and are written to reproduce the pre-4h flat message text BYTE-FOR-BYTE — every
-- string literal in this file was copied from the throw site it replaces, not freshly composed,
-- so a diff against the old string constants is the correctness check for this file.

/-- The four ways the affine size system (`SizeSolve.solveSizeConstraints`) can fail to yield a
    valid concrete size assignment. Public (unlike its pre-4h home in `SizeSolve.lean`, where it
    was `private` because `EvalError` was still `String`): `ShapeError.solveFailure` now nests a
    `SolveDiagnostic` built from this, and typed tests (`AffineShapeSolverTest`) match on `.kind`
    directly instead of grepping the rendered message. -/
inductive SolveFailureKind
  | inconsistent
  | underdetermined
  | nonIntegral
  | nonPositive
  deriving Repr, DecidableEq

/-- Everything `renderSolveDiagnostic` needs to produce one rich failure message: which kind of
    failure, which UIDs are implicated, a kind-specific detail string, the contributing source
    labels, and remediation/ml-hint text. Moved here verbatim from `SizeSolve.lean` (same fields,
    same defaults) — `solveSizeConstraints` still constructs these, but only `Error.lean` renders
    or offers remediation for them now. -/
structure SolveDiagnostic where
  kind : SolveFailureKind
  unconstrained : List UID := []
  offendingUid? : Option UID := none
  detail? : Option String := none
  sourceRefs : List String := []
  remediation : List String := []
  mlHints : List String := []
  deriving DecidableEq

/-- Kind-specific remediation guidance, computed lazily by `renderSolveDiagnostic` unless a
    diagnostic already carries an explicit `remediation` list. Public (moved verbatim from
    `SizeSolve.lean`): typed tests can call this directly on a caught `SolveDiagnostic` to assert
    the exact guidance text without re-deriving it from the rendered string. -/
def remediationOfDiagnostic (d : SolveDiagnostic) : List String :=
  match d.kind with
  | .inconsistent =>
      [ "verify cited tensor dimensions and affine offsets are mutually consistent"
      , "if mismatch is intentional, split equations across distinct output axes" ]
  | .underdetermined =>
      [ "bind unconstrained axes with explicit axis declarations"
      , "add independent affine reads so rank matches variable count" ]
  | .nonIntegral =>
      [ "adjust stride/dilation-like coefficients to satisfy divisibility"
      , "shift constants or input extents so inferred size is integral" ]
  | .nonPositive =>
      [ "increase effective input extent or reduce negative shifts"
      , "ensure inferred output window size stays strictly positive" ]

/-- Render a `SolveDiagnostic` to the composite failure message: a kind-specific base clause,
    then optional detail/sources/remediation/ml-hint suffixes, each appended only if present, in
    this fixed order. Moved here verbatim from `SizeSolve.lean`'s `renderSolveDiagnostic` (same
    logic, same text) — this is the sole renderer `ShapeError.solveFailure` delegates to. -/
def renderSolveDiagnostic (d : SolveDiagnostic) : String :=
  let base := match d.kind with
    | .inconsistent => "affine size system inconsistent"
    | .underdetermined => s!"affine size system underdetermined (unconstrained uids: {d.unconstrained})"
    | .nonIntegral =>
        match d.offendingUid? with
        | some u => s!"affine size system non-integral (uid {u})"
        | none   => "affine size system non-integral"
    | .nonPositive =>
        match d.offendingUid? with
        | some u => s!"affine size system non-positive (uid {u})"
        | none   => "affine size system non-positive"
  let withDetail := match d.detail? with
    | some txt => s!"{base} ({txt})"
    | none => base
  let withSources := if d.sourceRefs.isEmpty then
      withDetail
    else
      s!"{withDetail}; sources: {d.sourceRefs}"
  let remediation := if d.remediation.isEmpty then remediationOfDiagnostic d else d.remediation
  let withRemediation := if remediation.isEmpty then
      withSources
    else
      s!"{withSources}; actions: {remediation}"
  if d.mlHints.isEmpty then
    withRemediation
  else
    s!"{withRemediation}; ml-hints: {d.mlHints}"

/-- Which call site raised an `unsizedAxis` failure. Each site's original message wording differs
    (different verb, different parenthetical) even though the underlying condition — an axis-UID
    with no entry in the solved `sizes` map — is the same; this closed enum is exactly as wide as
    the real call sites found by the 4h throw-site inventory (`Contract.evalAssignSeeded` ×3,
    `Scatter.evalScatter` ×1, `Scan.evalScan` ×1), no wider. Adding a new site here is the only
    change needed to preserve its exact wording; `ShapeError.unsizedAxis` itself never changes. -/
inductive UnsizedAxisSite
  | assignOutput     (nm : String)
  | assignSeeded     (nm : String)
  | assignContracted (nm : String)
  | scatterSource
  | scanIteration    (axisName : String)
  deriving DecidableEq

/-- Axis/shape-sizing failures: everything that can go wrong turning read positions and scatter
    outputs into concrete axis sizes. Raised from several modules (`Contract`, `Scatter`, `Scan`,
    `SizeInfer`, `SizeSolve`) — not just `SizeInfer.lean` — since the underlying concern (an axis
    or shape computation lacking a size) is the same regardless of which worker discovers it
    first; nesting under `EvalError.shape` groups them for callers that want to react to "any
    shape problem" without enumerating every producer. -/
inductive ShapeError
  | unsizedAxis (uid : UID) (site : UnsizedAxisSite)
  | unsizedScatterOutput (slot : LHSSlot)
  | sizeConflict (uid : UID) (existing : Nat) (new : Nat)
  | solveFailure (diagnostic : SolveDiagnostic)
  | negativeOnlyAxis (uid : UID) (sources : List String)
  | writerExtentMismatch (name : String) (writer dimension expected actual : Nat)
  | writerExtentExceedsBox (name : String) (writer dimension box actual : Nat)
  /-- A scatter placement whose image over the source box leaves the destination at `dimension`
      (0-based): the writes span `[minImage, maxImage]` but the destination is `extent` wide. The
      user-facing, source-located form of `PlanError.scatterWriteOutOfRange`, raised while
      compiling so that error never has to travel as the compiler-bug `invalidPlan`. -/
  | scatterImageOutOfRange (name : String) (dimension : Nat) (minImage maxImage : Int) (extent : Nat)
  /-- A supplied tensor whose rank differs from the number of index positions its program reads it with
      (`reads`: the read's index count, which the pipeline has already pinned to the declaration;
      `supplied`: the rank of the tensor handed in). Raised once, by `inferAxisSizesCore`, the one place a
      concrete input shape meets a read position, so the reference evaluator and the checked plan refuse the
      same input the same way instead of one evaluating it and the other reaching `invalidPlan`. -/
  | inputRankMismatch (name : String) (reads supplied : Nat)
  deriving DecidableEq

/-- The sole renderer for `ShapeError` — reproduces every pre-4h message byte-for-byte. -/
def ShapeError.render : ShapeError → String
  | .unsizedAxis uid site =>
      match site with
      | .assignOutput nm =>
          s!"evalAssign {nm}: output axis (uid {uid}) has no inferable size (it appears in no read position)"
      | .assignSeeded nm     => s!"evalAssign {nm}: seeded axis (uid {uid}) has no declared size"
      | .assignContracted nm => s!"evalAssign {nm}: contracted axis (uid {uid}) has no inferable size"
      | .scatterSource        => s!"evalScatter: unsized source axis uid {uid}"
      | .scanIteration nm =>
          s!"evalScan: unsized iteration axis '{nm}' (uid {uid}) — pin it with \
`axis {nm} : ℕ = N`, or ensure some read fixes its extent"
  | .unsizedScatterOutput slot =>
      s!"scatterOutShape: unsized axis in scatter output coordinate for slot {repr slot}"
  | .sizeConflict uid existing new => s!"axis size conflict for uid {uid}: {existing} vs {new}"
  | .solveFailure diagnostic => renderSolveDiagnostic diagnostic
  | .negativeOnlyAxis uid sources =>
      s!"axis uid {uid} is purely negatively constrained (appears only with non-positive \
coefficients in all reads; sources: {sources}); add an explicit axis declaration"
  | .writerExtentMismatch name writer dimension expected actual =>
      s!"multi-writer {name}: writer {writer}, dimension {dimension}: expected extent {expected}, actual {actual}"
  | .writerExtentExceedsBox name writer dimension box actual =>
      s!"multi-writer {name}: writer {writer}, dimension {dimension}: extent {actual} exceeds declared box extent {box}"
  | .scatterImageOutOfRange name dimension minImage maxImage extent =>
      s!"scatter {name}: dimension {dimension}: writes span [{minImage}, {maxImage}] but the destination extent is {extent}"
  | .inputRankMismatch name reads supplied =>
      s!"input {name}: the program reads it with {reads} index position(s) but the supplied tensor has rank {supplied}"

instance : ToString ShapeError := ⟨ShapeError.render⟩

/-- `s` with every maximal identifier token replaced by `own` of it. The token alphabet is the DSL's (Lean's): ASCII
alphanumerics, `_`, `#`, Greek and other letter-like characters and subscripts, and a prime that follows the token's first
character (a state `h'` is scratched as `h'__scatter`). A token ending in a prime that `own` leaves alone is retried without it,
so a quoted name (`'Z__scatter'`) is still renamed. The free-text parts of a diagnostic quote tensor names inside larger strings
(`Z__scatter[...]` source labels), so a typed field cannot be renamed there; whole tokens are, so `G__scatter_` is never read as
`G__scatter` followed by `_`. `own` is `scratchOwnerName` over the program's `scratchOwners` (identity on every name the program
did not generate). -/
def renameIdents (own : String → String) (s : String) : String :=
  let isId (tok : String) (c : Char) : Bool :=
    c.isAlphanum || c == '_' || c == '#' || Lean.isLetterLike c || Lean.isSubScriptAlnum c || (c == '\'' && !tok.isEmpty)
  let flush (tok : String) : String :=
    let r := own tok
    if r != tok || !tok.endsWith "'" then r else own (tok.dropEnd 1).toString ++ "'"
  let (out, tok) := s.foldl (fun (out, tok) c =>
    if isId tok c then (out, tok.push c) else (out ++ flush tok ++ c.toString, "")) ("", "")
  out ++ flush tok

/-- Show the user's tensor, not a generated state-scatter scratch, in the sizing site of a diagnostic (C9; `own` is
`scratchOwnerName` over the program's `scratchOwners`). -/
def UnsizedAxisSite.renameScratch (own : String → String) : UnsizedAxisSite → UnsizedAxisSite
  | .assignOutput nm     => .assignOutput (own nm)
  | .assignSeeded nm     => .assignSeeded (own nm)
  | .assignContracted nm => .assignContracted (own nm)
  | .scatterSource       => .scatterSource
  | .scanIteration a     => .scanIteration a        -- an axis name, never a generated tensor

/-- The solver diagnostic's free text (`detail?`, `sourceRefs`) quotes the tensors it read (`<name>[<index>]`); `remediation`
and `mlHints` are fixed advice. -/
def SolveDiagnostic.renameScratch (own : String → String) (d : SolveDiagnostic) : SolveDiagnostic :=
  { d with detail? := d.detail?.map (renameIdents own), sourceRefs := d.sourceRefs.map (renameIdents own) }

/-- Show the user's tensor, not a generated state-scatter scratch, in every shape diagnostic (`own` is `scratchOwnerName` over
the program's `scratchOwners`; C8b, made total in C9). Applied once, at the `prepareEvalPlan` and `evalScheduled` boundaries. Every
constructor is listed, no wildcard: a new `ShapeError` must decide here whether it can name a scratch. -/
def ShapeError.renameScratch (own : String → String) : ShapeError → ShapeError
  | .unsizedAxis uid site                  => .unsizedAxis uid (site.renameScratch own)
  | .unsizedScatterOutput slot             => .unsizedScatterOutput slot     -- renders the slot, not a name
  | .sizeConflict uid existing new         => .sizeConflict uid existing new
  | .solveFailure diagnostic               => .solveFailure (diagnostic.renameScratch own)
  | .negativeOnlyAxis uid sources          => .negativeOnlyAxis uid (sources.map (renameIdents own))
  | .writerExtentMismatch name writer dimension expected actual =>
      .writerExtentMismatch (own name) writer dimension expected actual
  | .writerExtentExceedsBox name writer dimension box actual =>
      .writerExtentExceedsBox (own name) writer dimension box actual
  | .scatterImageOutOfRange name dimension minImage maxImage extent =>
      .scatterImageOutOfRange (own name) dimension minImage maxImage extent
  | .inputRankMismatch name reads supplied => .inputRankMismatch name reads supplied  -- a caller-supplied input, never a scratch

/-- The one non-fatal diagnostic `inferAxisSizes` can emit (Issue H: a fully-known multi-term
    read whose max index reaches or exceeds its tensor's dimension — valid under padded semantics,
    but often surprising). `EvalWarning` is a single-variant enum rather than a bare `String`
    precisely so a future second warning kind is a new constructor, not a new ad-hoc prefix
    convention on an unstructured string. -/
inductive EvalWarning
  | paddedAccess (source : String) (maxIndex : Int) (dimension : Nat)
  deriving DecidableEq

/-- The warning's `source` is the read label `<name>[<index>]` (C9: a scratch read shows the user's tensor). -/
def EvalWarning.renameScratch (own : String → String) : EvalWarning → EvalWarning
  | .paddedAccess source maxIndex dimension => .paddedAccess (renameIdents own source) maxIndex dimension

/-- The sole renderer for `EvalWarning`. It states what `gatherCast` does at an out-of-range read. -/
def EvalWarning.render : EvalWarning → String
  | .paddedAccess source maxIndex dimension =>
      s!"padded-access warning: {source} max-index {maxIndex} ≥ dim {dimension}; \
an out-of-range read makes its term the reduction identity \
(an inline unary in a real or Boolean statement reads f(0))"

instance : ToString EvalWarning := ⟨EvalWarning.render⟩

/-- Deterministic context captured in `gatherCast` for a `.unaryFn` factor: which
    tensor was read and the resolved integer coordinate the read failed at. The original
    `applyUnaryFn` domain-check messages (`log`/`sqrt`/`recip`) carry NO such context — this
    structure exists so a typed test (or a future richer renderer) CAN inspect it, without
    changing what the initial `ToString` text says; `gatherCast`'s `.unaryFn` branch recomputes
    `coord` via `evalIdx` (cheap, already-available data) rather than threading it through
    `gatherCell`'s return type. -/
structure EvalContext where
  tensor : String
  coord  : List Int
  deriving DecidableEq

/-- Which worker discovered a missing tensor name. These are the three real lookup boundaries:
    scalar gathering, assignment's up-front read validation, and scatter's corresponding
    validation. Keeping the site closed preserves each legacy message prefix without allowing an
    arbitrary string to become a second error-dispatch channel. -/
inductive UnknownTensorSite
  | gather
  | assign
  | scatter
  deriving DecidableEq

/-- Partial unary operations whose mathematical domains can reject a gathered value. Keeping this
    narrower than `UnaryOp` prevents diagnostics for impossible cases such as an `exp` domain
    failure; the worker converts to this type only in the three branches that can actually fail. -/
inductive UnaryDomainOp
  | log
  | sqrt
  | recip
  deriving DecidableEq, BEq, Repr

/-- The single, context-free home for every unary transcendental's math and domain partiality
    (`log`/`sqrt`/`recip` fail loud; `exp`/`sin`/`cos` are total). Both evaluators call this and wrap
    the returned `UnaryDomainOp` into their own error channel — the reference `applyUnaryFn` below
    re-attaches its `EvalContext` (`EvalError.unaryDomain`), the checked-plan `gatherFactorWith`
    (`Eval/Plan/Carrier.lean`, through the binary64 `instCarrierFloat.applyUnary`) attaches a positional slot
    (`PositionalInputError.unaryDomain`). Adding a future unary operator is one `UnaryOp`
    constructor and one arm in EACH of this function and its native binary32 sibling below
    (`UnaryOp.applyChecked32`, same domain predicates); both evaluators then inherit it and parity
    holds by construction. This is the binary64 home; `UnaryOp.applyChecked32` sits directly
    below. -/
def _root_.LeanNCD.UnaryOp.applyChecked : LeanNCD.UnaryOp → Float → Except UnaryDomainOp Float
  | .log,   v => if v ≤ 0.0 then .error .log else .ok (Float.log v)
  | .sqrt,  v => if v < 0.0 then .error .sqrt else .ok (Float.sqrt v)
  | .exp,   v => .ok (Float.exp v)
  | .sin,   v => .ok (Float.sin v)
  | .cos,   v => .ok (Float.cos v)
  | .recip, v => if v == 0.0 then .error .recip else .ok (1.0 / v)

/-- The binary32 sibling of `UnaryOp.applyChecked`, beside it so the domain rules for both carriers
    are read together: the SAME domain predicates (`log` rejects `≤ 0`, `sqrt` rejects `< 0`,
    `recip` rejects `== 0`), each evaluated with IEEE binary32 comparison, and native `Float32`
    math (never binary64-then-narrow, which computes a different function). Reuses
    `UnaryDomainOp`. -/
def _root_.LeanNCD.UnaryOp.applyChecked32 :
    LeanNCD.UnaryOp → Float32 → Except UnaryDomainOp Float32
  | .log,   v => if v ≤ Float32.ofBits 0x00000000 then .error .log else .ok (Float32.log v)
  | .sqrt,  v => if v < Float32.ofBits 0x00000000 then .error .sqrt else .ok (Float32.sqrt v)
  | .exp,   v => .ok (Float32.exp v)
  | .sin,   v => .ok (Float32.sin v)
  | .cos,   v => .ok (Float32.cos v)
  | .recip, v =>
      if v == Float32.ofBits 0x00000000 then .error .recip
      else .ok (Float32.ofBits 0x3f800000 / v)

/-! ### NaN-propagating `max` / `min`

Lean ≤ 4.36's `Max.max`/`Min.min` on `Float` are `if a ≤ b then b else a` / `if a ≤ b then a else b`
(Lean 4.37 made them IEEE `maximum`/`minimum`, which orders `-0.0 < +0.0`; the helpers below spell the
old comparison out so `-0.0` ties keep their order and the golden JAX fixtures are unchanged), which
silently DROP a NaN that is the second argument (`max 1 NaN = 1`) but keep it as the first
(`max NaN 1 = NaN`). The tropical ⊕ and the `ScalarBinOp.max`/`.min` of both backends are instead
NaN-propagating — any NaN operand gives NaN, in either argument order — so a NaN never vanishes
from a reduction depending on where it sits in the fold. These four helpers are the single home of
that rule: the reference `Combine` (`Eval/Contract.lean`) and the checked plan's `instCarrierFloat`/`instCarrierFloat32`
(`Eval/Plan/Dense.lean`) both import this file, so neither layer defines its own copy. -/

/-- NaN-propagating binary64 `max`: a NaN in either argument is the result. -/
def maxNaN (a b : Float) : Float :=
  if a.isNaN then a else if b.isNaN then b else if a ≤ b then b else a

/-- NaN-propagating binary64 `min`: a NaN in either argument is the result. -/
def minNaN (a b : Float) : Float :=
  if a.isNaN then a else if b.isNaN then b else if a ≤ b then a else b

/-- NaN-propagating binary32 `max`: the native `Float32` sibling of `maxNaN`. -/
def maxNaN32 (a b : Float32) : Float32 :=
  if a.isNaN then a else if b.isNaN then b else if a ≤ b then b else a

/-- NaN-propagating binary32 `min`: the native `Float32` sibling of `minNaN`. -/
def minNaN32 (a b : Float32) : Float32 :=
  if a.isNaN then a else if b.isNaN then b else if a ≤ b then a else b

/-- Why `resolveNonlin` rejected an `.axiswise` nonlinearity. Both cases are direct, unconditional
    throws in `resolveNonlin` (no solver, no context) — a closed two-case enum, not a bare string,
    since there are exactly two ways this can fail and neither will ever need extra payload. -/
inductive NormAxisReason
  | notAmongOutputAxes
  | notMarked
  deriving DecidableEq

/-- Why `evalScan` rejected a scan node's shape. Both cases are direct structural throws (wrong
    `ScanStmt` variant reaching a function that only handles one shape, or a scan with no
    iteration axis) — a closed enum of the exact sites the 4h inventory found, not a speculative
    "invalid state" catch-all. -/
inductive InvalidScanReason
  | plainNotHandledHere
  | noIterationAxis
  deriving DecidableEq

/-- Every error any Eval/ worker can raise. Layered: `.compile`/`.shape` nest an already-typed
    cause (never flattened to a string) rather than duplicating that type's cases here; the
    remaining constructors are closed and specific to the real throw sites the 4h inventory found
    in `Gather`/`Contract`/`Nonlin`/`Scatter`/`Scan`/`Eval` — no generic `unsupported String`, no
    broad phase/role taxonomy speculatively added ahead of a second real producer. -/
inductive EvalError
  | compile (cause : CompileError)
  | shape (cause : ShapeError)
  | unknownTensor (site : UnknownTensorSite) (name : String)
  | invalidSeed (nm : String) (uid : UID) (value : Int) (bound : Nat)
  | unaryDomain (op : UnaryDomainOp) (value : Float) (context : EvalContext)
  | invalidNormAxis (reason : NormAxisReason)
  /-- B6: a scatter source coordinate whose affine image lies outside the destination extent. This
      was a silent skip (a vestige of overwrite semantics); it is now an error. `outCoord` is the
      full destination coordinate (every slot, signed: a negative bias or coefficient gives a
      negative entry); `sourceCoord` is the source coordinate that produced it, in
      `scatterSourceAxes` order. The scan-local write (`writeScanStmtSlice`) raises it too since
      F3-a: for an out-of-range write, and also when the slot count differs from the state rank
      (the pipeline refuses that with `rankMismatch`). In the rank case the message below, which
      names `evalScatter` and the destination extent, is misleading; a dedicated constructor is
      parked. -/
  | scatterWriteOutOfRange (nm : String) (outCoord : List Int) (sourceCoord : List Nat)
  | unsupportedScatterNonlin (nm : String)
  | invalidScanNode (reason : InvalidScanReason)
  /-- A tensor this evaluator was asked to compute with is declared in a storage kind it does not
      implement. Every worker here is `Float` (IEEE-754 binary64) end to end — the accumulator, the
      `Combine` semirings, `DenseTensor.data` — so an explicitly `f32`-declared tensor cannot be
      evaluated at its declared precision, and executing it as `Float` would silently answer a
      DIFFERENT question than the declaration asks. `name` is the offending tensor: the first f32
      name in used-name order for `evalScheduled`, and the destination-then-read-sources order for
      the direct entries. -/
  | unsupportedDtype (name : String)
  -- Scan-structure refusals (reference-alignment, scan group). Each is a scan program the checked
  -- backend already rejects on principle (the `ScanCompileError` of the same name) and which the
  -- reference used to evaluate to a silently wrong or order-dependent value. All are raised by
  -- `evalScan`'s up-front `checkScanStructure` BEFORE any state is allocated; its documented check
  -- order decides which one wins when a program has several faults. `scan` is the scan node's
  -- name; every index is a 0-based position in the scan's `base` or `recur` list.
  /-- A base write touches no scan boundary: none of its scan-axis slots is `.iterAt _ 0`, so the
      seed it writes (e.g. a base pinned only at history index 1) is lost or order-dependent. -/
  | baseWriteNotAtBoundary (scan state : String) (baseIdx : Nat)
  /-- Two base writes of the SAME state may cover a common cell: no dimension separates them (by
      distinct pinned literals, or equal positive strides with different offset residues). Exact
      duplicates and a corner shared by a row-0 and a column-0 face are both refused; there is no
      declared-order precedence. -/
  | baseWritesOverlap (scan state : String) (firstBase secondBase : Nat)
  /-- Two recurrence statements both produce the result of the SAME state, whether they are
      assigns or scatters (two parity-split scatters `S[2*j,l+1]`, `S[2*j+1,l+1]` count). The old
      reference let the second silently win. `firstRecur`/`secondRecur` are 0-based positions in
      the scan's `recur` list. -/
  | duplicateStateResult (scan state : String) (firstRecur secondRecur : Nat)
  /-- Two recurrence statements of one scan produce the same per-step scratch `name`, counted over
      the WHOLE block including statements that read it in between (`T := S; U := T; T := X; ...`):
      the old reference ran `T` as a mutable variable, whose value depended on statement order.
      Top-level duplicate writes outside a scan are unaffected. `firstRecur`/`secondRecur` are
      0-based positions in the scan's `recur` list. -/
  | duplicateScratchProducer (scan name : String) (firstRecur secondRecur : Nat)
  /-- A state's placements declare different extents: dimension `dim` is `expected` wide in the
      state's first placement (its first base write) but `actual` wide in a later base write or in
      the recurrence result, e.g. a stride-2 base `S[2*j,0]` (6 wide for `j = 3`) against a result
      `S[k,l+1]` with `k = 5` or `7`. The old reference silently cropped or zero-extended. -/
  | inconsistentStateExtent (scan state : String) (dim expected actual : Nat)
  /-- A state placement carries an `.affine` slot that names no source axis, e.g. the zero-scale
      write `S[0*j,0]` (normalized coefficients empty): it addresses one fixed row, which the old
      reference turned into an empty `[0, ..]` state. `stmtIndex` is the position in the scan's
      `base` list when `isBase`, else in `recur`; `dim` is the slot's 0-based LHS position. Only
      this row shape is refused here (the checked backend's other non-admitted rows are not). -/
  | scanWriteRowNotAdmitted (scan name : String) (isBase : Bool) (stmtIndex dim : Nat)
  /-- A `.free`/`.freeNorm` slot of statement `stmt` names axis `axisUid`, which the reference SEEDS
      for that statement: one of the statement's own `.iterAt` pins in a BASE statement, any of the
      scan's iteration axes in a recurrence (step) statement. The reference drops a seeded slot from
      the slice and writes at the seed coordinate, so such a statement used to evaluate to a silently
      wrong value (e.g. the source `S[j, 0, l]` / `S[j., l+1, l]`); the checked backend refuses it in
      `analyzeScan` (`duplicateAxisInLhs`, `contextAxisAsFreeOutput`, and for a step state
      result carrying `.free l` without `.iterNext l`, `stateResultNotAdvancing` /
      `partialAdvancingResult`). `stmtIndex` is the
      position in the scan's `base` list when `isBase`, else in `recur`. An EARLIER scan's axis
      carried as a `.free` slot of a LATER scan is not seeded by the later scan and is unaffected, as
      is a base `.free c` on a scan axis other than the statement's own pins. -/
  | scanSeededAxisAsOutput (scan stmt : String) (isBase : Bool) (stmtIndex : Nat) (axisUid : UID)
  /-- Base statement `baseIdx` reads a scan state (its own or another's). Base writes run in
      declaration order over a shared environment, so the value read depended on whether the
      reading base came before or after the state's own base. `state` is the first state name read,
      in right-hand-side order. -/
  | stateReadInBaseBlock (scan : String) (baseIdx : Nat) (state : String)
  /-- (Also raised for a LATER scan's base/step statement `stmt` reading an earlier scan's state; the
      name predates the block case.) A PLAIN (post-scan) statement `stmt` reads scan state `state` with dimension `dim`, one of the
      state's ADVANCING dimensions, pinned to the literal `lit` outside `[0, extent)`. Unlike a free
      or shifted read, which is absent out of range, a pinned literal on an advancing dimension names
      a history slot that does not exist, and the old reference silently read `0`. Mirrors the checked
      backend's `ScanCompileError.plainStatePinOutOfRange`. Raised by `evalScheduled` for the first
      offending read of `stmt`, in right-hand-side order, then its lowest advancing dimension. -/
  | plainStatePinOutOfRange (state stmt : String) (dim : Nat) (lit : Int) (extent : Nat)
  -- Reduction-marker refusals (reference-alignment, marker group), raised by `checkNormMarkers`
  -- (`Nonlin.lean`) at the entry of every statement evaluator. Positions are 0-based indices into
  -- the statement's WHOLE LHS slot list (iteration slots included), exactly as the checked
  -- backend's `NonlinCompileError` payloads count them.
  /-- A `.` reduction marker on a statement whose nonlinearity is not axiswise (identity or
      pointwise): the marker has no reduction to belong to, and the old reference ignored it.
      `pos` is the first marked slot. Includes scatters (`Out[2*i, j.] := X[i, j]`). -/
  | unmarkedReductionAxis (stmt : String) (pos : Nat)
  /-- An axiswise statement marks two or more reduction axes. The old reference normalised along
      the FIRST silently. `firstPos`/`secondPos` are the first two marked slots. -/
  | multipleMarkedReductionAxes (stmt : String) (firstPos secondPos : Nat)
  /-- A supplied input names a tensor the program defines (writes), including a private
      per-writer tensor `T#k` of additive collection. Inputs and defined tensors are disjoint
      (spec §13.6); the old reference silently replaced the supplied value. Raised by
      `evalScheduled` for the first defined name, in schedule write order, that `inputs` binds. -/
  | inputIsDefined (name : String)
  /-- A supplied input whose stored buffer holds `size` values while its header `shape` implies a
      different count (`DenseTensor.sizeOf shape`). The workers size from the header and read a
      missing cell as `0.0`, so a short buffer would be zero-extended and a long one cropped
      unseen. Raised by `evalScheduled` for the first such input in used-name order, after
      `inputIsDefined` and before size inference; the checked backend's twin is
      `InputBindingError.storageMismatch`. -/
  | inputBufferMismatch (name : String) (shape : List Nat) (size : Nat)

/-- The sole renderer for `EvalError` — reproduces every pre-4h message byte-for-byte.
    `.unaryDomain`'s `context` is deliberately NOT rendered (its `EvalContext` carries strictly
    MORE information than the original flat message ever did); surfacing it is a future,
    test/tooling-only concern, not a change to today's user-facing text. -/
def EvalError.render : EvalError → String
  | .compile cause => s!"compile failed: {repr cause}"
  | .shape cause => cause.render
  | .unknownTensor site name =>
      let siteName := match site with
        | .gather => "gather"
        | .assign => "evalAssign"
        | .scatter => "evalScatter"
      s!"{siteName}: unknown tensor {name}"
  | .invalidSeed nm uid value bound =>
      s!"evalAssign {nm}: seed coordinate {value} for axis (uid {uid}) is out of range [0, {bound})"
  | .unaryDomain op value _context =>
      match op with
      | .log   => s!"log domain error: log({value}) undefined for non-positive input"
      | .sqrt  => s!"sqrt domain error: sqrt({value}) undefined for negative input"
      | .recip => s!"div domain error: 1/{value} undefined for zero input"
  | .invalidNormAxis reason =>
      match reason with
      | .notAmongOutputAxes => "resolveNonlin: marked norm axis is not among its output axes"
      | .notMarked => "resolveNonlin: applies softmax/normalize but no output axis is marked (·)"
  | .scatterWriteOutOfRange nm outCoord sourceCoord =>
      s!"evalScatter {nm}: write to output coord {outCoord} (from source coord {sourceCoord}) \
is outside the destination extent"
  | .unsupportedScatterNonlin nm =>
      s!"evalScatter: non-identity nonlinearity on scatter {nm} is unsupported (Spike-3 Stage-0 policy)"
  | .invalidScanNode reason =>
      match reason with
      | .plainNotHandledHere => "evalScan: plain handled by evalScheduled, not here"
      | .noIterationAxis => "evalScan: scan node has no iteration axis"
  | .unsupportedDtype name =>
      s!"unsupported dtype: tensor {name} is declared f32, which the Float (binary64) reference \
evaluator does not implement"
  | .baseWriteNotAtBoundary scan state baseIdx =>
      s!"evalScan {scan}: base statement {baseIdx} for state {state} writes no scan boundary \
(no scan-axis slot is pinned at index 0)"
  | .baseWritesOverlap scan state a b =>
      s!"evalScan {scan}: base statements {a} and {b} for state {state} may write the same cell \
(no dimension separates them)"
  | .duplicateStateResult scan state a b =>
      s!"evalScan {scan}: recurrence statements {a} and {b} both produce the result of state {state}"
  | .duplicateScratchProducer scan name a b =>
      s!"evalScan {scan}: recurrence statements {a} and {b} both produce the scratch {name}"
  | .inconsistentStateExtent scan state dim expected actual =>
      s!"evalScan {scan}: state {state} dimension {dim} is {expected} wide in its first placement \
but {actual} wide in a later one"
  | .scanWriteRowNotAdmitted scan name isBase idx dim =>
      s!"evalScan {scan}: {if isBase then "base" else "recurrence"} statement {idx} for {name} has an \
affine slot at dimension {dim} that names no source axis"
  | .scanSeededAxisAsOutput scan stmt isBase idx uid =>
      s!"evalScan {scan}: {if isBase then "base" else "recurrence"} statement {idx} for {stmt} has a \
free output slot on axis (uid {uid}), which the scan seeds for that statement"
  | .stateReadInBaseBlock scan baseIdx state =>
      s!"evalScan {scan}: base statement {baseIdx} reads scan state {state}"
  | .plainStatePinOutOfRange state stmt dim lit extent =>
      s!"evalScheduled: statement {stmt} reads scan state {state} at {lit} on advancing dimension \
{dim}, outside [0, {extent})"
  | .unmarkedReductionAxis stmt pos =>
      s!"{stmt}: LHS slot {pos} is marked (·) as a reduction axis but the statement is not axiswise"
  | .multipleMarkedReductionAxes stmt a b =>
      s!"{stmt}: LHS slots {a} and {b} are both marked (·) as reduction axes; an axiswise \
statement marks exactly one"
  | .inputIsDefined name =>
      s!"evalScheduled: supplied input {name} names a tensor the program defines"
  | .inputBufferMismatch name dims size =>
      s!"evalScheduled: supplied input {name} has shape {dims} ({DenseTensor.sizeOf dims} values) \
but its buffer holds {size}"

instance : ToString EvalError := ⟨EvalError.render⟩

/-- Show the user's tensor, not a generated state-scatter scratch, in every runtime diagnostic (`own` is `scratchOwnerName` over
the schedule's `scratchOwners`; C8b, made total in C9). Applied once, where `evalScheduled` reports. Every constructor is listed,
no wildcard: a new `EvalError` must decide here whether it can name a scratch. `own` is applied to every name field, a scan's
label included: it is the identity on every name the program did not generate, and a generated name is never a user's. -/
def EvalError.renameScratch (own : String → String) : EvalError → EvalError
  | .compile cause                    => .compile cause     -- NOT renamed: `CompileError` is the front end's channel and the front end rejects the program before it can name a scratch; reachable only from a hand-built schedule (`validateScheduled`)
  | .shape cause                      => .shape (cause.renameScratch own)
  | .unknownTensor site name          => .unknownTensor site (own name)
  | .invalidSeed nm uid value bound   => .invalidSeed (own nm) uid value bound
  | .unaryDomain op value context     => .unaryDomain op value { context with tensor := own context.tensor }
  | .invalidNormAxis reason           => .invalidNormAxis reason
  | .scatterWriteOutOfRange nm outCoord sourceCoord => .scatterWriteOutOfRange (own nm) outCoord sourceCoord
  | .unsupportedScatterNonlin nm      => .unsupportedScatterNonlin (own nm)
  | .invalidScanNode reason           => .invalidScanNode reason
  | .unsupportedDtype name            => .unsupportedDtype (own name)
  | .baseWriteNotAtBoundary scan state baseIdx => .baseWriteNotAtBoundary (own scan) (own state) baseIdx
  | .baseWritesOverlap scan state a b => .baseWritesOverlap (own scan) (own state) a b
  | .duplicateStateResult scan state a b => .duplicateStateResult (own scan) (own state) a b
  | .duplicateScratchProducer scan name a b => .duplicateScratchProducer (own scan) (own name) a b
  | .inconsistentStateExtent scan state dim expected actual =>
      .inconsistentStateExtent (own scan) (own state) dim expected actual
  | .scanWriteRowNotAdmitted scan name isBase idx dim => .scanWriteRowNotAdmitted (own scan) (own name) isBase idx dim
  | .scanSeededAxisAsOutput scan stmt isBase idx uid => .scanSeededAxisAsOutput (own scan) (own stmt) isBase idx uid
  | .stateReadInBaseBlock scan baseIdx state => .stateReadInBaseBlock (own scan) baseIdx (own state)
  | .plainStatePinOutOfRange state stmt dim lit extent => .plainStatePinOutOfRange (own state) (own stmt) dim lit extent
  | .unmarkedReductionAxis stmt pos   => .unmarkedReductionAxis (own stmt) pos
  | .multipleMarkedReductionAxes stmt a b => .multipleMarkedReductionAxes (own stmt) a b
  | .inputIsDefined name              => .inputIsDefined name   -- the name of an input the CALLER supplied: shown as given
  | .inputBufferMismatch name dims size => .inputBufferMismatch name dims size   -- likewise a caller-supplied input

/-- A fatal evaluation outcome together with every non-fatal warning discovered before it.
    Defined beside the diagnostic types rather than the scheduled worker because shape inference
    itself can now fail after emitting earlier warnings. The underlying `EvalError` remains nested
    for typed matching and byte-compatible rendering. -/
structure EvalFailure where
  error : EvalError
  warnings : List EvalWarning

/-- `EvalError.renameScratch` over the error and the warnings (C9). -/
def EvalFailure.renameScratch (own : String → String) (failure : EvalFailure) : EvalFailure :=
  { error := failure.error.renameScratch own, warnings := failure.warnings.map (·.renameScratch own) }

/-- Render a failed evaluation exactly like its fatal error. Warning presentation remains an
    explicit caller decision instead of being duplicated into the legacy-compatible error text. -/
def EvalFailure.render (failure : EvalFailure) : String :=
  toString failure.error

instance : ToString EvalFailure := ⟨EvalFailure.render⟩

end LeanNCD.Eval
