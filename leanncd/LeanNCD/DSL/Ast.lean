import LeanNCD.Base.SizeExpr
import LeanNCD.Exec.Uid   -- reuse the canonical `UID := Nat`; do NOT redefine it (duplicate-def error)
import LeanNCD.DSL.Target
import LeanNCD.DSL.SortAlgebra   -- `AggOp`, `SortAlgebra`: the semiring decision has one owner
import Std.Data.HashMap   -- `DeclEnv`, relocated here (see `buildDeclEnv` below)

namespace LeanNCD

inductive AxisKind
  | real
  | nat
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

structure AxisSpec where
  name : String
  uid  : UID
  kind : AxisKind
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- The element type written in an EXPLICIT `tensor <ty> A(…)` or `linear <ty> W(…)` declaration
    (`Decl.typedTensor` / `Decl.typedLinear`).

    `Decl.tensor` — the spelling with no element type at all — remains the binary64 declaration and
    is unchanged byte-for-byte; this family carries every element type a declaration can name
    explicitly, including the complex spellings `complex64`/`complex128`, which parse but are
    rejected (`rejectComplexDecls`). Future precisions are added HERE, as one more constructor,
    rather than as one more `Decl` constructor per dtype: every exhaustive `Decl` match then keeps a
    single `.typedTensor` arm that dispatches on this type instead of growing with the dtype
    vocabulary. -/
inductive TensorElementType
  | f32
  | f64
  | complex64    -- 2 × f32 (JAX/NumPy TOTAL-bit naming). Spelled only: rejected by `buildDeclEnv`
  | complex128   -- 2 × f64. Spelled only: rejected by `buildDeclEnv`
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

inductive Decl
  | tensor    : String → List AxisSpec → Decl
  | typedTensor : TensorElementType → String → List AxisSpec → Decl
  | predicate : String → List AxisSpec → Decl
  | linear    : String → List AxisSpec → (bias : Bool) → Decl
  | typedLinear : TensorElementType → String → List AxisSpec → (bias : Bool) → Decl
  | axis      : AxisSpec → Option Nat → Decl   -- `axis l : ℕ = 3`: declares an axis's dtype + optional pinned size
  | iter      : AxisSpec → Nat → Decl          -- `iter l = 3`: the ONLY way to declare a scan iteration
                                                 -- axis (#5b) — pinned-only (no `Option`), kind is always
                                                 -- `.nat` (forced at elaboration, `Elab.lean`), never `ℝ`
  deriving DecidableEq, Repr, Lean.ToExpr

inductive IdxExpr
  | axis   : AxisSpec → IdxExpr
  | const  : Int → IdxExpr
  | scale  : Int → AxisSpec → IdxExpr
  | shift  : AxisSpec → Int → IdxExpr
  | affine : Int → List (Int × AxisSpec) → IdxExpr
  deriving DecidableEq, Repr, Lean.ToExpr

/-- Normalize an `IdxExpr` to canonical integer-affine form `(c0, [(coef, uid)])`. The single
    affine-lowering primitive shared by the compile path (`idxToRow`, dense over a degree basis) and
    the eval size solver (`Eval/Shape.lean`, sparse) — see `idxDensify`. -/
def idxAffineForm : IdxExpr → Int × List (Int × UID)
  | .axis a      => (0, [(1, a.uid)])
  | .const n     => (n, [])
  | .scale c a   => (0, [(c, a.uid)])
  | .shift a n   => (n, [(1, a.uid)])
  | .affine n xs => (n, xs.map (fun (c, a) => (c, a.uid)))

/-- Densify a sparse affine coefficient list over a degree basis `us` (column order = `us`): the
    `u`-th entry is the sum of the coefficients whose uid is `u`. The bridge from `idxAffineForm`
    (basis-free) to the dense row `idxToRow` needs. -/
def idxDensify (cf : List (Int × UID)) (us : List UID) : List Int :=
  us.map (fun u => cf.foldl (fun acc p => if p.2 == u then acc + p.1 else acc) 0)

/-- Express a read coordinate `IdxExpr` as an integer-affine combination of the degree axes
    identified by uids `us` (column order = `us`): returns `(coeff-row, bias)`. The dense view of the
    shared `idxAffineForm` primitive (M2 dedup, §6.2) — `coeffs = densify (affine coeffs) over us`,
    `bias = affine const`. -/
def idxToRow (us : List UID) (e : IdxExpr) : (List Int × Int) :=
  (idxDensify (idxAffineForm e).2 us, (idxAffineForm e).1)

/-- Every `idxToRow` coefficient row has exactly one entry per degree axis (`idxDensify` is a
    `us.map`), so its length is `us.length`. The load-bearing fact for `StMatP` well-formedness of
    reindexings (Track A): a built reindexing's `coeffs` rows are `domLen`-wide. -/
theorem idxToRow_fst_length (us : List UID) (e : IdxExpr) : (idxToRow us e).1.length = us.length := by
  simp [idxToRow, idxDensify]

private def addCoeff (acc : List (Int × UID)) (coef : Int) (u : UID) : List (Int × UID) :=
  match acc with
  | [] => if coef == 0 then [] else [(coef, u)]
  | (c, v) :: rest =>
      if v == u then
        let c' := c + coef
        if c' == 0 then rest else (c', v) :: rest
      else
        (c, v) :: addCoeff rest coef u

private def insertCoeffSorted (acc : List (Int × UID)) (entry : Int × UID) : List (Int × UID) :=
  match acc with
  | [] => [entry]
  | hd :: tl =>
      if entry.2 < hd.2 then
        entry :: acc
      else
        hd :: insertCoeffSorted tl entry

/-- Sort coefficient entries by UID (stable). Exposed for `SizeSolve`'s constraint canonicalisation. -/
def sortCoeffs (coeffs : List (Int × UID)) : List (Int × UID) :=
  coeffs.foldl (fun acc entry => insertCoeffSorted acc entry) []

/-- THE net-coefficient normaliser: fold duplicate-UID coefficients together (dropping any that
    cancel to zero) and list the survivors sorted by UID. Every question about which axes an affine
    expression NAMES (the placement UIDs of an LHS slot, source-freeness, the size solver's
    positions) is answered from this list, so the answers cannot disagree.

    The list ORDER is a decided property, not an accident: ascending UID. The densified view
    `idxDensify cf us` over a first-seen basis agrees with it on every VALUE (pinned by
    `test/DSL/SlotViewTest.lean`), and a consumer that needs a different order (the reference's
    first-seen `scanScatterSourceAxes`) says so itself. -/
def normalizeCoeffs (coeffs : List (Int × UID)) : List (Int × UID) :=
  sortCoeffs (coeffs.foldl (fun acc (coef, u) => addCoeff acc coef u) [])

/-- Geometry shared by bounded collection and checked scatter preflight. Zero-scale syntax
    remains admitted; only the explicit constant constructor is classified as constant. -/
inductive ScatterAffineClass
  | bounded | constant | multiAxis
  deriving DecidableEq, BEq

def scatterAffineClass : IdxExpr → ScatterAffineClass
  | .const _ => .constant
  | e =>
      let (_, cf) := idxAffineForm e
      if (normalizeCoeffs cf).length > 1 then .multiAxis else .bounded

inductive PredArith
  | embed : IdxExpr → PredArith
  | mul   : PredArith → PredArith → PredArith
  | iabs  : PredArith → PredArith
  deriving DecidableEq, Repr, Lean.ToExpr

inductive RelOp | lt | le | eq | ne | ge | gt
  deriving DecidableEq, Repr, Lean.ToExpr

inductive BoolExpr
  | rel  : RelOp → PredArith → PredArith → BoolExpr
  | and  : BoolExpr → BoolExpr → BoolExpr
  | or   : BoolExpr → BoolExpr → BoolExpr
  | not  : BoolExpr → BoolExpr
  | ieq  : PredArith → PredArith → BoolExpr
  deriving DecidableEq, Repr, Lean.ToExpr

/-- Pointwise (elementwise) nonlinearities: they carry no mask and no axis, because they act on
    each entry independently. -/
inductive PointwiseFn | relu | sigmoid | tanh | gelu | leakyrelu
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- Axis-reducing nonlinearities (softmax/normalize act along ONE designated axis of an
    arbitrary-rank tensor — "axiswise", not intrinsically a matrix row; `perRow` is the
    implementation view, not the semantics). -/
inductive AxiswiseFn | softmax | normalize | l2normalize
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- A step's nonlinearity. `pointwise` fns carry no mask (by type — a new one *cannot* forget
    mask handling); `axiswise` fns carry the reduction mask once.
    `identity` stays FIRST so the derived `Inhabited` default remains `.identity`. -/
inductive Nonlin
  | identity
  | pointwise : PointwiseFn → Nonlin
  | axiswise  : AxiswiseFn → Option BoolExpr → Nonlin
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- The `BrOp` label a pointwise nonlinearity lowers to. `BrOp` stays flat (its indices are a
    wire format — see `brOpIdx`); only the mapping from the `Nonlin` side is structured. -/
def PointwiseFn.toBrOp : PointwiseFn → BrOp
  | .relu => .relu | .sigmoid => .sigmoid | .tanh => .tanh | .gelu => .gelu
  | .leakyrelu => .leakyrelu

/-- The `BrOp` label an axiswise nonlinearity lowers to (the mask is not part of the op label). -/
def AxiswiseFn.toBrOp : AxiswiseFn → BrOp
  | .softmax => .softmax | .normalize => .normalize | .l2normalize => .l2normalize

-- Unary transcendental functions applicable inline to a single factor's read (`log(P[i])`).
-- `recip` has no keyword form of its own — it's produced only by the infix `/` sugar.
inductive UnaryOp | log | exp | sin | cos | sqrt | recip
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

inductive Factor
  | read    : String → List IdxExpr → Factor
  | iverson : BoolExpr → Factor
  | unaryFn : UnaryOp → String → List IdxExpr → Factor
  deriving DecidableEq, Repr, Lean.ToExpr

structure ProdTerm where factors : List Factor
  deriving DecidableEq, Repr, Lean.ToExpr
structure SumExpr  where terms   : List ProdTerm
  deriving DecidableEq, Repr, Lean.ToExpr
structure RHSExpr  where
  body   : SumExpr
  nonlin : Nonlin
  agg    : AggOp := .sum   -- contraction operation (sum = standard; max = tropical)
  deriving DecidableEq, Repr, Lean.ToExpr

inductive LHSSlot
  | free     : AxisSpec → LHSSlot
  | freeNorm : AxisSpec → LHSSlot   -- a free output axis marked (`m.`) as the softmax/normalize reduction axis
  | iterAt   : AxisSpec → Int → LHSSlot
  | iterNext : AxisSpec → LHSSlot
  | affine   : IdxExpr → LHSSlot
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Stmt
  | assign  : String → List LHSSlot → RHSExpr → Stmt
  | scatter : String → List LHSSlot → RHSExpr → Stmt
  deriving DecidableEq, Repr, Lean.ToExpr

structure TLProgram where
  decls : List Decl
  stmts : List Stmt
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/- ── AST accessors (shared by the DSL pipeline and Eval layers) ── -/

/-- The declaration's tensor name. (`axis` decls name an AXIS, not a tensor; `resolveDecls`
    skips them when building the tensor-keyed `DeclEnv`.) -/
def Decl.name : Decl → String
  | .tensor n _ => n | .typedTensor _ n _ => n
  | .predicate n _ => n | .linear n _ _ => n | .typedLinear _ n _ _ => n | .axis ax _ => ax.name
  | .iter ax _  => ax.name

/-- Declaration environment built by resolveDecls (`String` has BEq+Hashable). -/
abbrev DeclEnv := Std.HashMap String Decl

/-- The surface word for an element type, as written in `tensor <ty> A(…)` — the payload of
    `CompileError.unsupportedElementType`. -/
def TensorElementType.spelling : TensorElementType → String
  | .f32 => "f32" | .f64 => "f64" | .complex64 => "complex64" | .complex128 => "complex128"

/-- Whether the element type is a complex scalar DOMAIN rather than a real precision. Exhaustive:
    a new element type must decide here. -/
def TensorElementType.isComplex : TensorElementType → Bool
  | .f32 | .f64 => false
  | .complex64 | .complex128 => true

/-- The element type a declaration names explicitly, if any. Exhaustive, no wildcard. -/
def Decl.elementType? : Decl → Option TensorElementType
  | .typedTensor ty _ _ | .typedLinear ty _ _ _ => some ty
  | .tensor .. | .linear .. | .predicate .. | .axis .. | .iter .. => none

/-- Reject every complex-typed declaration — USED OR NOT — naming the first in `decls` order.

    Complex is a different scalar domain, not another real precision (`papers/f32_evalplan.md`
    §1.1–§1.3): the categorical branch erases the element type, which is sound only for `f32`/`f64`,
    so a complex declaration reaching lowering would silently compile as if real. Nothing in the
    compiler or either evaluator gives a complex tensor a meaning, so even an unused one is refused
    rather than allowed to "constrain nothing" the way an unused `tensor f32` does.

    Called first by `buildDeclEnv`, which every declaration-reading entry already runs (the source
    pipeline's `resolveDecls`, `validateScheduled` — hence `evalScheduled` and `prepareEvalPlan` —
    the direct evaluator guard `rejectUnsupportedStorage`, and the declaration-aware signature
    constructors). The entries that read declarations WITHOUT building an environment call it
    directly: `physicalizeForRoute` (public `route`) and `Eval.evalScatter`; `capabilityPreflight`'s
    `checkDecl` rejects the same declarations in its own error family. The full case × entry table
    is `test/DSL/ComplexElementTypeTest.lean`. -/
def rejectComplexDecls (decls : List Decl) : Except CompileError Unit :=
  decls.forM fun d => match d.elementType? with
    | some ty => if ty.isComplex then throw (.unsupportedElementType d.name ty.spelling) else pure ()
    | none    => pure ()

/-- The one tensor-declaration classification rule, shared by `resolveDecls` (source pipeline),
    `Eval.Plan.prepareEvalPlan` (checked backend, over a possibly hand-built `ScheduledProgram`'s
    own `decls`), and the direct legacy-evaluator entries (`Eval/Contract.lean`'s
    `rejectUnsupportedStorage`).

    `.axis`/`.iter` name an axis, not a tensor, and stay out of the env; `.tensor`,
    `.typedTensor`, `.linear`, `.typedLinear`, and `.predicate` are tensor-bearing and land in it. A second
    tensor-bearing declaration of an already-declared name is REJECTED rather than silently
    overwriting the first: last-wins insertion left a `DeclEnv` lookup (which saw the LAST
    declaration) and a linear `decls` scan (`Eval.combineFor`, which sees the FIRST) able to
    disagree about one name's kind — precisely the disagreement Boolean/real algebra selection
    cannot tolerate.

    Lives HERE, in the AST leaf: `Ast.lean` is the lowest module every caller — source pipeline,
    checked backend, and reference evaluator — already reaches. (It used to sit in
    `Pipeline/Structural.lean`; it moved out to avoid a `ScheduledValidation → Structural →
    Eval.Contract` import cycle that existed while `Structural` imported `Eval.Contract`, an import
    since removed.)

    It also rejects every COMPLEX-typed declaration first (`rejectComplexDecls`, below), so no
    `DeclEnv` it returns ever holds one — the precondition under which the complex arms of
    `storageConstraintOfDecl` and `Eval.Plan.dtypeOfDecl` are unreachable. -/
def buildDeclEnv (decls : List Decl) : Except CompileError DeclEnv := do
  rejectComplexDecls decls
  decls.foldlM (fun (m : DeclEnv) d => match d with
    | .axis _ _ => pure m
    | .iter _ _ => pure m
    | .tensor .. | .typedTensor .. | .predicate .. | .linear .. | .typedLinear .. =>
        if m.contains d.name then throw (CompileError.duplicateTensorDecl d.name)
        else pure (m.insert d.name d))
    ({} : DeclEnv)

/-- The concrete floating-point storage a declaration commits its tensor to. Deliberately NOT
    `Eval.Plan.ScalarDType`: that vocabulary lives in the plan layer (which the AST must not
    depend on) and also carries `bool`, which is a semantic ALGEBRA tag over whichever storage its
    schedule uses (binary64 or binary32) rather than a precision. -/
inductive StorageKind
  | float32
  | float64
  deriving DecidableEq, BEq, Repr

/-- The storage constraint one declaration places on a schedule, or `none` if it places none.

    * an explicit `.typedTensor`/`.typedLinear` commits to the storage its element type names:
      `.f32` to `.float32`, and `.f64` (the explicit binary64 spelling) to `.float64`;
    * `.tensor` and `.linear` are the default (binary32) spellings and commit to `.float32`;
    * `.predicate` is PRECISION-NEUTRAL — a Boolean tensor is `{0,1}` data whose algebra, not its
      precision, is what the declaration names, so it constrains nothing and inherits whatever
      precision the rest of the schedule establishes;
    * `.axis`/`.iter` name an axis, not a tensor, and constrain nothing.
    * a COMPLEX element type has no `StorageKind` at all, and its arms are reachable only through
      an env that did not come from `buildDeclEnv` (which rejects any complex declaration,
      `rejectComplexDecls`, before an env exists; this function's only production caller is
      `storageConstraintOfName?` over such an env). The arm answers `none` only because the type
      demands a value; it must never be a real `StorageKind` (complex is a different scalar domain,
      not a precision), and `none` is NOT a meaningful "precision-neutral" answer here the way it is
      for `.predicate`.

    The per-NAME rule (which must also answer for an UNDECLARED name) is
    `storageConstraintOfName?` below. -/
def storageConstraintOfDecl : Decl → Option StorageKind
  | .typedTensor .f32 _ _ => some .float32
  | .typedTensor .f64 _ _ => some .float64
  | .typedLinear .f32 _ _ _ => some .float32
  | .typedLinear .f64 _ _ _ => some .float64
  | .typedTensor .complex64 _ _ | .typedTensor .complex128 _ _
  | .typedLinear .complex64 _ _ _ | .typedLinear .complex128 _ _ _ => none   -- UNREACHABLE (above)
  | .tensor _ _           => some .float32
  | .linear _ _ _         => some .float32
  | .predicate _ _        => none
  | .axis _ _             => none
  | .iter _ _             => none

/-- The storage constraint a USED tensor name places on a schedule, under a declaration
    environment. An UNDECLARED name is a real f32 tensor — the same default `dtypeOfDecl`
    (`Eval/Plan/Signature.lean`) applies to `none` — so it constrains storage to `.float32`; a
    declared name defers to `storageConstraintOfDecl`. -/
def storageConstraintOfName? (env : DeclEnv) (nm : String) : Option StorageKind :=
  match env[nm]? with
  | some d => storageConstraintOfDecl d
  | none   => some .float32

/-- The tensor name a stmt writes to (its LHS). -/
def Stmt.lhsName : Stmt → String
  | .assign n _ _ => n | .scatter n _ _ => n

/-- The LHS slots of a statement. -/
def Stmt.slots : Stmt → List LHSSlot
  | .assign _ ls _ => ls | .scatter _ ls _ => ls

/-- The nonlinearity wrapping a stmt's step. Used by `finalizeScans` to detect ScanAffine (Prop 8.7):
    a scan whose every recurrence stmt is `identity`-nonlin carries no nonlinearity and is thus
    associative/parallel-prefix-able. This MUST be checked here, at the unsplit `RHSExpr.nonlin` —
    the nonlinearity is only ever split into a separate step privately at the `route` boundary
    (`Pipeline/RouteFragments.lean`), which `finalizeScans` runs strictly before. -/
def Stmt.nonlinOf : Stmt → Nonlin
  | .assign _ _ r => r.nonlin
  | .scatter _ _ r => r.nonlin

/-- One iteration slot of a stmt: its axis, whether it advances a recurrence (`iterNext`),
    and its slot position. Replaces the old anonymous `UID × AxisSpec × Bool × Nat` tuple
    (the UID component was redundant — it is `axis.uid`). -/
structure IterSlot where
  axis    : AxisSpec
  isRecur : Bool
  pos     : Nat
  deriving DecidableEq, Repr

/-- All iteration slots of a stmt: one entry per `iterAt`/`iterNext` slot.
    A 1-D scan yields a single-element list; multi-axis scans yield one entry per advancing slot. -/
def Stmt.iterInfo (s : Stmt) : List IterSlot :=
  s.slots.zipIdx.filterMap (fun (sl, i) => match sl with
    | .iterAt a _ => some { axis := a, isRecur := false, pos := i }
    | .iterNext a => some { axis := a, isRecur := true,  pos := i }
    | .free _ | .freeNorm _ | .affine _ => none)

/-- The retained placement axis of an LHS slot, if any: the named axis of a
    `free`/`freeNorm`/`iterAt`/`iterNext` slot; `none` for an `affine` (scatter) slot.
    The one classifier the UID/AxisSpec projections below derive from. -/
def LHSSlot.axisSpec? : LHSSlot → Option AxisSpec
  | .free a     => some a
  | .freeNorm a => some a
  | .iterAt a _ => some a
  | .iterNext a => some a
  | .affine _   => none

/-- The UID of a slot's retained placement axis (`none` for `affine`). -/
def LHSSlot.axisUID? (sl : LHSSlot) : Option UID := (sl.axisSpec?).map (·.uid)

/-- The UID of a `free` or `freeNorm` slot — the axes that place an output coordinate directly
    (as opposed to `iterAt`/`iterNext`, which place a *scan* coordinate, or `affine`, which is
    itself the scatter trigger). `.free` and `.freeNorm` are both "free placement" axes per
    `.freeNorm`'s own doc comment above — differing only by the reduction marker, not by where
    they place the output — so a repeated UID across either is the same diagonal LHS (`Y[i,i]`
    and `Y[i, i.]` name the same mathematical shape). Intentionally selective: a repeated
    `freeUID?` across a stmt's slots is how a diagonal LHS is detected and routed to `scatter`.
    NOT `axisUID?` (which also counts `iterAt`/`iterNext`, whose repeats mean something else —
    see the third class-6 door (now closed), `RouteFragments.lean`'s header).

    ⚠️ Fixed 2026-08-27 (found in whole-branch review, the "fourth class-6 door"): this used to
    match only `.free`, so `[.free a, .freeNorm a]` (the same axis) counted as ONE free UID and
    slipped past `slotsBecomeScatter`'s duplicate check. See `RouteFragments.lean`'s header for the
    full account and `ScatterNonlinRejectTest.lean`'s `RSN5` / `RouteWeaveTest.lean`'s fixture 15
    for the regression. -/
def LHSSlot.freeUID? : LHSSlot → Option UID
  | .free a     => some a.uid
  | .freeNorm a => some a.uid
  | .iterAt .. | .iterNext _ | .affine _ => none

/-- The UID of the slot marked (`m.`) as the softmax/normalize reduction axis
    (`freeNorm`), if any. Intentionally selective: this is how the reduction axis
    is identified for a stmt. NOT `axisUID?`. -/
def LHSSlot.normUID? : LHSSlot → Option UID
  | .freeNorm a => some a.uid
  | .free _ | .iterAt .. | .iterNext _ | .affine _ => none

/-- The index expression an LHS slot maps to (for `evalIdx`): the affine output coordinate. -/
def LHSSlot.outIdx : LHSSlot → IdxExpr
  | .affine e   => e
  | .free a     => .axis a
  | .freeNorm a => .axis a
  | .iterAt _ n => .const n
  | .iterNext a => .shift a 1

/-- How one LHS slot places its coordinate: the ONE source-level classification every slot question
    is a projection of (`LHSSlot.view`). `row` carries the NET coefficients (`normalizeCoeffs`:
    duplicates folded, zeros dropped, ascending UID), so `2 * j` names `j` once and `j - j` names
    nothing; `const` is the literal constant slot `.affine (.const n)`, kept apart from a `row`
    that merely has no source axis (`0 * j + 2`). -/
inductive LHSSlotView
  | free (axis : UID) (norm : Bool)
  | iterAt (axis : UID) (pin : Int)
  | iterNext (axis : UID)
  | row (bias : Int) (coeffs : List (Int × UID))
  | const (n : Int)
  deriving DecidableEq, Repr

def LHSSlot.view : LHSSlot → LHSSlotView
  | .free a     => .free a.uid false
  | .freeNorm a => .free a.uid true
  | .iterAt a n => .iterAt a.uid n
  | .iterNext a => .iterNext a.uid
  | .affine (.const n) => .const n
  | .affine e =>
      let (bias, cf) := idxAffineForm e
      .row bias (normalizeCoeffs cf)

/-- The axes a slot places in the OUTPUT (the iteration slots aside): a `free` / `freeNorm` slot its
    axis, an `.affine` slot the axes with a nonzero net coefficient. Ascending UID within a slot. -/
def LHSSlotView.placedUids : LHSSlotView → List UID
  | .free u _ => [u]
  | .row _ cf => cf.map (·.2)
  | .iterAt .. | .iterNext _ | .const _ => []

/-- The axes one slot places in the output, as `LHSSlotView.placedUids`. -/
def LHSSlot.placedUids (sl : LHSSlot) : List UID := sl.view.placedUids

/-- An `.affine` slot (the constant slot included) that names no source axis: every net coefficient
    is zero. The reference and the checked plan both refuse such a row in a scan
    (`scanWriteRowNotAdmitted`). -/
def LHSSlotView.sourceFree : LHSSlotView → Bool
  | .row _ [] | .const _ => true
  | .free .. | .iterAt .. | .iterNext _ | .row _ (_ :: _) => false

def LHSSlot.affineWithoutSource (sl : LHSSlot) : Bool := sl.view.sourceFree

/-- The literal constant slot `[=n]` (`.affine (.const n)`). -/
def LHSSlotView.isConst : LHSSlotView → Bool
  | .const _ => true
  | .free .. | .iterAt .. | .iterNext _ | .row .. => false

/-- A slot advancing an iteration axis (`iterNext`). -/
def LHSSlot.isIterNext (sl : LHSSlot) : Bool :=
  match sl.view with
  | .iterNext _ => true
  | .free .. | .iterAt .. | .row .. | .const _ => false

/-- A scan slot (`iterAt`/`iterNext`): it names an iteration axis, not an output axis. -/
def LHSSlot.isScanSlot (sl : LHSSlot) : Bool :=
  match sl.view with
  | .iterAt .. | .iterNext _ => true
  | .free .. | .row .. | .const _ => false

/-- Does this LHS carry a scan iteration slot? -/
def slotsCarryIterSlot (slots : List LHSSlot) : Bool := slots.any LHSSlot.isScanSlot

/-- The axes an LHS places in its output, slot by slot (a repeat is a diagonal placement). -/
def slotsPlacedUids (slots : List LHSSlot) : List UID := slots.flatMap LHSSlot.placedUids

/-- A row that places one axis in two slots (`Z[j, j, t +1]`, `Z[2 * j, j, t +1]`): a diagonal
    placement. The iteration slots are not placements. -/
def slotsRepeatAxis (slots : List LHSSlot) : Bool :=
  let us := slotsPlacedUids slots
  us.eraseDups.length != us.length

/-- Axis indices that index the output of a stmt (its free/scan slots). An `.affine` slot is a
    scatter output; `lowerArith` (`Pipeline/Structural.lean`) reclassifies every
    `slotsBecomeScatter` `.assign` into `Stmt.scatter` before Phase 6 runs, so no `.assign`
    carrying an `.affine` slot can reach `splitStmt` at all — unreachable from `splitStmt`
    post-`lowerArith`; kept total for exhaustiveness.

    Lives here (not in `Pipeline/Lowering.lean`, where it used to) so that both
    `test/DSL/Pipeline/SplitRegression.lean`'s `splitStmt` and `Pipeline/RouteFragments.lean`'s
    `physicalizeOne` build the nonlinear consumer's read coordinates from ONE definition —
    `RouteFragments` imports only `Pipeline/Types`, so it cannot reach `Lowering`. -/
def LHSSlot.toReadIdx : LHSSlot → Option IdxExpr
  | .free a     => some (.axis a)
  | .freeNorm a => some (.axis a)
  | .iterAt a _ => some (.axis a)
  | .iterNext a => some (.axis a)
  | .affine _   => none      -- scatter outputs: skipped (see doc above)

/-- Degrade the axiswise marker for the LINEAR/private PRODUCER half of a nonlinear split.

    `.freeNorm a` names the axis the *consumer* reduces over. It has no meaning on an
    `.identity`-nonlin statement (the producer contracts, it does not reduce over the marked
    axis), and `resolveNonlinAxis` (`Eval/Plan/Compile.lean`) treats a `.freeNorm` marker on an
    `.identity` statement as user error (`NonlinCompileError.unmarkedReductionAxis`). So the
    producer's own slots must carry a plain `.free`; the consumer keeps the original marker.

    Lives here (like `LHSSlot.toReadIdx`) because it has exactly TWO call sites:
    `test/DSL/Pipeline/SplitRegression.lean`'s `splitStmt` (the regression-only split pipeline) and
    `Pipeline/RouteFragments.lean`'s `physicalizeOne` (the production route boundary).
    `RouteFragments` imports only `Pipeline/Types` and cannot see `Lowering` (`Lowering` imports
    `RouteFragments`, not the reverse), so `Ast` is the lowest module both can reach — even though,
    since the logical-schedule flip, `Lowering` could in principle reach a definition placed in
    `RouteFragments` instead.

    ⚠️ **Route equality cannot detect drift between those two call sites**: `.free a` and
    `.freeNorm a` produce the SAME `slotWeave` axes, so a copy of this degrade that diverges on
    one side only would still route identically and ship green. The cross-call-site guard is
    `test/DSL/Pipeline/LoweringTest.lean`'s PRODUCERSLOTS fixture, which runs `splitStmt` and
    `physicalizeOne` on the same statement and compares their producers' slot lists directly. -/
def producerSlots (slots : List LHSSlot) : List LHSSlot :=
  slots.map fun
    | .freeNorm a => .free a
    | slot => slot

/-- Will this LHS be lowered to a `scatter` (publishing its full slot-count rank)? True for an affine
    LHS (`Out[2*i,2*j]`) or a diagonal LHS with a repeated free axis (`Y[i,i]`).

    Lives here (like `LHSSlot.toReadIdx` and `producerSlots`, and for the same import-graph reason)
    because it has THREE call sites in two layers that cannot see each other:
    `Pipeline/Structural.lean`'s read-rank guard (`stmtLhsRank`) and `lowerArith` — which must agree
    on the published rank — and `Pipeline/RouteFragments.lean`'s `fragmentClass`/`physicalizeOne`,
    which reject a nonlinear scatter-shaped `.assign` at the route boundary (§2.4 class 6). It used
    to live in `Structural.lean`; `RouteFragments` imports only `Pipeline/Types`, so `Ast` is the
    lowest module all three call sites reach. -/
def slotsBecomeScatter (slots : List LHSSlot) : Bool :=
  slots.any (fun sl => match sl with | .affine _ => true | _ => false)
  || (let us := slots.filterMap (·.freeUID?)
      us.length ≠ us.eraseDups.length)

/-- Can the multi-writer collector (`checkWriterGroup`) and the boxed-single-writer rule
    (`boxedSingleGroups`) take this slot? Slice B (B-D1): every slot whose extent `LHSSlot.outExtent`
    can state, i.e. a free axis, a single-axis affine form, a multi-axis affine form, and the lowered
    constant (`n + 1·u` over a synthetic size-1 axis, an ordinary single-axis form here: nothing reads
    the axis' NAME). Refused, by constructor: a raw `.affine (.const _)` (only a hand-built schedule
    that skipped `lowerArith` carries one) and the scan slots. Replaces the slice A name test. -/
def LHSSlot.collectable : LHSSlot → Bool
  | .free _ | .freeNorm _ => true
  | .affine (.const _) => false
  | .affine _ => true
  | .iterAt .. | .iterNext _ => false

/-- The corner extremes `(min, max)` of the affine image `c0 + Σ c_k·x_k` over the box
    `x_k ∈ [0, n_k)`, given as `(c_k, n_k)` pairs: an affine image attains both at box corners, so
    `min = c0 + Σ min 0 (c_k·(n_k-1))` and `max = c0 + Σ max 0 (c_k·(n_k-1))`. A zero coefficient
    contributes nothing. Meaningful only for a NON-EMPTY box (`n_k = 0` would make `n_k-1` a spurious
    `-1`); callers test emptiness first.

    The ONE corner formula: `LHSSlot.outExtent`'s multi-axis arm (its reach is `max + 1`) and the
    checked plan's `scatterImageBounds` (the B6 range rule) both call it, so the extent a program is
    given and the range it is checked against cannot disagree. Lives here because `DSL/Ast` is
    upstream of `Eval/Plan`. -/
def affineImageBounds (c0 : Int) (terms : List (Int × Nat)) : Int × Int :=
  terms.foldl
    (fun (lo, hi) (c, n) =>
      let span := c * ((n : Int) - 1)
      (lo + min 0 span, hi + max 0 span))
    (c0, c0)

/-- Output extent of one scatter LHS slot under a sizing lookup `sz`.
    The single home of the scatter-extent convention. A positive one-axis affine placement uses the
    stride-aligned boundary; a placement naming two or more distinct nonzero-coefficient axes uses
    its exact reach `max image + 1` (clamped at 0, via `affineImageBounds`) when every
    nonzero-coefficient axis is non-empty (a zero-coefficient axis never matters, empty or not);
    every other affine form keeps the legacy linear boundary. `none` if any syntactically mentioned
    source axis is unsized. -/
def LHSSlot.outExtent (sl : LHSSlot) (sz : UID → Option Nat) : Option Nat :=
  let affineExtent (c0 : Int) (cf : List (Int × UID)) : Option Nat :=
    if cf.all (fun (_, u) => (sz u).isSome) then
      let legacy := (cf.foldl
        (fun acc (c, u) => acc + c * Int.ofNat ((sz u).getD 0)) c0).toNat
      let nonzero := normalizeCoeffs cf
      match nonzero with
      | [(c, u)] =>
          let n := (sz u).getD 0
          if c > 0 && c0 >= 0 && n > 0 then
            some (c * Int.ofNat n + (c0 / c) * c).toNat
          else
            some legacy
      | _ :: _ :: _ =>
          -- Emptiness is tested over the NONZERO terms only: a zero-coefficient axis does not shape
          -- the image, and the checked path hands this rule a dense row over every source axis
          -- (`scatterDestExtent`), so an unrelated empty axis must not change the answer.
          let terms := nonzero.map (fun (c, u) => (c, (sz u).getD 0))
          if terms.any (fun (_, n) => n == 0) then
            some legacy
          else
            some ((affineImageBounds c0 terms).2 + 1).toNat
      | _ => some legacy
    else
      none
  match sl.outIdx with
  | .const n => some (n + 1).toNat
  | e =>
      let (c0, cf) := idxAffineForm e
      affineExtent c0 cf

/-- Classify a `Factor` as a tensor read: `read`/`unaryFn` keep (name, index-exprs);
    `iverson` (a mask/predicate) reads no tensor. The ONE place a new `Factor` constructor
    gets classified as a read — every read collector below is a projection of this. -/
def Factor.read? : Factor → Option (String × List IdxExpr)
  | .read nm es       => some (nm, es)
  | .unaryFn _ nm es  => some (nm, es)
  | .iverson _        => none

/-- The read factors (tensor name + read index exprs) of an RHS, in traversal order,
    with duplicates preserved (callers dedup if they need to). -/
def RHSExpr.readFactors (r : RHSExpr) : List (String × List IdxExpr) :=
  r.body.terms.flatMap (fun t => t.factors.filterMap Factor.read?)

/-- The read factors of a stmt, in order. -/
def Stmt.readFactors : Stmt → List (String × List IdxExpr)
  | .assign _ _ r | .scatter _ _ r => r.readFactors

/-- The tensor names a stmt reads (from `.read`/`.unaryFn` factors; iverson reads nothing). -/
def Stmt.readNames (s : Stmt) : List String := s.readFactors.map (·.1)

/-- The tensor sort a declaration alone gives a name: `bool` for a `predicate`, else `real` (an
    undeclared or never-written name is a real input). -/
def DeclEnv.declAlgebra (env : DeclEnv) (nm : String) : SortAlgebra :=
  match env[nm]? with
  | some (.predicate _ _) => .bool
  | none | some (.tensor ..) | some (.typedTensor ..) | some (.linear ..)
  | some (.typedLinear ..) | some (.axis ..) | some (.iter ..) => .real

/-- Statement sort `S(stmt)`: `bool` if the destination is declared `predicate`; else the sort
    of the statement's own `agg` annotation. -/
def Stmt.algebra (env : DeclEnv) : Stmt → SortAlgebra
  | .assign nm _ r | .scatter nm _ r =>
      SortAlgebra.select (env.declAlgebra nm).isPredicate r.agg

/-- The axis UIDs one LHS slot names. -/
def LHSSlot.axisUids : LHSSlot → List UID
  | .free a | .freeNorm a | .iterNext a => [a.uid]
  | .iterAt a _ => [a.uid]
  | .affine e => (idxAffineForm e).2.map (·.2)

/-- Sort-neutral writer (S3b design A4): one term, one `read`/`unaryFn` factor, and no contracted
    axis (every read axis is on the LHS) and no LHS slot over two axes (`Out[i+j]` writes one cell
    from many `(i, j)`, so those writes combine), with an identity nonlinearity (a statement
    carrying a nonlinearity is never neutral: it must keep its own sort so `tropicalNonlin` sees
    it). The empty sum (no term at all: the `∅` marker, `H[j, 0] := ∅`) is neutral too: it is the `0_K` of
    whatever sort its state ends up with, so it must not vote for the default `sum`. With nothing to
    combine, such a statement has no aggregation sort of its own; a scan state's neutral
    base adopts the annotation of the state's other statements. -/
def Stmt.isSortNeutral : Stmt → Bool
  | .assign _ ls r | .scatter _ ls r =>
      r.nonlin == .identity &&
      match r.body.terms with
      | [] => true
      | [t] =>
          match t.factors with
          | [f] =>
              match f.read? with
              | some (_, es) =>
                  let lhs := ls.flatMap LHSSlot.axisUids
                  ls.all (fun l => l.axisUids.eraseDups.length ≤ 1) &&
                  es.all (fun e => (idxAffineForm e).2.all (fun p => lhs.contains p.2))
              | none => false
          | _ => false
      | _ => false

/-- A statement's own sort, or `none` for a sort-neutral writer (`Stmt.isSortNeutral`: nothing to
    combine, so no annotation of its own). A `predicate` destination is `bool` whatever the shape. -/
def Stmt.ownAlgebra? (env : DeclEnv) (s : Stmt) : Option SortAlgebra :=
  match env[s.lhsName]? with
  | some (.predicate _ _) => some .bool
  | none | some (.tensor ..) | some (.typedTensor ..) | some (.linear ..)
  | some (.typedLinear ..) | some (.axis ..) | some (.iter ..) =>
      if s.isSortNeutral then none else some (s.algebra env)

/-- The writer-vote rule (S3b-ii design section 4), the one list both the scan-state consumer
    (`scanStateSorts`) and the top-level writer group consume. Every NON-neutral writer votes its own
    sort (`Stmt.ownAlgebra?`; a `predicate` destination votes `bool`). Sort-neutral writers abstain
    while any such voter exists; if there is none, the neutral writers vote by their non-`sum`
    annotations (`sum` abstains: a neutral writer has nothing to combine, so `sum` is the absence
    of a tropical choice). No votes at all is an empty list (`real`). -/
def writerVotes (env : DeclEnv) (ws : List Stmt) : List SortAlgebra :=
  match ws.filterMap (Stmt.ownAlgebra? env) with
  | [] => (ws.map (Stmt.algebra env)).filter (· != AggOp.sum.algebra)
  | own => own

/-- The sort `writerVotes` agrees on: `none` is a CONFLICT (two votes differ), `some .real` when
    nobody votes. The caller raises its own error (`scanStateAlgebraMismatch` for a scan state). -/
def writerSort? (env : DeclEnv) (ws : List Stmt) : Option SortAlgebra :=
  match writerVotes env ws with
  | [] => some .real
  | a :: rest => if rest.any (fun b => b != a) then none else some a

/-- The votes of the statements of a scan that write `nm` (its base and recurrence statements, in
    order): `writerVotes`. The one list `scheduleAlgebras` checks for agreement and
    `scanStateAlgebra` reads the state's sort from. -/
def scanStateSorts (env : DeclEnv) (ss : List Stmt) (nm : String) : List SortAlgebra :=
  writerVotes env (ss.filter (fun s => s.lhsName == nm))

/-- The sort of the scan state (or scratch name) `nm`: the sort its voters agree on (`writerVotes`:
    non-neutral writers, else the non-`sum` annotations of an all-neutral state), `real` if nobody
    votes. Agreement itself is `scheduleAlgebras`' job (`scanStateAlgebraMismatch`); on a
    disagreeing scan this is the first vote. -/
def scanStateAlgebra (env : DeclEnv) (ss : List Stmt) (nm : String) : SortAlgebra :=
  (scanStateSorts env ss nm).headD .real

/-- Replace a statement's aggregation annotation. -/
def Stmt.withAgg (a : AggOp) : Stmt → Stmt
  | .assign nm sl r => .assign nm sl { r with agg := a }
  | .scatter nm sl r => .scatter nm sl { r with agg := a }

/-- A scan's statements with every sort-neutral writer evaluated in its destination's sort: its
    annotation becomes the one `scanStateAlgebra` selects (S3b design §3, decision 3). A neutral
    statement has nothing to combine, so the annotation only matters through the sort it picks for
    an out-of-bounds pad and for the bool -> tropical read cast; both backends take that from the
    annotation, so rewriting it is the single point where "a neutral base adopts its state's
    sort" is realised. Returns `(base, recur)`. -/
def scanStateStmts (env : DeclEnv) (base recur : List Stmt) : List Stmt × List Stmt :=
  let ss := base ++ recur
  let adopt (s : Stmt) : Stmt :=
    if s.isSortNeutral then s.withAgg (scanStateAlgebra env ss s.lhsName).stateAgg else s
  (base.map adopt, recur.map adopt)

end LeanNCD
