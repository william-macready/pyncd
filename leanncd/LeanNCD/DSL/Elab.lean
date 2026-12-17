import LeanNCD.DSL.Ast
import LeanNCD.DSL.Syntax
import Mathlib.Data.List.Monad   -- `Monad List`: the `List (TSyntax _)` → `List Syntax` coercion goes through it

/-!
# Tensor-logic DSL elaborators — lower layers 1–2.5 (Milestone E1, Task E1.3)

Value-returning `Syntax → MetaM <value>` elaborators that construct AST values
directly (NOT `Expr`-building). This is possible because `SizeExpr` and the AST
inductives are all computable + `DecidableEq` + `Repr`.

Layers covered: `tl_size`, `tl_axis_kind`, `tl_axis_spec`, `tl_decl`,
`tl_idx_expr` (general integer-affine), `tl_pred_term`.
-/

namespace LeanNCD
open Lean Elab Meta

/-- The user-facing name of an `ident` syntax node: its `Name` with macro scopes
    erased, as a `String`.  Every DSL name (tensor, axis, linear, index) goes
    through this. -/
private def identStr (x : Lean.Syntax) : String := x.getId.eraseMacroScopes.getString!

partial def elabTLSize : Syntax → MetaM SizeExpr
  | `(tl_size| $n:num)          => return .lit n.getNat
  | `(tl_size| $x:ident)        => return .var (identStr x)
  | `(tl_size| $a:tl_size * $b) => return .mul (← elabTLSize a) (← elabTLSize b)
  | `(tl_size| $a:tl_size / $n:num) => do
      if n.getNat == 0 then throwError "division by zero in size expression"
      return .div (← elabTLSize a) n.getNat
  | `(tl_size| $a:tl_size + $b) => return .add (← elabTLSize a) (← elabTLSize b)
  | `(tl_size| $a:tl_size - $b) => return .sub (← elabTLSize a) (← elabTLSize b)
  | `(tl_size| ($a:tl_size))    => elabTLSize a
  | _                           => throwUnsupportedSyntax

def elabTLAxisKind : Syntax → MetaM AxisKind
  | `(tl_axis_kind| ℝ)          => return .real
  | `(tl_axis_kind| ℕ)          => return .nat
  | _                           => throwUnsupportedSyntax

/-- The one element-type-word→`TensorElementType` map (the words are non-reserved symbols, not
    keywords). No wildcard default: an unmapped `tl_elem_type` production is an error, not a silent
    element type. Adding a precision is one `tl_elem_type` grammar line, one `TensorElementType`
    constructor, an arm here, AND arms in `TensorElementType.spelling`/`.isComplex`,
    `storageConstraintOfDecl` and `dtypeOfDecl` (the compiler enforces those last four). -/
def elabTLElemType : Syntax → MetaM TensorElementType
  | `(tl_elem_type| f32)        => return .f32
  | `(tl_elem_type| f64)        => return .f64
  | `(tl_elem_type| complex64)  => return .complex64
  | `(tl_elem_type| complex128) => return .complex128
  | _                           => throwUnsupportedSyntax

partial def elabTLAxisSpec : Syntax → MetaM AxisSpec
  | `(tl_axis_spec| $x:ident) =>
      return { name := identStr x, uid := 0, kind := .real }
  | _ => throwUnsupportedSyntax

private def elabTLNamedShape : Syntax → MetaM (String × List AxisSpec)
  | `(tl_named_shape| $x:ident ( $specs,* )) => do
      return (identStr x, ← specs.getElems.toList.mapM elabTLAxisSpec)
  | _ => throwUnsupportedSyntax

/-- One linear item as `(name, axes, bias)`, shared by the plain and the typed `linear` forms so
    only the constructor differs between them. -/
private def elabTLLinearItem : Syntax → MetaM (String × List AxisSpec × Bool)
  | `(tl_linear_item| $x:ident ( $specs,* )) => do
      return (identStr x, ← specs.getElems.toList.mapM elabTLAxisSpec, false)
  | `(tl_linear_item| $x:ident ( $specs,* ) bias) => do
      return (identStr x, ← specs.getElems.toList.mapM elabTLAxisSpec, true)
  | _ => throwUnsupportedSyntax

private def elabTLAxisDeclItem : Syntax → MetaM Decl
  | `(tl_axis_decl_item| $x:ident : $k:tl_axis_kind) => do
      return .axis { name := identStr x, uid := 0, kind := (← elabTLAxisKind k) } none
  | `(tl_axis_decl_item| $x:ident : $k:tl_axis_kind = $n:num) => do
      return .axis { name := identStr x, uid := 0, kind := (← elabTLAxisKind k) } (some n.getNat)
  | _ => throwUnsupportedSyntax

private def elabTLIterDeclItem : Syntax → MetaM Decl
  | `(tl_iter_decl_item| $x:ident = $n:num) =>
      return .iter { name := identStr x, uid := 0, kind := .nat } n.getNat
  | _ => throwUnsupportedSyntax

partial def elabTLDecl : Syntax → MetaM (List Decl)
  | `(tl_decl| tensor $items:tl_named_shape,*) => do
      let pairs ← items.getElems.toList.mapM elabTLNamedShape
      return pairs.map fun (nm, axes) => .tensor nm axes
  | `(tl_decl| tensor $ty:tl_elem_type $items:tl_named_shape,*) => do
      let elemTy ← elabTLElemType ty
      let pairs ← items.getElems.toList.mapM elabTLNamedShape
      return pairs.map fun (nm, axes) => .typedTensor elemTy nm axes
  | `(tl_decl| predicate $items:tl_named_shape,*) => do
      let pairs ← items.getElems.toList.mapM elabTLNamedShape
      return pairs.map fun (nm, axes) => .predicate nm axes
  | `(tl_decl| linear $items:tl_linear_item,*) => do
      let parts ← items.getElems.toList.mapM elabTLLinearItem
      return parts.map fun (nm, axes, hasBias) => .linear nm axes hasBias
  | `(tl_decl| linear $ty:tl_elem_type $items:tl_linear_item,*) => do
      let elemTy ← elabTLElemType ty
      let parts ← items.getElems.toList.mapM elabTLLinearItem
      return parts.map fun (nm, axes, hasBias) => .typedLinear elemTy nm axes hasBias
  | `(tl_decl| axis $items:tl_axis_decl_item,*) => do
      items.getElems.toList.mapM elabTLAxisDeclItem
  | `(tl_decl| iter $items:tl_iter_decl_item,*) => do
      items.getElems.toList.mapM elabTLIterDeclItem
  | _ => throwUnsupportedSyntax

/-- A placeholder `AxisSpec` for an index-expression axis reference.
    `uid` is assigned in Stage 2 (E2's `resolveDecls`); `kind` is resolved there too. -/
private def idxAxis (name : String) : AxisSpec :=
  { name := name, uid := 0, kind := .real }

/-- A placeholder `AxisSpec` for a scan-axis reference (`iterAt`/`iterNext`).
    Scan axes iterate over discrete integer indices, so their kind is `.nat`. -/
private def scanAxis (name : String) : AxisSpec :=
  { name := name, uid := 0, kind := .nat }

/-- An accumulated integer-affine read: a constant plus a list of `(coeff, axis)` terms. -/
private structure AffineAcc where
  const : Int := 0
  terms : List (Int × AxisSpec) := []

/-- Collect the (signed) terms of a `tl_idx_expr` into an `AffineAcc`.
    `sign` threads the surrounding `+`/`-` polarity (so `i - p` negates `p`). -/
partial def collectIdxTerms (sign : Int) (acc : AffineAcc) : Syntax → MetaM AffineAcc
  | `(tl_idx_expr| $n:num) =>
      return { acc with const := acc.const + sign * (n.getNat : Int) }
  | `(tl_idx_expr| $x:ident) =>
      return { acc with terms := acc.terms ++ [(sign, idxAxis (identStr x))] }
  | `(tl_idx_expr| $n:num * $x:ident) =>
      return { acc with terms := acc.terms ++ [(sign * (n.getNat : Int), idxAxis (identStr x))] }
  | `(tl_idx_expr| $a:tl_idx_expr + $b:tl_idx_expr) => do
      collectIdxTerms sign (← collectIdxTerms sign acc a) b
  | `(tl_idx_expr| $a:tl_idx_expr - $b:tl_idx_expr) => do
      collectIdxTerms (-sign) (← collectIdxTerms sign acc a) b
  | `(tl_idx_expr| ($a:tl_idx_expr)) => collectIdxTerms sign acc a
  | _ => throwUnsupportedSyntax

/-- Build an `IdxExpr` from a `tl_idx_expr`. Single-term shapes use the simple
    ctors (`.axis`/`.const`/`.scale`/`.shift`); general multi-term sums use `.affine`.
    Symbolic-coefficient strides (`ident * ident`) are not parsed and are out of scope. -/
partial def elabTLIdxExpr (stx : Syntax) : MetaM IdxExpr := do
  let acc ← collectIdxTerms 1 {} stx
  match acc.const, acc.terms with
  | c, []            => return .const c
  | 0, [(1, ax)]     => return .axis ax
  | 0, [(k, ax)]     => return .scale k ax
  | c, [(1, ax)]     => return .shift ax c
  | c, terms         => return .affine c terms

partial def elabTLPredTerm : Syntax → MetaM PredArith
  | `(tl_pred_term| $e:tl_idx_expr)    => return .embed (← elabTLIdxExpr e)
  | `(tl_pred_term| imul( $a , $b ))   => return .mul (← elabTLPredTerm a) (← elabTLPredTerm b)
  | `(tl_pred_term| | $a |)            => return .iabs (← elabTLPredTerm a)
  | `(tl_pred_term| ($a:tl_pred_term)) => elabTLPredTerm a
  | _ => throwUnsupportedSyntax

/-! ## Layers 3–4: predicates, nonlinearities, factors, products, sums, RHS (Task E1.4) -/

partial def elabTLBoolExpr : Syntax → MetaM BoolExpr
  | `(tl_bool_expr| $a:tl_pred_term < $b:tl_pred_term)  => return .rel .lt (← elabTLPredTerm a) (← elabTLPredTerm b)
  | `(tl_bool_expr| $a:tl_pred_term ≤ $b:tl_pred_term)  => return .rel .le (← elabTLPredTerm a) (← elabTLPredTerm b)
  | `(tl_bool_expr| $a:tl_pred_term = $b:tl_pred_term)  => return .rel .eq (← elabTLPredTerm a) (← elabTLPredTerm b)
  | `(tl_bool_expr| $a:tl_pred_term ≠ $b:tl_pred_term)  => return .rel .ne (← elabTLPredTerm a) (← elabTLPredTerm b)
  | `(tl_bool_expr| $a:tl_pred_term > $b:tl_pred_term)  => return .rel .gt (← elabTLPredTerm a) (← elabTLPredTerm b)
  | `(tl_bool_expr| $a:tl_pred_term ≥ $b:tl_pred_term)  => return .rel .ge (← elabTLPredTerm a) (← elabTLPredTerm b)
  | `(tl_bool_expr| $a:tl_bool_expr ∧ $b:tl_bool_expr)  => return .and (← elabTLBoolExpr a) (← elabTLBoolExpr b)
  | `(tl_bool_expr| $a:tl_bool_expr ∨ $b:tl_bool_expr)  => return .or (← elabTLBoolExpr a) (← elabTLBoolExpr b)
  | `(tl_bool_expr| ¬ $a:tl_bool_expr)                  => return .not (← elabTLBoolExpr a)
  | `(tl_bool_expr| ieq( $a , $b ))                     => return .ieq (← elabTLPredTerm a) (← elabTLPredTerm b)
  | `(tl_bool_expr| ($b:tl_bool_expr))                  => elabTLBoolExpr b
  | _ => throwUnsupportedSyntax

/-- Elaborate a `tl_nonlin`.  Two arms, one per closed keyword category: the pointwise family
    never carries a mask, the axiswise family optionally does.  There is deliberately no
    pointwise-with-mask arm — the grammar makes `relu(where …)` unrepresentable.
    No wildcard default inside either match: an unmapped keyword is an error, not a silent op. -/
partial def elabTLNonlin : Syntax → MetaM Nonlin
  | `(tl_nonlin| $kw:tl_pointwise_kw) => do
      let fn ← match kw with
        | `(tl_pointwise_kw| relu)      => pure PointwiseFn.relu
        | `(tl_pointwise_kw| sigmoid)   => pure PointwiseFn.sigmoid
        | `(tl_pointwise_kw| tanh)      => pure PointwiseFn.tanh
        | `(tl_pointwise_kw| gelu)      => pure PointwiseFn.gelu
        | `(tl_pointwise_kw| leakyrelu) => pure PointwiseFn.leakyrelu
        | _ => throwErrorAt kw "unknown pointwise nonlinearity"
      return .pointwise fn
  | `(tl_nonlin| $kw:tl_axiswise_kw $[( where $b )]?) => do
      let mask? ← b.mapM fun s => elabTLBoolExpr s
      let fn ← match kw with
        | `(tl_axiswise_kw| softmax)     => pure AxiswiseFn.softmax
        | `(tl_axiswise_kw| normalize)   => pure AxiswiseFn.normalize
        | `(tl_axiswise_kw| l2normalize) => pure AxiswiseFn.l2normalize
        | _ => throwErrorAt kw "unknown axiswise nonlinearity"
      return .axiswise fn mask?
  | _ => throwUnsupportedSyntax

partial def elabTLFactor : Syntax → MetaM Factor
  | `(tl_factor| $name:ident [ $idxs,* ]) =>
      return .read (identStr name) (← idxs.getElems.toList.mapM elabTLIdxExpr)
  | `(tl_factor| [ $b:tl_bool_expr ]) => return .iverson (← elabTLBoolExpr b)
  -- One arm for all unary transcendentals; the keyword→`UnaryOp` map is the match below.
  -- No wildcard default: an unmapped `tl_unary_kw` production is an error, not a silent op.
  | `(tl_factor| $kw:tl_unary_kw ( $nm:ident [ $idxs,* ] )) => do
      let op ← match kw with
        | `(tl_unary_kw| log)  => pure UnaryOp.log
        | `(tl_unary_kw| exp)  => pure UnaryOp.exp
        | `(tl_unary_kw| sin)  => pure UnaryOp.sin
        | `(tl_unary_kw| cos)  => pure UnaryOp.cos
        | `(tl_unary_kw| sqrt) => pure UnaryOp.sqrt
        | _ => throwErrorAt kw "unknown unary function"
      return .unaryFn op (identStr nm) (← idxs.getElems.toList.mapM elabTLIdxExpr)
  | _ => throwUnsupportedSyntax

/-- Collect the factor list of a `tl_prod_term`. The `·` rule is left-recursive
    and n-ary (`tl_prod_term · tl_factor`); flatten left-recursively into a list. -/
partial def prodFactors : Syntax → MetaM (List Factor)
  | `(tl_prod_term| $p:tl_prod_term · $f:tl_factor) => return (← prodFactors p) ++ [(← elabTLFactor f)]
  | `(tl_prod_term| $p:tl_prod_term / $nm:ident [ $idxs,* ]) =>
      return (← prodFactors p) ++ [.unaryFn .recip (identStr nm)
        (← idxs.getElems.toList.mapM elabTLIdxExpr)]
  | `(tl_prod_term| $f:tl_factor)                   => return [(← elabTLFactor f)]
  | _ => throwUnsupportedSyntax

partial def elabTLProdTerm (stx : Syntax) : MetaM ProdTerm :=
  return { factors := (← prodFactors stx) }

/-- Collect the product-term list of a `tl_sum_expr`. The `+` rule is left-recursive
    and n-ary (`tl_sum_expr + tl_prod_term`); flatten left-recursively into a list. -/
partial def sumTerms : Syntax → MetaM (List ProdTerm)
  | `(tl_sum_expr| $s:tl_sum_expr + $p:tl_prod_term) => return (← sumTerms s) ++ [(← elabTLProdTerm p)]
  | `(tl_sum_expr| $p:tl_prod_term)                  => return [(← elabTLProdTerm p)]
  | _ => throwUnsupportedSyntax

partial def elabTLSumExpr (stx : Syntax) : MetaM SumExpr :=
  return { terms := (← sumTerms stx) }

def elabTLAgg : Syntax → MetaM AggOp
  | `(tl_agg| maxreduce) => return .max
  | `(tl_agg| minreduce) => return .min
  | _ => throwUnsupportedSyntax

partial def elabTLRHS : Syntax → MetaM RHSExpr
  | `(tl_rhs| $nl:tl_nonlin ( $s:tl_sum_expr )) =>
      return { body := (← elabTLSumExpr s), nonlin := (← elabTLNonlin nl) }
  | `(tl_rhs| $ag:tl_agg ( $s:tl_sum_expr )) =>
      return { body := (← elabTLSumExpr s), nonlin := .identity, agg := (← elabTLAgg ag) }
  | `(tl_rhs| $s:tl_sum_expr) =>
      return { body := (← elabTLSumExpr s), nonlin := .identity }
  | `(tl_rhs| ∅) => return { body := { terms := [] }, nonlin := .identity }
  | _ => throwUnsupportedSyntax

/-! ## Layers 5–6: LHS slots, statements, whole program (Task E1.5) -/

/-- One term of a multi-axis slot: `x` is coefficient 1, `n*x` is coefficient `n`. -/
def elabTLAxisTerm : Syntax → MetaM (Int × AxisSpec)
  | `(tl_axis_term| $x:ident) => return (1, idxAxis (identStr x))
  | `(tl_axis_term| $n:num * $x:ident) => return (Int.ofNat n.getNat, idxAxis (identStr x))
  | _ => throwUnsupportedSyntax

/-- Elaborate a single `tl_lhs_slot` into an `LHSSlot`.

    * `x`          → `.free` (a free output axis);
    * `x .`        → `.freeNorm` (a free axis marked as the softmax/normalize reduction axis);
    * `n`          → `.iterAt … n` — a scan *base case* `l = n`.  The iteration
      axis cannot be named at parse time (it is recovered from the matching
      `iterNext` slot during E2's lowering), so we use a placeholder name `""`
      via `idxAxis ""`. REPORTED simplification.
    * `x +1`       → `.affine (.shift x 1)`; scan lowering (`Structural.lean`) reclassifies it to
      `.iterNext` when `x` is a scan iteration axis (the scan step);
    * `n*x`, `x+n`, `n*x+m` → `.affine` of the corresponding integer-affine
      `IdxExpr`, built directly from the slot's pieces;
    * `a + b`, `2*a + b`, `a + 2*b + 3` (at least two axis terms `x` or `n*x`, then an optional
      numeral bias) → `.affine (.affine bias [(coeff, axis), …])`, terms in source order and
      unmerged (`a + a` stays two terms; `0*a + b` keeps its zero coefficient);
    * `=n`         → `.affine (.const n)`, a constant write (every source coordinate writes cell
      `n`); a lone numeral `n` stays the scan base case above. -/
partial def elabTLLHSSlot : Syntax → MetaM LHSSlot
  | `(tl_lhs_slot| $t:tl_axis_term $[+ $ts:tl_axis_term]* $[+ $b:num]?) => do
      let terms ← (#[t] ++ ts).toList.mapM elabTLAxisTerm
      let c0 : Int := match b with | some b => Int.ofNat b.getNat | none => 0
      return .affine (.affine c0 terms)
  | `(tl_lhs_slot| = $n:num) =>
      return .affine (.const (Int.ofNat n.getNat))
  | `(tl_lhs_slot| $x:ident .) =>
      return .freeNorm (idxAxis (identStr x))
  | `(tl_lhs_slot| $x:ident) =>
      return .free (idxAxis (identStr x))
  | `(tl_lhs_slot| $n:num) =>
      return .iterAt (scanAxis "") (Int.ofNat n.getNat)
  | `(tl_lhs_slot| $x:ident +1) =>
      return .affine (.shift (idxAxis (identStr x)) 1)
  | `(tl_lhs_slot| $n:num * $x:ident + $m:num) =>
      return .affine (.affine (Int.ofNat m.getNat)
        [(Int.ofNat n.getNat, idxAxis (identStr x))])
  | `(tl_lhs_slot| $n:num * $x:ident) =>
      return .affine (.scale (Int.ofNat n.getNat) (idxAxis (identStr x)))
  | `(tl_lhs_slot| $x:ident + $n:num) =>
      return .affine (.shift (idxAxis (identStr x)) (Int.ofNat n.getNat))
  | _ => throwUnsupportedSyntax

/-- Elaborate a `tl_stmt` (`name[slots] := rhs`) into a `Stmt`.

    E1 parses ALL `name[…] := rhs` to `.assign`.  Scatter classification
    (affine LHS slots / fill / reduce → the `.scatter` constructor) is deferred to
    E2's `lowerArith`; the `scatter` constructor exists for E2 to produce.
    REPORTED simplification. -/
partial def elabTLStmt : Syntax → MetaM Stmt
  | `(tl_stmt| $name:ident [ $slots,* ] := $rhs:tl_rhs) => do
      let lhs ← slots.getElems.toList.mapM elabTLLHSSlot
      let r ← elabTLRHS rhs
      -- The empty marker `∅` only means "this scan state starts empty": legal solely on a
      -- scan base statement (an LHS with a numeric `iterAt` slot).
      if r.body.terms.isEmpty && !lhs.any (fun s => match s with | .iterAt _ _ => true | _ => false) then
        throwErrorAt rhs "`∅` is only allowed on a scan base statement (an LHS with a numeric slot, e.g. `H[j, 0] := ∅`)"
      return .assign (identStr name) lhs r
  | _ => throwUnsupportedSyntax

/-- Elaborate a whole `tl_program` = `(tl_decl <|> tl_stmt)*`.

    The alternation produces a flat sequence of child nodes, each of category
    `tl_decl` or `tl_stmt`.  We route on the child's syntax-kind: every stmt node
    has a kind whose final component is prefixed `tl_stmt`; every decl node's
    final component is prefixed `tl_decl`.  Decls and stmts are collected
    (in source order) into the respective lists. -/
partial def elabTLProgram (stx : Syntax) : MetaM TLProgram := do
  let mut decls : List Decl := []
  let mut stmts : List Stmt := []
  for child in stx[0].getArgs do
    if "tl_stmt".isPrefixOf child.getKind.getString! then
      stmts := stmts ++ [(← elabTLStmt child)]
    else
      decls := decls ++ (← elabTLDecl child)
  return { decls := decls, stmts := stmts }

-- `tlprog!{ … } : TLProgram` — parse a whole program and embed the resulting
-- `TLProgram` value via its derived `ToExpr`.
open Lean Elab Term in
elab "tlprog!{" p:tl_program "}" : term => do
  let prog ← elabTLProgram p.raw
  return Lean.toExpr prog

end LeanNCD
