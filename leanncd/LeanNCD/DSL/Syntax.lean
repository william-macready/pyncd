import Lean

/-!
# Tensor-logic DSL surface grammar (Milestone E1, Task E1.2)

This module declares the 23 `declare_syntax_cat` categories and transcribes the
surface grammar rules from `papers/leanncd.md` §12.3.  It defines *only* the
grammar; the elaborators that consume it are added in later tasks.

Precedence annotations are added where the flat binary rules of §12.3 would be
ambiguous, so that the standard binding holds:
* `*` binds tighter than `+` (in `tl_size`);
* `·` (product) binds tighter than `+` (sum);
* comparisons bind tighter than `∧`, which binds tighter than `∨`.
All binary operators are left-associative.
-/

namespace LeanNCD
open Lean

declare_syntax_cat tl_size
declare_syntax_cat tl_axis_kind
-- `(behavior := symbol)` is the load-bearing piece: it lets the element-type words be NON-RESERVED,
-- so `f32`/`f64` stay ordinary identifiers everywhere else — a user `def f64`, or a tensor named
-- `f64`. The `&` on each word below states that intent explicitly and is harmless (a plain leading
-- word is already non-reserved under this attribute). Without the attribute the typed
-- `tensor f32 A(i)` forms silently fail to parse and the words become reserved.
declare_syntax_cat tl_elem_type (behavior := symbol)
declare_syntax_cat tl_axis_spec
declare_syntax_cat tl_named_shape
declare_syntax_cat tl_axis_decl_item
declare_syntax_cat tl_iter_decl_item
declare_syntax_cat tl_linear_item
declare_syntax_cat tl_decl
declare_syntax_cat tl_idx_expr
declare_syntax_cat tl_pred_term
declare_syntax_cat tl_rel_op
declare_syntax_cat tl_bool_expr
declare_syntax_cat tl_agg
declare_syntax_cat tl_nonlin
declare_syntax_cat tl_factor
declare_syntax_cat tl_prod_term
declare_syntax_cat tl_sum_expr
declare_syntax_cat tl_rhs
declare_syntax_cat tl_lhs_slot
declare_syntax_cat tl_stmt
declare_syntax_cat tl_program

-- Layer 1: sizes (bracket holds a tl_size term elaborating to SizeExpr, §2.1)
-- `*`/`/` (prec 70) bind tighter than `+`/`-` (prec 65); all left-associative.
-- `/` requires a literal `num` divisor (floor-div by a variable is not polynomial).
syntax:max num                       : tl_size
syntax:max ident                     : tl_size
syntax:70 tl_size:70 " * " tl_size:71 : tl_size
syntax:70 tl_size:70 " / " num        : tl_size
syntax:65 tl_size:65 " + " tl_size:66 : tl_size
syntax:65 tl_size:65 " - " tl_size:66 : tl_size
syntax:max "(" tl_size ")"           : tl_size

-- Layer 1: axis kinds
syntax "ℝ"                   : tl_axis_kind
syntax "ℕ"                   : tl_axis_kind

-- Axis names in tensor/predicate shapes are bare identifiers.
syntax ident : tl_axis_spec
-- `T(a, b, c)` — tensor/predicate name followed by its axis list, no colon needed.
syntax ident "(" tl_axis_spec,* ")" : tl_named_shape
-- `l : ℕ` or `l : ℕ = 3` — a single axis declaration item (may appear in a comma group).
syntax ident ":" tl_axis_kind         : tl_axis_decl_item
syntax ident ":" tl_axis_kind "=" num : tl_axis_decl_item
-- `l = 3` — a single iter declaration item (pinned only, no kind).
syntax ident "=" num : tl_iter_decl_item
-- `W(a, b, c)` or `W(a, b, c) bias` — a single linear layer item.  The axis list mirrors
-- tensor/predicate `tl_named_shape`; an optional trailing `bias` marks an affine layer.
syntax ident "(" tl_axis_spec,* ")"        : tl_linear_item
syntax ident "(" tl_axis_spec,* ")" "bias" : tl_linear_item

-- Tensor ELEMENT types, in their own closed category so the element-type vocabulary is one
-- grammar rule per type and one `elabTLElemType` arm — a future precision or complex type extends
-- `TensorElementType` and this category, never `tl_decl` or `Decl`.
syntax &"f32" : tl_elem_type
syntax &"f64" : tl_elem_type
-- Complex element types, JAX/NumPy TOTAL-bit naming (`complex64` = 2 × f32, `complex128` = 2 × f64).
-- SPELLED only: every declaration using one is rejected (`CompileError.unsupportedElementType`).
syntax &"complex64" : tl_elem_type
syntax &"complex128" : tl_elem_type

-- `tensor A(q, m), B(x, y)` — one or more named shapes, comma-separated, no colon.
syntax "tensor"    tl_named_shape,+                        : tl_decl
-- `tensor f32 A(q, m), B(x, y)` — the same grouped form with an EXPLICIT element type, which then
-- applies to every named shape in the group.
syntax "tensor"    tl_elem_type tl_named_shape,+           : tl_decl
-- `predicate edge(i, j)` — same grouped form.
syntax "predicate" tl_named_shape,+                        : tl_decl
-- `linear W_in(dff, d), W_out(d, dff) bias` — one or more linear layer items.
syntax "linear"    tl_linear_item,+                        : tl_decl
-- `linear f64 W(a, b) bias, V(c, d)` — the same grouped form with an EXPLICIT element type, which
-- then applies to every item in the group. A `linear f64(a, b)` item NAMED `f64` is still the plain
-- form above (the element type must be followed by a further item).
syntax "linear"    tl_elem_type tl_linear_item,+           : tl_decl
-- `axis l : ℕ = 3, s : ℕ = 2` — one or more axis items, comma-separated.
-- Each item may independently have or omit the `= size` pin.
syntax "axis"      tl_axis_decl_item,+                     : tl_decl
-- `iter l = 3` or `iter r = 2, c = 2` — one or more iter items, comma-separated.
-- The ONLY way to declare a scan iteration axis (#5b).
syntax "iter"      tl_iter_decl_item,+                     : tl_decl

-- Layer 2: index expressions — GENERALIZED to general integer-affine sums (E1.3).
-- A `tl_idx_expr` is a left-associative `+`/`-` sum of terms, where each term is a
-- bare `num`, a bare `ident`, or a literal-coefficient product `num "*" ident`.
-- This subsumes the former single-term forms (`ident`, `num`, `num*ident`,
-- `ident±num`, `num*ident+num`) and admits general reads like `i + p`, `2*j + r`.
-- NOTE: symbolic-coefficient strides `ident "*" ident` (e.g. `s * j`) are NOT
-- representable in the integer-coefficient `IdxExpr` and are out of scope.
-- `*` (prec 70) binds tighter than `+`/`-` (prec 65); both left-associative.
syntax:70 num "*" ident          : tl_idx_expr  -- literal-coefficient term
syntax:max ident                 : tl_idx_expr
syntax:max num                   : tl_idx_expr
syntax:65 tl_idx_expr:65 " + " tl_idx_expr:66 : tl_idx_expr
syntax:65 tl_idx_expr:65 " - " tl_idx_expr:66 : tl_idx_expr  -- look-back (n < 0)
syntax:max "(" tl_idx_expr ")"   : tl_idx_expr

-- Layer 2.5: predicate arithmetic
syntax:max tl_idx_expr                           : tl_pred_term
syntax "imul(" tl_pred_term "," tl_pred_term ")" : tl_pred_term
syntax "|" tl_pred_term "|"                       : tl_pred_term  -- iabs; value, not bool
syntax:max "(" tl_pred_term ")"                  : tl_pred_term

-- Layer 3: predicates
-- Comparisons (prec 50) bind tighter than `∧` (prec 35), which binds tighter
-- than `∨` (prec 30); `¬` (prec 40) binds tighter than `∧`/`∨`.
syntax:50 tl_pred_term:51 "<"  tl_pred_term:51   : tl_bool_expr
syntax:50 tl_pred_term:51 "≤"  tl_pred_term:51   : tl_bool_expr
syntax:50 tl_pred_term:51 "="  tl_pred_term:51   : tl_bool_expr
syntax:50 tl_pred_term:51 "≠"  tl_pred_term:51   : tl_bool_expr
syntax:50 tl_pred_term:51 ">"  tl_pred_term:51   : tl_bool_expr
syntax:50 tl_pred_term:51 "≥"  tl_pred_term:51   : tl_bool_expr
syntax:35 tl_bool_expr:35 "∧" tl_bool_expr:36    : tl_bool_expr
syntax:30 tl_bool_expr:30 "∨" tl_bool_expr:31    : tl_bool_expr
syntax:40 "¬" tl_bool_expr:40                     : tl_bool_expr
syntax "ieq(" tl_pred_term "," tl_pred_term ")"  : tl_bool_expr
syntax:max "(" tl_bool_expr ")"                  : tl_bool_expr

-- Layer 4: RHS
syntax ident "[" tl_idx_expr,* "]"     : tl_factor
syntax "[" tl_bool_expr "]"            : tl_factor

-- Unary transcendental functions, restricted to wrapping a bare tensor read (`log(P[i])`),
-- not composable (`log(sin(X[i]))` is out of scope).  The keyword is factored into its own
-- category so the argument shape is written once and the elaborator has a single arm; adding
-- a function is one `tl_unary_kw` line here plus one match case in `elabTLFactor`.
declare_syntax_cat tl_unary_kw
syntax "log"  : tl_unary_kw
syntax "exp"  : tl_unary_kw
syntax "sin"  : tl_unary_kw
syntax "cos"  : tl_unary_kw
syntax "sqrt" : tl_unary_kw

syntax tl_unary_kw "(" ident "[" tl_idx_expr,* "]" ")" : tl_factor

-- `·` (product) binds tighter than `+` (sum); both left-associative, n-ary.
syntax:70 tl_prod_term:70 " · " tl_factor:71 : tl_prod_term
syntax:71 tl_factor:71                       : tl_prod_term

-- Friendly division: same precedence as `·`, RHS restricted to a bare read (mirrors the
-- log/exp/sin/cos/sqrt restriction) — `H[i,f] / deg[i]`, not composable with another function.
syntax:70 tl_prod_term:70 " / " ident "[" tl_idx_expr,* "]" : tl_prod_term

syntax:65 tl_sum_expr:65 " + " tl_prod_term:66 : tl_sum_expr
syntax:66 tl_prod_term:66                       : tl_sum_expr

-- Nonlinearities split into TWO closed keyword categories, so that "which nonlinearities admit
-- a `(where …)` mask" is a *grammatical* fact rather than an elaborator check: only the axiswise
-- family reduces along an axis, so only it can be masked.  `relu(where …)` is therefore not
-- representable at all (it is a parse error, not an elaboration error).  Adding a nonlinearity
-- is one keyword line here plus one match case in `elabTLNonlin`.
--
-- DIAGNOSTIC COST of routing keywords through categories (`tl_pointwise_kw`/`tl_axiswise_kw`
-- here, `tl_unary_kw` below): Lean's "expected …" sets now name the CATEGORY, not the typeable
-- keywords, for *any* malformed RHS head — e.g. `H[i] := 3 + X[i]` reports
-- `expected tl_agg, tl_axiswise_kw, tl_pointwise_kw or tl_unary_kw` rather than listing
-- relu/sigmoid/…/softmax, and `relu(where …)` reports `expected tl_unary_kw` (an unrelated
-- category — `tl_factor` is simply the last `tl_sum_expr` alternative to fail).  This is a
-- deliberate trade for the closed-category safety above; `tl_agg` was already category-led
-- before this change, so only the reach is new.  Lean offers no way to alias a category name in
-- an `expected` set, so the mitigation is this note plus the keyword-mapping tests
-- (`ParseLayer34Test` asserts every keyword by full `Nonlin` equality).
declare_syntax_cat tl_pointwise_kw
syntax "relu"      : tl_pointwise_kw
syntax "sigmoid"   : tl_pointwise_kw
syntax "tanh"      : tl_pointwise_kw
syntax "gelu"      : tl_pointwise_kw
syntax "leakyrelu" : tl_pointwise_kw

declare_syntax_cat tl_axiswise_kw
syntax "softmax"     : tl_axiswise_kw
syntax "normalize"   : tl_axiswise_kw
syntax "l2normalize" : tl_axiswise_kw

syntax tl_pointwise_kw : tl_nonlin
-- `atomic("(" "where")` left-factors the masked variant against the bare keyword: on an
-- unmasked `softmax(sum)` the `( where` lookahead fails and rewinds (it does not commit to
-- `where`), so the optional mask group is skipped and the `(sum)` is consumed at the tl_rhs level.
syntax tl_axiswise_kw (atomic("(" "where") tl_bool_expr ")")? : tl_nonlin

-- Aggregation operations: change the contraction from sum to another reduction.
syntax "maxreduce" : tl_agg
syntax "minreduce" : tl_agg

syntax tl_nonlin "(" tl_sum_expr ")"   : tl_rhs
syntax tl_agg    "(" tl_sum_expr ")"   : tl_rhs
syntax tl_sum_expr                      : tl_rhs
-- Explicit empty scan base: `H[j, 0] := ∅` says "this state starts at its sort's identity 0_K".
syntax "∅"                              : tl_rhs

-- Layer 5: statements
syntax ident "[" tl_lhs_slot,* "]" ":=" tl_rhs : tl_stmt

-- Multi-axis slot `a + b`, `2*a + b`, `a + 2*b + 3`: at least TWO axis terms (`ident` or
-- `num "*" ident`) joined by `+`, then an optional numeral bias. A lone `num` is not an axis term, so
-- `x + n` / `n*x + m` (one axis term) never match this rule and keep their own rules below.
-- A trailing bias must be spaced (`a + b + 1`): `+1` is one token, so `a + b +1` is a parse error.
declare_syntax_cat tl_axis_term
syntax:max ident         : tl_axis_term
syntax     num "*" ident : tl_axis_term
syntax:55 tl_axis_term (atomic("+" tl_axis_term))+ ("+" num)? : tl_lhs_slot
-- Constant slot `S[=3]`: every source coordinate writes cell 3. The `=` marker keeps a lone numeral
-- `S[3]` meaning the scan base case (`.iterAt`).
syntax:max "=" num       : tl_lhs_slot

syntax:60 num "*" ident "+" num : tl_lhs_slot
syntax:55 num "*" ident         : tl_lhs_slot
syntax:55 ident "+1"            : tl_lhs_slot
syntax:55 ident "+" num         : tl_lhs_slot
syntax:max ident                : tl_lhs_slot
syntax:max ident "."            : tl_lhs_slot   -- norm marker: the softmax/normalize reduction axis
syntax:max num                  : tl_lhs_slot

-- Layer 6
syntax (tl_decl <|> tl_stmt)* : tl_program

end LeanNCD
