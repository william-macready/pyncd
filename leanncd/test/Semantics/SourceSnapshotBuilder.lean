import LeanNCD.Semantics.Source.Adapter

/-! The one place the Semantics tests build a production `ResolvedProgram`.

Positional anonymous constructors ignore structure defaults, so every new `ResolvedProgram` field
used to force an edit in each test file that spelled one out (39 edits in 21 files for
a field since deleted). Tests call `resolvedOf decls stmts` instead; a new field is added here only (or not
at all, when it has a default). -/

namespace LeanNCD.Semantics.Source

/-- A resolved program with no declaration environment and no external names. -/
def resolvedOf (decls : List Decl) (stmts : List Stmt) : ResolvedProgram :=
  { decls, stmts, env := {}, extNames := ∅ }

end LeanNCD.Semantics.Source
