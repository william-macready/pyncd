import LeanNCD.Semantics.Source.Adapter

/-! The one place the Semantics tests build a production `ResolvedProgram`.

Positional anonymous constructors ignore structure defaults, so every new `ResolvedProgram` field
used to force an edit in each test file that spelled one out (39 edits in 21 files for
`scanSeeds`). Tests call `resolvedOf decls stmts` instead; a new field is added here only (or not
at all, when it has a default). -/

namespace LeanNCD.Semantics.Source

/-- A resolved program with no declaration environment, no external names and no scan seeds. -/
def resolvedOf (decls : List Decl) (stmts : List Stmt) : ResolvedProgram :=
  { decls, stmts, env := {}, extNames := ∅ }

end LeanNCD.Semantics.Source
