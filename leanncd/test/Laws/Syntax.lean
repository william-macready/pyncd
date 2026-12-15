import LeanNCD.Eval.Entry
import Eval.ExplicitF64

/-!
# Law-test helpers: source-level program transformations (refactor program A4)

`renameTensors` (α-renaming of tensor names) and `batchLift` (a leading batch axis on every tensor) are
the two syntactic transformations the law tests in `LawsTest.lean` need. They are TEST code: a bug here
shows up as a law failing on a fixture, never as a production change.
-/
namespace LeanNCD.Laws
open LeanNCD LeanNCD.Eval Std

/-! ## α-renaming -/

def renameDecl (f : String → String) : Decl → Decl
  | .tensor n a => .tensor (f n) a
  | .typedTensor t n a => .typedTensor t (f n) a
  | .predicate n a => .predicate (f n) a
  | .linear n a b => .linear (f n) a b
  | .typedLinear t n a b => .typedLinear t (f n) a b
  | d => d

def renameFactor (f : String → String) : Factor → Factor
  | .read n i => .read (f n) i
  | .unaryFn op n i => .unaryFn op (f n) i
  | x => x

def renameRhs (f : String → String) (r : RHSExpr) : RHSExpr :=
  { r with body := ⟨r.body.terms.map fun t => ⟨t.factors.map (renameFactor f)⟩⟩ }

def renameStmt (f : String → String) : Stmt → Stmt
  | .assign n s r => .assign (f n) s (renameRhs f r)
  | .scatter n s r => .scatter (f n) s (renameRhs f r)
  | s => s

def renameTensors (f : String → String) (p : TLProgram) : TLProgram :=
  { decls := p.decls.map (renameDecl f), stmts := p.stmts.map (renameStmt f) }

/-- Rename the keys of an environment. -/
def renameEnv (f : String → String) (env : HashMap String DenseTensor) : HashMap String DenseTensor :=
  env.fold (fun m k v => m.insert (f k) v) {}

/-! ## Batch lift -/

/-- The batch axis added by `batchLift` (a name no corpus program uses). -/
def batchAxis : AxisSpec := ⟨"bB", 9001, .real⟩

private def liftDecl : Decl → Option Decl
  | .tensor nm a => some (.tensor nm (batchAxis :: a))
  | .typedTensor t nm a => some (.typedTensor t nm (batchAxis :: a))
  | .predicate nm a => some (.predicate nm (batchAxis :: a))
  | .linear .. | .typedLinear .. => none      -- shared weights: not batch-liftable
  | d => some d

private def liftFactor : Factor → Factor
  | .read n i => .read n (.axis batchAxis :: i)
  | .unaryFn op n i => .unaryFn op n (.axis batchAxis :: i)
  | x => x

private def liftRhs (r : RHSExpr) : RHSExpr :=
  { r with body := ⟨r.body.terms.map fun t => ⟨t.factors.map liftFactor⟩⟩ }

private def liftStmt : Stmt → Option Stmt
  | .assign n s r => some (.assign n (.free batchAxis :: s) (liftRhs r))
  | .scatter n s r => some (.scatter n (.free batchAxis :: s) (liftRhs r))
  | .recurMorphism .. => none

/-- Add a leading batch axis of extent `n` to every tensor declaration, write and read. `none` when the
    program is not liftable (shared `linear` weights, a `recurMorphism`). -/
def batchLift (n : Nat) (p : TLProgram) : Option TLProgram := do
  let decls ← p.decls.mapM liftDecl
  let stmts ← p.stmts.mapM liftStmt
  pure { decls := .axis batchAxis (some n) :: decls, stmts }

/-- Stack `n` per-batch tensors into one `[n, ...]` tensor (all must share a shape). -/
def stack (ts : List DenseTensor) : DenseTensor :=
  match ts with
  | [] => ⟨[0], #[]⟩
  | t :: _ => ⟨ts.length :: t.shape, (ts.map (·.data)).foldl (· ++ ·) #[]⟩

/-- Batch `b` of a stacked tensor. -/
def unstack (b : Nat) (t : DenseTensor) : DenseTensor :=
  let rest := t.shape.drop 1
  let sz := rest.foldl (· * ·) 1
  ⟨rest, t.data.extract (b * sz) ((b + 1) * sz)⟩

/-- Bit-exact tensor equality. -/
def bitEq (a b : DenseTensor) : Bool :=
  a.shape == b.shape && a.data.size == b.data.size &&
    (a.data.zip b.data).all fun (x, y) => x.toBits == y.toBits

/-- The same data in reverse order: a second batch element from the same value set. -/
def reversed (t : DenseTensor) : DenseTensor := ⟨t.shape, t.data.reverse⟩

end LeanNCD.Laws
