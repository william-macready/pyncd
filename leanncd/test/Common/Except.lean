/-! Shared test predicates over `Except`: accepted, and the refusal (if any). Open `TestCommon` to use them.
They are generic in the error and result types; the per-file copies they replaced pinned both, so a test
that needs the checker's return type fixed states it with a local annotation. -/
namespace TestCommon

def isOk : Except ε α → Bool
  | .ok _ => true | .error _ => false

def errOf : Except ε α → Option ε
  | .ok _ => none | .error e => some e

end TestCommon
