/-! Shared test predicates over `Except`: accepted, and the refusal (if any). Open `TestCommon` to use them. -/
namespace TestCommon

def isOk : Except ε α → Bool
  | .ok _ => true | .error _ => false

def errOf : Except ε α → Option ε
  | .ok _ => none | .error e => some e

end TestCommon
