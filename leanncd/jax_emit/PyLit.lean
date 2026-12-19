/-!
# `PyLit`: the Python literal the JAX emitter targets

The generator is `lower` (fallible) then `encode` (total) then `print` (total). `PyLit` is the
free target of `encode`, and `PyLit.print` is the one place that writes Python punctuation: `", "`
between items, `": "` after a key, `(x,)` for a one-element tuple, `True`/`False`.
-/

namespace JaxBridge

/-- Python double-quoted string-literal quoting for source identifiers. -/
def pyStrLit (s : String) : String :=
  let escapeChar : Char → String
    | '\\' => "\\\\"
    | '"'  => "\\\""
    | '\n' => "\\n"
    | '\t' => "\\t"
    | '\r' => "\\r"
    | c    => String.singleton c
  "\"" ++ String.join (s.toList.map escapeChar) ++ "\""

/-- A Python literal: the only values the committed runtime reads. -/
inductive PyLit where
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | list (xs : List PyLit)
  | tuple (xs : List PyLit)
  | dict (kvs : List (String × PyLit))

mutual
/-- The unique fold of `PyLit` into text; structural, so total. -/
def PyLit.print : PyLit → String
  | .int n => toString n
  | .bool b => if b then "True" else "False"
  | .str s => pyStrLit s
  | .list xs => "[" ++ String.intercalate ", " (PyLit.printAll xs []) ++ "]"
  | .tuple [x] => "(" ++ x.print ++ ",)"
  | .tuple xs => "(" ++ String.intercalate ", " (PyLit.printAll xs []) ++ ")"
  | .dict kvs => "{" ++ String.intercalate ", " (PyLit.printEntries kvs []) ++ "}"

/-- The items' text in order. An accumulator keeps the recursion a tail call: a table is one list of
hundreds of thousands of entries, and a non-tail recursion overflows the stack on it. -/
def PyLit.printAll : List PyLit → List String → List String
  | [], acc => acc.reverse
  | x :: xs, acc => PyLit.printAll xs (x.print :: acc)

def PyLit.printEntries : List (String × PyLit) → List String → List String
  | [], acc => acc.reverse
  | (k, v) :: kvs, acc => PyLit.printEntries kvs ((pyStrLit k ++ ": " ++ v.print) :: acc)
end

/-- A list of naturals. -/
def PyLit.nats (xs : Array Nat) : PyLit := .list (xs.toList.map fun n => .int (Int.ofNat n))

/-- A list of booleans. -/
def PyLit.bools (xs : Array Bool) : PyLit := .list (xs.toList.map .bool)

end JaxBridge
