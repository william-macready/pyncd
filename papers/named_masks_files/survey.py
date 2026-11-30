"""Reproduce the named-mask survey; lexical, not a Lean elaboration."""
import collections
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(sys.argv[1])
OUT = pathlib.Path(sys.argv[2])


def code_only(text):
    chars = list(text)
    i = 0
    depth = 0
    string = False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                chars[i:i + 2] = "  "
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                chars[i:i + 2] = "  "
                depth -= 1
                i += 2
            else:
                if chars[i] != "\n":
                    chars[i] = " "
                i += 1
        elif string:
            if text[i] == "\\":
                chars[i:i + 2] = "  "
                i += 2
            else:
                string = text[i] != '"'
                if chars[i] != "\n":
                    chars[i] = " "
                i += 1
        elif text.startswith("/-", i):
            chars[i:i + 2] = "  "
            depth = 1
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            chars[i:end] = " " * (end - i)
            i = end
        elif text[i] == '"':
            chars[i] = " "
            string = True
            i += 1
        else:
            i += 1
    assert not depth and not string
    return "".join(chars)


TOKEN = re.compile(r"[^\W\d]\w*|\d+|[^\s]", re.UNICODE)
FUNCTIONS = {"ieq", "idiv", "imod", "imul", "iabs", "isub", "iadd", "and", "or", "not"}


def keys(expr):
    tokens = TOKEN.findall(expr)
    names = {}
    alpha = []
    for token in tokens:
        if token[0].isalpha() and token not in FUNCTIONS:
            names.setdefault(token, f"a{len(names)}")
            alpha.append(names[token])
        else:
            alpha.append(token)
    return " ".join(tokens), " ".join(alpha), list(names)


def predicates(body):
    result = []
    for match in re.finditer(r"\bwhere\s+", body):
        start = i = match.end()
        depth = 0
        while i < len(body):
            if body[i] == ")" and depth == 0:
                break
            if body[i] == "(":
                depth += 1
            elif body[i] == ")":
                depth -= 1
            i += 1
        assert i < len(body), body[start:]
        result.append((start, body[start:i].strip(), "where"))
    for match in re.finditer(r"\[([^\[\]]*)\]", body):
        expr = match.group(1).strip()
        if match.start() and re.match(r"\w", body[match.start() - 1]):
            continue
        if re.search(r"[≤≥≠<>=]|\bieq\s*\(", expr):
            result.append((match.start(1), expr, "iverson"))
    return sorted(result)


def boolean_subexpressions(expr):
    expr = expr.strip()
    yield expr
    depth = 0
    operators = []
    closes_outer_at = None
    for i, char in enumerate(expr):
        if char == "(":
            depth += 1
        elif char == ")":
            depth -= 1
            if depth == 0 and closes_outer_at is None:
                closes_outer_at = i
        elif depth == 0 and char in "∧∨":
            operators.append((i, char))
    for operator in "∨∧":
        positions = [i for i, char in operators if char == operator]
        if positions:
            split = positions[-1]
            yield from boolean_subexpressions(expr[:split])
            yield from boolean_subexpressions(expr[split + 1:])
            return
    if expr.startswith("(") and closes_outer_at == len(expr) - 1:
        # Parentheses are not an additional occurrence of their contents.
        inner = list(boolean_subexpressions(expr[1:-1]))
        yield from inner[1:]
    elif expr.startswith("¬"):
        yield from boolean_subexpressions(expr[1:])


assert code_only('x /- a /- b -/ c -/ "tlprog!{" -- x\nz').split() == ["x", "z"]
assert keys("s ≤ t")[1] == keys("j ≤ l")[1]
assert keys("s ≤ s")[1] != keys("s ≤ t")[1]
assert [p[1] for p in predicates("softmax(where (s ≤ t) ∧ ieq(s, t))(A[s]) · [s > t - 3]")] == [
    "(s ≤ t) ∧ ieq(s, t)", "s > t - 3"
]
assert predicates("S[=3] := A[i]") == []
assert list(boolean_subexpressions("s ≤ t ∧ (h = 0 ∨ t - s < 2)")) == [
    "s ≤ t ∧ (h = 0 ∨ t - s < 2)", "s ≤ t", "(h = 0 ∨ t - s < 2)", "h = 0", "t - s < 2"
]

files = subprocess.check_output(
    ["git", "-C", str(ROOT), "ls-files", "*.lean"], text=True
).splitlines()
programs = []
outside = []
for relative in files:
    text = (ROOT / relative).read_text()
    code = code_only(text)
    for match in re.finditer(r"\btlprog!\s*\{", code):
        start = i = match.end()
        depth = 1
        while depth and i < len(code):
            depth += (code[i] == "{") - (code[i] == "}")
            i += 1
        assert depth == 0, (relative, start)
        line = text.count("\n", 0, match.start()) + 1
        definitions = list(re.finditer(r"\b(?:def|abbrev|theorem)\s+([A-Za-z_]\w*)", code[:match.start()]))
        name = definitions[-1].group(1) if definitions else "(anonymous)"
        if not (relative.startswith(("leanncd/test/", "leanncd/experiments/"))
                or "example" in relative.lower()):
            outside.append(f"{relative}:{line}")
            continue
        uses = []
        for offset, expr, kind in predicates(code[start:i - 1]):
            exact, alpha, axes = keys(expr)
            uses.append(dict(expr=expr, exact=exact, alpha=alpha, axes=axes, kind=kind,
                             line=text.count("\n", 0, start + offset) + 1))
        groups = {}
        for mode in ("exact", "alpha"):
            grouped = collections.defaultdict(list)
            for use in uses:
                grouped[use[mode]].append(use)
            records = []
            for group in grouped.values():
                if len(group) < 2:
                    continue
                parameterized = mode == "alpha" and len({u["exact"] for u in group}) > 1
                args = "(" + ",".join(group[0]["axes"]) + ")" if parameterized else ""
                declaration = f"  pred m{args} := {group[0]['expr']}\n"
                references = [
                    "m" + ("(" + ",".join(u["axes"]) + ")" if parameterized else "")
                    for u in group
                ]
                saved = sum(len(u["expr"]) for u in group) - len(declaration) - sum(map(len, references))
                records.append(dict(predicate=group[0]["expr"], uses=len(group), chars_saved=saved,
                                    lines_saved=-1, parameterized=parameterized,
                                    locations=[u["line"] for u in group]))
            groups[mode] = records
        programs.append(dict(file=relative, line=line, name=name, uses=uses, groups=groups))

result = dict(base=subprocess.check_output(
    ["git", "-C", str(ROOT), "rev-parse", "HEAD"], text=True).strip(),
    files_with_programs=len({p["file"] for p in programs}), programs=programs, outside=outside)
OUT.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
print("base", result["base"], "programs", len(programs), "files", result["files_with_programs"])
print("outside surveyed roots", outside)
print("programs with predicates", sum(bool(p["uses"]) for p in programs))
print("predicate occurrences", sum(len(p["uses"]) for p in programs))
print("mask kinds", dict(collections.Counter(u["kind"] for p in programs for u in p["uses"])))
for mode in ("exact", "alpha"):
    repeated = [p for p in programs if p["groups"][mode]]
    positive = [(p, sum(max(0, g["chars_saved"]) for g in p["groups"][mode])) for p in repeated]
    wins = [(p, saving) for p, saving in positive if saving > 0]
    print(mode, "repeat programs", len(repeated), "repeat groups",
          sum(len(p["groups"][mode]) for p in repeated), "shorter", len(wins),
          "total saved", sum(s for p, s in wins), "average",
          sum(s for p, s in wins) / len(wins) if wins else 0)
    for p in repeated:
        print(p["file"], p["line"], p["name"], p["groups"][mode])
    print("five largest", [(p["name"], s) for p, s in sorted(wins, key=lambda x: -x[1])[:5]])

sub_repeats = []
sub_wins = []
additional = []
for p in programs:
    grouped = collections.defaultdict(list)
    for use in p["uses"]:
        for expr in boolean_subexpressions(use["expr"]):
            grouped[keys(expr)[1]].append(expr)
    repeated = [(k, es) for k, es in grouped.items() if len(es) > 1]
    if repeated:
        sub_repeats.append(p)
        if not p["groups"]["exact"]:
            additional.append((p["file"], p["line"], repeated))
    for key, exprs in repeated:
        saved = sum(map(len, exprs)) - len(f"  pred m := {exprs[0]}\n") - len(exprs)
        if saved > 0:
            sub_wins.append((p["file"], p["line"], exprs[0], saved))
print("including Boolean subexpressions: repeat programs", len(sub_repeats),
      "positive candidates (optimistic free-name references)", sub_wins)
for file, line, groups in additional:
    for key, exprs in groups:
        saved = sum(map(len, exprs)) - len(f"  pred m := {exprs[0]}\n") - len(exprs)
        print("additional partial group", file, line, exprs, "chars saved", saved, "lines saved", -1)
assert all("\n" not in u["expr"] for p in programs if p["groups"]["exact"] for u in p["uses"])
print("repeated programs have only inline predicates: confirmed")
