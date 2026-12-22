#!/usr/bin/env python3
"""Ratcheted hygiene lint over the LeanNCD library (refactor program A5).

Types fence a constructor, not a decision, and nothing but a check stops process residue from creeping back
into the tree. Each rule counts hits per file under LeanNCD/ and compares with scripts/hygiene.baseline:

  process-marker   slice / task / finding IDs in COMMENTS (`Task 4`, `slice 2`, `F3-b`, `S2b`, `B5c`,
                   `docs/superpowers`, TODO/FIXME/XXX/HACK): process residue belongs in git history, not code
  library-check    `#eval`, `#guard`, `#guard_msgs`, `run_cmd` in a library file: tests live in test/
  escape-hatch     `unseal`, `semireducible`, `unsafe`, `implemented_by`, `extern`: each one defeats an
                   owner's fence or the kernel; baseline is empty, a new use needs a reason in review
  sort-compare     `== SortAlgebra.<sort>` / `!= ...` or a comparison on `.ops.display` outside the owner
                   (`DSL/SortAlgebra.lean`): the type fence refuses a `match` on a sort but not a comparison, so
                   a decision re-made by `==` is caught here (ask the owner for a predicate instead). A
                   leading-dot comparison (`== .bool`) cannot be told from another enum's by a regex; the four
                   that existed were replaced by owner predicates (`isPredicate`, `AggOp.sum.algebra`)
  wildcard-arm     line-start `| _ =>` arms (B6), using the audit's exact lexical census. The baseline
                   retains legitimate open-shape/class-A arms and quarantined Semantics arms. A new
                   open-shape arm needs a deliberate reviewed baseline bump; closed families must name
                   explicit constructors. This counts raw text, including matching block-comment lines,
                   not closed-family semantics. Tuple, inline, named and differently spaced catch-alls
                   are outside this population; equal per-file counts do not track arm identity.

The baseline is a RATCHET: a count above its baseline fails (new residue), and a count BELOW it also fails
(an improvement must be locked in by `--update`, which only ever lowers counts and refuses to raise one;
`--update --init` initializes a reviewed baseline, including deliberate new rule keys).

Usage: check-hygiene.py [leanncd-dir] [--update [--init]] [--selftest]
"""
import re
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASELINE_NAME = "hygiene.baseline"

MARKER = re.compile(
    r"\bTask [0-9]+\b|\b[Ss]lice [0-9]|\bslice [A-Z]\b|\bF[0-9]+-[a-z]\b"
    r"|\b(?:S[0-9][a-c]{0,2}|B[0-9][a-c]?)\b|docs/superpowers|\b(?:TODO|FIXME|XXX|HACK)\b"
)
CHECK = re.compile(r"^\s*(?:#eval|#guard_msgs|#guard|run_cmd)\b", re.M)
WILDCARD_ARM = re.compile(r"^\s*\| _ =>", re.M)
ESCAPE = re.compile(r"\b(?:unseal|semireducible|implemented_by)\b|^\s*(?:@\[[^\]]*\]\s*)?unsafe\b|@\[extern\b", re.M)
SORT_OWNER = "LeanNCD/DSL/SortAlgebra.lean"
SORT_COMPARE = re.compile(
    r"(?:==|!=|≠)\s*SortAlgebra\.\w+|SortAlgebra\.\w+\s*(?:==|!=|≠)"
    r"|\.display\s*(?:==|!=|≠)|(?:==|!=|≠)\s*[\w.]*\.display\b"
)


def comments(text):
    """Yield every comment's text (line comments and nested block comments), skipping string literals."""
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if text.startswith("'\"'", i):
            i += 3
        elif c == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            yield text[i:j]
            i = j
        elif text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            yield text[i:j]
            i = j
        else:
            i += 1


def scan(root):
    """{(rule, relpath): count} for every LeanNCD/*.lean file, hits only."""
    counts = {}
    for f in sorted((root / "LeanNCD").rglob("*.lean")):
        text = f.read_text(encoding="utf-8")
        rel = f.relative_to(root).as_posix()
        hits = {
            "process-marker": sum(len(MARKER.findall(c)) for c in comments(text)),
            "library-check": len(CHECK.findall(text)),
            "escape-hatch": len(ESCAPE.findall(text)),
            "sort-compare": 0 if rel == SORT_OWNER else len(SORT_COMPARE.findall(text)),
            "wildcard-arm": len(WILDCARD_ARM.findall(text)),
        }
        for rule, k in hits.items():
            if k:
                counts[(rule, rel)] = k
    return counts


def read_baseline(path):
    base = {}
    for ln in path.read_text().splitlines():
        ln = ln.strip()
        if ln and not ln.startswith("#"):
            rule, rel, k = ln.split()
            base[(rule, rel)] = int(k)
    return base


def write_baseline(path, counts):
    head = [ln for ln in path.read_text().splitlines() if ln.startswith("#")] if path.exists() else []
    body = [f"{r} {p} {k}" for (r, p), k in sorted(counts.items())]
    path.write_text("\n".join(head + body) + "\n")


def check(root):
    counts, base = scan(root), read_baseline(root / "scripts" / BASELINE_NAME)
    bad = []
    for key in sorted(set(counts) | set(base)):
        now, was = counts.get(key, 0), base.get(key, 0)
        if now > was:
            bad.append(f"  NEW   {key[0]:15} {key[1]}: {now} (baseline {was})")
        elif now < was:
            bad.append(f"  LOWER {key[0]:15} {key[1]}: {now} (baseline {was}); lock it in with --update")
    return counts, bad


def selftest():
    """Check clean neighbours and planted violations in a scratch tree."""
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        (root / "LeanNCD").mkdir()
        (root / "scripts").mkdir()
        lib = root / "LeanNCD" / "A.lean"
        lib.write_text('def x := "-- Task 9 in a string is fine"\n-- ordinary comment\n')
        (root / "scripts" / BASELINE_NAME).write_text("# test\n")
        assert not check(root)[1], "clean tree must pass"
        plants = {
            "marker in line comment": "-- see Task 4\n",
            "marker in nested block comment": "/- outer /- slice 2 -/ -/\n",
            "finding id": "/-- F3-b stage 1 -/\ndef y := 1\n",
            "docs/superpowers": "-- docs/superpowers/plans/x.md\n",
            "#guard in library": "#guard 1 == 1\n",
            "run_cmd in library": "run_cmd pure ()\n",
            "unseal": "unseal Foo in\n",
            "unsafe def": "unsafe def f := 1\n",
            "sort constant comparison": "def g (s : SortAlgebra) := s == SortAlgebra.real\n",
            "sort constant on the left": "def g (s : SortAlgebra) := SortAlgebra.bool == s\n",
            "branch on ops.display": 'def g (s : SortAlgebra) := s.ops.display == "bool"\n',
            "wildcard arm": "def f (x : Bool) : Nat :=\n  match x with\n  | _ => 0\n",
            "wildcard in block comment": "/-\n  | _ => 0\n-/\n",
        }
        base = lib.read_text()
        for name, text in plants.items():
            lib.write_text(base + text)
            assert check(root)[1], f"plant not caught: {name}"
        neighbors = {
            "explicit constructors": "def f (x : Bool) : Nat :=\n  match x with\n  | .true => 1\n  | .false => 0\n",
            "line-commented wildcard": "def f := 1\n-- | _ => 0\n",
            "tuple wildcard": "def f (x y : Bool) : Nat :=\n  match x, y with\n  | _, _ => 0\n",
            "inline wildcard": "def f (x : Bool) : Nat := match x with | _ => 0\n",
            "named catch-all": "def f (x : Bool) : Nat :=\n  match x with\n  | other => 0\n",
        }
        for name, text in neighbors.items():
            lib.write_text(base + text)
            assert not check(root)[1], f"clean neighbour rejected: {name}"
        lib.write_text(base)
        (root / "scripts" / BASELINE_NAME).write_text("process-marker LeanNCD/A.lean 1\n")
        assert check(root)[1], "a baseline above reality must demand a ratchet"
    print(f"selftest: clean tree and all {len(neighbors)} neighbours pass, "
          f"all {len(plants)} plants and a stale baseline fail")


def main(argv):
    if "--selftest" in argv:
        selftest()
        return 0
    args = [a for a in argv if not a.startswith("--")]
    root = Path(args[0]).resolve() if args else HERE.parent
    path = root / "scripts" / BASELINE_NAME
    counts, bad = check(root)
    if "--update" in argv:
        base = read_baseline(path)
        raised = [] if "--init" in argv else [k for k, v in counts.items() if v > base.get(k, 0)]
        if raised:
            print("refusing to raise a baseline (fix the new hits):")
            for r, p in sorted(raised):
                print(f"  {r} {p}")
            return 1
        write_baseline(path, counts)
        print(f"baseline updated: {sum(counts.values())} hits in {len(counts)} (rule, file) pairs")
        return 0
    if bad:
        print("hygiene: ratchet violated")
        print("\n".join(bad))
        return 1
    print(f"hygiene OK: {sum(counts.values())} baselined hits in {len(counts)} (rule, file) pairs, none new")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
