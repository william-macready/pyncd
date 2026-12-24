#!/usr/bin/env python3
"""Negative probes for the `SortAlgebra` ownership fence (refactor program C1 / A5).

`LeanNCD/DSL/SortAlgebra.lean` is the one owner of "which semiring". The fence is a set of language refusals:
the tag type and the constructor are private, the four sorts are `@[irreducible]` constants (so a `match` or
`decide` cannot see through them), and `Ops` has no field defaults. Nothing but a test notices if one of those
is loosened, so each rogue snippet must fail with errors located only in its body, not its shared
imports. Its nearest legal neighbour and the two positive controls must elaborate.

Not covered, by design: a comparison against a sort constant (`s == SortAlgebra.real`) compiles; the hygiene
lint's `sort-compare` rule counts those. Branching on `ops.display` is likewise a lint matter.

Usage: check-sort-fence.py [leanncd-dir]   (needs the built `LeanNCD.DSL.SortAlgebra` olean)
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
HEAD = "import LeanNCD.DSL.SortAlgebra\nopen LeanNCD\n"

MATCH_LEGAL = "def f (s : SortAlgebra) : Nat := if s.isTropical then 1 else 0\n"
OPS_FIELDS = 'def o : SortAlgebra.Ops := { display := "x", stateAgg := .sum, destClass := .numeric'
OPS_COMPLETE = OPS_FIELDS + ', contraction := ⟨.mul, .one, .add, .zero⟩ }\n'
ERROR = re.compile(r"^(?:(?P<file>.+):(?P<line>\d+):\d+: )?error(?:\([^)]*\))?:", re.MULTILINE)

# (name, body, legal neighbour, or None for a positive control)
PROBES = [
    ("control: sorts compare and derive", "#guard SortAlgebra.maxPlus.isTropical && SortAlgebra.real != SortAlgebra.bool\n", None),
    ("control: Ops with every field", OPS_COMPLETE, None),
    ("match on a sort", "def f (s : SortAlgebra) : Nat := match s with | .maxPlus => 1 | _ => 0\n", MATCH_LEGAL),
    ("match on a qualified sort constant", "def f (s : SortAlgebra) : Nat := match s with | SortAlgebra.maxPlus => 1 | _ => 0\n",
     MATCH_LEGAL),
    ("anonymous constructor", "def g (t : False) : SortAlgebra := ⟨nomatch t⟩\n",
     "def g (t : False) : SortAlgebra := SortAlgebra.real\n"),
    ("constructor by name", "def g (t : False) : SortAlgebra := SortAlgebra.mk (nomatch t)\n",
     "def g (t : False) : SortAlgebra := SortAlgebra.real\n"),
    ("structure update", "def g (s : SortAlgebra) : SortAlgebra := { s with }\n",
     "def g (s : SortAlgebra) : SortAlgebra := s\n"),
    ("read the private tag", "def g (s : SortAlgebra) := s.tag\n", "def g (s : SortAlgebra) := s.ops.display\n"),
    ("name the private tag type", "#check SortTag\n", "#check SortAlgebra\n"),
    ("decide about a sort constant", "example : SortAlgebra.maxPlus.isTropical = true := by decide\n",
     "#guard SortAlgebra.maxPlus.isTropical\n"),
    ("Ops missing a field (a new field no sort fills)", OPS_FIELDS + ' }\n', OPS_COMPLETE),
]


def run(root, body):
    with tempfile.TemporaryDirectory(prefix=".fence-probe-", dir=root) as d:
        f = Path(d) / "Probe.lean"
        f.write_text(HEAD + body)
        relative = f.relative_to(root)
        p = subprocess.run(["bash", str(root / "scripts" / "lean-file.sh"), str(root), relative.as_posix()],
                           cwd=root, capture_output=True, text=True)
        return p.returncode, p.stdout + p.stderr, relative


def refused_in_body(code, output, relative, body):
    errors = list(ERROR.finditer(output))
    head_lines = HEAD.count("\n")
    return code == 1 and bool(errors) and all(
        error["file"] is not None
        and Path(error["file"]) == relative
        and head_lines < int(error["line"]) <= head_lines + len(body.splitlines())
        for error in errors
    )


def main(argv):
    root = Path(argv[0]).resolve() if argv else HERE.parent
    bad = 0
    for name, body, neighbour in PROBES:
        code, out, path = run(root, body)
        ok = code == 0 if neighbour is None else refused_in_body(code, out, path, body)
        neighbour_code, neighbour_out = (0, "") if neighbour is None else run(root, neighbour)[:2]
        ok = ok and neighbour_code == 0
        print(f"  {'ok  ' if ok else 'FAIL'} {name}")
        if not ok:
            bad += 1
            print("       expected:", "elaboration succeeds" if neighbour is None else
                  "refusal in the rogue body and successful legal neighbour")
            print("       got exit", code, ":", out.strip()[:400].replace("\n", "\n       "))
            if neighbour_code:
                print("       neighbour exit", neighbour_code, ":", neighbour_out.strip()[:400].replace("\n", "\n       "))
    print(f"sort fence: {len(PROBES) - bad}/{len(PROBES)} probes as expected")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
