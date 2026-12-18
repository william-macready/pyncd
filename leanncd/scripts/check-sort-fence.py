#!/usr/bin/env python3
"""Negative probes for the `SortAlgebra` ownership fence (refactor program C1 / A5).

`LeanNCD/DSL/SortAlgebra.lean` is the one owner of "which semiring". The fence is a set of language refusals:
the tag type and the constructor are private, the four sorts are `@[irreducible]` constants (so a `match` or
`decide` cannot see through them), and `Ops` has no field defaults. Nothing but a test notices if one of those
is loosened, so each rogue snippet below is elaborated against the real owner and MUST be refused with the
stated message. Two positive controls must elaborate, so a probe cannot fail for an unrelated reason (a typo,
a missing import).

Not covered, by design: a comparison against a sort constant (`s == SortAlgebra.real`) compiles; the hygiene
lint's `sort-compare` rule counts those. Branching on `ops.display` is likewise a lint matter.

Usage: check-sort-fence.py [leanncd-dir]   (needs the built `LeanNCD.DSL.SortAlgebra` olean)
"""
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
HEAD = "import LeanNCD.DSL.SortAlgebra\nopen LeanNCD\n"

# (name, body, required substring of the refusal, or None for a positive control)
PROBES = [
    ("control: sorts compare and derive", "#guard SortAlgebra.maxPlus.isTropical && SortAlgebra.real != SortAlgebra.bool\n", None),
    ("control: Ops with every field", 'def o : SortAlgebra.Ops := { display := "x", stateAgg := .sum, destClass := .numeric, '
     'contraction := ⟨.mul, .one, .add, .zero⟩ }\n', None),
    ("match on a sort", "def f (s : SortAlgebra) : Nat := match s with | .maxPlus => 1 | _ => 0\n", "Dependent elimination failed"),
    ("match on a qualified sort constant", "def f (s : SortAlgebra) : Nat := match s with | SortAlgebra.maxPlus => 1 | _ => 0\n",
     "Invalid pattern"),
    ("anonymous constructor", "def g (t : Nat) : SortAlgebra := ⟨t⟩\n", "marked as private"),
    ("constructor by name", "def g : SortAlgebra := SortAlgebra.mk (nomatch ())\n", "Unknown constant"),
    ("structure update", "def g (s : SortAlgebra) : SortAlgebra := { s with }\n", "constructor for `SortAlgebra` is marked as private"),
    ("read the private tag", "def g (s : SortAlgebra) := s.tag\n", "Field `tag` from structure `LeanNCD.SortAlgebra` is private"),
    ("name the private tag type", "#check SortTag\n", "Unknown identifier"),
    ("decide about a sort constant", "example : SortAlgebra.maxPlus.isTropical = true := by decide\n", "failed to reduce"),
    ("Ops missing a field (a new field no sort fills)", 'def o : SortAlgebra.Ops := { display := "x", stateAgg := .sum, destClass := .numeric }\n',
     "Fields missing: `contraction`"),
]


def run(root, body):
    d = Path(tempfile.mkdtemp(prefix=".fence-probe-", dir=root))
    try:
        f = d / "Probe.lean"
        f.write_text(HEAD + body)
        p = subprocess.run(["bash", str(root / "scripts" / "lean-file.sh"), str(root), f.relative_to(root).as_posix()],
                           cwd=root, capture_output=True, text=True)
        return p.returncode, p.stdout + p.stderr
    finally:
        shutil.rmtree(d, ignore_errors=True)


def main(argv):
    root = Path(argv[0]).resolve() if argv else HERE.parent
    for stale in root.glob(".fence-probe-*"):  # left behind by an interrupted run
        shutil.rmtree(stale, ignore_errors=True)
    bad = 0
    for name, body, want in PROBES:
        code, out = run(root, body)
        if want is None:
            ok = code == 0
        else:
            ok = code != 0 and want.lower() in out.lower()
        print(f"  {'ok  ' if ok else 'FAIL'} {name}")
        if not ok:
            bad += 1
            print("       expected:", "elaboration succeeds" if want is None else f"refusal containing {want!r}")
            print("       got exit", code, ":", out.strip()[:400].replace("\n", "\n       "))
    print(f"sort fence: {len(PROBES) - bad}/{len(PROBES)} probes as expected")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
