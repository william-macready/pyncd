#!/usr/bin/env python3
"""Negative probes for the `SortAlgebra` ownership fence (refactor program C1 / A5).

`LeanNCD/DSL/SortAlgebra.lean` is the one owner of "which semiring". The fence is a set of language refusals:
the tag type and the constructor are private, the four sorts are `@[irreducible]` constants (so a `match` or
`decide` cannot see through them), and `Ops` has no field defaults. Nothing but a test notices if one of those
is loosened, so each rogue snippet must fail with errors located only in its body, not its shared
imports. Its nearest legal neighbour and the two positive controls must elaborate.

Not covered, by design: a comparison against a sort constant (`s == SortAlgebra.real`) compiles; the hygiene
lint's `sort-compare` rule counts those. Branching on `ops.display` is likewise a lint matter.

The same runner also checks the construction fence: every checked-evidence type whose constructor is
`private mk ::` (the checked plans, `PreparedPlan`, the JAX kernel/executable, `CheckedScheduledProgram`)
must refuse a structure update, which elaborates through the constructor, with an error that says the
constructor is private. Its legal neighbour is the identity on the same type. Making any constructor public
flips its probe.

Usage: check-sort-fence.py [leanncd-dir]   (needs the built oleans of the modules the probes import)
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


# (type, binders it needs). Every one is `structure T ... where private mk ::`.
PRIVATE_MK = [
    ("CheckedAssignPlan", ""),
    ("CheckedScatterPlan", ""),
    ("CheckedPointwisePlan", ""),
    ("CheckedAxiswisePlan", ""),
    ("CheckedPlanBlock", ""),
    ("CheckedScanPlan", ""),
    ("CheckedEvalPlan", ""),
    ("RequiredBindings", ""),
    ("PreparedPlan", ""),
    ("CheckedPreparedBindings", ""),
    ("JaxKernel e", "{e : ExecutionEvidence}"),
    ("JaxExecutable e", "{e : ExecutionEvidence}"),
    ("CheckedScheduledProgram", ""),
    ("PhysicalRouteProgram", ""),
]
# Owned by the sort group above, not this one.
OTHER_FENCE = {"SortAlgebra"}
PRIVATE_MK_DECL = re.compile(r"structure\s+(\w+)[^\n]*where\s+private\s+mk\s*::")
CONSTRUCTION_HEAD = (
    "".join(f"import LeanNCD.Eval.Plan.{m}\n"
            for m in ("Check", "Nonlin", "Block", "Scan", "EvalPlan", "Prepared", "Executable"))
    + "import LeanNCD.DSL.Pipeline.ScheduledValidation\nimport LeanNCD.DSL.Pipeline.RouteFragments\n"
    + "open LeanNCD LeanNCD.Eval.Plan\n")
CONSTRUCTION = [
    (f"private constructor: {ty.split()[0]}",
     f"def g {binders} (x : {ty}) : {ty} := {{ x with }}\n",
     f"def g {binders} (x : {ty}) : {ty} := x\n")
    for ty, binders in PRIVATE_MK
]

# (group label, shared imports, probes, text every refusal must contain)
GROUPS = [
    ("sort fence", HEAD, PROBES, None),
    ("construction fence", CONSTRUCTION_HEAD, CONSTRUCTION, "private"),
]


def run(root, head, body):
    with tempfile.TemporaryDirectory(prefix=".fence-probe-", dir=root) as d:
        f = Path(d) / "Probe.lean"
        f.write_text(head + body)
        relative = f.relative_to(root)
        p = subprocess.run(["bash", str(root / "scripts" / "lean-file.sh"), str(root), relative.as_posix()],
                           cwd=root, capture_output=True, text=True)
        return p.returncode, p.stdout + p.stderr, relative


def refused_in_body(code, output, relative, head, body, must_say):
    errors = list(ERROR.finditer(output))
    head_lines = head.count("\n")
    return code == 1 and bool(errors) and (must_say is None or must_say in output) and all(
        error["file"] is not None
        and Path(error["file"]) == relative
        and head_lines < int(error["line"]) <= head_lines + len(body.splitlines())
        for error in errors
    )


def main(argv):
    root = Path(argv[0]).resolve() if argv else HERE.parent
    failed = 0
    declared = {m[1] for f in (root / "LeanNCD").rglob("*.lean") for m in PRIVATE_MK_DECL.finditer(f.read_text())}
    probed = {ty.split()[0] for ty, _ in PRIVATE_MK}
    missing = declared - probed - OTHER_FENCE
    stale = probed - declared
    print(f"  {'FAIL' if missing or stale else 'ok  '} every `private mk ::` structure in LeanNCD/ is probed")
    if missing or stale:
        failed += 1
        print("       unprobed (add to PRIVATE_MK):", sorted(missing), " no longer private mk:", sorted(stale))
    for label, head, probes, must_say in GROUPS:
        bad = 0
        for name, body, neighbour in probes:
            code, out, path = run(root, head, body)
            ok = code == 0 if neighbour is None else refused_in_body(code, out, path, head, body, must_say)
            neighbour_code, neighbour_out = (0, "") if neighbour is None else run(root, head, neighbour)[:2]
            ok = ok and neighbour_code == 0
            print(f"  {'ok  ' if ok else 'FAIL'} {name}")
            if not ok:
                bad += 1
                print("       expected:", "elaboration succeeds" if neighbour is None else
                      "refusal in the rogue body and successful legal neighbour"
                      + (f" (refusal mentions {must_say!r})" if must_say else ""))
                print("       got exit", code, ":", out.strip()[:400].replace("\n", "\n       "))
                if neighbour_code:
                    print("       neighbour exit", neighbour_code, ":",
                          neighbour_out.strip()[:400].replace("\n", "\n       "))
        print(f"{label}: {len(probes) - bad}/{len(probes)} probes as expected")
        failed += bad
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
