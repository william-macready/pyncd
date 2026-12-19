#!/usr/bin/env python3
"""Gate: every LIVE mutation manifest (scripts/live-manifests.txt) still anchors on the current source.

Lean manifests: `mutation-manifest.sh --check` (schema, files, every `old` occurs exactly once; no build).
Python manifests (`*_python.json`, run by jax_emit/mutation_python_manifest.py, which has no
check mode): the same file/`old`-exactly-once test, done here. Lean manifests' located `expect` strings
(`File.lean:LINE:COL`, with or without `: Kind`) are also checked against the current tree (`check_expects`). History manifests (every other
`papers/**/*mutations*.json`) are not examined. Exit 1 on any failure.

Usage: check-live-manifests.py [repo-root]   (default: two levels above this script)
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import live_manifests  # noqa: E402


def check_python(repo: Path, manifest: Path) -> list[str]:
    jax = repo / "leanncd/jax_emit"
    errs = []
    for i, e in enumerate(json.loads(manifest.read_text())):
        f = jax / e["file"]
        if not f.is_file():
            errs.append(f"entry {i} ({e['label']}): no such file {e['file']}")
        elif (n := f.read_text().count(e["old"])) != 1:
            errs.append(f"entry {i} ({e['label']}): old-string occurs {n} times in {e['file']} (expected 1)")
    return errs


LOCATED = re.compile(r"([A-Za-z0-9_./]+\.lean):(\d+):(\d+)(?:: (\S+))?")


def check_expects(repo: Path, manifest: Path) -> list[str]:
    """Every located `expect` (`File.lean:LINE:COL`, optionally `: Kind`) must point at a real spot in the CURRENT tree.

    `mutation-manifest.sh --check` ignores `expect`, so a line shift (an edit above a guard) used to leave a manifest
    green here yet unable to see its mutant fail. Static test, no build: the file resolves uniquely by path suffix among
    tracked leanncd sources, the line exists, a `COL = 0` failure sits on the first line of a command (not blank,
    indented or a comment), and a `COL = 0` `Expression` failure (a failing `#guard`) on a `#guard` line. Necessary, not
    sufficient: a line that shifted onto a NEIGHBOURING command passes (f32c Q11/Q12 did), prose `expect` strings are not
    examined, and a mutant killed UPSTREAM of the expected test (its build never reaches that file) is invisible here;
    only `mutation-manifest.sh` proves an entry. A mutation that itself moves lines inside the guard's own file is not
    modelled."""
    ls = subprocess.run(["git", "-C", str(repo), "ls-files", "leanncd/*.lean"], capture_output=True, text=True)
    if ls.returncode != 0:
        return [f"cannot list tracked sources: {ls.stderr.strip()}"]
    tracked = ls.stdout.split()
    errs = []
    for i, e in enumerate(json.loads(manifest.read_text())):
        for x in e.get("expect", []):
            for f, line, col, kind in LOCATED.findall(x):
                hits = [t for t in tracked if t == f or t.endswith("/" + f)]
                if len(hits) != 1:
                    errs.append(f"entry {i} ({e['label']}): expect `{f}` resolves to {len(hits)} tracked files")
                    continue
                lines = (repo / hits[0]).read_text().splitlines()
                n = int(line)
                if not 1 <= n <= len(lines):
                    errs.append(f"entry {i} ({e['label']}): expect {f}:{line} is past the end ({len(lines)} lines)")
                elif int(col) == 0 and kind == "Expression" and not lines[n - 1].startswith("#guard"):
                    errs.append(f"entry {i} ({e['label']}): expect {f}:{line}:0 is not a `#guard` line "
                                f"(found {lines[n - 1][:40]!r})")
                elif int(col) == 0 and (not lines[n - 1].strip() or lines[n - 1][0] in " \t"
                                        or lines[n - 1].startswith(("--", "/-", "-/"))):
                    errs.append(f"entry {i} ({e['label']}): expect {f}:{line}:0 is not the first line of a command "
                                f"(found {lines[n - 1][:40]!r})")
    return errs


def main() -> int:
    repo = Path(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]).resolve()
    live = live_manifests.load(repo)
    if live is None:
        print(f"no registry at {live_manifests.REGISTRY}", file=sys.stderr)
        return 2
    lean_dir = repo / "leanncd"
    failures = 0
    seen = set()
    for path, family in live:
        if path in seen:
            print(f"FAIL {path}: listed twice")
            failures += 1
            continue
        seen.add(path)
        m = repo / path
        if not m.is_file():
            print(f"FAIL {path}: not a file")
            failures += 1
        elif path.endswith("_python.json"):
            errs = check_python(repo, m)
        else:
            r = subprocess.run(["bash", str(lean_dir / "scripts/mutation-manifest.sh"), "--check", str(lean_dir), str(m)],
                               capture_output=True, text=True)
            errs = [] if r.returncode == 0 else (r.stdout + r.stderr).strip().splitlines()
            errs += check_expects(repo, m)
        if m.is_file():
            for e in errs:
                print(f"FAIL {path}: {e}")
            failures += bool(errs)
    history = [p for p in live_manifests.all_manifests(repo) if p not in seen]
    print(f"live manifests: {len(live)} listed, {len(live) - failures} green, {failures} failing; "
          f"{len(history)} history manifests not examined")
    return 1 if failures else 0


sys.exit(main())
