#!/usr/bin/env python3
"""Gate: every LIVE mutation manifest (scripts/live-manifests.txt) still anchors on the current source.

Lean manifests: `mutation-manifest.sh --check` (schema, files, every `old` occurs exactly once; no build).
Python manifests (`*_python.json`, run by jax_emit/mutation_python_manifest.py, which has no
check mode): the same file/`old`-exactly-once test, done here. Lean manifests' located `expect` strings
(`File.lean:LINE:COL`, with or without `: Kind`) are checked against source-line pins, including
nonzero columns. History manifests (every other
`papers/**/*mutations*.json`) are not examined. Exit 1 on any failure.

Usage: check-live-manifests.py [--update-expects] [repo-root]
Refresh pins only after reviewing changed locators and rerunning affected mutants.
"""
from __future__ import annotations

import argparse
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
PINS = "leanncd/scripts/live-expects.json"


def check_expects(repo: Path, manifest: Path, pins: dict[str, str] | None,
                  observed: dict[str, str]) -> list[str]:
    """Validate locations and pin their original lines, not merely command-shaped neighbours.

    Columns count Unicode characters, with end-of-line positions permitted. Pins are scoped by
    entry label and locator; a new locator requires explicit refresh. Identical source lines,
    prose expectations and line movement caused by the mutation itself still require mutant runs.
    """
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
                    errs.append(f"entry {i} ({e['label']}): expect {f}: line {line} outside 1..{len(lines)}")
                    continue
                source = lines[n - 1]
                if int(col) > len(source):
                    errs.append(f"entry {i} ({e['label']}): expect {f}:{line}: column {col} "
                                f"outside 0..{len(source)}")
                elif int(col) == 0 and kind == "Expression" and not lines[n - 1].startswith("#guard"):
                    errs.append(f"entry {i} ({e['label']}): expect {f}:{line}:0 is not a `#guard` line "
                                f"(found {lines[n - 1][:40]!r})")
                elif int(col) == 0 and (not lines[n - 1].strip() or lines[n - 1][0] in " \t"
                                        or lines[n - 1].startswith(("--", "/-", "-/"))):
                    errs.append(f"entry {i} ({e['label']}): expect {f}:{line}:0 is not the first line of a command "
                                f"(found {lines[n - 1][:40]!r})")
                key = f"{e['label']} @ {f}:{line}:{col}"
                observed[key] = source
                if pins is not None:
                    if key not in pins:
                        errs.append(f"entry {i} ({e['label']}): missing source pin for {f}:{line}:{col}")
                    elif pins[key] != source:
                        errs.append(f"entry {i} ({e['label']}): source line changed at {f}:{line}:{col}; "
                                    "review/re-anchor and rerun the mutant before --update-expects")
    if pins is not None:
        for key in sorted(pins.keys() - observed.keys()):
            errs.append(f"stale source pin: {key}")
    return errs


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update-expects", action="store_true")
    parser.add_argument("repo", nargs="?", type=Path, default=Path(__file__).resolve().parents[2])
    args = parser.parse_args()
    repo = args.repo.resolve()
    live = live_manifests.load(repo)
    if live is None:
        print(f"no registry at {live_manifests.REGISTRY}", file=sys.stderr)
        return 2
    lean_dir = repo / "leanncd"
    pins: dict[str, dict[str, str]] = {}
    if not args.update_expects:
        try:
            pins = json.loads((repo / PINS).read_text())
        except (OSError, UnicodeError, json.JSONDecodeError) as error:
            print(f"{PINS}: {error}; review locators, rerun affected mutants, then --update-expects",
                  file=sys.stderr)
            return 2
        if not isinstance(pins, dict) or any(
            not isinstance(path, str) or not isinstance(entries, dict)
            or any(not isinstance(k, str) or not isinstance(v, str) for k, v in entries.items())
            for path, entries in pins.items()
        ):
            print(f"{PINS}: expected manifest paths mapped to string/string source pins", file=sys.stderr)
            return 2
    observed: dict[str, dict[str, str]] = {}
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
            observed[path] = {}
            errs += check_expects(repo, m, None if args.update_expects else pins.get(path, {}),
                                  observed[path])
        if m.is_file():
            for e in errs:
                print(f"FAIL {path}: {e}")
            failures += bool(errs)
    history = [p for p in live_manifests.all_manifests(repo) if p not in seen]
    stale = pins.keys() - observed.keys()
    for path in sorted(stale):
        print(f"FAIL {PINS}: stale manifest pins for {path}")
    if stale:
        return 1
    if args.update_expects and not failures:
        try:
            (repo / PINS).write_text(json.dumps(observed, indent=2, ensure_ascii=False, sort_keys=True) + "\n")
        except OSError as error:
            print(f"{PINS}: cannot write source pins: {error}", file=sys.stderr)
            return 2
        print(f"source pins updated: {sum(map(len, observed.values()))} locations")
    print(f"live manifests: {len(live)} listed, {len(live) - failures} green, {failures} failing; "
          f"{len(history)} history manifests not examined")
    return 1 if failures else 0


sys.exit(main())
