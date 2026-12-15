#!/usr/bin/env python3
"""Gate: every LIVE mutation manifest (scripts/live-manifests.txt) still anchors on the current source.

Lean manifests: `mutation-manifest.sh --check` (schema, files, every `old` occurs exactly once; no build).
Python manifests (`*_python.json`, run by experiments/jax_bridge/mutation_python_manifest.py, which has no
check mode): the same file/`old`-exactly-once test, done here. History manifests (every other
`papers/**/*mutations*.json`) are not examined. Exit 1 on any failure.

Usage: check-live-manifests.py [repo-root]   (default: two levels above this script)
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import live_manifests  # noqa: E402


def check_python(repo: Path, manifest: Path) -> list[str]:
    jax = repo / "leanncd/experiments/jax_bridge"
    errs = []
    for i, e in enumerate(json.loads(manifest.read_text())):
        f = jax / e["file"]
        if not f.is_file():
            errs.append(f"entry {i} ({e['label']}): no such file {e['file']}")
        elif (n := f.read_text().count(e["old"])) != 1:
            errs.append(f"entry {i} ({e['label']}): old-string occurs {n} times in {e['file']} (expected 1)")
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
        if m.is_file():
            for e in errs:
                print(f"FAIL {path}: {e}")
            failures += bool(errs)
    history = [p for p in live_manifests.all_manifests(repo) if p not in seen]
    print(f"live manifests: {len(live)} listed, {len(live) - failures} green, {failures} failing; "
          f"{len(history)} history manifests not examined")
    return 1 if failures else 0


sys.exit(main())
