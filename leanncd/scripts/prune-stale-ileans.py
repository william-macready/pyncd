#!/usr/bin/env python3
"""Rewrite `.ilean` files written by an older Lean, so the editor's Lean server can start.

After a toolchain bump the cache holds files in the previous index format (`"version":5`) next to the new ones, and the
server dies on the first old one ("Failed to load ilean ...: references: array expected", "will not be restarted").
`prepare-worktree.sh` runs this over the `.lake` it rsyncs; run it by hand in the primary after a bump.

Stale = the file does not end in `"version":<n>}` for the `n` the toolchain's own `Init/Prelude.ilean` ends in. A stale
file becomes an empty index of that version, never a deletion: lake keeps the olean, hash and trace beside it, so
nothing is rebuilt and the module merely lacks hover data until it is.

Usage: prune-stale-ileans.py <leanncd-dir>
"""
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

VERSION_TAIL = re.compile(rb'"version":(\d+)\}\s*$')


def file_version(path: Path):
    """The index version a file ends with, or None when it does not end in `"version":<n>}`."""
    with path.open("rb") as f:
        f.seek(0, 2)
        f.seek(max(0, f.tell() - 64))
        m = VERSION_TAIL.search(f.read())
    return int(m.group(1)) if m else None


def main() -> int:
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    leanncd = Path(sys.argv[1])
    if not (leanncd / ".lake").is_dir():
        sys.exit(f"prune-stale-ileans: {leanncd}/.lake does not exist (wrong directory?)")
    lean = shutil.which("lean") or str(Path.home() / ".elan" / "bin" / "lean")
    prefix = subprocess.run([lean, "--print-prefix"], cwd=leanncd, capture_output=True, text=True, check=True).stdout.strip()
    expected = file_version(Path(prefix) / "lib" / "lean" / "Init" / "Prelude.ilean")
    if expected is None:
        sys.exit(f"prune-stale-ileans: cannot read the index version of {prefix}/lib/lean/Init/Prelude.ilean")
    stale = [p for p in (leanncd / ".lake").rglob("*.ilean") if p.is_file() and not p.is_symlink() and file_version(p) != expected]
    for p in stale:
        rel = p.as_posix().split("/lib/lean/", 1)[-1]   # `.../lib/lean/A/B.ilean` -> `A.B`; an empty index needs only a plausible name
        p.write_text(json.dumps({"decls": {}, "directImports": [], "module": rel[: -len(".ilean")].replace("/", "."),
                                 "references": [], "version": expected}, separators=(",", ":"), sort_keys=True))
    print(f"prune-stale-ileans: rewrote {len(stale)} stale ilean(s) as empty version-{expected} indexes")
    return 0


if __name__ == "__main__":
    sys.exit(main())
