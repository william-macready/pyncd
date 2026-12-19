#!/usr/bin/env python3
"""Neutralise `.ilean` files written by an older Lean, so the editor's Lean server can start (refactor program C10).

The Lean server's watchdog loads EVERY `.ilean` under the search path. After a toolchain bump the cache holds files in
the previous index format (`"version":5`, object-valued `references`) next to the new ones (`"version":6`), and the
server dies on the first old one with `Failed to load ilean ...: Lean.Server.Ilean.references: array expected` and
"will not be restarted". `prepare-worktree.sh` rsyncs such a cache into every worktree, so the fix belongs to the
step that creates it. This script is the ONE owner of the rule "which ileans are stale, and what a stale one becomes".

* Stale: the file does not end in `"version":<expected>}`. The expected version is the one the toolchain itself writes
  (its own `Init/Prelude.ilean`), so a future bump needs no edit here; `--expected N` overrides it.
* A stale file is REWRITTEN as an empty index of the expected version, never deleted: lake keeps the olean, hash and
  trace beside it, nothing is rebuilt, and the module merely has no hover/definition data until it is rebuilt.

Usage:
  prune-stale-ileans.py [--fix] [--expected N] <leanncd-dir>   check (exit 1 if any are stale), or rewrite them
  prune-stale-ileans.py --selftest                             plant stale files in a scratch tree and prove both modes
"""
import argparse
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

VERSION_TAIL = re.compile(rb'"version":(\d+)\}\s*$')
LIB_MARKER = "/lib/lean/"


def file_version(path: Path):
    """The index version a file ends with, or None when it does not end in `"version":<n>}`."""
    with path.open("rb") as f:
        f.seek(0, 2)
        size = f.tell()
        f.seek(max(0, size - 64))
        tail = f.read()
    m = VERSION_TAIL.search(tail)
    return int(m.group(1)) if m else None


def toolchain_version(leanncd: Path) -> int:
    """The version the project's own toolchain writes: read it off the toolchain's `Init/Prelude.ilean`."""
    lean = shutil.which("lean") or str(Path.home() / ".elan" / "bin" / "lean")
    try:
        prefix = subprocess.run([lean, "--print-prefix"], cwd=leanncd, capture_output=True, text=True,
                                check=True).stdout.strip()
    except (OSError, subprocess.CalledProcessError) as e:
        sys.exit(f"prune-stale-ileans: cannot ask `{lean}` for the toolchain prefix ({e}); pass --expected N")
    version = file_version(Path(prefix) / "lib" / "lean" / "Init" / "Prelude.ilean")
    if version is None:
        sys.exit(f"prune-stale-ileans: cannot read the index version of {prefix}/lib/lean/Init/Prelude.ilean")
    return version


def module_of(path: Path) -> str:
    """`.../lib/lean/A/B/C.ilean` -> `A.B.C` (an empty index only needs a plausible name)."""
    s = path.as_posix()
    rel = s.split(LIB_MARKER, 1)[1] if LIB_MARKER in s else path.name
    return rel[: -len(".ilean")].replace("/", ".")


def stale_ileans(lake: Path, expected: int):
    return sorted(p for p in lake.rglob("*.ilean") if p.is_file() and not p.is_symlink() and file_version(p) != expected)


def neutralise(path: Path, expected: int) -> None:
    path.write_text(json.dumps({"decls": {}, "directImports": [], "module": module_of(path), "references": [], "version": expected},
                               separators=(",", ":"), sort_keys=True))


def run(leanncd: Path, fix: bool, expected: int) -> int:
    if not (leanncd / ".lake").is_dir():
        sys.exit(f"prune-stale-ileans: {leanncd}/.lake does not exist (wrong directory?)")
    stale = stale_ileans(leanncd / ".lake", expected)
    if not stale:
        print(f"prune-stale-ileans: no stale ileans (all version {expected})")
        return 0
    if fix:
        for p in stale:
            neutralise(p, expected)
        print(f"prune-stale-ileans: rewrote {len(stale)} stale ilean(s) as empty version-{expected} indexes")
        return 0
    for p in stale[:20]:
        print(f"  stale: {p}")
    print(f"prune-stale-ileans: {len(stale)} stale ilean(s) (expected version {expected}); run with --fix")
    return 1


def selftest() -> int:
    ok = True
    with tempfile.TemporaryDirectory() as tmp:
        leanncd = Path(tmp)
        lib = leanncd / ".lake" / "packages" / "pkg" / ".lake" / "build" / "lib" / "lean" / "Pkg"
        lib.mkdir(parents=True)
        old, new, junk = lib / "Old.ilean", lib / "New.ilean", lib / "Junk.ilean"
        old.write_text('{"decls":{},"module":"Pkg.Old","references":{"c:x":{}},"version":5}')
        new.write_text('{"decls":{},"directImports":[],"module":"Pkg.New","references":[],"version":6}')
        junk.write_text("not json")
        new_before = new.read_bytes()
        checks = [
            ("check mode flags the old and unreadable files", run(leanncd, False, 6) == 1),
            ("check mode leaves them alone", file_version(old) == 5 and junk.read_text() == "not json"),
            ("fix mode succeeds", run(leanncd, True, 6) == 0),
            ("fix mode rewrites the old file as an empty v6 index",
             file_version(old) == 6 and json.loads(old.read_text())["references"] == [] and json.loads(old.read_text())["module"] == "Pkg.Old"),
            ("fix mode rewrites the unreadable file", file_version(junk) == 6),
            ("fix mode keeps the good file byte-identical", new.read_bytes() == new_before),
            ("a clean tree then passes the check", run(leanncd, False, 6) == 0),
        ]
        for name, passed in checks:
            print(f"  {'PASS' if passed else 'FAIL'}  {name}")
            ok &= passed
    print("selftest:", "OK" if ok else "FAILED")
    return 0 if ok else 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("leanncd", nargs="?", type=Path)
    ap.add_argument("--fix", action="store_true")
    ap.add_argument("--expected", type=int)
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    if args.selftest:
        return selftest()
    if args.leanncd is None:
        ap.error("the leanncd directory is required")
    expected = args.expected if args.expected is not None else toolchain_version(args.leanncd)
    return run(args.leanncd, args.fix, expected)


if __name__ == "__main__":
    sys.exit(main())
