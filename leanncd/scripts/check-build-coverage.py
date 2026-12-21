#!/usr/bin/env python3
"""Prove that every tracked .lean file under LeanNCD/, test/, jax_emit/, experiments/ and spikes/ is accounted for.

A file is accounted for iff it is (a) a root or glob target of a lean_lib in lakefile.toml, (b)
transitively imported from such a module, (c) a driver that jax_emit/check-lean-drivers.sh
runs (`run_driver NAME`), or (d) listed with a reason in scripts/build-coverage.allow.
Anything else is a file that no build would ever elaborate: it can rot silently. The check is exact in
both directions: a stale allow-list entry (file gone, or now covered by a lib) and a lakefile glob that
matches no file are errors too, so the table stays the single source of truth.
Nondefault specification libraries, including SemanticsSpec and its tests, are derived from that table too.

Usage: check-build-coverage.py [leanncd-dir]   (default: the directory above this script)
Exit status: 0 = every file accounted for; 1 = unexplained or stale entries; 2 = cannot run.
"""
from __future__ import annotations

import re
import subprocess
import sys
import tomllib
from pathlib import Path

SCAN_ROOTS = ("LeanNCD", "test", "jax_emit", "experiments", "spikes", "golden")
DRIVER_SCRIPT = "jax_emit/check-lean-drivers.sh"
DRIVER_RE = re.compile(r"^\s*run_driver\s+(\w+)", re.MULTILINE)
IMPORT_RE = re.compile(r"^import\s+(.+)$", re.MULTILINE)


def tracked_lean_files(root: Path) -> list[str]:
    out = subprocess.run(["git", "ls-files", "*.lean"], cwd=root, capture_output=True, text=True, check=True).stdout
    return sorted(p for p in out.splitlines() if p.split("/")[0] in SCAN_ROOTS or p == "LeanNCD.lean")


def module_of(path: str, src_dir: str) -> str | None:
    prefix = "" if src_dir in ("", ".") else src_dir.rstrip("/") + "/"
    if not path.startswith(prefix):
        return None
    return path[len(prefix):-len(".lean")].replace("/", ".")


def load_allow(path: Path) -> dict[str, str]:
    allow: dict[str, str] = {}
    if not path.exists():
        return allow
    for n, line in enumerate(path.read_text().splitlines(), 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        file, sep, reason = (s.strip() for s in line.partition("|"))
        if not sep or not reason:
            sys.exit(f"{path}:{n}: need 'path | reason', got {line!r}")
        allow[file] = reason
    return allow


def main() -> int:
    root = Path(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent).resolve()
    lake = tomllib.loads((root / "lakefile.toml").read_text())
    files = tracked_lean_files(root)
    fileset = set(files)
    libs = lake.get("lean_lib", [])
    default_targets = set(lake.get("defaultTargets", []))

    # module name -> file, per lib source dir (a module is resolved against every lib's srcDir)
    src_dirs = sorted({lib.get("srcDir", ".") for lib in libs})
    mod_to_file: dict[str, str] = {}
    for f in files:
        for sd in src_dirs:
            m = module_of(f, sd)
            if m is not None:
                mod_to_file.setdefault(m, f)

    errors: list[str] = []
    seeds: dict[str, str] = {}  # file -> the lib that names it
    for lib in libs:
        name, sd = lib["name"], lib.get("srcDir", ".")
        patterns = lib.get("globs") or lib.get("roots") or [name]
        for pat in patterns:
            if pat.endswith(".+") or pat.endswith(".*"):
                base = pat[:-2]
                hits = [f for f in files if (m := module_of(f, sd)) is not None
                        and (m.startswith(base + ".") or (pat.endswith(".*") and m == base))]
            else:
                f = next((f for f in files if module_of(f, sd) == pat), None)
                hits = [f] if f else []
            if not hits:
                errors.append(f"lib {name}: glob/root {pat!r} matches no tracked file")
            for f in hits:
                seeds.setdefault(f, name)

    # transitive closure over local imports
    reached: dict[str, str] = {}
    stack = list(seeds)
    while stack:
        f = stack.pop()
        for line in IMPORT_RE.findall((root / f).read_text()):
            for imp in line.split("--")[0].split():
                g = mod_to_file.get(imp)
                if g and g not in reached and g not in seeds:
                    reached[g] = f
                    stack.append(g)

    drivers: dict[str, str] = {}
    script = root / DRIVER_SCRIPT
    if script.exists():
        for name in DRIVER_RE.findall(script.read_text()):
            f = f"{DRIVER_SCRIPT.rsplit('/', 1)[0]}/{name}.lean"
            if f in fileset:
                drivers[f] = name
            else:
                errors.append(f"{DRIVER_SCRIPT} runs {name!r} but {f} is not a tracked file")

    allow = load_allow(root / "scripts" / "build-coverage.allow")
    unexplained = [f for f in files if f not in seeds and f not in reached and f not in drivers and f not in allow]
    for f in allow:
        if f not in fileset:
            errors.append(f"allow-list entry {f!r} is not a tracked file")
        elif f in seeds or f in reached or f in drivers:
            errors.append(f"allow-list entry {f!r} is already built or run by a driver script: remove it")
    errors += [f"not built, imported or allow-listed: {f}" for f in unexplained]

    print(f"{len(files)} tracked .lean files: {len(seeds)} named by a lib, {len(reached)} imported only, "
          f"{len(drivers)} run by check-lean-drivers.sh, {len(allow)} allow-listed, {len(unexplained)} unexplained")
    for lib in libs:
        n = sum(1 for lb in seeds.values() if lb == lib["name"])
        print(f"  lib {lib['name']:<28} {'default ' if lib['name'] in default_targets else 'gated   '} {n} files")
    for e in errors:
        print("ERROR:", e)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
