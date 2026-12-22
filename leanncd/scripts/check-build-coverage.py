#!/usr/bin/env python3
"""Prove that every tracked .lean file under LeanNCD/, test/, jax_emit/, experiments/ and spikes/ is accounted for.

A file is accounted for iff it is (a) a root or glob target of a lean_lib in lakefile.toml, (b)
transitively imported from such a module, (c) a driver that jax_emit/check-lean-drivers.sh
runs (`run_driver NAME`), or (d) listed with a reason in scripts/build-coverage.allow.
Anything else is a file that no build would ever elaborate: it can rot silently. The check is exact in
both directions: a stale allow-list entry (file gone, or now covered by a lib) and a lakefile glob that
matches no file are errors too, so the table stays the single source of truth.
Nondefault specification libraries, including SemanticsSpec and its tests, are derived from that table too.
Default import closures must not reach files named by nondefault libraries.
With --gate, validate the actual Lake target arguments: full requires every library; fast requires
every library sharing a source tree with a default library. No second library registry is used.

Usage: check-build-coverage.py [leanncd-dir] [--gate fast|full --targets TARGET ...] | --selftest
The default directory is above this script. Exit: 0 = checks pass; 1 = violations; 2 = invalid arguments.
"""
from __future__ import annotations

import argparse
import re
import runpy
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

ledger_tools = runpy.run_path(str(Path(__file__).with_name("check-sorry-ledger.py")))

SCAN_ROOTS = ("LeanNCD", "test", "jax_emit", "experiments", "spikes", "golden")
DRIVER_SCRIPT = "jax_emit/check-lean-drivers.sh"
DRIVER_RE = re.compile(r"^\s*run_driver\s+(\w+)", re.MULTILINE)
IMPORT_RE = re.compile(r"^\s*import\s+(.+)$", re.MULTILINE)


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


def import_closure(root: Path, seeds: set[str], mod_to_file: dict[str, str]) -> dict[str, str]:
    reached: dict[str, str] = {}
    stack = list(seeds)
    while stack:
        f = stack.pop()
        for line in IMPORT_RE.findall(ledger_tools["strip_code"]((root / f).read_text())):
            for imp in line.split():
                g = mod_to_file.get(imp)
                if g and g not in reached and g not in seeds:
                    reached[g] = f
                    stack.append(g)
    return reached


def selftest() -> int:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        config = (
            'defaultTargets = ["LeanNCD", "Tests"]\n'
            '[[lean_lib]]\nname = "LeanNCD"\n'
            '[[lean_lib]]\nname = "Tests"\nsrcDir = "test"\nglobs = ["Example"]\n'
            '[[lean_lib]]\nname = "ModelSpec"\nglobs = ["LeanNCD.Model.*"]\n'
            '[[lean_lib]]\nname = "ModelSpecTests"\nsrcDir = "test"\nglobs = ["Model.Test"]\n'
            '[[lean_lib]]\nname = "Research"\nsrcDir = "experiments"\nglobs = ["Research"]\n'
        )
        files = {
            "lakefile.toml": config,
            "LeanNCD.lean": "import LeanNCD.A\n",
            "LeanNCD/A.lean": "",
            "LeanNCD/Model.lean": "import LeanNCD.Model.Expr\n",
            "LeanNCD/Model/Expr.lean": "",
            "test/Example.lean": "import LeanNCD.A\n",
            "test/Model/Test.lean": "import LeanNCD.Model\nimport LeanNCD.A\n",
            "experiments/Research.lean": "import Model.Test\n",
        }
        for name, text in files.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        env = ledger_tools["git_env"]()
        subprocess.run(["git", "init", "-q"], cwd=root, env=env, check=True, capture_output=True)
        subprocess.run(["git", "add", "."], cwd=root, env=env, check=True, capture_output=True)

        def check(*args: str, expected: int = 0, message: str = "") -> None:
            result = subprocess.run(
                [sys.executable, "-I", str(Path(__file__).resolve()), str(root), *args],
                env=env, capture_output=True, text=True,
            )
            output = result.stdout + result.stderr
            assert result.returncode == expected, output
            assert message in output, output

        check()
        for path, text, library, imported in (
            ("LeanNCD.lean", "import LeanNCD.Model\n", "ModelSpec", "LeanNCD/Model.lean"),
            ("LeanNCD/A.lean", "  import LeanNCD.Model\n", "ModelSpec", "LeanNCD/Model.lean"),
            ("test/Example.lean", "import Model.Test\n", "ModelSpecTests", "test/Model/Test.lean"),
        ):
            (root / path).write_text(text)
            check(expected=1, message=f"default targets reach gated library {library}: {imported}")
            (root / path).write_text(files[path])
        (root / "lakefile.toml").write_text(config.replace('globs = ["Example"]', 'globs = ["Example", "Model.Test"]'))
        check(expected=1, message="default targets reach gated library ModelSpecTests: test/Model/Test.lean")
        (root / "lakefile.toml").write_text(config)
        (root / "LeanNCD/A.lean").write_text(
            '/-\nimport LeanNCD.Model\n/- nested -/\n-/\ndef note := "\nimport LeanNCD.Model\n"\n'
        )
        check()
        (root / "LeanNCD/A.lean").write_text(files["LeanNCD/A.lean"])
        print("default isolation: direct/transitive/test imports and overlapping globs rejected; comments/strings accepted")

        fast = ["LeanNCD", "Tests", "ModelSpec", "ModelSpecTests"]
        full = [*fast, "Research"]
        check("--gate", "fast", "--targets", *fast)
        check("--gate", "full", "--targets", *full)
        for mode, targets in (("fast", fast), ("full", full)):
            for missing in targets:
                check("--gate", mode, "--targets", *(x for x in targets if x != missing),
                      expected=1, message=f"{mode} gate missing library targets: {missing}")
        print("gate targets: every required omission rejected; separate research tree optional only in fast mode")
    print("check-build-coverage selftest: PASSED")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, nargs="?", default=Path(__file__).resolve().parent.parent)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--selftest", action="store_true")
    mode.add_argument("--gate", choices=("fast", "full"))
    parser.add_argument("--targets", nargs="+")
    args = parser.parse_args()
    if (args.gate is None) != (args.targets is None):
        parser.error("--gate and --targets must be supplied together")
    if args.selftest:
        return selftest()
    root = args.root.resolve()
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
    if args.gate:
        default_dirs = {Path(lib.get("srcDir", ".")) for lib in libs if lib["name"] in default_targets}
        required = {lib["name"] for lib in libs
                    if args.gate == "full" or Path(lib.get("srcDir", ".")) in default_dirs}
        missing = sorted((required | default_targets) - set(args.targets))
        if missing:
            errors.append(f"{args.gate} gate missing library targets: {', '.join(missing)}")

    seeds: dict[str, str] = {}  # file -> the lib that names it
    default_seeds: set[str] = set()
    gated_seeds: dict[str, str] = {}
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
                if name in default_targets:
                    default_seeds.add(f)
                else:
                    gated_seeds.setdefault(f, name)

    reached = import_closure(root, set(seeds), mod_to_file)
    default_reached = default_seeds | import_closure(root, default_seeds, mod_to_file).keys()
    leaks = sorted(default_reached & gated_seeds.keys())
    errors += [f"default targets reach gated library {gated_seeds[f]}: {f}" for f in leaks]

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
    print(f"default import closure: {len(default_reached)} files, {len(leaks)} gated")
    for e in errors:
        print("ERROR:", e)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
