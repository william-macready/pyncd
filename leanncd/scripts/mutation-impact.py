#!/usr/bin/env python3
"""Advisory mutation impact report: never runs mutations or skips any gate."""
from __future__ import annotations

import argparse
from functools import cache
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parent))
import live_manifests  # noqa: E402

EXTERNAL = {"Mathlib", "Lean", "Std", "LSpec", "Init", "Batteries"}
LOCATOR = re.compile(r"([A-Za-z0-9_./]+\.lean):\d+:\d+")
LEAN_IMPORT = re.compile(r"^import\s+([^\n]+)", re.MULTILINE)
PY_IMPORT = re.compile(r"^\s*(?:from\s+\.?([\w.]+)\s+import|import\s+([^\n#;]+))", re.MULTILINE)
CONFIG = {"leanncd/lakefile.toml", "leanncd/lean-toolchain", "leanncd/lake-manifest.json"}


class Unknown(ValueError):
    """A dependency could not be resolved; the entry must still be run."""


class Dependencies:
    def __init__(self, repo: Path):
        self.repo = repo
        self.lean = repo / "leanncd"
        self.jax = self.lean / "experiments/jax_bridge"
        self.tracked = set(self.git("ls-files", "-z").split("\0")) - {""}
        self.libs = tomllib.loads((self.lean / "lakefile.toml").read_text())["lean_lib"]

    def git(self, *args: str) -> str:
        return subprocess.check_output(
            ["/usr/bin/git", "-C", str(self.repo), *args], text=True
        )

    def relative(self, path: Path) -> str:
        return path.relative_to(self.repo).as_posix()

    def require(self, path: Path) -> Path:
        if self.relative(path) not in self.tracked or not path.is_file():
            raise Unknown(f"unresolved_file:{self.relative(path)}")
        return path

    @cache
    def module(self, name: str) -> Path:
        for lib in self.libs:
            path = self.lean / lib.get("srcDir", "") / (name.replace(".", "/") + ".lean")
            if self.relative(path) in self.tracked and path.is_file():
                return path
        raise Unknown(f"unresolved_module:{name}")

    def target(self, name: str) -> set[Path]:
        # Lake's +Module syntax forces a module target; library targets build their globs.
        if name.startswith("+"):
            return {self.module(name[1:])}
        lib = next((lib for lib in self.libs if lib["name"] == name), None)
        if lib is None:
            return {self.module(name)}
        modules = lib.get("globs", [name])
        paths = set()
        for module in modules:
            if module.endswith(".*") or module.endswith(".+"):
                directory = self.lean / lib.get("srcDir", "") / module[:-2].replace(".", "/")
                paths.update(self.require(p) for p in directory.rglob("*.lean"))
                if module.endswith(".+"):
                    paths.add(self.module(module[:-2]))
            else:
                paths.add(self.module(module))
        if not paths:
            raise Unknown(f"empty_library:{name}")
        return paths

    def locator(self, suffix: str) -> set[Path]:
        suffix = suffix.removeprefix("./")
        paths = {self.repo / p for p in self.tracked if p == suffix or p.endswith("/" + suffix)}
        if not paths:
            raise Unknown(f"unresolved_locator:{suffix}")
        return {self.require(p) for p in paths}

    @cache
    def lean_imports(self, path: Path) -> frozenset[Path]:
        paths = set()
        for line in LEAN_IMPORT.findall(self.require(path).read_text()):
            for name in line.split("--", 1)[0].split():
                if name.split(".", 1)[0] not in EXTERNAL:
                    paths.add(self.module(name))
        return frozenset(paths)

    @cache
    def lean_closure(self, path: Path) -> frozenset[Path]:
        visited = set()
        pending = [path]
        while pending:
            source = pending.pop()
            if source not in visited:
                visited.add(source)
                pending.extend(self.lean_imports(source) - visited)
        return frozenset(visited)

    @cache
    def python_imports(self, path: Path) -> frozenset[Path]:
        paths = set()
        for from_name, imports in PY_IMPORT.findall(self.require(path).read_text()):
            names = [from_name] if from_name else [x.strip().split()[0] for x in imports.split(",") if x.strip()]
            for name in names:
                sibling = self.jax / (name.split(".", 1)[0] + ".py")
                if sibling.is_file() or self.relative(sibling) in self.tracked:
                    paths.add(self.require(sibling))
        return frozenset(paths)

    def python_closure(self, path: Path) -> set[Path]:
        visited = set()
        pending = [path]
        while pending:
            source = pending.pop()
            if source not in visited:
                visited.add(self.require(source))
                pending.extend(self.python_imports(source) - visited)
        return visited

    def entry(self, entry: dict, kind: str) -> set[str]:
        if kind == "lean":
            seeds = {self.require(self.lean / entry["file"])}
            for expect in entry.get("expect", []):
                for suffix in LOCATOR.findall(expect):
                    seeds.update(self.locator(suffix))
            for target in entry["targets"]:
                seeds.update(self.target(target))
            paths = set()
        else:
            verifier = entry.get("verifier", "evalplan_scatter_smoke")
            paths = {self.require(self.jax / entry["file"]),
                     self.require(self.jax / "evalplan_affine_runtime.py")}
            paths.update(self.python_closure(self.jax / (verifier + ".py")))
            if verifier.startswith("evalplan_nonlin_"):
                drivers = {"EvalPlanNonlinSmoke.lean"}
            elif verifier == "evalplan_scatter_smoke":
                drivers = {"EvalPlanScatterSmoke.lean"}
            elif verifier == "evalplan_maxplus_smoke":
                runner = self.require(self.jax / "run-evalplan-maxplus.py")
                paths.add(runner)
                drivers = {"EvalPlanMaxPlusSmoke.lean"}
                drivers.update(re.findall(r"""["']([A-Za-z0-9_]+\.lean)["']""", runner.read_text()))
            else:
                raise Unknown(f"unknown_generator:{verifier}")
            seeds = {self.require(self.jax / driver) for driver in drivers}
        for seed in seeds:
            paths.update(self.lean_closure(seed))
        return {self.relative(path) for path in paths}


def report(repo: Path, changed: set[str]) -> list[str]:
    deps = Dependencies(repo)
    impacted = {}
    unknown = []
    covered = set()
    manifests = set()
    totals = {"lean": 0, "python": 0}
    counts = {"lean": 0, "python": 0}
    live = live_manifests.load(repo)  # None (no registry, e.g. a synthetic test repo): every manifest counts
    paths = (sorted(repo / p for p, _ in live) if live is not None
             else sorted((repo / "papers").rglob("*mutations*.json")))
    for manifest in paths:
        entries = json.loads(manifest.read_text())
        if not isinstance(entries, list):
            continue
        path = manifest.relative_to(repo).as_posix()
        manifests.add(path)
        for entry in entries:
            kind = "lean" if "targets" in entry else "python" if "runs" in entry else None
            if kind is None:
                continue
            totals[kind] += 1
            force = path in changed or (kind == "lean" and bool(CONFIG & changed))
            try:
                depends = deps.entry(entry, kind)
                covered |= depends
                selected = bool(depends & changed) or force
            except Unknown as error:
                unknown.append(f"UNKNOWN {path} {entry['label']} {error}")
                selected = force
            if selected:
                counts[kind] += 1
                label = entry["label"].split()[0] if kind == "lean" else entry["label"]
                impacted.setdefault((kind, path), []).append(label)
    lines = [f"IMPACTED {kind} {path} {' '.join(sorted(labels))}"
             for (kind, path), labels in sorted(impacted.items())]
    lines.extend(sorted(unknown))
    # A changed non-doc file that no entry depends on (a runner script, an uncovered module) selects
    # nothing, which would otherwise read like the all-clear a docs-only change gets.
    unmatched = sorted(p for p in changed
                       if p not in covered and p not in manifests and p not in CONFIG
                       and not p.endswith(".md"))
    lines.extend(f"UNMATCHED {p}" for p in unmatched)
    lines.append(f"SUMMARY lean {counts['lean']}/{totals['lean']} "
                 f"python {counts['python']}/{totals['python']} unknown {len(unknown)} "
                 f"unmatched {len(unmatched)}")
    return lines


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--since")
    parser.add_argument("--files", nargs="*", default=[])
    args = parser.parse_args()
    repo = args.repo.resolve()
    if args.since:
        files = subprocess.check_output(
            ["/usr/bin/git", "-C", str(repo), "diff", "--name-only", args.since, "-z"],
            text=True,
        ).split("\0")
    else:
        files = args.files
    try:
        changed = {(repo / path).resolve().relative_to(repo).as_posix() for path in files if path}
    except ValueError as error:
        parser.error(str(error))
    print("\n".join(report(repo, changed)))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
