#!/usr/bin/env python3
"""Synthetic impact-selector checks; no builds or third-party dependencies."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

SCRIPT = Path(__file__).with_name("mutation-impact.py")


def main() -> int:
    with tempfile.TemporaryDirectory() as directory:
        repo = Path(directory)
        files = {
            "leanncd/lakefile.toml": '[[lean_lib]]\nname = "Core"\n\n'
                                    '[[lean_lib]]\nname = "JaxEmit"\nsrcDir = "jax_emit"\n'
                                    'globs = ["EvalPlanScatterSmoke"]\n\n'
                                    '[[lean_lib]]\nname = "GlobStar"\nsrcDir = "test"\n'
                                    'globs = ["Glob.*"]\n\n'
                                    '[[lean_lib]]\nname = "GlobPlus"\nsrcDir = "test"\n'
                                    'globs = ["Glob.+"]\n',
            "leanncd/Core/Leaf.lean": "",
            "leanncd/Core/User.lean": "import Core.Leaf\n",
            "leanncd/Core/Other.lean": "",
            "leanncd/test/Glob.lean": "",
            "leanncd/test/Glob/Child.lean": "",
            "leanncd/test/Glob/Nested/Child.lean": "",
            "leanncd/jax_emit/EvalPlanScatterSmoke.lean": "import Core.Leaf\n",
            "leanncd/jax_emit/evalplan_scatter_smoke.py": "import helper\n",
            "leanncd/jax_emit/helper.py": "",
            "leanncd/jax_emit/evalplan_affine_runtime.py": "",
            "papers/test_mutations.json": json.dumps([
                {"label": "dependent", "file": "Core/User.lean", "targets": ["+Core.User"]},
                {"label": "independent", "file": "Core/Other.lean", "targets": ["Core.Other"]},
                {"label": "unresolved", "file": "Core/User.lean", "targets": ["Core.User"],
                 "expect": ["missing/Ghost.lean:1:2"]},
            ]),
            "papers/test_mutations_python.json": json.dumps([
                {"label": "python", "file": "evalplan_affine_runtime.py", "runs": ["float64"]},
            ]),
        }
        for name, content in files.items():
            path = repo / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
        subprocess.run(["/usr/bin/git", "-C", str(repo), "init", "-q"], check=True)
        subprocess.run(["/usr/bin/git", "-C", str(repo), "add", "leanncd", "papers"], check=True)

        def run(*paths):
            p = subprocess.run([sys.executable, str(SCRIPT), "--repo", str(repo), "--files", *paths],
                               capture_output=True, text=True)
            assert p.returncode == 0, p.stdout + p.stderr
            return p.stdout.splitlines()

        lines = run("leanncd/Core/Leaf.lean")
        assert "IMPACTED lean papers/test_mutations.json dependent" in lines, lines
        assert not any("IMPACTED lean" in x and "independent" in x for x in lines), lines
        assert any(x.startswith("UNKNOWN papers/test_mutations.json unresolved unresolved_locator:") for x in lines), lines
        assert lines[-1] == "SUMMARY lean 1/3 python 1/1 unknown 1 unmatched 0", lines
        lines = run("leanncd/lakefile.toml")
        assert "IMPACTED lean papers/test_mutations.json dependent independent unresolved" in lines, lines
        assert lines[-1] == "SUMMARY lean 3/3 python 0/1 unknown 1 unmatched 0", lines
        lines = run("papers/test_mutations.json")
        assert "IMPACTED lean papers/test_mutations.json dependent independent unresolved" in lines, lines
        lines = run("leanncd/jax_emit/evalplan_scatter_smoke.py")
        assert "IMPACTED python papers/test_mutations_python.json python" in lines, lines
        lines = run("leanncd/jax_emit/helper.py")
        assert "IMPACTED python papers/test_mutations_python.json python" in lines, lines
        lines = run("leanncd/Core/Other.lean")
        assert "IMPACTED lean papers/test_mutations.json independent" in lines, lines
        lines = run("leanncd/jax_emit/EvalPlanScatterSmoke.lean")
        assert "IMPACTED python papers/test_mutations_python.json python" in lines, lines
        (repo / "leanncd/Core/Other.lean").write_text("import Batteries.Tactic.OpenPrivate\n")
        lines = run("leanncd/Core/Other.lean")
        assert not any(x.startswith("UNKNOWN papers/test_mutations.json independent ") for x in lines), (
            "Batteries import must not be UNKNOWN", lines
        )
        assert "IMPACTED lean papers/test_mutations.json independent" in lines, lines
        print("Batteries import: no UNKNOWN")
        # A runner script or an uncovered module selects nothing; it must not look like a docs-only change.
        for name in ("leanncd/scripts/runner.sh", "leanncd/Core/Uncovered.lean"):
            lines = run(name)
            assert f"UNMATCHED {name}" in lines, (name, lines)
            assert lines[-1].endswith("unmatched 1"), (name, lines)
        lines = run("leanncd/docs/notes.md", "leanncd/lakefile.toml", "papers/test_mutations.json")
        assert not any(x.startswith("UNMATCHED") for x in lines), ("docs/config/manifest are matched", lines)
        lines = run("leanncd/Core/Leaf.lean", "leanncd/scripts/runner.sh")
        assert lines[-1].endswith("unmatched 1") and "UNMATCHED leanncd/Core/Leaf.lean" not in lines, lines
        print("unmatched files: reported, docs/config/manifests/covered files are not")
        manifest = repo / "papers/glob_mutations.json"
        manifest.write_text(json.dumps([
            {"label": "star", "file": "Core/Other.lean", "targets": ["GlobStar"]},
            {"label": "plus", "file": "Core/Other.lean", "targets": ["GlobPlus"]},
        ]))
        subprocess.run(["/usr/bin/git", "-C", str(repo), "add", "papers/glob_mutations.json"], check=True)
        for path, labels in (
            ("leanncd/test/Glob.lean", "star"),
            ("leanncd/test/Glob/Child.lean", "plus star"),
            ("leanncd/test/Glob/Nested/Child.lean", "plus star"),
        ):
            lines = run(path)
            assert f"IMPACTED lean papers/glob_mutations.json {labels}" in lines, (path, lines)
            assert not any(x.startswith("UNKNOWN papers/glob_mutations.json ") for x in lines), lines
        root = repo / "leanncd/test/Glob.lean"
        root.unlink()
        lines = run("leanncd/test/Glob/Child.lean")
        assert "IMPACTED lean papers/glob_mutations.json plus" in lines, lines
        assert "UNKNOWN papers/glob_mutations.json star unresolved_module:Glob" in lines, lines
        assert not any(x.startswith("UNKNOWN papers/glob_mutations.json plus ") for x in lines), lines
        root.write_text("")
        print("Lake library globs: .* includes root, .+ excludes root; both include nested submodules")
        print("rootless globs: .+ resolves submodules, .* reports the missing root as UNKNOWN")
        # D8: with a live-manifest registry, an unlisted manifest is history and is never selected.
        reg = repo / "leanncd/scripts/live-manifests.txt"
        reg.parent.mkdir(parents=True, exist_ok=True)
        reg.write_text("papers/test_mutations_python.json | jax\n")
        lines = run("leanncd/Core/Leaf.lean", "leanncd/jax_emit/evalplan_affine_runtime.py")
        assert not any("test_mutations.json" in x for x in lines), ("history manifest selected", lines)
        assert "IMPACTED python papers/test_mutations_python.json python" in lines, lines
        print("live registry: unlisted (history) manifests are not selected")
    print("mutation-impact selftest: PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
