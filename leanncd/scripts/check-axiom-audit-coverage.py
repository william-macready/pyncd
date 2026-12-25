#!/usr/bin/env python3
"""Every `test/Semantics/*.lean` module that declares a theorem is covered by `AxiomAuditTests`.

`#audit_axioms ns` only sees constants that are in the environment, so a theorem-bearing test module
is audited iff (a) `test/Semantics/AxiomAuditTests.lean` imports it and (b) every top-level namespace the
module opens lies under a namespace named by an `#audit_axioms` line there. Either gap leaves a `sorry`,
`native_decide` or new `axiom` in that module building with only a warning. `AxiomAudit.lean` itself is the
one exempt module: its `Demo` theorem is the audit's self-test.

Usage: check-axiom-audit-coverage.py [leanncd-dir] | --selftest. Exit: 0 = covered; 1 = a gap.
"""
from __future__ import annotations

import re
import runpy
import subprocess
import sys
import tempfile
from pathlib import Path

ledger_tools = runpy.run_path(str(Path(__file__).with_name("check-sorry-ledger.py")))

AUDIT = "test/Semantics/AxiomAuditTests.lean"
EXEMPT = {"test/Semantics/AxiomAudit.lean": "the audit's own self-test theorem"}
THEOREM_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|nonrec)\s+)*(?:theorem|lemma)\s", re.MULTILINE)
IMPORT_RE = re.compile(r"^import\s+(\S+)", re.MULTILINE)
AUDIT_RE = re.compile(r"^#audit_axioms\s+(\S+)", re.MULTILINE)
SCOPE_RE = re.compile(r"^(namespace|section|end)\b[ \t]*(\S*)", re.MULTILINE)


def top_namespaces(code: str) -> list[str]:
    """The full names of the namespaces opened while no other namespace is open."""
    stack: list[tuple[str, str]] = []
    found: list[str] = []
    for kind, name in SCOPE_RE.findall(code):
        if kind == "end":
            if stack:
                stack.pop()
        else:
            if kind == "namespace" and not any(k == "namespace" for k, _ in stack):
                found.append(name)
            stack.append((kind, name))
    return found


def under(ns: str, prefix: str) -> bool:
    return ns == prefix or ns.startswith(prefix + ".")


def check(root: Path) -> list[str]:
    strip = ledger_tools["strip_code"]
    audit = root / AUDIT
    if not audit.is_file():
        return [f"{AUDIT} is missing"]
    audit_code = strip(audit.read_text())
    imported = set(IMPORT_RE.findall(audit_code))
    prefixes = AUDIT_RE.findall(audit_code)
    errors: list[str] = []
    for f in ledger_tools["tracked"](root):
        if not f.startswith("test/Semantics/") or f.count("/") != 2 or f == AUDIT or f in EXEMPT:
            continue
        code = strip((root / f).read_text())
        if not THEOREM_RE.search(code):
            continue
        module = "Semantics." + f.rsplit("/", 1)[1][:-len(".lean")]
        if module not in imported:
            errors.append(f"{f} declares a theorem but {AUDIT} does not import {module}")
            continue
        namespaces = top_namespaces(code)
        if not namespaces:
            errors.append(f"{f} declares a theorem outside any namespace: add `#audit_axioms <name>` lines for it")
        for ns in namespaces:
            if not any(under(ns, p) for p in prefixes):
                errors.append(f"{f} opens namespace {ns}, which no `#audit_axioms` line in {AUDIT} covers")
    return errors


def selftest() -> int:
    env = ledger_tools["git_env"]()
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        files = {
            AUDIT: "import Semantics.AxiomAudit\nimport Semantics.A\n#audit_axioms LeanNCD.Semantics\n",
            "test/Semantics/AxiomAudit.lean": "theorem demo : True := trivial\n",
            "test/Semantics/A.lean": "namespace LeanNCD.Semantics.AFixtures\ntheorem t : True := trivial\nend LeanNCD.Semantics.AFixtures\n",
            "test/Semantics/B.lean": "namespace B\ndef x := 1\nend B\n",
        }
        for name, text in files.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_text(text)
        subprocess.run(["git", "init", "-q"], cwd=root, env=env, check=True, capture_output=True)
        subprocess.run(["git", "add", "."], cwd=root, env=env, check=True, capture_output=True)
        assert check(root) == [], check(root)

        def expect(path: str, text: str, message: str) -> None:
            (root / path).write_text(text)
            errors = check(root)
            assert any(message in e for e in errors), (message, errors)
            (root / path).write_text(files[path])

        # a theorem in a module the audit does not import
        expect("test/Semantics/B.lean", "namespace B\ntheorem t : True := trivial\nend B\n", "does not import Semantics.B")
        # a commented-out theorem is not a declaration
        (root / "test/Semantics/B.lean").write_text("/- theorem t : True := trivial -/\n")
        assert check(root) == [], check(root)
        (root / "test/Semantics/B.lean").write_text(files["test/Semantics/B.lean"])
        # imported, but its namespace lies outside every audited prefix
        expect("test/Semantics/A.lean", "namespace Other\ntheorem t : True := trivial\nend Other\n", "no `#audit_axioms` line")
        # a nested namespace inherits its parent; a theorem outside any namespace is refused
        (root / "test/Semantics/A.lean").write_text(
            "namespace LeanNCD.Semantics\nnamespace V4\ntheorem t : True := trivial\nend V4\nend LeanNCD.Semantics\n")
        assert check(root) == [], check(root)
        expect("test/Semantics/A.lean", "private theorem t : True := trivial\n", "outside any namespace")
        # the audit's own imports must name every module: dropping the import is caught
        (root / AUDIT).write_text("import Semantics.AxiomAudit\n#audit_axioms LeanNCD.Semantics\n")
        assert any("does not import Semantics.A" in e for e in check(root)), check(root)
    print("check-axiom-audit-coverage selftest: PASSED")
    return 0


def main() -> int:
    if len(sys.argv) > 1 and sys.argv[1] == "--selftest":
        return selftest()
    root = (Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent).resolve()
    errors = check(root)
    for e in errors:
        print("ERROR:", e)
    if not errors:
        print(f"axiom audit coverage OK: every theorem-bearing test/Semantics module is imported and under an audited namespace")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
