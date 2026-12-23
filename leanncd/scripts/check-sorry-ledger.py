#!/usr/bin/env python3
"""Gate: every `sorry`/`admit` in a tracked Lean source is on the ledger (scripts/sorry.ledger), exactly.

`#audit_axioms` (test/Semantics/AxiomAudit.lean) sees only the namespaces it is pointed at, and a `sorry`
elsewhere builds with a warning nobody reads. This check is textual and covers every library at once: it strips
comments and string literals, counts the remaining `sorry` / `admit` tokens per file, and compares with the ledger
in BOTH directions, as the hygiene ratchet does for markers: a file whose count rises (new `sorry`) or is not listed
fails, and so does an entry whose count fell or whose file is gone (the ledger would silently overstate). Lowering a
count is therefore a deliberate edit of the ledger, with the reason line updated.

SORRY_INVENTORY.md carries `<!-- sorry-ledger-total: N -->`; N must equal the ledger's total, so the inventory cannot
drift from the ledger without this check failing.

Ledger format (`#` comments, blank lines ignored):  path-relative-to-leanncd | token count | reason
Scanned: tracked .lean files under LeanNCD/, test/, jax_emit/, experiments/, golden/ and LeanNCD.lean (spikes/ is in no
build and is not counted, as SORRY_INVENTORY.md says).

Usage: check-sorry-ledger.py [leanncd-dir] | --selftest        Exit: 0 ok, 1 mismatch, 2 cannot run.
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

SCAN_ROOTS = ("LeanNCD", "test", "jax_emit", "experiments", "golden")
TOKEN = re.compile(r"(?<![\w.'])(?:sorry|admit)(?![\w'])")
CHAR_LIT = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")
MARKER = re.compile(r"<!--\s*sorry-ledger-total:\s*(\d+)\s*-->")


def strip_code(text: str) -> str:
    """Remove line comments, (nested) block comments and string literals, keeping everything else."""
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
        two = text[i:i + 2]
        if depth:
            if two == "/-":
                depth += 1
                i += 2
            elif two == "-/":
                depth -= 1
                i += 2
            else:
                i += 1
        elif two == "/-":
            depth = 1
            i += 2
        elif two == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i] == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'")) and CHAR_LIT.match(text, i):
            i = CHAR_LIT.match(text, i).end()   # a char literal such as '"' must not open a string
            out.append("''")
        elif text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            out.append('""')
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


ALLOWING = re.compile(r"\ballowing\s+sorry\b")   # the `#audit_axioms ns allowing sorry` option is syntax, not a proof hole


def count_tokens(text: str) -> int:
    return len(TOKEN.findall(ALLOWING.sub("", strip_code(text))))


def git_env() -> dict[str, str]:
    """The environment without `GIT_*`: a git hook (the pre-merge-commit gate) exports `GIT_INDEX_FILE`
    and friends, which would redirect every `git` call here at the real merge index."""
    return {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}


def tracked(root: Path) -> list[str]:
    r = subprocess.run(["git", "ls-files", "-co", "--exclude-standard", "*.lean"], cwd=root, capture_output=True,
                       text=True, env=git_env())
    if r.returncode != 0:
        raise RuntimeError(f"git ls-files failed: {r.stderr.strip()}")
    # `-c` also lists a file deleted from the working tree but still in the index: it has nothing to count.
    return sorted(p for p in r.stdout.splitlines()
                  if (p.split("/")[0] in SCAN_ROOTS or p == "LeanNCD.lean") and (root / p).is_file())


def load_ledger(path: Path) -> dict[str, tuple[int, str]]:
    ledger: dict[str, tuple[int, str]] = {}
    for ln, raw in enumerate(path.read_text().splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = [p.strip() for p in line.split("|", 2)]
        if len(parts) != 3 or not parts[1].isdigit() or not parts[2]:
            raise ValueError(f"{path.name}:{ln}: expected `path | count | reason`")
        if parts[0] in ledger:
            raise ValueError(f"{path.name}:{ln}: {parts[0]} listed twice")
        ledger[parts[0]] = (int(parts[1]), parts[2])
    return ledger


def check(root: Path) -> list[str]:
    ledger = load_ledger(root / "scripts/sorry.ledger")
    found: dict[str, int] = {}
    for p in tracked(root):
        c = count_tokens((root / p).read_text())
        if c:
            found[p] = c
    errs = []
    for p, c in found.items():
        if p not in ledger:
            errs.append(f"{p}: {c} `sorry`/`admit` token(s) not on the ledger (add `{p} | {c} | reason` only if it is intended)")
        elif ledger[p][0] != c:
            errs.append(f"{p}: {c} token(s) but the ledger says {ledger[p][0]}")
    for p in ledger:
        if p not in found:
            errs.append(f"{p}: on the ledger but has no `sorry`/`admit` (or is not a tracked scanned file): remove the entry")
    inv = root / "SORRY_INVENTORY.md"
    m = MARKER.search(inv.read_text()) if inv.is_file() else None
    total = sum(c for c, _ in ledger.values())
    if m is None:
        errs.append("SORRY_INVENTORY.md has no `<!-- sorry-ledger-total: N -->` marker")
    elif int(m.group(1)) != total:
        errs.append(f"SORRY_INVENTORY.md says ledger total {m.group(1)} but the ledger sums to {total}")
    return errs


def selftest() -> int:
    """Plant the violations the check exists for in a scratch repo and require each to be reported."""
    assert count_tokens("-- sorry\n/- sorry /- nested sorry -/ sorry -/\n\"a sorry\"\ndef x := 1") == 0
    assert count_tokens("theorem t : True := by sorry") == 1
    assert count_tokens("def f := sorry_free  def g := Nat.sorry  def h := h' sorry") == 1
    assert count_tokens('def s := "esc \\" sorry"\ntheorem t := by admit') == 1
    assert count_tokens("#audit_axioms Foo allowing sorry\ntheorem t := by sorry") == 1
    assert count_tokens("def q := fun | '\"' => 1 | _ => 2\ntheorem t := by sorry") == 1           # '"' opens no string
    assert count_tokens("def q := '\\'' :: '\\\\' :: ['x']\ntheorem t := by sorry\ndef s := \"sorry\"") == 1
    assert count_tokens("theorem t' := by sorry  -- h' \"x\" sorry") == 1                          # prime in an identifier
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        run = lambda *a: subprocess.run(a, cwd=root, check=True, capture_output=True, env=git_env())  # noqa: E731
        run("git", "init", "-q")
        (root / "scripts").mkdir()
        (root / "LeanNCD").mkdir()
        (root / "LeanNCD/A.lean").write_text("theorem a : True := by sorry\n")
        (root / "SORRY_INVENTORY.md").write_text("<!-- sorry-ledger-total: 1 -->\n")
        (root / "scripts/sorry.ledger").write_text("LeanNCD/A.lean | 1 | planted\n")
        run("git", "add", "-A")
        assert check(root) == [], check(root)
        (root / "LeanNCD/B.lean").write_text("theorem b : True := by sorry\n")      # a new sorry in a new file
        run("git", "add", "-A")
        assert any("B.lean" in e and "not on the ledger" in e for e in check(root)), check(root)
        (root / "scripts/sorry.ledger").write_text("LeanNCD/A.lean | 1 | p\nLeanNCD/B.lean | 1 | p\n")
        assert any("ledger total" in e for e in check(root)), check(root)           # inventory drifted
        (root / "SORRY_INVENTORY.md").write_text("<!-- sorry-ledger-total: 2 -->\n")
        assert check(root) == [], check(root)
        (root / "LeanNCD/B.lean").write_text("theorem b : True := trivial\n")        # the sorry is proved
        run("git", "add", "-A")
        assert any("remove the entry" in e for e in check(root)), check(root)
        (root / "LeanNCD/A.lean").write_text("theorem a : True := by sorry\ntheorem c : True := by sorry\n")
        run("git", "add", "-A")
        assert any("ledger says 1" in e for e in check(root)), check(root)          # a second sorry in a listed file
        (root / "LeanNCD/A.lean").unlink()                                          # deleted, not yet staged
        assert any("A.lean" in e and "remove the entry" in e for e in check(root)), check(root)
    print("check-sorry-ledger selftest: PASSED")
    return 0


def main() -> int:
    if len(sys.argv) > 1 and sys.argv[1] == "--selftest":
        return selftest()
    root = Path(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]).resolve()
    try:
        errs = check(root)
    except (OSError, RuntimeError, ValueError) as e:
        print(f"cannot run: {e}", file=sys.stderr)
        return 2
    for e in errs:
        print(f"ERROR: {e}")
    if not errs:
        ledger = load_ledger(root / "scripts/sorry.ledger")
        print(f"sorry ledger: {len(ledger)} files, {sum(c for c, _ in ledger.values())} tokens, all accounted for")
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main())
