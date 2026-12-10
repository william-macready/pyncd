"""One-off: renumber the Lean chapter (6 -> 7) and the outlook chapter (7 -> 8).

Usage: python3 renumber_chapters.py <root> [--dry]

Rewrites text only (prose "Chapter N", titles, statement ids and numbers, link
text and file names in links). Moving the files themselves is a separate
``git mv``. ``assessment/``, ``lean/`` and ``tools/`` are never touched. The
order of the substitutions matters: 7 -> 8 first, then 6 -> 7.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

KIND = r"(?:Definition|Proposition|Theorem|Example|Lemma|Corollary|Remark)"
IDK = r"(?:def|prop|thm|ex|lem|cor|rem)"

SUBS: list[tuple[re.Pattern, str]] = [
    # outlook chapter: 7 -> 8
    (re.compile(rf"\b({IDK})-7-"), r"\1-8-"),
    (re.compile(rf"\[7\.(\d+[a-z]?)\](\([^)]*#{IDK}-8-)"), r"[8.\1]\2"),
    (re.compile(rf"\b({KIND})(s?) 7\.(\d+[a-z]?)"), r"\1\2 8.\3"),
    # Lean chapter: 6 -> 7
    (re.compile(rf"\b({IDK})-6-"), r"\1-7-"),
    (re.compile(rf"\[6\.(\d+[a-z]?)\](\([^)]*#{IDK}-7-)"), r"[7.\1]\2"),
    (re.compile(rf"\b({KIND})(s?) 6\.(\d+[a-z]?)"), r"\1\2 7.\3"),
    # file names
    (re.compile(r"07-outlook\.md"), "08-outlook.md"),
    (re.compile(r"06-lean\.md"), "07-lean.md"),
    # prose and titles
    (re.compile(r"\bChapter 7\b"), "Chapter 8"),
    (re.compile(r"\bChapter 6\b"), "Chapter 7"),
]

SKIP = ("assessment", "lean", "tools")


def _rewrite(line: str) -> str:
    for pat, repl in SUBS:
        line = pat.sub(repl, line)
    return line


def renumber(root: Path, dry: bool = False) -> list[str]:
    root = Path(root)
    report: list[str] = []
    for f in sorted(root.rglob("*.md")):
        if any(part in SKIP for part in f.relative_to(root).parts[:-1]):
            continue
        old_lines = f.read_text(encoding="utf-8").split("\n")
        new_lines = [_rewrite(l) for l in old_lines]
        for n, (a, b) in enumerate(zip(old_lines, new_lines), 1):
            if a != b:
                report.append(f"{f.name}:{n}: {a.strip()[:110]} -> {b.strip()[:110]}")
        if not dry:
            f.write_text("\n".join(new_lines), encoding="utf-8")
    return report


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    for line in renumber(Path(args[0]), dry="--dry" in sys.argv):
        print(line)
