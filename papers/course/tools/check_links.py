"""Check relative links and anchors in the course notes.

Usage: python3 check_links.py <root>

A link ``[text](file.md#anchor)`` or ``(#anchor)`` must resolve to an existing
file and to an anchor there: either an ``<a id="...">`` or a GitHub-style
heading slug. Fenced code and inline code are ignored; external links and
links to non-markdown files are ignored. A duplicate ``<a id>`` in one file is
reported.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

LINK = re.compile(r"\[[^\]]*\]\(([^)\s]+)\)")
ANCHOR = re.compile(r'<a id="([^"]+)"></a>')
INLINE_CODE = re.compile(r"`[^`\n]*`")
FENCE = re.compile(r"^\s*```")
HEADING = re.compile(r"^#{1,6}\s+(.*?)\s*#*\s*$")


def slug(heading: str) -> str:
    """GitHub-style heading anchor."""
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", heading)
    text = text.replace("`", "").lower().strip()
    text = re.sub(r"[^\w\s-]", "", text)
    return re.sub(r"\s", "-", text)


def _prose_lines(path: Path):
    """Yield (line number, text) for lines outside fenced code."""
    in_fence = False
    for n, line in enumerate(path.read_text(encoding="utf-8").split("\n"), 1):
        if FENCE.match(line):
            in_fence = not in_fence
            continue
        if not in_fence:
            yield n, line


def _anchors(path: Path, problems: list[str] | None = None) -> set[str]:
    found: set[str] = set()
    seen_slugs: dict[str, int] = {}
    ids_seen: set[str] = set()
    for n, line in _prose_lines(path):
        for a in ANCHOR.findall(line):
            if a in ids_seen and problems is not None:
                problems.append(f"{path.name}:{n}: duplicate anchor {a}")
            ids_seen.add(a)
            found.add(a)
        m = HEADING.match(line)
        if m:
            s = slug(m.group(1))
            count = seen_slugs.get(s, 0)
            found.add(s if count == 0 else f"{s}-{count}")
            seen_slugs[s] = count + 1
    return found


def check(root: Path, skip_dirs: tuple[str, ...] = ("assessment", "lean", "tools")) -> list[str]:
    root = Path(root)
    problems: list[str] = []
    cache: dict[Path, set[str]] = {}

    def anchors_of(p: Path) -> set[str]:
        p = p.resolve()
        if p not in cache:
            cache[p] = _anchors(p)
        return cache[p]

    files = sorted(
        p for p in root.rglob("*.md")
        if not any(part in skip_dirs for part in p.relative_to(root).parts[:-1])
    )
    for f in files:
        cache[f.resolve()] = _anchors(f, problems)
        for n, line in _prose_lines(f):
            for target in LINK.findall(INLINE_CODE.sub("", line)):
                if target.startswith(("http://", "https://", "mailto:")):
                    continue
                path_part, _, fragment = target.partition("#")
                if path_part and not path_part.endswith(".md"):
                    continue
                if not path_part and not fragment:
                    continue
                dest = f if not path_part else (f.parent / path_part)
                if not dest.exists():
                    problems.append(f"{f.name}:{n}: missing file {path_part}")
                    continue
                if fragment and fragment not in anchors_of(dest):
                    problems.append(f"{f.name}:{n}: missing anchor #{fragment} in {dest.name}")
    return problems


def main(argv: list[str]) -> int:
    root = Path(argv[1]) if len(argv) > 1 else Path(".")
    problems = check(root)
    for p in problems:
        print(p)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
