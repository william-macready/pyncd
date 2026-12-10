"""Tests for check_links: the course link and anchor checker."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))

from check_links import check, slug  # noqa: E402


def write(root: Path, name: str, text: str) -> None:
    (root / name).write_text(text, encoding="utf-8")


def test_slug_matches_existing_links():
    # This heading is linked as #3-decategorification-k-valued-families in Chapter 0.
    assert slug("3. Decategorification: K-valued families") == "3-decategorification-k-valued-families"


def test_good_links_pass(tmp_path):
    write(tmp_path, "a.md", '# A\n\n## 1. Intro\n\n<a id="def-1-1"></a>**Definition 1.1.** x\n')
    write(tmp_path, "b.md", "See [intro](a.md#1-intro) and [def](a.md#def-1-1) and [self](#b-title).\n\n# B title\n")
    assert check(tmp_path) == []


def test_missing_anchor_reported(tmp_path):
    write(tmp_path, "a.md", "# A\n")
    write(tmp_path, "b.md", "Line one.\n[bad](a.md#nope)\n")
    problems = check(tmp_path)
    assert len(problems) == 1
    assert "b.md:2" in problems[0] and "nope" in problems[0]


def test_missing_file_reported(tmp_path):
    write(tmp_path, "b.md", "[bad](ghost.md#x)\n")
    problems = check(tmp_path)
    assert len(problems) == 1
    assert "b.md:1" in problems[0] and "ghost.md" in problems[0]


def test_code_fence_and_inline_code_ignored(tmp_path):
    write(tmp_path, "b.md", "```text\n[bad](ghost.md#x)\n```\nand `[bad](ghost.md#y)` inline\n")
    assert check(tmp_path) == []


def test_external_links_ignored(tmp_path):
    write(tmp_path, "b.md", "[x](https://example.com/a.md#z) [m](mailto:a@b.c)\n")
    assert check(tmp_path) == []


def test_duplicate_anchor_reported(tmp_path):
    write(tmp_path, "a.md", '<a id="ex-6-1"></a>**Example 6.1.** x\n\n<a id="ex-6-1"></a>**Example 6.1.** y\n')
    problems = check(tmp_path)
    assert len(problems) == 1
    assert "ex-6-1" in problems[0] and "duplicate" in problems[0]


def test_skip_dirs_not_scanned(tmp_path):
    (tmp_path / "assessment").mkdir()
    write(tmp_path / "assessment", "x.md", "[bad](ghost.md#x)\n")
    assert check(tmp_path) == []
