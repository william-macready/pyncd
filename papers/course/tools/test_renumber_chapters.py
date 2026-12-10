"""Tests for renumber_chapters (one-off: Lean and outlook chapters become 7 and 8)."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))

from renumber_chapters import renumber  # noqa: E402

SAMPLE = """# Chapter 7. Refinement and open problems

<a id="def-7-1"></a>**Definition 7.1 (x).** and <a id="ex-7-2"></a>**Example 7.2.** y

See [Chapter 7](07-outlook.md#1-x), Definition [7.1](07-outlook.md#def-7-1), and
Example [6.1](06-lean.md#ex-6-1). Chapter 6 covers Lean; Chapter 7 is the outlook.
<a id="ex-6-1"></a>**Example 6.1 (z).** w
"""


def test_renumber_rewrites_prose_ids_numbers_and_links(tmp_path):
    f = tmp_path / "a.md"
    f.write_text(SAMPLE, encoding="utf-8")
    renumber(tmp_path, dry=False)
    out = f.read_text(encoding="utf-8")
    assert "# Chapter 8. Refinement" in out
    assert '<a id="def-8-1"></a>**Definition 8.1' in out
    assert '<a id="ex-8-2"></a>**Example 8.2' in out
    assert "[Chapter 8](08-outlook.md#1-x)" in out
    assert "Definition [8.1](08-outlook.md#def-8-1)" in out
    assert "Example [7.1](07-lean.md#ex-7-1)" in out
    assert "Chapter 7 covers Lean; Chapter 8 is the outlook." in out
    assert '<a id="ex-7-1"></a>**Example 7.1' in out
    assert "06-lean" not in out and "07-outlook" not in out
    assert "ex-6-" not in out and "def-7-" not in out


def test_dry_run_changes_nothing_and_reports(tmp_path):
    f = tmp_path / "a.md"
    f.write_text(SAMPLE, encoding="utf-8")
    report = renumber(tmp_path, dry=True)
    assert f.read_text(encoding="utf-8") == SAMPLE
    assert any("a.md" in line and "Chapter 7" in line for line in report)


def test_assessment_directory_untouched(tmp_path):
    (tmp_path / "assessment").mkdir()
    g = tmp_path / "assessment" / "x.md"
    g.write_text("Chapter 6 and Chapter 7 and 06-lean.md\n", encoding="utf-8")
    renumber(tmp_path, dry=False)
    assert g.read_text(encoding="utf-8") == "Chapter 6 and Chapter 7 and 06-lean.md\n"
