#!/usr/bin/env python3
"""Gate: every LIVE mutation manifest (scripts/live-manifests.txt) still anchors on the current source.

Lean manifests: `mutation-manifest.sh --check` (schema, files, every `old` occurs exactly once; no build).
Python manifests (`*_python.json`, run by jax_emit/mutation_python_manifest.py, which has no
check mode): the same file/`old`-exactly-once test, done here. Lean manifests' located `expect` strings
(`File.lean:LINE:COL`, with or without `: Kind`) are checked against source-line pins, including
nonzero columns. Every other (free-text) Lean-manifest `expect` string must occur whole, as an exact
substring, in a git-tracked `.lean` file under leanncd/test, leanncd/LeanNCD, leanncd/jax_emit or
leanncd/experiments (not spikes or golden), and must be at least 12 characters long and occur at most
20 times there; otherwise it must be listed in `live-expect-text.allow`
(manifest | entry id | string | class | reason) with class `diagnostic` (text emitted by Lean or a
test harness), `rendered` (a pretty-printed or interpolated form of source that exists only in
pieces) or `token` (a short or common string that is vacuous to search for: its reason must name the
tracked `.lean` file(s) it comes from, and the string must occur in one of them). An allow entry that
matches no manifest entry string is a failure. Measured motivation: an `expect` that quoted a test
expression went stale when the test was rewritten and nothing noticed until the mutant was next run.
Python manifests' `expect` strings are not examined. History manifests (every other
`papers/**/*mutations*.json`) are not examined. Exit 1 when a manifest, pin or allow entry fails;
exit 2 when the registry, the pins file or the allow file is missing or malformed.

Usage: check-live-manifests.py [--update-expects] [repo-root]
Refresh pins only after reviewing changed locators and rerunning affected mutants.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import live_manifests  # noqa: E402


def check_python(repo: Path, manifest: Path) -> list[str]:
    jax = repo / "leanncd/jax_emit"
    errs = []
    for i, e in enumerate(json.loads(manifest.read_text())):
        f = jax / e["file"]
        if not f.is_file():
            errs.append(f"entry {i} ({e['label']}): no such file {e['file']}")
        elif (n := f.read_text().count(e["old"])) != 1:
            errs.append(f"entry {i} ({e['label']}): old-string occurs {n} times in {e['file']} (expected 1)")
    return errs


LOCATED = re.compile(r"([A-Za-z0-9_./]+\.lean):(\d+):(\d+)(?:: (\S+))?")
PINS = "leanncd/scripts/live-expects.json"
ALLOW = "leanncd/scripts/live-expect-text.allow"
ALLOW_CLASSES = ("diagnostic", "rendered", "token")
# Free-text expects are searched for in these tracked sources only (not spikes or golden); a string
# shorter than MIN_TEXT or occurring more than MAX_HITS times there anchors nothing and must be a `token`.
SEARCHED = ("leanncd/test/", "leanncd/LeanNCD/", "leanncd/jax_emit/", "leanncd/experiments/")
MIN_TEXT = 12
MAX_HITS = 20
LEAN_FILE = re.compile(r"[A-Za-z0-9_./]+\.lean")

# (manifest basename, entry id, string) -> (class, reason)
Allow = dict[tuple[str, str, str], tuple[str, str]]


class Sources:
    """The tracked `.lean` files: all of them for locators, the SEARCHED ones (text read once) for free text."""

    def __init__(self, repo: Path, tracked: list[str]):
        self.repo = repo
        self.tracked = tracked
        self.text = {t: (repo / t).read_text() for t in tracked if t.startswith(SEARCHED)}
        self.blob = "\n".join(self.text.values())

    def named(self, reason: str) -> list[str]:
        """Searched files that a reason names (`Dir/File.lean` or `File.lean`)."""
        names = LEAN_FILE.findall(reason)
        return [t for t in self.text if any(t == n or t.endswith("/" + n) for n in names)]


def load_allow(repo: Path) -> Allow | str:
    """Parse the free-text allow-list; return an error message when it is unreadable or malformed."""
    try:
        lines = (repo / ALLOW).read_text().splitlines()
    except (OSError, UnicodeError) as error:
        return f"{ALLOW}: {error}"
    allow: Allow = {}
    for n, line in enumerate(lines, 1):
        if not line.strip() or line.startswith("#"):
            continue
        fields = line.split(" | ", 4)
        if len(fields) != 5 or not all(fields) or fields[3] not in ALLOW_CLASSES:
            return (f"{ALLOW}:{n}: expected `manifest | entry id | string | class | reason` "
                    f"with class in {ALLOW_CLASSES}")
        key = (fields[0], fields[1], fields[2])
        if key in allow:
            return f"{ALLOW}:{n}: duplicate entry for {key}"
        allow[key] = (fields[3], fields[4])
    return allow


def check_expects(src: Sources, manifest: Path, pins: dict[str, str] | None,
                  observed: dict[str, str], allow: Allow | None = None,
                  used: set[tuple[str, str, str]] | None = None) -> list[str]:
    """Validate locations and pin their original lines, not merely command-shaped neighbours.

    Columns count Unicode characters, with end-of-line positions permitted. Pins are scoped by
    entry label and locator; a new locator requires explicit refresh. Identical source lines,
    prose expectations and line movement caused by the mutation itself still require mutant runs.
    An `expect` string with no locator must be listed in `allow` or occur whole in a searched `.lean`
    (and be neither too short nor too common); a `token` entry must occur in a `.lean` its reason names.
    `used` collects the allow entries that matched, so the caller can reject dead ones.
    """
    repo, tracked = src.repo, src.tracked
    errs = []
    for i, e in enumerate(json.loads(manifest.read_text())):
        for x in e.get("expect", []):
            if not LOCATED.search(x):
                key = (manifest.name, e["label"].split(" ")[0], x)
                if allow is not None and key in allow:
                    if used is not None:
                        used.add(key)
                    cls, reason = allow[key]
                    if cls == "token" and not any(x in src.text[t] for t in src.named(reason)):
                        errs.append(f"entry {i} ({e['label']}): free-text expect {x!r} (class token) occurs in "
                                    f"no searched .lean named in its {ALLOW} reason")
                elif len(x) < MIN_TEXT or src.blob.count(x) > MAX_HITS:
                    errs.append(f"entry {i} ({e['label']}): free-text expect {x!r} is shorter than {MIN_TEXT} "
                                f"characters or occurs more than {MAX_HITS} times, so finding it anchors nothing; "
                                f"quote more text, pin a File:L:C location, or allow-list it in {ALLOW} as "
                                "`token` with a reason naming the .lean file it comes from")
                elif x not in src.blob:
                    errs.append(f"entry {i} ({e['label']}): free-text expect {x!r} occurs in no searched "
                                f".lean and is not in {ALLOW}; quote text that exists, pin a File:L:C "
                                "location, or allow-list it with a reason")
            for f, line, col, kind in LOCATED.findall(x):
                hits = [t for t in tracked if t == f or t.endswith("/" + f)]
                if len(hits) != 1:
                    errs.append(f"entry {i} ({e['label']}): expect `{f}` resolves to {len(hits)} tracked files")
                    continue
                lines = (repo / hits[0]).read_text().splitlines()
                n = int(line)
                if not 1 <= n <= len(lines):
                    errs.append(f"entry {i} ({e['label']}): expect {f}: line {line} outside 1..{len(lines)}")
                    continue
                source = lines[n - 1]
                if int(col) > len(source):
                    errs.append(f"entry {i} ({e['label']}): expect {f}:{line}: column {col} "
                                f"outside 0..{len(source)}")
                elif int(col) == 0 and kind == "Expression" and not lines[n - 1].startswith("#guard"):
                    errs.append(f"entry {i} ({e['label']}): expect {f}:{line}:0 is not a `#guard` line "
                                f"(found {lines[n - 1][:40]!r})")
                elif int(col) == 0 and (not lines[n - 1].strip() or lines[n - 1][0] in " \t"
                                        or lines[n - 1].startswith(("--", "/-", "-/"))):
                    errs.append(f"entry {i} ({e['label']}): expect {f}:{line}:0 is not the first line of a command "
                                f"(found {lines[n - 1][:40]!r})")
                key = f"{e['label']} @ {f}:{line}:{col}"
                observed[key] = source
                if pins is not None:
                    if key not in pins:
                        errs.append(f"entry {i} ({e['label']}): missing source pin for {f}:{line}:{col}")
                    elif pins[key] != source:
                        errs.append(f"entry {i} ({e['label']}): source line changed at {f}:{line}:{col}; "
                                    "review/re-anchor and rerun the mutant before --update-expects")
    if pins is not None:
        for key in sorted(pins.keys() - observed.keys()):
            errs.append(f"stale source pin: {key}")
    return errs


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update-expects", action="store_true")
    parser.add_argument("repo", nargs="?", type=Path, default=Path(__file__).resolve().parents[2])
    args = parser.parse_args()
    repo = args.repo.resolve()
    live = live_manifests.load(repo)
    if live is None:
        print(f"no registry at {live_manifests.REGISTRY}", file=sys.stderr)
        return 2
    lean_dir = repo / "leanncd"
    pins: dict[str, dict[str, str]] = {}
    if not args.update_expects:
        try:
            pins = json.loads((repo / PINS).read_text())
        except (OSError, UnicodeError, json.JSONDecodeError) as error:
            print(f"{PINS}: {error}; review locators, rerun affected mutants, then --update-expects",
                  file=sys.stderr)
            return 2
        if not isinstance(pins, dict) or any(
            not isinstance(path, str) or not isinstance(entries, dict)
            or any(not isinstance(k, str) or not isinstance(v, str) for k, v in entries.items())
            for path, entries in pins.items()
        ):
            print(f"{PINS}: expected manifest paths mapped to string/string source pins", file=sys.stderr)
            return 2
    allow = load_allow(repo)
    if isinstance(allow, str):
        print(allow, file=sys.stderr)
        return 2
    ls = subprocess.run(["git", "-C", str(repo), "ls-files", "leanncd/*.lean"], capture_output=True, text=True)
    if ls.returncode != 0:
        print(f"cannot list tracked sources: {ls.stderr.strip()}", file=sys.stderr)
        return 2
    src = Sources(repo, ls.stdout.split())
    used: set[tuple[str, str, str]] = set()
    observed: dict[str, dict[str, str]] = {}
    failures = 0
    seen = set()
    for path, family in live:
        if path in seen:
            print(f"FAIL {path}: listed twice")
            failures += 1
            continue
        seen.add(path)
        m = repo / path
        if not m.is_file():
            print(f"FAIL {path}: not a file")
            failures += 1
        elif path.endswith("_python.json"):
            errs = check_python(repo, m)
        else:
            r = subprocess.run(["bash", str(lean_dir / "scripts/mutation-manifest.sh"), "--check", str(lean_dir), str(m)],
                               capture_output=True, text=True)
            errs = [] if r.returncode == 0 else (r.stdout + r.stderr).strip().splitlines()
            observed[path] = {}
            errs += check_expects(src, m, None if args.update_expects else pins.get(path, {}),
                                  observed[path], allow, used)
        if m.is_file():
            for e in errs:
                print(f"FAIL {path}: {e}")
            failures += bool(errs)
    history = [p for p in live_manifests.all_manifests(repo) if p not in seen]
    stale = pins.keys() - observed.keys()
    for path in sorted(stale):
        print(f"FAIL {PINS}: stale manifest pins for {path}")
    dead = sorted(allow.keys() - used)
    for manifest_name, entry_id, text in dead:
        print(f"FAIL {ALLOW}: dead allow entry (no such manifest entry string): "
              f"{manifest_name} | {entry_id} | {text}")
    if stale or dead:
        return 1
    if args.update_expects and not failures:
        try:
            (repo / PINS).write_text(json.dumps(observed, indent=2, ensure_ascii=False, sort_keys=True) + "\n")
        except OSError as error:
            print(f"{PINS}: cannot write source pins: {error}", file=sys.stderr)
            return 2
        print(f"source pins updated: {sum(map(len, observed.values()))} locations")
    print(f"live manifests: {len(live)} listed, {len(live) - failures} green, {failures} failing; "
          f"{len(history)} history manifests not examined")
    return 1 if failures else 0


sys.exit(main())
