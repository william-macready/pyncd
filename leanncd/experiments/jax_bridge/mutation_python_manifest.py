"""Mutation runner for the PYTHON half of a JAX-bridge mutation record (stdlib only).

`leanncd/scripts/mutation-manifest.sh` only builds Lake targets, so it cannot kill a mutation of
`evalplan_affine_runtime.py`. This is its Python counterpart, over the SAME entry fields
(`label`, `task`, `file`, `old`, `new`, `expect`), except that `targets` is replaced by `runs`: the
verifier invocations (`float64` / `float32`) executed against the pre-generated Lean modules in
`.cache` (produced by `run-evalplan-scatter.sh`). An entry may carry `"verifier": "<stem>"` (default
`evalplan_scatter_smoke`) to run `<stem>.py` against `.cache/generated_<stem>{64,32}.py` instead, e.g.
`evalplan_nonlin_smoke` (produced by `run-evalplan-nonlin.sh`).
The two `evalplan_nonlin_*_fast` verifiers accept a nonempty string list `only`:
it targets fixtures/pins for the mutated run only. Baselines and controls stay full.

Usage: mutation_python_manifest.py [--observe] [--control each|end] <manifest.json>   (from anywhere)
Per entry: sha256 the file, require `old` to occur exactly once, mutate, run every verifier, require
a non-zero exit and every `expect` string in the combined output (a mutation that survives is a
FINDING and fails the run), restore, require the sha256 is unchanged, rerun and require a clean
pass. `--observe` instead RECORDS, as the `expect` of each killed mutation, the first failure line
(the assertion KIND) plus each failing run's `AssertionError: <fixture> <mode> <output>` prefix (WHICH
fixture killed it), so a mutant killed by an unrelated earlier assertion no longer passes.

`--control each` (default) is exactly the behaviour above: an initial baseline of BOTH precisions per
verifier, and after every entry a control re-run of BOTH precisions. `--control end` skips the
per-entry control re-run (the entry passes on killed + restored (sha256 equal; `PYTHONDONTWRITEBYTECODE`
rules out a stale `.pyc`) + every `expect` seen, printed `| restored (control deferred)`), narrows the
initial baseline to the precisions in the union of that verifier's entries' `runs`, and after the
last entry runs ONE control per verifier over that same union (must exit 0, else
`CONTROL FAILS (<verifier>)` and the run fails). Runs stay serial (no parallelism). In either mode
`--observe` rewrites the manifest after the entry loop, before any final control.
`MUTATION_PY_HERE` overrides the directory that verifiers, `file`s and `.cache` resolve from (used by
`mutation_python_manifest_selftest.py`; the default is this file's directory).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

HERE = Path(os.environ.get("MUTATION_PY_HERE") or Path(__file__).resolve().parent)
PY = HERE / ".cache" / "python" / "bin" / "python"
DEFAULT_VERIFIER = "evalplan_scatter_smoke"  # an entry may name another with a `verifier` field
ONLY_VERIFIERS = {"evalplan_nonlin_ivlift_fast", "evalplan_nonlin_stepmask_fast"}
SUFFIX = {"float64": "64", "float32": "32"}
# A mutation that keeps the file size, restored within the same second, would leave a stale `.pyc`
# (validated by whole-second mtime and size) and make the post-restore baseline run the mutant.
ENV = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}
ENV.pop("MUTATION_ONLY", None)


def verify(runs: list[str], verifier: str = DEFAULT_VERIFIER,
           only: list[str] | None = None) -> tuple[int, str]:
    out, code = "", 0
    env = ENV.copy()
    if only is not None:
        env["MUTATION_ONLY"] = ",".join(only)
    for r in runs:
        module = HERE / ".cache" / f"generated_{verifier}{SUFFIX[r]}.py"
        p = subprocess.run([str(PY), str(HERE / f"{verifier}.py"), r, str(module)],
                           capture_output=True, text=True, env=env)
        out += p.stdout + p.stderr
        code = code or p.returncode
    return code, out


def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def used(entries: list[dict], v: str) -> list[str]:
    """The precisions in the union of the `runs` of verifier `v`'s entries."""
    return [r for r in SUFFIX
            if any(r in e["runs"] for e in entries if e.get("verifier", DEFAULT_VERIFIER) == v)]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Mutation runner for the Python half of a JAX-bridge record")
    ap.add_argument("--observe", action="store_true")
    ap.add_argument("--control", choices=["each", "end"], default="each")
    ap.add_argument("manifest")
    a = ap.parse_args(argv)
    observe, end = a.observe, a.control == "end"
    manifest = Path(a.manifest).resolve()
    entries = json.loads(manifest.read_text())
    verifiers = sorted({e.get("verifier", DEFAULT_VERIFIER) for e in entries})
    for v in verifiers:
        code0, out0 = verify(used(entries, v) if end else ["float64", "float32"], v)
        if code0:
            print(f"baseline FAILS ({v}):\n" + out0)
            return 1
    failed = 0
    for e in entries:
        v = e.get("verifier", DEFAULT_VERIFIER)
        only = e.get("only")
        if "only" in e:
            if v not in ONLY_VERIFIERS:
                print(f"FAIL {e['label']}: only unsupported for verifier {v}")
                failed += 1
                continue
            if not isinstance(only, list) or not only or not all(isinstance(x, str) for x in only):
                print(f"FAIL {e['label']}: only must be a non-empty list of strings")
                failed += 1
                continue
            invalid = next((x for x in only if not x or "," in x), None)
            if invalid is not None:
                print(f"FAIL {e['label']}: invalid only item {invalid!r}")
                failed += 1
                continue
        path = HERE / e["file"]
        before, text = sha(path), path.read_text()
        if text.count(e["old"]) != 1:
            print(f"FAIL {e['label']}: old-string occurs {text.count(e['old'])} times")
            failed += 1
            continue
        try:
            path.write_text(text.replace(e["old"], e["new"]))
            code, out = verify(e["runs"], v, only)
        finally:
            path.write_text(text)
        restored = sha(path) == before
        rcode = 0 if end else verify(["float64", "float32"], v)[0]
        killed = code != 0
        selection_error = only is not None and code == 2
        if selection_error:
            print(f"FAIL {e['label']}: verifier exited with status 2:\n{out}")
        if observe and killed and not selection_error:
            lines = [l for l in out.splitlines() if "Error" in l]
            # The traceback's `raise` line only names the assertion KIND; also pin WHICH fixture failed
            # (the `AssertionError: <fixture> <mode> <output>` prefix of each failing run's last line),
            # so a mutant killed by an unrelated earlier assertion no longer passes.
            who = []
            for l in out.splitlines():
                if l.startswith("AssertionError: "):
                    w = "AssertionError: " + l[len("AssertionError: "):].split(": ")[0]
                    if w not in who:
                        who.append(w)
            e["expect"] = ([lines[0][:90]] if lines else []) + who
        ok = (killed and not selection_error and restored and rcode == 0
              and all(x in out for x in e.get("expect", [])))
        if end:
            tail = "| restored (control deferred)" if restored else "| NOT RESTORED"
        else:
            tail = "| restored" if restored and rcode == 0 else "| NOT RESTORED/GREEN"
        print(("PASS" if ok else "FAIL"), e["label"], "| killed" if killed else "| SURVIVED", tail)
        failed += not ok
    if observe:
        manifest.write_text(json.dumps(entries, indent=1, ensure_ascii=False) + "\n")
    if end:
        for v in verifiers:
            code, out = verify(used(entries, v), v)
            if code:
                print(f"CONTROL FAILS ({v}):\n" + out)
                failed += 1
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
