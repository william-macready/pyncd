"""Self-test for mutation_python_manifest.py (pytest-free): `python3 mutation_python_manifest_selftest.py`.

Builds a scratch HERE (via MUTATION_PY_HERE) with a stub verifier `stubv.py` and stub modules, and checks
the verdict lines for: killed, SURVIVED, wrong `expect`, NOT RESTORED, the deferred final control
failing, and that `--control end` narrows the initial baseline. Limit: it exercises the control flow
only, not the real verifiers.
"""
import contextlib
import importlib.util
import io
import json
import os
import sys
import tempfile
from pathlib import Path

SRC = Path(__file__).resolve().parent / "mutation_python_manifest.py"
STUB = '''import sys
from pathlib import Path
here = Path(__file__).parent
(here / "calls.log").open("a").write(sys.argv[1] + "\\n")
if (here / "poison").exists():
    print("poisoned"); sys.exit(1)
for name in ("mod.py", "modcrlf.py"):
    if "BAD" in (here / name).read_text():
        print("AssertionError: fixture1 boom")
        sys.exit(1)
    if "POISON" in (here / name).read_text():
        (here / "poison").write_text("x"); print("AssertionError: poisoned now"); sys.exit(1)
'''
BODY = "x = 1\ny = 2\nz = 3\n"


def entry(label, file, old, new, expect=(), runs=("float64",)):
    return dict(label=label, task="T", file=file, old=old, new=new, expect=list(expect),
                verifier="stubv", runs=list(runs))


def run(control, entries):
    """Fresh scratch HERE; returns (exit code, stdout, calls.log lines)."""
    with tempfile.TemporaryDirectory() as d:
        here = Path(d)
        (here / ".cache" / "python" / "bin").mkdir(parents=True)
        (here / ".cache" / "python" / "bin" / "python").symlink_to(sys.executable)
        (here / "stubv.py").write_text(STUB)
        (here / "mod.py").write_text(BODY)
        (here / "modcrlf.py").write_bytes(BODY.replace("\n", "\r\n").encode())
        (here / "m.json").write_text(json.dumps(entries))
        os.environ["MUTATION_PY_HERE"] = d
        spec = importlib.util.spec_from_file_location("mpm", SRC)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            code = mod.main(["--control", control, str(here / "m.json")])
        return code, buf.getvalue(), (here / "calls.log").read_text().split()


def check(cond, msg):
    print(("ok   " if cond else "FAIL ") + msg)
    return cond


def main():
    kill = entry("kill", "mod.py", "x = 1", "x = BAD", ["fixture1 boom"])
    surv = entry("surv", "mod.py", "y = 2", "y = 22")
    wrong = entry("wrong", "mod.py", "x = 1", "x = BAD", ["no such text"])
    crlf = entry("crlf", "modcrlf.py", "x = 1", "x = BAD")  # read_text/write_text rewrites CRLF: not restored
    pois = entry("pois", "mod.py", "z = 3", "z = POISON")
    ok = True
    for control in ("each", "end"):
        code, out, calls = run(control, [kill, surv, wrong, crlf])
        ok &= check(code == 1 and "PASS kill | killed | restored" in out, f"{control}: killed mutant passes")
        ok &= check("FAIL surv | SURVIVED" in out, f"{control}: surviving mutant fails as SURVIVED")
        ok &= check("FAIL wrong | killed" in out, f"{control}: wrong expect fails")
        ok &= check("FAIL crlf | killed | NOT RESTORED" in out, f"{control}: unrestorable file reported")
        ok &= check(("float32" in calls) == (control == "each"), f"{control}: float32 baseline/control runs only in each")
    code, out, _ = run("end", [kill])
    ok &= check(code == 0 and "| restored (control deferred)" in out, "end: clean run exits 0, control deferred")
    code, out, _ = run("end", [kill, pois])
    ok &= check(code == 1 and "PASS pois | killed | restored (control deferred)" in out
                and "CONTROL FAILS (stubv)" in out, "end: final control failure fails the run")
    code, out, _ = run("each", [kill, pois])
    ok &= check(code == 1 and "FAIL pois | killed | NOT RESTORED/GREEN" in out, "each: per-entry control catches the same")
    print("selftest", "PASSED" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
