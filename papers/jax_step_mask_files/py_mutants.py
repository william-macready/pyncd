"""Run the Python mutants of the step-mask slice against the FAST killer (fast_stepmask.py, the same
run_fixture + kv_stepmask_pins code the full verifier runs, on the four new fixtures only).
Mutate, run float64 + float32, record exit code and the last error line, restore, sha256 check."""
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

SCR = Path(__file__).resolve().parent
WT = Path("/Users/williammacready/code/python/pyncd/.claude/worktrees/proto-jax-step-mask")
PY = WT / "leanncd/experiments/jax_bridge/.cache/python/bin/python"
entries = json.loads(Path(sys.argv[1]).read_text())
ENV = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}
for e in entries:
    f = WT / "leanncd" / e["file"]
    orig = f.read_bytes()
    h = hashlib.sha256(orig).hexdigest()
    text = orig.decode()
    assert text.count(e["old"]) == 1, e["label"]
    f.write_text(text.replace(e["old"], e["new"]))
    try:
        res = []
        for prec, sfx in (("float64", "64"), ("float32", "32")):
            p = subprocess.run([str(PY), str(SCR / "fast_stepmask.py"), prec, str(SCR / "new" / f"gen{sfx}.py")],
                               capture_output=True, text=True, env=ENV)
            out = (p.stdout + p.stderr).strip().splitlines()
            errs = [ln for ln in out if "Error" in ln]
            res.append((prec, p.returncode, errs[-1][:240] if errs else "(no error line)"))
    finally:
        f.write_bytes(orig)
    assert hashlib.sha256(f.read_bytes()).hexdigest() == h
    killed = all(code != 0 for _, code, _ in res)
    print(f"{'KILLED' if killed else 'SURVIVED'}  {e['label']}")
    for prec, code, line in res:
        print(f"    {prec} exit {code}: {line}")
