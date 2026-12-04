#!/usr/bin/env bash
# Run a slice plan's mutation cycles from one JSON manifest, so an implementer runs the cycles the
# plan author already designed (and usually already observed) instead of re-deriving each
# `mutation-cycle.sh` invocation and its multi-line quoting by hand.
#
# Usage:
#   mutation-manifest.sh [--cd <dir>] [--check] [--task <id>] [--out <file.md>] \
#     [--control each|end] [--jobs N] <leanncd-dir> <manifest.json> [label-prefix...]
#   Filters select entries for both --check and runs; task and prefix filters intersect.
#
# --cd <dir>     change directory first (as in mutation-cycle.sh); must come first if given
# --control each|end   (default each; end when --jobs > 1 unless given) `each` rebuilds the targets
#                after every entry's restore, as always. `end` skips that per-entry rebuild when the
#                mutated build failed and the file is byte-identical (the sha256 check below), then
#                runs ONE `lake build` of the union of the selected entries' targets after the last
#                entry; a non-zero control build prints `=== CONTROL BUILD FAIL ===` and fails the run.
#                Table cells of such entries read `deferred (control at end: yes|NO)`. A mutant that
#                built green still rebuilds per entry (and fails: a surviving mutant is a finding).
#                Per-entry PASS lines are provisional under `end`; the final table is the verdict.
# --jobs N       (default 1, at most 8, at most the number of selected entries; a reduction to 1 runs
#                serially, with a note) run entries in parallel, each worker owning a copy-on-write
#                clone (`cp -cR`, APFS) of the WHOLE <leanncd-dir> including .lake under a fresh
#                $TMPDIR/mutation-clones-* dir, so the real tree is never mutated. Each entry's
#                mutate/restore/sha check happens inside its clone; with `end` (the default here) each
#                clone ends with its own control build over its own entries' targets. Entry output is
#                printed in manifest order after all finish (`=== <label> done (clone k) ===` marks
#                progress). Clones are removed on exit, error or interrupt. Exit 125 if `cp -c`
#                fails (e.g. a non-APFS volume): the run never silently degrades to serial.
# --check        validate global schema plus selected files and old-strings (EXACTLY ONCE).
#                No build runs. Use it at plan-authoring time, WITHOUT filters: a filtered check
#                leaves every entry outside the selection unvalidated (a successful filtered
#                check reports how many).
# --task <id>    select only entries whose "task" field equals <id>, for checking or running
#                IDs are exact strings; unknown IDs report available tasks
# --out <file>   also write the summary table to <file> (markdown)
# label-prefix   select only entries whose label starts with one of these
#
# Validation scope: schema and duplicate labels are checked across ALL entries. File existence
# and old-string uniqueness are checked only for selected entries; no filters means all entries.
# An empty selection is an error. Filtered --check output names entries outside validation.
# Schema, duplicate-label and selected-file problems are reported in one pass, in entry order;
# an unknown task or an empty selection is reported once those are fixed.
#
# Manifest: a JSON array of objects —
#   { "label":   "M1 (payload bits constant 0)",          required, unique
#     "task":    "2",                                      optional; a string not starting with "--"
#     "file":    "LeanNCD/Eval/Plan/Dense.lean",           required, relative to <leanncd-dir>
#     "old":     "exact text, may span lines",             required, must occur exactly once
#     "new":     "replacement text",                       required
#     "targets": ["Eval.Plan.KernelDense32Test"],          required, lake targets to build
#     "expect":  ["fixture 3.2", "0x3f800000"] }           optional; EVERY string must appear in the
#                                                          mutated build's log, proving the build broke
#                                                          for the intended reason
#
# Each entry is run through mutation-cycle.sh unchanged (mutate, build, restore, rebuild), with a
# sha256 check that the file is byte-identical afterwards. An entry PASSes only if mutation-cycle.sh
# passes, the file is restored, and every `expect` string was seen. Exits 0 iff all selected entries
# pass; 125 on a malformed manifest or a --check failure, which includes a selected file that cannot
# be read (not valid UTF-8, or no permission), and when --out cannot be written. An obviously
# unwritable --out (a directory, a missing or non-directory parent, a read-only directory or file)
# is refused just before the first cycle runs, after every manifest and selection diagnostic and
# never under --check; any other write failure is reported at the end, after the table is shown.
# A usage error (unknown flag, a flag without its value or followed by another flag, an empty --out,
# --cd without a value, --control other than each|end, --jobs not an integer >= 1) exits 1. Task ids may not start with "--", which --task could not select.
# Each cycle's stdout/stderr and the mutated build log are decoded as UTF-8 with replacement, so a
# stray byte in build output never aborts a run.

set -euo pipefail
script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" >/dev/null 2>&1 && pwd)

if [[ "${1:-}" == "--cd" ]]; then
  if [[ $# -lt 2 ]]; then echo "error: --cd requires a value" >&2; exit 1; fi
  cd -- "$2"
  shift 2
fi

exec python3 - "$script_dir" "$@" <<'PY'
import hashlib, json, os, queue, shutil, signal, subprocess, sys, tempfile, threading

script_dir, *argv = sys.argv[1:]
check_only = False; task = None; out = None; control = None; jobs = 1
def flag_value(flag):
    if not argv: sys.exit(f"error: {flag} requires a value")
    if argv[0].startswith("--"): sys.exit(f"error: {flag} requires a value, not the flag {argv[0]}")
    return argv.pop(0)
while argv and argv[0].startswith("--"):
    flag = argv.pop(0)
    if flag == "--check": check_only = True
    elif flag == "--task": task = flag_value(flag)
    elif flag == "--out":
        out = flag_value(flag)
        if out == "": sys.exit("error: --out requires a non-empty path")
    elif flag == "--control":
        control = flag_value(flag)
        if control not in ("each", "end"): sys.exit(f"error: --control must be 'each' or 'end', got {control!r}")
    elif flag == "--jobs":
        value = flag_value(flag)
        if not (value.isascii() and value.isdecimal() and int(value) >= 1):
            sys.exit(f"error: --jobs requires an integer >= 1, got {value!r}")
        jobs = int(value)
    else: sys.exit(f"error: unknown flag {flag}")
if len(argv) < 2:
    sys.exit("usage: mutation-manifest.sh [--cd <dir>] [--check] [--task <id>] [--out <file.md>] "
             "[--control each|end] [--jobs N] <leanncd-dir> <manifest.json> [label-prefix...]")
leanncd_dir, manifest_path, *prefixes = argv
leanncd_dir = os.path.abspath(leanncd_dir)

def die(msg):
    print(f"error: {msg}", file=sys.stderr); sys.exit(125)

try:
    entries = json.load(open(manifest_path))
except Exception as e:
    die(f"cannot read manifest {manifest_path}: {e}")
if not isinstance(entries, list): die("manifest must be a JSON array")

problems, labels = [], set()   # problems: (entry index, message)
def problem(i, msg): problems.append((i, msg))
def fail_if_problems():
    # One report, in entry order (stable within an entry: schema, then duplicate label, then disk).
    if problems:
        print("\n".join(m for _, m in sorted(problems, key=lambda p: p[0])), file=sys.stderr)
        sys.exit(125)

for i, e in enumerate(entries):
    where = f"entry {i} ({e.get('label', '?')})" if isinstance(e, dict) else f"entry {i}"
    if not isinstance(e, dict): problem(i, f"{where}: not an object"); continue
    for k in ("label", "file", "old", "new"):
        if not isinstance(e.get(k), str): problem(i, f"{where}: '{k}' must be a string")
    if "task" in e and not isinstance(e["task"], str):
        problem(i, f"{where}: 'task' must be a string (got {json.dumps(e['task'])}); "
                   "quote task ids, e.g. \"task\": \"2\"")
    elif isinstance(e.get("task"), str) and e["task"].startswith("--"):
        problem(i, f"{where}: 'task' must not start with '--' (--task could not select it)")
    if not (isinstance(e.get("targets"), list) and e["targets"] and all(isinstance(t, str) for t in e["targets"])):
        problem(i, f"{where}: 'targets' must be a non-empty list of strings")
    if "expect" in e and not (isinstance(e["expect"], list) and all(isinstance(s, str) for s in e["expect"])):
        problem(i, f"{where}: 'expect' must be a list of strings")
    if isinstance(e.get("label"), str):
        if e["label"] in labels: problem(i, f"{where}: duplicate label")
        labels.add(e["label"])

# Selection tolerates entries that already have schema problems, so their problems are reported
# together with the filesystem problems of the selected entries instead of one class per run.
def selectable(e):
    if not isinstance(e, dict): return False
    if task is not None and e.get("task") != task: return False
    return not prefixes or (isinstance(e.get("label"), str) and any(e["label"].startswith(p) for p in prefixes))

selected = [(i, e) for i, e in enumerate(entries) if selectable(e)]

for i, e in selected:
    if isinstance(e.get("file"), str) and isinstance(e.get("old"), str):
        where = f"entry {i} ({e.get('label', '?')})"
        path = os.path.join(leanncd_dir, e["file"])
        if not os.path.isfile(path): problem(i, f"{where}: no such file {e['file']}")
        else:
            try:
                n = open(path, encoding="utf-8").read().count(e["old"])
            except UnicodeDecodeError:
                problem(i, f"{where}: cannot read {e['file']}: not valid UTF-8")
            except OSError as exc:
                problem(i, f"{where}: cannot read {e['file']}: {exc.strerror or exc}")
            else:
                if n != 1: problem(i, f"{where}: old-string occurs {n} times in {e['file']} (expected 1)")
fail_if_problems()

if not selected:
    if task is not None:
        available = sorted({e["task"] for e in entries if "task" in e})
        if task not in available:
            hint = ", ".join(repr(t) for t in available) or "(none)"
            die(f"no manifest entries selected: unknown task {task!r}; available tasks: {hint}")
    die("no manifest entries selected")

if check_only:
    if len(selected) == len(entries):
        print(f"manifest OK: {len(entries)} entries, {len(selected)} selected, every old-string unique")
    else:
        print(f"manifest OK: {len(entries)} entries, {len(selected)} selected; "
              f"{len(entries) - len(selected)} outside the selection not validated; "
              "every selected old-string unique")
    sys.exit(0)

# Judge --out only now: every manifest, selection and --check diagnostic has priority, and it must
# still happen before any cycle runs, not after a long run when the table cannot be written.
if out is not None:
    out_dir = os.path.dirname(os.path.abspath(out))
    if os.path.isdir(out): die(f"cannot write --out {out}: it is a directory")
    if os.path.exists(out_dir) and not os.path.isdir(out_dir):
        die(f"cannot write --out {out}: {out_dir} is not a directory")
    if not os.path.isdir(out_dir): die(f"cannot write --out {out}: directory {out_dir} does not exist")
    if not os.access(out_dir, os.W_OK): die(f"cannot write --out {out}: directory {out_dir} is not writable")
    if os.path.exists(out) and not os.access(out, os.W_OK): die(f"cannot write --out {out}: file is not writable")

def sha(path): return hashlib.sha256(open(path, "rb").read()).hexdigest()

def run_entry(e, d, mode):
    """One entry inside tree `d`: mutate/build/restore/sha check via mutation-cycle.sh."""
    path = os.path.join(d, e["file"])
    before = sha(path)
    fd, log = tempfile.mkstemp(suffix=".log"); os.close(fd)
    cycle = subprocess.run(
        ["bash", os.path.join(script_dir, "mutation-cycle.sh"), e["label"], d,
         e["file"], e["old"], e["new"], *e["targets"]],
        env={**os.environ, "MUTATION_LOG": log, "MUTATION_CONTROL": mode}, capture_output=True,
        text=True, encoding="utf-8", errors="replace")
    mutated_log = open(log, encoding="utf-8", errors="replace").read(); os.unlink(log)
    missing = [s for s in e.get("expect", []) if s not in mutated_log]
    restored = sha(path) == before
    ok = cycle.returncode == 0 and restored and not missing
    why = ([] if cycle.returncode == 0 else ["cycle failed"]) + ([] if restored else ["file NOT restored"]) \
        + ([f"expected text not in mutated build log: {missing}"] if missing else [])
    verdict = f"=== {e['label']} MANIFEST VERDICT: {'PASS' if ok else 'FAIL (' + '; '.join(why) + ')'} ===\n"
    return dict(label=e["label"], cycle_ok=cycle.returncode == 0, restored=restored, ok=ok,
                expect="n/a" if "expect" not in e else ("yes" if not missing else "NO"),
                deferred=cycle.returncode == 0 and "restored_build_exit=deferred ===" in cycle.stdout,
                text=cycle.stdout + cycle.stderr + verdict)

def union(entries_):
    return list(dict.fromkeys(t for e in entries_ for t in e["targets"]))

def control_build(d, entries_, name):
    """The one end-of-run `lake build` of the union of the entries' targets; (exit code, text)."""
    targets = union(entries_)
    try:
        r = subprocess.run([os.path.join(os.path.expanduser("~"), ".elan", "bin", "lake"), "build", *targets],
                           cwd=d, capture_output=True, text=True, encoding="utf-8", errors="replace")
        code, tail = r.returncode, "\n".join((r.stdout + r.stderr).splitlines()[-5:])
    except OSError as exc:
        code, tail = 127, f"cannot run lake: {exc}"
    text = (f"=== CONTROL BUILD{name} ({len(targets)} targets) ===\n{tail}\n"
            f"=== CONTROL BUILD{name} exit={code} ===\n")
    if code != 0: text += f"=== CONTROL BUILD FAIL{name} ===\n"
    return code, text

chosen = [e for _, e in selected]
requested = jobs
jobs = min(jobs, 8, len(chosen))
if jobs < requested:
    print(f"note: --jobs {requested} reduced to {jobs} (at most 8 and at most {len(chosen)} selected "
          f"entries){'; running serially in the real tree' if jobs == 1 else ''}", file=sys.stderr)
if control is None: control = "end" if jobs > 1 else "each"

results, controls = [None] * len(chosen), []   # controls: (clone index or None, exit code, entry indices)
if jobs == 1:
    for i, e in enumerate(chosen):
        results[i] = run_entry(e, leanncd_dir, control)
        results[i]["clone"] = None
        sys.stdout.write(results[i]["text"]); sys.stdout.flush()
    if control == "end":
        code, text = control_build(leanncd_dir, chosen, "")
        sys.stdout.write(text); sys.stdout.flush()
        controls.append((None, code, list(range(len(chosen)))))
else:
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))
    tmp = tempfile.mkdtemp(prefix="mutation-clones-", dir=os.environ.get("TMPDIR") or "/tmp")
    try:
        clones = [os.path.join(tmp, str(k)) for k in range(jobs)]
        procs = [subprocess.Popen(["cp", "-cR", leanncd_dir, c], stderr=subprocess.PIPE, text=True)
                 for c in clones]
        errs = [p.communicate()[1] for p in procs]
        if any(p.returncode != 0 for p in procs):
            die(f"cannot make copy-on-write clones of {leanncd_dir} (cp -cR needs APFS; refusing to run "
                f"serially): {' '.join(s.strip() for s in errs if s) or 'cp failed'}")
        todo = queue.Queue()
        for i in range(len(chosen)): todo.put(i)
        handled = [[] for _ in clones]; control_out = {}; lock = threading.Lock()

        def worker(k):
            try:
                while True:
                    try: i = todo.get_nowait()
                    except queue.Empty: break
                    results[i] = run_entry(chosen[i], clones[k], control)
                    results[i]["clone"] = k
                    handled[k].append(i)
                    with lock: print(f"=== {chosen[i]['label']} done (clone {k + 1}) ===", flush=True)
                if control == "end" and handled[k]:
                    control_out[k] = control_build(clones[k], [chosen[i] for i in handled[k]], f" (clone {k + 1})")
            except BaseException as exc:
                control_out[k] = (125, f"=== clone {k + 1} worker crashed: {exc!r} ===\n")
        threads = [threading.Thread(target=worker, args=(k,), daemon=True) for k in range(len(clones))]
        for t in threads: t.start()
        for t in threads: t.join()
        for r in results:
            if r is not None: sys.stdout.write(r["text"])
        for k in sorted(control_out):
            code, text = control_out[k]
            sys.stdout.write(text)
            controls.append((k, code, handled[k]))
        sys.stdout.flush()
        if any(r is None for r in results): die("a clone worker crashed before finishing its entries")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)

def control_for(r):
    return next((code for k, code, _ in controls if k == r["clone"]), None)

rows = []
for r in results:
    c = control_for(r)
    if r["deferred"]:
        cell = f"deferred (control at end: {'yes' if c == 0 else 'NO'})"
        ok = r["ok"] and c == 0
    else:
        cell, ok = r["cycle_ok"], r["ok"]
    rows.append((r["label"], cell, r["restored"], r["expect"], ok))

control_failed = any(code != 0 for _, code, _ in controls)
table = ["| Mutation | Cycle (broke, then restored build green) | File byte-identical | Expected failure seen | Result |",
         "|---|---|---|---|---|"]
table += [f"| {l} | {c if isinstance(c, str) else 'yes' if c else 'NO'} | {'yes' if r else 'NO'} | {x} | "
          f"{'PASS' if ok else 'FAIL'} |" for l, c, r, x, ok in rows]
passed = sum(ok for *_, ok in rows)
if controls:
    good = sum(code == 0 for _, code, _ in controls)
    table.append(f"\nControl build at end: {'PASS' if not control_failed else 'FAIL'} "
                 f"({good}/{len(controls)} exit 0).")
table.append(f"\n{passed}/{len(rows)} cycles passed.")
print("\n" + "\n".join(table))
if out:
    try:
        open(out, "w").write("\n".join(table) + "\n")
    except OSError as exc:
        # The table is already on stdout; do not let a late write failure look like a test result.
        print(f"error: cannot write --out {out}: {exc.strerror or exc}", file=sys.stderr)
        sys.exit(125)
sys.exit(0 if passed == len(rows) and not control_failed else 1)
PY
