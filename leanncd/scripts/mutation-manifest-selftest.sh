#!/usr/bin/env bash
# Test mutation-manifest.sh's validation scope, task diagnostics, and run path without Lean.
# Usage: bash leanncd/scripts/mutation-manifest-selftest.sh

set -euo pipefail
script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" >/dev/null 2>&1 && pwd)

exec python3 - "$script_dir" <<'PY'
import json, os, pathlib, shutil, subprocess, sys, tempfile

script = pathlib.Path(sys.argv[1]) / "mutation-manifest.sh"
checks = 0

def require(condition, message):
    if not condition:
        sys.exit(f"FAIL: {message}")

with tempfile.TemporaryDirectory(prefix="mutation-manifest-selftest-") as tmp:
    root = pathlib.Path(tmp)
    (root / "real.lean").write_text("first needle\nsecond needle\nrepeated needle\nrepeated needle\n")
    manifest = root / "manifest.json"
    first = dict(label="task1-first", task="1", file="real.lean", old="first needle",
                 new="changed needle", targets=["Stub.Target"], expect=["intended failure"])
    second = dict(label="task2-missing", task="2", file="missing.lean", old="future needle",
                  new="changed needle", targets=["Stub.Future"])
    filtered = ("manifest OK: 2 entries, 1 selected; 1 outside the selection not validated; "
                "every selected old-string unique\n")
    unfiltered = "manifest OK: 2 entries, 2 selected, every old-string unique\n"

    def check(name, entries, status, text, *filters, exact_error=False):
        global checks
        manifest.write_text(json.dumps(entries))
        options = filters[:2] if filters[:1] == ("--task",) else ()
        result = subprocess.run(["bash", str(script), "--check", *options, str(root), str(manifest),
                                 *filters[len(options):]],
                                capture_output=True, text=True)
        require(result.returncode == status,
                f"{name}: expected exit {status}, got {result.returncode}\n"
                f"stdout: {result.stdout}stderr: {result.stderr}")
        if status == 0:
            require(result.stdout == text and not result.stderr,
                    f"{name}: unexpected output\nstdout: {result.stdout}stderr: {result.stderr}")
        else:
            require((result.stderr == text if exact_error else text in result.stderr) and not result.stdout,
                    f"{name}: missing diagnostic {text!r}\n"
                    f"stdout: {result.stdout}stderr: {result.stderr}")
        checks += 1
        print(f"PASS: {name}", flush=True)

    for name, future, problem in [
        ("missing file", second, "no such file missing.lean"),
        ("non-unique old-string", {**second, "label": "task2-repeated", "file": "real.lean",
                                  "old": "repeated needle"}, "old-string occurs 2 times"),
        ("absent old-string", {**second, "label": "task2-absent", "file": "real.lean"},
         "old-string occurs 0 times"),
    ]:
        entries = [first, future]
        check(f"{name}: unfiltered rejects task 2", entries, 125, problem)
        check(f"{name}: task 1 ignores future text", entries, 0, filtered, "--task", "1")
        check(f"{name}: task 2 rejects future text", entries, 125, problem, "--task", "2")
        check(f"{name}: task-1 prefix ignores future text", entries, 0, filtered, "task1-")
        check(f"{name}: task-2 prefix rejects future text", entries, 125, problem, "task2-")
        check(f"{name}: unknown task selects nothing", entries, 125,
              "no manifest entries selected", "--task", "unknown")

    schema_errors = [
        ("label", 42, "'label' must be a string"),
        ("label", [], "'label' must be a string"),
        ("file", None, "'file' must be a string"),
        ("old", 42, "'old' must be a string"),
        ("new", False, "'new' must be a string"),
        ("targets", [], "'targets' must be a non-empty list of strings"),
        ("targets", "Stub.Future", "'targets' must be a non-empty list of strings"),
        ("targets", [42], "'targets' must be a non-empty list of strings"),
        ("expect", "failure", "'expect' must be a list of strings"),
        ("expect", [42], "'expect' must be a list of strings"),
    ]
    for key, value, problem in schema_errors:
        entries = [first, {**second, key: value}]
        for filters in [("--task", "1"), ("task1-",)]:
            check(f"global schema: {key}={value!r}, {filters}", entries, 125, problem, *filters)
    check("global schema: non-object entry", [first, None], 125, "entry 1: not an object",
          "--task", "1")
    check("global schema precedes empty selection", [first, {**second, "targets": []}], 125,
          "'targets' must be a non-empty list of strings", "--task", "unknown")
    check("global duplicate labels across task boundary", [first, {**second, "label": first["label"]}],
          125, "duplicate label", "--task", "1")
    check("global duplicate labels with prefix filter", [first, {**second, "label": first["label"]}],
          125, "duplicate label", "task1-")

    # Schema and filesystem problems arrive in ONE pass, in entry order (an author fixing a
    # manifest should not need one round trip per class of problem).
    bad_targets = {**first, "targets": []}
    schema_0 = "entry 0 (task1-first): 'targets' must be a non-empty list of strings\n"
    fs_1 = "entry 1 (task2-missing): no such file missing.lean\n"
    check("single pass: unfiltered reports schema and filesystem problems together",
          [bad_targets, second], 125, schema_0 + fs_1, exact_error=True)
    check("single pass: filtered check still reports global schema plus selected filesystem",
          [bad_targets, second], 125, schema_0 + fs_1, "--task", "2", exact_error=True)
    check("single pass: filesystem problems of unselected entries stay unreported",
          [bad_targets, second], 125, schema_0, "--task", "1", exact_error=True)
    check("single pass: duplicate label precedes the same entry's filesystem problem",
          [first, {**second, "label": first["label"]}], 125,
          "entry 1 (task1-first): duplicate label\nentry 1 (task1-first): no such file missing.lean\n",
          exact_error=True)
    check("single pass: entry order wins over discovery order (disk problem before schema problem)",
          [second, bad_targets], 125,
          fs_1.replace("entry 1", "entry 0") + schema_0.replace("entry 0", "entry 1"),
          exact_error=True)
    check("single pass: problems within one entry keep discovery order, not alphabetical order",
          [{**first, "targets": [], "expect": "failure"}], 125,
          "entry 0 (task1-first): 'targets' must be a non-empty list of strings\n"
          "entry 0 (task1-first): 'expect' must be a list of strings\n", exact_error=True)
    check("single pass: non-string label is still located by index and checked on disk",
          [{**second, "label": 42}], 125,
          "entry 0 (42): 'label' must be a string\nentry 0 (42): no such file missing.lean\n",
          exact_error=True)
    check("single pass: non-object entry does not hide a later filesystem problem",
          [None, second], 125, "entry 0: not an object\n" + fs_1, exact_error=True)
    check("single pass: unselectable label under a prefix filter cannot crash selection",
          [{**second, "label": 42}, first], 125, "entry 0 (42): 'label' must be a string\n",
          "task1-", exact_error=True)
    check("task schema error names the offending value and how to fix it",
          [first, {**second, "task": 2}], 125,
          "entry 1 (task2-missing): 'task' must be a string (got 2); "
          "quote task ids, e.g. \"task\": \"2\"\n" + fs_1, exact_error=True)

    # Unreadable inputs and flags without values are diagnosed, never a Python traceback.
    (root / "bad.bin").write_bytes(b"ok \xff\xfe bad bytes")
    binary = dict(label="binary", task="3", file="bad.bin", old="ok", new="y", targets=["Stub.Binary"])
    not_utf8 = "entry {i} (binary): cannot read bad.bin: not valid UTF-8\n"
    check("non-UTF-8 file is a clean diagnostic", [binary], 125, not_utf8.format(i=0),
          exact_error=True)
    check("non-UTF-8 file is reported in entry order with other problems",
          [bad_targets, binary], 125, schema_0 + not_utf8.format(i=1), exact_error=True)
    check("non-UTF-8 file of an unselected entry is never read", [first, binary], 0, filtered,
          "--task", "1")
    locked = root / "locked.lean"
    locked.write_text("needle")
    locked.chmod(0)
    if os.access(locked, os.R_OK):  # root can read anything: skip rather than flake
        print("SKIP: unreadable file is a clean diagnostic (this user can read a mode-0 file)",
              flush=True)
    else:
        check("unreadable file is a clean diagnostic",
              [dict(binary, label="locked", file="locked.lean")], 125,
              "entry 0 (locked): cannot read locked.lean: Permission denied\n", exact_error=True)
    locked.chmod(0o644)

    def run_raw(*args):
        return subprocess.run(["bash", str(script), *args], capture_output=True, text=True)
    for flag in ("--task", "--out"):
        for lead in ((), ("--check",)):
            result = run_raw(*lead, flag)
            require(result.returncode == 1 and not result.stdout
                    and result.stderr == f"error: {flag} requires a value\n",
                    f"{flag} without a value after {lead}: got exit {result.returncode}\n"
                    f"stdout: {result.stdout}stderr: {result.stderr}")
            checks += 1
            print(f"PASS: {flag} without a value is a clean error ({' '.join(lead) or 'alone'})",
                  flush=True)

    healthy = {**second, "file": "real.lean", "old": "second needle"}
    check("unfiltered healthy output unchanged", [first, healthy], 0, unfiltered)
    check("prefix selecting all keeps output unchanged", [first, healthy], 0, unfiltered, "task")
    check("task selecting all keeps output unchanged", [first, {**healthy, "task": "1"}],
          0, unfiltered, "--task", "1")
    check("multiple prefixes form a union", [first, healthy], 0, unfiltered, "task1-", "task2-")
    check("task and prefix filters intersect", [first, healthy], 125, "no manifest entries selected",
          "--task", "1", "task2-")
    check("unknown prefix selects nothing before filesystem checks", [first, second], 125,
          "no manifest entries selected", "unknown-")
    check("empty manifest selects nothing", [], 125, "no manifest entries selected")

    for value in [1, 1.0, True, False, None, [], {}]:
        for filters in [(), ("--task", "1"), ("task1-",)]:
            check(f"global task schema: {value!r}, {filters}", [first, {**second, "task": value}],
                  125, "'task' must be a string", *filters)
    check("global task schema precedes unknown task hint", [first, {**second, "task": None}],
          125, "'task' must be a string", "--task", "unknown")

    for filters in [(), ("--task", "1")]:
        check(f"task ids starting with -- are refused (--task could not select them), {filters}",
              [first, {**second, "task": "--x"}], 125, "'task' must not start with '--'", *filters)

    no_task = {k: v for k, v in first.items() if k != "task"}
    single = "manifest OK: 1 entries, 1 selected, every old-string unique\n"
    check("task field is optional without filters", [no_task], 0, single)
    check("task field is optional with prefix selection", [no_task], 0, single, "task1-")
    check("missing task is not the string None", [no_task], 125,
          "error: no manifest entries selected: unknown task 'None'; available tasks: (none)\n",
          "--task", "None", exact_error=True)
    check("explicit string None remains selectable", [{**first, "task": "None"}],
          0, single, "--task", "None")
    check("task strings are exact, not parsed as numbers", [{**first, "task": "01"}, second],
          0, filtered, "--task", "01")
    check("unknown numeric-looking task lists exact strings", [{**first, "task": "01"}, second],
          125, "error: no manifest entries selected: unknown task '1'; available tasks: '01', '2'\n",
          "--task", "1", exact_error=True)

    task_ids = [{**second, "task": "T2"}, {**first, "task": "T1"},
                {**first, "label": "another-T2", "task": "T2"}, {**no_task, "label": "taskless"}]
    hint = "error: no manifest entries selected: unknown task 'unknown'; available tasks: 'T1', 'T2'\n"
    check("unknown task hint is sorted, unique, and omits taskless entries", task_ids,
          125, hint, "--task", "unknown", exact_error=True)
    check("unknown task hint ignores prefix and future filesystem state", task_ids,
          125, hint, "--task", "unknown", "task1-", exact_error=True)
    check("empty manifest has no available tasks", [], 125,
          "error: no manifest entries selected: unknown task 'unknown'; available tasks: (none)\n",
          "--task", "unknown", exact_error=True)
    check("known task excluded by prefix is not called unknown", [first, second], 125,
          "error: no manifest entries selected\n", "--task", "1", "task2-", exact_error=True)
    check("prefix-only empty selection keeps its diagnostic", [first, second], 125,
          "error: no manifest entries selected\n", "unknown-", exact_error=True)

    stub_dir = root / "scripts"
    stub_dir.mkdir()
    shutil.copyfile(script, stub_dir / script.name)
    (stub_dir / "mutation-cycle.sh").write_text(
        '#!/usr/bin/env bash\nset -euo pipefail\n'
        'printf "%s\\n" "$@" >> "$MUTATION_CALLS"\n'
        'printf "%s\\n" "intended failure" > "$MUTATION_LOG"\n'
        'printf "\\377 stray non-UTF-8 byte in a build log\\n" >> "$MUTATION_LOG"\n'
        'echo "stub cycle: $1"\n'
        'printf "error: bad \\377 byte\\n"\n'
        'printf "warn \\377\\n" >&2\n'
        'exit 0\n')
    other_first = {**first, "label": "task1-second", "old": "second needle"}
    del other_first["expect"]
    manifest.write_text(json.dumps([first, other_first, second]))
    calls = root / "calls"
    table_path = root / "table.md"
    result = subprocess.run(
        ["bash", str(stub_dir / script.name), "--task", "1", "--out", str(table_path),
         str(root), str(manifest)],
        env={**os.environ, "MUTATION_CALLS": str(calls)}, capture_output=True, text=True)
    require(result.returncode == 0 and not result.stderr,
            f"stub run: expected exit 0, got {result.returncode}\n"
            f"stdout: {result.stdout}stderr: {result.stderr}")
    expected_args = []
    for e in [first, other_first]:
        expected_args += [e["label"], str(root), e["file"], e["old"], e["new"], *e["targets"]]
    require(calls.read_text().splitlines() == expected_args,
            "stub run: selected entries or mutation-cycle arguments changed")
    table = (
        "| Mutation | Cycle (broke, then restored build green) | File byte-identical | Expected failure seen | Result |\n"
        "|---|---|---|---|---|\n"
        "| task1-first | yes | yes | yes | PASS |\n"
        "| task1-second | yes | yes | n/a | PASS |\n"
        "\n2/2 cycles passed.\n")
    # The cycle's stdout and stderr carry a stray non-UTF-8 byte: shown as U+FFFD, never a traceback.
    banners = "".join(f"stub cycle: {e['label']}\nerror: bad \ufffd byte\nwarn \ufffd\n"
                      f"=== {e['label']} MANIFEST VERDICT: PASS ===\n" for e in [first, other_first])
    require(result.stdout == banners + "\n" + table, f"stub run: unexpected table\n{result.stdout}")
    require(table_path.read_text() == table, "stub run: --out table differs from stdout")
    checks += 1
    print("PASS: stub run selects only task 1, preserves arguments, restore/expect checks, and table")

    # Flags taking a value refuse a following flag; --out is validated before any cycle runs;
    # --cd without a value is a clean usage error.
    manifest.write_text(json.dumps([first]))
    stub_script = stub_dir / script.name
    calls2 = root / "calls2"

    def run_stub(*args, cwd=root):
        calls2.unlink(missing_ok=True)
        return subprocess.run(["bash", str(stub_script), *args], cwd=cwd,
                              env={**os.environ, "MUTATION_CALLS": str(calls2)},
                              capture_output=True, text=True)

    def refuses(name, result, status, stderr):
        global checks
        require(result.returncode == status and not result.stdout and result.stderr == stderr
                and not calls2.exists(),
                f"{name}: expected exit {status} with {stderr!r} and no cycle run, got "
                f"exit {result.returncode}\nstdout: {result.stdout}stderr: {result.stderr}"
                f"\ncycles ran: {calls2.exists()}")
        checks += 1
        print(f"PASS: {name}", flush=True)

    for flag in ("--out", "--task"):
        refuses(f"{flag} refuses a following flag as its value",
                run_stub(flag, "--check", str(root), str(manifest)), 1,
                f"error: {flag} requires a value, not the flag --check\n")
    require(not (root / "--check").exists(), "--out swallowed --check and wrote a file named --check")

    missing = root / "missing-dir" / "t.md"
    refuses("--out in a missing directory fails before any cycle runs",
            run_stub("--out", str(missing), str(root), str(manifest)), 125,
            f"error: cannot write --out {missing}: directory {missing.parent} does not exist\n")
    refuses("--out naming a directory fails before any cycle runs",
            run_stub("--out", str(root), str(root), str(manifest)), 125,
            f"error: cannot write --out {root}: it is a directory\n")
    readonly_dir = root / "ro"
    readonly_dir.mkdir()
    readonly_dir.chmod(0o555)
    if os.access(readonly_dir, os.W_OK):  # root can write anywhere: skip rather than flake
        print("SKIP: --out in a read-only directory (this user can write to a mode-555 directory)",
              flush=True)
    else:
        target = readonly_dir / "t.md"
        refuses("--out in a read-only directory fails before any cycle runs",
                run_stub("--out", str(target), str(root), str(manifest)), 125,
                f"error: cannot write --out {target}: directory {readonly_dir} is not writable\n")
    readonly_dir.chmod(0o755)
    readonly_file = root / "ro.md"
    readonly_file.write_text("")
    readonly_file.chmod(0o444)
    if os.access(readonly_file, os.W_OK):
        print("SKIP: --out onto a read-only file (this user can write to a mode-444 file)", flush=True)
    else:
        refuses("--out onto a read-only file fails before any cycle runs",
                run_stub("--out", str(readonly_file), str(root), str(manifest)), 125,
                f"error: cannot write --out {readonly_file}: file is not writable\n")
    readonly_file.chmod(0o644)

    result = run_stub("--check", "--out", str(missing), str(root), str(manifest))
    require(result.returncode == 0 and not result.stderr and not missing.parent.exists()
            and result.stdout == "manifest OK: 1 entries, 1 selected, every old-string unique\n",
            f"--check must ignore --out entirely\nstdout: {result.stdout}stderr: {result.stderr}")
    checks += 1
    print("PASS: --check ignores --out and neither validates nor creates it", flush=True)

    refuses("--cd without a value is a clean usage error", run_stub("--cd"), 1,
            "error: --cd requires a value\n")
    result = run_stub("--cd", str(root), "--check", ".", str(manifest), cwd=root.parent)
    require(result.returncode == 0 and not result.stderr
            and result.stdout == "manifest OK: 1 entries, 1 selected, every old-string unique\n",
            f"--cd <dir> must resolve the leanncd dir relative to <dir>\n"
            f"stdout: {result.stdout}stderr: {result.stderr}")
    checks += 1
    print("PASS: --cd <dir> resolves a relative leanncd dir inside <dir>", flush=True)

    # Errors that were already reported before this change keep priority over an unwritable --out,
    # and --out is judged only when cycles are really about to run.
    refuses("a manifest problem is reported before an unwritable --out",
            run_stub("--out", str(missing), str(root), str(root / "bad.json")), 125,
            f"error: cannot read manifest {root / 'bad.json'}: "
            f"[Errno 2] No such file or directory: '{root / 'bad.json'}'\n")
    manifest.write_text(json.dumps([bad_targets]))
    refuses("a schema problem is reported before an unwritable --out",
            run_stub("--out", str(missing), str(root), str(manifest)), 125, schema_0)
    manifest.write_text(json.dumps([first]))
    refuses("an unknown task is reported before an unwritable --out",
            run_stub("--task", "9", "--out", str(missing), str(root), str(manifest)), 125,
            "error: no manifest entries selected: unknown task '9'; available tasks: '1'\n")
    refuses("--out under a path component that is a file says so",
            run_stub("--out", str(root / "real.lean" / "t.md"), str(root), str(manifest)), 125,
            f"error: cannot write --out {root / 'real.lean' / 't.md'}: "
            f"{root / 'real.lean'} is not a directory\n")
    refuses("--out with an empty path is a usage error",
            run_stub("--out", "", str(root), str(manifest)), 1,
            "error: --out requires a non-empty path\n")

    # A write that fails only at the end (dangling symlink) is a clean 125; the table is already shown.
    dangling = root / "dangling.md"
    dangling.symlink_to(root / "no-such-dir" / "x.md")
    result = run_stub("--out", str(dangling), str(root), str(manifest))
    require(result.returncode == 125 and calls2.exists() and "| Mutation |" in result.stdout
            and result.stderr == f"error: cannot write --out {dangling}: No such file or directory\n",
            f"final --out write failure: got exit {result.returncode}\n"
            f"stdout: {result.stdout}stderr: {result.stderr}")
    checks += 1
    print("PASS: a write that fails after the run is a clean 125 with the table already printed",
          flush=True)

    # A single dash is not a flag, and an existing writable file is simply overwritten.
    result = run_stub("--out", "-x", str(root), str(manifest))
    require(result.returncode == 0 and (root / "-x").read_text().startswith("| Mutation |"),
            f"--out -x must be accepted as a path\nstdout: {result.stdout}stderr: {result.stderr}")
    existing = root / "existing.md"
    existing.write_text("old contents")
    result = run_stub("--out", str(existing), str(root), str(manifest))
    require(result.returncode == 0 and existing.read_text().startswith("| Mutation |"),
            f"an existing writable --out file must be overwritten\n"
            f"stdout: {result.stdout}stderr: {result.stderr}")
    checks += 1
    print("PASS: --out -x is a path, and an existing writable --out file is overwritten", flush=True)

    # --control end. Flag validation first (no build can run: these refuse up front).
    manifest.write_text(json.dumps([first]))
    for args, text in [
        (("--jobs", "2"), "error: unknown flag --jobs\n"),
        (("--control", "bogus"), "error: --control must be 'each' or 'end', got 'bogus'\n"),
        (("--control", "--check"), "error: --control requires a value, not the flag --check\n"),
    ]:
        refuses(f"{' '.join(args)} is a clean usage error",
                run_stub(*args, str(root), str(manifest)), 1, text)
    manifest.write_text(json.dumps([first]))
    result = run_raw("--check", "--control", "end", str(root), str(manifest))
    require(result.returncode == 0 and result.stdout.startswith("manifest OK"),
            f"--check accepts --control\nstdout: {result.stdout}stderr: {result.stderr}")
    checks += 1
    print("PASS: --check accepts --control without building", flush=True)

    # Real mutation-manifest.sh + mutation-cycle.sh + mutate-and-build.sh against a FAKE lake
    # ($HOME/.elan/bin/lake, the path the scripts hard-code): it fails iff some .lean file contains
    # BROKEN (an intended mutant failure, "error: broken mutant"), or on a clean tree when
    # LAKE_FAIL_CLEAN is set; every call is logged as "<cwd> <args>".
    tree = root / "tree"
    tree.mkdir()
    (tree / "lakefile.toml").write_text('name = "t"\n')
    sources = {"A.lean": "ok_a\n", "B.lean": "ok_b\n", "C.lean": "ok_c\n"}
    fake_home = root / "fakehome"
    (fake_home / ".elan" / "bin").mkdir(parents=True)
    fake_lake = fake_home / ".elan" / "bin" / "lake"
    fake_lake.write_text(
        '#!/usr/bin/env bash\n'
        'echo "$PWD $*" >> "$LAKE_CALLS"\n'
        'if grep -q BROKEN "$PWD"/*.lean; then echo "error: broken mutant"; exit 1; fi\n'
        'if [[ -n "${LAKE_FAIL_CLEAN:-}" ]]; then echo "error: clean tree fails"; exit 1; fi\n'
        'echo "Build completed successfully"\n')
    fake_lake.chmod(0o755)
    lake_calls = root / "lake_calls"
    ea = dict(label="end-a", file="A.lean", old="ok_a", new="BROKEN_a", targets=["T.A", "T.Shared"],
              expect=["broken mutant"])
    eb = dict(label="end-b", file="B.lean", old="ok_b", new="BROKEN_b", targets=["T.B", "T.Shared"],
              expect=["broken mutant"])
    eg = dict(label="end-green", file="C.lean", old="ok_c", new="ok_c2", targets=["T.C"])
    mf = root / "real_manifest.json"

    def reset():
        for n, s in sources.items(): (tree / n).write_text(s)
        lake_calls.unlink(missing_ok=True)

    def run_real(entries, *args, env=None):
        reset()
        mf.write_text(json.dumps(entries))
        result = subprocess.run(
            ["bash", str(script), *args, str(tree), str(mf)],
            env={**os.environ, "HOME": str(fake_home), "LAKE_CALLS": str(lake_calls), **(env or {})},
            capture_output=True, text=True)
        calls_ = lake_calls.read_text().splitlines() if lake_calls.exists() else []
        return result, calls_

    def real_tree_untouched():
        return all((tree / n).read_text() == s for n, s in sources.items())

    def passed_(name):
        global checks
        checks += 1
        print(f"PASS: {name}", flush=True)

    # Default (--control each): per entry a mutated build and a restored rebuild; no deferral text.
    result, calls_ = run_real([ea, eb])
    require(result.returncode == 0 and len(calls_) == 4 and "skipped" not in result.stdout
            and "deferred" not in result.stdout and "Control build" not in result.stdout
            and "| end-a | yes | yes | yes | PASS |" in result.stdout and real_tree_untouched(),
            f"default each mode\ncalls: {calls_}\nstdout: {result.stdout}stderr: {result.stderr}")
    passed_("default (--control each): 2 lake calls per entry, output as before")

    # --control end, serial: the restored rebuild is skipped, one union control build follows.
    result, calls_ = run_real([ea, eb], "--control", "end")
    require(result.returncode == 0 and len(calls_) == 3 and calls_[-1].endswith(" build T.A T.Shared T.B")
            and "=== end-a RESTORED BUILD skipped (--control end) ===" in result.stdout
            and "restored_build_exit=deferred" in result.stdout
            and "| end-a | deferred (control at end: yes) | yes | yes | PASS |" in result.stdout
            and "Control build at end: PASS (1/1 exit 0)." in result.stdout
            and "2/2 cycles passed." in result.stdout and real_tree_untouched(),
            f"serial end mode\ncalls: {calls_}\nstdout: {result.stdout}stderr: {result.stderr}")
    passed_("--control end serial: restored rebuilds skipped, one union control build, file restored")

    # A failing control build fails the run even though every per-entry cycle looked fine.
    result, calls_ = run_real([ea, eb], "--control", "end", env={"LAKE_FAIL_CLEAN": "1"})
    require(result.returncode == 1 and "=== CONTROL BUILD FAIL ===" in result.stdout
            and "deferred (control at end: NO) | yes | yes | FAIL" in result.stdout
            and "0/2 cycles passed." in result.stdout and "Control build at end: FAIL" in result.stdout,
            f"failing control\nstdout: {result.stdout}stderr: {result.stderr}")
    passed_("--control end: a failing control build fails the manifest (=== CONTROL BUILD FAIL ===)")

    # A mutant that builds green still rebuilds per entry and fails; the control build still runs.
    result, calls_ = run_real([ea, eg], "--control", "end")
    require(result.returncode == 1 and len(calls_) == 1 + 2 + 1
            and "=== end-a RESTORED BUILD skipped" in result.stdout
            and "=== end-green RESTORED BUILD ===" in result.stdout
            and "| end-green | NO | yes | n/a | FAIL |" in result.stdout
            and "end-green MANIFEST VERDICT: FAIL (cycle failed)" in result.stdout,
            f"green mutant\ncalls: {calls_}\nstdout: {result.stdout}stderr: {result.stderr}")
    passed_("--control end: a green mutant still rebuilds per entry and fails the run")

    # An `expect` string that is absent fails the entry in end mode too.
    result, _ = run_real([dict(ea, expect=["cannot appear"]), eb], "--control", "end")
    require(result.returncode == 1 and "end-a MANIFEST VERDICT: FAIL (expected text not in mutated build log"
            in result.stdout and "1/2 cycles passed." in result.stdout,
            f"expect in end mode\nstdout: {result.stdout}")
    passed_("--control end: a missing expect string fails the entry")

with tempfile.TemporaryDirectory(prefix="live-expects-selftest-") as tmp:
    repo = pathlib.Path(tmp)
    scripts = repo / "leanncd/scripts"
    scripts.mkdir(parents=True)
    shutil.copy(script, scripts / script.name)
    (repo / "papers").mkdir()
    (scripts / "live-manifests.txt").write_text("papers/live_mutations.json | lean\n")
    source = repo / "leanncd/Pin.lean"
    original = "#guard true\n#guard false\nexample (n : Nat) : n ∈ [n] := by simp\n"
    source.write_text(original)
    searched = repo / "leanncd/test/Quoted.lean"  # free-text expects are searched under leanncd/test, not leanncd/
    searched.parent.mkdir()
    searched.write_text("-- nothing quoted\n")
    located = repo / "papers/live_mutations.json"
    column = original.splitlines()[2].index("by")
    entry = dict(label="pin", file="Pin.lean", old="#guard true", new="#guard false",
                 targets=["Pin"], expect=["Pin.lean:1:0: Expression",
                                          f"Pin.lean:3:{column}: unsolved goals"])
    located.write_text(json.dumps([entry]))
    subprocess.run(["git", "-C", str(repo), "init", "-q"], check=True)
    subprocess.run(["git", "-C", str(repo), "add", "leanncd", "papers"], check=True)
    gate = script.parent / "check-live-manifests.py"
    allow_file = scripts / "live-expect-text.allow"
    allow_file.write_text("# empty free-text allow-list\n")

    def live_check(name, status, message, *args):
        global checks
        result = subprocess.run([sys.executable, str(gate), *args, str(repo)],
                                capture_output=True, text=True)
        require(result.returncode == status and message in result.stdout + result.stderr,
                f"{name}: exit {result.returncode}\n{result.stdout}{result.stderr}")
        checks += 1
        print(f"PASS: {name}", flush=True)

    live_check("capture explicit source-line pins", 0, "source pins updated", "--update-expects")
    live_check("unchanged guard and nonzero Unicode column pass", 0, "1 green, 0 failing")
    baseline = scripts / "live-expects.json"
    pinned = baseline.read_bytes()
    source.write_text(original.replace("#guard true\n#guard false\n", "#guard false\n#guard true\n"))
    live_check("shift onto another valid guard fails", 1, "source line changed")
    source.write_text(original.replace("n ∈ [n]", "n ∈ [0]"))
    live_check("nonzero column on a changed valid command fails", 1, "source line changed")
    source.write_text(original)
    live_check("restored source passes without recapture", 0, "1 green, 0 failing")
    stale = json.loads(pinned)
    stale["papers/removed_mutations.json"] = {}
    baseline.write_text(json.dumps(stale))
    live_check("unregistered manifest pins fail explicitly", 1, "stale manifest pins")
    baseline.write_bytes(pinned)
    located.write_text(json.dumps([{**entry, "expect": ["Pin.lean:2:99: Type"]}]))
    live_check("nonzero column beyond line fails even on update", 1, "column 99",
               "--update-expects")
    require(baseline.read_bytes() == pinned, "failed update overwrote source pins")
    located.write_text(json.dumps([{**entry, "expect": ["Pin.lean:0:0: Expression"]}]))
    live_check("line zero is rejected", 1, "line 0")
    located.write_text(json.dumps([{**entry, "expect": ["Pin.lean:2:0: Expression"]}]))
    live_check("new locator needs explicit pin refresh", 1, "missing source pin")
    located.write_text(json.dumps([entry]))
    source.write_text(original.replace("#guard true", "#guard changed"))
    live_check("bad old anchor refuses pin refresh", 1, "old-string occurs 0",
               "--update-expects")
    require(baseline.read_bytes() == pinned, "invalid manifest update overwrote source pins")

    # Free-text `expect`: occurs whole in a tracked .lean, or is allow-listed, or the gate fails.
    source.write_text(original)
    quoted = "gcCheck gcInitSigs (gcInitScan algebra) == some (ScanPlanError.causalityFailure 1 1 0 0)"
    located.write_text(json.dumps([{**entry, "expect": [*entry["expect"], quoted]}]))
    live_check("free-text expect quoting an expression found nowhere fails", 1,
               f"free-text expect {quoted!r}")
    allow_line = f"live_mutations.json | pin | {quoted} | diagnostic | selftest reason\n"
    allow_file.write_text(allow_line)
    live_check("the same text allow-listed with a class and reason passes", 0, "1 green, 0 failing")
    allow_file.write_text(allow_line + "live_mutations.json | pin | gone text | rendered | selftest reason\n")
    live_check("an allow entry matching no manifest string fails", 1, "dead allow entry")
    allow_file.write_text(allow_line.replace("diagnostic", "whatever"))
    live_check("an allow entry with an unknown class is refused", 2, "class in")
    allow_file.write_text(allow_line.replace("selftest reason", ""))
    live_check("an allow entry without a reason is refused", 2, "expected `manifest")
    empty_allow = "# empty free-text allow-list\n"
    allow_file.write_text(empty_allow)
    source.write_text(original + f"-- {quoted}\n")
    live_check("the same text only in a tracked .lean outside the searched directories fails", 1,
               "free-text expect")
    source.write_text(original)
    searched.write_text(f"-- {quoted}\n")
    live_check("the same text present in a searched .lean passes", 0, "1 green, 0 failing")
    searched.write_text(f"-- {quoted.replace('algebra', 'other')}\n")
    live_check("a near-miss of the quoted text in a searched .lean still fails", 1, "free-text expect")
    searched.write_text("-- nothing quoted\n")

    # An allow entry is keyed by manifest, entry id and exact string; a malformed allow file is a usage error.
    allow_file.write_text(allow_line)
    live_check("the allow entry keyed to this manifest, entry and string exempts", 0, "1 green, 0 failing")
    allow_file.write_text(allow_line.replace("| pin |", "| other |"))
    live_check("an allow entry under another entry id does not exempt", 1, "free-text expect")
    allow_file.write_text(allow_line.replace("live_mutations.json", "other_mutations.json"))
    live_check("an allow entry under another manifest does not exempt", 1, "free-text expect")
    allow_file.write_text(allow_line + allow_line)
    live_check("a duplicate allow entry is refused", 2, "duplicate entry")
    allow_file.unlink()
    live_check("a missing allow file is refused", 2, "live-expect-text.allow")

    # A short or common string anchors nothing by search: it needs a `token` entry naming its source file.
    short = "[2, 3]"
    located.write_text(json.dumps([{**entry, "expect": [*entry["expect"], short]}]))
    allow_file.write_text(empty_allow)
    searched.write_text(f"-- {short}\n")
    live_check("a short string present in a searched .lean fails without a token entry", 1,
               "shorter than 12 characters")
    token_line = f"live_mutations.json | pin | {short} | token | the case in Quoted.lean\n"
    allow_file.write_text(token_line)
    live_check("the same string as a token naming the .lean it occurs in passes", 0, "1 green, 0 failing")
    searched.write_text("-- nothing quoted\n")
    live_check("a token absent from the .lean its reason names fails", 1, "class token")
    allow_file.write_text(token_line.replace("Quoted.lean", "the test"))
    searched.write_text(f"-- {short}\n")
    live_check("a token whose reason names no .lean file fails", 1, "class token")
    long_common = "a-string-of-some-length"
    located.write_text(json.dumps([{**entry, "expect": [*entry["expect"], long_common]}]))
    allow_file.write_text(empty_allow)
    searched.write_text(f"-- {long_common}\n" * 20)
    live_check("a long string occurring 20 times passes", 0, "1 green, 0 failing")
    searched.write_text(f"-- {long_common}\n" * 21)
    live_check("the same string occurring 21 times fails as common", 1, "occurs more than 20 times")
    searched.write_text("-- nothing quoted\n")
    located.write_text(json.dumps([entry]))
    source.write_text(original)

print(f"mutation-manifest selftest: {checks} checks passed")
PY
