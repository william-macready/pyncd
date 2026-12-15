#!/usr/bin/env python3
"""Golden baseline bookkeeping (refactor program A2). Called by golden.sh; see that file.

  golden.py capture <fresh-capture.txt> <driver-out-dir|-> <baseline-dir>
  golden.py check   <fresh-capture.txt> <driver-out-dir|-> <baseline-dir>

The Lean capture is split into entries (`### name` headers). The baseline keeps a sha256 of EVERY entry
and of every JAX driver output (hashes.tsv), plus the FULL text of every entry except the bulk
`enumProgram/*` ones (entries.txt), so a failing check can show the changed lines.
"""
import difflib, hashlib, re, sys
from pathlib import Path

BULK = "enumProgram/"
MAX_DIFF_LINES = 60


def split_entries(text: str) -> dict[str, str]:
    out: dict[str, str] = {}
    for chunk in re.split(r"(?m)^### ", text)[1:]:
        name = chunk.split("\n", 1)[0]
        if name in out:
            sys.exit(f"duplicate golden entry name {name!r}")
        out[name] = "### " + chunk if chunk.endswith("\n") else "### " + chunk + "\n"
    return out


def sha(s: str | bytes) -> str:
    return hashlib.sha256(s.encode() if isinstance(s, str) else s).hexdigest()


def collect(capture: Path, drivers: str) -> tuple[dict[str, str], dict[str, str]]:
    entries = split_entries(capture.read_text())
    hashes = {f"lean/{n}": sha(t) for n, t in entries.items()}
    if drivers != "-":
        for f in sorted(Path(drivers).glob("*.py")):
            hashes[f"jax/{f.name}"] = sha(f.read_bytes())
    return entries, hashes


def main() -> int:
    mode, capture, drivers, base = sys.argv[1], Path(sys.argv[2]), sys.argv[3], Path(sys.argv[4])
    entries, hashes = collect(capture, drivers)
    hfile, efile = base / "hashes.tsv", base / "entries.txt"
    full = {n: t for n, t in entries.items() if not n.startswith(BULK)}
    if mode == "capture":
        base.mkdir(parents=True, exist_ok=True)
        old = dict(l.split("\t") for l in hfile.read_text().splitlines()) if hfile.exists() else {}
        if drivers == "-":  # keep the previous driver hashes when drivers were skipped
            hashes.update({k: v for k, v in old.items() if k.startswith("jax/")})
        hfile.write_text("".join(f"{k}\t{v}\n" for k, v in sorted(hashes.items())))
        efile.write_text("".join(full[n] for n in sorted(full)))
        print(f"captured {len(entries)} lean entries ({len(full)} with full text), "
              f"{sum(k.startswith('jax/') for k in hashes)} jax driver outputs -> {base}")
        return 0
    old = dict(l.split("\t") for l in hfile.read_text().splitlines())
    if drivers == "-":
        old = {k: v for k, v in old.items() if not k.startswith("jax/")}
    changed = sorted(k for k in hashes if k in old and hashes[k] != old[k])
    added = sorted(set(hashes) - set(old))
    removed = sorted(set(old) - set(hashes))
    if not (changed or added or removed):
        print(f"golden check: EMPTY DIFF ({len(hashes)} hashes)")
        return 0
    print(f"golden check: DIFF: {len(changed)} changed, {len(added)} added, {len(removed)} removed")
    for label, names in (("changed", changed), ("added", added), ("removed", removed)):
        for k in names[:40]:
            print(f"  {label}: {k}")
        if len(names) > 40:
            print(f"  ... and {len(names) - 40} more {label}")
    old_full = split_entries(efile.read_text())
    shown = 0
    for k in changed:
        n = k[len("lean/"):] if k.startswith("lean/") else None
        if n in old_full and n in full and shown < 3:
            shown += 1
            d = list(difflib.unified_diff(old_full[n].splitlines(), full[n].splitlines(), "baseline", "now", lineterm="", n=0))
            print(f"--- diff of {n} (first {MAX_DIFF_LINES} lines)")
            if not d:
                print("(texts identical: the baseline hash and entries.txt disagree; re-capture is NOT the fix, restore the baseline)")
            for line in d[:MAX_DIFF_LINES]:
                print(line[:400])
    return 1


sys.exit(main())
