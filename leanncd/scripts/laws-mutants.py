#!/usr/bin/env python3
"""Run the A4 law mutants (papers/a4_laws_mutations_post.json) DIRECTLY against test/Laws/LawsTest.lean.

Why not `mutation-manifest.sh`: LawsTest imports the existing test modules for its corpora, so a mutant that an
existing test also catches fails THAT module's build first and LawsTest is never reached (the manifest then reports
a missing `expect`). Here each mutant is applied, the production library `LeanNCD` is rebuilt, and LawsTest.lean is
elaborated on its own (`lean-file.sh`, which reads the already-built, unmutated test oleans), so the verdict is
about the law alone. A mutant is killed iff the law named by its `expect` string is reported VIOLATED.

Usage: laws-mutants.py [label-key ...]   (key = first word of a label, e.g. A4-L3; none = all)
Run sequentially, never concurrently with another build in the same checkout; each mutant costs a LeanNCD rebuild
(about 5-15 min). The file is restored in a `finally` block. Exit 1 if any mutant survives.
"""
import json, pathlib, subprocess, sys

W = pathlib.Path(__file__).resolve().parent.parent
MANIFEST = W.parent / "papers" / "a4_laws_mutations_post.json"


def main(only):
    survived = 0
    for e in json.loads(MANIFEST.read_text()):
        key = e["label"].split()[0]
        if only and key not in only:
            continue
        p = W / e["file"]
        orig = p.read_text()
        assert orig.count(e["old"]) == 1, f"{key}: old text not unique"
        p.write_text(orig.replace(e["old"], e["new"]))
        try:
            b = subprocess.run(["bash", "scripts/lake-build.sh", str(W), "LeanNCD"], cwd=W, capture_output=True, text=True)
            law = subprocess.run(["bash", "scripts/lean-file.sh", str(W), "test/Laws/LawsTest.lean"],
                                 cwd=W, capture_output=True, text=True)
            out = law.stdout + law.stderr
            killed = all(x in out for x in e["expect"])
            print(f"{key}: {'KILLED' if killed else 'SURVIVED'} (LeanNCD build exit {b.returncode})", flush=True)
            if not killed:
                survived += 1
                print(out[-800:], flush=True)
        finally:
            p.write_text(orig)
    return 1 if survived else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
