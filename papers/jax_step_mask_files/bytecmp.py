"""Byte-identity gate: every fixture present in the baseline generated module must render to the
identical JSON text after the change; list the new fixtures and their step axiswise records."""
import importlib.util
import json
import sys


def load(path):
    spec = importlib.util.spec_from_file_location("g", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return {f["name"]: f for f in mod.FIXTURES}


for prec in ("64", "32"):
    base, new = load(sys.argv[1] + f"/gen{prec}.py"), load(sys.argv[2] + f"/gen{prec}.py")
    same = [n for n in base if json.dumps(base[n], sort_keys=True) == json.dumps(new.get(n), sort_keys=True)]
    diff = [n for n in base if n not in same]
    added = [n for n in new if n not in base]
    print(f"binary{prec}: base {len(base)} new {len(new)} identical {len(same)} changed {diff} added {added}")
    for n in added:
        for node in new[n]["plan"]["nodes"]:
            if node.get("kind") == "scan":
                kinds = [k.get("kind", "assign") for k in node["step"]["nodes"]]
                for k in node["step"]["nodes"]:
                    if k.get("kind") == "axiswise":
                        print(f"  {n}: step_count {node['step_count']} step kinds {kinds}")
                        print(f"    axiswise shape {k['shape']} rank {k.get('mask_context_rank')} include {k.get('include')}")
        print(f"  {n}: header counts", new[n].get("counts", "-"), "materialized", [m for m, _ in new[n]["plan"]["materialized"]])
