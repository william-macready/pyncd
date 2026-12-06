"""Fast differential for the Iverson-lift fixtures only (`kv_hist`, `lin_hist`, `dp_segment`, `kv_nat`, `kv_nat_inl`,
`kv_nat_inl_win`, `kv_nat_qinl`, `kv_nat_empty`, `kv_nat_win`, `kv_nat_zero`, `kv_mh`, `kv_mh_inl`, `kv_mh_dep`, `kv_nrm`, `kv_l2`,
`kv_nrm_win`, `kv_l2_win`, `kv_nrm_inl`, `kv_l2_inl`, `dp_realhist`, `dp_empty`, `dp_min_segment`, `dp_min_realhist`,
`dp_min_empty`).

Runs `run_fixture` (Lean vs JAX eager + jit) on the twenty-four fixtures (suffix `32` for binary32), then
`iverson_hist_pins`, `kv_nat_pins`, `kv_mh_pins`, `kv_norm_pins`, `dp_grad_pins`, `kv_nat_zero_pins`,
`dp_realhist_pins`, `dp_empty_pins`, `dp_min_segment_pins`, `dp_min_realhist_pins` and `dp_min_empty_pins`, from
`evalplan_nonlin_smoke.py`: the same code the full verifier runs on those fixtures, without the other ~67 fixtures
(seconds per precision instead of about 460 s).

Usage: evalplan_nonlin_ivlift_fast.py float64|float32 GENERATED_MODULE
(the argument shape of `evalplan_nonlin_smoke.py`, so `mutation_python_manifest.py` can run it as an entry's
`"verifier": "evalplan_nonlin_ivlift_fast"` against `.cache/generated_evalplan_nonlin_ivlift_fast{64,32}.py`,
which are symlinks to the generated nonlin modules `generated_evalplan_nonlin_smoke{64,32}.py`).
It is NOT a substitute for the full runner, which is a final gate.
MUTATION_ONLY selects comma-separated fixture base names or pin function names;
unset or empty runs the full verifier.
"""
import importlib.util
import os
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import evalplan_nonlin_smoke as sm  # noqa: E402  (reads sys.argv[1] for the precision)

t0 = time.time()
spec = importlib.util.spec_from_file_location("gen_nonlin", Path(sys.argv[2]).resolve())
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
by = {f["name"]: f for f in mod.FIXTURES}
sfx = "" if sys.argv[1] == "float64" else "32"
names = ["kv_hist", "lin_hist", "dp_segment", "kv_nat", "kv_nat_inl", "kv_nat_inl_win", "kv_nat_qinl", "kv_nat_empty", "kv_nat_win", "kv_nat_zero", "kv_mh", "kv_mh_inl",
         "kv_mh_dep", "kv_nrm", "kv_l2", "kv_nrm_win", "kv_l2_win", "kv_nrm_inl", "kv_l2_inl", "dp_realhist", "dp_empty",
         "dp_min_segment", "dp_min_realhist", "dp_min_empty"]
pins = ["iverson_hist_pins", "kv_nat_pins", "kv_mh_pins", "kv_norm_pins", "dp_grad_pins",
        "kv_nat_zero_pins", "dp_realhist_pins", "dp_empty_pins", "dp_min_segment_pins",
        "dp_min_realhist_pins", "dp_min_empty_pins", "zero_scan_node_pins", "zero_scan_capture_write_pins"]
only = os.environ.get("MUTATION_ONLY", "")
if only:
    items = only.split(",")
    for item in items:
        if item not in names and item not in pins:
            print(f"unknown MUTATION_ONLY item: {item!r}", file=sys.stderr)
            sys.exit(2)
    names = [n for n in names if n in items]
    pins = [p for p in pins if p in items]
    if not names and not pins:
        print(f"MUTATION_ONLY runs nothing: {items!r}", file=sys.stderr)
        sys.exit(2)
    print(f"only: {items}")
else:
    pins = [p for p in pins if p not in ("zero_scan_node_pins", "zero_scan_capture_write_pins")]
for n in names:
    sm.run_fixture(by[n + sfx])
print(f"run_fixture ok: {[n + sfx for n in names]}")
for p in pins:
    getattr(sm, p)(by, sfx)
print(f"wall {time.time() - t0:.1f}s")
