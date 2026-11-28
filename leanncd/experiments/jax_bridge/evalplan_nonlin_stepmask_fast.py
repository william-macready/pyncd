"""Fast differential for the four step-aware-mask fixtures only (JAX step-aware where masks slice).

Runs `run_fixture` (Lean vs JAX eager + jit) on `kv_where` and `kv_slide` (suffix `32` for binary32), then
`kv_stepmask_pins`, from `evalplan_nonlin_smoke.py`: the same code the full verifier runs on those fixtures,
without the other ~63 fixtures (about 20 s per precision instead of about 460 s).

Usage: evalplan_nonlin_stepmask_fast.py float64|float32 GENERATED_MODULE
(the argument shape of `evalplan_nonlin_smoke.py`, so `mutation_python_manifest.py` can run it as an entry's
`"verifier": "evalplan_nonlin_stepmask_fast"` against `.cache/generated_evalplan_nonlin_stepmask_fast{64,32}.py`,
which are symlinks to the generated nonlin modules; see the plan).

Shipped location: `leanncd/experiments/jax_bridge/` (copied there by the plan's T2 from
`papers/jax_step_mask_files/`). It is NOT a substitute for the full runner, which is a final gate.
"""
import importlib.util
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
names = ["kv_where", "kv_slide"]
for n in names:
    sm.run_fixture(by[n + sfx])
print(f"run_fixture ok: {[n + sfx for n in names]}")
sm.kv_stepmask_pins(by, sfx)
for n in names:
    sm.print_conv_stats(n + sfx)
print(f"wall {time.time() - t0:.1f}s")
