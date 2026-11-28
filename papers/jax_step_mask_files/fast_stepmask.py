"""Fast differential for the step-mask fixtures only: run_fixture (Lean vs eager + jit) on the new
fixtures, then kv_stepmask_pins. Usage: fast_stepmask.py float64|float32 <generated module> [names...]"""
import importlib.util
import sys
import time

sys.path.insert(0, "/Users/williammacready/code/python/pyncd/.claude/worktrees/proto-jax-step-mask/leanncd/experiments/jax_bridge")
import evalplan_nonlin_smoke as sm  # noqa: E402  (reads sys.argv[1] for the precision)

t0 = time.time()
spec = importlib.util.spec_from_file_location("gen_nonlin", sys.argv[2])
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
by = {f["name"]: f for f in mod.FIXTURES}
sfx = "" if sys.argv[1] == "float64" else "32"
names = sys.argv[3:] or ["kv_where", "kv_slide"]
for n in names:
    sm.run_fixture(by[n + sfx])
print(f"run_fixture ok: {[n + sfx for n in names]}")
if set(names) >= {"kv_where", "kv_slide"}:
    sm.kv_stepmask_pins(by, sfx)
    for n in names:
        sm.print_conv_stats(n + sfx)
print(f"wall {time.time() - t0:.1f}s")
