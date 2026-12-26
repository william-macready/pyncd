"""Run the LN-7 pins against whichever runtime is on sys.argv[1]. Prints OBSERVED outcomes."""
import sys
sys.path.insert(0, sys.argv[1])
import jax
jax.config.update("jax_enable_x64", True)
import jax.numpy as jnp
import evalplan_affine_runtime as rt

new = len(sys.argv) > 2
def rec(shapes, storage="float64", **kw):
    r = {"num_slots": 1, "input_slots": [0], "nodes": [], **kw}
    if new:
        r.update(storage=storage, input_shapes=shapes)
    return r
z = lambda dt, *s: jnp.zeros(s, dtype=dt)
f64, f32 = jnp.float64, jnp.float32

def show(label, call):
    try:
        out = call()
        print(f"{label}: ACCEPTED -> shapes {[tuple(o.shape) for o in out]}")
    except Exception as e:
        print(f"{label}: {type(e).__name__}: {e}")

two = rec([[2]])
show("P1 zero-node (2,)/f64 [neighbour]", lambda: rt.run_plan_positional(two, [z(f64, 2)]))
show("P1 zero-node (1,2)/f64 same count", lambda: rt.run_plan_positional(two, [z(f64, 1, 2)]))
show("P2 zero-node (0,)/f64 empty buffer", lambda: rt.run_plan_positional(two, [z(f64, 0)]))
show("P2 zero-size record (0,) [neighbour]", lambda: rt.run_plan_positional(rec([[0]]), [z(f64, 0)]))
show("P3 f32 (2,) dtype=f32 on f64 record", lambda: rt.run_plan_positional(two, [z(f32, 2)], dtype=f32))
show("P3 f32 record [neighbour]", lambda: rt.run_plan_positional(rec([[2]], "float32"), [z(f32, 2)], dtype=f32))
named = rec([[2]], required_inputs=[("X", 0)], materialized=[("X", 0)])
show("P4 named (2,) [neighbour]", lambda: list(rt.run_named(named, {"X": z(f64, 2)}).values()))
show("P4 named (1,2)", lambda: list(rt.run_named(named, {"X": z(f64, 1, 2)}).values()))
show("P4 named under jit (1,2)", lambda: list(jax.jit(lambda i: rt.run_named(named, i))({"X": z(f64, 1, 2)}).values()))
show("P4 named extra name Y", lambda: list(rt.run_named(named, {"X": z(f64, 2), "Y": z(f64, 5)}).values()))
# a real one-node contraction: Y[i] := A[i]  (identity gather) record, A shape (2,) vs (1,2)
node = {"dest": 1, "output_shape": [2], "terms": [{"iteration_shape": [2], "output_pos": [0], "reduction_pos": [],
        "factors": [{"source_slot": 0, "safe_index": [0, 1], "mask": [True, True]}]}]}
plan = {"num_slots": 2, "input_slots": [0], "nodes": [node]}
if new:
    plan.update(storage="float64", input_shapes=[[2]])
a = jnp.array([3.0, 4.0], dtype=f64)
show("P5 gather (2,) [neighbour]", lambda: rt.run_plan_positional(plan, [a]))
b = jnp.array([[3.0, 4.0]], dtype=f64)
r = None
try:
    r = rt.run_plan_positional(plan, [b])
    print("P5 gather (1,2) same count: ACCEPTED -> out", r[1].tolist())
except Exception as e:
    print(f"P5 gather (1,2) same count: {type(e).__name__}: {e}")
show("P6 gather empty buffer (0,)", lambda: rt.run_plan_positional(plan, [z(f64, 0)]))
try:
    r = rt.run_plan_positional(plan, [z(f64, 0)])
    print("P6 out values", r[1].tolist())
except Exception:
    pass
