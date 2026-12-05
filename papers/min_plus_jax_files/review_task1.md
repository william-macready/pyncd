### P3 — Table lookups introduce a hashability requirement

**File/functions:** `leanncd/experiments/jax_bridge/evalplan_affine_runtime.py`, `_algebra` (189–190), `_run_scan_node` (550–556).

**Evidence command:**
```sh
/usr/bin/git -C /Users/williammacready/code/python/pyncd/.claude/worktrees/min-plus-exec show e8f70a06ae6007b839561dcb9199cdcdeb07748c -- leanncd/experiments/jax_bridge/evalplan_affine_runtime.py
```

Relevant output:
```diff
-    if tag == "max_plus":
+    if tag in list(_TROPICAL):
+        semantics, reduce_op, reduce_id, name = _TROPICAL[tag]
```
State construction likewise replaces the equality-based conditional with `_STATE_INIT[i]`.

**Static counterexamples—not executed:** With `node["algebra"] = np.array("max_plus")` and missing semantics, the parent reaches `ValueError("max-plus requires ordered_max_plus_v1 semantics")`; T1 instead attempts to hash the array and raises `TypeError`. A scalar array `"zero"` in otherwise valid `state_init` metadata passes both membership checks, but T1’s subsequent lookup fails where the parent initializes zero.

This affects non-emitted metadata, not ordinary Lean-generated records, but breaks strict behaviour/error preservation.

**Suggested remedy:** Retrieve the row using the canonical table key matched by equality, rather than hashing the supplied tag/marker.

---

**Outside findings:** Review completed across all eight immutable diffs and ten re-anchors. No builds, tests, or writes. Under 60 turns; context peak and cumulative tokens unmeasured.

## Controller adjudication

No action within this slice. The finding concerns non-emitted NumPy-array metadata instead of the string algebra tags and state-init markers emitted by the bridge. It does not identify a difference for a supported Lean-generated record, an unknown string tag/marker, or the refactor's load-bearing admission/rendering paths. Preserving accidental acceptance/error behavior for array-valued metadata is not required to execute this plan and would widen the fixed-patch scope. Parked input-validation compatibility issue; rough cost about one Direct dispatch if the owner elects to support such metadata. The static counterexamples were not executed, as the reviewer reports. No patch, manifest, expect or source edit made.
