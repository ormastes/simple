# Seed interpreter: a plain `fn` method's receiver write escapes through a `me`/`mut` callee

- **Severity:** P2 (silent wrong value semantics; interpreter and JIT disagree)
- **Found:** 2026-12-15, Fable review of `work/seed-toplevel-me-20261215`
- **Component:** Rust seed interpreter call write-back
  (`src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs`,
  method-call self write-back in `src/compiler_rust/compiler/src/interpreter_method/`)
- **Status:** CLOSED (fixed; verified on deployed canonical seed `380c1296513` — `seed_me_writeback_followups_spec` 39/39, `jit_me_writeback_followups_spec` 39/39, `object_provider_cache_cap_spec` 2/2)
- **Related:** `immutable_receiver_field_passed_to_me_param_no_diagnostic_2026-12-15`
  (filed on `work/free-me-copyback-20261215`)

## Reproduction (under `use std.spec`, seed interpreter)

A plain `fn` method of a value struct hands its receiver, or a field of it, to a callee
that writes back; the write reaches the caller's value.

```simple
struct RBox:
    n: i64
    items: [i64]

struct RHolder:
    inner: RBox

me r_push(w: RBox, v: i64):
    w.items.push(v)
    w.n = w.n + v

impl RHolder:
    fn poke(v: i64) -> i64:
        r_push(self.inner, v)    # plain fn: self is a value copy
        self.inner.items.len()

var h = RHolder(inner: RBox(n: 0, items: []))
h.poke(3)                        # h.inner.n is 3 on the branch seed; expected 0
```

| shape inside a plain `fn` method | release seed interpreter | branch seed interpreter | seed JIT (both) |
|---|---|---|---|
| `self.inner.me_method(3)` | 3 | 3 | 0 |
| `free_me(self.inner, 3)` | 0 | 3 | 0 |
| `free_me(self, 3)` | 0 | 3 | 0 |
| `mut_fn(self.inner, 3)` | 0 | 3 | 0 |

The first shape predates the branch; the other three were widened by the free-`me`
receiver write-back fix (`seed_toplevel_me_no_writeback_under_interpreter_2026-12-15`),
which writes the receiver back into the plain method's local `self`, and the method call
then publishes that local `self` to the caller.

## Target semantics

The JIT's: a plain `fn` receiver is a value copy, so nothing done to it, or to a field
of it, reaches the caller. Ideally the frontend diagnoses passing an immutable receiver
(or its field) to a `me`/`mut` parameter (see the related bug).

## Root cause

The method-call executors `exec_function_with_self_return` / `exec_function_with_self_return_values`
(`src/compiler_rust/compiler/src/interpreter_method/special/execution.rs:314` and `:543` before the
fix) returned the callee's final local `self` as the updated receiver for EVERY method, `me` or
plain `fn`, and every caller writes that back to the receiver's place. So any write that reached
the plain method's local `self` -- through a `me`/`mut` callee (the four shapes above) or a direct
`self.n = v` -- was published to the caller. The direct form was also wrong (interpreter 5, JIT 0),
which this fix changes too.

## Fix (work/seed-me-followups-20261215)

For a plain (non-`me`) method of a value-type struct, `plain_method_value_receiver`
(`interpreter_call/core/function_exec.rs`) captures the receiver's NON-container fields
(recursively through nested objects; Array/Dict/ByteArray fields are not captured), and
`publish_method_receiver` restores them into the callee's final `self`. Container writes carry,
scalar writes do not, and the snapshot pins no container, so an in-place `self.items.push(v)` never
copies the array. `me` methods and reference-type (`class`) receivers, including a class-typed field
of a struct receiver, are unchanged. Inside the plain method the local `self` still sees the write
(`hop_free_inner` returns 3 while the caller keeps 0, matching the JIT).

A cached, budgeted, fail-closed scan of the body (`plain_method_self_container_fields`, cleared with
`FUNCTION_MODULE_OWNER`) skips the snapshot when every write-capable use of `self` is a container
field at entry; any other body pays O(non-container fields) per call and no container copy.

Review history: the first version (6df663d) held the caller's whole field map for the call. Any
body the scan could not clear (`G(name: self.name, tests: self.tests.push(t))`,
`val k = self.helper()` then `self.items.push(v)`) then copied the array on every call -- quadratic
(Fable NO-GO at baa40c2969e). Replaced by the scalar snapshot above; probes (startup-subtracted,
user+sys, release tip 0c2f5bdf9b9 vs fix): builder 10k/20k and helper+push 10k/20k are linear and
equal to base.

The same rule exposed `compiler/99.loader/loader/object_provider.spl`: plain `fn get_module_bytes` /
`get_object` / `get_reader` / `get_exported_code` bumped the cache counts through `me cache_smf` /
`me cache_object`, so the size cap relied on the leak. They are `me` now (callers in
`module_loader.spl` bind the provider with `var`); `test/01_unit/compiler/loader/object_provider_cache_cap_spec.spl`
fails 0/2 with the old plain methods on the fixed seed and passes 2/2 with `me`.

Specs (same cases, engine differential): `test/01_unit/compiler/backend/seed_me_writeback_followups_spec.spl` (interpreter) and `test/01_unit/compiler/95.interp/interpreter/jit_me_writeback_followups_spec.spl` (`@jit_spec_entry`, cranelift JIT).
Red on the base seed: all four shapes publish 3. Green: 0 on both engines, `items` still carries
(len 1), a `me` method hop still publishes 3, a class receiver keeps reference semantics (5).
