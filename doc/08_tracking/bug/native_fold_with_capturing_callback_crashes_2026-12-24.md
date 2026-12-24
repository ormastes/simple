# Native: `fold` with a callback that uses an outer variable crashes

**Status:** verification pending (needs a rebuilt Phase 3 binary)
**Severity:** P1, crash
**Found:** 2026-12-24 on release/1.0.0 (native LLVM, linux aarch64); review 136 saw the same bus error

```simple
fn main():
    val k = 3
    val xs: [i64] = [1, 5]
    print "{xs.fold(0, \m, x: m + x * k)}"     # expected 18
```

A callback without an outer variable is right. `any` and `all` ask
`rt_closure_func_ptr` for the function and pass the closure as the first argument;
the inline `fold` in `method_calls_literals.spl` calls the callback operand itself.

Repair: `fold` now does the same (`hof_closure_target_v1`, `hof_callback_call_v1`).

Test: `test/01_unit/compiler/mir/list_callback_types_native_spec.spl`.
