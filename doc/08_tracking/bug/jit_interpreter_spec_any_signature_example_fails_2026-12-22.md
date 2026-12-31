# jit_interpreter_spec: the `Any` signature example fails on MIR lowering

**Status:** FIXED (P3)
**Date:** 2026-12-22

`test/01_unit/compiler/backend/jit_interpreter_spec.spl`, example `handles Any, nil, Tuple, and payload enums in cache-key signatures without colliding`, fails with `expected true to equal false`. The other 4 of 5 pass.

`try_jit_compile` on `fn handle_misc(a: Any, b: nil, t: (i64, text), s: Shape)` returns:

```
MIR lowering failed: E-MIR-TYPE-Any: `Any` erased to a tagged i64 slot at MIR lowering (warning under profile ''; fatal under critical)
```

The example requires that the message does not contain `MIR lowering failed`. The text says the finding is a warning under this profile, but the JIT path treats it as a failure. Decide which of the two is right, then change the JIT path or the example.

Measured on the Rust seed (`ff153e6b44e2`, aarch64 Linux). It failed the same way on `d9e47f21f28`, before the work on `stage2_interp_free_fn_same_name_as_method_calls_method_2026-12-22`.
