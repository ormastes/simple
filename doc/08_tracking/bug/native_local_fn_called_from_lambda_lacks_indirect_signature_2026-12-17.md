# Native MIR rejects a lambda calling a fn declared inside the enclosing fn

Found 2026-12-17 (closeout1-l6-native) while verifying
`native_struct_closure_capture_hang_2026-06-05`.

`native-build --backend=llvm` (Stage 2, 2026-12-15) of
`test/01_unit/compiler/codegen/fixtures/struct_closure_capture_thread_nested.spl`
(`fn worker` declared inside `main`, then called from a `thread_spawn` lambda)
fails with:

    MIR lowering error: indirect callable lacks a proven function signature

The error comes from `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl:12442`.
The interpreter prints the expected value. Moving `worker` to top level
builds and runs (`CLOSURE CAPTURE result=41`). The i64-id workaround in the
2026-06-05 doc has the same shape, so it also fails.

Expected: a local fn named directly in a lambda lowers as a direct call or
as a closure with a known signature.

Prevention: `struct_closure_capture_thread_native_spec.spl` case 2 accepts
either this diagnostic or the right value; it never accepts a hang or the stub 0.
Once this is fixed, tighten that case to require result=1 and verify native_struct_closure_capture_hang_2026-06-05 with its exact repro.
