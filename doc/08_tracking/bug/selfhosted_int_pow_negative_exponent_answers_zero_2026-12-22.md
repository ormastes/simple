# Self-hosted Cranelift, C and LLVM-library backends answer 0 for a negative integer exponent

**Status:** OPEN (P3)
**Date:** 2026-12-22

`2 ** -1` on integers is a runtime error (`negative exponent not supported for integers`, exit 1) on the seed, on both interpreters and, since 2026-12-22, on the self-hosted LLVM text backend. These self-hosted places still answer 0:

| place | why |
|---|---|
| `cranelift_codegen_adapter.spl`, `cl_translate_integer_power` | stores 0 when the exponent is negative |
| `src/plugins/backend_c/_CBackendTranslate/class_core.spl` and `c_backend_translate_ops.spl` | call `__simple_pow` |
| `src/plugins/backend_llvm_lib/llvm_lib_translate_expr.spl` | calls `__simple_pow` |
| `mir_fold_binop` in `src/compiler/50.mir/mir_instruction_graph.spl` | folds through `__simple_pow`; reached only from the older `OptimizationEngine` and `codegen_enhanced.spl` |

`__simple_pow` (`src/runtime/runtime_core_intrinsics_impl.h`) returns 0 for a negative exponent. `test/fixtures/compiler/mir_integer_pow_abi_native.spl` expects the folded 0 for `7 ** -1` and `0 ** -2`, so it must change with the fold.

Found by reading the source while fixing `selfhosted_llvm_int_pow_undeclared_simple_pow_2026-12-22`. Not run. The rule is in `int_pow_negative_exponent_lanes_differ_2026-12-09.md`.

The LLVM-library backend has a second gap in the same place. `__simple_pow` is declared as `i64 (i64, i64)`, but a `u8`, `u16` or `u32` operand is passed without widening, and the `i64` result is not narrowed. Since 2026-12-22 MIR gives `a ** b` on two `u8`, `u16` or `u32` values that same narrow type, so the result slot is narrow as well. The C backend casts its result and is not affected.
