# Self-hosted Cranelift, C and LLVM-library backends answer 0 for a negative integer exponent

**Status:** VERIFICATION PENDING (P3) — all four backend/const-fold fixes verified by unit specs on seed (2026-12-31); awaiting Stage-2 native binary proof.
**Date:** 2026-12-22

`2 ** -1` on integers is a runtime error (`negative exponent not supported for integers`, exit 1) on a seed built from current source, on both interpreters and, since 2026-12-22, on the self-hosted LLVM text backend. The installed seed of 5 December (`bin/local/simple`, sha256 7822808ad2d7) is older than that fix: its default JIT run prints 1 with exit 0, and only its interpreter reports the error (`int_pow_negative_exponent_lanes_differ_2026-12-09.md`). Four self-hosted places answered 0. All four are changed; no Stage 2 with all of the changes has been run yet.

| place | changed in |
|---|---|
| `cranelift_codegen_adapter.spl`, `cl_translate_integer_power` | 1a6cf208ea0 |
| `mir_fold_binop` in `src/compiler/50.mir/mir_instruction_graph.spl` | d7bacb601c0 |
| `src/plugins/backend_c/_CBackendTranslate/class_core.spl` and `c_backend_translate_ops.spl` | 6f0b193c4ca |
| `src/plugins/backend_llvm_lib/llvm_lib_translate_expr.spl` | 6f0b193c4ca, 291317eddb6 (target gate) |

`__simple_pow` (`src/runtime/runtime_core_intrinsics_impl.h`) still returns 0 for a negative exponent, so the callers check first. It also reads an unsigned exponent of 2^63 or more as negative; since 291317eddb6 the C and LLVM-library backends pass it half the exponent, so `1u64 ** 2^63` is 1 there as on Cranelift.

Found by reading the source while fixing `selfhosted_llvm_int_pow_undeclared_simple_pow_2026-12-22`. Not run. The rule is in `int_pow_negative_exponent_lanes_differ_2026-12-09.md`.
