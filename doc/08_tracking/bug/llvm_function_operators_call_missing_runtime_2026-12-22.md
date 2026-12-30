# LLVM backend: `>>`, `<<`, `//` on functions and `~>` call runtime functions that do not exist

**Status:** OPEN (P3)
**Date:** 2026-12-22

`src/compiler/70.backend/backend/_MirToLlvm/aggregate_intrinsics.spl` emits calls to `__simple_runtime_compose`, `__simple_runtime_parallel` and `__simple_runtime_layer_connect` for the MIR instructions `Compose`, `Parallel` and `LayerConnect`. No declaration is emitted, and no file under `src` defines any of the three. A declaration alone would only move the failure from the LLVM parser to the linker, so the operators need a real lowering.

The generic intrinsic fallback in the same file has the same gap: a name other than `bounds_check` calls `__simple_intrinsic_<name>` without a declaration. The only producers found are the `bulk_*_hint` and `endian_*_hint` instructions of the older `OptimizationEngine`, which have no runtime function either.

Found by comparing every callee the translator emits with its declarations while fixing `selfhosted_llvm_int_pow_undeclared_simple_pow_2026-12-22`. Not run.

**Partial update (2026-12-24):** `llvm_compose_impl`, `llvm_parallel_impl`, and `llvm_layer_connect_impl` in
`src/compiler/70.backend/backend/_MirToLlvm/aggregate_intrinsics.spl` now fail closed with explicit `codegen_error`
diagnostics matching `src/compiler/70.backend/codegen.spl:415-428` instead of emitting undeclared
`@__simple_runtime_*` calls (verified by `test/01_unit/compiler/backend/llvm_function_operators_fail_closed_spec.spl`).
Kept `OPEN` pending real runtime lowerings for `Compose`, `Parallel`, `LayerConnect`, and the hint intrinsics.
