# LLVM backend: `>>`, `<<`, `//` on functions and `~>` call runtime functions that do not exist

**Status:** VERIFICATION_PENDING (P3)
**Date:** 2026-12-22

`src/compiler/70.backend/backend/_MirToLlvm/aggregate_intrinsics.spl` emits calls to `__simple_runtime_compose`, `__simple_runtime_parallel` and `__simple_runtime_layer_connect` for the MIR instructions `Compose`, `Parallel` and `LayerConnect`. No declaration is emitted, and no file under `src` defines any of the three. A declaration alone would only move the failure from the LLVM parser to the linker, so the operators need a real lowering.

The generic intrinsic fallback in the same file has the same gap: a name other than `bounds_check` calls `__simple_intrinsic_<name>` without a declaration. The only producers found are the `bulk_*_hint` and `endian_*_hint` instructions of the older `OptimizationEngine`, which have no runtime function either.

Found by comparing every callee the translator emits with its declarations while fixing `selfhosted_llvm_int_pow_undeclared_simple_pow_2026-12-22`. Not run.

**Partial update (2026-12-24):** `llvm_compose_impl`, `llvm_parallel_impl`, and `llvm_layer_connect_impl` in
`src/compiler/70.backend/backend/_MirToLlvm/aggregate_intrinsics.spl` now fail closed with explicit `codegen_error`
diagnostics matching `src/compiler/70.backend/codegen.spl:415-428` instead of emitting undeclared
`@__simple_runtime_*` calls (verified by `test/01_unit/compiler/backend/llvm_function_operators_fail_closed_spec.spl`).
Kept `OPEN` pending real runtime lowerings for `Compose`, `Parallel`, `LayerConnect`, and the hint intrinsics.

**Update (2026-12-31, lane17-open-bugs-wave, `9f9e98768c9645ddfe2807054289f1fe5e93f158`):**
- Lowered all five advisory `OptimizationPasses/io_passes.spl` hint intrinsics (`bulk_copy_hint`, `bulk_fill_hint`, `bulk_cmp_hint`, `endian_load_hint`, `endian_store_hint`) as no-op LLVM IR comments in `aggregate_intrinsics.spl` (matching `backend_c`), instead of calling undeclared `@__simple_intrinsic_*`.
- Changed the unknown-intrinsic fallback in `llvm_intrinsic_impl` to fail closed via `codegen_error` for any intrinsic other than `bounds_check` / `index_check` (preserving `bounds_check` / `index_check` guards).
- Verified `test/01_unit/compiler/backend/llvm_function_operators_fail_closed_spec.spl` 6/6 PASS.
- Advanced to `verification_pending` awaiting Stage-2 LLVM rebuild verification; full runtime function-value lowerings for `Compose`/`Parallel`/`LayerConnect` remain unimplemented across all native backends (Cranelift, x86_64 isel, LLVM).
