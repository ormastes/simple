# `std.nogc_async_mut.ndarray` split submodules missing explicit `mod` imports in Stage 2 HIR lowering (P1, verification_pending)

## Facts
- Pin: `805680411c3506d0107796cd9d5185575e179f26` (`release/1.0.0`, `run-8056804` Stage 2 admit matrix `compiler_cli_build`).
- Log: `compiler_cli_build.log:2126382,2127740-2127762`:
  `[first-compile-error] HIR lowering error in .../src/lib/nogc_async_mut/ndarray/ndarray_generators.spl: unresolved type: NDArray` / `unresolved type: Float64` (`[ERROR] phase 3 FAILED` + `147 further phase 3 error(s)`).
  Also emitted `[hir-reexport-chase-unresolved]` and `[hir-callable-dep-origin-unresolved]` on `ndarray_generators`, `ndarray_simd`, and `ndarray_impl_ops`.
- Root cause: `NDArray`, `Float64`, `Float32`, `Int64`, `BoolVal`, and `make_*_array` are declared in `src/lib/nogc_async_mut/ndarray/mod.spl`. The split submodules `ndarray_generators.spl`, `ndarray_simd.spl`, and `ndarray_impl_ops.spl` only imported `std.common.science_math.ndarray.*` and relied on `mod.spl` being lowered in the same compilation batch. When Stage 2 `file -> obj` worker `0/2@0` compiled `ndarray_generators.spl` without `mod.spl` in its 64-module batch, HIR lowering failed with unresolved `NDArray` and `Float64`. Additionally, `fn _ndarray_sqrt_f64` was defined unused at the bottom of `ndarray_generators.spl` and called without import in `ndarray_impl_ops.spl`, while `mod.spl` carried an unused `use std.ndarray.ndarray_generators.*`.

## Fix
- Added explicit `use std.nogc_async_mut.ndarray.mod.{...}` imports in `ndarray_generators.spl`, `ndarray_simd.spl`, and `ndarray_impl_ops.spl`, marked public generator entrypoints in `ndarray_generators.spl` `pub fn`, moved `fn _ndarray_sqrt_f64` to `ndarray_impl_ops.spl`, and removed the unused `use std.ndarray.ndarray_generators.*` from `mod.spl`.
- Verified via T1 Stage 2 native-build LLVM probes on `origin/release/1.0.0`: isolated `ndarray_generators` (`probe1`), isolated `ndarray_simd` + `ndarray_impl_ops` (`probe2`), and `std.ndarray.*` (`probe3`) all built cleanly (`rc=0`, zero HIR unresolved warnings) and executed cleanly.
- Reproducer: `test/01_unit/lib/nogc_async_mut/ndarray_isolated_submodule_imports_repro_spec.spl`
- Prevention: `test/01_unit/lib/nogc_async_mut/ndarray_submodule_mod_import_prevention_spec.spl`

## Status
Status: verification_pending (fix and unit specs verified via seed and Stage 2 T1 native probes; awaiting full Stage 2 admit matrix + Stage 4 qualification on `release/1.0.0`).


## Verification Sweep (`carb2-L1`, 2026-12-18)
- **Status:** `closed` (`disposition=fixed`; base `03f158655a4`, fix `d763b589294`)
- `test/01_unit/lib/nogc_async_mut/ndarray_isolated_submodule_imports_repro_spec.spl` (SEED): **2/2 PASS** (`rcpt_carb2_l1_ndarray_repro`)
- `test/01_unit/lib/nogc_async_mut/ndarray_submodule_mod_import_prevention_spec.spl` (SEED): **2/2 PASS** (`rcpt_carb2_l1_ndarray_prev`)
- `STAGE2 native-build` (`519d0a7279b1594d9d414a51528d97c924e265640529cd81d64221b44690dea7`) isolated probe importing `ndarray_generators`, `ndarray_simd`, `ndarray_impl_ops`, and `mod.{Float64}`: **BUILD=0, RUN=0** (`probe2_ndarray: pass`, `rcpt_carb2_l1_ndarray_stage2`)
