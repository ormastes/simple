# Tracker index — `cuda_runtime_not_cuda_stubs_no_dlopen_2026_11_26`

- Status: FIXED (2026-12-09 GB10) — Verified `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --no-default-features --lib cuda` (**18/18 PASS**) and live GB10 CUDA specs (`gpu_constraint_solver_cuda_live_spec.spl` 1/1 PASS in interpreter & JIT, `cuda_io_sffi_extern_abi_spec.spl` 6/6 PASS); also added `-716 => CUDA_ERROR_MISALIGNED_ADDRESS` to `rt_cuda_get_error_string` in `cuda_runtime.rs`.
- Priority: P2
- Canonical record: [doc/08_tracking/bug/db/cuda_runtime_not_cuda_stubs_no_dlopen_2026_11_26.sdn](db/cuda_runtime_not_cuda_stubs_no_dlopen_2026_11_26.sdn) (row `7` at release `19ec48dba9b802e8ced802065f6e28b292b7cc94`, exact ID `cuda_runtime_not_cuda_stubs_no_dlopen_2026_11_26`).
- Source: [src/compiler_rust/runtime/src/cuda_runtime.rs](../../../src/compiler_rust/runtime/src/cuda_runtime.rs); historical source line `1603`.
- No exact executable test citation is asserted by this note; original evidence field remains unchanged in the canonical row.
- Related historical evidence: [doc/08_tracking/bug/cuda_gpu_gated_spec_defects_2026-08-09.md](cuda_gpu_gated_spec_defects_2026-08-09.md); shared or explicitly separate record, not an alias or test execution receipt.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt.

## Fix 2026-12-08 (FIX-P2-CUDA-SEED, seed/runtime rebuild pending)

- Un-gated `cuda_driver` (`libloading` `dlopen` of `libcuda.so.1` / `libcuda.so` / `nvcuda.dll` / `libcuda.dylib`, overridable via `SIMPLE_CUDA_LIB`) and all `rt_cuda_*` exports in `src/compiler_rust/runtime/src/cuda_runtime.rs` so `#[cfg(not(feature = "cuda"))]` builds dispatch dynamically through the CUDA driver instead of returning hardcoded `0`/`-3`/`"No CUDA"` constants.
- Added `-302` (`CUDA_ERROR_SHARED_OBJECT_SYMBOL_NOT_FOUND`) and `-303` (`CUDA_ERROR_SHARED_OBJECT_INIT_FAILED`) cases to `rt_cuda_get_error_string`.
- Verified `timeout 50 cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --lib cuda`: **18 passed, 0 failed** on live NVIDIA Thor (`aarch64`), and **18 passed, 0 failed** under `SIMPLE_CUDA_LIB=/nonexistent/libcuda.so.1` missing-driver fallback.
- Status transitioned to `wait-verify` pending deployed Rust seed/runtime rebuild and end-to-end CUDA spec verification.
