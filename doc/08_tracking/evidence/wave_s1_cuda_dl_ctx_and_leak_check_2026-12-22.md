# Wave S1 Evidence: CUDA dlopen `dl_ensure_context` Fix & `leak_check` Verification (2026-12-22)

- **Branch:** `work/rel100-carbon-wave-s1-cuda-dl-ctx-and-leak-check-20261222`
- **Base commit (`S_BASE`):** `f9cad8f87e6452e170d8f3ae1db2c0830dd396a1`
- **Commit 1 (`FIX_SHA`):** `6bb73de6ffc98925534d681f6410353f81478ca2`
- **Host / GPU:** `linux_aarch64`, NVIDIA GB10 (driver `580.173.02`, CUDA `13.0`)
- **Frozen base seed SHA-256:** `b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`
- **Rebuilt bootstrap seed SHA-256:** `12c32a42b8c74063bace1937cd14c6f3e4ca8b97c978594303a41d5a8c6566c2`

## 1. Rust Fix: `dl_ensure_context(fns)` Parity in `interpreter_extern/gpu.rs`

Commit `80c21d26610` added `dl_ensure_context(fns)` to `rt_cuda_mem_alloc_fn`, `rt_cuda_mem_free_fn`, `rt_cuda_memcpy_htod_fn`, and `rt_cuda_memcpy_dtoh_fn`, leaving 11 `#[cfg(not(feature = "cuda"))]` dlopen adapters missing the guard compared to `src/compiler_rust/runtime/src/cuda_runtime.rs`'s `ensure_default_context_current()`.

Commit `6bb73de6ffc98925534d681f6410353f81478ca2` adds `let ctx_rc = dl_ensure_context(fns); if ctx_rc != 0 { return Ok(Value::Int(ctx_rc)); }` to:

- `rt_cuda_ctx_synchronize_fn`
- `rt_cuda_memcpy_dtod_fn`
- `rt_cuda_memset_fn`
- `rt_cuda_memset_d32_fn`
- `rt_cuda_module_load_fn`
- `rt_cuda_module_load_data_fn`
- `rt_cuda_module_load_data_bytes_fn`
- `rt_cuda_module_unload_fn`
- `rt_cuda_module_get_function_fn`
- `rt_cuda_launch_kernel_fn`
- `rt_cuda_sync_fn`

`rt_cuda_module_load_data_array_fn` and `rt_cuda_memcpy_htod_array_fn` delegate to `rt_cuda_module_load_data_bytes_fn` and `rt_cuda_memcpy_htod_fn` respectively, and therefore inherit the guard automatically.

### Observed Base-Seed Behavior Note

Initial runs on the frozen base seed failed with `CUDA_ERROR_OUT_OF_MEMORY (-2)` on `cuCtxCreate` and `cuMemAlloc` while GB10 unified-memory host availability dipped to `22Gi` (swap `15Gi/15Gi`). Once host available RAM recovered to `65Gi`, both live CUDA specs and direct no-explicit-context probes succeeded.

### Cargo & Live GB10 Verification (Commit 1)

All Cargo commands ran serially under `systemd-run --user --scope -p MemoryMax=8G` with `CARGO_BUILD_JOBS=2`:

- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --no-default-features --lib interpreter_extern::gpu -- --test-threads=1`: **14 passed; 0 failed** (`0.32s`).
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --lib cuda -- --test-threads=1`: **18 passed; 0 failed** (`1.13s`).
- `cargo build --manifest-path src/compiler_rust/Cargo.toml --profile bootstrap -p simple-driver --bin simple`: **PASS** (`2m 48s`, seed SHA-256 `12c32a42b8c74063bace1937cd14c6f3e4ca8b97c978594303a41d5a8c6566c2`).
- `SIMPLE_CUDA_TEST=1 <rebuilt-seed> test test/02_integration/gpu/gpu_constraint_solver_cuda_live_spec.spl`: **1 total, 1 passed, 0 failed** (`967ms`, `rc=0`).
- `SIMPLE_CUDA_TEST=1 <rebuilt-seed> test test/01_unit/lib/gpu/cuda_io_sffi_extern_abi_spec.spl`: **6 total, 6 passed, 0 failed** (`964ms`, `rc=0`).

## 2. Verification of `[P1] leak_check_missing_canonical_provider_imports_2026_10_12`

Executed on rebuilt bootstrap seed (`12c32a42b8c74063bace1937cd14c6f3e4ca8b97c978594303a41d5a8c6566c2`), `source_sha=6bb73de6ffc98925534d681f6410353f81478ca2`:

- `test/01_unit/compiler/hir/leak_check_import_hygiene_spec.spl`: **3 total, 3 passed, 0 failed** (`Duration: 85551ms`, wall `86996ms`, `rc=0`).
- `test/01_unit/compiler/hir/leak_check_source_hir_closure_bound_spec.spl`: **2 total, 2 passed, 0 failed** (`Duration: 3387ms`, wall `4167ms`, `rc=0`).
- `test/01_unit/compiler/hir/leak_check_source_hir_spec.spl`: **TIMEOUT** at `60s` (`rc=124`, wall `60020ms`).

**Decision:** Held `verification_pending` with fresh receipts (`rcpt_s1_20261222_hygiene`, `rcpt_s1_20261222_bound`, `rcpt_s1_20261222_hir_to`) and active blocker `blk_leak_check_hir_timeout`. Full six-consumer HIR regression still times out under the seed interpreter and requires compiled/native execution.
