# Wave L Lane L1 — Rust CUDA `dl_ensure_context` Fix Evidence

- **Date:** `2026-12-21`
- **Session ID:** `wave-l1-rust-cuda-ctx-fix`
- **Branch:** `work/rel100-carbon-wave-l1-rust-cuda-ctx-fix-20261221`
- **Base Commit (`source_sha`):** `7657ec53edbfe98dad3e5243d9f4e5ba96b7a18b`
- **Environment:** `linux_aarch64_gb10_cuda` (`NVIDIA GB10, 580.173.02, [N/A], [N/A], 0 %`)
- **Rebuilt Bootstrap Seed (`artifact_digest`):** `a4f0c1cc5eab853aa2946113be84f7b10d85845ef65130a20a3c4b526346436e`
- **Bug Closed:** `cuda_interpreter_f64_compute_ops_sentinel_2026_11_26` (`P3`, `verification_pending` -> `fixed`)

---

## Root Cause & Minimal Fix

In `src/compiler_rust/compiler/src/interpreter_extern/gpu.rs`, the `#[cfg(not(feature = "cuda"))]` dlopen paths of four memory/transfer shims omitted `dl_ensure_context(fns)`, unlike the 14 other dlopen paths in `gpu.rs` and the statically linked `#[cfg(feature = "cuda")]` runtime in `src/compiler_rust/runtime/src/cuda_runtime.rs` (`ensure_default_context_current()`):

1. `rt_cuda_mem_alloc_fn` (`gpu.rs:2302-2329`)
2. `rt_cuda_mem_free_fn` (`gpu.rs:2331-2351`) — calls `dl_ensure_context(fns)` before `note_device_free` so device tracking is preserved if context acquisition fails, and returns `cuda_driver_status(r)` to match the negative driver-error ABI in `cuda_runtime.rs:2030-2040`
3. `rt_cuda_memcpy_htod_fn` (`gpu.rs:2353-2373`)
4. `rt_cuda_memcpy_dtoh_fn` (`gpu.rs:2375-2395`)

Checks performed:
- `dl_ensure_context(fns)` (`gpu.rs:1727-1755`) calls `cuCtxGetCurrent` first and returns `0` immediately when a caller-created CUDA context is already current, preserving explicit contexts without touching `DL_DEFAULT_CTX`. On failure it returns negative CUDA driver status (`-(rc as i64)` / `dl_status(...)`).
- `rt_cuda_init_fn` (`gpu.rs:1427-1440`) was left unchanged because `rt_cuda_init()` in `src/compiler_rust/runtime/src/cuda_runtime.rs:1724-1729` also calls only `init_cuda()` without creating a context.

---

## Verification Results

### 1. Rust Unit Tests (`simple-compiler`, `--no-default-features`)

- Command: `cargo test -p simple-compiler --no-default-features --lib interpreter_extern::gpu` (run inside `src/compiler_rust` via `systemd-run --user --scope -p MemoryMax=8G`, `CARGO_BUILD_JOBS=2`)
- Result: **`14 passed; 0 failed; 0 ignored; 0 measured; 6311 filtered out`** (`0.34s`, `RC=0`)
- Receipt: `rcpt_l1_cargo_gpu_tests_20261221` (`execution_mode=rust_cargo_test`, empty `artifact_digest`)

### 2. Bootstrap Seed Rebuild

- Command: `cargo build --profile bootstrap --bin simple` (run inside `src/compiler_rust` via `systemd-run --user --scope -p MemoryMax=8G`, `CARGO_BUILD_JOBS=2`)
- Result: Finished `bootstrap` profile [optimized] target(s) in `3m 47s` (`RC=0`)
- Artifact SHA-256: `a4f0c1cc5eab853aa2946113be84f7b10d85845ef65130a20a3c4b526346436e`

### 3. Live GB10 CUDA Execution (Rebuilt Seed, `SIMPLE_LIB=src SIMPLE_RUST_SEED_WARNING=0`)

- GPU status: `NVIDIA GB10, 580.173.02, [N/A], [N/A], 0 %`
- Direct standalone probe (no explicit context):
  - `avail=1 init=0 alloc_ok=true h2d=0,0 bop=0 d2h=0 res=4.5 free=0,0,0` (`RC=0`) — confirms zero early-return in live specs.
- `test/02_integration/gpu/cuda_f64_compute_ops_live_spec.spl --mode=interpreter --no-session-daemon`:
  - **`Passed: 1, Failed: 0, Results: 1 total, 1 passed, 0 failed`**, `Duration: 882ms`, `RC=0`
  - Prior failure `rcpt_k3_b3_live_spec_20261221` (`-201 CUDA_ERROR_INVALID_CONTEXT`) marked `stale`.
- `test/02_integration/gpu/cuda_f64_compute_ops_ctx_live_spec.spl --mode=interpreter --no-session-daemon`:
  - **`Passed: 1, Failed: 0, Results: 1 total, 1 passed, 0 failed`**, `Duration: 752ms`, `RC=0`
  - Confirms all 7 `rt_cuda_f64_*` PTX kernels execute cleanly and `dl_ensure_context` preserves explicit caller-created CUDA contexts.
- `test/01_unit/lib/nogc_sync_mut/gpu/cuda_peer_sffi_spec.spl --mode=interpreter --no-session-daemon`:
  - **`Passed: 2, Failed: 0, Results: 2 total, 2 passed, 0 failed`**, `Duration: 743ms`, `RC=0`

---

## Tracking Closure Notes

- **Status:** `verification_pending` -> `fixed` (`CLOSED (P3)`)
- **CU-015 close evidence:**
  - Reproducer: `test/02_integration/gpu/cuda_f64_compute_ops_live_spec.spl` (`1/1 PASS`, standalone)
  - Prevention: `test/01_unit/lib/nogc_sync_mut/gpu/cuda_peer_sffi_spec.spl` (`2/2 PASS`)
  - Full 7-op explicit-context coverage: `test/02_integration/gpu/cuda_f64_compute_ops_ctx_live_spec.spl` (`1/1 PASS`)
- **Resolved blockers removed:** `blk_thor_gpu_reset_20261219` (Thor-host-specific; does not reproduce on GB10) and `blk_k3_cuda_live_spec_invalid_context_20261221` (fixed by `dl_ensure_context(fns)` in `gpu.rs`).
- **New receipts:** `rcpt_l1_live_spec_20261221`, `rcpt_l1_peer_sffi_20261221`, `rcpt_l1_ctx_all7_20261221`, `rcpt_l1_cargo_gpu_tests_20261221`.
- **Stale receipt:** `rcpt_k3_b3_live_spec_20261221`.
- **Historical receipts preserved:** `rcpt_k3_b3_peer_sffi_20261221`, `rcpt_k3_b3_ctx_all7_20261221`.
- **Historical estimates preserved:** `est_init_active`, `est_k3_active`; appended `est_l1_active` (`not_applicable`).
