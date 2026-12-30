# CUDA caller can lose the owner after unconfirmed context teardown

Status: open (P2), 2026-12-24: callers still drop the session after an unconfirmed teardown, see `doc/08_tracking/evidence/vpclean_l3g_2026-12-24.md`
Date: 2026-12-22
Owner: `src/lib/gc_async_mut/gpu/engine2d/cuda_session.spl`

## Symptom

Static Astra review of draft PR `#19458` (`src/lib/gc_async_mut/processing/prores_weighted_dc_cuda.spl`) identified that `CudaSession` could lose or fail to retain a recoverable context owner after an unconfirmed context retirement:

1. `_cleanup()` (invoked by `release()` on zero `ref_count` and `shutdown()`) previously skipped `cuModuleUnload` when `completion_unknown` was set, yet still issued `cuCtxDestroy(self.ctx)` and unconditionally called `_clear_context_state()`, dropping `self.ctx = 0`, resetting `self.completion_unknown = false`, and advancing `self.generation`.
2. `retire_owned_native_context()` returned `false` when `cuda_ctx_destroy(self.ctx) != CUDA_SUCCESS` without recording that `cuCtxDestroy` had already been issued, leaving `is_valid()` true and allowing subsequent `retire_owned_native_context()`, `release()`, or `shutdown()` calls to issue duplicate `cuCtxDestroy` calls on an uncertain handle.
3. `record_retired_native_context(expected_context, expected_generation)` previously required `self.is_valid()` and `self.ref_count == 1`, preventing out-of-band provider reconciliation from finalizing a quarantined or unconfirmed context once native teardown was proved.

## Root Fix in `CudaSession` (`6cea2a27319c84f35fe60fd786f6ea90d3851e09`)

Updated `src/lib/gc_async_mut/gpu/engine2d/cuda_session.spl`:

- Added explicit context retirement state fields on `CudaSession`:
  - `destroy_attempted: bool` (whether `cuCtxDestroy` has been issued in the current context generation)
  - `retirement_unconfirmed: bool` (whether teardown was requested and remains unconfirmed due to sync quarantine, module unload failure, or `cuCtxDestroy` failure)
  - `ctx_destroy_attempts: i64` and `last_destroy_status: i64`
  - `has_retained_unconfirmed_owner() -> bool`
- Tightened `is_valid()`, `_init()`, `adopt_owned_detached_context()`, `free()`, `install_font_module()`, and `ensure_ext_module()` so any quarantined or unconfirmed session retains `self.ctx` while refusing re-initialization, context adoption, activation, memory allocation/free, module loading, and kernel launches.
- Unified context destruction through `_try_destroy_context_once()`:
  - Refuses to issue `cuCtxDestroy` when `completion_unknown`, `destroy_attempted`, or `retirement_unconfirmed` is set (marking `retirement_unconfirmed = true` when `self.ctx != 0`), preventing any duplicate `cuCtxDestroy` across `retire_owned_native_context()`, `release()`, and `shutdown()`.
  - Preserves retry after a proven pre-call refusal (such as `retire_owned_native_context()` when `ref_count != 1`), where `destroy_attempted` remains `false` and `ctx_destroy_attempts` remains `0`.
- Updated `record_retired_native_context(expected_context, expected_generation)` so confirmed out-of-band native teardown finalizes both healthy exclusive (`ref_count == 1`) and quarantined/unconfirmed (`ref_count == 1` or `0`) sessions **exactly once**, clearing context state and incrementing `generation`.
- Made `_cleanup()` idempotent on uninitialized or already-retired (`ctx == 0`) sessions so trailing `shutdown()`/`release()` calls do not advance `generation` a second time.

## 2026-12-22 Verification (`wave-t4-cuda-session-retirement-owner`)

- **Host:** `linux_aarch64` (NVIDIA GB10, Driver `580.173.02`, CUDA `13.0`)
- **Base commit (`T_BASE`):** `0f8b7d784dc77f0700ddcc183a7ca1d785342251`
- **Fix commit (`FIX_SHA`):** `6cea2a27319c84f35fe60fd786f6ea90d3851e09`
- **Frozen seed (`/tmp/wave-t-base-seed`):** SHA-256 `12c32a42b8c74063bace1937cd14c6f3e4ca8b97c978594303a41d5a8c6566c2`
- **Serial test results:**
  - `test/01_unit/lib/gpu/engine2d/cuda_session_retirement_owner_spec.spl`: **6/6 PASS** (`RC=0`)
  - `test/01_unit/lib/gpu/engine2d/cuda_session_contract_spec.spl`: **20/20 PASS** (`RC=0`)
  - `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/cuda_session_module_cache_overflow_spec.spl`: **2/2 PASS** (`RC=0`)
  - `SIMPLE_CUDA_TEST=1 test/01_unit/lib/gpu/cuda_io_sffi_extern_abi_spec.spl`: **6/6 PASS** (`RC=0`)
  - `SIMPLE_CUDA_TEST=1 test/02_integration/gpu/gpu_constraint_solver_cuda_live_spec.spl`: **1/1 PASS** (`RC=0`)
- **Disposition:** Held `verification_pending` (`blk_t4_prores_draft_19458_aot_cuda`) awaiting integration of consumer `src/lib/gc_async_mut/processing/prores_weighted_dc_cuda.spl` from draft PR `#19458` and end-to-end AOT CUDA verification.
- **Evidence:** [doc/08_tracking/evidence/wave_t4_cuda_session_retirement_owner_2026-12-22.md](../evidence/wave_t4_cuda_session_retirement_owner_2026-12-22.md)
