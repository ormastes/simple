# Wave T Lane T4 — Pure-Simple `CudaSession` Unconfirmed Retirement Owner (2026-12-22)

- **Lane:** Wave T Lane T4 (`wave-t4-cuda-session-retirement-owner`)
- **Branch:** `work/rel100-carbon-wave-t4-cuda-session-retirement-owner-20261222`
- **Base commit (`T_BASE`):** `0f8b7d784dc77f0700ddcc183a7ca1d785342251`
- **Code + Spec commit (`FIX_SHA`):** `6cea2a27319c84f35fe60fd786f6ea90d3851e09`
- **Host:** `linux_aarch64` (NVIDIA GB10, Driver `580.173.02`, CUDA `13.0`)
- **Frozen Bootstrap Seed:** `/tmp/wave-t-base-seed` (SHA-256 `12c32a42b8c74063bace1937cd14c6f3e4ca8b97c978594303a41d5a8c6566c2`)
- **Host Memory Snapshot (during live CUDA execution):** `Mem: 121Gi total, 58Gi used, 58Gi free, 44Gi shared, 50Gi buff/cache, 63Gi available; /dev/shm: 61G total, 57G used, 4.4G avail`

## 1. State-Machine Fix Summary (`src/lib/gc_async_mut/gpu/engine2d/cuda_session.spl`)

1. **Retained Owner on Quarantine or Unconfirmed Teardown:**
   - Added `destroy_attempted: bool`, `retirement_unconfirmed: bool`, `ctx_destroy_attempts: i64`, `last_destroy_status: i64`, and `has_retained_unconfirmed_owner() -> bool` on `CudaSession`.
   - `is_valid()` is now `false` whenever `completion_unknown`, `destroy_attempted`, or `retirement_unconfirmed` is `true`.
   - `_init()`, `adopt_owned_detached_context()`, `activate()`, `alloc()`, `free()`, `load_module()`, `install_processing_module()`, `install_font_module()`, `ensure_ext_module()`, and all `launch_*()` methods refuse work/re-init/free while retaining `self.ctx`.
2. **Never Retry Uncertain `cuCtxDestroy`:**
   - Centralized context destruction in `_try_destroy_context_once()`.
   - When `completion_unknown` is `true`, teardown sets `retirement_unconfirmed = true` and returns `false` without issuing `cuModuleUnload` or `cuCtxDestroy` (`destroy_attempted == false`, `ctx_destroy_attempts == 0`).
   - When `cuCtxDestroy` fails in `retire_owned_native_context()` or `_cleanup()`, `destroy_attempted` and `retirement_unconfirmed` become `true` (`ctx_destroy_attempts == 1`), `self.ctx` is retained, `_clear_context_state()` is skipped, and all subsequent `retire_owned_native_context()`, `release()`, and `shutdown()` calls refuse duplicate `cuCtxDestroy`.
   - Proven pre-call refusals (e.g., `retire_owned_native_context()` while `ref_count == 2`) leave `destroy_attempted == false` so retirement succeeds once the session returns to `ref_count == 1`.
3. **Single Finalization & Generation Increment on Confirmed Teardown:**
   - `record_retired_native_context(expected_context, expected_generation)` now accepts both healthy exclusive (`ref_count == 1`) and quarantined/unconfirmed (`ref_count == 1` or `0`) detached/native contexts matching `(expected_context, expected_generation)`, clearing state and incrementing `generation` **exactly once** and rejecting duplicate or mismatched calls.
   - `_cleanup()` no-ops on uninitialized or already-cleared (`ctx == 0`) sessions so trailing `shutdown()`/`release()` calls never double-increment `generation`.

## 2. Serial Spec & Live NVIDIA GB10 CUDA Results (`source_sha=6cea2a27319c84f35fe60fd786f6ea90d3851e09`)

All specs executed strictly serially on `/tmp/wave-t-base-seed` (`artifact_digest=12c32a42b8c74063bace1937cd14c6f3e4ca8b97c978594303a41d5a8c6566c2`):

| Spec | Env | Verdict | Counts | RC |
|---|---|---|---|---|
| `test/01_unit/lib/gpu/engine2d/cuda_session_retirement_owner_spec.spl` | default | `OK` | `declared>=6 executed=6 passed=6 failed=0 skipped=0` | `0` |
| `test/01_unit/lib/gpu/engine2d/cuda_session_contract_spec.spl` | default | `OK` | `declared>=20 executed=20 passed=20 failed=0 skipped=0` | `0` |
| `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/cuda_session_module_cache_overflow_spec.spl` | default | `OK` | `declared>=2 executed=2 passed=2 failed=0 skipped=0` | `0` |
| `test/01_unit/lib/gpu/cuda_io_sffi_extern_abi_spec.spl` | `SIMPLE_CUDA_TEST=1` | `OK` | `declared>=3 executed=6 passed=6 failed=0 skipped=0` | `0` |
| `test/02_integration/gpu/gpu_constraint_solver_cuda_live_spec.spl` | `SIMPLE_CUDA_TEST=1` | `OK` | `declared>=1 executed=1 passed=1 failed=0 skipped=0` | `0` |

## 3. Tracking Disposition

| Bug ID | Sev | Prior Status | New Status | Blocker |
|---|---|---|---|---|
| `cuda_session_unconfirmed_retirement_owner_2026-12-22` | P2 | `open` | **`verification_pending`** | `blk_t4_prores_draft_19458_aot_cuda` — consumer `src/lib/gc_async_mut/processing/prores_weighted_dc_cuda.spl` from draft PR `#19458` not yet integrated on `release/1.0.0`; AOT CUDA consumer verification pending |

- Canonicalized `bug_effort.unknown_reason` from `"root cause and repair effort unmeasured"` to `untriaged`.
- Recorded `bug_acceptance_receipts` tied to `source_sha=6cea2a27319c84f35fe60fd786f6ea90d3851e09` and `artifact_digest=12c32a42b8c74063bace1937cd14c6f3e4ca8b97c978594303a41d5a8c6566c2` (`pass` for `crit_retirement_owner_unit`, `crit_session_contract_unit`, and `crit_cuda_live_sffi_and_solver`; `not_run` for `recover_owner` on `primary` AOT CUDA route).
