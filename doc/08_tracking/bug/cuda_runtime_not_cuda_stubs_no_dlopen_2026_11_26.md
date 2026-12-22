# Tracker index — `cuda_runtime_not_cuda_stubs_no_dlopen_2026_11_26`

- Status: CLOSED (P2) — closed 2026-12-22 GB10 (`simple-runtime --lib cuda -- --test-threads=1` 18/18 PASS `1.19s`; `cuda_io_sffi_extern_abi_spec.spl` 6/6 PASS; `gpu_constraint_solver_cuda_live_spec.spl` 1/1 PASS `933ms` after `cuda_set_device(0)` fix `c3a738335eca71c98c309af7c9e75d97e9861670`).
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

## Update 2026-12-19 (Lane G1 Thor re-verification)

- Verified at base `4157005c745` with `SEED_TIP` (`c1f6d40415a5`):
  - `test/01_unit/lib/gpu/cuda_host_mapped/cuda_host_mapped_externs_spec.spl`: **7/7 PASS** (device branch skipped: `cuda_available()` is `false`).
  - `test/02_integration/gpu/cuda_host_mapped/cuda_resident_live_watchdog_gate_spec.spl`: **3/3 PASS** (device branch skipped: `cuda_available()` is `false`).
  - `SIMPLE_CUDA_TEST=1 ... test/01_unit/lib/gpu/cuda_io_sffi_extern_abi_spec.spl`: **3/6 PASS, 3 FAIL** (3 device-free ABI checks PASS; 3 live hardware checks FAIL because `cuInit(0)=100`).
  - `test/02_integration/gpu/gpu_constraint_solver_cuda_live_spec.spl`: **0/1 FAIL** (`solver.vel_module > 0` false).
- Blocker on this host: `nvidia-smi -q` reports `GPU 00000000:01:00.0 NVIDIA Thor ... GPU requires reset` (`cuInit(0)=100 CUDA_ERROR_NO_DEVICE`), and `src/compiler_rust/target` is absent in the worktree for native `cargo test`. Shard remains `verification_pending`.

## Update 2026-12-21 (Wave G Lane G1 GB10 re-verification)

- Verified at base `c23de26135515b4a9963467718abc1f849deb40d` with `<tip-seed>` (`a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`).
- Host GPU snapshot (`nvidia-smi -q`): `NVIDIA GB10` (`0000000F:01:00.0`), Driver `580.173.02`, CUDA `13.0`, **`GPU Recovery Action: None`** (NOT `GPU requires reset`). Live Python `ctypes` probe of `libcuda.so.1`: `cuInit(0)=0`, `cuDeviceGetCount=0 (1)`, `cuDeviceGet(0)=0`, `cuDeviceGetAttribute(75)=0 (major=12)`, `cuCtxCreate_v2=0`, `cuMemGetInfo_v2=0 (free=12.88GB / total=130.66GB)`, `cuMemAlloc_v2(32)=0`. Host memory: `Mem: 121Gi total, 87Gi used, 12Gi free, 46Gi shared, 33Gi available; Swap: 15Gi/15Gi (232Ki free); /dev/shm: 57G/61G (93%)`.
- Phase 0 `cargo test -p simple-runtime --lib cuda`: **9 passed; 9 failed** (`0.26s`, `RC=101`). All 9 failures returned `-2`, which `src/compiler_rust/runtime/src/cuda_runtime.rs:3273` maps to **`CUDA_ERROR_OUT_OF_MEMORY`** (via `ensure_default_context_current()` / `get_or_create_default_context()` / `cuCtxCreate_v2`).
- Live specs on `<tip-seed>` (`SIMPLE_CUDA_TEST=1`):
  - `test/01_unit/lib/gpu/cuda_io_sffi_extern_abi_spec.spl`: **6/6 PASS** (`RC=0`)
  - `test/01_unit/lib/gpu/cuda_host_mapped/cuda_host_mapped_externs_spec.spl`: **7/7 PASS** (`RC=0`)
  - `test/02_integration/gpu/cuda_host_mapped/cuda_resident_live_watchdog_gate_spec.spl`: **3/3 PASS** (`RC=0`)
  - `test/02_integration/gpu/gpu_constraint_solver_cuda_live_spec.spl`: **0/1 FAIL** (`RC=1`, `expected false to equal true`)
- Held `verification_pending`. Evidence: [doc/08_tracking/evidence/wave_g1_cuda_gb10_vp_2026-12-21.md](../evidence/wave_g1_cuda_gb10_vp_2026-12-21.md).

## Update 2026-12-22 (Wave R Lane R4 GB10 verification & closure)

- **Status:** CLOSED (P2) — verified at base `f44a9429e0d97992418a0350c917d821af11e994` and spec fix `c3a738335eca71c98c309af7c9e75d97e9861670` with frozen seed (`b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`).
- Host GPU snapshot: `NVIDIA GB10`, Driver `580.173.02`, `GPU Recovery Action: None`; host `Mem: 121Gi total, 1.4Gi free, 38Gi available; Swap: 15Gi/15Gi (0B free); /dev/shm: 57G/61G (93%)`.
- Serial Cargo test (`MemoryMax=8G`, `CARGO_BUILD_JOBS=2`, `-- --test-threads=1`): `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --lib cuda -- --test-threads=1` -> **18 passed; 0 failed** (`1.19s`, `RC=0`).
- Live specs (`SIMPLE_CUDA_TEST=1` on frozen seed):
  - `test/01_unit/lib/gpu/cuda_io_sffi_extern_abi_spec.spl`: **6/6 PASS** (`RC=0`)
  - `test/02_integration/gpu/gpu_constraint_solver_cuda_live_spec.spl` (before fix): **0/1 FAIL** (`vel_module=-201 pos_module=-201` = `CUDA_ERROR_INVALID_CONTEXT`). Root cause: the test-runner process starts with no current CUDA context, and `interpreter_extern/gpu.rs` `rt_cuda_module_load_data_bytes_fn` does not call `dl_ensure_context(fns)` (unlike `cuda_runtime.rs`'s `ensure_default_context_current()`). Minimal spec fix in `c3a738335eca71c98c309af7c9e75d97e9861670` calls `cuda_driver_init()` and `cuda_set_device(0)` mirroring `cuda_io_sffi_extern_abi_spec.spl`.
  - `test/02_integration/gpu/gpu_constraint_solver_cuda_live_spec.spl` (after fix `c3a738335eca71c98c309af7c9e75d97e9861670`): **1/1 PASS** (`933ms`, `RC=0`).
- Follow-up note (not blocking this runtime crate bug): `src/compiler_rust/compiler/src/interpreter_extern/gpu.rs` `rt_cuda_module_load_data_bytes_fn` should call `dl_ensure_context(fns)` to match `cuda_runtime.rs`.
- Historical 2026-12-21 `fail` receipts (`rcpt_g1_cudart_cargo_20261221`, `rcpt_g1_cudart_solver_20261221`) are retained as `stale` (superseded by the 2026-12-22 passing receipts).
- Evidence: [doc/08_tracking/evidence/wave_r4_cuda_gb10_and_vp_drain_2026-12-22.md](../evidence/wave_r4_cuda_gb10_and_vp_drain_2026-12-22.md).
