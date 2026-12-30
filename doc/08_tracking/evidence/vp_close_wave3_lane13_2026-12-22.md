# Wave 3 Lane 13 — Verification-Pending Bug Closure Evidence (2026-12-22)

- **Lane:** `wave3-lane13`
- **Base commit:** `00279b0fb9386a68931319686e5c8c3165749879` (`origin/release/1.0.0`, post-`#19654`)
- **Host:** `linux_aarch64`
- **Rust seed:** `bin/simple`, SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11` (`--mode=interpreter`)
- **Self-hosted probe binary:** `rc-1.0.0-rc.78` `linux-aarch64` (`bin/simple-runtime` SHA-256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08`)

## Summary

| Bug ID | Severity | Disposition | Result |
|---|---|---|---|
| `isolated_thread_leaf_clone_registry_deadlock_2026-12-22` | P2 | `closed` (`fixed`) | `cargo test` 1/1 PASS + `isolated_thread_barrier_spec.spl` 3/3 PASS + `isolated_thread_spawn_barrier_spec.spl` 2/2 PASS + new prevention spec 2/2 PASS |
| `native_c_runtime_io_file_contract_sentinel_vs_raise_2026-12-09` | P3 | `closed` (`fixed`) | C selfcheck 12/12 PASS + `rc.78` Cranelift AOT panic probe PASS (`PANIC: rt_io_file_open: invalid mode 99`, `rc=1`) + new repro spec 2/2 PASS + new prevention spec 2/2 PASS |

## Detailed Verification

### 1. `isolated_thread_leaf_clone_registry_deadlock_2026-12-22` (P2, `common`) — CLOSED

- **Fix commit:** `5efeb4a10b4945bc8da46778ee003007c17bfbfb` (already on `release/1.0.0`).
- **Root owner:** `src/compiler_rust/runtime/src/value/core.rs` (`clone_for_isolated_thread_depth` copies immutable leaf payloads out of `with_typed_ptr` before allocating the cloned object).
- **Rust runtime test:**
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --lib isolated_thread_leaf_clone_never_allocates_under_the_registry_lock`
  - Result: `test result: ok. 1 passed; 0 failed` (`rc=0`, 40.47s).
- **Simple specs (`--mode=interpreter`):**
  - `test/01_unit/lib/nogc_async_mut/isolated_thread_barrier_spec.spl`: `outcome=OK executed=3 passed=3 failed=0` (`rc=0`).
  - `test/01_unit/lib/nogc_async_mut/isolated_thread_spawn_barrier_spec.spl`: `outcome=OK executed=2 passed=2 failed=0` (`rc=0`).
  - `test/01_unit/runtime/isolated_thread_leaf_clone_prevention_spec.spl` (added in this lane): `outcome=OK executed=2 passed=2 failed=0` (`rc=0`).

### 2. `native_c_runtime_io_file_contract_sentinel_vs_raise_2026-12-09` (P3, `common`) — CLOSED

- **Root owner:** `src/runtime/runtime_native.c` (`rt_io_file_contract_raise`, `rt_io_file_require_fd`, `rt_io_file_open`, `rt_io_file_seek`, `rt_io_file_read`, `rt_io_file_read_all*`, `rt_io_file_close`).
- **C selfcheck (`clang` + `lld`):**
  - `src/runtime/test/rt_io_file_contract_raise_selfcheck.c` linked against `runtime_native.c` (`-DSIMPLE_CORE_C_STANDALONE=1 -DSIMPLE_RUNTIME_MEMORY_OWNER=1 -DSIMPLE_RUNTIME_PROCESS_OWNED_STRING_FREE=1`) and `runtime_simd_dispatch.c`.
  - Result: 9/9 contract-raise cases PASS + 3/3 OS-sentinel cases PASS (`PASS - all rt_io_file contract cases raise`, `rc=0`).
- **Real `rc.78` Cranelift AOT Simple-level native probe:**
  - Compiled probe calling `extern fn rt_io_file_open(path: text, mode: i64) -> i64` with mode `99` via `compile --format=native --backend=cranelift` (`compile rc=0`).
  - Execution exited `rc=1` with `PANIC: rt_io_file_open: invalid mode 99`, confirming the native runtime archive raises at Simple level.
- **Simple specs (`--mode=interpreter`, added in this lane):**
  - `test/01_unit/runtime/rt_io_file_contract_raise_repro_spec.spl`: `outcome=OK executed=2 passed=2 failed=0` (`rc=0`). Covers `FileHandle.open` ENOENT error path and `FileHandle.seek(SeekFrom.Start(-1))` safe-wrapper rejection before C `spl_panic`.
  - `test/01_unit/runtime/rt_io_file_contract_raise_prevention_spec.spl`: `outcome=OK executed=2 passed=2 failed=0` (`rc=0`). Guards `rt_io_file_contract_raise`, `rt_io_file_require_fd`, seed error message texts in `runtime_native.c`, and selfcheck assertions in `rt_io_file_contract_raise_selfcheck.c`.
- **Unrelated observations on Dec-16 Rust seed interpreter (not cited in `close_evidence`):**
  - `test/02_integration/io/file_handle_nullable_read_spec.spl`: 4/5 (`write-only descriptor read unexpectedly succeeded`).
  - `test/02_integration/io/file_text_session_spec.spl`: 19/21 (2 write-only/real-descriptor cases failed on the Dec-16 seed).
  - `test/01_unit/lib/io/rt_io_file_family_real_disk_spec.spl`: 0/2 (empty stdout from child probe).
