# Wave-2 NativeAll / Process / Stdio P1 Audit & Verification Receipt (2026-12-27)

- **Lane:** `W2-NATIVEALL-P1`
- **Branch:** `work/rel100-w2-nativeall-p1-20261227` (base `origin/release/1.0.0` @ `a5523ec8b3`)
- **Host / Environment:** `linux_x86_64` (`Linux amd-192gb 7.0.0-56-generic x86_64`)
- **Tooling:**
  - Rust seed interpreter: `/home/yoon/dev/simple/bin/local/simple` (seed rev `15d84798375d50be23a904e96259a18b2387fc53`)
  - Cargo / Rustc + LLVM-23 (`llvm-nm`)
  - Built archive (verified then cleaned from `/tmp/w2_nativeall_target`): `libsimple_native_all.a` (SHA-256 `be0d864d2c4ec3ed00a6289977bc3d0af9db21f47dcf06c3ae3a115a4272865f`)
- **Source Edits Required:** None — all three defects are already repaired in source on `origin/release/1.0.0` (`a5523ec8b3`). No `bug_db.sdn` or shard edits were made in this lane (single-writer rule).

## Summary Matrix

| Bug ID | Legacy `bug_db.sdn` | Canonical Shard (`doc/08_tracking/bug/db/*.sdn`) | Source Status on `a5523ec8b3` | Disposition Recommendation |
| --- | --- | --- | --- | --- |
| `nativeall_process_capture_tuple_provider_missing_2026_11_06` | `fixing` (L6007) | `verification_pending` | Complete in Rust runtime, `simple-native-all`, C runtime, and Simple consumer | **MOVE TO VP** (keep `verification_pending`; awaits Windows `x86_64` native-all link/run + P2 compiled SSpec runner) |
| `nativeall_stdio_facade_exports_missing_2026_11_07` | `open` (L4552) | `closed` (`fixed`, 2026-12-11) | Complete in Rust runtime, `simple-native-all`, JIT provider, and C runtime | **CLOSE** (already `closed`/`fixed` in canonical shard; sync legacy `bug_db.sdn` if needed) |
| `llvm_process_tuple_facade_not_selected_2026-11-14` | `open` (L6033) | `closed` (2026-12-13) | Complete in `text_extern_abi.spl`, `MirToLlvm` `core_codegen.spl`, and `asm_constraints_helpers.spl` | **CLOSE** (already `closed` in canonical shard; sync legacy `bug_db.sdn` if needed) |

---

## 1. `nativeall_process_capture_tuple_provider_missing_2026_11_06`

- **Verdict:** **MOVE TO VP** (canonical shard `doc/08_tracking/bug/db/nativeall_process_capture_tuple_provider_missing_2026_11_06.sdn` is already `verification_pending`; legacy `doc/08_tracking/bug/bug_db.sdn` line 6007 still shows stale `fixing`).

### Source Audit (`origin/release/1.0.0` @ `a5523ec8b3`)

- `src/compiler_rust/runtime/src/value/sffi/env_process.rs:2313`: `#[no_mangle] pub unsafe extern "C" fn rt_process_run_tuple(cmd_ptr: *const u8, cmd_len: u64, args: RuntimeValue) -> *mut i64` delegates to `process_result_block(rt_process_run(cmd_ptr, cmd_len, args))` (lines 2379–2392), allocating a 24-byte tracked block via `rt_alloc_ptrmap`, copying `[stdout, stderr, untagged status]`, and shallow-freeing the fresh owner tuple via `rt_tuple_free`.
- `src/compiler_rust/common/src/runtime_symbols.rs:2923`: `"rt_process_run_tuple"` registered.
- `src/compiler_rust/compiler/src/codegen/runtime_sffi.rs:3178`: `RuntimeFuncSpec::new("rt_process_run_tuple", &[I64, I64, I64], &[I64])` registered.
- `src/compiler_rust/native_all/src/lib.rs:14`: `pub use simple_runtime;` exports `rt_process_run_tuple` into `libsimple_native_all.a` with no duplicate provider.
- `src/runtime/runtime_native.c:24714`: C twin `int64_t* rt_process_run_tuple(...)` delegates to `rt_process_result_to_tuple(rt_process_run_array(...))` (lines 24600–24617), allocating 24 bytes via `rt_alloc` and freeing the owner `SplArray*` via `rt_array_free`.
- `src/lib/nogc_sync_mut/sffi/process_capture.spl`: `process_capture_result(block: i64)` returns early on `block == 0` without freeing (line 23), frees `block` via `rt_free(block)` on the invalid-text early return (line 34), and frees `block` via `rt_free(block)` after copying both streams on the normal return (line 45).
- **No remaining source defects** were found in `src/compiler_rust/**`, `src/runtime/**`, or `src/lib/nogc_sync_mut/sffi/process_capture.spl`.

### Executed Verification (2026-12-27, `linux_x86_64`)

- **Rust runtime owner tests:**
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --lib unbounded_tuple_ -- --test-threads=1`: **3 passed, 0 failed** (`unbounded_tuple_facade_preserves_both_streams_and_raw_status`, `unbounded_tuple_facade_preserves_empty_output_and_spawn_failure`, `unbounded_tuple_block_release_removes_transient_scope_entry`).
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --lib bounded_tuple_facade_frees_owner_tuple_per_spawn -- --test-threads=1`: **1 passed, 0 failed**.
- **`simple-native-all` static archive symbol check:**
  - `cargo build --manifest-path src/compiler_rust/Cargo.toml -p simple-native-all` + `llvm-nm --defined-only libsimple_native_all.a`: confirmed exact single definition (`1`) each of `T rt_process_run_tuple`, `T rt_process_run_timeout_tuple`, `T rt_process_run_bounded_tuple`, `T rt_process_run_bounded_bytes_tuple`, `T rt_process_run_with_limits_tuple`.
- **Distinct existing passing `_spec.spl` paths (`>= 2`, `--mode=interpreter --no-session-daemon`):**
  1. `test/01_unit/compiler/backend/native_runtime_tuple_result_abi_spec.spl` — **PASS (7/7)** (verifies `rt_process_run` -> `rt_process_run_tuple` in both Cranelift and LLVM).
  2. `test/01_unit/compiler/backend/runtime_tuple_result_facade_census_spec.spl` — **PASS (4/4)** (verifies `rt_process_run` -> `rt_process_run_tuple` in the canonical facade table and classifies all tuple-returning externs).
  3. `test/01_unit/lib/io/process_capture_evidence_v1_spec.spl` — **PASS (6/6)** (verifies process capture evidence V1 production contracts).
  4. `test/01_unit/lib/test_runner/sosix_test_process_capture_spec.spl` — **PASS (1/1)** (verifies live stdout/stderr capture with special argv).
- **Known interpreter-mode limitation on compiled-only spec (unchanged):**
  - `test/01_unit/lib/nogc_sync_mut/process_capture_owned_result_spec.spl` (`--mode=interpreter --no-session-daemon`): **3 passed, 2 failed** (the 2 `only-compiled` child-spawn examples hit `semantic: unknown extern function: rt_process_run_tuple`; `rt_process_run_tuple` is intentionally JIT/native-only per `src/compiler_rust/compiler/src/interpreter_extern/extern_drift_tests.rs:112`).

### Why Not `CLOSE` Yet

The canonical shard (`doc/08_tracking/bug/db/nativeall_process_capture_tuple_provider_missing_2026_11_06.sdn`) classifies this bug as `multi_platform` with two open verification blockers and a recorded Windows `fail` receipt (`win_lane1_20261224_s3_proc_owned_fail`):
1. `blk_windows_nativeall_link_run`: Windows `x86_64` native link & run of `test/fixtures/compiler/process_capture_owned_block/main.spl` against `simple_native_all.lib` with `SIMPLE_MEM_HARDEN=1` (`process capture owned block OK`, exit 0). Cannot be satisfied on `linux_x86_64`.
2. `blk_p2_compiled_sspec`: Execution of all 5 `only-compiled` examples in `test/01_unit/lib/nogc_sync_mut/process_capture_owned_result_spec.spl` via an admitted source-matched P2 compiled SSpec runner (0 failures).

---

## 2. `nativeall_stdio_facade_exports_missing_2026_11_07`

- **Verdict:** **CLOSE** (already `closed` with `bug_closure` = `fixed` in canonical shard `doc/08_tracking/bug/db/nativeall_stdio_facade_exports_missing_2026_11_07.sdn`; legacy `doc/08_tracking/bug/bug_db.sdn` line 4552 still shows stale `open`).

### Source Audit (`origin/release/1.0.0` @ `a5523ec8b3`)

- `src/compiler_rust/runtime/src/value/sffi/io_print.rs`: all 4 `#[no_mangle] pub extern "C"` exports present:
  - `rt_stdin_read(size: i64) -> RuntimeValue` (line 106)
  - `rt_stdin_read_all() -> RuntimeValue` (line 167)
  - `rt_term_write(value: RuntimeValue) -> i64` (line 174)
  - `rt_term_flush() -> i32` (line 192)
- `src/compiler_rust/common/src/runtime_symbols.rs`: all 4 registered (lines 2942, 2943, 2946, 2947).
- `src/compiler_rust/compiler/src/codegen/runtime_sffi.rs`: all 4 `RuntimeFuncSpec` entries registered (lines 3219, 3220, 3224, 3225).
- `src/compiler_rust/native_all/src/lib.rs`: re-exports `simple_runtime` without duplicating `rt_stdout_*`/`rt_stderr_*`; exports `stdout_flush` / `native_term_flush` / `native_term_write`.
- `src/runtime/runtime_core_io_exports.c`: C twins present (`rt_stdin_read`:176, `rt_stdin_read_all`:269, `rt_term_write`:296, `rt_term_flush`:342).

### Executed Verification (2026-12-27, `linux_x86_64`)

- **Distinct existing passing `_spec.spl` paths (`>= 2`, `--mode=interpreter --no-session-daemon`):**
  1. `test/01_unit/lib/nogc_sync_mut/io/nativeall_stdio_export_owner_spec.spl` — **PASS (3/3)** (reproducer / single-owner boundary spec).
  2. `test/01_unit/lib/nogc_sync_mut/io/stdio_pipe_facade_contract_spec.spl` — **PASS (3/3)** (prevention / facade contract spec).
- **Rust runtime & JIT verification:**
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --features runtime-symbol-table --lib nativeall_stdio_ -- --test-threads=1`: **9 passed, 0 failed** (including live binary-pipe child `nativeall_stdio_binary_pipe`).
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --test jit_text_and_worklist_parity`: **4 passed, 0 failed** (`bug2_stdio_facade_symbols_register_in_static_jit_provider` PASS).
  - Note: `cargo test -p simple-compiler --test runtime_symbol_registration_gate` failed solely on an unrelated symbol (`rt_seed_closure_abi_v1`), confirming none of the 4 stdio symbols (nor `rt_process_run_tuple`) are unregistered.
- **`simple-native-all` static archive symbol check:**
  - `llvm-nm --defined-only libsimple_native_all.a`: confirmed exact single definition (`1`) each of `T rt_stdin_read`, `T rt_stdin_read_all`, `T rt_term_flush`, `T rt_term_write`.

---

## 3. `llvm_process_tuple_facade_not_selected_2026-11-14`

- **Verdict:** **CLOSE** (already `closed` in canonical shard `doc/08_tracking/bug/db/llvm_process_tuple_facade_not_selected_2026-11-14.sdn` since 2026-12-13 after rc-1.0.0-rc.74 native AArch64 LLVM verification; legacy `doc/08_tracking/bug/bug_db.sdn` line 6033 still shows stale `open`).

### Source Audit (`origin/release/1.0.0` @ `a5523ec8b3`)

- `src/compiler/50.mir/text_extern_abi.spl:299-321`: canonical `runtime_tuple_result_facade(func_name, word_count)` routes all 9 tuple-returning runtime owners (`rt_process_run`->`rt_process_run_tuple`, `rt_process_run_timeout`->`rt_process_run_timeout_tuple`, `rt_process_run_bounded`->`rt_process_run_bounded_tuple`, `rt_process_run_bounded_bytes`->`rt_process_run_bounded_bytes_tuple`, `rt_process_run_with_limits`->`rt_process_run_with_limits_tuple`, `rt_process_run_owned_observed_bounded_value`->`rt_process_run_owned_observed_bounded_text`, `rt_process_run_owned_contained_bounded_v2_value`->`rt_process_run_owned_contained_bounded_v2_text`, `rt_process_owned_v3_poll_value`->`rt_process_owned_v3_poll_tuple`, `rt_cpuid_tuple`->`rt_cpuid_tuple_block`).
- `src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl`:
  - `llvm_select_runtime_tuple_facade_v1` (line 79) selects the facade for `Runtime`, `Foreign`, and non-local `Source` origins, while suppressing `MirCallOrigin.Unknown` and local `Source` bodies (`self.owned_name_has_local`, including `@export("C", name: ...)`).
  - `MirToLlvm.llvm_resolved_tuple_facade_for_call_v1` (line 2156) strips quotes and resolves ahead of `translate_call_target_at` in both `CallTerminator` (line 2742) and `translate_call_at` (line 3367 + post-remap fallback line 3411).
- `src/compiler/70.backend/backend/_MirToLlvm/asm_constraints_helpers.spl`: declares `@rt_process_run_tuple` (line 746) and `@rt_process_run_timeout_tuple` (line 750) with `ptr` return type and exact parameter types.

### Executed Verification (2026-12-27, `linux_x86_64`)

- **Distinct existing passing `_spec.spl` paths (`>= 2`, `--mode=interpreter --no-session-daemon`):**
  1. `test/01_unit/compiler/backend/llvm_process_tuple_facade_origin_spec.spl` — **PASS (11/11)** (reproducer spec for `MirToLlvm` tuple facade origin lowering).
  2. `test/01_unit/compiler/backend/native_runtime_tuple_result_abi_spec.spl` — **PASS (7/7)** (prevention spec for Cranelift and LLVM backends).
  3. `test/01_unit/compiler/backend/stage4_process_provider_spec.spl` — **PASS (8/8)** (LLVM declaration/ABI & Stage-4 provider verification).
  4. `test/01_unit/compiler/backend/runtime_tuple_result_facade_census_spec.spl` — **PASS (4/4)** (single canonical facade table census across both backends).
- **Fixture oracle check:**
  - `SIMPLE_LIB=src SIMPLE_EXECUTION_MODE=interpret simple run test/fixtures/native_process_run_tuple_abi/main.spl`: **PASS (9/9 expected lines exact, `host_arch=[x86_64]`)**; prior native AArch64 LLVM execution on `rc-1.0.0-rc.74` (`sha256=ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`) is already recorded in the canonical shard (`exit=0`, 9/9 lines exact).
