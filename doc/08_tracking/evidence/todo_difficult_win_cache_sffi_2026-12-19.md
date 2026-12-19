# Worker 4 (`lane-win-cache-sffi`) Verification Evidence (2026-12-19)

- **Branch:** `work/rel100-diff-win-cache-sffi-20261219`
- **Base Commit:** `8a6ba1693fa7f525254f52604e6cbcbc9a72aa7d`
- **Worktree:** `C:\dev\wt\rel100-diff-win-cache-sffi-20261219`
- **Host / Environment:** Windows 11 x86_64, `CC=clang-cl`, `CFLAGS=-Dstrdup=_strdup`, Git Bash `C:\Program Files\Git\bin\sh.exe`

---

## Summary of Changes

1. `scripts/audit/runtime-symbol-contract-coverage.shs` (TODO `#1446`): tightened the coverage ratchet from the 2026-08-21 baseline (`minimum_covered=1094`, `maximum_missing=698`) to the verified 2026-12-19 census (`minimum_covered=2382`, `maximum_missing=63`). No speculative ABI specs were fabricated for the 63 verified-conflicting/stub symbols.
2. `src/compiler_rust/compiler/src/interpreter_extern/mod.rs` (TODO `#581`): registered the two existing `jit_sandbox_native` f64 handlers (`rt_jit_sandbox_arg_f64` at line 2052 and `rt_jit_sandbox_result_f64` at line 2063) in alphabetical order alongside the existing `rt_jit_sandbox_arg_*` / `rt_jit_sandbox_result_*` entries.
3. `src/compiler_rust/runtime/src/cache_host_authority_v1.rs` (TODO `#934`): no edit required — verified 1:1 parity of `mod win_authority` (lines 1756–2455) against `src/runtime/runtime_cache_host_authority_v1.c` `#ifdef _WIN32` (lines 55–428), and verified all 4 Windows/v3 tests pass live.

No edits were made to `doc/08_tracking/todo/todo_db.sdn`, its `.csm` sidecar, `src/compiler_rust/compiler/src/mir/lower/**`, or `C:\dev\simple`.

---

## Exact Commands, Exit Codes & Results

### 1. TODO `#934` — Windows `cache_host_authority_v1` + read-only `(c)` inspection

Command (PowerShell, in `src/compiler_rust`):
```powershell
$env:CC = "clang-cl"; $env:CFLAGS = "-Dstrdup=_strdup"
cargo test -p simple-runtime cache_host_authority
```
- **Exit code:** `0`
- **Duration:** compile 2m 41s, test run 0.17s
- **Result:** `test result: ok. 4 passed; 0 failed; 0 ignored; 0 measured; 1631 filtered out`
  - `cache_host_authority_v1::dual_lane_twin_sentinels::namespace_v3_twins_return_unsupported ... ok`
  - `cache_host_authority_v1::windows_authority_tests::windows_sealed_v2_selfcheck_port ... ok`
  - `cache_host_authority_v1::windows_authority_tests::windows_temp_close_deletes_unpublished_file ... ok`
  - `cache_host_authority_v1::windows_authority_tests::windows_v1_selfcheck_port ... ok`

Parity check (read-only):
- `src/compiler_rust/runtime/src/cache_host_authority_v1.rs:1756-2455` (`mod win_authority`) implements the exact same 10 file-authority functions as `src/runtime/runtime_cache_host_authority_v1.c:214-415` (`open_root`, `open_read`, `size`, `pread_receipt`, `secure_temp`, `write_temp`, `publish_noreplace_v1`, `publish_retained_noreplace_v2`, `fsync`, `close`).
- The 12 `unsupported!` stubs at lines 2443–2454 match the exact 12 `UNSUPPORTED(...)` stubs at `runtime_cache_host_authority_v1.c:417-428` (`open_child`, `open_cas_kind`, `open_cas_shard`, `open_cas_leaf`, `begin_reader_pin`, `validate_reader_pin`, `renew_reader_pin`, `release_reader_pin`, `open_pinned_cas`, `reader_gc_begin`, `reader_gc_end`, `quarantine`).
- The 14 v3 namespace functions (lines 2476–2635) deliberately return `-3` on all targets, matching `runtime_cache_host_authority_v1.c:40-53`.
- Read-only check of `src/compiler_rust/compiler/src/interpreter_call/mod.rs:2095-2131`: fail-closed ambiguity check is present in tree and returns `CompileError::semantic("ambiguous call to `{name}`: ... [compiler_cross_module_private_symbol_collision]")` when `active_owners.len() > 1`. The historical `fail` receipt `rcpt_s2w2l2b_934_mod_rs_fail_20261218` predates the `3f2c7ca325e5` fix (`rcpt_w1c_934_seed_interp_20261219` passed 3/3 on rebuilt seed `5faedb25`).

### 2. TODO `#1446` — Runtime symbol contract coverage & tightened ratchet

Initial baseline audit (Git Bash):
```sh
sh scripts/audit/runtime-symbol-contract-coverage.shs
```
- **Exit code:** `0` (32s)
- **Output:**
  - `SFFI exact pointer-memory ABI: PASS (103 declarations)`
  - `runtime symbols: 2445`
  - `compiler ABI specs: 2715`
  - `covered runtime symbols: 2382`
  - `uncontracted runtime symbols: 63`
  - `runtime symbol contract coverage: PASS`

Uncontracted list extraction (`--missing-output`, 36s, exit `0`):
- Exact 63 symbols match Wave 14's 8-bucket census in `doc/08_tracking/bug/db/runtime_symbol_contract_coverage_above_existing_ceiling_2026-12-14.sdn` (Buckets 2, 4, 6, 7 exhausted at 0):
  - **Bucket 1 (32):** 3-way ABI/width/arity conflicts (`rt_simd_*` 21, `rt_print`/`rt_println`/`rt_stderr_write`/`rt_stderr_flush`/`rt_stdout_flush` 5, `rt_engine2d_simd_fill_span_u32` 1, `rt_memset` 1, `rt_get_argc`/`rt_set_args` 2, `rt_file_read_text_at` 1, `rt_mkdir_p` 1). Spot-checked: `rt_stdout_flush`/`rt_stderr_flush` return `void` in `runtime_native.c:5232,5246` vs `i64` in `io_print.rs:351,358`; `rt_mkdir_p` takes `const char*` in `runtime_native.c:23471` and is explicitly never called by the compiler; `rt_file_read_text_at` takes `const char*` in `runtime_native.c:23131` (safe Simple binds `_checked`); `rt_set_args`/`rt_get_argc` use `i32` in `args.rs:107,280`.
  - **Bucket 3 (2):** `__simple_runtime_init`, `__simple_runtime_shutdown` (`void` in `runtime_native.c:27177,27389` and `runtime.h:386-387` vs `-> i64` in `src/runtime/simple_core/core_values.spl:185,188`).
  - **Bucket 5 (23):** Rust+Simple ABI/width/arity/marshaling mismatches (`rt_screenshot_*` 9, `rt_diagram_*` 7, `rt_concurrent_map_insert`/`contains` 2, `rt_concurrent_queue_is_empty` 1, `rt_concurrent_stack_is_empty` 1, `rt_pool_new` 1, `rt_unix_socket_recv` 1, `rt_xxhash_write` 1). Spot-checked:
    - `rt_pool_new`: Simple declares 2 args `(object_size, capacity)` vs Rust 1 arg `(capacity)`.
    - `rt_concurrent_map_insert`: Simple `-> i64` vs Rust `-> ()`.
    - `rt_concurrent_map_contains`, `rt_concurrent_queue_is_empty`, `rt_concurrent_stack_is_empty`: Simple `-> i64` vs Rust `-> bool`.
    - `rt_xxhash_write`: Rust expects `(*const u8, u64)` (`xxhash.rs:41`), whereas `src/compiler_rust/lib/std/src/infra/hash.spl:281` passes `data as i64` (unlike `sha256.rs:99` which takes `RuntimeValue`).
    - `rt_unix_socket_recv`: Rust takes 3 args `(fd, max_len, out_len)` vs Simple/interpreter 2 args `(fd, max_bytes) -> text`.
    - `rt_diagram_*` (7) and `rt_screenshot_*` (9): Rust takes/returns `*const c_char`/`*mut c_char`/`CaptureType` vs Simple `text`/`bool`/etc.
  - **Bucket 8 (6):** 5 interpreter-only stubs (`rt_simd_copy_row_u32`, `rt_simd_fill_row_u32`, `rt_vulkan_query_elapsed_ns`, `rt_vulkan_timestamp_period_fnum`, `rt_vulkan_timestamp_supported`) + 1 unimplemented `runtime_symbols.rs` entry (`rt_tls13_ed25519_sign`).

Release-gate wiring check:
- `.github/workflows/release.yml:37` already executes `sh scripts/audit/runtime-symbol-contract-coverage.shs`.

Post-ratchet verification (`minimum_covered=2382`, `maximum_missing=63`):
```sh
sh scripts/audit/runtime-symbol-contract-coverage.shs
```
- **Exit code:** `0` (37s)
- **Output:**
  - `SFFI exact pointer-memory ABI: PASS (103 declarations)`
  - `runtime symbols: 2445`
  - `compiler ABI specs: 2715`
  - `covered runtime symbols: 2382`
  - `uncontracted runtime symbols: 63`
  - `runtime symbol contract coverage: PASS`

### 3. TODO `#581` — Register `rt_jit_sandbox_arg_f64` / `rt_jit_sandbox_result_f64`

Command (PowerShell, in `src/compiler_rust`):
```powershell
$env:CC = "clang-cl"; $env:CFLAGS = "-Dstrdup=_strdup"
cargo test -p simple-compiler --lib jit_sandbox_native::tests -- --test-threads=1
```
- **Exit code:** `0`
- **Duration:** 9m 1s total (test run 41.10s)
- **Result:** `test result: ok. 52 passed; 0 failed; 2 ignored; 0 measured; 6109 filtered out`
  - Includes `compiled_code_calls_f64_host_functions ... ok`, `f64_crosses_the_boundary_both_ways_including_special_values ... ok`, `f64_type_mismatches_and_function_values_are_rejected ... ok`.

---

## Tracking v2 Receipt Recommendations

| TODO | Status | `criterion_id` | `result` | `executed_count` | `environment_id` | `evidence_ref` | Notes |
|---:|---|---|---|---:|---|---|---|
| `#934` | `close` | `crit_934d_win_cache_host_authority` | `pass` | `4` | `windows_x86_64_seed_cargo` | `doc/08_tracking/evidence/todo_difficult_win_cache_sffi_2026-12-19.md` | Live Win32 `cache_host_authority` tests 4/4 PASS (`windows_v1_selfcheck_port`, `windows_sealed_v2_selfcheck_port`, `windows_temp_close_deletes_unpublished_file`, `namespace_v3_twins_return_unsupported`); 1:1 parity with C `_WIN32` subset verified. `(c)` root fail-closed is confirmed in `interpreter_call/mod.rs:2095-2131`; note that stale `fail` receipt `rcpt_s2w2l2b_934_mod_rs_fail_20261218` on `crit_934c_seed_interpreter_fail_closed` predates `3f2c7ca325e5` and should be superseded by `rcpt_w1c_934_seed_interp_20261219` (3/3 PASS) on closure. |
| `#1446` | `verification_pending` (bug shard `close`) | `runtime_symbol_contract_audit` | `pass` | `2445` | `windows_x86_64_msvc` | `doc/08_tracking/evidence/todo_difficult_win_cache_sffi_2026-12-19.md` | Tightened ratchet `1094/698` -> `2382/63`; `runtime-symbol-contract-coverage.shs` EXIT=0 (`2382/2445` covered, `63` uncontracted, `103/103` pointer-memory PASS); wired at `.github/workflows/release.yml:37`. Linked bug `runtime_symbol_contract_coverage_above_existing_ceiling_2026-12-14` can be **closed**. TODO `#1446` can be closed if the 63 verified-conflicting/stub symbols are tracked separately; otherwise keep `verification_pending` until those 63 cross-lane signature conflicts are resolved by their owners. |
| `#581` | `keep_open` | `jit_sandbox_native::tests` | `pass` | `52` | `windows_x86_64_seed_cargo` | `doc/08_tracking/evidence/todo_difficult_win_cache_sffi_2026-12-19.md` | Registered `rt_jit_sandbox_arg_f64` and `rt_jit_sandbox_result_f64` in `interpreter_extern/mod.rs`. `jit_sandbox_native::tests` 52/52 PASS (2 ignored). Keep `#581` open for remaining scope (function values, `>8` args / `>128` host functions, hybrid JIT status 8, pure-Simple `rt_jit_sandbox_*` / `#585`). |
