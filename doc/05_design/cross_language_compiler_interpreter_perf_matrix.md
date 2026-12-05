# Cross-Language Compiler, Interpreter, Memory, Storage & Debug Spy Performance Matrix

Date: 2026-11-29  
Target Branch: `release/1.0.0`  
Status: Design & Audit Baseline

## 1. Purpose and Scope

This document specifies the cross-language benchmark architecture, existing test inventory, portable measurement methodology, and SSpec comparison report pipeline for Simple's pure-Simple compiler, interpreter, and Debug Spy Mode against peer toolchains (**C**, **Rust**, **Go**, **Python**, **Bun**, **Java**).

It covers all seven requested measurement axes plus Debug Spy Mode:
1. **Compile Speed** (`process_floor`, `parse_check`, `object_or_smf`, `native_executable` / `compile_tiny` & `compile_medium`)
2. **Running Speed** (`run_int_loop`, `run_fib`, `run_array_sum`, `run_string_build`, `run_parallel`)
3. **Compile RAM & Compile Storage** (compile `peak_rss_kib`, output `artifact_bytes`, intermediate/cache `scratch_bytes`)
4. **Run RAM & Run Storage** (run `peak_rss_kib`, `binary_or_runtime_bytes`, `runtime_cache_bytes`)
5. **Interpreter Perf, Memory & Storage** (`simple-interp` throughput, `peak_rss_kib`, module/cache footprint vs `python` & `bun`)
6. **Binary & Interpreter Startup / Response Time** (`startup_noop` and `startup_hello` cold + warm p50/p95 `elapsed_us`, `peak_rss_kib`, `artifact_bytes`)
7. **SSpec Comparison Report Generation** (pure-Simple SSpec specs consuming SDN receipts, enforcing `perf_joint_compare_v1` and fail-closed provenance/checksums, emitting Markdown + SDN comparison reports)
8. **Debug Spy Mode Perf** (`XraySpyV1`, `trace_profile_fold_v1`, `BmSpyDrainV1`, `XrayWinFlagLeafV1`, `XrayContainerSwitchV1`, `DebugServiceV1`)

---

## 2. Audit of Existing Perf System Tests & Harnesses

Audited on `origin/release/1.0.0` (`4d3c29c0c82`) on Windows x86_64:

### 2.1 Shell Harnesses (`scripts/check/` & `scripts/perf/`)
- `scripts/check/profile-cross-language-compile.shs`: Measures `process_floor`, `parse_check`, `object_or_smf`, `native_executable` on a tiny fixture. Previously covered `simple c rust go python` only, lacked Bun/Java, lacked compile storage byte accounting, and failed on Windows where `/usr/bin/time` is absent.
- `scripts/check/check-cross-language-perf.shs`: Measures cold startup, `fib(35)`, parallel workers, fanout, and `bytes_push_1mib.spl`. Linux-centric (`/usr/bin/time`, Stage 3/4 provenance, no compile-time comparison, no `int_loop`/`array_sum`/`string_build` cross-language kernels, Rust only in `fib_warm`, Java omitted from retained comparison).
- `scripts/perf/measure-peak-rss.shs`: Cross-platform (`gnu-time` on Linux, `proc-sample`, `ps-sample` via Win32 `GetProcessMemoryInfo` `PeakWorkingSetSize` on Windows Git Bash, `ps -o rss` on macOS). Verified PASS on Windows (`--selftest`).
- `scripts/check/check-compiler-loader-perf.shs`: Linux-only (`strace -f -c` + `/usr/bin/time`).
- `scripts/check/check-startup-perf-budget.shs`: Drift against `test/05_perf/startup/budgets.sdn` (only 2 of 6 required keys present).

### 2.2 SSpec & Benchmark Files (`test/05_perf/` & `test/03_system/`)
- `test/05_perf/std_benchmark_spec.spl`: **PASS (10/10)** under `simple test --mode=interpreter`.
- `test/05_perf/compiler_perf_baseline_spec.spl`: **PASS (5/5)** (Simple-only microbenchmarks; 10s loose bounds).
- `test/05_perf/app/debug/debug_service_v1_perf_spec.spl`: **FAIL (1/2)** before fix (`.nil?` called on `Option`; missed `authorize_at` `now_ns >= 0` rate-limit pruning and `> 4096` receipt eviction).
- `test/05_perf/compiler_runtime.spl`: **PARSE ERROR** before fix (`fn()?` field type syntax; `time_now_ns()` stub returning `0`).
- `test/05_perf/interp/dict_mutator_scaling_spec.spl`: **FAIL (7/8)** (`d.remove(k)` linear scaling check failed).
- `test/05_perf/compiler_loader_script_crosslang_perf_spec.spl`: **FAIL (8/12)** on Windows (`check_repeated_miss_is_cached` / C/Rust file assertions).
- `test/05_perf/simple_cross_language_perf_acceptance_v1_spec.spl`: Fail-closed scaffold (`require_physical_receipt_v1` requires owner receipts).
- `test/03_system/app/compiler/feature/simple_compiler_performance_memory_efficiency_spec.spl`: Fail-fast scaffold (`assert(false)` helpers).
- `test/05_perf/profile_scripts/`: `profile_help_contract_test.shs`, `profile_report_contract_test.shs`, `cross_language_retained_schema_contract_test.shs`, `cross_language_byte_retained_contract_test.shs` **PASS** on Windows Git Bash.

---

## 3. Open Compiler, Interpreter & Debug Spy Bottlenecks Targeted

### Compiler & Runtime Lanes (A–C)
- **Lane A (Compiler Speed):**
  - `src/compiler/80.driver/driver_aot_native_output.spl` & `driver_types.spl`: Eager MIR identity hashing before cache lookup; `O(N^2)` linear scans across `sources` / `source_module_names_owner` / `frozen_storage_module_snapshot`; 3x synchronous `fsync` per `.o`; duplicate `build_cache.update_entry`.
  - `src/compiler/80.driver/driver_pipeline_lowering.spl`: `mir_setup:warm_names` overhead (~23s observed on a 1-module Windows Stage 3 build).
  - `src/compiler/70.backend/backend/runtime_compiler.spl`: Windows `core-c-bootstrap` runtime C compilation & linking overhead (~71s warm / ~114s cold on 1-module Stage 3 build; `rt_parallel_eligible` disabled whenever `windows_toolchain != ""`).
  - `src/compiler/10.frontend/core/lexer.spl`: Per-byte heap slice allocation in `env_value_nul_free` + 27 unconditional `env_set` calls per file.
- **Lane B (Compiler Memory):**
  - `src/compiler/80.driver/driver_hir_pipeline_lowering.spl`: Unscoped streaming layout/representation walks + triple full-module HIR dict retention (tracked P1 `>50G` OOM).
  - `src/compiler/80.driver/driver_aot_native_output.spl` & `driver_build/incremental.spl`: Unscoped `update_entry` churn and `cache.entries.keys()` clones.
- **Lane C (Compiler & Runtime Storage):**
  - `src/compiler/80.driver/driver_build/native_cache_lease.spl` & `driver_aot_native_output.spl`: Native `s*` cache scopes bypass `CacheRetentionLimitsV1` (`disk_cache_admit_v1` / `cache_eviction_plan_v1`).
  - `src/compiler/00.common/driver_compile_options.spl` & `src/app/cli/bootstrap_main.spl`: Release native builds leave `strip_output: false` by default.

### Interpreter Lane (D)
- `src/compiler/10.frontend/core/interpreter/value.spl`: `val_alloc` arena lacks frame/expression-level `val_free` reclamation (`val_free` has only 1 caller) and `__dict` uses linear-scan `VAL_STRUCT`.
- `src/compiler/10.frontend/core/interpreter/_EvalOps/access_literal_assign_eval.spl`: `eval_interpolated_string` re-parses strings char-by-char on every evaluation.
- `src/compiler/10.frontend/core/interpreter/eval_calls.spl` & `hashmap.spl`: Redundant dual caller lookup per direct call; fixed `HM_SIZE = 256` hash buckets.

### Debug Spy Mode Lane (E)
- `src/lib/common/trace/observer_profile_v1.spl`: `trace_profile_fold_v1` performs `O(E * (D + F))` (`O(E^2)` worst-case) work and reallocates/copies the entire `open` stack array on every `Exit`.
- `src/lib/nogc_sync_mut/trace/xray_spy_v1.spl`: `collect()` allocates `[u8]` + runs 96 `rt_ptr_read_u8` FFI calls per record; `ingest()` rescans all `self.events` (`O((N+M)*C)` missing `break`); `lost()` rescans `self.events`; `log_lines()` looks up `site_name()` unconditionally before filtering event kind.
- `src/lib/nogc_sync_mut/trace/xray_win_flag_leaf_v1.spl`: `xray_win_site_name_v1` repeats `port.symbol` + up to 1024 `rt_ptr_read_u8` FFI calls per event with zero caching; `xray_win_calibrate_tick_hz_v1` busy-waits 10 ms synchronously.
- `src/lib/nogc_sync_mut/trace/xray_container_v1.spl`: `pump()` calls `site_name()` before checking `self.active`.
- `src/lib/common/debug/service_v1.spl`: `DebugServiceV1` performs redundant `_session_index` calls, `O(A^2)` `action_stamps` pruning with `remove(idx)`, and `O(R)` `remove(0)` receipt eviction.

---

## 4. Portable Measurement & SSpec Report Pipeline

### 4.1 Runner Scripts
1. `scripts/check/profile-cross-language-compile.shs`:
   - Preserves existing contract test invariants (`LANGUAGES='simple c rust go python'`, `STAGES`, `raw-samples.sdn`) and extends coverage with `EXTRA_LANGUAGES='bun java'`, `storage.sdn` (`artifact_bytes`, `scratch_bytes`), and Windows `TIME_MODE=portable` via `scripts/perf/measure-peak-rss.shs`.
2. `scripts/check/profile-cross-language-full-matrix.shs`:
   - Executes all 9 workloads (`startup_noop`, `startup_hello`, `compile_tiny`, `compile_medium`, `run_int_loop`, `run_fib`, `run_array_sum`, `run_string_build`, `run_parallel`) across `simple_native`, `simple_interp`, `c`, `rust`, `go`, `python`, `bun`, `java`.
   - Verifies exact stdout checksums against deterministic oracles (fail-closed on mismatch).
   - Emits canonical SDN receipt `build/test-artifacts/05_perf/cross_language_full_matrix/receipt.sdn` containing:
     - `toolchains` table (`lang`, `status`, `binary_path`, `sha256`, `version`, `admission`, `runtime_bytes`)
     - `metrics` table (`workload`, `lang`, `phase`, `status`, `samples`, `cold_us`, `p50_us`, `p95_us`, `peak_rss_kib`, `artifact_bytes`, `scratch_bytes`, `checksum`, `reason`)

### 4.2 SSpec Report & Budget Gates
- `test/05_perf/cross_language_perf_report_generator_spec.spl`:
  - Reads the SDN receipt, validates fail-closed invariants (complete rows > 0, missing tools `unavailable`, checksum match), computes peer ratios + `perf_joint_compare_v1` Before/After verdicts, and generates:
    - `doc/09_report/cross_language_compiler_interpreter_perf_comparison_2026-11-29.md`
    - `doc/10_metrics/perf/cross_language_compiler_interpreter_baseline_2026-11-29.sdn`
- `test/05_perf/compiler_interpreter_mem_storage_budget_spec.spl`:
  - Validates compile/run/interpreter time, RSS, storage, and startup budgets and schema contracts.
- `test/05_perf/app/debug/debug_spy_mode_perf_spec.spl`:
  - Benchmarks `trace_profile_fold_v1`, `XraySpyV1` (`ingest`, `lost`, `log_lines`, `profile`), `BmSpyDrainV1`, and `DebugServiceV1` (`authorize_at`, receipt eviction).
