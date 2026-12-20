# Cross-Language Compiler, Interpreter, Memory & Storage Performance Comparison

- Schema: `cross-language-full-matrix-v1`
- Host: `MSYS_NT-10.0-26100 x86_64`
- Config: warmups=1, measured_runs=3, compile_runs=1

## 1. Toolchain Provenance & Runtime Footprint

| Target | Status | Admission | Runtime Binary Bytes | SHA-256 | Version |
|---|---|---|---:|---|---|
| simple_native | available | pure-simple-stage3 | 32830976 | `cd01c4f051437846...` | simple-bootstrap 1.0.0-rc.1 |
| simple_interp | available | diagnostic-seed-interp | 45058560 | `753e23db4789463b...` | WARNING: this Rust-built Simple binary is a bootstrap seed only; do not use it as the normal tool. |
| c | available | detected | 14336 | `20ba185694274429...` | clang version 23.1.2 (https://github.com/llvm/llvm-project.git 85ac560262434c9ccfc0c183ec22d4138ed647fb) |
| rust | available | detected | 12721664 | `6f4bef66261261fc...` | rustc 1.101.0-nightly (92b5b8c87 2026-10-29) |
| go | unavailable | toolchain-not-found | 0 | `unavailable` | unavailable |
| python | available | detected | 105696 | `85b71d8c6ec19059...` | Python 3.13.15 |
| bun | available | detected | 115378776 | `e06ad0864463c688...` | 1.4.5 |
| java | unavailable | toolchain-not-found | 0 | `unavailable` | unavailable |

## 2. Binary & Interpreter Startup / Response Time

| Workload | Target | Status | Cold | Warm p50 | Warm p95 | Peak RSS KiB | Artifact B | Reason |
|---|---|---|---:|---:|---:|---:|---:|---|
| startup_noop | simple_native | complete | 1562.19 ms | 101.48 ms | 2644.00 ms | 5156 | 77824 | measured |
| startup_noop | simple_interp | complete | 2821.54 ms | 216.70 ms | 2692.20 ms | 23740 | 45058560 | measured |
| startup_noop | c | complete | 2648.95 ms | 106.55 ms | 111.92 ms | 5136 | 65024 | measured |
| startup_noop | rust | complete | 1568.90 ms | 1653.57 ms | 7653.75 ms | 5240 | 122880 | measured |
| startup_noop | go | unavailable | unavailable | unavailable | unavailable | unavailable | unavailable | toolchain-not-found |
| startup_noop | python | complete | 1512.63 ms | 1698.35 ms | 4664.17 ms | 11276 | 105696 | measured |
| startup_noop | bun | complete | 2909.88 ms | 101.31 ms | 106.09 ms | 18176 | 115378776 | measured |
| startup_noop | java | unavailable | unavailable | unavailable | unavailable | unavailable | unavailable | toolchain-not-found |
| startup_hello | simple_native | complete | 1334.40 ms | 155.36 ms | 4367.32 ms | 5208 | 212480 | measured |
| startup_hello | simple_interp | complete | 9523.77 ms | 274.50 ms | 3201.41 ms | 30164 | 45058560 | measured |
| startup_hello | c | complete | 1584.66 ms | 108.85 ms | 1660.14 ms | 5168 | 65536 | measured |
| startup_hello | rust | complete | 96.46 ms | 69.17 ms | 1613.34 ms | 5316 | 129536 | measured |
| startup_hello | go | unavailable | unavailable | unavailable | unavailable | unavailable | unavailable | toolchain-not-found |
| startup_hello | python | complete | 163.35 ms | 229.67 ms | 1497.25 ms | 11304 | 105696 | measured |
| startup_hello | bun | complete | 1510.44 ms | 239.75 ms | 2983.63 ms | 18388 | 115378776 | measured |
| startup_hello | java | unavailable | unavailable | unavailable | unavailable | unavailable | unavailable | toolchain-not-found |

## 3. Compile Speed, Compile RAM & Compile Storage

| Workload | Target | Status | Cold | p50 | p95 | Compile RSS KiB | Output B | Scratch/Cache B | Reason |
|---|---|---|---:|---:|---:|---:|---:|---:|---|
| compile_tiny | simple_native | complete | 396389.53 ms | 396389.53 ms | 396389.53 ms | 124028 | 212480 | 33792 | measured |
| compile_tiny | c | complete | 12635.79 ms | 6415.95 ms | 12635.79 ms | 5208 | 65536 | 0 | measured |
| compile_tiny | rust | complete | 12023.64 ms | 2109.43 ms | 12023.64 ms | 12284 | 129536 | 0 | measured |
| compile_tiny | go | unavailable | unavailable | unavailable | unavailable | unavailable | unavailable | unavailable | toolchain-not-found |
| compile_tiny | python | complete | 1648.73 ms | 1648.73 ms | 4666.62 ms | 13572 | 229 | 0 | measured-py_compile |
| compile_tiny | bun | complete | 1640.85 ms | 1640.85 ms | 2900.96 ms | 12836 | 102 | 0 | measured-bun-build |
| compile_tiny | java | unavailable | unavailable | unavailable | unavailable | unavailable | unavailable | unavailable | toolchain-not-found |
| compile_medium | simple_native | complete | 422059.44 ms | 422059.44 ms | 422059.44 ms | 311408 | 220160 | 37888 | measured |
| compile_medium | c | complete | 9453.39 ms | 3561.15 ms | 9453.39 ms | 5212 | 67584 | 0 | measured |
| compile_medium | rust | complete | 9829.89 ms | 6112.30 ms | 9829.89 ms | 12180 | 129536 | 0 | measured |
| compile_medium | go | unavailable | unavailable | unavailable | unavailable | unavailable | unavailable | unavailable | toolchain-not-found |
| compile_medium | python | complete | 1487.25 ms | 1590.01 ms | 4488.41 ms | 13980 | 6474 | 0 | measured-py_compile |
| compile_medium | bun | complete | 4434.80 ms | 193.04 ms | 4434.80 ms | 13228 | 3001 | 0 | measured-bun-build |
| compile_medium | java | unavailable | unavailable | unavailable | unavailable | unavailable | unavailable | unavailable | toolchain-not-found |

## 4. Running Speed, Run RAM, Run Storage & Interpreter Comparison

| Workload | Target | Status | p50 | p95 | Run RSS KiB | Artifact B | vs C (p50) | vs Python (p50) | Checksum |
|---|---|---|---:|---:|---:|---:|---:|---:|---|
| run_int_loop | simple_native | complete | 91.68 ms | 1190.83 ms | 5240 | 84992 | 0.45x | 0.04x | `lcg_2m=477511824` |
| run_int_loop | simple_interp | complete | 324.27 ms | 1546.45 ms | 30904 | 45058560 | 1.59x | 0.15x | `lcg_2m=477511824` |
| run_int_loop | c | complete | 203.53 ms | 1314.53 ms | 5184 | 67584 | 1.00x | 0.10x | `lcg_2m=477511824` |
| run_int_loop | rust | complete | 107.55 ms | 182.45 ms | 5324 | 130048 | 0.53x | 0.05x | `lcg_2m=477511824` |
| run_int_loop | go | unavailable | unavailable | unavailable | unavailable | unavailable | n/a | n/a | toolchain-not-found |
| run_int_loop | python | complete | 2108.72 ms | 3920.66 ms | 11336 | 105696 | 10.36x | 1.00x | `lcg_2m=477511824` |
| run_int_loop | bun | complete | 199.03 ms | 1559.56 ms | 24036 | 115378776 | 0.98x | 0.09x | `lcg_2m=477511824` |
| run_int_loop | java | unavailable | unavailable | unavailable | unavailable | unavailable | n/a | n/a | toolchain-not-found |
| run_fib | simple_native | complete | 1626.74 ms | 8057.45 ms | 5240 | 83968 | 10.23x | 0.54x | `fib30=832040` |
| run_fib | simple_interp | complete | 5328.77 ms | 7482.91 ms | 28628 | 45058560 | 33.52x | 1.75x | `fib30=832040` |
| run_fib | c | complete | 158.97 ms | 2528.08 ms | 5184 | 67584 | 1.00x | 0.05x | `fib30=832040` |
| run_fib | rust | complete | 5297.12 ms | 5923.90 ms | 5328 | 129536 | 33.32x | 1.74x | `fib30=832040` |
| run_fib | go | unavailable | unavailable | unavailable | unavailable | unavailable | n/a | n/a | toolchain-not-found |
| run_fib | python | complete | 3037.30 ms | 4151.04 ms | 11352 | 105696 | 19.11x | 1.00x | `fib30=832040` |
| run_fib | bun | complete | 3026.42 ms | 5529.53 ms | 23292 | 115378776 | 19.04x | 1.00x | `fib30=832040` |
| run_fib | java | unavailable | unavailable | unavailable | unavailable | unavailable | n/a | n/a | toolchain-not-found |
| run_array_sum | simple_native | complete | 1441.03 ms | 1837.05 ms | 6312 | 88064 | 0.74x | 0.21x | `arr_sum=49792969` |
| run_array_sum | simple_interp | complete | 4556.51 ms | 8881.77 ms | 29732 | 45058560 | 2.35x | 0.65x | `arr_sum=49792969` |
| run_array_sum | c | complete | 1938.40 ms | 3025.52 ms | 6024 | 67584 | 1.00x | 0.28x | `arr_sum=49792969` |
| run_array_sum | rust | complete | 1530.66 ms | 6316.90 ms | 6156 | 130560 | 0.79x | 0.22x | `arr_sum=49792969` |
| run_array_sum | go | unavailable | unavailable | unavailable | unavailable | unavailable | n/a | n/a | toolchain-not-found |
| run_array_sum | python | complete | 7021.84 ms | 9295.01 ms | 16200 | 105696 | 3.62x | 1.00x | `arr_sum=49792969` |
| run_array_sum | bun | complete | 1602.25 ms | 5522.28 ms | 24908 | 115378776 | 0.83x | 0.23x | `arr_sum=49792969` |
| run_array_sum | java | unavailable | unavailable | unavailable | unavailable | unavailable | n/a | n/a | toolchain-not-found |
| run_string_build | simple_native | complete | 1852.66 ms | 6952.96 ms | 54440 | 87552 | 6.31x | 1.14x | `str_len=20000` |
| run_string_build | simple_interp | complete | 1943.82 ms | 2976.24 ms | 24220 | 45058560 | 6.62x | 1.20x | `str_len=20000` |
| run_string_build | c | complete | 293.67 ms | 4185.89 ms | 5180 | 67584 | 1.00x | 0.18x | `str_len=20000` |
| run_string_build | rust | complete | 1653.02 ms | 1702.80 ms | 5328 | 129536 | 5.63x | 1.02x | `str_len=20000` |
| run_string_build | go | unavailable | unavailable | unavailable | unavailable | unavailable | n/a | n/a | toolchain-not-found |
| run_string_build | python | complete | 1622.30 ms | 1750.77 ms | 11364 | 105696 | 5.52x | 1.00x | `str_len=20000` |
| run_string_build | bun | complete | 1904.04 ms | 6024.67 ms | 19536 | 115378776 | 6.48x | 1.17x | `str_len=20000` |
| run_string_build | java | unavailable | unavailable | unavailable | unavailable | unavailable | n/a | n/a | toolchain-not-found |
| run_parallel | simple_native | failed | unavailable | unavailable | unavailable | unavailable | n/a | n/a | checksum_mismatch_got_par_sum=5310002899 |
| run_parallel | simple_interp | complete | 4213.29 ms | 7976.66 ms | 29728 | 45058560 | 1.18x | 0.70x | `par_sum=4168202685` |
| run_parallel | c | complete | 3573.37 ms | 6287.61 ms | 4720 | 68096 | 1.00x | 0.59x | `par_sum=4168202685` |
| run_parallel | rust | complete | 2012.02 ms | 6020.50 ms | 4908 | 157696 | 0.56x | 0.33x | `par_sum=4168202685` |
| run_parallel | go | unavailable | unavailable | unavailable | unavailable | unavailable | n/a | n/a | toolchain-not-found |
| run_parallel | python | complete | 6047.31 ms | 6094.73 ms | 14540 | 105696 | 1.69x | 1.00x | `par_sum=4168202685` |
| run_parallel | bun | complete | 1954.70 ms | 4588.49 ms | 24456 | 115378776 | 0.55x | 0.32x | `par_sum=4168202685` |
| run_parallel | java | unavailable | unavailable | unavailable | unavailable | unavailable | n/a | n/a | toolchain-not-found |

## 5. Baseline Snapshot Status

Initial Before baseline captured. Re-run after Phase 4 optimizations with baseline retained at `doc/10_metrics/perf/cross_language_compiler_interpreter_baseline_2026-11-29.sdn` to emit Before/After `perf_joint_compare_v1` verdicts.

## 6. Debug Spy Mode Before/After Verification

Verified via `test/05_perf/app/debug/debug_spy_mode_perf_spec.spl` (4/4 PASS) and `test/05_perf/app/debug/debug_service_v1_perf_spec.spl` (3/3 PASS) plus unit suites (`xray_spy_*`, `xray_container_v1`, `bm_spy_emitter_pre_init`, `cdp_debug_service_adapter_v1`).

| Benchmark | Before (us) | After (us) | Speedup | Optimization Applied |
|---|---:|---:|---:|---|
| `xray_spy_lost_50x` | 692,425 | 962 | 720.00x | O(1) incremental `stored_loss` accumulator in `xray_spy_v1.spl` |
| `debug_service_authorize_at_4500` | 37,324,458 | 2,252,411 | 16.57x | `Dict<text, i64>` session index, zero-alloc `session_count()`, amortized `receipt_head`/`action_stamp_head` cursors, O(1) monotonic rate-limit counter in `service_v1.spl` |
| `xray_spy_ingest_3848` | 2,199,172 | 411,401 | 5.35x | O(M) `ingest()` using `context_last_seq: Dict<i64, u64>` + 12-word decoder (`trace_event_decode_words_v1`) |
| `xray_spy_log_lines_3840` | 370,962 | 95,447 | 3.89x | Kind-first dispatch + `site_cache: Dict<i64, text>` memoization; `pump()` skips `site_name()` unless `Logging` |
| `trace_profile_fold_v1_2000_d20` | 290,858 | 142,619 | 2.04x | `Dict<i64, i64>` `fn_to_idx` + per-context O(1) call stack push/pop in `observer_profile_v1.spl` |
| `xray_spy_profile_3848` | 450,974 | 238,275 | 1.89x | Combined profile fold + single-pass ring decode |
| `bm_spy_drain_240` | 30,761 | 31,527 | 0.98x | Within run noise |
| `debug_service_v1_perf_spec` test 3 (past `max_receipts=4096`) | 9,456,000 ns (RED) | < 5,000,001 ns (GREEN) | > 1.89x | Eliminated linear `_recent_action_count` scan across 60s window |

## 7. Pure-Simple Compiler, Interpreter, Memory & Storage Optimizations + Windows C-Runtime Bottleneck

### 7.1 Compiler & Core Interpreter Microbenchmarks (Before -> After)

| Benchmark | Before | After | Change | Location & Mechanism |
|---|---:|---:|---:|---|
| `lexer_init_12k_x40` | 17,464,191 us | 241,540 us | 72.30x faster | `lexer.spl`: zero-alloc `value.byte_at(i) == 0` over `byte_len()` + module-local `lex_state` dict when `not lex_env_save_on()` |
| `module_logical_name_x400` | 159,305 us | 148,829 us | 1.07x faster | `module_path_naming.spl`: early-return `_module_logical_name_cache` + `[text]` `.join("")`; `seen_names` dedup in `driver_pipeline_lowering.spl` |
| `dependency_closure_240` | 259,860 us | 256,610 us | O(V+E) complexity | `incremental.spl`: `seen_set: {text: bool}` replacing `O(V*E)` `seen.contains` |
| `val_struct_upsert_find_250` | 381,162 us | 132,526 us | 2.88x faster | `value.spl`: parallel `struct_row_map_valid` + `Dict<text, i64>` field index for rows with `>= 16` fields |
| `hashmap_chain_probe_800` | 537,125 us (256 buckets, 7,680 steps) | 521,748 us (1024 buckets, 4,640 steps) | 1.66x fewer probes | `hashmap.spl`: `HM_SIZE` 256 -> 1024, `SCOPE_HM_SIZE` 32 -> 64 |

- **Interpreter Interpolation & Call Path**: `access_literal_assign_eval.spl` & `eval_access.spl` rewritten with run-slicing + `.join("")` over `byte_len()` and bounded 2048-entry memo cache; `eval_calls.spl` caches `caller_file` once per call.
- **Compiler Memory (`driver_hir_pipeline_lowering.spl`)**: streaming `value_struct_layout_declarations_v1` wrapped in `driver_hir_loop_aux_scope_begin_v1("layout-projection", ...)` + `transient_scope_pause/promote/end`, matching the non-streaming path.
- **Compiler Storage (`native_cache_lease.spl` & `driver_types.spl`)**: added `SIMPLE_NATIVE_CACHE_MIN_AGE_S` tunable GC floor via `io_runtime.env_get_opt` (default 21,600s; `CompileOptions.default().strip_output == false` contract preserved, `native_binary_strip_contract_spec.spl` 3/3 PASS); hoisted `empty_sha` and added O(N+M) capsule lookup map in `driver_types.spl`.

### 7.2 Windows Runtime C Compilation Bottleneck Breakdown (`compile_tiny` / `compile_medium`)

| Step / Mode | Measured Wall Time | Mechanism & Root Cause |
|---|---:|---|
| Full `native-build --mode one-binary --threads 1` (`compile_tiny`, `SIMPLE_RT_OBJ_CACHE=0`) | 396.39 s (prior clean run: 374.68 s) | ~17–23 s Simple frontend/MIR/LLVM + ~351–375 s serial `clang.exe -c` across 45 `core-c-bootstrap` `.c` TUs |
| Full `native-build --mode one-binary --threads 1` (`compile_medium`, `SIMPLE_RT_OBJ_CACHE=0`) | 422.06 s | Same serial 45-TU C runtime dominance + 40-fn module compilation (peak RSS 311,408 KiB) |
| `native-build --emit-object --threads 1` (single module `.spl -> .o`) | 17.06 – 20.41 s | Pure-Simple frontend + MIR + LLVM object emission alone (probe runs `task-1014` & `task-1038`) |
| 8-way parallel 45-TU `libsimple_rt_core_c.a` + `entry_shim.o` | 71.27 – 92.11 s | **~4–5x faster** than serial C runtime compilation; linked exe size shrinks `212,480 B` -> `79,360 B` (`probe_hello.exe`) |
| Windows content-hash cache (`SIMPLE_RT_OBJ_CACHE=1`) | > 11–27 min timed out | Host `%LOCALAPPDATA%\Simple\cache\runtime-objects-v1` holds 9,260 key files / 8,965 objects (`104 KB` `.deps.sdn` per TU, ~300 `<windows.h>` headers SHA-256-hashed in pure Simple) and `runtime_compiler.spl:1342` disables `rt_parallel_eligible` whenever `windows_toolchain != ""` |

## 8. Provenance, Discovered Defects & Known Host Constraints

- **`simple_native` Provenance**: Prebuilt Stage 3 binary (`C:/dev/p3_goal_20261116/stage3_from_s2/simple_stage3_srfix5.exe`, `admission=pure-simple-stage3`, SHA-256 `cd01c4f0...`). Source-level improvements in Lanes A–C (`src/compiler/**`) are verified by unit/perf specs against working-tree `SIMPLE_LIB` and will reflect in native compiler self-execution on the next Stage 3/4 bootstrap rebuild.
- **`simple_interp` Provenance**: Explicitly labeled `diagnostic-seed-interp` (Rust seed `C:/dev/wt/appmisc-3/.tgt/release/simple.exe`, SHA-256 `753e23db...`).
- **Missing Host Toolchains**: `go` and `java` are absent on this host (`status=unavailable`, `reason=toolchain-not-found`); zero numbers were fabricated.
- **Discovered Native Worker Arg-Tagging Bug (`run_parallel` on `simple_native`)**: `sn_parallel.exe` output `par_sum=5310002899` instead of expected `4168202685` (`simple_interp`, `c`, `rust`, `python`, `bun` all produced exact `4168202685`). Exact arithmetic confirms `sum(lcg(seed << 3, 500000 << 3)) == 5310002899`: `src/lib/nogc_sync_mut/concurrent/thread.spl:94,182` passes generic `A, B` (`data1`, `data2`) tagged as RuntimeValue ints (`v << 3`) to `rt_thread_spawn_isolated_with_args`, while `src/runtime/runtime_thread.c:905-910` (`spl_worker_callable`) sets `*raw = 0` assuming Cranelift boxed workers, passing 8x-shifted arguments directly to LLVM-compiled `fn(i64, i64) -> i64` workers. Also note `profile-cross-language-full-matrix.shs --quick` passed `--threads 1` after multi-threaded `--threads 8` hit sparse-checkout `SCV-E-ADMISSION` on `src/app/cmm_lsp`.
- **Pre-Existing Baseline Issues**: (1) Rust-seed circular import `compiler.core.interpreter.eval <-> eval_units` (`eval_had_error`) observed on untouched baseline specs (`core_expression_interpolation_spec.spl`, `core_array_cow_spec.spl`); (2) Pre-existing `cross_language_compiler_provenance_contract_test.shs` 6-arg call mismatch against untouched `scripts/check/check-cross-language-perf.shs` on `release/1.0.0`.

