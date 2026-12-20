# Simple Interpreter (Normal) & Interpreter (JIT) vs Bun & Python Benchmark Report

- Schema: `interp-jit-vs-bun-python-v1`
- Host: `MINGW64_NT-10.0-26300 x86_64`
- Measurement config: warmups=1, measured_runs=3

## 1. Target Provenance & Runtime Footprint

| Target | Status | Admission | Runtime Binary Bytes | SHA-256 | Version |
|---|---|---|---:|---|---|
| simple_interp_normal | available | diagnostic-seed-interp | 41037824 | `fb30a3f333e69f35...` | Simple Language v1.0.0-rc.1 |
| simple_interp_jit | available | diagnostic-seed-jit | 41037824 | `fb30a3f333e69f35...` | Simple Language v1.0.0-rc.1 |
| bun | available | detected | 115378776 | `e06ad0864463c688...` | 1.4.5 |
| python | available | detected | 105696 | `7c2fc2b303a4ee3c...` | Python 3.13.17 |

## 2. Running Perf, Memory RSS & Storage Comparison (8 Checksum-Verified Workloads)

| Workload | Target | Status | Cold | Warm p50 | Warm p95 | Peak RSS KiB | Runtime B | Artifact B | Scratch B | Residual Temp B | vs Bun (p50) | vs Python (p50) | Checksum |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| startup_noop | simple_interp_normal | complete | 635.69 ms | 58.68 ms | 62.92 ms | 25220 | 41037824 | 0 | 20 | 0 | 1.71x | 1.95x | `empty` |
| startup_noop | simple_interp_jit | complete | 40.17 ms | 41.93 ms | 43.98 ms | 25928 | 41037824 | 0 | 20 | 0 | 1.22x | 1.39x | `empty` |
| startup_noop | bun | complete | 736.84 ms | 34.37 ms | 34.39 ms | 17676 | 115378776 | 0 | 11 | 0 | 1.00x | 1.14x | `empty` |
| startup_noop | python | complete | 39.81 ms | 30.11 ms | 30.15 ms | 10796 | 105696 | 0 | 5 | 0 | 0.88x | 1.00x | `empty` |
| startup_hello | simple_interp_normal | complete | 74.89 ms | 56.52 ms | 105.48 ms | 25400 | 41037824 | 0 | 29 | 0 | 2.16x | 2.04x | `hello` |
| startup_hello | simple_interp_jit | complete | 44.61 ms | 39.98 ms | 382.14 ms | 26020 | 41037824 | 0 | 29 | 0 | 1.53x | 1.44x | `hello` |
| startup_hello | bun | complete | 37.26 ms | 26.12 ms | 27.21 ms | 17880 | 115378776 | 0 | 22 | 0 | 1.00x | 0.94x | `hello` |
| startup_hello | python | complete | 29.37 ms | 27.69 ms | 28.03 ms | 10800 | 105696 | 0 | 15 | 0 | 1.06x | 1.00x | `hello` |
| run_int_loop | simple_interp_normal | complete | 4873.01 ms | 4963.61 ms | 5746.17 ms | 25504 | 41037824 | 0 | 156 | 0 | 76.19x | 17.03x | `lcg_2m=477511824` |
| run_int_loop | simple_interp_jit | complete | 54.16 ms | 56.75 ms | 63.55 ms | 26100 | 41037824 | 0 | 156 | 0 | 0.87x | 0.19x | `lcg_2m=477511824` |
| run_int_loop | bun | complete | 1767.54 ms | 65.14 ms | 72.27 ms | 23472 | 115378776 | 0 | 109 | 0 | 1.00x | 0.22x | `lcg_2m=477511824` |
| run_int_loop | python | complete | 462.74 ms | 291.48 ms | 303.22 ms | 10832 | 105696 | 0 | 91 | 0 | 4.47x | 1.00x | `lcg_2m=477511824` |
| run_fib | simple_interp_normal | complete | 9007.67 ms | 9572.28 ms | 9603.69 ms | 26412 | 41037824 | 0 | 136 | 0 | 116.93x | 153.60x | `fib28=317811` |
| run_fib | simple_interp_jit | complete | 46.08 ms | 45.26 ms | 96.96 ms | 26180 | 41037824 | 0 | 136 | 0 | 0.55x | 0.73x | `fib28=317811` |
| run_fib | bun | complete | 235.50 ms | 81.86 ms | 140.39 ms | 20440 | 115378776 | 0 | 98 | 0 | 1.00x | 1.31x | `fib28=317811` |
| run_fib | python | complete | 81.22 ms | 62.32 ms | 123.48 ms | 10836 | 105696 | 0 | 90 | 0 | 0.76x | 1.00x | `fib28=317811` |
| run_array_sum | simple_interp_normal | complete | 1042.51 ms | 523.63 ms | 533.90 ms | 34940 | 41037824 | 0 | 318 | 0 | 17.00x | 8.92x | `arr_sum=49925739` |
| run_array_sum | simple_interp_jit | complete | 68.45 ms | 44.90 ms | 45.76 ms | 28148 | 41037824 | 0 | 318 | 0 | 1.46x | 0.77x | `arr_sum=49925739` |
| run_array_sum | bun | complete | 947.42 ms | 30.80 ms | 35.94 ms | 23396 | 115378776 | 0 | 219 | 0 | 1.00x | 0.52x | `arr_sum=49925739` |
| run_array_sum | python | complete | 86.03 ms | 58.69 ms | 101.85 ms | 15712 | 105696 | 0 | 131 | 0 | 1.91x | 1.00x | `arr_sum=49925739` |
| run_dict_struct | simple_interp_normal | complete | 484.77 ms | 586.27 ms | 756.79 ms | 25684 | 41037824 | 0 | 418 | 0 | 16.24x | 19.79x | `dict_struct=48751000` |
| run_dict_struct | simple_interp_jit | complete | 58.42 ms | 50.08 ms | 52.62 ms | 27000 | 41037824 | 0 | 418 | 0 | 1.39x | 1.69x | `dict_struct=48751000` |
| run_dict_struct | bun | complete | 1775.48 ms | 36.09 ms | 37.33 ms | 19528 | 115378776 | 0 | 298 | 0 | 1.00x | 1.22x | `dict_struct=48751000` |
| run_dict_struct | python | complete | 37.97 ms | 29.62 ms | 256.12 ms | 10868 | 105696 | 0 | 236 | 0 | 0.82x | 1.00x | `dict_struct=48751000` |
| run_string_build | simple_interp_normal | complete | 99.16 ms | 89.42 ms | 98.27 ms | 26612 | 41037824 | 0 | 136 | 0 | 3.22x | 2.77x | `str_len=40000` |
| run_string_build | simple_interp_jit | complete | 56.40 ms | 57.59 ms | 164.56 ms | 26788 | 41037824 | 0 | 136 | 0 | 2.07x | 1.78x | `str_len=40000` |
| run_string_build | bun | complete | 29.69 ms | 27.79 ms | 44.83 ms | 19212 | 115378776 | 0 | 96 | 0 | 1.00x | 0.86x | `str_len=40000` |
| run_string_build | python | complete | 286.76 ms | 32.32 ms | 33.62 ms | 11288 | 105696 | 0 | 76 | 0 | 1.16x | 1.00x | `str_len=40000` |
| run_hot_call_jit | simple_interp_normal | complete | 747.56 ms | 769.50 ms | 1550.51 ms | 25516 | 41037824 | 0 | 214 | 0 | 24.56x | 20.86x | `hot_jit=415519914` |
| run_hot_call_jit | simple_interp_jit | complete | 61.43 ms | 48.08 ms | 127.89 ms | 26268 | 41037824 | 0 | 214 | 0 | 1.53x | 1.30x | `hot_jit=415519914` |
| run_hot_call_jit | bun | complete | 1868.55 ms | 31.32 ms | 33.44 ms | 20052 | 115378776 | 0 | 167 | 0 | 1.00x | 0.85x | `hot_jit=415519914` |
| run_hot_call_jit | python | complete | 139.25 ms | 36.89 ms | 149.91 ms | 10848 | 105696 | 0 | 145 | 0 | 1.18x | 1.00x | `hot_jit=415519914` |

## 3. Normal Interpreter vs JIT Tier-Up Speedup & Memory Delta

| Workload | Normal p50 | JIT p50 | JIT Speedup (Normal / JIT) | Normal RSS KiB | JIT RSS KiB |
|---|---:|---:|---:|---:|---:|
| startup_noop | 58.68 ms | 41.93 ms | 1.40x | 25220 | 25928 |
| startup_hello | 56.52 ms | 39.98 ms | 1.41x | 25400 | 26020 |
| run_int_loop | 4963.61 ms | 56.75 ms | 87.45x | 25504 | 26100 |
| run_fib | 9572.28 ms | 45.26 ms | 211.46x | 26412 | 26180 |
| run_array_sum | 523.63 ms | 44.90 ms | 11.66x | 34940 | 28148 |
| run_dict_struct | 586.27 ms | 50.08 ms | 11.71x | 25684 | 27000 |
| run_string_build | 89.42 ms | 57.59 ms | 1.55x | 26612 | 26788 |
| run_hot_call_jit | 769.50 ms | 48.08 ms | 16.00x | 25516 | 26268 |

## 4. In-Process Pure-Simple Normal & JIT Before/After Joint Verdicts (`perf_joint_compare_v1`)

| Benchmark | Mode | Before p95 | After p95 | Before RSS KiB | After RSS KiB | Time Ratio (x1000) | Mem Ratio (x1000) | Sum | Verdict | Notes |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| core_int_arith_loop_20k | normal_core_interp | 3847.17 ms | 1026.93 ms | 25504 | 25504 | 267 | 1000 | 1267 | overall-improvement | 3.75x faster; arena_growth 15000 -> 0 slots; rss_held_constant_1.00x |
| core_scope_push_pop_5k | normal_core_interp | 5213.87 ms | 2451.51 ms | 25504 | 25504 | 471 | 1000 | 1471 | overall-improvement | 2.13x faster; O(k) dirty-bucket reset; rss_held_constant_1.00x |
| core_func_table_lookup_2k | normal_core_interp | 973.14 ms | 709.66 ms | 25504 | 25504 | 730 | 1000 | 1730 | overall-improvement | 1.37x faster; empty-table fast path + cached hash; rss_held_constant_1.00x |
| hir_try_construct_struct_500 | normal_hir_interp | 26.87 ms | 6.16 ms | 25504 | 25504 | 230 | 1000 | 1230 | overall-improvement | 4.36x faster; O(1) struct_by_name/class_by_name index; rss_held_constant_1.00x |
| hir_eval_binop_5000 | normal_hir_interp | 24.25 ms | 17.14 ms | 25504 | 25504 | 708 | 1000 | 1708 | overall-improvement | 1.41x faster; zero-alloc trace-off guard; rss_held_constant_1.00x |
| mir_execir_200x500_calls | normal_execir_vm | 16.19 ms | 15.52 ms | 25504 | 25504 | 959 | 1000 | 1959 | overall-improvement | 1.04x faster; single-pass fingerprint + unified memo; rss_held_constant_1.00x |
| execir_run_50000 | normal_execir_vm | 5.60 ms | 5.36 ms | 25504 | 25504 | 957 | 1000 | 1957 | overall-improvement | 1.04x faster; range-partitioned dispatch; rss_held_constant_1.00x |
| tiered_jit_record_and_is_native_10k | pure_simple_jit | 1439.48 ms | 976.47 ms | 26100 | 26100 | 679 | 1000 | 1679 | overall-improvement | 1.47x faster; split hot_call_counts + native_ready cache; rss_held_constant_1.00x |
| jit_backend_compile_10fns | pure_simple_jit | 30746.71 ms | 20502.36 ms | 26100 | 26100 | 667 | 1000 | 1667 | overall-improvement | 1.50x faster; trim 47->4 prescan dict clones; rss_held_constant_1.00x |
| jit_backend_try_execute_50 | pure_simple_jit | 80.00 ms | 78.44 ms | 26100 | 26100 | 981 | 1000 | 1981 | overall-improvement | 1.02x faster; cached ret_kind tag + skip redundant has_function; rss_held_constant_1.00x |
| core_jit_enabled_exec_5k | pure_simple_jit | 2277.33 ms | 2103.43 ms | 26100 | 26100 | 924 | 1000 | 1924 | overall-improvement | 1.08x faster; single-hash fused lookup + bounded compaction; rss_held_constant_1.00x |
| jit_sffi_10_handles | pure_simple_jit | 59159.93 ms | 53349.09 ms | 26100 | 26100 | 902 | 1000 | 1902 | overall-improvement | 1.11x faster; cached HIR index + 0 residual tmp/jit files; rss_held_constant_1.00x |

