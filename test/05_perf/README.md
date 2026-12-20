# Performance Benchmarks

This directory contains performance benchmarks, cross-language comparison harnesses, and executable SSpec performance suites for the Simple Language compiler, interpreter, runtime, and Debug Spy Mode.

## Design & Methodology

See [Cross-Language Compiler, Interpreter, Memory, Storage & Debug Spy Performance Matrix](../../doc/05_design/cross_language_compiler_interpreter_perf_matrix.md) for the full 7-dimension benchmark specification, fail-closed provenance rules, portable Windows/Linux/macOS timing & RSS methodology, and SSpec report generation pipeline.

## Benchmark & SSpec Files

| File | Description | Usage |
|------|-------------|-------|
| `cross_language_perf_report_generator_spec.spl` | SSpec that validates the full-matrix SDN receipt, runs `perf_joint_compare_v1`, and generates `doc/09_report/cross_language_compiler_interpreter_perf_comparison_2026-11-29.md` + SDN baseline | `simple test test/05_perf/cross_language_perf_report_generator_spec.spl --mode=interpreter` |
| `compiler_interpreter_mem_storage_budget_spec.spl` | SSpec enforcing compile/run/interpreter time, peak RSS, artifact/cache storage, and startup contracts | `simple test test/05_perf/compiler_interpreter_mem_storage_budget_spec.spl --mode=interpreter` |
| `app/debug/debug_spy_mode_perf_spec.spl` | SSpec benchmarking Debug Spy Mode (`trace_profile_fold_v1`, `XraySpyV1`, `BmSpyDrainV1`, `DebugServiceV1`) | `simple test test/05_perf/app/debug/debug_spy_mode_perf_spec.spl --mode=interpreter` |
| `app/debug/debug_service_v1_perf_spec.spl` | SSpec microbenchmark for `DebugServiceV1` session lookup, `authorize`, `authorize_at`, and receipt eviction | `simple test test/05_perf/app/debug/debug_service_v1_perf_spec.spl --mode=interpreter` |
| `std_benchmark_spec.spl` | Standard library benchmarking configuration & formatting SSpec | `simple test test/05_perf/std_benchmark_spec.spl --mode=interpreter` |
| `compiler_perf_baseline_spec.spl` | Compiler/interpreter baseline microbenchmarks (struct, array, dict, string) | `simple test test/05_perf/compiler_perf_baseline_spec.spl --mode=interpreter` |
| `compiler_runtime.spl` | Core `BenchmarkRunner` framework and standard microbenchmarks | Import and use `BenchmarkRunner` API |
| `compiler_loader_script_crosslang_perf_spec.spl` | Compiler/loader negative-cache and cross-language acceptance spec | `simple test test/05_perf/compiler_loader_script_crosslang_perf_spec.spl --mode=interpreter` |
| `simple_cross_language_perf_acceptance_v1_spec.spl` | Cross-language acceptance v1 fail-closed contract spec | `simple test test/05_perf/simple_cross_language_perf_acceptance_v1_spec.spl --mode=interpreter` |
| `native_layout_performance_spec.spl` | Native binary cold start, page fault, size and compile-time benchmarks (real `compile --native`) | `simple test test/05_perf/native_layout_performance_spec.spl` |
| `profile_scripts/profile_report_contract_test.shs` | Common contract test for profile scripts generating Markdown under `doc/09_report` | `sh test/05_perf/profile_scripts/profile_report_contract_test.shs` |
| `profile_scripts/cross_language_compile_matrix_contract_test.shs` | Contract test for `scripts/check/profile-cross-language-compile.shs` | `sh test/05_perf/profile_scripts/cross_language_compile_matrix_contract_test.shs` |
| `profile_scripts/profile_report_contract_negative_test.shs` | Negative mutation coverage for the cross-language report contract | `sh test/05_perf/profile_scripts/profile_report_contract_negative_test.shs` |
| `profile_scripts/cross_language_compile_failure_contract_test.shs` | Fail-closed compiler/report lifecycle test | `sh test/05_perf/profile_scripts/cross_language_compile_failure_contract_test.shs` |
| `profile_scripts/profile_help_contract_test.shs` | Cross-language profile `--help` contract test | `sh test/05_perf/profile_scripts/profile_help_contract_test.shs` |
| `profile_scripts/profile_binary_autoselect_test.shs` | Cross-language profile Simple-binary auto-selection regression | `sh test/05_perf/profile_scripts/profile_binary_autoselect_test.shs` |
| `profile_scripts/profile_docker_isolation_contract_test.shs` | Cross-language profile Docker isolation contract | `sh test/05_perf/profile_scripts/profile_docker_isolation_contract_test.shs` |
| `profile_scripts/concurrency_api_contract_test.shs` | Public concurrency API misuse and naming contract | `sh test/05_perf/profile_scripts/concurrency_api_contract_test.shs` |
| `stress/multicore_green_large_profile_gate_spec.spl` | SSpec companion gate for checked-in cross-language parallel profile reports | `simple test test/05_perf/stress/multicore_green_large_profile_gate_spec.spl --mode=interpreter` |

## Cross-Language Runner Scripts

```bash
# Full 7-dimension matrix (startup, compile speed/RAM/storage, run speed/RAM/storage,
# interpreter perf/mem/storage) across Simple native/interp, C, Rust, Go, Python, Bun, Java:
sh scripts/check/profile-cross-language-full-matrix.shs --runs 5 --warmups 2

# Generate SSpec Markdown + SDN comparison report from the receipt:
SIMPLE_LIB=src bin/simple test test/05_perf/cross_language_perf_report_generator_spec.spl --mode=interpreter

# Compile-stage matrix (simple, c, rust, go, python + bun, java):
sh scripts/check/profile-cross-language-compile.shs --runs 5 --warmups 2

# Legacy / Linux cross-language parallel profile:
sh scripts/check/check-cross-language-perf.shs --help
```

## Benchmark Categories

1. **Startup / Response Time:** Cold and warm p50/p95 for binary (`simple-native`, `c`, `rust`, `go`) and interpreter/JIT (`simple-interp`, `python`, `bun`, `java`).
2. **Compilation (Speed, RAM, Storage):** `compile_tiny` and `compile_medium` elapsed p50/p95, peak RSS KiB, output binary/object bytes, and scratch/intermediate bytes.
3. **Runtime Execution (Speed, RAM, Storage):** Checksum-verified `run_int_loop`, `run_fib`, `run_array_sum`, `run_string_build`, and `run_parallel`.
4. **Interpreter Perf, Memory & Storage:** Direct comparison of Simple interpreter against Python and Bun (and compiled baselines).
5. **Debug Spy Mode:** `trace_profile_fold_v1`, `XraySpyV1` (`collect`/`ingest`/`lost`/`log_lines`), `BmSpyDrainV1`, and `DebugServiceV1`.

## Reports & Receipts

- Canonical full-matrix SDN receipt: `build/test-artifacts/05_perf/cross_language_full_matrix/receipt.sdn`
- Generated SSpec comparison reports: `doc/09_report/*.md`
- Persistent SDN baseline metrics: `doc/10_metrics/perf/*.sdn`
- Spec manuals (Markdown only; never place `*_spec.spl` here): `doc/06_spec/05_perf/*.md`
