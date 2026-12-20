# Cross-Language Performance Comparison Report Generator Manual

## Purpose

Executable SSpec specification that validates the canonical SDN measurement receipt produced by `scripts/check/profile-cross-language-full-matrix.shs` and generates human-readable Markdown and machine-readable SDN comparison reports across Simple (native + interpreter), C, Rust, Go, Python, Bun, and Java.

## Run Command

```bash
sh scripts/check/profile-cross-language-full-matrix.shs --quick
SIMPLE_LIB=src bin/simple test test/05_perf/cross_language_perf_report_generator_spec.spl --mode=interpreter
```

## Outputs

- Markdown Report: `doc/09_report/cross_language_compiler_interpreter_perf_comparison_2026-11-29.md`
- Baseline SDN: `doc/10_metrics/perf/cross_language_compiler_interpreter_baseline_2026-11-29.sdn`

## Fail-Closed Guarantees

- Every `complete` row requires `samples > 0`, `p50_us > 0`, `p95_us > 0`, and `peak_rss_kib > 0`.
- Missing toolchains stay explicitly `unavailable` with `p50_us == 0`, `p95_us == 0`, and a non-empty reason.
- When `PERF_COMPARE_AFTER=1`, Before vs After comparisons use `perf_joint_compare_v1` to compute joint time and memory ratios.
