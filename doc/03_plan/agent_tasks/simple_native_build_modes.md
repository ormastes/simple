# Agent Tasks: Simple Native Build Modes & Dev Compile Optimization

**Date:** 2026-12-03
**Feature:** `simple_native_build_modes`
**Target Branch:** `release/1.0.0`

## Cooperative Plan & Review Ownership

| Role | Agent / Model | Scope |
|---|---|---|
| **Strategy & Plan Author** | Carbon (`pro`) | End-to-end 3-PR strategy, host toolchain/SCV/Stage-4 risk audit, PR 1–3 gating |
| **Lower-Model Sidecars** | N/A | Narrow compiler/CLI/perf lane; executed directly with full file/test verification |
| **Implementation & Benchmark Owner** | Execution + Verification Runner | Benchmarks (`measure_one.exe`), resolver/CLI/backend/linker impl, SPipe specs, Stage 4 rebuild |
| **Pre-Land Reviewer** | Carbon (`pro`) | Independent exact-head diff + evidence review before merging each PR (PR 1, PR 2, PR 3) onto `release/1.0.0` |

## PR Staging

1. **PR 1 (`work/perf-matrix-agent-and-build-modes-20261203`)**: Windows x86_64 5-language + runtime agent perf matrix, non-destructive cross-link in ARM64 matrix, verbatim `doc/05_design/simple_native_build_modes.md`, SPipe research/requirements/architecture/plan docs.
2. **PR 2 (`work/simple-native-build-modes-spipe-20261203`)**: Canonical `--profile=dev|debug|release`, unified resolver, `simple.sdn` `profiles:`, `--explain-profile`, `--lto`/`--spy`/`--debug-info`/`--debug-storage`/`--linker`, positional/coordinator parity, internal linker fixes, complete SPipe + unit/integration specs + build guide.
3. **PR 3 (`work/dev-compile-speed-opt-20261203`)**: Semantics-preserving `dev` compile-speed optimizations, rebuilt pure-Simple Stage 4 binary verification, matched Go-vs-Simple re-benchmark, post-optimization report.
