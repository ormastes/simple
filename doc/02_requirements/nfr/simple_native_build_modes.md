# Non-Functional Requirements: Simple Native Build Modes

**Date:** 2026-12-03
**Feature:** `simple_native_build_modes`
**Branch:** `release/1.0.0`

| ID | Category | Target / Constraint | Verification Mechanism |
|---|---|---|---|
| **NFR-001** | Compile Speed (`dev` vs Go) | After PR 3 compile-speed optimizations and rebuilding the pure-Simple Stage 4 binary, Simple `dev` compile latency (warm changed-input and warm unchanged Hello / single-module app) must beat Go (`go build`) on matched Windows x86_64 runs without disabling any language, type, borrow, or runtime bounds checks. | Matched cross-language compile benchmark (`measure_one.exe` / `profile-cross-language-compile.shs`) comparing rebuilt Stage 4 vs Go 1.27.4 across 5 interleaved rounds with checksum verification. |
| **NFR-002** | Spy / XRay Overhead Budgets | On small native fixtures: balanced Spy overhead targets `<= 10 KiB` executable growth vs Spy-off external-debug, `<= 5%` warm build overhead, and `<= 1%` inactive runtime overhead (reporting platform availability honestly where backend adapters are pending). | Paired interleaved benchmarks comparing Spy-off, dormant/inactive, counting, and recording modes across Simple, Java `-javaagent`/JFR, Go `runtime/trace`/`pprof`, and Clang XRay. |
| **NFR-003** | Correctness & Determinism | 100% identical runtime output (`CHECKSUM=1379618796` for `argc=2`, `CHECKSUM=90660334` for `argc=3`) across all optimization, debug, Spy, LTO, and linker combinations; `--spy=off` maintains deterministic equivalence. | Non-DCE checksum verification across every matrix cell + unit/system specs. |
| **NFR-004** | Bootstrap Isolation | Managed `phase3` (`dev`-only) and `phase4` (`prod` default) recipes, cache namespaces, and receipt identities must not change behavior when ordinary user defaults evolve. | `target_profile_spec.spl`, `bootstrap_focused_native_build_spec.spl`, `cli_native_build_spec.spl`. |
| **NFR-005** | Architecture & Code Hygiene | All env/process calls in new app/gc code follow env/process facades (`direct-env-runtime-guard.shs`); no unauthorized public primitive API additions (`check-primitive-api-added.shs`); `doc/06_spec` contains zero `.spl` files and zero stub manuals; compiler/MCP/LSP checks stay green. | `direct-env-runtime-guard.shs`, `check-primitive-api-added.shs`, `<runtime> check`, `mcp_stdio_integration_spec.spl`. |
| **NFR-006** | Honest Measurement & Provenance | Never extrapolate, fabricate, or substitute Rust-seed numbers as pure-Simple Stage 4 numbers. Disclose exact tool versions, binary hashes, host CPU/RAM, and concurrent load in every benchmark report. | Carbon exact-head review against raw SDN/JSON receipts. |
