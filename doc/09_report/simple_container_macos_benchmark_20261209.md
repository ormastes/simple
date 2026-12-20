# Simple Container macOS Benchmark Receipt — Pure-Simple Seatbelt vs Docker (2026-12-09)

- **TODO:** `#474` (Phase 5 macOS container benchmark receipt)
- **Host:** Apple M4 (`aarch64-apple-darwin`, macOS 26.5 build `25F71`, 24 GiB RAM)
- **Worktree / Branch:** `/Users/ormastes/work/mac_fix_bugs` (`work/mac-fix-bugs-20261209`)
- **Executable Spec:** `test/03_system/app/container/feature/macos_seatbelt_benchmark_v1_spec.spl`
- **Native Binary (`core-c-bootstrap`):** `tmp/macos_seatbelt_benchmark_v1_spec` (SHA-256 `d7cf852e5072cf9290297ad47b186ff91127a0a04c9c65cec10ec1a7b945bf87`)

## Executed Checks & Receipts

1. **Unit profile / Sandbox-exec check (`seatbelt_profile_v1_spec.spl`):**
   - Command: `SIMPLE_LIB=/Users/ormastes/work/mac_fix_bugs/src /Users/ormastes/simple/bin/release/aarch64-apple-darwin-macho/simple run test/01_unit/lib/nogc_async_mut/container/providers/macos/seatbelt_profile_v1_spec.spl`
   - Result: `16/16 ok` (`EXIT=0`).
2. **Native Phase 5 Benchmark (`macos_seatbelt_benchmark_v1_spec.spl`):**
   - Build: `/Users/ormastes/simple/bin/release/aarch64-apple-darwin-macho/simple native-build --runtime-bundle core-c-bootstrap --entry-closure --threads 1 --entry test/03_system/app/container/feature/macos_seatbelt_benchmark_v1_spec.spl --output tmp/macos_seatbelt_benchmark_v1_spec`
   - Run: `/usr/bin/time -l ./tmp/macos_seatbelt_benchmark_v1_spec` (`EXIT=0`, `4.32 real 0.77 user 0.81 sys`, `maximum resident set size: 103563264`, `peak memory footprint: 9355576`)
   - Output:
     ```text
     macOS container benchmark: Pure-Simple Seatbelt vs Docker
         it qualifies macOS Seatbelt host and prepares immutable store ... ok
     BENCHMARK pure_macos_seatbelt_v1 samples_ms=[214, 220, 234] min_ms=214 median_ms=220 max_ms=234
         it benchmarks Pure-Simple macOS Seatbelt one-shot lifecycle across 3 iterations ... ok
     SKIP: macOS Docker daemon unreachable
         it benchmarks macOS Docker runtime if daemon is running or skips honestly ... skipped
         it leaves zero container or temporary directory residue ... ok
     ```

## Summary

| Provider | Status on M4 Host | Samples (ms) | Min / Median / Max (ms) | Notes |
|---|---|---|---|---|
| `pure_macos_seatbelt_v1` | `PASS` (3 iterations + qualify + 0 residue) | `[214, 220, 234]` | `214 / 220 / 234` | Real `/usr/bin/sandbox-exec` over `immutable_store_v1` + `storage_view_v1` `"main"` root |
| `macos_docker_v1` | `SKIP` (honest daemon skip) | — | — | `docker info` exit 1 (`Cannot connect to the Docker daemon at unix:///Users/ormastes/.orbstack/run/docker.sock`) |
