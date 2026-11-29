# Simple Container Windows Benchmark Report (2026-11-29)

Status: **LIVE_VERIFIED** on Windows host (`4 examples, 0 failures, 0 skipped`).

## Environment & Reproduction

- **Date:** 2026-11-29
- **Branch / Base Commit:** `work/container-win-benchmark-20261129` rebased onto `0be080de783c76efbbce3fb354981a630fd61a14` (`origin/release/1.0.0`)
- **Spec:** [windows_container_benchmark_v1_spec.spl](../../test/03_system/app/container/feature/windows_container_benchmark_v1_spec.spl)
- **Runner Binary:** `C:/dev/keep/seeds/simple-local-20261129a.exe` (seed-rev `7fc1937ebc4556b16609b90daeeaa049bd575060`)
- **Command Run (PowerShell):**
  ```powershell
  $env:SIMPLE_LIB = "C:/dev/lanes/ag-container-bench/src"
  C:/dev/keep/seeds/simple-local-20261129a.exe test test/03_system/app/container/feature/windows_container_benchmark_v1_spec.spl
  ```
- **Host OS:** Windows 11 Pro `10.0.26300` (`10.0 26300 (26100.1.amd64fre.ge_release.240331-1435)`)
- **Container Engine:** Docker Engine `29.10.1` (build `c48360f`, engine ID `e18ec34f-912a-4733-89de-cdc156c4e9ad`, named pipe `npipe:////./pipe/docker_engine`)
- **Docker Image:** `mcr.microsoft.com/windows/nanoserver:ltsc2025` (`mcr.microsoft.com/windows/nanoserver@sha256:5c42e42b31816a3a7619cb71b4f14353793a47293e198dbde8fe4fce2c8935cb`, image ID `sha256:b911cb54b918608b1fe776b4627c57875e1cb74d6746703ac6155530d23e4587`, OsVersion `10.0.26100.33828`, `--isolation=process`)
- **Clock Source:** `sosix_time_now_monotonic_ms` (monotonic milliseconds)

## Measured Results (3 Iterations Each)

### Per-Iteration & Summary Timings (ms)

| Backend | Workload & Lifecycle | Iter 1 (ms) | Iter 2 (ms) | Iter 3 (ms) | Min (ms) | Median (ms) | Max (ms) | Exit Codes | Residue |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| **Pure-Simple (`windows-appcontainer+job`)** | `pure_appcontainer_run_v1`: `container_view_create_v1` over `ImmutableStoreV1` + AppContainer run (`probe.exe open <view>/lower/inside.txt`) + `container_view_remove_v1` | 2,329 | 1,407 | 1,755 | **1,407** | **1,755** | **2,329** | `0, 0, 0` | 0 view entries, 0 temp dirs |
| **Native Windows Docker (`windows-docker-process-v1`)** | `WindowsDockerRuntimeProviderV1` (`SIMPLE_DOCKER_HOSTED_LIVE=1`, `--isolation=process`, `nanoserver:ltsc2025`, `cmd /c echo bench-ok`): `prepare_pod -> create -> start -> wait -> destroy` | 11,536 | 8,859 | 9,038 | **8,859** | **9,038** | **11,536** | `0, 0, 0` | `docker ps -a` empty |

### Raw Output Excerpt

```text
Windows container benchmark: Pure-Simple vs Native Windows Docker
  ✓ qualifies Pure-Simple AppContainer runtime and prepares the base store
BENCHMARK pure_appcontainer_v1 samples_ms=[2329, 1407, 1755] min_ms=1407 median_ms=1755 max_ms=2329
  ✓ benchmarks Pure-Simple AppContainer one-shot lifecycle across 3 iterations
BENCHMARK windows_docker_process_v1 samples_ms=[11536, 8859, 9038] min_ms=8859 median_ms=9038 max_ms=11536
  ✓ benchmarks Native Windows Docker process-isolation lifecycle across 3 iterations
  ✓ leaves zero container or temporary directory residue

4 examples, 0 failures
SPEC FILE VERDICT: test/03_system/app/container/feature/windows_container_benchmark_v1_spec.spl outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0
```

- **Median Comparison:** Pure-Simple AppContainer (`1,755 ms`) completed the create-run-destroy container lifecycle **5.15× faster** than Native Windows Docker process isolation (`9,038 ms`) on this host (`9,038 / 1,755 = 5.15`).

## Scope, Methodology, and Platform Caveats

1. **Pure-Simple Backend Selection (`windows-appcontainer+job`):**
   - The Pure-Simple benchmark leg measures the qualified `windows-appcontainer+job` runtime (`pure_appcontainer_qualify_v1` + `pure_appcontainer_run_v1`) executing a staged `KERNEL32`-only `probe.exe` (compiled via `llvm-mingw` `clang.exe`) over an immutable-store `StorageViewV1` with `filesystem_confinement == true` and `readonly_file_backing_reuse == true`.
   - The `windows-job+restricted-token` backend (`pure_container_run_v1` / `sosix_contain_qualify_v1`) hits `0xC0000142` (`STATUS_DLL_INIT_FAILED`) on `user32.dll`-linked binaries (including Simple seed binaries) under the agent host's non-default `WinSta0\exebox-*` desktop and is therefore not used as the Pure-Simple benchmark leg here.
2. **One-Time Setup Excluded from Per-Iteration Timings:**
   - Base store initialization (`immutable_store_v1_init`, base view save `"main"`), `probe.exe` compilation, and `pure_appcontainer_qualify_v1` host qualification run once before the 3 timed `pure_appcontainer_run_v1` iterations, analogous to `nanoserver:ltsc2025` image presence and initial `docker info` pipe probe before the 3 timed Docker lifecycle iterations.
3. **Other Platforms Blocked / NOT_RUN on This Host:**
   - Linux Podman/overlayfs, macOS Seatbelt, FreeBSD jail, and SimpleOS page-sharing benchmarks remain **BLOCKED / NOT_RUN** on this Windows 11 host and require their respective native hosts or QEMU environments.
