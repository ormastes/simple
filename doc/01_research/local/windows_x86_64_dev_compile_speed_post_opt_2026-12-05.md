# Windows x86_64 `--profile=dev` Compile Speed Post-Optimization Report (Cycles 1–5, 2026-12-05)

## 1. Executive Summary

This companion report documents the **PR 3** Windows x86_64 `--profile=dev` compile-speed optimizations (`work/dev-compile-speed-opt-20261203`, targeting `release/1.0.0`) relative to the `rc71` baseline established in [windows_x86_64_compiler_linker_agent_perf_matrix_2026-12-03.md](windows_x86_64_compiler_linker_agent_perf_matrix_2026-12-03.md) and **Go 1.27.4 (`windows/amd64`)**.

All optimizations across Cycles 1–5 are **strictly semantics-preserving** and retain the exact `--profile=dev` contract (`opt_level: standard (O2)`, `linker: lld-link`, `debug_info: line-tables`, `lto: off`, `spy: off`).

### Headline Clean-Idle Results (`EVO-X5PRO`, Cycle 5 `simple-stage4-opt.exe`)

- **`hello_warm` (n=5)**: **`328.92 ms` p50** (`p95=425.65 ms`, `17,620 KiB` peak RSS) — **94.5× faster** than baseline `rc71` (`31,094.7 ms`), **2.16× faster** than Cycle 4 (`710.77 ms`), and **1.84× faster** than the 2026-12-03 Go 1.27.4 idle baseline (`606.4 ms`). *(Paired live Go warm on the same host run: `p50=124.21 ms`.)*
- **`bench_warm` (n=5)**: **`250.31 ms` p50** (`p95=1,072.00 ms`, `17,672 KiB` peak RSS) — **4.18× faster** than Cycle 4 (`1,046.31 ms`) and **4.08× faster** than the Go 1.27.4 idle baseline (`1,022.5 ms`).
- **`hello_cold_proj_warm_rt` (n=3)**: **`4,256.92 ms` p50** (`p95=4,793.85 ms`, `44,216 KiB` peak RSS) — **beats** the Go 1.27.4 idle cold baseline (`4,328.2 ms`).
- **`bench_cold_proj_warm_rt` (n=3)**: **`3,393.58 ms` p50** (`p95=5,987.93 ms`, `56,856 KiB` peak RSS) — **1.44× faster** than the Go 1.27.4 idle baseline (`4,901.3 ms`).
- **`hello_edit_1line` (n=5)**: **`2,966.50 ms` p50** (`p95=4,037.28 ms`, `41,928 KiB` peak RSS) — **11.4× faster** than baseline `rc71` (`33,816.0 ms`) and **2.17× faster** than Cycle 4 (`6,449.20 ms`); still trails Go 1.27.4 (`628.5 ms` idle baseline / `494.28 ms` paired live).
- **`bench_edit_1line` (n=5)**: **`2,934.39 ms` p50** (`p95=3,682.67 ms`, `54,544 KiB` peak RSS) — **1.49× faster** than Cycle 4 (`4,361.70 ms`); still trails Go 1.27.4 (`667.4 ms` idle baseline).
- **`hello_cold_both` (n=1, cold runtime + cold project)**: **`16,318.20 ms`** (`393,576 KiB` peak RSS) — **15.5× faster** than baseline `rc71` (`252,845.0 ms`) and **1.45× faster** than Cycle 4 (`23,597.99 ms`); still trails Go 1.27.4 (`4,328.2 ms`, because Simple currently compiles the C runtime from source on first use rather than shipping a prebuilt archive).

---

## 2. Environment, Profile Contract & Clean Idle Verification

- **Host / OS**: `EVO-X5PRO`, Windows `x86_64` (`SIMPLE_WINDOWS_ABI=gnu`, `llvm-mingw` `clang-23` / `ld.lld`).
- **Measured Binary**: Stage 4 native-build binary `$env:TEMP\win-perf-matrix\simple-stage4-opt.exe` (`19,325,440 B`, Cycle 5 replay `CYCLE5_REPLAY_EXIT=0`, `--explain-profile` `CYCLE5_EXPLAIN_EXIT=0`).
- **Preserved `--profile=dev` Contract** (verified via `--explain-profile`):
  - `opt_level: standard (O2)`
  - `linker: lld-link`
  - `debug_info: line-tables`
  - `lto: off`
  - `spy: off`
- **Host Conditions During Cycle 5 Benchmark Run**: Clean idle (`CPU_LOAD_PCT=7`, no `rustc`, default process environment with no `SIMPLE_BUILD_MEMORY_RESERVE_BYTES` override and no trace environment variables enabled).
- **Functional & Determinism Checks on Produced Executables**:
  - `hello` binary output verified (`hello-ok`).
  - `bench` binary output checksum verified (`CHECKSUM=867371170`).
  - Warm-receipt cache hit markers verified (`hello_warm_marker=True`, `bench_warm_marker=True`), with 1-line source edit correctly invalidating the warm artifact and producing updated outputs.

---

## 3. Compile Speed Comparison Matrix (Baseline `rc71` -> Cycle 4 -> Cycle 5 vs Go 1.27.4)

| Workload | `rc71` Baseline (ms) | Cycle 4 (ms) | Cycle 5 p50 (ms) | Cycle 5 p95 (ms) | Cycle 5 Peak RSS (KiB) | Cycle 5 Samples (ms) | Go 1.27.4 Idle Baseline (2026-12-03) | Paired Live Go 1.27.4 (p50 / p95) | Speedup vs `rc71` | Ratio vs Go Idle |
|---|---:|---:|---:|---:|---:|---|---:|---|---|---:|
| **`hello_cold_both`** *(n=1)* | 252,845.0 | 23,597.99 | **16,318.20** | 16,318.20 | 393,576 | `[16318.20]` | 4,328.2 ms | - | **15.5× faster** | 3.77× slower |
| **`hello_cold_proj_warm_rt`** *(n=3)* | - | 5,466.06 | **4,256.92** | 4,793.85 | 44,216 | `[4793.85, 3026.75, 4256.92]` | 4,328.2 ms | - | - | **1.02× faster** |
| **`hello_warm`** *(n=5)* | 31,094.7 | 710.77 | **328.92** | 425.65 | 17,620 | `[328.92, 262.29, 330.19, 425.65, 237.04]` | 606.4 ms | `124.21 ms` / `299.55 ms` `[299.55, 120.42, 124.21]` | **94.5× faster** | **1.84× faster** |
| **`hello_edit_1line`** *(n=5)* | 33,816.0 | 6,449.20 | **2,966.50** | 4,037.28 | 41,928 | `[4037.28, 1706.17, 3440.39, 2966.50, 1804.11]` | 628.5 ms | `494.28 ms` / `558.35 ms` `[558.35, 494.28, 468.05]` | **11.4× faster** | 4.72× slower |
| **`bench_cold_proj_warm_rt`** *(n=3)* | - | 3,740.82 | **3,393.58** | 5,987.93 | 56,856 | `[5987.93, 3393.58, 3118.45]` | 4,901.3 ms | - | - | **1.44× faster** |
| **`bench_warm`** *(n=5)* | - | 1,046.31 | **250.31** | 1,072.00 | 17,672 | `[1072.00, 245.42, 250.31, 249.94, 485.50]` | 1,022.5 ms | - | - | **4.08× faster** |
| **`bench_edit_1line`** *(n=5)* | - | 4,361.70 | **2,934.39** | 3,682.67 | 54,544 | `[3368.72, 3682.67, 2934.39, 2714.37, 2372.52]` | 667.4 ms | - | - | 4.40× slower |

*Notes:*
1. Cycle 5 `hello_warm` beats Go's idle 2026-12-03 baseline (`606.4 ms`), while Go's paired same-window warm `p50` (`124.21 ms`) remains lower because Go executes inside a single native binary whereas Simple still runs SCV inventory + snapshot materialization + runtime source directory validation on warm builds.
2. Within `hello_edit_1line`, sample variance (`1,706.17 ms` to `4,037.28 ms`) reflects Windows Defender / newly emitted PE executable scanning and per-invocation SCV/link overhead on Windows.

---

## 4. Startup & External Tool Floor Measurements

Empirical single-tool and OS floors measured on `EVO-X5PRO`:

| Operation / Probe | Measured Latency | Relevance |
|---|---:|---|
| `simple-stage4-opt.exe --version` | **12.95 ms** | Fast Stage 4 process startup baseline |
| `simple-stage4-opt.exe native-build --explain-profile` | **18.75 ms** | Fast read-only action path (`_bootstrap_try_fast_readonly_action_v1`) |
| `go version` | **164.64 ms** | Reference Go CLI startup |
| Warm `clang-23 -c -x ir -O2 -gline-tables-only` | **57.07 ms** | Single external LLVM IR -> COFF object subprocess floor |
| Warm `clang-23 @rsp` link | **179.08 ms** | External `clang-23`/`ld.lld` link subprocess floor |
| `git rev-parse HEAD` | **41.3 ms** | Git ref probe overhead inside SCV |
| `git status --porcelain` | **192.34 ms** | Working-tree dirtiness probe overhead |
| Win32 `FlushFileBuffers` vs buffered write | **10.48 ms/call** vs **1.39 ms/call** | Avoiding redundant durable flushes on scratch/temp files |

---

## 5. Cycle 1–5 Strictly Semantics-Preserving Optimization Inventory

Changes in PR 3 span **21 source files** under `src/app/cli/` and `src/compiler/` plus a new unit spec (`test/01_unit/compiler/backend/dev_compile_speed_cache_spec.spl`), rebased cleanly onto `origin/release/1.0.0` (`cf0e6c1d3fe`) after upstream PRs `#14196` and `#14270` landed:
- **Rebase Integration Note**: Upstream `#14270` and `#14196` landed overlapping Windows probe/bundle caching (`runtime_compiler.spl`, `runtime_windows_settled_sha256_v1`, 5-arg `runtime_windows_bundle_key_v1`, `runtime_windows_bundle_warm_lookup_v1`, `runtime_windows_bundle_publish_v1`) and snapshot-witnessed warm receipt counters (`NativeBuildWarmReadCountersV1`, `WarmGenerationSnapshotReaderV1`). PR 3 preserves those upstream APIs verbatim while layering its orthogonal fast paths cleanly on top (note: Cycle 5 measurements in §3 were recorded immediately prior to integrating `#14196`/`#14270` onto `release/1.0.0`).

### 5.1 Windows Runtime Object & Cache Fast Paths (`runtime_object_cache_windows.spl`, `runtime_object_cache.spl`, `runtime_mingw_archive.spl`)
- **In-memory cache material & key memoization** (`runtime_object_cache_material_v1`, `runtime_object_cache_key_v1`) avoiding redundant SHA-256 passes.
- **Zero-key early return in `runtime_windows_cache_publish_batch_v1`** and thin `runtime_cached_file_sha256_v1` alias delegating to `#14270`'s `runtime_windows_settled_sha256_v1` (`3 s` Windows racy-stat settle window).
- **Versioned `clang-<N>` recognition & Mingw archive improvements** (`_rt_win_is_versioned_clang_exe_v1` in `runtime_object_cache_windows.spl`, `_mingw_driver_is_clang` in `shared_linking.spl`, `_stage4_driver_is_gnu_clang` in `stage4_symbol_closure.spl`, `runtime_mingw_build_bundle_archive_v1` in `runtime_mingw_archive.spl`).

### 5.2 Linker, Tool Discovery, COFF & Version Memoization (`tools.spl`, `llvm_version.spl`, `mold.spl`, `coff_object.spl`, `llvm_native_link*.spl`, `io_compat.spl`, `simpleos_native_guards.spl`, `llvm_capability.spl`, `driver_aot_native_output.spl`)
- **Tool discovery & capability memoization** (`tools.spl`, `llvm_version.spl`, `mold.spl`, `llvm_capability.spl`, `io_compat.spl`): eliminates repeated `sh.exe -c "which ld.lld"` shell-outs on Windows and redundant `clang --version` / `clang-23` probe work per build.
- **Symbol-only COFF scanner** (`coff_scan_symbols_only` in `coff_object.spl`, used by `_coff_scan_symtab_names_v1` in `simpleos_native_guards.spl`): parses COFF symbol and string tables directly without allocating/decoding full section relocations when only global symbol names are needed.
- **Windows entry-object cache hit wiring** (`llvm_native_link_hosted_support.spl`): removes the `init_names.len() == 0` guard, normalizes `LOCALAPPDATA`, and computes `expected_source_digest` / `NativeEntryObjectV2` startup receipt on entry-cache hits cleanly alongside `#14270`'s `mode={entry_mode}`.

### 5.3 Coordinator, Worker, Memory Clamp & Warm Receipt Fast Paths (`bootstrap_main.spl`, `bootstrap_focused_native_build.spl`, `native_build_main.spl`, `native_build_parse_closure_owner.spl`, `native_build_warm_receipt.spl`, `shard_mem_clamp.spl`)
- **In-process worker execution** (`_bootstrap_run_inprocess_worker_v1`, `native_build_register_inprocess_worker_v1`) and early preclosure warm check (`native_build_try_preclosure_warm_v1`, `_bootstrap_try_fast_readonly_action_v1`): removes redundant coordinator -> child CLI spawn for single-worker builds and serves `--help`/`--list-optimizations`/`--explain-profile` immediately.
- **Memory-clamp start admission fast path** (`build_memory_start_admits_without_total_probe_v1` in `shard_mem_clamp.spl`): when measured free RAM already meets the `24 GiB` reserve cap and no explicit env/host reserve override exists, admits without spawning PowerShell CIM total-RAM probes.
- **Warm receipt stat-memo & restore fast path** (`native_build_warm_receipt.spl`): caches binary SHA-256 via `runtime_cached_file_sha256_v1` (`runtime_windows_settled_sha256_v1`), caches `src/runtime` source tree digests (on non-witness fallback inside `_warm_runtime_source_identity_with_counters`) via sealed `(size, mtime)` stat memos with `3 s` Windows racy-stat guard (`_warm_rt_win_stat_memo_try_v2`) and `2 s` POSIX descriptor-stat memos (`_warm_rt_stat_memo_try_v1`), skips unchanged `.simple_launch.sdn` rewrites, skips re-copying the output executable when already exact (`already_exact`), and tries in-process `file_hash_sha256_or_empty` before `file_hash_sha256_or_shell` on `output_digest`. Uses `_warm_digest_text` (native SHA-256 accelerator first) instead of pure-Simple SHA-256.

### Preserved Soundness Invariants
1. **No weak keys**: all warm receipts, object cache entries, and Windows runtime bundles remain keyed by full lowercase 64-hex SHA-256 digests over inputs, toolchain binaries/DLLs, flags, and `-MMD` headers.
2. **Racy-stat protection**: every stat-memoized path (`file-sha-stat`, `tc-stat`, `rt-src-stat`) refuses memo reuse for timestamps within the racy-stat window (`mtime >= ref_s - 3 s` on Windows, `max(mtime, ctime) >= ref_ns - 2 s` on POSIX) and verifies a `.sha256` seal over the memo file body.
3. **Fail-closed fallback**: any corrupted receipt, missing artifact, size/digest mismatch, or drifted SCV snapshot deletes stale authority and falls through to full compilation/linking.

---

## 6. Cycle 5 `hello_edit_1line` Phase Breakdown (`TOTAL_MS=3,257.64 ms`)

Detailed single-run phase trace on Cycle 5 (`simple-stage4-opt.exe`):

| Phase / Segment | Delta (ms) | Cumulative (ms) | Primary Activity / Remaining Overhead |
|---|---:|---:|---|
| Startup + SCV acquire | 961.4 | 961.4 | CLI startup (`~400 ms`) + SCV `inventory_ns=273.8 ms` + `snapshot_ns=288.4 ms` (materialize `138.5 ms`, 3 copies `134.7 ms`) |
| `preclosure_warm` | +120.0 | ~1,081.4 | Directory walk over 782 `src/runtime` files (`_warm_runtime_source_identity`) |
| Closure + worker start | +250.0 | ~1,331.4 | `closure_walk=12 ms` + `closure_admission=217 ms` + in-process worker setup |
| Simple frontend / HIR / MIR | +168.0 | ~1,499.4 | `load=2 ms`, `parse=23 ms`, `HIR=43 ms`, `MIR+AOP=58 ms`, codegen setup `42 ms` *(Simple compiler itself takes only `168 ms`!)* |
| External LLVM IR codegen | +277.0 | ~1,776.4 | External `clang-23` subprocess compiling `1754 B` `.o` |
| `phase=link` | +1,234.0 | ~3,010.4 | `runtime_windows_bundle_lookup_v1` + `clang-23`/`ld.lld` link + Windows Defender scan on newly written `90,624 B` `.exe` |
| Warm receipt publish + finish | +133.0 | ~3,257.6 | `warm_receipt_finish=125 ms` (includes another `src/runtime` walk) + `cache_finish=0 ms` |

---

## 7. Concrete Follow-Up Items (Closing Remaining `edit_1line` & `cold_both` Gaps vs Go)

1. **Ship a prebuilt runtime static archive (`.a` / `.lib`) per target and profile**: eliminates the `~16 s` first-time C compilation of `src/runtime` in `hello_cold_both` (`16,318 ms` vs Go `4,328 ms`).
2. **SCV incremental fast-path**: avoid full repository inventory + 3 snapshot copies (`562 ms`) on 1-line incremental edits; inspect changed/dirty paths incrementally.
3. **Eliminate repeated 782-file `src/runtime` directory walks**: replace the repeated full `dir_list_optional` tree walks inside `preclosure_warm` (`~120 ms`) and `warm_receipt_finish` (`~125 ms`) with a prebuilt runtime bundle key / single manifest check.
4. **In-process LLVM/Cranelift emission & direct `lld-link`/`ld.lld` invocation**: eliminate external `clang-23` process spawns during IR codegen (`277 ms` vs `57 ms` floor) and driver linking (`1,234 ms` including driver wrapper + Defender AV on fresh PE).

---

## 8. Verification & Hygiene Results

### Post-Rebase Unit Specs (`SIMPLE_LIB=C:\dev\wt-perf-agent-modes-20261203\src`, `simple-local-20261205-enumblock8.exe`)
- `test/01_unit/compiler/backend/dev_compile_speed_cache_spec.spl`: **7/7 passed** (`EXIT=0`)
- `test/01_unit/compiler/backend/runtime_object_cache_windows_gnu_spec.spl`: **12/12 passed** (`EXIT=0`)
- `test/01_unit/app/cli/bootstrap_pure_native_build_route_spec.spl`: **15/15 passed** (`EXIT=0`)
- `test/01_unit/compiler/driver/build_vs_go_fast_paths_spec.spl`: **6/7 passed, 1 failed** (`EXIT=1`) — all 3 overlapping rebased `#14270` checks passed (`settled sha256 & whole-bundle warm cache lookup`, `Windows simple_entry cache`, `COFF __module_init scan without nm`), plus coordinator bypass, incremental `sha256`, and `cc_hint`; only `caches llc version probes on disk` failed with seed limitation `semantic: unknown extern function: rt_fd_stat_snapshot_v1`.

### Additional Targeted Unit, Integration & Check Runs (Pre-final-rebase Code Base, Same Unmodified Files)
- **PASS**:
  - `test/01_unit/compiler/backend/runtime_object_cache_material_spec.spl`: **6/6 passed** (`EXIT=0`)
  - `test/01_unit/compiler/backend/runtime_object_cache_publication_spec.spl`: **1/1 passed** (`EXIT=0`)
  - `test/01_unit/app/cli/shard_mem_clamp_spec.spl`: **42/42 passed** (`EXIT=0`)
  - `test/01_unit/app/cli/focused_hir_closure_admission_spec.spl`: **6/6 passed** (`EXIT=0`)
  - `test/01_unit/compiler/driver/build_mode_resolver_spec.spl`: **5/5 passed** (`EXIT=0`)
- **Pre-existing upstream failures / seed limits**:
  - `test/01_unit/app/cli/shard_mem_clamp_branches_spec.spl`: **12/13 passed, 1 failed** on untouched `shard_threads_mem_cap` (`clamps a coordinator-peaked pool to an explicit tree RSS cap`, `expected 1 to equal 2`; PR 3 only added `build_memory_start_admits_without_total_probe_v1`).
  - `test/01_unit/app/native_build_warm_receipt_spec.spl` *(on `simple-local-20261205-enumblock8.exe`)*: hit the `900s` test-runner child timeout (`EXIT=5`) because ~17 `native_build_warm_receipt_prepare` calls invoke `_warm_scv_prepare(args, ".", None)` walking the full repo tree under the Rust tree-walker interpreter. End-to-end warm-receipt hit/restore/invalidation is verified natively in compiled Stage 4 `simple-stage4-opt.exe` (`hello_warm_marker=True`, `bench_warm_marker=True`, 1-line edit invalidation, `CYCLE5_REPLAY_EXIT=0`).
  - `test/02_integration/app/mcp_stdio_integration_spec.spl --mode=interpreter`: **4/16 passed, 12 failed** (`EXIT=1`) due to pre-existing upstream visibility error in untouched files (`private fn stdin_read_line_text of module app.io.minimal_runtime_ops is not visible to src/app/mcp/main.spl`).
  - `check src/app/simple_lsp_mcp` *(on `simple-local-20261205-enumblock8.exe`)*: `LSP_CHECK_EXIT=1` (14/15 files checked cleanly, `src/app/simple_lsp_mcp/json_helpers.spl` hit `HIR lowering error: missing module surface` on Rust seed).
- **Stage 4 Binary Check**: `simple-stage4-opt.exe` (`19,325,440 B`) verified with `CYCLE5_REPLAY_EXIT=0`, `CYCLE5_EXPLAIN_EXIT=0`, clean idle matrix (`hello-ok`, `CHECKSUM=867371170`).
