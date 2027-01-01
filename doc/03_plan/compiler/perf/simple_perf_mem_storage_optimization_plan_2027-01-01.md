# Simple Performance, Memory & Storage Optimization Plan

**Date:** 2027-01-01 (KST)
**Target Branch:** `release/1.0.0` (base `83564fb37e`)
**Build Mode Constraint:** Strictly `src -> obj` (`--build-mode=file`, `SIMPLE_FILE_WORKERS=1`) everywhere with serialized low-thread linking (`SIMPLE_LINK_THREADS=1`, `SIMPLE_RELEASE_LINK_JOBS=1`, `SIMPLE_RELEASE_LINK_THREADS=1`). Phased HIR/MIR/OBJ stays permanently disabled.

---

## 1. Measured Baselines (2026-12-30 to 2027-01-01)

### 1.1 Cross-Language & CLI Build Latency (`doc/09_report/simple_vs_bun_go_rust_perf_wave2_2026-12-30.md`)

| Workload | Simple Current | Peer Target | Primary Measured Overhead |
|---|---:|---:|---|
| AOT `hello` startup (warm p50) | **2.4 ms** (`1.3 MiB`) | Go `2.5 ms` / Rust `2.0 ms` | At parity |
| AOT `fib(28) + 500k` | **4.3 ms** (`1.4 MiB`) | Go `6.4 ms` / Rust `3.8 ms` | At parity |
| Interp `fib(28) + ack(3,6) + 500k` | `692 ms` (`1.32 MiB`, Wave-2 bytecode VM) | Bun `24.0 ms` (`27.7 MiB`) | `rt_array_get`/`rt_array_set` dispatch vs JIT / unboxed kernel |
| Warm 1-file `simple compile` | `134.4 ms` (`core 47.5 ms`) | Go `52.4 ms` | `~51 ms` external `nm` on Mach-O/COFF; `clang --version` (`~36 ms`) |
| Warm 1-file `simple native-build` | `343.6 ms` | Go `52.4 ms` (`22.6 MiB`) | Duplicate `clang`+`nm` in `emit_both_smf_half_v1` (`~140 ms`); 747-file runtime hash (`68–343 ms`, `14.35 MiB` incl. `4 MiB` `miniaudio.h`); `clang --version` x3 (`~125 ms`) |
| Stage 4a `core-host-slim` (`--jobs=1`) | `~2h11m` for `958 .o` on M5 Max | `< 45 min` at 4–6 workers | Forced `--jobs=1` because heavy `batch=12` file-workers spike to `12.9 GiB` RSS |

### 1.2 Memory Footprint (Measured Live on 48 GiB Mac Studio, 24 GiB M4 Mac, 7.0 GiB `macos-15`)

- Normal `file-worker` unit batches (`batch=12`): **`2.6–3.3 GiB` RSS**.
- Heavy HIR/MIR `file-worker` batches (`batch=12`): peak **`12.9 GiB` RSS** (limiting safe concurrency on 48 GiB hosts and forcing `batch=4` / `5.0 GiB` cap on 7.0 GiB `macos-15` runners).
- macOS `RSS-CAP` blind spot: `ps -o rss` omits compressed memory (`vm_stat` `Pages occupied by compressor`) and swap (`vm.swapusage`). Unthrottled 4-session overlap reached `38.6 GiB` compressed RAM before watchdog panic.
- SCV `compile_source_inventory_resource_profile_spec.spl` (`todo320`): parallel `llc` workers exceed `1,000,000,000` B RSS without `SIMPLE_NATIVE_BUILD_THREADS=1`.

### 1.3 Storage Footprint (Measured Live on `$Q/p4-v102-clean/p4-from-p3b/cli-debug/cache`)

| Artifact / Directory | Measured Size | Root Cause |
|---|---:|---|
| `cli-debug/cache/hir/` | **`1.4 GiB`** | Uncompressed `.parser-v5.hir` blobs + retained `queue-*`/`mir-queue-*` work dirs |
| `cli-debug/cache/s<hash>/` (2 session dirs) | **`589 MiB`** (`325M` + `264M`) | Superseded session object directories retained alongside active session; no cross-target CAS/hardlink sharing |
| `cli-debug/cache/frontend/` | **`283 MiB`** | Uncompressed frontend AST / `.pwarn` blobs (`1,244` files) |
| Stage 2 / Stage 4 `simple` binary | **`221 MiB`** | Full unstripped compiler tables + duplicated runtime/tool binaries across RC, tools, and SDK |
| Unbounded temp/bootstrap dirs | **`> 50 GiB`** | No automatic retention cap / disk-watermark GC across bootstrap and CI worktrees |

---

## 2. Three-Pillar Optimization Roadmap

### Pillar A — Performance (Compile Speed, Throughput & Runtime Execution)

| ID | Target | Implementation | Expected Gain | Verification |
|---|---|---|---|---|
| **P1** | In-memory Mach-O & COFF symbol extraction (`src/compiler/70.backend/backend/llvm_backend_tools.spl`) | Extend Wave-2 ELF64 `_extract_symbols_elf_bytes_v1` with pure-Simple Mach-O 64-bit (`LC_SYMTAB`) and COFF symbol-table readers, falling back fail-closed to `nm` on fat/unsupported binaries or strict mode. | Eliminates `~51 ms` external `nm` fork per `.o` (`~50–60s` saved per 1,000-module bootstrap on macOS/Windows). | Symbol-for-symbol parity spec vs `nm` on real Mach-O & COFF `.o` files. |
| **P2** | Zero-duplicate `emit_both_smf_half_v1` + process-cached tool probes (`src/compiler/80.driver/`, `src/compiler/70.backend/`) | Reuse already-emitted `.o` bytes in `emit_both_smf_half_v1` instead of invoking `clang` + `nm` a second time; memoize `clang --version`, `SDKROOT`, and linker probe results once per process. | Cuts warm 1-file `native-build` from `343.6 ms` toward `< 80 ms` (approaching Go `52.4 ms`). | `strace`/`dtruss` execve count drop (`70 -> <= 12`) + warm `native-build` p50 benchmark. |
| **P3** | Safe multi-worker `file -> obj` scaling (after M1) | Once M1 caps per-worker peak RSS at `<= 2.5 GiB`, allow 4–6 parallel `file-worker` processes on 48 GiB hosts (keeping 1 serialized linker via `SIMPLE_RELEASE_LINK_{JOBS,THREADS}=1`). | Cuts Phase 4a+4b wall time from `~4h` to `~35–45 min`. | Live Phase 4a/4b timing + peak whole-tree RSS + `vm_stat` compressor ledger. |
| **P4** | Close `self_compiled_compiler_slower_than_stage2_2026-12-26` & widen bytecode VM | Profile Stage-4 vs Stage-2 compile loops (LLVM `-O2` / inline thresholds / allocation sites); extend `_fast_int_fn_exec_v1` to unboxed float/array loops and non-leaf calls or wire live JIT lane. | Restores Stage-4 >= Stage-2 compile speed and closes `~17x` interpreter gap to Bun on compute loops. | V3 4-cell perf matrix + `compiler_zero_fork_and_interp_fast_fn_perf_spec.spl`. |
| **P5** | Zero-repeat bootstrap & cross-target `.o` cache reuse | Share P4b release `.o` cache with Stage-5 tools, `#1330` Full-CLI (`--composition default`), and SDK delta builds (`libbackend_c`, `spm`, `simple_doc_coverage`). | Eliminates 80–90% redundant module recompilation across release packaging (~10–15h saved). | Cache hit rate (`>= 80%`) logged on Full-CLI & SDK builds. |

### Pillar B — Memory (Peak Worker RSS, Compressor Safety & Zero-Leak Runtime)

| ID | Target | Implementation | Expected Gain | Verification |
|---|---|---|---|---|
| **M1** | Per-module arena release inside `file-worker` batches (`src/app/cli/native_build_worker.spl`, `src/compiler/80.driver/`) | Explicitly release each module's HIR AST, MIR CFG, and LLVM IR text buffer right after writing its `.o` + capsule receipt (before compiling module `k+1` in the batch). | Drops heavy `file-worker` batch peak RSS from **`12.9 GiB` -> `<= 2.5 GiB`** (`~5x` reduction), enabling safe builds on 7.0 GiB `macos-15` and 24 GiB Macs. | Peak RSS telemetry on `batch=12` Phase 4 build + `todo320` SCV `< 1 GB` gate. |
| **M2** | Darwin compressor- and swap-aware admission guard (`scripts/resource/`, `scripts/ci/macos-arm64-ci.shs`, `src/app/cli/native_build_main.spl`) | Read macOS `vm_stat` (`Pages occupied by compressor * page_size`) and `sysctl vm.swapusage` alongside `ps -o rss`; throttle worker spawn when compressor `> 35%` RAM or free RAM `< 25%`. | Prevents multi-session watchdog panics (09:58 KST failure mode) on macOS hosts. | Unit/selftest with synthetic compressor/swap fixtures + live Mac Studio soak. |
| **M3** | Profile-scoped runtime hashing (`src/compiler/80.driver/build/runtime_object_cache_posix.spl`) | Hash only the C/H files listed in the active `--runtime-bundle` manifest (e.g. `core-c-bootstrap` excludes `4 MiB` `miniaudio.h`, `stb_image.h`, `stb_truetype.h`, GPU/audio sources). | Cuts runtime-hash I/O & memory from `747` files / `14.35 MiB` (`68–343 ms`) to `< 80` files / `< 1.5 MiB` (`< 10 ms`). | Exact hash parity check + `native-build` cold/warm timing + unit spec. |
| **M4** | Remaining P2 copy/ownership fixes (`release/1.0.0`) | Fix `list_param_write_without_mut_lost_under_run_2026-12-29` and `before_advice_runs_before_struct_param_copy_2026-12-31`; verify flat RSS across repeated loop/call workloads. | Zero silent copy regressions and flat RSS on large containers. | Dedicated repro + prevention SSpecs with RSS assertions. |

### Pillar C — Storage (Cache Size, Binary Size & Automatic GC)

| ID | Target | Implementation | Expected Gain | Verification |
|---|---|---|---|---|
| **S1** | Auto-prune superseded session `s<hash>/` & completed `queue-*` dirs + zstd-compress `.hir` & `frontend` cache blobs | Remove completed `queue-*`/`mir-queue-*`/`.tmp*`/`.peak_kib` at end of every `native-build`; prune superseded `s<hash>/` session dirs in the same cache root; optionally zstd-compress `.parser-v5.hir` and frontend blobs on write/read. | Cuts single build cache from **`2.3 GiB` -> `<= 500 MiB`** (`~4.5x` reduction), fitting comfortably inside 14 GB hosted SSDs and GitHub Actions 10 GB cache limit. | Measured `du -sh` before/after on real Phase 4 cache + cache-restore roundtrip test. |
| **S2** | Hardlink / CAS deduplication across build targets & 4-generation retention (`main_1/2`, `release_1/2`) | Deduplicate identical immutable `.o` and runtime archive blobs across P4b / tools / Full-CLI via content-addressed store; enforce 4-generation retention + `< 15 GiB` disk watermark GC (`simple cache gc`). | Eliminates multi-GiB duplicate `.o` copies and prevents `ENOSPC` on dev Macs and CI runners. | `simple cache gc` selftest + disk usage audit before/after full RC+SDK pipeline. |
| **S3** | Binary & SDK archive size reduction | Enable `-Wl,-dead_strip` (Darwin) / `--gc-sections --icf=safe` (LLD/ELF) + split DWARF (`.dSYM` / `.dwp`) for debug artifacts; reuse Phase 7 binaries directly across RC, tools RC, and SDK SPK/PKG (zero duplicate tool copies). | Target `>= 25–40%` reduction on `221 MiB` release `simple` binary and smaller downloadable `.spk`/`.pkg` archives. | `ls -lh` + `otool -l` / `readelf -S` size ledger + full V1–V5 + 6-gate SDK qualification. |

---

## 3. Execution Waves & Ordering (Zero Redundant Bootstrap Rebuilds)

1. **Wave Opt-1 (Low-RAM, Zero Bootstrap Rebuild — Can Run in Parallel Now):**
   - **M3** (profile-scoped runtime hashing in `runtime_object_cache_posix.spl`)
   - **M2** (Darwin compressor + swap telemetry in `scripts/ci/macos-arm64-ci.shs` capacity-guard & resource guards)
   - **S1a** (automatic cleanup of completed `queue-*`/`mir-queue-*`/`.tmp*`/`.peak_kib` and superseded session `s<hash>/` dirs)
   - **P1** (in-memory Mach-O 64-bit `LC_SYMTAB` symbol extraction in `llvm_backend_tools.spl` with fail-closed `nm` fallback)
2. **Wave Opt-2 (Core Compiler Memory & Latency — Land Before Next Full Bootstrap):**
   - **M1** (per-module HIR/MIR/LLVM-IR release inside `file-worker` batches -> `<= 2.5 GiB` peak RSS)
   - **P2** (eliminate duplicate `clang`+`nm` in `emit_both_smf_half_v1` + process-cached tool probes)
   - **S1b + S2** (zstd `.hir`/frontend cache blobs + CAS `.o` dedupe + `simple cache gc` 4-generation retention)
3. **Wave Opt-3 (Throughput Scaling, Binary Size & Runtime Parity — Verified on Next Scheduled Stage 4/7):**
   - **P3** (4–6 parallel `file-worker` scaling benchmarked on Mac Studio under M1+M2 guards)
   - **S3** (`-Wl,-dead_strip` / `--gc-sections --icf=safe` + split `.dSYM`/`.dwp` size audit)
   - **P4 + M4** (close `self_compiled_compiler_slower_than_stage2_2026-12-26` + remaining P2 copy/ownership bugs + bytecode/JIT parity)

---

## 4. Quantitative Success Targets

| Metric | Current Baseline | Wave Opt-1..3 Target |
|---|---:|---:|
| Warm 1-file `simple native-build` | `343.6 ms` (`70` execve) | **`< 80 ms`** (`<= 12` execve) |
| Heavy `file-worker` (`batch=12`) peak RSS | `12.9 GiB` | **`<= 2.5 GiB`** |
| Single Phase 4 build cache on disk | `2.3 GiB` | **`<= 500 MiB`** |
| `simple` release binary size (`darwin-arm64`) | `221 MiB` | **`<= 150 MiB`** |
| Phase 4a+4b slim wall time on Mac Studio | `~4h` (`--jobs=1`) | **`<= 45 min`** (`4–6` workers, `1` linker) |
| Darwin multi-session compressor panic risk | Unmonitored (`ps -o rss` only) | **0** (compressor + swap guard active) |
