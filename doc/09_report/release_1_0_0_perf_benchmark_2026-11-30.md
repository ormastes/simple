# Release 1.0.0 Full-Stack Performance Benchmark Report (2026-11-30)

**Branch / PR:** `work/perf-release-1.0.0-carbon-20261130` (PR #13021 -> `release/1.0.0`)  
**Host Environment:** Linux `aarch64` (interim seed `/home/yoon/.cache/simple-interim-seed/f43f68c218e/simple`, `Simple Language v1.0.0-rc.1`; Stage 2 snapshot `2026-11-06` where noted)  
**Comparison Toolchains Present on Host:** `gcc`/`clang`, `rustc`, `node` v22, `python3` 3.12.3, OpenJDK 8 JRE (`java`, default mixed mode, no CDS archive — the harness passes no `-Xint`; corrected 2026-12-03)  
**Unavailable Host Toolchains (reported honestly):** `bun`, `go`, `luajit`, `javac` (`Hello.class` built via `gen_java_class.py`), physical RDMA HCA (`devs=0`, `libibverbs.so.1` & `librdmacm.so.1` present via `dlopen`)

---

## 1. Executive Summary Across All 8 Categories (Speed, RSS, Startup, Storage)

| # | Category | Key Optimizations Implemented | Measured Result (Before -> After) | Honest Comparison vs Best Peers |
|---|---|---|---|---|
| 1 | **Compiler startup** | Deferred 13-backend registration on `--version`/`--help`/fast-paths (`main_and_help.spl`), 1-pass `parse_global_flags` (`args_and_os_commands.spl`), cached `simple.sdn` parse (`cli_helpers.spl`/`handler_commands.spl`), restored `test/05_perf/startup/budgets.sdn` keys | Help/startup CLI keys measured on seed: `--help` 11-18 ms, `run-hello-cold` 15-21 ms, `compile-hello` 16-21 ms (within `budgets.sdn` 400-600 ms shared-box budgets) | Matches/beats heavyweight compiler CLI dispatch on fast flags (`--version`/`--help`); still bounded by seed binary load RSS (~33 MiB interpreted vs C/Rust static ELF) |
| 2 | **Interpreter / Loader startup & `mmap`** | Fixed `MappedSmf.read_section` offset parsing (`smf_cache.spl`), slice copy (`smf_segment_load.spl`), wired `MappedSmf` + `SegmentMapper` into `ModuleLoader`/`LazyModuleLoader`, bulk `memcpy` in `rt_file_view_map_copy_v1` (`runtime_file_view.c`), eliminated duplicate HIR ownership pass & empty AOP/manifest overhead | Seed SMF loader `hello`: **29.768 ms** (`15,852 KiB` RSS) -> **14.269 ms** (`27,016 KiB` cross-suite `smf_mmap_vs_java8_jre` P50, `2.417 ms` native); `runtime_file_view.c` bulk copy improved per-byte loop (Lane B: `14.566 ms -> 0.384 ms`, `37.92x`) | Faster than Node v22 (`26.433 ms`), Python 3 (`20.221 ms`), and Java 8 JRE (`58.313 ms`; load-robust re-measurement and the corrected loader attribution for this figure are in § 2a); C/Rust tiny static ELFs (`2.344 ms` / `2.844 ms`) and `QuickJS`/`LuaJIT` remain smaller/faster |
| 3 | **Compile speed & Pure-Simple linker** | `libsimple_rt.a` archive & skip 74K-line C rescan (`runtime_compiler.spl`), cached `simple_entry.o` (`llvm_native_link_hosted_support.spl`), memoized compiler/linker/CRT discovery (`mold.spl`, `crt_discovery.spl`), in-process `SHT_SYMTAB` parser replacing `nm` forks (`simpleos_native_guards.spl`/`llvm_native_link.spl`), streaming `file_hash_sha256_or_empty` + `SIMPLE_LINK_RECEIPT` opt-in (`native_link_receipt_v1.spl`), in-place `[u8]` reloc patching & O(N) `gnu.hash` + cached `libc.so.6` in pure-Simple `internal:elf` (`elf_static_link.spl`, `synthetic_sections.spl`) | Verified on combined tree (`lane_a_perf_bench_spec.spl`): `compile_runtime_objects` **7,187 ms -> 41 ms** (**175.3x**); `entry_point_c` **38 ms -> 1 ms** (**38x**); `internal_elf_hello` **1,111 ms -> 112 ms** (**9.9x**); `link_receipt` default **7,238 ms -> shadow_warm 227 ms** (**31.9x**); `internal:elf` changed from Wave 0 `rc=1` failure to passing | Warm link cache & archive paths eliminate multi-second C rebuilds (`~7.2s -> 41ms`); cold Stage 2 whole-driver `phase=link` (`20.6s`) vs `clang -O2` (`32.81 ms`) / `rustc` (`58.09 ms`) is still constrained by Stage 2 (`2026-11-06`) age until Stage 2->3 self-bootstrap parser blockers are resolved separately |
| 4 | **Compiled code speed** | Fixed out-of-repo `--backend=llvm` `__simple_main` entry (`_MirToLlvm/{class_def,core_codegen}.spl`, `driver_phase_gates.spl`, `module_path_naming.spl`), fixed `run_parallel` `<< 3` untagged fn ptr bug (`runtime_thread.c`), Cranelift intra-block scalar SSA promotion (`cranelift_codegen_adapter.spl`), `__libc_single_threaded` lock-free fast path (`runtime_native.c`), genuine `mmap` in `rt_file_mmap_read_bytes`, in-place `algorithm_utils.spl` sorts, O(1) `StringBuilder.len()`, byte-indexed `json/{tokenizer,serializer}.spl`. **2026-12-03 struct-leak fixes (§ 5.2):** seed native recursive/two-level inner frees + named literal-bound struct local release (`#14093`, `b333cc4bbbc`); pure-Simple `50.mir` twin call-arg temp (`#13974`, `e9ace008245`), lent entry copy + inner frees, heap-`Err` `Result<Struct, E>` release, and inline-literal pin (`#14060`, `54000c20c12`, MIR-level only) | Polyglot native highlights (`after_cross_suite.txt`): `dijkstra_graph` **2.594 ms** Simple vs **2.874 ms** Rust (**faster than Rust**); `smf_mmap_vs_java8_jre` **2.417 ms** vs **2.844 ms** Rust; `word_freq_hash` **4.988 ms** vs `30.493 ms` Node & `31.166 ms` Python; `sort_int64` **8.778 ms** vs `28.869 ms` Node & `18.034 ms` Python; `async_file_io` **3.137 ms** vs `35.676 ms` Node & `20.655 ms` Python; **0 failures across all 17 workloads**. **2026-12-03 `#14093` (2M-iter `native-build` probes, `LD_PRELOAD` shim):** `make_top` `2,000,008 -> 8` live blocks (`145 -> 1.1 MB`, `0.87 -> 0.54 s`); `val p = Memo(..)` `4,000,010 -> 10` (`289 -> 1.1 MB`, `0.93 -> 0.32 s`); `val p = Top(..)` `6,000,008 -> 8` (`577 -> 1.1 MB`, `1.31 -> 0.45 s`); all 34 `bench.spl` binaries byte-identical | Competitive with or faster than Node/Python on graph, hashing, sorting, and async I/O; beats Rust on `dijkstra_graph` and minimal binary startup (`2.417 ms`). Still behind C/Rust/V8 on tight float/allocation kernels (`nbody` `3081.8 ms`, `binary_trees` `1447.2 ms`, `matmul` `274.5 ms`) due to boxed runtime collection/numeric representation; pure-Simple twin has not yet ported `#14093` (AOT-LLVM only, § 6) |
| 5 | **JIT speed** | Dual-31-bit structural rolling hash in `_jit_module_cache_key` (`jit_interpreter.spl`), `CallTerminator` (`fib(28) == 317811`) + `CheckedBinOp`/`Cast`/`Bitcast` in ExecIR (`execir.spl`), dense `mir_interpreter.spl` locals/blocks, execution fast paths (`driver_pipeline_execution.spl`). **2026-12-03 seed JIT parity & loop fixes (§ 5.1):** runtime error-path parity for OOB index, `/0`/`%0`, `opt!`, `rt_panic`/contract exit 1 (`#13970`, `85c36f8efed`); fallthrough typed word readers `[i64]`/`[u64]`/`[u32]` with heap-tag & 16-bit header guard (`#14010`, `39f99ce1d09`); `for` entry snapshot, runtime `t[k]`, `jit_runtime_errors` flag for 64+ fn `XlateModule` workers (`#14018`, `df8fade8082`); array/tuple pattern type/arity & lambda local-slot fixes (`#14043` `ebdabc4367b`, `#14055` `8e3b5306496`); per-activation `rt_pool_worker_active()` safepoint hoist closing `#14033` (`#14044`, `4c4d4d562f0`) | `after_interp_jit/receipt.sdn` (`P50`): `run_int_loop` **30 ms** (vs Python **180 ms**); `run_fib` **20 ms** (vs Python **40 ms**); `run_hot_call_jit` **20 ms** (same as Python **20 ms**); `run_array_sum` **30 ms**. **2026-12-03 pinned Cortex-X925 (`taskset -c 19`, user-CPU s, medians of 5 pairs):** `#14010` cut `[i64]` 1.2G reads (8 variants) `1.899-2.479 s -> 1.860-2.170 s` (**-2.0% to -24.8%** over `#13970`); `#14044` (over `#14018` `df8fade8082`) cut `[i64]` `idx4x.spl` `2.167 s -> 1.147 s` (**-47.1%**), `[u32]` unsigned-index (6 layouts, 300M) `0.392-0.468 s -> 0.240-0.276 s` (**-38.3% to -47.9%**), `[u64]` unsigned-index `0.482-0.546 s -> 0.376-0.398 s` (**-22.0% to -29.7%**); `nbody` `1.639 -> 1.626 s` (-0.8%); `binary_trees` `2.789 -> 2.771 s` (-0.7%, 10 pairs) | Beats CPython 3.12 on `run_int_loop` (`6x`) and `run_fib` (`2x`), and matches `run_hot_call_jit` (`20 ms`). `bun` unavailable on Linux `aarch64`. Full HotSpot C2 speculative GC JIT optimization on long-lived polymorphic OOP graphs remains beyond single-tier ExecIR/JIT scope (requires speculative deopt/Escape Analysis). Parity suites green on `#14044` (`jit_error_paths_parity` 59/59, `interpreter_jit` 119/119, `jit_pool_safepoint` 1/1); remaining JIT/interpreter divergences and unbootstrapped `!` check are listed in § 6 |
| 6 | **Raw interpreter speed** | `byte_at(0)` + 2048-slot inline call cache (`eval_calls.spl`), cached `rt_coverage_enabled()` (`eval.spl`), Carbon DOD flat MIR frames (`mir_interpreter.spl`). **2026-12-03 `70.backend` hot-loop fix (§ 5.3):** scope-aware imported struct/fnval resolution (`#14096`, `8c6ddd96ca2`) splits `type_owner` / `scope_type_owner` / `scope_type_unbound` (persisted via `cache_scope_binding`) from `fn_owner` and adds `FunctionValue.owner` | `after_interp_jit/receipt.sdn` (`P50`): `run_dict_struct` **10 ms** (matches Python **10 ms**); `startup_hello` **0 ms** (rounded to 10 ms granularity in script). `#14096`: `try_construct_struct` bails out in O(1) on imported function names without entering a decoy provider `module_context`, fixing a **~60% hot-loop regression** (`interpreter_value_semantics/skill.md`) | Inline cache & cached coverage eliminate per-call hash/env traps; raw AST tree-walking interpreter remains slower than CPython bytecode VM on `run_int_loop` (`1020 ms` vs `180 ms`) and `run_fib` (`1630 ms` vs `40 ms`), which JIT mode bridges (`30 ms` / `20 ms`). Those two interpreter figures are a forced mode (`SIMPLE_EXECUTION_MODE=interpret SIMPLE_NO_JIT=1`): default `simple run` JIT-compiles a `fn main` program. The tree-walker is reached by default only on a JIT demotion, chiefly a script with no `fn main`; `SIMPLE_JIT_SCRIPT_ENTRY` is default-on since 2026-12-04 (`=0` opts out), so such a script now runs on the JIT by default: user-CPU median of 5, loop 1.23 s -> 0.02 s, fib(28) 1.69 s -> 0.01 s (binary sha256 `50f3a977...de936d5`; earlier opt-in figures 1.70 s -> 0.24 s and 3.07 s -> 0.19 s at load 38-48) (`doc/03_plan/compiler/jit/script_entry_jit_admission_2026-12-03.md`) |
| 7 | **Loader vs Java** | Measured path is the Rust seed's SMF loader (`exec_core.rs` `run_smf_with_args`), **not** the pure-Simple `MappedSmf` + `SegmentMapper` + `rt_file_view_map_copy_v1` path, which the seed does not run (corrected 2026-12-03, § 2a) | `smf_mmap_vs_java8_jre` (`after_cross_suite.txt`): Simple SMF **14.269 ms** (`27,016 KiB`), Simple native **2.417 ms** (`1,500 KiB`) vs Java 8 JRE **58.313 ms** (`31,688 KiB`) | Original 3-run quiet-box figure: **4.09x** faster than OpenJDK 8 JRE (`14.27 ms` vs `58.31 ms`), native **24.1x**. Re-measured 2026-12-03 with 250 interleaved pairs on a loaded host (§ 2a): **2.18x** [95% CI 1.81, 2.68] as shipped, below the claim; the ratio of 10th percentiles (3.88-6.45 across three runs) is consistent with 4.09x but no quiet-host run was taken; **7.25x** [6.79, 7.99] with the seed allocator's huge pages off, which needs a seed redeploy. RSS is bimodal (15.7–26.4 MiB) for the same reason |
| 8 | **`nogc_async_mut` I/O & RDMA** | Wired vendored `liburing` (`SPL_HAS_IO_URING`), `io_uring_peek_batch_cqe` + `SINGLE_ISSUER`/`COOP_TASKRUN`/`DEFER_TASKRUN` (`async_linux_uring.c`), O(1) `fd_table` + `eventfd` wakeup (`async_linux_epoll.c`), `g_slots_lock` & `spl_driver_poll_batch_copy` (`async_driver.{h,c}`), `IoDriver` + `scatter_gather.spl` + `async_host` `WorkStealingQueue`/`block_on` parking, `sosix/file_map.spl` 8-byte word stores + `rt_madvise_raw`, 64 KiB `writev` stdout + 4 KiB stdin ring (`runtime_terminal.c`) + `TerminalFrameWriter`, opt-in `dlopen("libibverbs.so.1")` RDMA verbs provider (`rdma_verbs.c`, `rdma.spl`) | `run_io_perf_selfcheck.shs` (C runtime selfcheck & bench): `io_uring` **2,996,255 ops/s** (4000 net ops in `1,335 us`, `file_wake=11 us`); `epoll` **1,688,476 ops/s** (4000 net ops in `2,369 us`, `file_wake=46 us`); `terminal` `108,004 B` ANSI+`writev` in **75 us**; `rdma` `10,000` 4K loopback ops in **1,350 us** (`devs=0 ibv=1 rdmacm=1`). `io_layer_perf_spec.spl`: `mmap_4k=17,261 us`, `uring_batch16=11,134 us`, `io_driver_32=1,469 us`, `native_batch_16=300 us`, `20x24_ansi_frames=10,824 us`, `100_reg_poll_dereg=2,822 us` | Async `io_uring` / `epoll` net+file batching reaches ~`3.0M` / `1.69M` ops/s in core C runtime and beats Node/Python on cross-language `async_file_io` (`3.14 ms` vs `35.68 ms`/`20.66 ms`). Hardware RDMA remains honestly disabled when `devs=0` (`rdma_pd_is_hardware == 0`, `rdma_provider_hardware_ready == false`) |

---

## 2. Expanded 17-Workload Polyglot Benchmark Matrix (`after_cross_suite.txt`)

Measured on `/tmp/simple-perf-review` via `scripts/check/profile-cross-language-full-matrix.shs` (`failures=0`, all checksums verified identical across languages; `P50_US` in microseconds, `RSS_KIB` peak resident set; `java` column unavailable because `javac` is absent on host; `java8_jre` measured on pre-built `Hello.class` for `smf_mmap_vs_java8_jre`):

| Workload | `simple_native` P50 (us) | `simple_native` RSS (KiB) | `c` P50 (us) | `rust` P50 (us) | `node` P50 (us) | `python` P50 (us) | Notes |
|---|---:|---:|---:|---:|---:|---:|---|
| `nbody` | 3,081,825 | 732,644 | 9,146 | 26,160 | 30,973 | 1,314,534 | Boxed float allocation gap |
| `spectral_norm` | 21,377 | 1,968 | 3,680 | 2,175 | 20,177 | 147,270 | Parity with Node; 6.9x faster than Python |
| `fannkuch` | 88,292 | 1,644 | 11,631 | 18,977 | 43,536 | 271,285 | 3.07x faster than Python |
| `binary_trees` | 1,447,158 | 78,652 | 9,151 | 10,164 | 36,558 | 46,898 | Tree-node allocation overhead |
| `json_parse_serialize` | 23,301 | 13,660 | 1,748 | 1,881 | 23,524 | 14,516 | Parity with Node `V8` |
| `matmul` | 274,522 | 90,248 | 2,485 | 1,865 | 20,186 | 162,716 | Dense unboxed matrix gap remains |
| `word_freq_hash` | 4,988 | 1,812 | 2,124 | 2,464 | 30,493 | 31,166 | 6.1x faster than Node, 6.2x faster than Python |
| `sort_int64` | 8,778 | 2,124 | 3,296 | 2,672 | 28,869 | 18,034 | 3.3x faster than Node, 2.05x faster than Python |
| `dijkstra_graph` | **2,594** | 1,868 | 2,359 | **2,874** | 31,070 | 29,458 | **Faster than Rust** (`2.59 ms` vs `2.87 ms`) |
| `sha256_throughput` | 20,171 | 4,208 | 2,480 | 3,836 | 32,303 | 15,730 | 1.6x faster than Node |
| `sieve` | 31,656 | 5,640 | 3,007 | 3,717 | 41,752 | 19,677 | 1.3x faster than Node |
| `queens` | 30,641 | 1,500 | 6,172 | 8,904 | 26,458 | 91,029 | 2.97x faster than Python |
| `smf_mmap_vs_java8_jre` | **2,417** *(SMF: 14,269)* | 1,500 *(SMF: 27,016)* | 2,344 | 2,844 | 26,433 | 20,221 | **Java 8 JRE: 58,313 us (`31,688 KiB`)**; Simple beats Java, Rust, Node, Python |
| `file_mmap_vs_read` | 36,016 | 7,332 | 24,515 | 19,335 | 51,774 | 39,540 | Beats Node & Python; ~1.5x of C |
| `async_file_io` | 3,137 | 1,848 | 1,698 | 2,286 | 35,676 | 20,655 | 11.4x faster than Node, 6.6x faster than Python |
| `tcp_echo_loopback` | 43,042 | 2,000 | 8,308 | 9,768 | 56,102 | 31,624 | Beats Node |
| `terminal_ansi_throughput` | 13,982 | 5,968 | 3,406 | 2,642 | 32,875 | 23,801 | 2.35x faster than Node, 1.7x faster than Python |

### 2a. Loader vs Java re-measurement (2026-12-03)

The `smf_mmap_vs_java8_jre` row above is 3 sequential runs per side. On a host
at load 8-18 it re-measured as 42.9 ms vs 43.8 ms, so the row was re-done with a
method that does not need a quiet host.

**What each side does.** Both start a runtime, load one precompiled artifact,
run 100,000 LCG steps and print `loader_ok=1821473658`. Simple: `simple
bench.smf` (8,013-byte SMF holding native code, compiled by the same seed).
Java: `java -cp <dir> BenchLoader` (597-byte class from `gen_java_class.py`,
default mixed mode). The work is equivalent. The Simple binary is the Rust seed:
its main process loads the SMF with `read()` in `exec_core.rs`; the only `mmap`
of the file is in the seed's prefetch child. The seed's own `--startup-metrics`
puts the load-and-run phase at 0.96 ms (P50, 80 runs, seed `21c946a29b0`).

**Method.** One driver in one `systemd-run --user --scope -p MemoryMax=16G`;
250 rounds; every round runs all arms once in shuffled order through the same
`sh -c exec` wrapper the suite uses, from one working directory; wall time from
a monotonic clock, CPU time from `wait4` rusage. Reported: the median of the
per-round ratios with a 5,000-resample bootstrap 95% CI, and the ratio of the
10th percentiles as the quiet-host estimate (load only ever adds time). Host
load average during the run: 33.4-35.9 on 20 cores; 0 failed samples of 1,000.

| Arm | wall min / P10 / P50 / P90 (ms) | CPU P50 (ms) | max RSS (KiB) |
|---|---|---:|---:|
| Simple SMF, as shipped | 5.59 / 12.40 / 71.69 / 213.40 | 43.60 | 26,376 |
| Simple SMF, `MIMALLOC_ALLOW_LARGE_OS_PAGES=0` | 6.86 / 10.01 / 17.26 / 54.15 | 9.89 | 16,432 |
| Java 8 JRE (1.8.0_502) | 56.68 / 79.96 / 138.90 / 305.02 | 72.88 | 31,924 |
| Java 21 (21.0.13.1, default CDS) | 35.90 / 52.22 / 88.57 / 216.12 | 48.73 | 39,084 |

| Java time / Simple SMF time | median of pair ratios [95% CI] | ratio of P10 [95% CI] | CPU, median of pair ratios [95% CI] |
|---|---|---|---|
| Java 8 / as shipped | 2.18 [1.81, 2.68] | 6.45 [4.80, 7.54] | 1.63 [1.51, 2.03] |
| Java 21 / as shipped | 1.53 [1.29, 1.82] | 4.21 [3.11, 4.93] | 1.16 [0.99, 1.38] |
| Java 8 / huge pages off | 7.25 [6.79, 7.99] | 7.99 [7.35, 8.64] | 7.20 [7.07, 7.36] |
| Java 21 / huge pages off | 4.53 [4.32, 5.05] | 5.22 [4.66, 5.67] | 4.76 [4.61, 4.90] |

**Reading.** The 4.09x claim does not hold under load, where the shipped seed
keeps a 2.18x lead. It is consistent with a quiet host, but no quiet-host run
was taken: the ratio of P10s is not stable (5.14 [3.61, 7.30], 3.88
[2.42, 6.71] and 6.45 [4.80, 7.54] in three runs of 300, 200 and 250 pairs),
and Java's P10 (80 ms) is still well above its minimum (57 ms).
The seed loses the rest to transparent huge page faults: its allocator
(mimalloc, Linux default `allow_large_os_pages=2`) madvises a 1 GiB arena with
`MADV_HUGEPAGE`, and this host runs `transparent_hugepage/enabled=always`,
`defrag=madvise`. Turning the option off cuts Simple's CPU time 4x and leaves
Java unchanged (Java 8 CPU P50 71.2 ms with THP disabled vs 69.9 ms, 60 pairs).
Other measured seed start costs (seed `21c946a29b0`): file-log setup in the
working directory (3.66 ms P50, 45.6 ms P90; `SIMPLE_LOG_FILE=0` skips it) and
a prefetch `fork` for the 8 KiB input.

**Fix.** `src/compiler_rust/vendor/libmimalloc-sys/build.rs` now builds
mimalloc with `MI_DEFAULT_ALLOW_LARGE_OS_PAGES=0` on Linux
(`MIMALLOC_ALLOW_LARGE_OS_PAGES=2` restores the old behaviour at run time). The
"huge pages off" rows use the environment variable on the shipped seed, which
selects the same option value; they become the default only after a seed
redeploy. Cost: this row's own best case got slower, 5.59 ms to 6.86 ms (1.23x
wall, 1.22x CPU at the minimum). At 30 pairs on seed `21c946a29b0`, the
best-case run of a 2.8 s workload (`binary_trees` SMF) was 7% slower with huge
pages off and its P50 34% faster.

**Binaries.** Both tables: seed
`/home/yoon/.cache/simple-interim-seed/f43f68c218e/simple` (sha256
`f5e6d28ee6bb...`, 56,124,544 bytes, Rust seed). Figures marked `21c946a29b0`:
the newer seed in the same directory (sha256 `bcb39dd057dc...`, 63,597,496
bytes), which also printed `allow_large_os_pages: 2`; the two seeds start
`bench.smf` in the same time (ratio 0.99 [0.88, 1.16], 300 pairs). `/usr/bin/java`
OpenJDK 1.8.0_502 (sha256 `a06263162b57...`); OpenJDK 21.0.13.1 (sha256
`ada2cb29ad63...`). Linux aarch64, 4 KiB pages. The driver was a scratch script,
not `run_suite.shs`; the suite's own row is still 3 sequential runs.

---

## 3. Linker & Link Pipeline Micro-Benchmarks (`lane_a_perf_bench_spec.spl`)

Measured on `/tmp/simple-perf-review` after restoring `native_link_receipt_v1.spl` cache-key formal bindings:

- `toolchain_discovery`: `cold_ms = 49 ms`, `warm_10x_ms = 64 ms` (~`6.4 ms` / call across 10 cached calls)
- `compile_runtime_objects`: `cold_ms = 7,187 ms`, `warm_ms = 41 ms` (`175.3x` speedup via cached `libsimple_rt.a`)
- `entry_point_c`: `cold_ms = 38 ms`, `warm_ms = 1 ms` (`38x` speedup via cached `simple_entry.o`)
- `internal_elf_hello`: `cold_ms = 1,111 ms`, `warm_ms = 112 ms` (`9.9x` speedup, cached `libc.so.6` + in-place ELF patching)
- `link_receipt`: `default_ms = 7,238 ms`, `shadow_cold_ms = 235 ms`, `shadow_warm_ms = 227 ms` (`31.9x` faster)

---

## 4. Scope Minimization & Verification Summary

- **Minimized Non-Core Edits:** All 63 changed source files under `src/` fall strictly inside compiler (`00.common`, `10.frontend/core/interpreter`, `70.backend`, `80.driver`, `95.interp`, `99.loader`), CLI/SMF startup (`src/app/cli`, `src/app/io/_CliCommands/handler_commands.spl`), `src/lib/nogc_async_mut` (plus localized `src/lib/common/{algorithm_utils,string_builder,json}` & `src/lib/nogc_sync_mut/concurrent/thread.spl`), and C runtime primitives (`src/runtime`).
- **Stage 2 -> Stage 3 Self-Bootstrap Note (Honest Limit):** Attempting Stage 2 (`2026-11-06`) -> Stage 3 rebuild timed out/stopped in `phase=parse` (`wall=343.10s`, `rss=3,980,152 KiB`) due to 4 pre-existing Nov 6–30 syntax/export mismatches in unrelated `src/lib/common/types.spl`, `native_staged_codegen.spl`, `portable_mir_contract_codec_v1.spl`, and `compiler.frontend.core.ast`. Those pre-existing Stage 2 snapshot gaps were left untouched per single-lane scope rules.
- **Verification Passed After Final Edits:**
  - `sh scripts/check/check-cache-formal-source-binding.shs` (`PASS — 46 binding(s) checked`)
  - `sh scripts/check/check-runtime-link-completeness.shs` (`STATUS: PASS`, `missing=0`, `unresolved=0`)
  - `sh test/05_perf/io/run_io_perf_selfcheck.shs` (`PASS`, all C runtime I/O/Terminal/RDMA checks)
  - `test/01_unit/compiler/driver/{native_link_toolchain_key_spec,native_link_receipt_v1_spec}.spl`, `test/05_perf/compiler/linker/lane_a_perf_bench_spec.spl`, `test/01_unit/compiler/linker/linker_perf_lane_a_spec.spl`, `test/01_unit/lib/nogc_async_mut/io/rdma_spec.spl`, `test/05_perf/io/io_layer_perf_spec.spl` (0 failures)

---

## 5. 2026-12-03 Landed Updates (JIT Parity/Speed, Native & MIR Twin Leak Fixes, Interpreter Hot-Loop)

All items below landed on `release/1.0.0` after the 2026-11-30 baseline and reflect directly observed repo measurements, test counts, and merge commits.

### 5.1 Seed JIT Error-Path Parity & Hot-Loop Speed (`#13970`, `#14010`, `#14018`, `#14033`, `#14043`, `#14044`, `#14055`)

| PR | Merge SHA | Scope & Measured Result |
|---|---|---|
| `#13970` | `85c36f8efed` | Seed Cranelift JIT error-path parity (bounds `rt_trap_index_oob`, `/0` & `%0` `rt_trap_div_zero`, `opt!` `!` panic lowering, `rt_panic`/contract exit 1; 22/22 parity cases in `jit_error_paths_parity.rs` under `SIMPLE_JIT_STRICT=1`). Left `[i64]` 1.2G-read loop at `-6.9%` to `+14.4%` (mean `+5.0%` across 8 variants, unpinned load 12-28) and filed follow-ups 1-7 (`doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md`). |
| `#14010` | `39f99ce1d09` | Typed word readers (`[i64]`, `[u64]`, `[u32]`) reshaped for fallthrough word load + heap-tag & 16-bit Array header test + cold byte/word-packed/reporter blocks (36 parity tests, also closing nil/int/text receiver crashes). Pinned Cortex-X925 (5 pairs, user-CPU s, base `85c36f8efed` vs `4d51cb81` / `#14010`): `[i64]` 8 variants `1.899-2.479 s -> 1.860-2.170 s` (`-2.0%` to `-24.8%`; vs pre-fix `bcd591c1`: `-0.4%` to `-15.1%`); `[i64]` 32-variant sweep (300M reads) mean `0.545 s -> 0.476 s`; `[u64]` `0.622 -> 0.558 s` (`-10.3%`); `nbody` `1.659 -> 1.638 s` (`-1.3%`); `binary_trees` `2.749 -> 2.798 s` (`+1.8%`, within `2.68-2.93 s` spread); `n / i + n % i` `1.935 -> 1.935 s` (`0.0%`). |
| `#14033` | `805b89f0f86` | Follow-up 1a recording unsigned-index `[u32]` (`+3.7%` mean, `0.404-0.415 s -> 0.402-0.468 s` over 6 layouts) and `[u64]` (`+2.7%` mean, `0.481-0.552 s -> 0.486-0.547 s`) receiver-guard cost after `#14010`. |
| `#14018` | `df8fade8082` | Closed follow-ups 2-7: (2) `for x in xs` walks private `rt_array_copy` (released on exit/`return`) only when `stmts_may_change_place` can mutate `xs` (0% overhead on read-only loops `0.60 -> 0.60 s` and scalar-arg reader callees `0.05 -> 0.05 s`; mutating `xs[0]` `1.32 -> 1.47 s`); (3) runtime-index `t[k]` -> `rt_index_get` on JIT (`0.22 -> 0.48 s` for 30M reads, ~9 ns/read; AOT unchanged; tuple pattern arity test in HIR); (4) `rt_bytes_u8_at` / `rt_bytes_le_at` externs kept at `0` out-of-range; (5) C runtime (`runtime_native.c`, `runtime_contracts.c`) verified with `clang 23.1.0` + selfchecks (`90` + `105` + `4` + `24` + `65`); (6) `build_outcome.spl` `ERROR` classification & `check-native-build-not-crashing.shs` fatal-log check; (7) `CodegenBackend::jit_runtime_errors` flag enabling checks on 64+ fn `XlateModule` worker modules (400M `[i64]` reads in 81-fn module: `0.88 -> 0.96 s`). |
| `#14044` | `4c4d4d562f0` | Closed `#14033` (Follow-up 1a): added `rt_pool_worker_active()` (`runtime_pool.c`, `runtime_thread.c`) read once per function entry; ordinary JIT back-edge `rt_pool_safepoint` moved to a cold block. Pinned Cortex-X925 core 19 (`taskset -c 19`, medians of 5 pairs, base `df8fade8082` vs `#14044`): `[i64]` `idx4x.spl` (1.2G reads) `2.167 s -> 1.147 s` (**-47.1%**); `[u32]` unsigned index (6 layouts, 300M) `0.392-0.468 s -> 0.240-0.276 s` (**-38.3% to -47.9%**); `[u64]` unsigned index (6 layouts, 300M) `0.482-0.546 s -> 0.376-0.398 s` (**-22.0% to -29.7%**); `nbody` (2M steps) `1.639 -> 1.626 s` (`-0.8%`); `binary_trees` (depth 15, 10 pairs) `2.789 -> 2.771 s` (`-0.7%`). Suites on `#14044`: `interpreter_jit` 119/119, `jit_error_paths_parity` 59/59, `jit_pool_safepoint` 1/1, `simple-compiler --lib codegen` 1139 passed (2 pre-existing failures reproduced on base `df8fade8082`). |
| `#14043` | `ebdabc4367b` | Closed Follow-up 8: `sequence_condition_typed` gates non-array-declared array patterns with `rt_value_is_array(v)` (new in Rust & C runtimes), evaluates `text` subjects as `false` at compile time, and guards optional sequences with `not rt_value_is_nil(v)`. |
| `#14055` | `8e3b5306496` | Closed Follow-up 11 & `jit_lambda_loop_return_element_2026-12-03.md`: `lower_lambda` preserves function-wide `ctx.locals` indices (preventing MIR `__for_index_*` / nested lambda slot collisions), and tuple patterns reject array-declared subjects at compile time and check `rt_tuple_len(v) == n and not rt_value_is_array(v)`. |

### 5.2 Native Struct-Leak Fixes & Pure-Simple `50.mir` Twin (`#13974`, `#14060`, `#14093`)

Tracked in `doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md`:

- **Pure-Simple `50.mir` call-argument temporary free (`#13974`, `e9ace008245`):** Twin of `#13941` (`compute_entry_copy_params_v1` + `release_struct_arg_temps_v1` in `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl` and `_MirLoweringExpr/switch_operators_calls.spl`), freeing fresh struct call-arg temporaries passed to copying callees (`returned_struct_arg_temp_free_spec.spl`: 15/15 examples, MIR-level only).
- **Pure-Simple `50.mir` lent entry copy, heap-`Err` release & in-place literal pin (`#14060`, `54000c20c12`):** Twin of `#13963`:
  1. In-place inline struct literal pin (`struct_literal_inline_field_in_place_spec.spl`): twin `lower_struct_construct_core` inline literals stay in place (`make` / `make_nested` / `make_bound` store the literal's own block); non-inline initializers are snapshotted at site F since 2026-12-04.
  2. Lent entry copy (`rsf_param_copy_exit_plan_v1` + `confirm_param_copy_lends_v1`): frees site-J entry copy (and deep-copied inner blocks for scalar-only field chains) when every bare mention is a confirmed positional lend (`struct_param_copy_free_on_exit_spec.spl`: 13/13 green, was 8/13).
  3. Heap-`Err` `Result<Struct, E>` wrapped release (`rsf_wrapped_enum_name_v1`): removes Int/Bool-only `Err` gate because `emit_wrapped_release_v1` frees payload only inside `rt_enum_check_variant(w, id, 0)` (`returned_result_free_spec.spl`: 16/16 green, was 14/16).
  - All `#13974` and `#14060` checks are MIR-level only; no Stage 2 build or native RSS run was executed.
- **Seed native recursive/two-level inner frees & named literal-bound locals (`#14093`, `b333cc4bbbc`):**
  - Recursive `InnerFree { index, ty, nested }` frees inline literal fields and entry-copy `AggregateFieldCopy.nested` trees at every depth (`returned_struct_deep_inner_free.rs`: 5 positive, 3 negative groups).
  - Named literal-bound value-struct locals (`val p = S(..)` in loops/blocks) join `StructReturnReleases::literal_locals`, freeing at block fallthrough and later returns, including confirmed lends to `entry_copy_params` and `compute_leaf_borrow_params` (`struct_literal_local_release.rs`: 5 positive, 2 negative groups; JIT sandbox disables `returned_struct_free` via `lower_to_mir_sandbox`).
  - Measured (`native-build`, Cranelift, C runtime, aarch64, 2M iterations, `LD_PRELOAD` malloc shim, final seed `94eb843afc64f073` vs base `ebdabc4367b` / `6f657eac070a36d5`, 0 unknown/double frees):
    - `make_top(i)` dropped (2-level): `2,000,008 -> 8` live blocks (`145 -> 1.1 MB` max RSS, `0.87 -> 0.54 s`)
    - `val r = make_top(i)`, `r.mid.leaf.v`: `2,000,008 -> 8` live blocks (`145 -> 1.1 MB`, `0.82 -> 0.47 s`)
    - `val r = relay_top(make_top(i))`, `r.mid.k`: `4,000,008 -> 8` live blocks (`289 -> 1.3 MB`, `1.87 -> 0.89 s`)
    - `val p = Memo(.., inner: Inner(..))`, `p.length + p.inner.v`: `4,000,010 -> 10` live blocks (`289 -> 1.1 MB`, `0.93 -> 0.32 s`)
    - same with `reader(p)` (read-only leaf borrow): `4,000,010 -> 10` live blocks (`289 -> 1.3 MB`, `0.83 -> 0.31 s`)
    - same with `summ(p)` (copying callee): `4,000,010 -> 10` live blocks (`289 -> 1.3 MB`, `1.38 -> 0.65 s`)
    - `val p = Top(mid: Mid(leaf: Leaf(..)))`, `p.mid.leaf.v`: `6,000,008 -> 8` live blocks (`577 -> 1.1 MB`, `1.31 -> 0.45 s`)
    - All 34 `bench.spl` cross-language binaries are byte-identical between base and fixed seeds (none exercises two-level inner or literal-bound struct locals).

### 5.3 Interpreter Hot-Loop & Cross-Module Scope Resolution (`#14096`)

- **`#14096` (`8c6ddd96ca2`):** Pure-Simple `70.backend` interpreter (`src/compiler/70.backend/backend/{env,interpreter,interpreter_calls,interpreter_expr,interpreter_places}.spl`, `00.common/runtime_value_v1.spl`) resolves imported struct/class construction via `scoped_type_owner_module` (with separate `type_owner`, `scope_type_owner`, and `scope_type_unbound` persisted via `cache_scope_binding` across `module_context` creations) and attaches `FunctionValue.owner` so passed callbacks and entry-module aliases execute in their owning module (`interpreter_backend_cross_module_spec.spl`). Keeping `type_owner` separate from `fn_owner` lets `try_construct_struct` bail out in O(1) for imported function names without entering a decoy provider `module_context`, fixing a **~60% hot-loop regression** (`doc/00_llm_process/layer_expert/interpreter_value_semantics/skill.md`).

---

## 6. Consolidated Open Items (as of 2026-12-04)

1. **JIT error-path follow-ups (`doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md`):**
   - **Item 5 (full-bootstrap half): verified 2026-12-08 on a Stage 3-compiled binary.** The compiler is an **unsanctioned direct Stage 3 self-build with no receipt** (see item 4): the admitted Stage 2 of pin `35861602ee8f` (sha256 prefix `34abdb2385851a52`) replayed the official `stage3-command.transcript` argv and env and produced `/home/yoon/dev/stage3-direct-20261208/simple` (sha256 `6d4214e8b462d5c7ebe62fb60eb6cd6dc260cfb750ec54e687cf0fee1bcfd49d`). That Stage 3 compiler native-built every probe in `/home/yoon/dev/stage3-verify-20261207/probes` (backend `llvm`, `--runtime-bundle core-c-bootstrap`), and the probe binaries were run (`run.shs`, log `run-stage3-direct-35861602.log`): `PASS — 17 checked (compiler sha256=6d4214e8b462d5c7 backend=llvm; text divergence (twin text, not interpreter text): l02_unwrap_none l03_unwrap_nil_text; gap probes (not counted): g01_index_oob=FAIL g02_div_zero=FAIL)`. Per-probe verdicts are identical to the same probes on the Stage 2 (`PASS — 17 checked`, sha256 `34abdb2385851a52`).
     - **`!` on `None` and on a nil `text?`:** exit 1, stdout `start`, stderr `panic: called \`!\` force-unwrap on a nil Option` (the pure-Simple twin's `Unwrap` arm; the interpreter prints `force unwrap failed: expected Some or Ok`). Present `!` values (`i64?`, `text?`, `f64?`) print `4 5 x 0.5 1.5`.
     - **`panic("boom")`:** `panic: boom`, exit 1. **Failed `assert`:** `panic: assertion failed`, exit 1.
     - **C runtime, called through `extern fn` from Stage 3-compiled code (r01-r07):** `simple_contract_check` kind 5 exits 1 with `assertion failed: Assertion violation in function 'main': contract condition failed`; kind 0 exits 1 without the prefix; `_msg` appends ` (why)`; a passing check returns; `rt_trap_div_zero` (div and mod) and `rt_trap_index_oob` exit 1 with the interpreter's text.
     - **Gaps shown by this pin, already fixed on the release tip:** native `xs[7]` exits 1 with `PANIC: bounds_check intrinsic index=7 len=3` (row 1100, fixed by `#15360`), and native `a / 0` prints `0` and exits 0 (row 1099, P1, fixed by `#15365`); the `!` text divergence is row 1101 (`#15360`). Pin `35861602ee8f` predates those fixes, so this output is the expected pre-fix behaviour. Their native confirmation needs a compiler built from a tip that contains them.
   - **Closed 2026-12-04 (items 9-15, each marked FIXED in the follow-ups doc):** 9 closure mutating the iterated array and 10 `self.items` mutated through a method (`#14102`); 11 length-2 array matching `case (a, b)`; 12 `[u8]` array patterns (`#14102`); 13 native untyped lambda-to-lambda result boxed twice; 14 `f64` lambda accumulator, which turned out to be native-only: C `rt_any_add` had no float lane, fixed with its pure-Simple `core_string.spl` twin (`#14176`); 15 `if val (a, b) = o` on an optional pair (`#14102`).
   - **Also landed 2026-12-04:** seed prefetch child reaped instead of left as a zombie (`#14167`); test-runner daemon waits 300 ms for a successor's reroute response before reporting `daemon-died` (`#14171`); pure-Simple module evaluator uses the seed's assert wording, and `evaluator.spl` parses again (a local named `mixin` collided with the keyword, so lint had never analysed the file) (`#14172`). `#14060` re-reviewed after merge: no blocking issue, its three MIR specs pass 33/33 on the release tip.
   - **Related non-blocking / out-of-scope gaps noted in follow-ups:** generic `rt_array_get` taken branch and safepoint inline-literal branches (Item 1); `is_jit_module` type-name checks in `common_backend.rs` / `xlate_view` (Item 7); irrefutable `val (a, b) = xs` / `for (c, d) in [[3, 4]]` over arrays (Item 11).
2. **Native & pure-Simple `50.mir` struct-release gaps (`doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md`):**
   - **Closed 2026-12-04:**
     - `#14210` ports `#14093` to the pure-Simple twin (inner-free trees, literal-bound struct locals; MIR spec red 5/15 -> green 15/15).
     - `#14205` (seed) frees the callee's entry copy after `val x = m` / `var x = m`. In the `l_copy` probe this cuts live blocks from 12,000,010 to 8,000,010 and max RSS from 1,154 MB to 577 MB, with identical output. A use-after-free control is byte-identical under `SIMPLE_MEM_HARDEN=1` and `MALLOC_PERTURB_`.
     - `#14204` adds the twin's call-site copy for a struct passed to a generic `T` parameter (twin of `#13438`; spec 6/7 -> 7/7).
     - `#14194` gates the seed JIT sandbox's `#13383` entry-copy exit free on `struct_releases` (corpus `sp` red -> green).
   - Twin free passes (`#13560`, `#13573`, `#13924`, `#13933`, `#13974`, `#14060`, `#14204`, `#14210`) remain AOT-LLVM only and MIR-spec verified only (no Stage 2 build or native RSS/UAF run).
     - `#14228` (seed) frees the callee's bound local `x` and lets the caller's literal be lent to a bound-then-dead parameter. The `l_copy` probe goes from 8,000,010 live blocks to 10 and max RSS from 577 MB to 1.1 MB (seed `eb209e23c1d60ef3` -> `b936ecc643a583fb`, 2M iterations, identical output). A use-after-free control (x mutated then returned, `m` read after the binding, `x` pushed, `m` pushed) is byte-identical under plain, `SIMPLE_MEM_HARDEN=1` and `MALLOC_CHECK_=3 MALLOC_PERTURB_=165`.
   - Pure-Simple twin of `#14205` / `#14228`: ported at MIR level only (`rt_free` counts in `struct_bind_local_release_spec.spl`; no native-build or live-block measurement for the twin). See the bug doc section "Pure-Simple twin of #14205 / #14228".
   - **Array literal of a struct place (2026-12-04, seed):** `[x, x]` / `[a, a]` stored one pointer twice on JIT/native, also for a CONCRETE struct (`fn pairc(x: Memo) -> [Memo]`), so `pc[0].length = 33` showed in `pc[1]`. `lower_array_expr` now snapshots a value struct read from a named place (local, global, field, index) with `copy_if_value_type`; fresh values are not copied. Parity specs in `driver/tests/jit_error_paths_parity.rs` (concrete and negatives green; class stays shared, ints unchanged). The last mention of a by-value parameter in a returned literal MOVES its entry copy (`array_literal_param_moves`), so `pairc` makes 1 copy. Live blocks, `pairc` x 100,000 native (`LD_PRELOAD` shim, 0 crashes/double frees): 300,134 -> 400,074 (+1 per call, the one element block; the array and its buffer are not freed on the base either, and elements are not freed on array drop because they may alias elsewhere). The generic `pair<T>` case was fixed by the per-struct instantiation below.
   - **Generic `T` instantiated per value struct (2026-12-05, seed):** a plain `pair(a)` / `ident(a)` call of a free generic fn whose `T` is a value struct (`copies_as_value_struct`) is routed to `name$__spec_N`, one specialization per (fn, struct `T`) (deterministic name, `specialization_cache`). The specialized body is a CLONE of the base HIR with the non-`mut` `T` parameters and their reads retyped to the struct (`mir/lower/generic_type_subst.rs`; the shared erased HIR is untouched), so the entry copy, the array-literal place copy and the last-use move apply to `T` exactly as to `pairc`; the call-site generic-param copy is dropped for such calls (one copy, at entry). i64, f64, text, class, ANY and unknown keep the single erased body. `pair<T>` now matches the interpreter (`p1=1 a=1`); parity specs `generic_*` in `driver/tests/jit_error_paths_parity.rs`, MIR specs in `compiler/tests/generic_struct_specialization.rs`. Caller-side release of the `[T]` result (`mir/lower/generic_instantiate.rs`: single-assignment `val r = pair(a)` and a discarded `pair(a)`, typed `[Struct]` in a clone of the caller) needs `[Struct]` in the registry; HIR lowering now registers `[S]` for each value struct only in a module that has a generic fn returning `[T]` (`ensure_struct_array_types`, `hir/lower/module_lowering/module_pass.rs`). `pair` x 100,000 native (`LD_PRELOAD` shim): 300,134 live on the base (and wrong values) -> 11 live, identical to `pairc` (11), 0 unknown frees, `MALLOC_CHECK_=3` clean. The #14275 escape matrix with `pair<T>` equals the concrete twin exactly (7,881 live, 15,092 allocs, 7,211 frees, same output as the interpreter). Shapes other than a bound or discarded call result (returned, pushed, passed on) keep the erased `[ANY]` typing and the base behaviour. Compile cost (native-build of `src/lib/common/text`, 804 modules, alternating A B B A, seed binaries f6b3aa26 base / 437d3566 new): base 139.4 s / 140.9 s, new 130.6 s / 131.6 s, max RSS 2.6 GB both (no regression). Extra copy cost: a generic body that itself binds or stores its struct parameter (`val y = x`, `self.item = x`) now makes that one copy the concrete twin makes (the erased body skipped it, which was the aliasing bug).
   - Remaining: `any`/unannotated parameters and closure calls still alias on JIT/native. A runtime-kind copy is impossible (native struct and class blocks are headerless `rt_alloc` blocks); `any`/unannotated parameters have no `T` to instantiate; closure calls are indirect.
   - Twin `lower_struct_construct_core` site F: CLOSED at MIR level only (owner decision 2026-12-04, no Stage 2 / native run). It now snapshots every declared value-struct field initialiser (local, param, global, field, call result, if-expr) except an inline literal/constructor of the declared type, matching seed `copy_if_value_type` + `is_inline_struct_literal_block`; pinned by `struct_literal_inline_field_in_place_spec`.
3. **Interpreter cross-module alias resolution (`#14096`):**
   - **Closed 2026-12-04 (owner decision: SymbolId authority):** an aliased import inside a provider module (`use m.{f as g}` in `mid`, `g()` run from the caller) and an alias beside a same-named own `fn f` now resolve through the call site's `NamedVar` SymbolId (`alias_target_module`, `function_value_owner`, and one int compare `named_fn.symbol.id != cs_sym.id` on the Call fast path; `src/compiler/70.backend/backend/interpreter_{calls,expr}.spl`). An own `fn g` beside `use m.{f as g}` keeps the own `g`, as HIR does. Pinned by `interpreter_backend_cross_module_spec.spl` group "aliases follow SymbolId authority" (4 examples; 3 red on the base tip: provider alias `int:1` vs `int:2`, clash `int:77` vs `int:72`, function value `int:1` vs `int:2`; spec 22/25 -> 25/25). 30,000-iteration cross-module call loop on the pure-Simple interpreter under the seed (`bin/local/simple` sha256 `1d9d1ae141b9...`): plain import `81.15/81.28 s` / `83.51/83.06 s` base vs `81.70/81.80 s` / `82.86/82.57 s` patched; aliased import `82.3 s` / `84.0 s` base vs `82.4 s` patched. Open: the self-hosted stage4 binary was not run (earlier notes say `NamedVar.symbol.id` is unreadable there).
4. **Seed redeploy & Stage 2 -> Stage 3 self-bootstrap:**
   - Default `MI_DEFAULT_ALLOW_LARGE_OS_PAGES=0` (`§ 2a`) and the landed seed JIT/native fixes (`#13970`..`#14093`) require a seed redeploy to take effect in `bin/simple`.
   - **Done 2026-12-04 (owner decision):** seed redeployed to `bin/local/simple` via `scripts/setup/build-seed.shs` from release tip `e7aeb58e535` (features `vulkan,cuda`, sha256 `4f7a0c54d2a87bbccd9f69e43924c029039c5e998134179592a326f238ef817a`; previous seed `0ddecf0d828` carried neither `#13922` nor `#13925`). It includes `#13922`, `#13925`, the JIT/native fixes through `#14127`, and `#14140` (`SIMPLE_JIT_SCRIPT_ENTRY` default-on, `=0` opts out). On the new seed `test/05_perf/compiler/script_entry_jit_admission_spec.spl` passes 4/4; mainless `fib(28)` 4.12 s wall interpreter (`=0`) vs 0.10 s JIT default, 2M-iteration LCG loop 2.62 s vs 0.02 s user.
   - **Correction 2026-12-04:** the 4 "parse blockers" (§ 4) were an artifact of the stale Stage 2 snapshot (`2026-11-06`). A fresh admitted Stage 2 built from `53a2456158e` (aarch64, sha256 `a044af0f55459bfb46a963035427707ff3481a2ff7fb5cfbbae75c0d91f38252`, receipts `stage2-provenance`/`stage2-sanity: pass`) parses and compiles all four with `stage2 compile <file> --format=smf` (rc=0): `src/lib/common/types.spl`, `src/compiler/80.driver/driver_build/native_staged_codegen.spl`, `src/compiler/50.mir/portable_mir_contract_codec_v1.spl`, `src/compiler/10.frontend/core/ast.spl`. A full Stage 3 build was not completed by this check; only the parse blockers are retired. The 70 GB RAM / 70 GB disk requirement still applies.
   - **Stage 2 -> Stage 3 self-build: succeeded 2026-12-08 outside the sanctioned lane (not admitted).** The sanctioned resume (`resume-stage3-from-admitted.sh` on lane `/home/yoon/dev/simple-stage3v-20261207`, pin `35861602ee8f`) was refused 122 times on 2026-12-07/08 by the Stage 3 memory admission's exclusive-heavy gate (`concurrent_native_build_count > 0`: other sessions' native builds held the host). With owner approval the build was run directly: the lane's admitted Stage 2 executed the recorded `stage3-command.transcript` argv/env (`native-build --target aarch64-unknown-linux-gnu --backend llvm --runtime-bundle core-c-bootstrap --threads 1 --mode dynload --entry-closure src/app/cli/main.spl`) with private output, home and tmp under `/home/yoon/dev/stage3-direct-20261208/` and a **copy of the lane's warm `stage3-native-cache`** (not a cold build), in its own `systemd-run` scope (`MemoryMax=48G`, swap 0) with a MemAvailable < 6 GiB self-stop. It ran 12:08:45-17:39:51 KST, rc=0, peak 34.5 GB, artifact sha256 `6d4214e8b462d5c7ebe62fb60eb6cd6dc260cfb750ec54e687cf0fee1bcfd49d` (`--version`: `Simple v1.0.0-rc.1`). The script is kept as `/home/yoon/dev/stage3-direct-20261208/s3_direct_20261208.sh`. **Not run:** Stage 3 admission, provenance, sanity and receipt. So the self-build works on this pin, but row 880's sanctioned-admission half stays open until a sanctioned Stage 3 run (ideally at a release tip that also carries `#15360`/`#15365`/`#15388`, which would give their native confirmation).

### 2026-12-06 Follow-up Status

- **Landed on `release/1.0.0`:**
  - `#14627` (rows `896`, `899`): reduced seed interpreter `T?` per-binding `String` key churn and fixed same-module class construction resolution + `receiver_declared_optional` identity.
  - `#14629` (rows `898(c)`, `901`): prioritized builtin `rt_*` names ahead of user definitions / wrapped-array release checks and threaded `array_push_returns_header` across `linker/native_binary/result.rs` and `pipeline/lowering.rs`.
  - `#14657` (row `898(b)`): preserved local non-generic UFCS free-function return types in seed HIR lowering/inference so Cranelift boxes identically to the interpreter.
  - `#14679` (row `897`): handled `MatchCase` arm bodies and `HirStmtKind.Block` trailing values in pure-Simple twin MIR release walkers while keeping `MatchCase` overwrites scoped, updated `N3` loop-tail assertions, and released discarded else-less `if`/`if_chain` body values.
  - `#14691`: reconciled `doc/08_tracking/todo/todo_db.sdn` (`896`, `897`, `899`, `901` closed; `898(b)/(c)` marked fixed) and filed review follow-ups `924`–`927`.
  - `#14742` (row `900`, code + unit/parity): enforced by-value value-struct parameter semantics on lambdas across seed interpreter, seed HIR/MIR, and pure-Simple twin MIR.
- **Remaining tracked in `doc/08_tracking/todo/todo_db.sdn`:**
  - Row `880` (`blocked`, narrowed 2026-12-08): the `!` lowering / exit-1 verification half is done on a Stage 3-compiled binary (§ 6 item 1, unsanctioned direct self-build of pin `35861602ee8f`, sha256 `6d4214e8b462d5c7`). Still open: a sanctioned, admitted Stage 3 with receipts (§ 6 item 4; the exclusive-heavy memory gate refused while other sessions' native builds ran).
  - Row `900` (closed 2026-12-08): the four `lambda_value_struct_param_byval_matches_interpreter` programs and a struct-param copy/free loop, compiled by the Stage 3 compiler above, print the interpreter's output (`a=9 b=11 c=13 m=3`; `a=9 m=3:3 b=99 h=5:2`; `r=9 b=9`; `r=5 c=8 m=4`; `acc=11000 m=3:5:c r=40:41:c`) and run identically under `MALLOC_CHECK_=3 MALLOC_PERTURB_=165` (probes b01-b05 PASS). b01/b02 fail on a pre-`#14742` Stage 2 (e816c36e78f: `m=9`, `h=99`), so they discriminate.
  - Row `898(a)` (`open`): `r.push(x)` native alias vs interpreter copy (pending owner decision).
  - Rows `924`–`927` (`open`): review follow-ups from `#14627` / `#14629`.
