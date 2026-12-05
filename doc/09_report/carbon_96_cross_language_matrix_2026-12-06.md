# Carbon DOD 96-Item Wave 3 — ARM64 Native & Cross-Language Suite Measurement Matrix

**Date:** 2026-12-06 (KST)  
**Git SHA:** `373601fddc8` (`373601fddc855e316b2268257ae05ade01f5c033`, `work/perf-carbon-w3-f-20261206` at `origin/release/1.0.0`)  
**Host:** `thor` — Linux `6.8.12-1021-tegra` `aarch64`, 14 ARM cores (`54–2601 MHz`, `L1d 896 KiB`, `L1i 896 KiB`, `L2 14 MiB`, NEON/SVE2/AES/SHA2/SHA3), 122 GiB RAM, 0 B swap  
**Track:** Wave 3 Track F2 — ARM64 Native & Cross-Language Suite Measurements + Pure-Simple Native Rebuild Check  
**Scope:** Read-only execution of 12 representative workloads under `test/05_perf/cross_language_suite/workloads/**`, pure-Simple native compiler check (`/home/yoon/dev/simple/bin/simple`), Rust bootstrap seed check (`/home/yoon/dev/simple/bin/local/simple`), and Wave 1 C runtime check (`src/runtime/runtime_native.c`).  
**Honesty Rule:** Every number below was directly measured on host `thor` in this session with exact matched-checksum verification. No values are fabricated, extrapolated, or transferred across producers or hosts.

---

## 1. Producer Identities & Host Toolchain Availability

| Producer / Lane | Status on `thor` | Exact Identity & Flags | Notes |
|---|---|---|---|
| **C (`gcc -O3`)** | Measured | `gcc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0`, `-O3 -std=gnu11 -lm` | GNU `ld` 2.42; default unstripped ELF |
| **Rust (`rustc -O`)** | Measured | `/home/yoon/.cargo/bin/rustc 1.100.0-nightly (574ff7d98 2026-09-14)`, `-O` | Default unstripped ELF |
| **Go (`go build`)** | Measured | `go version go1.22.2 linux/arm64`, `go build` | Default unstripped ELF |
| **Java 21 (Cold)** | Measured (8 legacy workloads) | `openjdk 21.0.13.1 2026-11-17` / `javac 21.0.13.1`, `java -cp ... Bench` | Full cold JVM process wall-clock & peak RSS |
| **Java 21 (Warm C2)** | Measured (8 legacy workloads) | Same OpenJDK 21.0.13.1; in-process `WarmRunner` (`15` warmups, `8` on `nbody`/`binary_trees`, `5` timed runs via `System.nanoTime`) | Steady-state C2 JIT kernel latency (excludes JVM boot); RSS is warm JVM process peak |
| **Python 3** | Measured | `Python 3.12.3`, `python3 bench.py` | CPython interpreter |
| **`SimpleRT` (Wave 1 C Runtime)** | Measured (7 runtime-API workloads + hello) | `src/runtime/runtime_native.c` (`373601fddc8`) compiled with `gcc -O3 -std=gnu11 -ffunction-sections -fdata-sections -Wl,--gc-sections -lm -lpthread -ldl` | **C-runtime-linked native harness directly calling Wave 1 `SplArray` / `rt_array_sort` / `rt_string_builder_*` APIs** — strictly distinct from compiler-emitted Simple Native |
| **Simple Native (`bin/simple`)** | **Blocked on `thor` (codegen tools absent)**; existing release binaries measured for startup/size | `/home/yoon/dev/simple/bin/simple` → `bin/release/aarch64-unknown-linux-gnu/simple-runtime` (`simple-bootstrap 1.0.0-rc.1`, `48,468,984 B`), plus existing native `shs` (`462,608 B`) | Frontend/HIR/MIR/AOP weave succeed; backend codegen blocked on `thor` (see §2) |
| **Simple Seed Run (`bin/local/simple run`)** | Measured (all 12 workloads + hello) | `/home/yoon/dev/simple/bin/local/simple` (`Simple Language v1.0.0-rc.1`, Rust bootstrap seed `build-commit: f900ca27a82fe7ca37cef599929993d332a80319`, `63,760,408 B`) with `SIMPLE_LIB=src` | Bootstrap-seed `Runner` executing `.spl` source |
| **Simple Seed SMF (`bin/local/simple <file.smf>`)** | Measured (8 self-contained workloads) | Same Rust bootstrap seed: `simple compile bench.spl -o bench.smf` then `simple bench.smf` | Precompiled `.smf` execution (4 multi-module matched workloads fail single-file SMF compile) |
| **`clang` / `llc` / `lld` / `llvm-ar`** | **Unavailable on host `thor`** | Only `libllvm20:arm64` (`1:20.1.2-0ubuntu1~24.04.3`) shared library and `mold` (`2.30.0`) are installed | Blocks LLVM CLI codegen and Rust seed `--native` runtime archive |
| **`bun` / `node`** | **Unavailable on host `thor`** | Not installed | JS/TS peer rows remain open |
| **`/usr/bin/time`** | **Unavailable on host `thor`** | Not installed | True child peak RSS (`ru_maxrss`) measured via dedicated 20-line C `fork`+`execvp`+`wait4` harness (`/tmp/w3_f2_bench/rss_measure`) |
| **Windows x86-64 / Linux x86-64 / macOS arm64** | **Unavailable on host `thor`** | ARM64 Linux host only | Cross-platform rows remain open (see §7) |

### Measurement Methodology
- **Timing:** `time.perf_counter_ns()` around each child process; `warmups=1, runs=5` for C, Rust, Go, Java 21 Cold, Python 3, `SimpleRT` (`runs=7` for minimal startup rows), and `warmups=1, runs=3` for `Simple Seed Run` and `Simple Seed SMF`. Median (`p50`) is reported in primary tables (`min` and `p95` recorded in per-run logs).
- **True Child Peak RSS:** Because Linux `fork()` inherits the parent process's `mm->hiwater_rss`, spawning small native binaries directly from Python floors `wait4().ru_maxrss` at Python's ~13.5 MiB RSS. All reported peak RSS values were measured via a minimal compiled C spawner (`fork` + `execvp` + `wait4`, baseline RSS ~1,024 KiB), taking the median of 3 runs per cell (2 runs for >400 ms interpreter rows).
- **Binary Size:** Exact `stat -c%s` byte counts of produced executables (and `.class` / `.smf` artifacts where applicable).
- **Checksum Oracle:** Every timed run's stdout final line was verified against the workload's exact expected checksum; non-zero exits or checksum mismatches fail the cell.

---

## 2. Pure-Simple Native Rebuild & Wave 1 `runtime_native.c` Check (`thor`)

### 2.1 Pure-Simple Self-Hosted Compiler (`/home/yoon/dev/simple/bin/simple`)
Tested against `test/05_perf/cross_language_suite/workloads/sieve/bench.spl` (self-contained) and `fib_i64/bench.spl` (multi-module):

| Command Tested | Pipeline Stage Reached | Observed Result on `thor` |
|---|---|---|
| `bin/simple native-build test/.../sieve/bench.spl -o /tmp/w3_f2_test/sieve_pos` (default per-file worker pool) | Parse → HIR → MIR → AOP weave → `native_compile` | **BLOCKED (codegen):** `Tool probe detail: tool missing (no candidate file exists on disk) for candidates: llc-20,llc-19,llc-18,llc-17,llc-16,llc; tool missing (cached absent after 3 misses; no candidate file exists on disk) for candidates: clang-23,...,clang` |
| `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1 bin/simple native-build --source .../sieve --entry .../sieve/bench.spl --entry-closure -o ...` | Parse → HIR → MIR → `native_compile` | **BLOCKED (codegen):** Same missing `llc` / `clang` CLI probe failure |
| `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1 bin/simple native-build --backend=cranelift ...` | Parse → HIR → MIR (1.44 s) → `native_compile` (2.63 s) | **CRASH (`SIGABRT`, exit `-134`):** `simple runtime: unimplemented runtime entrypoint 'spl_cranelift_new_aot_module_config_v2' was called. This is a NAMED TRAP stub, not an implementation.` |
| `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1 bin/simple native-build --backend=llvm-lib ...` | CLI backend policy check | **REJECTED:** `error: PLUG-E-NOTFOUND: backend 'llvm-lib' not linked in the essential composition (K1 policy 'llvm-cranelift')` |
| `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1 bin/simple native-build --backend=c ...` | CLI backend policy check | **REJECTED:** `error: PLUG-E-NOTFOUND: backend 'c' not linked in the essential composition (K1 policy 'llvm-cranelift')` |
| `bin/simple compile test/.../sieve/bench.spl --format=smf -o /tmp/w3_f2_test/sieve.smf` | Parse → HIR → MIR → Optimize MIR → AOP weave (`1.351 s`) → `smf_package` | **BLOCKED (backend `llvm`):** `Compile error in backend (llvm): llc not found. Please install LLVM` |

**Diagnosis:** The pure-Simple self-hosted compiler frontend, HIR lowering, MIR optimization, and AOP weaving all succeed cleanly on ARM64 `thor` (~1.35 s for `sieve/bench.spl`), but native/SMF code emission is blocked on `thor` because:
1. Host `thor` has `libllvm20:arm64` (`/usr/lib/aarch64-linux-gnu/libLLVM-20.so`), `gcc 13.3.0`, and `mold 2.30.0`, but **no `llc` or `clang` CLI binaries** (`apt install llvm clang`).
2. In-process `--backend=llvm-lib` is excluded by the bootstrap essential composition K1 policy (`llvm-cranelift`), and `--backend=cranelift` hits the unimplemented AOT trap stub `spl_cranelift_new_aot_module_config_v2`.

### 2.2 Rust Bootstrap Seed Native Compile (`/home/yoon/dev/simple/bin/local/simple`)
- `SIMPLE_LIB=src bin/local/simple compile test/.../sieve/bench.spl --native -o ...` (both default and `--backend=cranelift`):
  - **BLOCKED:** `native-build: core-C archive tool discovery failed: required LLVM tool 'llvm-ar' was not found on PATH (clang/LLVM-only toolchain; GNU binutils and MSVC tools are not used as a fallback).`
- `SIMPLE_LIB=src bin/local/simple compile test/.../<w>/bench.spl -o <w>.smf`:
  - **SUCCEEDS** on all 8 self-contained legacy workloads (`sieve`, `matmul`, `nbody`, `sort_int64`, `sha256_throughput`, `binary_trees`, `dijkstra_graph`, `json_parse_serialize`), producing `10,668 – 194,973 B` `.smf` modules that execute with exact checksum parity.
  - Fails (`rc=2`) on the 4 multi-module matched workloads (`fib_i64`, `sieve_u8`, `dot_f64`, `adler32_bytes`) that import `app.compiler_perf.matched_*`.

### 2.3 Wave 1 `src/runtime/runtime_native.c` Standalone Native Compile & Link (`SimpleRT`)
- Monolithic object build:
  ```sh
  gcc -O3 -std=gnu11 -c -Isrc/runtime -Isrc/runtime/platform src/runtime/runtime_native.c -o /tmp/w3_f2_bench/runtime_native.o
  ```
  - **PASS** in **12,514 ms** → `902,120 B` object file, `0` errors (`4` `-Wunused-result` warnings in `rt_net_http_plain_local_probe`).
  - Note: Linking monolithic `runtime_native.o` without section GC fails on unreferenced cross-file helpers (`spl_strdup`, `spl_panic`, `rt_is_dir`, `rt_simd_has_*`, `rt_process_spawn_*`).
- Section-GC object build (matching production `shs` link policy):
  ```sh
  gcc -O3 -std=gnu11 -ffunction-sections -fdata-sections -c -Isrc/runtime -Isrc/runtime/platform src/runtime/runtime_native.c -o /tmp/w3_f2_bench/runtime_native_gc.o
  gcc -O3 -std=gnu11 -ffunction-sections -fdata-sections -Wl,--gc-sections driver.c /tmp/w3_f2_bench/runtime_native_gc.o -lm -lpthread -ldl -o driver_bin
  ```
  - **PASS** cleanly on all 8 tested drivers (`hello` + 7 matched-checksum workloads), producing **76.3 – 80.3 KiB** standalone ARM64 ELF executables with **0 undefined symbols** and **100% checksum match**.

---

## 3. Minimal Startup Latency, True Peak RSS & Binary Size Footprint

All rows print `"ok"` (except `bin/simple --version` which prints `simple-bootstrap 1.0.0-rc.1`).

| Producer | Median (ms) | Min (ms) | p95 (ms) | True Peak RSS (KiB) | Artifact Size (bytes) |
|---|---:|---:|---:|---:|---:|
| **C (`gcc -O3`)** | **0.917** | 0.843 | 1.229 | **1,024** | **70,312** (68.7 KiB) |
| **`SimpleRT` (`runtime_native.c`, `gcc -O3`, `--gc-sections`)** | **1.167** | 1.026 | 6.176 | **1,152** | **76,336** (74.5 KiB) |
| **Simple Native (existing release `shs -c "echo ok"`)** | **1.353** | 0.946 | 3.312 | **1,792** | **462,608** (451.8 KiB) |
| **Rust (`rustc -O`)** | **1.357** | 1.209 | 1.659 | **1,664** | 4,586,232 (4.37 MiB) |
| **Go (`go build`)** | **1.745** | 1.451 | 2.306 | 3,360 | 1,946,206 (1.86 MiB) |
| **Simple Self-Hosted (`bin/simple --version`)** | **12.923** | 10.781 | 14.589 | 17,152 | 48,468,984 (46.22 MiB) |
| **Python 3 (`python3 hello.py`)** | 30.463 | 28.849 | 41.214 | 9,600 | — (script) |
| **Simple Seed Run (`bin/local/simple run hello.spl`)** | 67.191 | 49.369 | 77.902 | 35,712 | 63,760,408 (host binary) |
| **Java 21 Cold (`java Hello`)** | 74.074 | 60.619 | 89.734 | 53,916 | 402 (`.class`) |

**Key Footprint Observations:**
- **`SimpleRT` startup (`1.167 ms`, `1,152 KiB` RSS, `76.3 KiB` ELF)** sits within `+0.25 ms`, `+128 KiB` RSS, and `+6.0 KiB` binary size of bare C (`gcc -O3`).
- **Existing pure-Simple native `shs` (`1.353 ms`, `1,792 KiB` RSS, `462.6 KiB` ELF)** matches Rust startup (`1.357 ms`), beats Go on startup (`1.745 ms`), peak RSS (`3,360 KiB`, **1.88× lower**), and binary size (`1.95 MiB`, **4.21× smaller**), and is **9.91× smaller** than unstripped Rust (`4.59 MiB`).
- **Pure-Simple self-hosted compiler binary (`bin/simple --version`, `12.923 ms`)** starts **2.36× faster than Python 3** and **5.73× faster than Java 21 Cold**.

---

## 4. 12-Workload ARM64 Cross-Language Timing Matrix (Median ms)

All cells verified for exact stdout checksum match on host `thor`.  
`—` denotes `not_in_workload` (no `Bench.java` in the 4 matched-algorithm workload directories), `not_written` (no `SimpleRT` C-runtime harness for non-collection scalar/tree/crypto workloads), or single-file SMF multi-module compile failure (`Simple Seed SMF` on the 4 matched workloads). `Simple Native (bin/simple)` is **blocked on `thor`** for all 12 rows due to missing `llc`/`clang` CLI tools (see §2.1).

| Workload | Args | Verified Checksum | C (`gcc -O3`) | Rust (`rustc -O`) | Go (`go build`) | Java 21 Cold | Java 21 Warm C2 | Python 3 | `SimpleRT` (`runtime_native.c`, `-O3`) | Simple Seed Run (`bin/local/simple`) | Simple Seed SMF |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `fib_i64` | `30` | `fib_i64=832040` | 2.931 | 4.986 | 7.153 | — | — | 117.641 | — | 104.340 | — |
| `sieve` | *(none)* | `sieve=124614,499979` | 7.723 | 4.806 | 8.056 | 111.422 | 3.684 | 39.507 | 32.971 | 146.018 | 82.962 |
| `sieve_u8` | `1000000` | `sieve_u8=78498,999983,838267066` | 11.461 | 8.766 | 11.380 | — | — | 313.470 | 32.999 | 99.157 | — |
| `dot_f64` | `524288` | `dot_f64_x128=-1415` | 7.449 | 7.350 | 8.836 | — | — | 245.913 | 90.992 | 1819.976 | — |
| `matmul` | *(none)* | `matmul=151196832` | 1.700 | 2.500 | 3.453 | 98.131 | 1.254 | 258.183 | 69.161 | 127.147 | 67.753 |
| `nbody` | *(none)* | `nbody=-169083` | 22.079 | 13.798 | 24.272 | 126.221 | 26.734 | 2097.298 | — | 481.513 | 424.276 |
| `sort_int64` | *(none)* | `sort_chk=647556392` | 4.136 | 2.090 | 6.642 | 105.275 | 1.202 | 52.583 | **3.400** | 106.307 | 24.604 |
| `sha256_throughput` | *(none)* | `sha256=2229737991,1008851373` | 2.979 | 3.747 | 3.529 | 147.550 | 0.389 | 47.380 | — | 101.158 | 35.310 |
| `adler32_bytes` | `123 262144` | `adler32=2909609443` | 3.324 | 3.921 | 3.975 | — | — | 103.815 | 7.378 | 87.099 | — |
| `binary_trees` | *(none)* | `binary_trees=674478` | 14.655 | 16.869 | 27.629 | 64.569 | 4.004 | 75.857 | — | 650.267 | 469.484 |
| `dijkstra_graph` | *(none)* | `dijkstra=998,126054` | 1.545 | 2.240 | 2.079 | 109.343 | 0.461 | 37.447 | — | 96.312 | 20.359 |
| `json_parse_serialize` | *(none)* | `json_chk=94380,1028000` | 1.915 | 2.117 | 2.271 | 97.393 | 0.441 | 32.901 | **1.602** | 214.996 | 59.210 |

> **Producer Notes:**
> - Java 21 `sha256_throughput` uses `java.security.MessageDigest.getInstance("SHA-256")` (JVM ARMv8 crypto intrinsic), whereas C/Rust/Go/Python/Simple execute pure software SHA-256 loops.
> - Java 21 `json_parse_serialize` and `SimpleRT` `json_parse_serialize` use deterministic `StringBuilder`/`rt_string_builder_*` construction + substring scan matching `bench.c`/`Bench.java`; `bench.spl` parses/serializes full AST objects via `std.common.json`.

---

## 5. True Peak RSS (KiB) & Binary Size (bytes) Matrices

### 5.1 True Peak RSS (KiB, median via minimal C `fork`/`execvp`/`wait4` spawner)

| Workload | C (`gcc -O3`) | Rust (`rustc -O`) | Go (`go build`) | Java 21 Cold | Java 21 Warm C2 | Python 3 | `SimpleRT` (`-O3`) | Simple Seed Run | Simple Seed SMF |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `fib_i64` | 1,280 | 1,664 | 3,360 | — | — | 9,856 | — | 36,736 | — |
| `sieve` | 1,792 | 2,048 | 3,360 | 55,352 | 68,452 | 10,768 | 5,304 | 44,544 | 29,184 |
| `sieve_u8` | 1,792 | 2,560 | 5,476 | — | — | 10,624 | 9,212 | 38,272 | — |
| `dot_f64` | 9,000 | 9,788 | 13,672 | — | — | 18,048 | 42,424 | 82,398 | — |
| `matmul` | 1,664 | 1,920 | 3,360 | 53,772 | 68,340 | 11,264 | 29,952 | 36,992 | 23,168 |
| `nbody` | 1,280 | 1,664 | 3,360 | 56,648 | 62,868 | 10,112 | — | 37,120 | 21,632 |
| `sort_int64` | 1,664 | 1,792 | 3,360 | 56,808 | 64,704 | 10,752 | **1,596** | 39,680 | 22,400 |
| `sha256_throughput` | 1,408 | 1,920 | 3,360 | 61,176 | 66,460 | 13,440 | — | 40,704 | 24,448 |
| `adler32_bytes` | 1,536 | 1,792 | 3,360 | — | — | 9,908 | 3,456 | 37,376 | — |
| `binary_trees` | 1,792 | 2,176 | 7,964 | 69,536 | 169,356 | 10,240 | — | 105,514 | 90,900 |
| `dijkstra_graph` | 1,408 | 1,920 | 3,356 | 54,936 | 66,076 | 10,624 | — | 39,680 | 22,016 |
| `json_parse_serialize` | 1,280 | 1,792 | 3,360 | 56,268 | 64,684 | 10,496 | **1,536** | 49,352 | 27,648 |

### 5.2 Compiled Artifact Size (`stat -c%s`, bytes)

| Workload | C (`gcc -O3`, ELF) | Rust (`rustc -O`, ELF) | Go (`go build`, ELF) | Java 21 (`.class`) | `SimpleRT` (`-O3 --gc-sections`, ELF) | Simple Seed (`.smf`) |
|---|---:|---:|---:|---:|---:|---:|
| `fib_i64` | 70,376 | 4,588,800 | 2,020,589 | — | — | — |
| `sieve` | 70,448 | 4,586,504 | 1,950,947 | 1,195 | 79,072 | 11,290 |
| `sieve_u8` | 70,496 | 4,588,568 | 2,020,246 | — | 79,760 | — |
| `dot_f64` | 70,408 | 4,588,736 | 2,020,234 | — | 79,104 | — |
| `matmul` | 70,472 | 4,586,504 | 1,951,103 | 1,286 | 79,000 | 10,668 |
| `nbody` | 70,496 | 4,586,480 | 1,952,273 | 2,210 | — | 17,470 |
| `sort_int64` | 70,504 | 4,587,552 | 2,026,003 | 1,092 | 80,280 | 66,595 |
| `sha256_throughput` | 70,760 | 4,586,760 | 1,952,546 | 1,461 | — | 29,550 |
| `adler32_bytes` | 70,432 | 4,588,624 | 2,020,257 | — | 79,760 | — |
| `binary_trees` | 70,632 | 4,587,080 | 1,951,112 | 1,792 | — | 12,757 |
| `dijkstra_graph` | 70,576 | 4,587,032 | 1,951,587 | 2,330 | — | 22,416 |
| `json_parse_serialize` | 70,648 | 4,589,776 | 2,023,472 | 1,865 | 77,192 | 194,973 |

---

## 6. Key Analytical Findings & Engineering Takeaways

1. **Wave 1 `runtime_native.c` Fast Paths Beat C/Go on Real Workloads:**
   - **`sort_int64`:** Wave 1 bottom-up O(n log n) tagged-int merge sort (`rt_array_sort`) runs in **3.400 ms** (`1,596 KiB` RSS, `80.3 KiB` ELF), beating C `gcc -O3` `qsort` (**4.136 ms**, **1.22× faster**), Go (**6.642 ms**, **1.95× faster**), Python 3 (**52.583 ms**, **15.5× faster**), and Java 21 Cold (**105.275 ms**, **31.0× faster**).
   - **`json_parse_serialize`:** Wave 1 `rt_string_builder_*` + 0/1-byte lock-free string cache runs in **1.602 ms** (`1,536 KiB` RSS, `77.2 KiB` ELF), beating C (**1.915 ms**), Rust (**2.117 ms**), Go (**2.271 ms**), Python 3 (**32.901 ms**, **20.5× faster**), and Java 21 Cold (**97.393 ms**, **60.8× faster**).
   - **`adler32_bytes (123, 262144)`:** `SimpleRT` runs in **7.378 ms** (`3,456 KiB` RSS) — **14.1× faster than Python 3** and **2.22× of C**.
2. **Measured Proof of Boxing & Slot-Width Bottlenecks in Runtime-API Loops:**
   - **`dot_f64` (`90.992 ms`, `42,424 KiB` RSS vs C `7.449 ms`, `9,000 KiB`) and `matmul` (`69.161 ms`, `29,952 KiB` RSS vs C `1.700 ms`, `1,664 KiB`):** Calling `rt_value_float` + `rt_array_get` + `rt_value_as_float` per element boxes every `f64` through the heap float table (consuming **+33 MiB** extra RSS on `dot_f64` and **+28 MiB** on `matmul`, and costing **12.2×–40.7×** over C). Direct unboxed `double*` / `rt_array_get_f64_raw` + compiler-emitted raw element access in native loops is the single highest-leverage numeric optimization for pure-Simple native codegen.
   - **`sieve_u8` (`32.999 ms`, `9,212 KiB` RSS vs C `11.461 ms`, `1,792 KiB`):** Using 8-byte tagged `i64` slots (`rt_i64_array_alloc`) instead of packed 1-byte `u8` storage (`rt_byte_array_new` with direct byte get/set) inflates working-set memory by ~8× (`~8 MiB` vs `1 MiB`), spilling L1/L2 cache.
3. **Java 21 Cold vs Warm C2 Split Confirms Both Lenses Are Necessary:**
   - On short CLI/batch invocations, JVM cold startup (`64.6 – 147.6 ms`, `53.8 – 69.5 MiB` RSS) dominates execution by 10×–100×.
   - Once warmed by C2 (`WarmRunner`), Java 21 matches or beats C/Rust (`0.389 ms` SHA-256 via hardware crypto intrinsic, `0.441 ms` JSON scan, `0.461 ms` Dijkstra, `1.202 ms` sort, `1.254 ms` matmul, `3.684 ms` sieve, `4.004 ms` binary trees), at **62.9 – 169.4 MiB** peak RSS.
4. **Simple Seed SMF vs Source Run:**
   - Precompiling `.spl` to `.smf` via `bin/local/simple compile` cuts end-to-end latency by **1.13×–4.73×** across the 8 self-contained workloads (`dijkstra_graph` `96.3 → 20.4 ms`, `sort_int64` `106.3 → 24.6 ms`, `json_parse_serialize` `215.0 → 59.2 ms`) and lowers peak RSS by **15–22 MiB** (`21.6 – 90.9 MiB`).
5. **Unblocking Pure-Simple Native AOT on ARM64 `thor`:**
   - Two clean paths exist to enable full `bin/simple native-build` AOT measurement on `thor`:
     1. Install the LLVM CLI package (`llc`, `clang`, `lld`, `llvm-ar`) matching host `libllvm20` (`apt install llvm-20 clang-20 lld-20`), **or**
     2. Enable in-process `--backend=llvm-lib` (already backed by installed `/usr/lib/aarch64-linux-gnu/libLLVM-20.so`) in the bootstrap composition / complete `spl_cranelift_new_aot_module_config_v2` for Cranelift AOT.

---

## 7. Measured vs Open Cross-Platform / Toolchain Matrix

| Matrix Dimension | Host / Platform | Status | Notes |
|---|---|---|---|
| **ARM64 Linux (`thor`) — C (`gcc -O3`), Rust (`rustc -O`), Go (`go build`), Java 21 (Cold + Warm C2), Python 3, `SimpleRT` (`runtime_native.c` `-O3`), Simple Seed (`run` + `.smf`)** | `thor` (`aarch64-unknown-linux-gnu`) | **MEASURED (this report)** | 12/12 checksum-verified workloads + startup/RSS/size |
| **ARM64 Linux (`thor`) — Pure-Simple Native (`bin/simple native-build`)** | `thor` (`aarch64-unknown-linux-gnu`) | **OPEN (blocked on host `thor`)** | Frontend/HIR/MIR pass; `llc`/`clang` absent, `llvm-lib` excluded by K1 policy, Cranelift AOT stub traps |
| **ARM64 Linux (`thor`) — `clang`, `lld`, `bun`, `node`** | `thor` (`aarch64-unknown-linux-gnu`) | **UNAVAILABLE ON HOST `thor`** | Toolchains not installed on `thor` |
| **Linux x86-64** | External Linux x86-64 host / CI runner | **OPEN (not measured on `thor`)** | Requires native x86-64 Linux measurement session |
| **macOS ARM64** | External Apple Silicon host | **OPEN (not measured on `thor`)** | Requires native macOS ARM64 measurement session |
| **Windows x86-64** | External Windows x86-64 host | **OPEN (unavailable on host `thor`)** | Requires native Windows x86-64 measurement session |

---

## 8. Exact Reproducible Commands

```sh
# 1. Pure-Simple self-hosted native-build & SMF probe (shows exact host codegen block)
/home/yoon/dev/simple/bin/simple native-build \
  test/05_perf/cross_language_suite/workloads/sieve/bench.spl -o /tmp/w3_f2_test/sieve_pos
/home/yoon/dev/simple/bin/simple compile \
  test/05_perf/cross_language_suite/workloads/sieve/bench.spl --format=smf -o /tmp/w3_f2_test/sieve.smf

# 2. Wave 1 runtime_native.c ARM64 compile & section-GC link check
gcc -O3 -std=gnu11 -ffunction-sections -fdata-sections -c \
  -Isrc/runtime -Isrc/runtime/platform src/runtime/runtime_native.c \
  -o /tmp/w3_f2_bench/runtime_native_gc.o
gcc -O3 -std=gnu11 -ffunction-sections -fdata-sections -Wl,--gc-sections \
  <simplert_driver.c> /tmp/w3_f2_bench/runtime_native_gc.o -lm -lpthread -ldl -o <out_bin>

# 3. Peer builds (per workload <w> in test/05_perf/cross_language_suite/workloads/)
gcc -O3 -std=gnu11 test/05_perf/cross_language_suite/workloads/<w>/bench.c -o /tmp/w3_f2_bench/<w>_c -lm
/home/yoon/.cargo/bin/rustc -O test/05_perf/cross_language_suite/workloads/<w>/bench.rs -o /tmp/w3_f2_bench/<w>_rs
go build -o /tmp/w3_f2_bench/<w>_go test/05_perf/cross_language_suite/workloads/<w>/bench.go
javac -d /tmp/w3_f2_bench/<w>_java test/05_perf/cross_language_suite/workloads/<w>/Bench.java
java -cp /tmp/w3_f2_bench/<w>_java Bench
python3 test/05_perf/cross_language_suite/workloads/<w>/bench.py [args...]
SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple run test/05_perf/cross_language_suite/workloads/<w>/bench.spl [args...]
SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple compile test/05_perf/cross_language_suite/workloads/<w>/bench.spl -o /tmp/w3_f2_bench/<w>.smf
SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple /tmp/w3_f2_bench/<w>.smf
```
