# ARM64 Cross-Language Compiler & Linker Performance Matrix (2026-12-03)

## 1. Executive Summary

This report presents a live, end-to-end **quiet-host** ARM64 (`aarch64-unknown-linux-gnu`) build-time, runtime-performance, binary/class-size, and peak-RSS matrix comparing **all 5 languages** — **Simple** (LLVM 23.1.1 & Cranelift backends; `P3B` self-hosted and `phase2-runtime-capsule` producers), **C (Clang 23.1.1)**, **Rust (`rustc 1.100.0-nightly`)**, **Go (`go1.22.2`)**, and **Java 21 (`OpenJDK 21.0.13.1`, cold JVM + warmed C2 JIT)** — across optimization, debug info, Spy/XRay instrumentation, LTO, and **all 4 linkers** (`simple` internal ELF linker, `mold 2.30.0`, `lld 23.1.1`, GNU `ld 2.42`).

Every single executable target built across **all 72 built & timed matrix cells** (`70 PASS` + `2 UNSUPPORTED*` silent-ignore `--lto` builds: **14 Clang**, **15 Rust**, **7 Go**, **5 Java 21**, **12+2 Simple `P3B` LLVM**, **7 Simple `Capsule` LLVM**, **10 Simple `Capsule` Cranelift**) was executed over **5 paired interleaved rounds** (`360/360` timed runs) on a quiet host (`loadavg 3.35–4.05`, `116 GiB` free RAM, zero background `task-1865` load) using a `vfork`+`wait4` C timing/RSS harness and verified to emit the exact same non-constant-foldable checksum: **`CHECKSUM=1379618796`** (`argc=2`, `seed=1371`), plus **`72/72` exact `CHECKSUM=90660334`** (`argc=3`, `seed=1388`) non-DCE verification.

Key quiet-host headline results (`prod` / `-O3` / default opt):
- **Java 21 (`HotSpot C2`, warmed steady-state in-JVM, 5w+5m)**: **28.99 ms** median kernel (`27.85–29.49 ms`, in-process steady state after 5 warmup rounds; compare to **C `-O3` warmed in-process reference: `34.43 ms`** once Linux `schedutil` reaches `2,601 MHz`), `3.4 KB (.class)`, `97,964 KB` JVM RSS.
- **Go 1.22.2 (`gc`, default opt, internal `go link`)**: **57.74 ms** median (`57.30–60.60 ms`), `1.86 MB` (`1.25 MB` stripped `-s -w` at **58.92 ms**, `7,668 KB` RSS), **`158.1–222.9 ms` warm build** (`4,759–4,961 ms` cold `-p 1` stdlib build).
- **Rust (`rustc 1.100`, `-O3`, `lld` / `mold`)**: **58.42 ms** median (`lto=thin, lld`, `291.8 KB`, `3,572 KB` RSS); **58.58 ms** (`lto=off, lld`, `309.1 KB`, `297.4 / 143.5 ms` build); **59.60 ms** (`lto=off, mold`, `305.1 KB`, `292.6 / 142.2 ms` build); **58.85 ms** (`lto=thin, mold`, `292.9 KB`).
- **C (Clang 23.1.1, `-O3`, `mold` / `lld`)**: **62.32–64.72 ms** single-process CLI median (`lld` stripped: **63.48 ms** `[62.39–65.25 ms]`, `131.2 / 137.7 ms` build; `mold` stripped: **64.72 ms** `[61.97–66.08 ms]`, **`121.8 / 119.0 ms` build**), **`6.4 KB`**, **`2,908–2,912 KB`** RSS.
- **Simple `P3B` (LLVM 23.1.1, `prod/O3`, `mold` / `lld`)**: **116.17 ms** median (`mold`, `[115.30–119.64 ms]`, `42.5 KB`, `phase=link 117–160 ms`), **117.78 ms** (`lld`, `[116.70–120.89 ms]`, **`33.6 KB`**, `5,376 KB` RSS) — **1.83× Clang `-O3`**, **1.98× Rust `-O3`**, **2.01× Go 1.22**, **12% faster than Cold Java 21 JVM (`132.01 ms`)** at **11× lower RSS**, and **3.94× faster than Simple `dev/none`**.
- **Java 21 (Cold JVM CLI process `java Bench bench`, C1+C2 tiered JIT)**: **132.01 ms** median (`119.99–143.86 ms`), `3.4 KB (.class)`, **`59,828 KB` RSS**, `597.1 / 637.2 ms` `javac` build. (`-XX:TieredStopAtLevel=1` C1 only: **136.60 ms**; `-Xint` interpreter: **879.64 ms**.)
- **Simple `Capsule` (LLVM 23.1.1, `prod/O3`, `lld` / `mold` / `simple` internal)**: **133.73–134.57 ms** median (`lld`: **134.10 ms**, **`31.1 KB`**, **`1,269.5 ms` cold / `1,122.9 ms` warm**, `link=106–107 ms`; `mold`: **134.57 ms**, `40.1 KB`, **`1,216.5 ms` cold**, `link=107–151 ms`; `simple` internal: **133.73 ms**, `42.6 KB`, `2,850.4 / 2,845.7 ms`, `link=1,252–1,263 ms`) — matches Cold Java 21 JVM at **11× lower RSS** and **12× faster host compile** than `P3B`.
- **Simple `Capsule` (Cranelift, `prod/O2`, `mold` / `lld` / `simple` internal)**: **152.71–154.01 ms** median (`mold`: **153.63 ms**, `41.2 KB`, `1,584.5 / 1,604.9 ms`, `link=152–158 ms`; `lld`: **154.01 ms**, **`32.9 KB`**, `1,608.6 / 1,645.2 ms`, `link=157–171 ms`; `simple` internal: **152.71 ms**, `44.3 KB`, `2,715.9 / 2,571.4 ms`, `link=1,243–1,255 ms`) — **3.50× faster than Cranelift `dev/none` (`538.59 ms`)**.

---

## 2. Environment, Toolchain Inventory & Quiet-Host Methodology

### 2.1 Host Hardware, OS & Frequency Governor
- **Host / Kernel**: `Linux thor 6.8.12-1021-tegra #1 SMP PREEMPT Thu Aug 6 21:56:04 PDT 2026 aarch64`
- **CPU**: 14-core ARM64 (`aarch64`, 1 thread/core, single cluster, NUMA node 0)
- **CPU Frequency Governor**: Linux `schedutil` (`972 MHz` min -> `2,601 MHz` max; see §6.1 for how short-process `schedutil` ramp explains single-process CLI vs warmed in-process timings)
- **Memory**: `122 GiB` RAM (`116 GiB` available, `6.2 GiB` used), `0 B` swap

### 2.2 Quiet-Host Measurement Conditions (Updated from Prior Loaded Run)
Unlike the earlier snapshot taken under heavy `task-1865` bootstrap load (`loadavg 16–22`, `~88 GiB` resident), **every single cell in this updated report was freshly rebuilt and re-measured on a quiet host** with zero competing compiler jobs:
- Observed host load average during the 5 paired interleaved rounds: **`3.35 / 4.18 / 4.32`** (`1/707` runnable) before -> **`4.04 / 4.22 / 4.32`** (`2/709` runnable) after.
- All builds executed strictly single-process (`--threads 1` for Simple, `-C codegen-units=1` for Rust, `-p 1` for Go, sequential single-TU for Clang/`javac`) with zero concurrent build load.
- All 72 built targets ran in **5 paired, interleaved rounds** (alternating forward/reverse order across rounds) via `/tmp/arm64-perf-matrix-g2/measure_one` (`vfork`+`wait4`), yielding tight `[min, max]` spreads (~1–4% jitter vs ~2× spikes on the prior loaded run).
- All Simple builds used numeric `SIMPLE_CACHE_MAX_BYTES=214748364800` (200 GiB) and per-case isolated `--cache-dir`, `XDG_CACHE_HOME`, and repo frontend cache directories so every cold build was genuinely cold and every warm build hit populated caches cleanly.

### 2.3 Toolchain & Capability Inventory

| Tool / Component | Version / Binary | Availability & Notes |
|---|---|---|
| `clang` / `clang++` | `clang version 23.1.1 (6dfe1677ab8dffbc6ec13d53a1e0215d75147689)`, `aarch64-unknown-linux-gnu` | **AVAILABLE** (`$LLVM_SYS_231_PREFIX/bin/clang`); `-O0..-O3`, `-g`, `-s`, `-fxray-instrument`, `-flto=thin\|full` (**`lld` only** — `LLVMgold.so` not shipped for `mold`/`ld`) |
| `rustc` | `rustc 1.100.0-nightly (574ff7d98 2026-09-14)` | **AVAILABLE**; `-C opt-level=0..3`, `-C debuginfo=0\|2`, `-C strip=symbols`, `-C lto=thin\|fat` (works with **`lld`, `mold`, and `ld`** since `rustc` runs LLVM LTO internally), `-C incremental=<dir>` |
| `rustc` Cranelift / XRay | N/A | **UNAVAILABLE** (`rustc-codegen-cranelift` not in sysroot; no ARM64 XRay flag in `rustc`) |
| `go` | `go version go1.22.2 linux/arm64` (`/usr/bin/go`) | **AVAILABLE**; internal `go tool link` (default & `-ldflags="-s -w"`), unoptimized debug (`-gcflags="all=-N -l"`), external linking (`-linkmode=external`) with **`mold`**, **`lld`**, and **`ld`** |
| `java` / `javac` | `openjdk 21.0.13.1` (`2026-11-17`, OpenJDK 64-Bit Server VM, mixed mode, sharing) | **AVAILABLE** (`/usr/bin/java`, `/usr/bin/javac`); default & `-g` bytecode compile; tiered C1+C2 JIT (cold & warmed steady-state), `-XX:TieredStopAtLevel=1` (C1 only), `-Xint` (interpreter) |
| `mold` | `mold 2.30.0 (compatible with GNU ld)` (`/usr/bin/mold`) | **AVAILABLE**; verified in `.comment` across **Simple (`P3B` LLVM, `Capsule` LLVM, `Capsule` Cranelift), C (Clang), Rust, and Go**! Fails Clang LTO (`LLVMgold.so` missing) |
| `ld.lld` | `LLD 23.1.1 (6dfe1677ab8dffbc6ec13d53a1e0215d75147689)` | **AVAILABLE** (`$LLVM_SYS_231_PREFIX/bin/ld.lld`); supports native Clang ThinLTO & FullLTO; smallest stripped Simple/C binaries |
| `ld` (`ld.bfd`) | `GNU ld (GNU Binutils for Ubuntu) 2.42` (`/usr/bin/ld`) | **AVAILABLE**; 64 KB ARM64 segment padding (`66.1–66.2 KB` stripped binaries); fails Clang LTO (`LLVMgold.so` missing) |
| `measure_one` | Custom C `vfork`+`wait4` harness (`/tmp/arm64-perf-matrix-g2/measure_one`) | **AVAILABLE**; measures kernel `rusage.ru_maxrss` (KiB) and `CLOCK_MONOTONIC` wall time with zero Python fork-RSS contamination |
| Simple `P3B` | `simple-bootstrap 1.0.0-rc.1` (`47 MB`, `phase3-b/simple`, `core-c-bootstrap`) | **AVAILABLE** for `--backend=llvm` (`lld`, `mold`, `ld`, `--xray` on `dev/none` and `dev/O3`); `--backend=cranelift` fails (trap stubs); `SIMPLE_LINKER=internal` panics (`bounds_check index=4 len=4`) |
| Simple `Capsule` | `simple-bootstrap 1.0.0-rc.1` (`182 MB`, `phase2-runtime-capsule/.../simple`) | **AVAILABLE** for BOTH `--backend=llvm` AND `--backend=cranelift` across **`lld`, `mold`, `ld`, and `simple (internal)`** (`prod` mode) |

### 2.4 Simple CLI Flag & Linker Capabilities Verified Live
- **Linkers (`SIMPLE_LINKER`)**:
  - `SIMPLE_LINKER=mold`: **PASSES across all 3 Simple producers/backends** (`P3B` LLVM, `Capsule` LLVM including `--xray`, and `Capsule` Cranelift for both `dev` and `prod`!). Every binary verified with `readelf -p .comment` -> `mold 2.30.0 (compatible with GNU ld)`.
  - `SIMPLE_LINKER=lld`: **PASSES** across all 3 Simple producers/backends; smallest stripped binaries (`31.1–33.6 KB`).
  - `SIMPLE_LINKER=ld`: **PASSES** across all 3 Simple producers/backends (`66.2 KB` stripped).
  - `SIMPLE_LINKER=internal`: **PASSES** on `Capsule` `prod` mode (LLVM `42.6 KB`, Cranelift `44.3 KB`); rejects `dev` (`internal engine: unsupported config field 'debug'`); panics on `P3B` (`PANIC: bounds_check intrinsic index=4 len=4`).
- **Profiles, Opt, Debug, Spy/XRay, LTO**:
  - `--profile=prod --debug` and `--profile=prod --xray` are rejected (`TARGET-PROFILE-E-CONFLICT`).
  - `--backend=cranelift --xray` is rejected (`XRAY-E-UNSUPPORTED-TARGET`).
  - **New finding on `Capsule` LLVM `dev/O3 + --xray`**: `P3B` honors `--opt-level=aggressive` alongside `--profile=dev --debug --xray` (`117.40 ms`), whereas older `Capsule` LLVM ignores `--opt-level=aggressive` in that combination and emits `-O0`-speed code (`561.56 ms`).
  - **LTO**: Still **UNSUPPORTED** in `native-build`; positional `--lto=thin|full` is silently ignored on `P3B` (byte-identical SHA-256 `fba27122428660a1`, `33.6 KB`).

---

## 3. Benchmark Workload & Verification

### 3.1 Workload Specification (`perf_kernel`)
All 5 languages implement the exact same three-kernel deterministic 64-bit integer workload with `seed = 1337 + argc * 17` (runtime argument-driven, preventing constant folding / DCE) and all intermediate arithmetic masked to 30/31 bits (`0x3FFFFFFF` / `0x7FFFFFFF`) so signed 64-bit arithmetic never overflows:
1. **`kernel_sieve(250_000, seed)`**: Sieve of Eratosthenes over a 250,000-element `i64` array + prime count + per-prime `mix_step` helper calls.
2. **`kernel_lcg(20_000_000, seed ^ c1)`**: 20,000,000-iteration integer LCG with 4-way branch dispatch (`state & 3`).
3. **`kernel_array(262_144, 8, seed ^ c2)`**: 262,144-element (`2 MiB` raw `i64`) array initialization + 8 passes of strided read-modify-write (`stride = (p_iter * 131 + 17) & mask`) + final `mix_step` fold.
4. **Final reduction**: `total = (c1 ^ (c2 * 3) ^ (c3 * 5)) & 0x7FFFFFFF`, printed as `CHECKSUM=<total>`.
   - Note for Java: `String[] args` excludes `argv[0]`, so `Bench.java` sets `argc = args.length + 1` (matching C/Rust/Go/Simple where `./bin bench` yields `argc=2`).

### 3.2 Non-DCE & Determinism Verification
- **`argc=2` (`seed=1371`)**: **`CHECKSUM=1379618796`** across **all 72/72 built targets** (**360/360** paired interleaved runs).
- **`argc=3` (`seed=1388`)**: **`CHECKSUM=90660334`** across **all 72/72 built targets** (100% live runtime dependence verified in Simple, C, Rust, Go, and Java cold/warm/C1/`-Xint`).

<details>
<summary>Exact Benchmark Sources (Simple, Go, Java; C & Rust in /tmp/arm64-perf-matrix-g2/src/)</summary>

- **Simple**: `/tmp/arm64-perf-matrix-g2/spl_repo/src/bench.spl` (unchanged from prior matrix; `i64` + dynamic `[i64]`).
- **C**: `/tmp/arm64-perf-matrix-g2/src/bench.c` (`int64_t` + `malloc`/`free`).
- **Rust**: `/tmp/arm64-perf-matrix-g2/src/bench.rs` (`i64` + `Vec<i64>`).
- **Go**: `/tmp/arm64-perf-matrix-g2/go_src/bench.go` (`int64` + `make([]int64, ...)` + `len(os.Args)`).
- **Java**: `/tmp/arm64-perf-matrix-g2/java_src/Bench.java` (`long` + `new long[...]` + `argc = args.length + 1L`; `--warm` mode runs 5 warmup + 5 `System.nanoTime()`-measured rounds inside the same JVM process and prints `WARM_MED_MS` / `WARM_MIN_MS` / `WARM_MAX_MS`).

</details>

### 3.3 Measurement Methodology
- **Cold Build (ms)**: Fresh isolated cache directory (`--cache-dir`, `XDG_CACHE_HOME`, and repo `build/` cleared for Simple; fresh `GOCACHE` with `-p 1` for Go; fresh `-C incremental` for Rust where compatible with LTO; cold invocation for Clang and `javac`).
- **Warm Build (ms)**: Populated cache with only the output binary/class removed (forces cache-hit rebuild + relink for Simple and Go; incremental rebuild for Rust non-LTO; repeat OS page-cache-warm invocation for Clang and `javac`).
- **Run Median (ms) & Max RSS (KB)**: 5 paired interleaved rounds via `measure_one` (`vfork`+`wait4`, `CLOCK_MONOTONIC`, kernel `ru_maxrss`). For Java warmed steady-state (`Bench --warm bench`), the Run Median column reports the **in-JVM steady-state kernel median** across the 5 launches (clearly labeled `in-JVM`), while total JVM process time (`438.09 ms` for 10 iterations + startup) and peak JVM `ru_maxrss` (`97,964 KB`) are disclosed separately.

---

## 4. Combinations Tables

### 4.1 Table 1 — Cross-Language Headline Comparison (All 5 Languages, Quiet Host)

| Lang | Backend | Opt | Debug | Spy | LTO | Linker | Cold Build (ms) | Warm Build (ms) | Run Median (ms) | Run [Min–Max] (ms) | Binary / Class Size | Max RSS (KB) | Checksum | Status |
|---|---|---|---|---|---|---|---:|---:|---:|---|---:|---:|---|---|
| Java 21 *(warm in-JVM)*† | HotSpot C2 (in-JVM 5w+5m) | full (C2 steady) | default (lines) | off | N/A | JVM (in-proc) | 597.1 | 637.2 | **28.99**† | 27.85–29.49† | 3.4 KB (.class) | 97,964 | 1379618796 | PASS |
| Go 1.22 | `gc (go1.22.2)` | on (default) | on (DWARF) | off | N/A | internal (`go link`) | 4,961.2 | 222.9 | **57.74** | 57.30–60.60 | 1.86 MB | 9,588 | 1379618796 | PASS |
| Go 1.22 | `gc (go1.22.2)` | on (default) | off (`-s -w`) | off | N/A | internal (`go link`) | 4,759.4 | **158.1** | **58.92** | 57.09–61.15 | 1.25 MB | 7,668 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off (`strip`) | off | thin | lld | 2,608.4 | 2,553.2 | **58.42** | 56.50–58.87 | 291.8 KB | 3,572 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off (`strip`) | off | off | lld | 297.4 | 143.5 | **58.58** | 57.40–62.24 | 309.1 KB | 3,696 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off (`strip`) | off | off | mold | 292.6 | 142.2 | **59.60** | 58.59–61.25 | 305.1 KB | 3,700 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off (`-s`) | off | full | lld | 169.6 | 157.1 | **62.50** | 62.40–64.50 | **6.4 KB** | **2,908** | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off (`-s`) | off | off | lld | 131.2 | 137.7 | **63.48** | 62.39–65.25 | **6.4 KB** | **2,908** | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off (`-s`) | off | off | mold | **121.8** | **119.0** | **64.72** | 61.97–66.08 | **6.4 KB** | 2,912 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | mold | 14,497.3 | 14,726.1 | **116.17** | 115.30–119.64 | 42.5 KB | 5,504 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | lld | 25,558.6‡ | 14,625.2 | **117.78** | 116.70–120.89 | 33.6 KB | 5,376 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | full (`dev/O3`) | on (`--debug`) | on (`--xray`) | off | lld | 15,697.6 | 15,205.9 | **117.40** | 114.57–118.38 | 398.0 KB | 5,376 | 1379618796 | PASS |
| Java 21 *(cold JVM CLI)* | HotSpot C1+C2 (cold JVM) | tiered (cold) | default (lines) | off | N/A | JVM (bytecode) | 597.1 | 637.2 | **132.01** | 119.99–143.86 | 3.4 KB (.class) | 59,828 | 1379618796 | PASS |
| Simple (`Capsule`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | simple (internal) | 2,850.4 | 2,845.7 | **133.73** | 132.53–135.59 | 42.6 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | lld | 1,269.5 | **1,122.9** | **134.10** | 131.32–137.00 | **31.1 KB** | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | mold | **1,216.5** | 1,663.1 | **134.57** | 132.30–138.51 | 40.1 KB | 5,504 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | full (`prod/O2`) | off (`--strip`) | off | off | simple (internal) | 2,715.9 | 2,571.4 | **152.71** | 152.18–154.07 | 44.3 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | full (`prod/O2`) | off (`--strip`) | off | off | mold | 1,584.5 | 1,604.9 | **153.63** | 145.61–154.55 | 41.2 KB | 5,504 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | full (`prod/O2`) | off (`--strip`) | off | off | lld | 1,608.6 | 1,645.2 | **154.01** | 150.39–157.23 | 32.9 KB | 5,376 | 1379618796 | PASS |

*†**Honest Comparison Note (Java Warm vs Single-Process CLI)**: Java `28.99 ms` measures a warmed steady-state iteration inside an already-running JVM (5 warmup + 5 timed iterations, total JVM process `438.09 ms`, `97,964 KB` RSS), where both C2 JIT and Linux `schedutil` (`2,601 MHz`) are fully warm. Every other row measures a **cold single-process CLI invocation** (`vfork`+`execv`) starting from `schedutil` idle ramp (`972 -> 2,601 MHz`). In-process warmed C `-O3` runs in **`34.43 ms`** on this exact host (see §6.1).*
*‡Includes first-time `core-c-bootstrap` C runtime object compilation for O3 (`phase=link=10,834 ms`); once C runtime objects for O3 are cached, subsequent cold builds link in `117–158 ms` (`~14.5–15.0 s` total on `P3B`, `1.22–1.27 s` on `Capsule`).*

---

### 4.2 Table 2 — Full Simple Combinations Matrix (`Backend × Opt × Debug × Spy × LTO × Linker`, Quiet Host)

All passing Simple builds used positional `native-build src/bench.spl --mode one-binary --threads 1 --runtime-bundle core-c-bootstrap --runtime-path "$RUNTIME_CAPSULE"` with `SIMPLE_CACHE_MAX_BYTES=214748364800`. Link-phase times (`phase=link dt_ms`) are shown in §6.2.

| Lang | Backend | Opt | Debug | Spy | LTO | Linker | Cold Build (ms) | Warm Build (ms) | Link Cold/Warm (ms) | Run Median (ms) | Run [Min–Max] (ms) | Binary Size | Max RSS (KB) | Checksum | Status |
|---|---|---|---|---|---|---|---:|---:|---:|---:|---|---:|---:|---|---|
| Simple (`P3B`) | LLVM 23.1.1 | off (`dev/none`) | off (`--strip`) | off | off | lld | 16,916.2‡ | 14,737.5 | 2,283 / 197 | 457.28 | 456.21–458.10 | 48.1 KB | 5,376 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | off (`dev/none`) | on (`--debug`) | off | off | lld | 14,969.8 | 14,255.0 | 168 / 109 | 456.95 | 449.52–457.88 | 67.2 KB | 5,376 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | off (`dev/none`) | on (`--debug`) | on (`--xray`) | off | lld | 15,435.5 | 15,134.1 | 741 / 711 | 456.59 | 455.27–460.02 | 416.5 KB | 5,504 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | off (`dev/none`) | off (`--strip`) | off | off | mold | 15,148.4 | 14,194.4 | 201 / 137 | 457.50 | 452.65–457.94 | 57.2 KB | 5,504 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | off (`dev/none`) | off (`--strip`) | off | off | ld | 14,801.3 | 14,519.7 | 195 / 167 | 455.35 | 454.38–456.55 | 66.2 KB | 5,504 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | standard (`prod/O2`) | off (`--strip`) | off | off | lld | 24,944.7‡ | 14,456.9 | 10,075 / 160 | 118.03 | 115.97–119.09 | 31.9 KB | 5,376 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | lld | 25,558.6‡ | 14,625.2 | 10,834 / 159 | 117.78 | 116.70–120.89 | 33.6 KB | 5,376 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | full (`dev/O3`) | on (`--debug`) | off | off | lld | 14,763.2 | 14,697.5 | 165 / 159 | 117.77 | 116.61–120.14 | 49.6 KB | 5,376 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | full (`dev/O3`) | on (`--debug`) | on (`--xray`) | off | lld | 15,697.6 | 15,205.9 | 787 / 719 | 117.40 | 114.57–118.38 | 398.0 KB | 5,376 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | full (`prod/O3`) | on (`--debug`) | off | off | lld | - | - | - | - | - | - | - | - | UNSUPPORTED (`TARGET-PROFILE-E-CONFLICT`: release+dev) |
| Simple (`P3B`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | on (`--xray`) | off | lld | - | - | - | - | - | - | - | - | UNSUPPORTED (`TARGET-PROFILE-E-CONFLICT`: release forbids XRay) |
| Simple (`P3B`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | mold | 14,497.3 | 14,726.1 | 117 / 160 | 116.17 | 115.30–119.64 | 42.5 KB | 5,504 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | full (`dev/O3`) | on (`--debug`) | off | off | mold | 14,888.6 | 14,729.2 | 197 / 191 | 116.91 | 116.68–120.31 | 71.3 KB | 5,504 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | ld | 14,535.8 | 14,629.5 | 145 / 186 | 116.65 | 114.15–118.50 | 66.2 KB | 5,504 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | simple (internal) | - | - | - | - | - | - | - | - | FAIL (`PANIC: bounds_check intrinsic index=4 len=4`) |
| Simple (`P3B`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | thin (`--lto=thin`) | lld | 14,857.2* | 14,288.5* | 158 / 131* | 117.48* | 117.13–118.48* | 33.6 KB* | 5,376* | 1379618796 | UNSUPPORTED* (silent-ignore `--lto=thin`; identical SHA-256 `fba27122`) |
| Simple (`P3B`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | full (`--lto=full`) | lld | 15,024.0* | 14,613.8* | 156 / 168* | 117.16* | 115.55–119.13* | 33.6 KB* | 5,376* | 1379618796 | UNSUPPORTED* (silent-ignore `--lto=full`; identical SHA-256 `fba27122`) |
| Simple (`P3B`) | Cranelift | full (`prod/O2`) | off (`--strip`) | off | off | lld | - | - | - | - | - | - | - | - | FAIL (`P3B` links Cranelift trap stubs) |
| Simple (`Capsule`) | LLVM 23.1.1 | off (`dev/none`) | off (`--strip`) | off | off | lld | 3,697.0‡ | 1,533.4 | 2,031 / 158 | 562.06 | 559.39–563.75 | 47.1 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | LLVM 23.1.1 | off (`dev/none`) | on (`--debug`) | on (`--xray`) | off | lld | 2,231.1 | 1,527.6 | 672 / 485 | 561.32 | 559.27–561.79 | 415.1 KB | 5,504 | 1379618796 | PASS |
| Simple (`Capsule`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | lld | 1,269.5 | 1,122.9 | 106 / 107 | 134.10 | 131.32–137.00 | 31.1 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | mold | 1,216.5 | 1,663.1 | 107 / 151 | 134.57 | 132.30–138.51 | 40.1 KB | 5,504 | 1379618796 | PASS |
| Simple (`Capsule`) | LLVM 23.1.1 | full (`dev/O3`)§ | on (`--debug`) | on (`--xray`) | off | mold | 2,184.4 | 2,017.6 | 648 / 628 | 561.56§ | 559.78–567.28 | 439.4 KB | 5,760 | 1379618796 | PASS (links `mold` + XRay; `Capsule` ignores O3 on `dev+xray`§) |
| Simple (`Capsule`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | ld | 1,757.9 | 1,654.8 | 186 / 190 | 133.98 | 131.18–135.40 | 66.2 KB | 5,504 | 1379618796 | PASS |
| Simple (`Capsule`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | simple (internal) | 2,850.4 | 2,845.7 | 1,263 / 1,252 | 133.73 | 132.53–135.59 | 42.6 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | off (`dev/none`) | off (`--strip`) | off | off | lld | 1,600.0 | 1,609.8 | 158 / 153 | 538.59 | 538.43–539.62 | 48.6 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | off (`dev/none`) | on (`--debug`) | off | off | lld | 1,636.3 | 1,588.6 | 156 / 163 | 539.68 | 536.39–542.47 | 67.3 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | off (`dev/none`) | on (`--debug`) | off | off | mold | 1,632.1 | 1,647.0 | 198 / 187 | 539.88 | 537.85–540.34 | 88.9 KB | 5,504 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | off (`dev/none`) | on (`--debug`) | on (`--xray`) | off | lld | - | - | - | - | - | - | - | - | UNSUPPORTED (`XRAY-E-UNSUPPORTED-TARGET`: Cranelift) |
| Simple (`Capsule`) | Cranelift | off (`dev/none`) | off (`--strip`) | off | off | ld | 1,753.2 | 1,461.5 | 163 / 188 | 539.53 | 539.25–545.25 | 66.2 KB | 5,504 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | off (`dev/none`) | off (`--strip`) | off | off | simple (internal) | - | - | - | - | - | - | - | - | UNSUPPORTED (`internal:elf` rejects `dev` `debug` config field) |
| Simple (`Capsule`) | Cranelift | full (`prod/O2`) | off (`--strip`) | off | off | lld | 1,608.6 | 1,645.2 | 171 / 157 | 154.01 | 150.39–157.23 | 32.9 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | full (`dev/O2`) | on (`--debug`) | off | off | lld | 1,787.2 | 1,573.2 | 163 / 159 | 154.60 | 148.88–156.71 | 45.4 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | full (`dev/O2`) | on (`--debug`) | off | off | mold | 1,698.6 | 1,565.7 | 195 / 193 | 153.70 | 150.78–155.65 | 66.4 KB | 5,504 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | full (`prod/O2`) | on (`--debug`) | off | off | lld | - | - | - | - | - | - | - | - | UNSUPPORTED (`TARGET-PROFILE-E-CONFLICT`: release+dev) |
| Simple (`Capsule`) | Cranelift | full (`prod/O2`) | off (`--strip`) | off | off | mold | 1,584.5 | 1,604.9 | 152 / 158 | 153.63 | 145.61–154.55 | 41.2 KB | 5,504 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | full (`prod/O2`) | off (`--strip`) | off | off | ld | 1,633.3 | 1,458.3 | 191 / 168 | 152.37 | 145.11–156.10 | 66.2 KB | 5,504 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | full (`prod/O2`) | off (`--strip`) | off | off | simple (internal) | 2,715.9 | 2,571.4 | 1,243 / 1,255 | 152.71 | 152.18–154.07 | 44.3 KB | 5,376 | 1379618796 | PASS |

*\*Measured numbers for `--lto=thin|full` on positional `native-build` reflect the silent-ignore bug (identical SHA-256 `fba27122428660a1` to `lto=off`).*
*‡First-ever build at that optimization tier compiles and caches `core-c-bootstrap` C runtime objects inside `phase=link` (`2.0–2.3 s` for O0; `10.1–10.8 s` for O2/O3).*
*§Older `Capsule` LLVM does not apply `--opt-level=aggressive` when combined with `--profile=dev --xray`, emitting O0-speed code (`561.56 ms`), whereas newer `P3B` LLVM properly optimizes `dev/O3 + --xray` to `117.40 ms`.*

---

### 4.3 Table 3 — Full Clang (C) / Rust / Go / Java Combinations Matrix (Quiet Host)

| Lang | Backend | Opt | Debug | Spy | LTO | Linker | Cold Build (ms) | Warm Build (ms) | Run Median (ms) | Run [Min–Max] (ms) | Binary / Class Size | Max RSS (KB) | Checksum | Status |
|---|---|---|---|---|---|---|---:|---:|---:|---|---:|---:|---|---|
| C (Clang) | LLVM 23.1.1 | off (`-O0`) | off (`-s`) | off | off | lld | 86.7 | 76.6 | 106.57 | 104.80–108.58 | 7.0 KB | 2,904 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | off (`-O0`) | on (`-g`) | off | off | lld | 82.2 | 75.8 | 107.79 | 104.24–109.91 | 13.1 KB | 2,904 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | off (`-O0`) | on (`-g`) | on (xray) | off | lld | 87.0 | 82.3 | 108.58 | 106.16–109.68 | 721.9 KB | 4,836 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | off (`-O0`) | off (`-s`) | off | off | mold | 74.2 | 77.8 | 107.17 | 105.15–109.05 | 6.9 KB | 2,908 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | off (`-O0`) | off (`-s`) | off | off | ld | 79.5 | 81.7 | 105.35 | 105.10–108.16 | 66.1 KB | 2,904 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off (`-s`) | off | off | lld | 131.2 | 137.7 | 63.48 | 62.39–65.25 | 6.4 KB | 2,908 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | on (`-g`) | off | off | lld | 152.2 | 126.6 | 64.10 | 62.27–65.42 | 13.7 KB | 2,908 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off (`-s`) | on (xray) | off | lld | 127.5 | 115.8 | 66.03 | 63.37–67.70 | 217.4 KB | 4,836 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | on (`-g`) | on (xray) | off | lld | 143.6 | 139.2 | 63.60 | 63.17–66.92 | 657.3 KB | 4,836 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off (`-s`) | off | thin | lld | 155.8 | 178.7 | 62.98 | 62.17–64.90 | 6.4 KB | 2,908 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off (`-s`) | off | full | lld | 169.6 | 157.1 | 62.50 | 62.40–64.50 | 6.4 KB | 2,908 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off (`-s`) | off | off | mold | 121.8 | 119.0 | 64.72 | 61.97–66.08 | 6.4 KB | 2,912 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | on (`-g`) | off | off | mold | 129.2 | 134.1 | 62.32 | 61.45–65.03 | 16.3 KB | 2,908 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off (`-s`) | off | thin | mold | - | - | - | - | - | - | - | FAIL (`mold`: `LLVMgold.so` not found) |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off (`-s`) | off | off | ld | 111.2 | 118.4 | 62.43 | 61.68–65.13 | 66.1 KB | 2,904 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off (`-s`) | off | thin | ld | - | - | - | - | - | - | - | FAIL (`ld.bfd`: `LLVMgold.so` not found) |
| Rust | LLVM (`rustc 1.100`) | off (`-O0`) | off (`strip`) | off | off | lld | 206.8 | 139.2 | 218.65 | 216.38–220.07 | 320.1 KB | 3,700 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | off (`-O0`) | on (`-g`) | off | off | lld | 235.8 | 153.9 | 225.67 | 224.47–225.84 | 4.48 MB | 3,696 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | off (`-O0`) | off (`strip`) | off | off | mold | 214.8 | 146.8 | 217.92 | 216.09–218.53 | 316.2 KB | 3,700 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | off (`-O0`) | off (`strip`) | off | off | ld | 257.8 | 196.0 | 215.87 | 214.85–217.84 | 324.9 KB | 3,696 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off (`strip`) | off | off | lld | 297.4 | 143.5 | 58.58 | 57.40–62.24 | 309.1 KB | 3,696 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | on (`-g`) | off | off | lld | 347.8 | 144.9 | 59.12 | 58.70–61.68 | 4.46 MB | 3,696 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off (`strip`) | off | thin | lld | 2,608.4 | 2,553.2 | 58.42 | 56.50–58.87 | 291.8 KB | 3,572 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off (`strip`) | off | full (`fat`) | lld | 2,870.3 | 3,012.1 | 58.53 | 57.99–59.00 | 266.4 KB | 3,572 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off (`strip`) | off | off | mold | 292.6 | 142.2 | 59.60 | 58.59–61.25 | 305.1 KB | 3,700 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | on (`-g`) | off | off | mold | 366.7 | 154.8 | 60.53 | 57.34–62.63 | 4.45 MB | 3,704 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off (`strip`) | off | thin | mold | 2,566.2 | 2,740.6 | 58.85 | 57.84–60.12 | 292.9 KB | 3,568 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off (`strip`) | off | full (`fat`) | mold | 3,111.0 | 2,993.0 | 59.94 | 58.60–61.41 | 267.4 KB | 3,572 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off (`strip`) | off | off | ld | 355.2 | 172.8 | 59.61 | 58.19–60.91 | 324.9 KB | 3,692 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off (`strip`) | off | thin | ld | 2,751.4 | 2,510.5 | 59.55 | 58.07–61.77 | 324.8 KB | 3,564 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off (`strip`) | off | full (`fat`) | ld | 2,243.7 | 2,215.3 | 58.86 | 58.75–62.19 | 324.7 KB | 3,564 | 1379618796 | PASS |
| Rust | Cranelift (`-Z`) | any | any | off | off | lld | - | - | - | - | - | - | - | UNAVAILABLE (`rustc-codegen-cranelift` not installed) |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off | on (xray) | off | lld | - | - | - | - | - | - | - | UNAVAILABLE (no ARM64 XRay flag in `rustc`) |
| Go 1.22 | `gc (go1.22.2)` | on (default) | on (DWARF) | off | N/A | internal (`go link`) | 4,961.2 | 222.9 | 57.74 | 57.30–60.60 | 1.86 MB | 9,588 | 1379618796 | PASS |
| Go 1.22 | `gc (go1.22.2)` | on (default) | off (`-s -w`) | off | N/A | internal (`go link`) | 4,759.4 | 158.1 | 58.92 | 57.09–61.15 | 1.25 MB | 7,668 | 1379618796 | PASS |
| Go 1.22 | `gc (go1.22.2)` | off (`-N -l`) | on (DWARF) | off | N/A | internal (`go link`) | 4,153.2 | 217.7 | 103.93 | 96.88–113.12 | 1.77 MB | 7,664 | 1379618796 | PASS |
| Go 1.22 | `gc (go1.22.2)` | on (default) | on (DWARF) | off | N/A | mold (ext) | 6,407.8 | 441.2 | 60.28 | 58.15–62.51 | 1.83 MB | 9,032 | 1379618796 | PASS |
| Go 1.22 | `gc (go1.22.2)` | on (default) | off (`-s -w`) | off | N/A | mold (ext) | 6,097.6 | 379.7 | 60.05 | 58.01–64.44 | 1.19 MB | 9,028 | 1379618796 | PASS |
| Go 1.22 | `gc (go1.22.2)` | on (default) | on (DWARF) | off | N/A | lld (ext) | 6,812.9 | 440.4 | 59.05 | 57.04–62.75 | 1.83 MB | 9,036 | 1379618796 | PASS |
| Go 1.22 | `gc (go1.22.2)` | on (default) | on (DWARF) | off | N/A | ld (ext) | 6,326.3 | 487.7 | 58.74 | 57.22–61.06 | 1.81 MB | 10,448 | 1379618796 | PASS |
| Java 21 | HotSpot C1+C2 (cold JVM) | tiered (cold) | default (lines) | off | N/A | JVM (bytecode) | 597.1 | 637.2 | 132.01 | 119.99–143.86 | 3.4 KB (.class) | 59,828 | 1379618796 | PASS |
| Java 21 | HotSpot C1+C2 (cold JVM) | tiered (cold) | on (`-g` full) | off | N/A | JVM (bytecode) | 622.3 | 624.7 | 131.41 | 119.33–141.15 | 4.2 KB (.class) | 59,576 | 1379618796 | PASS |
| Java 21 | HotSpot C1 (cold JVM) | basic (`TieredStopAtLevel=1`) | default (lines) | off | N/A | JVM (bytecode) | 597.1 | 637.2 | 136.60 | 121.49–140.13 | 3.4 KB (.class) | 56,776 | 1379618796 | PASS |
| Java 21 | HotSpot `-Xint` (cold JVM) | off (interpreter) | default (lines) | off | N/A | JVM (bytecode) | 597.1 | 637.2 | 879.64 | 860.62–908.54 | 3.4 KB (.class) | 57,616 | 1379618796 | PASS |
| Java 21 | HotSpot C2 (warm in-JVM) | full (C2 steady 5w+5m) | default (lines) | off | N/A | JVM (in-proc) | 597.1 | 637.2 | **28.99**† | 27.85–29.49† | 3.4 KB (.class) | 97,964 | 1379618796 | PASS |

---

## 5. Recommended Profile Combinations (Simple on ARM64)

With **`mold 2.30.0` now live and verified across all Simple producers/backends** alongside `lld 23.1.1`, `simple (internal)`, and GNU `ld 2.42`, below are the updated recommended Simple profile configurations — separating **what is verified today on `release/1.0.0`** from the **next-step upgrade target**.

### 5.1 Summary Table — Recommended Profile Combinations

| Profile | Availability Tier | Backend | Opt | Debug | Spy | LTO | Linker | Exact CLI Flags & Env | Measured Cold / Warm Build | Measured Run Median | Binary Size / Max RSS | Key Trade-Offs |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| **`dev` (default)** | **Today (`release/1.0.0`)** | Cranelift (`Capsule`) | `standard` (O2) *(or `none` if zero-opt stepping needed)* | `on` (`--debug --no-strip`) | `off` | `off` | **`lld`** *(single-file / smallest size)* or **`mold`** *(multi-module repos; verified live!)* | `SIMPLE_LINKER=lld` *(or `mold`)* `simple native-build <file>.spl --backend=cranelift --profile=dev --opt-level=standard --debug --no-strip` | `lld`: **1,787 / 1,573 ms** (`link=163/159 ms`); `mold`: **1,699 / 1,566 ms** (`link=195/193 ms`) | **`154.60 ms`** (`lld`) / **`153.70 ms`** (`mold`) *(vs `539.68 ms` at `dev/none`)* | `lld`: **45.4 KB / 5,376 KB**; `mold`: **66.4 KB / 5,504 KB** | Fast edit-compile-link turnaround (~1.57 s warm). Adding `--opt-level=standard` (Cranelift O2) adds ~0 ms warm build time while cutting runtime **3.5×** (`540 -> 154 ms`) and shrinking the binary **33%** (`67.3 -> 45.4 KB`). On small single-TU builds `lld` edges `mold` by `~34 ms` in link driver overhead and `21 KB` in size; on large multi-object repos `mold`'s parallel linker scales ahead of `lld`. |
| **`dev` (default)** | **Next-step upgrade** | Cranelift (`P4b` unified binary) | `standard` (O2) or `none` | `on` (`--debug --no-strip`) | `off` | `off` | **`mold`** (auto-fallback `lld`) | `SIMPLE_LINKER=mold simple native-build <file>.spl --backend=cranelift --profile=dev --opt-level=standard --debug --no-strip` | Est. `<400 ms` warm once `P4b` fast startup lands | ~150 ms | ~45–66 KB / 5,376 KB | Unifies Cranelift into the pure-Simple `P4b` binary (removing `P3B` trap stubs) and defaults large multi-file `dev` links to parallel `mold`. |
| **`debug`** | **Today (`release/1.0.0`)** | LLVM 23.1.1 (`P3B` for optimized Spy/XRay; `Capsule` for fast O0 build) | **`full` (`--opt-level=aggressive`)** for Spy profiling; `none` for step-debugging | `on` (`--debug --no-strip`) | **`on` (`--xray`)** | `off` | **`lld`** *(or `mold` for large XRay+DWARF links)* | `SIMPLE_LINKER=lld simple native-build <file>.spl --backend=llvm --profile=dev --opt-level=aggressive --debug --no-strip --xray` | `P3B` (`lld`): **15,698 / 15,206 ms** (`link=787/719 ms`); `Capsule` (`mold`): **2,184 / 2,018 ms** (`link=648/628 ms`) | `P3B`: **`117.40 ms`** (**~0% overhead** vs non-XRay `117.77 ms`!); `Capsule` (`dev+xray`): `561.56 ms`§ | `P3B`: **398.0 KB / 5,376 KB**; `Capsule` (`mold`): **439.4 KB / 5,760 KB** | **LLVM is mandatory for Spy/XRay** (Cranelift rejects `--xray`). On `P3B`, `--profile=dev --opt-level=aggressive --debug --no-strip --xray` achieves full DWARF + XRay sleds at release speed (`117.40 ms`). Both `lld` and `mold` link XRay runtime libraries cleanly (`485–787 ms` link). |
| **`debug`** | **Next-step upgrade** | LLVM 23.1.1 (`P4` unified) | `aggressive` / `none` | `on` (`--debug --no-strip`) | `on` (`--xray`) | `off` | **`mold`** (fallback `lld`) | Same CLI + fast `P4` coordinator startup + `mold` | Est. `<1.8 s` cold / `<1.0 s` warm | ~116–118 ms | ~400 KB / 5,376 KB | Eliminates `P3B`'s ~14 s startup penalty while keeping `P3B`'s optimized `dev/O3 + --xray` lowering and `mold`'s parallel linking for large DWARF+XRay binaries. |
| **`release`** | **Today (`release/1.0.0`)** | LLVM 23.1.1 (`P3B` peak runtime; `Capsule` 12× faster build) | **`full` (`--profile=prod --opt-level=aggressive`)** | `off` (`--strip`) | `off` | `off` *(not yet wired)* | **`lld`** *(smallest & fastest)*; **`mold`** *(verified alternative)*; `simple (internal)` *(zero-ext-tool on `Capsule`)* | `SIMPLE_LINKER=lld simple native-build <file>.spl --backend=llvm --profile=prod --opt-level=aggressive --strip` | `P3B` (`mold`/`lld` warm): **14,497–14,726 ms** (`link=117–160 ms`); `Capsule` (`lld`/`mold`): **1,217–1,270 ms cold / 1,123–1,663 ms warm** (`link=106–151 ms`) | `P3B`: **`116.17–117.78 ms`** (`Capsule`: **`133.73–134.57 ms`**) | `lld`: **31.1–33.6 KB / 5,376 KB**; `mold`: **40.1–42.5 KB / 5,504 KB**; `internal`: **42.6 KB / 5,376 KB** (`link=1,252–1,263 ms`) | Peak ARM64 runtime speed (**3.94× faster than `dev/none`**, **1.31× faster than Cranelift O2**, **12% faster than Cold Java 21 JVM** at **11× lower RSS**). `lld` delivers the smallest stripped binaries (**31.1–33.6 KB**, 2× smaller than GNU `ld` and 9 KB smaller than `mold`) and ties `mold` in link speed (`106–160 ms`). |
| **`release`** | **Next-step upgrade** | LLVM 23.1.1 (`P4` release binary) | `full` (`prod/O3`) | `off` (`--strip`) | `off` | **`thin` (`--lto=thin`)** *(opt-in `--lto=full`)* | **`lld` (mandatory for LLVM ThinLTO)** | `SIMPLE_LINKER=lld simple native-build <file>.spl --backend=llvm --profile=prod --opt-level=aggressive --strip --lto=thin` | Est. `<2.0 s` cold on single TU (parallel ThinLTO scales cleanly on multi-module apps) | Est. `<95 ms` (cross-module inlining of runtime helpers) | Est. `<30 KB` / `<5,200 KB` | **Key measured insight**: Because bundled LLVM 23.1.1 does not ship `LLVMgold.so`, **both `mold 2.30.0` and GNU `ld` fail Clang `-flto=thin`**, while **`ld.lld 23.1.1` executes ThinLTO/FullLTO natively**. Keep `lld` as the `release` linker so ThinLTO works out of the box! |

### 5.2 Rationale: `mold` vs `lld` vs `simple (internal)` vs `ld`
1. **Why `lld` wins single-file & `release` (and is mandatory for future LLVM ThinLTO)**: On single-module ARM64 links, `lld` matches `mold` (`106–197 ms` vs `107–201 ms`), produces **20–27% smaller Simple binaries** (`31.1–33.6 KB` vs `40.1–42.5 KB` for `mold`, `66.2 KB` for `ld`), and is the **only external linker on this toolchain capable of LLVM ThinLTO/FullLTO without `LLVMgold.so`**.
2. **Where `mold 2.30.0` shines**: `SIMPLE_LINKER=mold` is now verified end-to-end on ARM64 across `P3B` LLVM, `Capsule` LLVM (including `--xray`), and `Capsule` Cranelift — plus C, Rust (including Rust `-C lto=thin|fat`, where `rustc` runs LTO before `mold`), and Go (`-linkmode=external`). On C `-O3` (`121.8 / 119.0 ms`), `mold` was the fastest build overall, and on large multi-object `dev`/`debug` links (hundreds of `.o` files), `mold`'s parallel linker architecture outperforms `lld` and `ld`.
3. **Where `simple (internal)` fits**: Works cleanly on `Capsule` `prod` mode for both LLVM (`133.73 ms`, `42.6 KB`) and Cranelift (`152.71 ms`, `44.3 KB`) with zero external linker dependencies, at a **`7–11×` link-time cost (`1,243–1,263 ms` vs `106–197 ms`)** today. Needs the `P3B` bounds-check panic fix and `dev` debug-field support before becoming a general default.

---

## 6. Deep-Dive Findings, Bottlenecks & Optimization Opportunities

### 6.1 Quiet-Host Runtime Analysis & Linux `schedutil` Effect
All 5 paired interleaved rounds ran with minimal variance on the quiet host (`loadavg 3.35–4.05`):
- **Single-process CLI runs (apples-to-apples, `vfork`+`execv`)**:
  - **Go 1.22 (`gc`)**: `57.74 ms` `[57.30–60.60 ms]` (opt=off `-N -l`: `103.93 ms` — **1.80×** speedup).
  - **Rust (`-O3`, `lld`)**: `58.58 ms` `[57.40–62.24 ms]` (`lto=thin`: `58.42 ms` `[56.50–58.87 ms]`; `-O0`: `218.65 ms` — **3.73×** speedup).
  - **C (Clang 23.1.1, `-O3`, `lld`)**: `63.48 ms` `[62.39–65.25 ms]` (`lto=full`: `62.50 ms`; `-O0`: `106.57 ms` — **1.68×** speedup).
  - **Simple `P3B` LLVM (`prod/O3`, `mold`/`lld`)**: `116.17–117.78 ms` `[115.30–120.89 ms]` (`dev/none`: `457.28 ms` — **3.94×** speedup; `dev/O3 + --xray`: `117.40 ms`, effectively zero passive XRay sled overhead).
  - **Java 21 (Cold JVM CLI)**: `132.01 ms` `[119.99–143.86 ms]` (`-XX:TieredStopAtLevel=1` C1: `136.60 ms`; `-Xint` interpreter: `879.64 ms` — **6.66×** JIT speedup over `-Xint`).
  - **Simple `Capsule` LLVM (`prod/O3`)**: `133.73–134.57 ms` `[131.18–138.51 ms]` (`dev/none`: `562.06 ms` — **4.19×** speedup).
  - **Simple `Capsule` Cranelift (`prod/O2`)**: `152.37–154.01 ms` `[145.11–157.23 ms]` (`dev/none`: `538.59 ms` — **3.50×** speedup).
- **Why Java Warm C2 (`28.99 ms`) beats single-process C `-O3` (`63.48 ms`) — Verified Root Cause**:
  - Checking `/sys/devices/system/cpu/cpu0/cpufreq/` confirmed `scaling_governor=schedutil` with `972 MHz` min and `2,601 MHz` max (**2.68×** frequency span).
  - Every fresh short-lived CLI process starts with zero PELT utilization on `schedutil` and spends its first ~40–60 ms ramping from `972 MHz` -> `2,601 MHz` (which is also why single-process C/Rust measured slightly lower medians on the earlier saturated host where `task-1865` pinned all cores at `2,601 MHz` at the cost of 2× tail latency!).
  - Running the exact same C `-O3` binary for 3 consecutive iterations inside one process confirmed: `r=0: 111.58 ms (lcg=100.52 ms)` -> `r=1: 37.00 ms` -> **`r=2: 34.43 ms` (`sieve=1.88 ms, lcg=29.05 ms, array=3.50 ms`)**.
  - At steady-state `2,601 MHz`, Java 21 HotSpot C2 (`28.99 ms`) edges out generic `-O3` C (`34.43 ms`) because HotSpot detects native ARMv8.2+ CPU features and branch-profiles the 4-way LCG dispatch dynamically, whereas `clang -O3` targets baseline `armv8-a` without `-mcpu=native` or PGO.
- **Why Simple `P3B` LLVM is `1.83×` Clang `-O3` (`116.17 ms` vs `63.48 ms`)**:
  - `kernel_sieve` and `kernel_array` operate on Simple's dynamic `[i64]` list (`arr.push`, `arr[idx]`), paying bounds-checked runtime helper overhead and `5,376–5,504 KB` RSS vs C's `2,908 KB` and Rust's `3,696 KB` (still **1.4–1.8× smaller RSS than Go** and **11× smaller RSS than Java 21**!).

### 6.2 Linker Comparison (`mold` vs `lld` vs `ld` vs `simple` internal)
Extracted from Simple `[build] phase=link state=succeeded dt_ms=...` telemetry and `readelf -p .comment` verification across all 5 languages:
- **`lld 23.1.1`**:
  - Simple non-XRay warm link: **`107–197 ms`** (cold after C runtime cached: **`106–171 ms`**); XRay link: **`485–787 ms`**.
  - Binary size: **`31.1–33.6 KB`** (Simple `prod`), **`6.4 KB`** (C `-O3`), **`309.1 KB`** (Rust `-O3`).
  - **Only external linker supporting Clang `-flto=thin` and `-flto=full`** on this LLVM 23.1.1 toolchain.
- **`mold 2.30.0`**:
  - Simple non-XRay link: **`107–201 ms`** cold / **`137–193 ms`** warm; XRay link (`Capsule`): **`628–648 ms`**.
  - Binary size: **`40.1–42.5 KB`** (Simple `prod`), **`6.4 KB`** (C `-O3`), **`305.1 KB`** (Rust `-O3`, smallest Rust non-LTO!), **`1.19 MB`** (Go `-s -w` external).
  - Works with **Rust `-C lto=thin|fat`** (`292.9 KB` / `267.4 KB`), **Go `-linkmode=external`**, and **all 3 Simple backends/producers**, but **fails Clang `-flto=thin`** (`LLVMgold.so` missing).
- **GNU `ld 2.42`**:
  - Simple non-XRay link: **`145–195 ms`** cold / **`167–190 ms`** warm.
  - Binary size: **`66.1–66.2 KB`** (2× larger on Simple, 10× larger on C due to 64 KB ARM64 max-page-size alignment). Fails Clang LTO (`LLVMgold.so` missing).
- **`simple (internal)` pure-Simple ELF linker**:
  - Works on `Capsule` `prod` mode for both LLVM (`133.73 ms`, `42.6 KB`) and Cranelift (`152.71 ms`, `44.3 KB`).
  - Link phase: **`1,243–1,263 ms`** (**7–11× slower** than `lld`/`mold` on single-module links).
  - Rejects `dev` builds (`unsupported config field 'debug'`) and still panics on `P3B` (`PANIC: bounds_check intrinsic index=4 len=4`).
- **Go internal `go tool link`**:
  - Warm link+build in **`158.1 ms`** (`-s -w`, `1.25 MB`) / **`222.9 ms`** (default, `1.86 MB`) — **~2× faster** than Go `-linkmode=external` with `mold` (`379.7–441.2 ms`), `lld` (`440.4 ms`), or `ld` (`487.7 ms`), because external mode invokes `gcc` + external linker on top of Go's linker pass.

### 6.3 Concrete Bugs & High-Leverage Engineering Opportunities
1. **P0 — `P3B` ~12× Host Build Startup Overhead (`14.2–15.2 s` vs `Capsule` `1.12–1.66 s`)**: Even on a completely quiet host with warm caches (`phase=link = 109–197 ms`), `P3B` spends `~14 s` before `load_sources`, whereas `Capsule` completes the full cold compile+link in `1.22–1.64 s`.
2. **P0 — `P3B` `SIMPLE_LINKER=internal` Regression (`PANIC: bounds_check intrinsic index=4 len=4`)**: Still reproduces identically on the quiet host while `Capsule` links the exact same binary cleanly.
3. **P1 — `Capsule` LLVM Ignores `--opt-level=aggressive` on `--profile=dev --xray`**: Verified live (`561.56 ms` on `Capsule` vs `117.40 ms` on `P3B`). Fixed in `P3B`; ensure `P4` preserves `P3B`'s flag propagation.
4. **P1 — Silent-Ignore `--lto` Flag Bug & Missing ThinLTO Wiring in `native-build`**: Positional `native-build <file>.spl --lto=thin|full` still emits byte-identical `sha256=fba27122428660a1`. Wire real `--lto=thin|full` targeting `ld.lld` (NOT `mold`/`ld`, which require `LLVMgold.so`).
5. **P1 — `SIMPLE_CACHE_MAX_BYTES=200G` Unit-Suffix Parsing Bug**: Only raw numeric bytes (`214748364800`) work reliably; human suffixes (`200G`) truncate to `200`.
6. **P2 — First-Time `core-c-bootstrap` C Runtime Archive Compile (`2–10.8 s`) & `internal:elf` Speed (`1.25 s`)**: Pre-shipping/caching O0/O2/O3 `core-c-bootstrap` archives inside the runtime capsule eliminates the one-time `10.1–10.8 s` first-build link spike, and optimizing `internal:elf` link time (`1,250 ms -> <250 ms`) + debug-section support will make Simple's zero-dependency internal linker competitive with `lld` and `mold`.

---

## 7. Companion Reports (Windows x86_64 Matrix, Runtime Agent Comparison & Build Modes Plan)

- **Windows x86_64 5-Language & Runtime Agent Matrix**: [windows_x86_64_compiler_linker_agent_perf_matrix_2026-12-03.md](windows_x86_64_compiler_linker_agent_perf_matrix_2026-12-03.md) extends this ARM64 baseline with Windows x86_64 measurements across Simple Stage 4 (`rc71`), Clang 23.1.2, Rust 1.99.1, Go 1.27.4, and Java 21, plus a direct runtime agent comparison (`Simple --xray`, Java 21 `-javaagent` & JFR, Go `runtime/trace`/`pprof`/`-race`, Clang XRay) and Windows `.xray` PE section byte attribution.
- **Design & Implementation Plan**: [simple_native_build_modes.md](../../05_design/simple_native_build_modes.md) defines the `--profile=dev|debug|release` presets, unified resolver, linker routing, LTO promotion gates, and lightweight Spy/debug budgets derived from these matrices.
