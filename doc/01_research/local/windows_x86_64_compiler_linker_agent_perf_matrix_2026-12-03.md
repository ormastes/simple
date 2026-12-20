# Windows x86_64 Cross-Language Compiler, Linker & Runtime Agent Performance Matrix (2026-12-03)

## 1. Executive Summary

This companion report extends [arm64_compiler_linker_perf_matrix_2026-12-03.md](arm64_compiler_linker_perf_matrix_2026-12-03.md) (updated in PR `#14054` with Go 1.22, Java 21, and `mold` 2.30 on ARM64 Linux `thor`) to **Windows x86_64 (`EVO-X5PRO`)**, adding a direct **5-language benchmark matrix** (**Simple**, **C (Clang 23.1.2)**, **Rust 1.99.1**, **Go 1.27.4**, **Java 21**) AND an empirical **Runtime Agent & Instrumentation Comparison** (**Simple `--xray`**, **Java 21 `-javaagent` & JFR**, **Go `runtime/trace`, `runtime/pprof` & `-race`**, **Clang `-fxray-instrument`**).

Every passing executable target across **45 built & timed matrix rows** (**7 Simple Stage 4 `rc71`**, **7 Clang 23.1.2** *(6 distinct binaries + 1 warm in-proc)*, **6 Rust 1.99.1**, **8 Go 1.27.4**, **17 Java 21** cold/warm/agent/JFR) plus **8 negative/unsupported probe rows** (10 individual probe invocations: Clang GNU/MSVC `-fxray-instrument`, Clang `-fuse-ld=bfd` at `-O0`/`-O3`, Simple `--profile=release`, `--profile=prod --debug`, `--profile=prod --xray`, `--lto=thin`, `--backend=cranelift`, and `SIMPLE_LINKER=internal`) was executed over **5 paired interleaved rounds** using a custom Win32 `CreateProcessA` + `QueryPerformanceCounter` + `GetProcessMemoryInfo` harness (`measure_one.exe`) and verified to emit identical non-DCE checksums: **`CHECKSUM=1379618796`** (`argc=2`, `seed=1371`) and **`CHECKSUM=90660334`** (`argc=3`, `seed=1388`).

### Headline Results (Windows x86_64, `perf_kernel`)
- **Java 21 (`HotSpot C2`, warmed in-JVM 5w+5m)**: **`22.61 ms`** median kernel (`[22.43–22.72 ms]`, `85,236 KiB` JVM RSS, `3,299 B` `.class`); cold JVM CLI tiered C1+C2: **`267.74 ms`** (`[93.67–1,126.38 ms]`, `47,364 KiB` RSS).
- **C (Clang 23.1.2 `gnu`, `-O3`, `lld`)**: **`32.08 ms`** cold CLI (`[31.23–249.79 ms]`, **`23.07 ms`** warmed in-process), **`13,312 B` (`13.0 KB`)**, **`5,648 KiB`** peak working set (`681.5 ms` cold / `469.0 ms` warm build).
- **Rust (`rustc 1.99.1`, `-O3`, `gnullvm`/`lld`)**: **`37.97 ms`** median (`[36.06–40.02 ms]`, `269,312 B`, `5,812 KiB` RSS; `-C lto=thin`: `38.41 ms`, `266,752 B`).
- **Go 1.27.4 (`gc`, `windows/amd64`)**: **`63.59 ms`** median (`[38.31–145.92 ms]`, `3,098,624 B`, `12,268 KiB` RSS; `-s -w` stripped: `72.57 ms`, `2,071,040 B`).
- **Simple Stage 4 `rc71` (`kernel_llvm`, `prod/O3`, `lld`)**: **`91.06 ms`** median (`[90.16–95.09 ms]`, **`63,488 B` (`62.0 KB`)**, **`8,260 KiB`** RSS) — **`2.84×` Clang `-O3`**, **`2.40×` Rust `-O3`**, **`1.43×` Go 1.27.4**, **`2.94×` faster than Cold Java 21 CLI** (`267.74 ms`) at **`5.7×` lower RSS**, and **`3.12×` faster than Simple `dev/none`** (`283.97 ms`).
- **Simple Stage 4 `rc71` `dev` compile latency (baseline before PR 3 optimization)**:
  - Warm Hello (`--profile=dev --opt-level=none`): **`31,094.7 ms`** unchanged (`phase=link` = `26,994 ms`), **`33,816.0 ms`** changed-input (`phase=link` = `30,675 ms`), **`252,845 ms`** cold first-time runtime C compile (`phase=link` = `250,388 ms`).
  - Go 1.27.4 Hello (`-p 1`): **`17,598.0 ms`** cold (empty `GOCACHE`), **`2,754.8 ms`** warm unchanged (`min 785.2 ms`), **`1,333.7 ms`** changed input (`min 681.6 ms`).
  - **Root causes identified for PR 3**: Windows runtime cache validation (`runtime_object_cache_windows.spl` re-hashing headers & all DLLs in `llvm-mingw/bin` + `simple-cc-verify` + `sh -c "which ld.lld"`) consumes `27–90 s` per link, and `mir_setup:warm_names` (`driver_pipeline_lowering.spl:764`) consumes `~1.9–4.2 s` even on a 1-file module.

---

## 2. Environment, Toolchain Inventory & Methodology

### 2.1 Host Hardware, OS & Concurrent Load Disclosure
- **Host / CPU**: `EVO-X5PRO`, AMD Ryzen AI Max+ PRO 495 (`x86_64`, 32 logical processors)
- **OS**: Windows (`x86_64`, `SIMPLE_WINDOWS_ABI=gnu`)
- **Concurrent Load Disclosure (Honest Context)**: Multiple peer `simple-local-*` unit-test and verification processes were running concurrently on `EVO-X5PRO` during measurements (visible as occasional `[min–max]` tail spikes such as a `1,126 ms` JVM CLI outlier and `249.8 ms` C outlier). All runtime cells executed in **5 paired, interleaved rounds** (alternating forward/reverse order per round) so every target shared the same load window.

### 2.2 Toolchain & Binary Provenance

| Tool / Component | Version / Path | SHA-256 (prefix) | Availability & Notes |
|---|---|---|---|
| Simple Stage 4 (`rc71`) | `simple-stage4-1.0.0-rc.71-windows-x86_64-msvc.exe` (`63,191,552 B`, `composition: kernel_llvm`) | `3cc67ee38ab1` | **AVAILABLE** for `--backend=llvm` (`--target x86_64-pc-windows-gnu`, `core-c-bootstrap`, `lld`); `--backend=cranelift` panics (`PLUG-E-NOTFOUND`); `SIMPLE_LINKER=internal` fails (`unresolved external COFF symbol 'AcquireSRWLockExclusive'`) |
| `clang` / `ld.lld` (llvm-mingw) | `clang version 23.1.2`, `LLD 23.1.2`, `x86_64-w64-windows-gnu` (`~/.simple/toolchains/llvm-mingw-20260922-ucrt-x86_64/bin`) | `20ba18569427` | **AVAILABLE**; `-O0..-O3`, `-g`, `-s`, `-flto=thin\|full` (`-fuse-ld=lld`). `-fxray-instrument` **UNSUPPORTED** (`unsupported option '-fxray-instrument'`) |
| `clang` (Scoop LLVM) | `clang version 23.1.5`, `x86_64-pc-windows-msvc` (`~/scoop/apps/llvm/23.1.5/bin`) | - | **AVAILABLE**; `-fxray-instrument` **UNSUPPORTED** (`unsupported option '-fxray-instrument'`). Default `PATH` without prepending resolves to AMD ROCm 7.2 `clang 21.0.0git` |
| `rustc` | `rustc 1.99.1 (58cf8f9c3 2026-10-13)` (`x86_64-pc-windows-gnullvm`) | `38027d51d69a` | **AVAILABLE**; `-C opt-level=0\|3`, `debuginfo=2`, `strip=symbols`, `lto=thin\|fat`, `incremental=<dir>` |
| `go` | `go version go1.27.4 windows/amd64` (`~/scoop/apps/go/current/bin/go.exe`) | `8328d44e29aa` | **AVAILABLE**; internal `go link`, `-s -w`, `-N -l`, `-linkmode=external` (`gcc.exe`), `-race`, `runtime/trace`, `runtime/pprof` |
| `java` / `javac` | `OpenJDK 21.0.13.1+2-LTS` (`Temurin-21.0.13.1+2`, mixed mode, sharing) | `780196e053db` | **AVAILABLE**; `javac` default/`-g`, tiered C1+C2, C1 (`TieredStopAtLevel=1`), `-Xint`, `-javaagent`, JFR (`default`/`profile`) |
| `measure_one.exe` | Compiled Win32 C harness (`71,680 B`, `CreateProcessA` + `QueryPerformanceCounter` + `GetProcessMemoryInfo`) | - | Captures wall ms, `PeakWorkingSetSize / 1024` KiB, exit code, and stdout checksum |

### 2.3 Workload & Determinism Verification
- Exact `perf_kernel` (`kernel_sieve(250_000)`, `kernel_lcg(20_000_000)`, `kernel_array(262_144, 8)`) matching [arm64_compiler_linker_perf_matrix_2026-12-03.md](arm64_compiler_linker_perf_matrix_2026-12-03.md) §3.1.
- Verified **`CHECKSUM=1379618796`** (`argc=2`, `seed=1371`) across all **45/45 passing cells** (5 paired rounds each) and **`CHECKSUM=90660334`** (`argc=3`, `seed=1388`) on all 45/45 non-DCE checks.

---

## 3. Cross-Language Matrix (Windows x86_64)

### 3.1 Table 1 — Hello World Compile Speed Comparison (Cold / Warm / Changed-Input)

| Language / Producer | Cold Build (ms) | Warm Unchanged (ms) | Warm Changed-Input (ms) | Output Size | Notes |
|---|---:|---:|---:|---:|---|
| **C (Clang 23.1.2 `-O2 -fuse-ld=lld`)** | 360.6 med *(151.1–3,751.4)* | 360.6 med | - | 65,536 B | Single-TU compile+link |
| **Java 21 (`javac`)** | 419.8 med *(357.4–562.8)* | 419.8 med | - | 408 B (`.class`) | Bytecode emission only |
| **Go 1.27.4 (`go build -p 1`)** | 17,598.0 *(empty GOCACHE)* | **2,754.8 med** *(785.2–9,058.5)* | **1,333.7 med** *(681.6–3,460.6)* | 2,499,072 B | Internal `go link`; peer load affects Windows Defender/exe tails |
| **Rust 1.99.1 (`gnullvm -O2`)** | 7,258.7 | 6,985.2 med *(4,032.5–9,095.0)* | - | 4,338,688 B | `-C incremental` |
| **Simple Stage 4 `rc71` (`dev/none`, `lld`)** | **252,845.0** *(link=250,388)* | **31,094.7** *(link=26,994)* | **33,816.0** *(link=30,675)* | 211,456–211,968 B | Baseline before PR 3 optimization; `phase=link` dominates (`27–250 s`) |

### 3.2 Table 2 — Simple Stage 4 (`rc71`, LLVM `x86_64-pc-windows-gnu`) Matrix (`perf_kernel`)

| Opt / Profile | Debug | Spy | LTO | Linker | Cold Build (ms) | Warm Build (ms) | Link Cold/Warm (ms) | Run Median (ms) | Run [Min–Max] (ms) | Binary Size | Peak RSS (KiB) | Status |
|---|---|---|---|---|---:|---:|---:|---:|---|---:|---:|---|
| off (`dev/none`) | off (`--strip`) | off | off | lld | 133,412.3 | 70,026.6 | 128,945 / 62,336 | **283.97** | 261.23–556.45 | 63,488 B | 8,260 | PASS |
| off (`dev/none`) | on (`--debug`) | off | off | lld | 79,839.9 | 81,007.1 | 54,022 / 77,443 | **263.11** | 261.84–317.84 | 230,400 B | 8,276 | PASS |
| off (`dev/none`) | on (`--debug`) | on (`--xray`) | off | lld | 55,652.4 | 46,127.4 | 47,345 / 40,632 | **302.46** | 276.48–361.45 | 2,328,576 B | 8,280 | PASS |
| standard (`prod/O2`) | off (`--strip`) | off | off | lld | 206,042.8‡ | 39,779.7 | 200,452 / 34,458 | **108.94** | 91.87–301.36 | 62,464 B | 8,260 | PASS |
| full (`prod/O3`) | off (`--strip`) | off | off | lld | 53,106.5 | 36,695.0 | 46,599 / 33,925 | **91.06** | 90.16–95.09 | 63,488 B | 8,260 | PASS |
| full (`dev/O3`) | on (`--debug`) | off | off | lld | 40,989.6 | 35,963.8 | 38,255 / 34,087 | **90.29** | 89.29–181.54 | 224,256 B | 8,276 | PASS |
| full (`dev/O3`) | on (`--debug`) | on (`--xray`) | off | lld | 36,404.4 | 31,603.2 | 33,847 / 26,615 | **95.24** | 91.09–95.50 | 2,322,432 B | 8,268 | PASS |
| prod (`--profile=release`) | - | - | - | lld | - | - | - | - | - | - | - | UNSUPPORTED (`TARGET-PROFILE-E-ARG: native profile must be dev or prod`) |
| prod (`--profile=prod --debug`) | on | - | - | lld | - | - | - | - | - | - | - | UNSUPPORTED (`TARGET-PROFILE-E-CONFLICT: release and development both requested`) |
| prod (`--profile=prod --xray`) | - | on | - | lld | - | - | - | - | - | - | - | UNSUPPORTED (`TARGET-PROFILE-E-CONFLICT: release forbids XRay instrumentation`) |
| prod (`--lto=thin` on `--entry`) | - | - | thin | lld | - | - | - | - | - | - | - | UNSUPPORTED (`Error: unknown option: --lto=thin`) |
| prod (`--backend=cranelift`) | - | - | - | lld | - | - | - | - | - | - | - | FAIL (`PLUG-E-NOTFOUND: backend=cranelift`, `kernel_llvm` composition) |
| prod (`SIMPLE_LINKER=internal`) | off | off | off | internal:coff | - | - | - | - | - | - | - | FAIL (`internal engine: unresolved external COFF symbol 'AcquireSRWLockExclusive'`) |

*‡First-ever build at `O2` populated all 45 `O2` C runtime objects in `rt-cache` (`200.5 s` link); subsequent warm/same-tier builds still spent `26.6–77.4 s` inside Windows runtime cache validation.*

### 3.3 Table 3 — C (Clang) / Rust / Go / Java 21 Matrix (Windows x86_64, `perf_kernel`)

| Lang | Backend | Opt | Debug | Spy | LTO | Linker | Cold Build (ms) | Warm Build (ms) | Run Median (ms) | Run [Min–Max] (ms) | Size | Peak RSS (KiB) | Status |
|---|---|---|---|---|---|---|---:|---:|---:|---|---:|---:|---|
| C (Clang) | LLVM 23.1.2 | `-O0` | `-s` | off | off | lld | 3,083.6 | 5,812.3 | 44.62 | 35.47–57.29 | 12,800 B | 5,644 | PASS |
| C (Clang) | LLVM 23.1.2 | `-O0` | `-g` | off | off | lld | 502.4 | 355.6 | 43.50 | 39.62–49.25 | 72,704 B | 5,648 | PASS |
| C (Clang) | LLVM 23.1.2 | `-O3` | `-s` | off | off | lld | 681.5 | 469.0 | **32.08** | 31.23–249.79 | 13,312 B | 5,648 | PASS |
| C (Clang) | LLVM 23.1.2 | `-O3` *(warm in-proc)* | `-s` | off | off | lld | 681.5 | 469.0 | **23.07**† | 22.55–24.51† | 13,312 B | 5,656 | PASS |
| C (Clang) | LLVM 23.1.2 | `-O3` | `-g` | off | off | lld | 405.9 | 386.6 | 36.55 | 31.62–38.28 | 78,848 B | 5,648 | PASS |
| C (Clang) | LLVM 23.1.2 | `-O3` | `-s` | off | thin | lld | 539.8 | 423.8 | 36.62 | 34.24–44.12 | 13,312 B | 5,648 | PASS |
| C (Clang) | LLVM 23.1.2 | `-O3` | `-s` | off | full | lld | 414.9 | 2,307.7 | 35.56 | 33.73–135.45 | 13,824 B | 5,648 | PASS |
| C (Clang) | LLVM 23.1.2 | `-O3` | `-s` | off | off | ld.bfd | - | - | - | - | - | - | FAIL (`invalid linker name '-fuse-ld=bfd'`) |
| C (Clang) | LLVM 23.1.2/5 | `-O3` | - | xray | off | lld | - | - | - | - | - | - | UNSUPPORTED (`unsupported option '-fxray-instrument'` on gnu & msvc) |
| Rust | `rustc 1.99.1` | `-O0` | strip | off | off | lld | 7,663.4 | 3,338.6 | 89.07 | 71.86–230.77 | 278,528 B | 5,824 | PASS |
| Rust | `rustc 1.99.1` | `-O0` | `-g` | off | off | lld | 2,993.1 | 6,546.2 | 78.21 | 74.67–167.85 | 4,453,376 B | 5,824 | PASS |
| Rust | `rustc 1.99.1` | `-O3` | strip | off | off | lld | 6,049.7 | 7,225.4 | **37.97** | 36.06–40.02 | 269,312 B | 5,812 | PASS |
| Rust | `rustc 1.99.1` | `-O3` | `-g` | off | off | lld | 4,686.9 | 1,872.1 | 43.65 | 40.02–154.58 | 4,452,352 B | 5,808 | PASS |
| Rust | `rustc 1.99.1` | `-O3` | strip | off | thin | lld | 7,555.3 | 3,197.4 | 38.41 | 38.01–38.86 | 266,752 B | 5,800 | PASS |
| Rust | `rustc 1.99.1` | `-O3` | strip | off | fat | lld | 7,700.0 | 6,534.1 | 40.84 | 35.72–42.29 | 249,856 B | 5,800 | PASS |
| Go 1.27.4 | `gc` | default | DWARF | off | N/A | internal | 22,300.7 | **1,196.1** | **63.59** | 38.31–145.92 | 3,098,624 B | 12,268 | PASS |
| Go 1.27.4 | `gc` | default | `-s -w` | off | N/A | internal | 15,956.3 | 1,357.1 | 72.57 | 70.70–81.10 | 2,071,040 B | 12,304 | PASS |
| Go 1.27.4 | `gc` | `-N -l` | DWARF | off | N/A | internal | 21,346.8 | 1,237.7 | 83.04 | 80.90–199.18 | 3,085,312 B | 12,400 | PASS |
| Go 1.27.4 | `gc` | default | DWARF | off | N/A | gcc/lld (ext) | 19,795.3 | 3,614.1 | 75.74 | 71.76–258.21 | 4,149,760 B | 12,384 | PASS |
| Java 21 | C1+C2 (cold JVM) | tiered | lines | off | N/A | JVM | 681.3 | 1,981.0 | 267.74 | 93.67–1,126.38 | 3,299 B | 47,364 | PASS |
| Java 21 | C1+C2 (cold JVM) | tiered | `-g` | off | N/A | JVM | 1,396.8 | 466.3 | 98.92 | 94.73–302.50 | 4,196 B | 47,224 | PASS |
| Java 21 | C1 (cold JVM) | `TieredStopAtLevel=1` | lines | off | N/A | JVM | 681.3 | 1,981.0 | 97.01 | 92.81–177.09 | 3,299 B | 43,936 | PASS |
| Java 21 | `-Xint` (cold JVM) | interp | lines | off | N/A | JVM | 681.3 | 1,981.0 | 584.73 | 572.59–608.78 | 3,299 B | 41,836 | PASS |
| Java 21 | C2 (warm in-JVM) | C2 5w+5m | lines | off | N/A | JVM (in-proc) | 681.3 | 1,981.0 | **22.61**† | 22.43–22.72† | 3,299 B | 85,236 | PASS |

*†In-process steady-state kernel median (`wall_median_ms`: `244.60 ms` for C `--warm`; `340.07 ms` for Java `--warm`). Anchor re-check alongside Simple (`win_simple_matrix.json`): C `-O3` = `31.58 ms`, Rust `-O3` = `37.16 ms`, Go default = `48.09 ms`.*

---

## 4. Runtime Agent & Instrumentation Comparison

### 4.1 Cross-Language Runtime Agent Matrix (Windows x86_64 Measured + ARM64 Reference)

| System & Mode | Mechanism | Artifact / Size Delta | Build Delta | Startup / Process Delta | Steady / Runtime Overhead | Peak RSS Delta | Trace Output / Events |
|---|---|---|---|---|---|---|---|
| **Java 21 `-javaagent=dormant`** *(cold / warm)* | `premain` attach, no transform | +4,820 B (`spy_agent.jar`) | 0 ms | +19.8 ms warm wall | **+0.6%** in-JVM (`22.61 -> 22.74 ms`) | +4,092 / +6,196 KiB | Attach baseline only |
| **Java 21 `-javaagent=inactive`** *(cold / warm)* | ASM entry/exit hooks on 4 methods, `ACTIVE=false` | +4,820 B (`spy_agent.jar`) | 0 ms (JIT bytecode rewrite) | +45.0 ms warm wall | **+0.7%** in-JVM (`22.61 -> 22.77 ms`) | +6,176 / +10,080 KiB | `568,382` gated sites/iter |
| **Java 21 `-javaagent=count`** *(cold / warm)* | `ACTIVE=true`, counter increment | +4,820 B | 0 ms | +43.6 ms warm wall | **+6.2%** in-JVM (`22.61 -> 24.01 ms`) | +6,728 / +10,448 KiB | `568,382` events/iter (~23.7M/s) |
| **Java 21 `-javaagent=record`** *(cold / warm)* | `ACTIVE=true`, 65K ring buffer (`nanoTime` + id) | +4,820 B | 0 ms | +175.8 ms warm wall | **+66.6%** in-JVM (`22.61 -> 37.67 ms`) | +6,656 / +10,476 KiB | `568,382` events/iter (~15.1M/s) |
| **Java 21 JFR (`settings=default`)** *(cold / warm)* | `-XX:StartFlightRecording` | 0 B class | 0 ms | **+462.6 ms** warm wall (`802.71 ms`) | **+2.8%** in-JVM (`22.61 -> 23.24 ms`) | **+49,568 KiB** (`134,804 KiB`) | `269,487 B` `.jfr` |
| **Java 21 JFR (`settings=profile`)** *(cold / warm)* | `-XX:StartFlightRecording` | 0 B class | 0 ms | **+767.2 ms** warm wall (`1,107.28 ms`) | **+4.6%** in-JVM (`22.61 -> 23.64 ms`) | **+51,440 KiB** (`136,676 KiB`) | `261,708 B` `.jfr` |
| **Go 1.27.4 `runtime/pprof`** | Sampling CPU profiler | 0 B | 0 ms | +10.6 ms total (`74.16 ms`) | **+16.6%** (`63.59 -> 74.16 ms`) | +904 KiB (`13,172 KiB`) | `932 B` pprof |
| **Go 1.27.4 `runtime/trace` (`trace-file`)** | Flight/execution tracer | 0 B | 0 ms | +72.5 ms total (`136.09 ms`) | **+114.0%** (`63.59 -> 136.09 ms`) | +148 KiB (`12,416 KiB`) | `8,434 B` trace |
| **Go 1.27.4 `runtime/trace` (`trace-discard`)** | Tracer to `io.Discard` | 0 B | 0 ms | +77.9 ms total (`141.45 ms`) | **+122.4%** (`63.59 -> 141.45 ms`) | +44 KiB (`12,312 KiB`) | Trace stream discarded |
| **Go 1.27.4 `-race`** | Compile-time TSAN instrumentation | **+1,965,056 B** (`5.06 MB`) | +1,686 ms warm | - | **31.0×** (`63.59 -> 1,973.79 ms`) | **+26,056 KiB** (`38,324 KiB`) | Race detector |
| **Simple `rc71` `--xray` (`dev/O3`, Win x64)** | COFF `.xray$m` flag-guard slots (dormant) | **+2,098,176 B** (`.text +864 B`, `.data +2,097,152 B`!) | -4,361 ms warm (cached) | - | **+5.5%** (`90.29 -> 95.24 ms`) | -8 KiB (`8,268 KiB`) | Dormant flag-guard |
| **Simple `rc71` `--xray` (`dev/none`, Win x64)** | COFF `.xray$m` flag-guard slots (dormant) | **+2,098,176 B** | - | - | +15.0% (`263.11 -> 302.46 ms`) | +4 KiB (`8,280 KiB`) | Dormant flag-guard |
| **Simple `P3B` `--xray` (`dev/O3`, ARM64 ref)** | ELF XRay sleds (dormant) | +348.4 KB (`398.0 KB`) | +508 ms warm | - | **~0%** (`117.77 -> 117.40 ms`) | 0 KiB (`5,376 KiB`) | See ARM64 matrix |
| **Clang 23.1.2 `-fxray-instrument` (Win x64)** | N/A | - | - | - | - | - | **UNSUPPORTED** on Windows gnu/msvc |

### 4.2 Section-Level Byte Attribution & Budget Check (`doc/05_design/simple_native_build_modes.md` §5.1 & §7)

Inspecting `spl_dev_o3_dbg.exe` (`224,256 B`) vs `spl_dev_o3_xray.exe` (`2,322,432 B`) via `llvm-objdump -h` explains the Windows size jump completely:
- **`.text`**: `0x9096` (`37,014 B`) -> `0x93f6` (`37,878 B`) = **`+864 B`** (sleds + flag checks).
- **`.data`**: `0x0200` (`512 B`) -> `0x200200` (`2,097,664 B`) = **`+2,097,152 B` (`+2.0 MiB` on disk!)**.
- **Root cause verified in `src/runtime/xray/xray_llvm_runtime_windows.c:159-161`**: `__simple_xray_ring_v2` has a static non-zero initializer (`capacity = 65536`), forcing the compiler to materialize all `65536 * 32 B = 2.0 MiB` of `records[]` into `.data` inside every binary instead of `.bss` (or on-demand dynamic allocation)!
- **Comparison against `# Simple native build modes` budgets**:
  - Proposed balanced Spy executable budget: **`<= 10 KiB`** vs Spy-off external debug. On Windows today, `.text` only grew `+864 B`, but static ring initialization added `2,097,152 B` to `.data` (210× over budget), and dormant flag-guard check on every `mix_step` call added **`+5.5%`** runtime (`90.29 -> 95.24 ms`) vs the **`<= 1%`** inactive target (whereas ARM64 patchable ELF sleds achieved `~0%` inactive overhead, and Java `-javaagent=inactive` achieved `+0.7%` in-JVM steady overhead!).

---

## 5. Key Findings & Optimization Targets for PR 2 & PR 3

1. **Goal 2 (`# Simple native build modes`)**: Live probes confirmed `--profile=release` is still rejected, `--lto=thin` fails on `--entry` (and is ignored positionally), `SIMPLE_LINKER=internal` fails on Windows GNU (`unresolved external COFF symbol 'AcquireSRWLockExclusive'`), and `--profile=prod --debug` conflicts cleanly today. Implementing the unified resolver, presets, `simple.sdn` `profiles:`, `--explain-profile`, and `--lto`/`--spy`/`--debug-info`/`--debug-storage`/`--linker` resolves these directly.
2. **Goal 3 (`dev` Compile Speed Faster Than Go)**:
   - Baseline Simple `rc71` `dev` Hello (`31.1s` warm / `33.8s` changed) trails Go 1.27.4 (`2.75s` warm / `1.33s` changed) due to:
     - `runtime_object_cache_windows.spl` rehashing every `.dll`/`clang*.exe` in `llvm-mingw/bin` + 45 `.deps.sdn` header manifests + `simple-cc-verify` (`27–90s` in `phase=link`).
     - `mold.spl:77` spawning `sh.exe -c "which ld.lld"` on Windows.
     - `driver_pipeline_lowering.spl:764` (`mir_setup:warm_names`) taking `~1.9–4.2s`.
     - Coordinator spawn / SCV double-scan / `opt` + `clang` + `nm` subprocesses / triple `fsync` per capsule.
3. **Spy Binary Size Optimization Opportunity**: Moving `__simple_xray_ring_v2` into `.bss` / lazy attach allocation eliminates `2.0 MiB` of `.data` bloat from every Windows `--xray` executable.
