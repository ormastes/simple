# ARM64 Cross-Language Compiler & Linker Performance Matrix (2026-12-03)

## 1. Executive Summary

This report presents a live, end-to-end ARM64 (`aarch64-unknown-linux-gnu`) build-time, runtime-performance, binary-size, and peak-RSS matrix comparing **Simple** (LLVM 23.1.1 & Cranelift backends; `P3B` self-hosted and `phase2-runtime-capsule` producers), **C (Clang 23.1.1)**, **Rust (`rustc 1.100.0-nightly`)**, and **Go** (unavailable on host) across optimization, debug info, Spy/XRay instrumentation, LTO, and linker (`simple` internal ELF linker, `lld`, `mold`, GNU `ld`) dimensions.

Every single executable binary built across **all 44 built & timed matrix cells** (`42 PASS` + `2 UNSUPPORTED*` silent-ignore `--lto` builds: 11 Clang, 10 Rust, 9+2 Simple P3B LLVM, 5 Simple Capsule LLVM, 7 Simple Capsule Cranelift) was executed over **5 paired interleaved rounds** using a `vfork`+`wait4` C timing/RSS harness and verified to emit the exact same non-constant-foldable checksum: **`CHECKSUM=1379618796`**.

Key headline results (`prod` / `-O3`, stripped, `lld`):
- **Rust (`-O3 -C lto=thin`, `lld`)**: **49.94 ms** median (`49.58–95.83 ms`), `291.8 KB`, `3,576 KB` RSS (`-C lto=off`: **51.61 ms**, `199.9 ms` cold / `87.6 ms` warm build).
- **C (Clang 23.1.1 `-O3`, `lld`)**: **54.39 ms** median (`52.36–107.00 ms`), **`6.4 KB`**, **`2,912 KB`** RSS, `115.6 ms` cold build.
- **Simple `P3B` (LLVM 23.1.1 `prod/O3`, `lld`)**: **107.22 ms** median (`106.68–216.36 ms` — **1.97× Clang `-O3`**, **4.33× faster than Simple `dev/none`**), **`33.6 KB`**, `5,376 KB` RSS, `17,947.9 ms` cold / `15,137.2 ms` warm build (`phase=link` only `140–236 ms`).
- **Simple `Capsule` (LLVM 23.1.1 `prod/O3`, `lld`)**: **135.28 ms** median (`124.56–198.19 ms`), **`31.1 KB`**, `5,376 KB` RSS, **`2,208.3 ms` cold / `1,747.7 ms` warm build** (**8× faster host compile** than `P3B`).
- **Simple `Capsule` (LLVM 23.1.1 `prod/O3`, `simple` internal ELF linker)**: **125.66 ms** median (`124.72–134.36 ms`), **`42.6 KB`**, `5,376 KB` RSS, **`2,342.5 ms` cold / `2,696.5 ms` warm** (`phase=link` `1,136–1,485 ms`).
- **Simple `Capsule` (Cranelift `prod/O2`, `lld`)**: **150.22 ms** median (`142.93–310.06 ms` — **3.82× faster than Cranelift `dev/none`**, **1.40× of Simple P3B LLVM**), **`32.9 KB`**, `5,376 KB` RSS, **`1,355.0 ms` cold / `1,193.8 ms` warm build** (**fastest Simple cold build time**; `dev/none + --debug + lld` hit `1,150.4 ms` warm).
- **Simple `Capsule` (Cranelift `prod/O2`, `simple` internal ELF linker)**: **148.80 ms** median (`142.52–215.22 ms`), **`44.3 KB`**, `5,376 KB` RSS, `3,106.5 ms` cold / `2,351.9 ms` warm (`phase=link` `1,003–1,274 ms`).

---

## 2. Environment, Toolchain Inventory & Concurrent Load Disclosure

### 2.1 Host Hardware & OS
- **Host / Kernel**: `Linux thor 6.8.12-1021-tegra #1 SMP PREEMPT Thu Aug 6 21:56:04 PDT 2026 aarch64`
- **CPU**: 14-core ARM64 (`aarch64`, 1 thread/core, single cluster, NUMA node 0)
- **Memory**: `122 GiB` RAM, `0 B` swap

### 2.2 Concurrent Load Disclosure (Honest Context)
All builds and runtime measurements were collected on a **heavily loaded shared host**:
- Background bootstrap job **`task-1865`** was continuously executing 10 parallel `simple native-build --hir-shard=0..9/10` workers (`~10/14` cores saturated, `~86–89 GiB / 122 GiB` RAM resident), alongside peer verification lanes.
- Observed host load average during runs: **`16.23 / 13.97 / 13.28`** at start, **`22.45 / 21.75 / 19.99`** mid-run.
- Mitigation:
  1. All 44 executable binaries were timed in **5 paired, interleaved rounds** (alternating forward/reverse order across rounds) so every binary shared the exact same load window.
  2. We report **median wall ms** in the primary tables and record observed `[min, max]` ranges in §6 to expose scheduling jitter transparently.
  3. Because available RAM hovered near the default `24 GiB` `SIMPLE_BUILD_MEMORY_RESERVE_BYTES` gate, Simple builds used `SIMPLE_BUILD_MEMORY_RESERVE_BYTES=2147483648` (2 GiB) and `--threads 1`.

### 2.3 Toolchain & Capability Inventory

| Tool / Component | Version / Binary | Availability & Notes |
|---|---|---|
| `clang` / `clang++` | `clang version 23.1.1 (6dfe1677ab8dffbc6ec13d53a1e0215d75147689)`, `aarch64-unknown-linux-gnu` | **AVAILABLE** (`$LLVM_SYS_231_PREFIX/bin/clang`); supports `-O0..-O3`, `-g`, `-s`, `-flto=thin\|full` (with `lld`), `-fxray-instrument -fxray-instruction-threshold=1` |
| `gcc` | `gcc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0` | **AVAILABLE** (not in Clang/Rust/Go matrix scope) |
| `rustc` | `rustc 1.100.0-nightly (574ff7d98 2026-09-14)` (default active `nightly-2026-09-15-aarch64-unknown-linux-gnu`) | **AVAILABLE**; supports `-C opt-level=0..3`, `-C debuginfo=0\|2`, `-C strip=symbols`, `-C lto=thin\|fat`, `-C incremental=<dir>`, `-C link-arg=-fuse-ld=lld\|bfd` |
| `rustc` Cranelift (`-Z codegen-backend=cranelift`) | N/A | **UNAVAILABLE** (`failed to find a codegen-backends folder in sysroot`) |
| `rustc` XRay / Spy | N/A | **UNAVAILABLE** (no equivalent ARM64 XRay instrumentation flag in `rustc`) |
| `go` | N/A | **UNAVAILABLE** (`go` not installed on host) |
| `ld.lld` | `LLD 23.1.1 (6dfe1677ab8dffbc6ec13d53a1e0215d75147689)` | **AVAILABLE** (`$LLVM_SYS_231_PREFIX/bin/ld.lld`) |
| `ld` (`ld.bfd`) | `GNU ld (GNU Binutils for Ubuntu) 2.42` | **AVAILABLE** (`/usr/bin/ld`); lacks `LLVMgold.so` for Clang 23.1.1 LTO |
| `mold` | N/A | **UNAVAILABLE** (neither system `mold` nor bundled `bin/mold` installed) |
| `/usr/bin/time` | N/A | **UNAVAILABLE**; replaced by dedicated C `vfork`+`wait4` harness measuring kernel `rusage.ru_maxrss` (KiB) and `CLOCK_MONOTONIC` wall time with zero Python fork-RSS contamination |
| Simple `P3B` | `simple-bootstrap 1.0.0-rc.1` (`47 MB`, `phase3-b/simple`, `core-c-bootstrap`) | **AVAILABLE** for `--backend=llvm` (`--xray` works on `--profile=dev`); `--backend=cranelift` crashes (`SIGABRT` on trap stubs); `SIMPLE_LINKER=internal` panics (`bounds_check index=4 len=4`) |
| Simple `Capsule` | `simple-bootstrap 1.0.0-rc.1` (`182 MB`, `phase2-runtime-capsule/.../simple`, linked with `libsimple_native_all.a`) | **AVAILABLE** for BOTH `--backend=llvm` AND `--backend=cranelift`; supports `SIMPLE_LINKER=lld`, `SIMPLE_LINKER=ld`, and `SIMPLE_LINKER=internal` (in `prod` mode) |
| Simple `S_TEST` | `Simple Language v1.0.0-rc.1` (`197 MB`, Rust seed, `464f53c55335`) | **AVAILABLE** (bootstrap seed only; runs `native-build` via interpreted driver ~2 min startup; pure-Simple `P3B` and `Capsule` used per repo policy) |

### 2.4 Simple CLI Flag Capabilities Verified Live
- **Backends**: `--backend=llvm` (O0–O3), `--backend=cranelift` (O0–O2; rejects O3 by design; requires Cranelift-enabled producer such as `Capsule`). `--backend=llvm-lib` rejected in `P3B` essential composition (`PLUG-E-NOTFOUND`).
- **Profiles & Optimization**: `--profile=dev` (default `opt_level=0`, `debug_info=true`), `--profile=prod` (default `opt_level=3` on LLVM / `2` on Cranelift, `debug_info=false`). Note `--profile=release` is rejected (`TARGET-PROFILE-E-ARG: native profile must be dev or prod`). `--opt-level=<none|basic|standard|aggressive>` overrides optimization level independently.
- **Debug & Strip**: `--debug` / `-g`, `--strip`, `--no-strip`. Policy gate: `--profile=prod --debug` is rejected (`TARGET-PROFILE-E-CONFLICT: release and development both requested`); to combine full optimization with debug info, pass `--profile=dev --opt-level=aggressive --debug --no-strip` (or `--opt-level=standard` for Cranelift).
- **Spy / XRay**: `--xray` works with `--backend=llvm` + `--profile=dev` (both `opt=none` and `opt=aggressive`). Explicitly rejected on `--profile=prod` (`TARGET-PROFILE-E-CONFLICT: release forbids XRay instrumentation`) and on `--backend=cranelift` (`XRAY-E-UNSUPPORTED-TARGET: --xray is not supported with the Cranelift backend`).
- **LTO**: **UNSUPPORTED** in `native-build`. Coordinator route (`--entry ... --source ...`) returns `Error: unknown option: --lto=thin` / `--lto`. Positional route (`native-build src/bench.spl --lto=thin|full`) **silently ignores the flag** and produces byte-identical output (`sha256=fba27122428660a1`, `34,400` bytes).
- **Linkers**: `SIMPLE_LINKER=lld`, `SIMPLE_LINKER=ld`, `SIMPLE_LINKER=internal` (pure-Simple internal ELF linker; requires `--runtime-bundle core-c-bootstrap` and rejects `debug_info=true` with `internal engine: unsupported config field 'debug'`), `SIMPLE_LINKER=mold` (`UNAVAILABLE` on host).

---

## 3. Benchmark Workload & Verification

### 3.1 Workload Specification (`perf_kernel`)
All languages implement the exact same three-kernel deterministic integer workload with `seed = 1337 + argc * 17` (runtime argument-driven, preventing whole-program constant folding / DCE) and all intermediate arithmetic masked to 30/31 bits (`0x3FFFFFFF` / `0x7FFFFFFF`) so signed 64-bit arithmetic never overflows (zero UB in C/Rust/Simple):
1. **`kernel_sieve(250_000, seed)`**: Sieve of Eratosthenes over a 250,000-element `i64` array + prime count + per-prime `mix_step` helper calls (exercises branch-heavy inner loops, strided writes, and function-call overhead for XRay/inlining).
2. **`kernel_lcg(20_000_000, seed ^ c1)`**: 20,000,000-iteration integer LCG with 4-way branch dispatch (`state & 3`) and XOR/shift/multiply accumulation (exercises pure scalar integer ALU throughput and branch prediction).
3. **`kernel_array(262_144, 8, seed ^ c2)`**: 262,144-element (`2 MiB` raw `i64`) array initialization + 8 passes of strided read-modify-write (`stride = (p_iter * 131 + 17) & mask`) + final `mix_step` fold (exercises memory bandwidth, cache/indexing codegen, and bounds-check cost).
4. **Final reduction**: `total = (c1 ^ (c2 * 3) ^ (c3 * 5)) & 0x7FFFFFFF`, printed as `CHECKSUM=<total>`.

### 3.2 Non-DCE & Determinism Verification
- Invoked with 1 argument (`./bin bench`, `argc=2`, `seed=1371`): **`CHECKSUM=1379618796`** across **all 44/44 built binaries** (220/220 timed runs).
- Invoked with 2 arguments (`./bin bench extra`, `argc=3`, `seed=1388`): **`CHECKSUM=90660334`** (proving live runtime dependence on `argc` and zero DCE).

<details>
<summary>Exact Benchmark Source (Simple, C, Rust)</summary>

**Simple (`/tmp/arm64-perf-matrix/spl_repo/src/bench.spl`)**
```simple
extern fn rt_cli_get_args() -> [text]

fn mix_step(acc: i64, x: i64) -> i64:
    var v: i64 = ((acc ^ x) * 31 + (x >> 3) + 17) & 2147483647
    if (v & 1) == 0:
        v = (v ^ (v >> 5)) & 2147483647
    else:
        v = (v + (v >> 7) + 13) & 2147483647
    v

fn kernel_sieve(limit: i64, seed: i64) -> i64:
    var flags: [i64] = []
    var i: i64 = 0
    while i < limit:
        flags.push(1)
        i = i + 1
    flags[0] = 0
    flags[1] = 0
    var p: i64 = 2
    while p * p < limit:
        if flags[p] != 0:
            var m: i64 = p * p
            while m < limit:
                flags[m] = 0
                m = m + p
        p = p + 1
    var acc: i64 = seed & 2147483647
    var count: i64 = 0
    i = 2
    while i < limit:
        if flags[i] != 0:
            count = count + 1
            acc = mix_step(acc, (i + count) & 2147483647)
        i = i + 1
    (acc ^ count) & 2147483647

fn kernel_lcg(iters: i64, seed: i64) -> i64:
    var state: i64 = (seed ^ 987654321) & 2147483647
    var acc: i64 = seed & 2147483647
    var i: i64 = 0
    while i < iters:
        state = (state * 1103515245 + 12345) & 2147483647
        val tag: i64 = state & 3
        if tag == 0:
            acc = (acc + (state >> 4)) & 2147483647
        elif tag == 1:
            acc = (acc ^ (state >> 3)) & 2147483647
        elif tag == 2:
            acc = (acc + ((state & 1023) * 7)) & 2147483647
        else:
            acc = ((acc ^ state) + (i & 255)) & 2147483647
        i = i + 1
    (acc ^ state) & 2147483647

fn kernel_array(n: i64, passes: i64, seed: i64) -> i64:
    val mask: i64 = n - 1
    var arr: [i64] = []
    var s: i64 = seed & 1073741823
    var i: i64 = 0
    while i < n:
        s = (s * 1664525 + 1013904223) & 1073741823
        arr.push(s)
        i = i + 1
    var p_iter: i64 = 0
    while p_iter < passes:
        val stride: i64 = (p_iter * 131 + 17) & mask
        var idx: i64 = 0
        while idx < n:
            val j: i64 = (idx + stride) & mask
            val v: i64 = (arr[idx] ^ arr[j]) + ((idx + p_iter) & 255)
            arr[idx] = v & 1073741823
            idx = idx + 1
        p_iter = p_iter + 1
    var acc: i64 = seed & 2147483647
    var idx: i64 = 0
    while idx < n:
        acc = mix_step(acc, arr[idx])
        idx = idx + 1
    acc & 2147483647

fn main() -> i64:
    val args = rt_cli_get_args()
    val argc: i64 = args.len()
    val seed: i64 = 1337 + (argc * 17)
    val c1: i64 = kernel_sieve(250000, seed)
    val c2: i64 = kernel_lcg(20000000, seed ^ c1)
    val c3: i64 = kernel_array(262144, 8, seed ^ c2)
    val total: i64 = (c1 ^ (c2 * 3) ^ (c3 * 5)) & 2147483647
    print "CHECKSUM={total}"
    0
```

**C (`/tmp/arm64-perf-matrix/src/bench.c`)** and **Rust (`/tmp/arm64-perf-matrix/src/bench.rs`)** implement the exact same functions, constants, loop bounds, and reduction order using `int64_t` (`malloc`/`free`) and `i64` (`Vec<i64>`).

</details>

### 3.3 Measurement Methodology
- **Cold Build (ms)**: Fresh empty build/cache directory (`--cache-dir <fresh>` for Simple; `-C incremental=<fresh>` for Rust where compatible with LTO; cold invocation for Clang).
- **Warm Build (ms)**:
  - **Simple**: Same `--cache-dir` populated by the cold run, with only `-o <bin>` removed so HIR/MIR/object caches hit and relink executes (`[mir-shard] resume: adopted=1 requeued=0`).
  - **Rust**: Same `-C incremental=<dir>` (for non-LTO builds) or immediate repeat invocation (LTO forbids `-C incremental`).
  - **Clang**: Immediate repeat single-TU build (OS page-cache warm; Clang has no built-in single-TU object cache).
- **Run Median (ms) & Max RSS (KB)**: 5 paired interleaved rounds executed via a compiled C `vfork`+`wait4` harness (`/tmp/arm64-perf-matrix/measure_one`) recording `CLOCK_MONOTONIC` wall time and Linux `rusage.ru_maxrss` (KiB).

---

## 4. Combinations Tables

### 4.1 Table 1 — Cross-Language Headline Comparison (Best Optimized & Fast Dev Configurations)

| Lang | Backend | Opt | Debug | Spy | LTO | Linker | Cold Build (ms) | Warm Build (ms) | Run Median (ms) | Binary Size | Max RSS (KB) | Checksum | Status |
|---|---|---|---|---|---|---|---:|---:|---:|---:|---:|---|---|
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off | off | thin | lld | 2,587.4 | 2,483.2 | 49.94 | 291.8 KB | 3,576 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off | off | off | lld | 199.9 | 87.6 | 51.61 | 309.6 KB | 3,700 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off | off | off | lld | 115.6 | 116.7 | 54.39 | 6.4 KB | 2,912 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off | on (xray) | off | lld | 85.3 | 126.9 | 54.34 | 217.4 KB | 4,848 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | lld | 17,947.9 | 15,137.2 | 107.22 | 33.6 KB | 5,376 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | full (`dev/O3`) | on (`--debug`) | on (`--xray`) | off | lld | 15,880.0 | 16,032.3 | 114.85 | 398.0 KB | 5,504 | 1379618796 | PASS |
| Simple (`Capsule`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | simple (internal) | 2,342.5 | 2,696.5 | 125.66 | 42.6 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | lld | 2,208.3 | 1,747.7 | 135.28 | 31.1 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | full (`prod/O2`) | off (`--strip`) | off | off | simple (internal) | 3,106.5 | 2,351.9 | 148.80 | 44.3 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | full (`prod/O2`) | off (`--strip`) | off | off | lld | 1,355.0 | 1,193.8 | 150.22 | 32.9 KB | 5,376 | 1379618796 | PASS |
| Go | `gc` | - | - | - | - | - | - | - | - | - | - | - | UNAVAILABLE (`go` not installed) |

---

### 4.2 Table 2 — Full Simple Combinations Matrix (`Backend × Opt × Debug × Spy × LTO × Linker`)

All passing Simple builds used positional `native-build src/bench.spl --mode one-binary --threads 1 --runtime-bundle core-c-bootstrap --runtime-path "$RUNTIME_CAPSULE"`. Internal `phase=link` times are reported in §6.2.

| Lang | Backend | Opt | Debug | Spy | LTO | Linker | Cold Build (ms) | Warm Build (ms) | Run Median (ms) | Binary Size | Max RSS (KB) | Checksum | Status |
|---|---|---|---|---|---|---|---:|---:|---:|---:|---:|---|---|
| Simple (`P3B`) | LLVM 23.1.1 | off (`dev/none`) | off (`--strip`) | off | off | lld | 15,111.9 | 14,167.4 | 463.87 | 48.1 KB | 5,376 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | off (`dev/none`) | on (`--debug`) | off | off | lld | 15,726.3 | 17,571.6 | 544.91 | 67.2 KB | 5,376 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | off (`dev/none`) | on (`--debug`) | on (`--xray`) | off | lld | 17,303.7 | 23,621.5 | 451.90 | 416.5 KB | 5,632 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | off (`dev/none`) | off (`--strip`) | off | off | ld | 18,367.1 | 18,898.2 | 462.01 | 66.2 KB | 5,504 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | standard (`prod/O2`) | off (`--strip`) | off | off | lld | 29,873.3 | 19,664.2 | 108.18 | 31.9 KB | 5,376 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | lld | 17,947.9 | 15,137.2 | 107.22 | 33.6 KB | 5,376 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | full (`dev/O3`) | on (`--debug`) | off | off | lld | 14,197.4 | 14,493.7 | 109.25 | 49.6 KB | 5,376 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | full (`dev/O3`) | on (`--debug`) | on (`--xray`) | off | lld | 15,880.0 | 16,032.3 | 114.85 | 398.0 KB | 5,504 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | full (`prod/O3`) | on (`--debug`) | off | off | lld | - | - | - | - | - | - | UNSUPPORTED (`TARGET-PROFILE-E-CONFLICT`: release+dev) |
| Simple (`P3B`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | on (`--xray`) | off | lld | - | - | - | - | - | - | UNSUPPORTED (`TARGET-PROFILE-E-CONFLICT`: release forbids XRay) |
| Simple (`P3B`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | ld | 15,156.2 | 17,786.7 | 113.84 | 66.2 KB | 5,504 | 1379618796 | PASS |
| Simple (`P3B`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | simple (internal) | - | - | - | - | - | - | FAIL (`PANIC: bounds_check intrinsic index=4 len=4`) |
| Simple (`P3B`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | thin (`--lto=thin`) | lld | 17,943.5* | 17,854.1* | 107.20* | 33.6 KB* | 5,376* | 1379618796 | UNSUPPORTED (positional silently ignores `--lto=thin`; identical SHA-256 `fba27122`; `--entry` rejects) |
| Simple (`P3B`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | full (`--lto=full`) | lld | 17,087.6* | 15,778.8* | 108.13* | 33.6 KB* | 5,376* | 1379618796 | UNSUPPORTED (positional silently ignores `--lto=full`; identical SHA-256 `fba27122`; `--entry` rejects) |
| Simple (`P3B`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | mold | - | - | - | - | - | - | UNAVAILABLE (`mold` not installed) |
| Simple (`P3B`) | Cranelift | full (`prod/O2`) | off (`--strip`) | off | off | lld | - | - | - | - | - | - | FAIL (`SIGABRT`: `P3B` links Cranelift trap stubs) |
| Simple (`Capsule`) | LLVM 23.1.1 | off (`dev/none`) | off (`--strip`) | off | off | lld | 1,382.3 | 1,506.4 | 572.41 | 47.1 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | LLVM 23.1.1 | off (`dev/none`) | on (`--debug`) | on (`--xray`) | off | lld | 2,458.2 | 2,373.2 | 596.65 | 415.1 KB | 5,632 | 1379618796 | PASS |
| Simple (`Capsule`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | lld | 2,208.3 | 1,747.7 | 135.28 | 31.1 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | ld | 2,427.1 | 1,299.5 | 133.68 | 66.2 KB | 5,504 | 1379618796 | PASS |
| Simple (`Capsule`) | LLVM 23.1.1 | full (`prod/O3`) | off (`--strip`) | off | off | simple (internal) | 2,342.5 | 2,696.5 | 125.66 | 42.6 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | off (`dev/none`) | off (`--strip`) | off | off | lld | 2,085.9 | 1,240.5 | 574.34 | 48.6 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | off (`dev/none`) | on (`--debug`) | off | off | lld | 1,364.3 | 1,150.4 | 553.68 | 67.3 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | off (`dev/none`) | on (`--debug`) | on (`--xray`) | off | lld | - | - | - | - | - | - | UNSUPPORTED (`XRAY-E-UNSUPPORTED-TARGET`: Cranelift) |
| Simple (`Capsule`) | Cranelift | off (`dev/none`) | off (`--strip`) | off | off | ld | 1,360.1 | 1,179.6 | 646.31 | 66.2 KB | 5,504 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | off (`dev/none`) | off (`--strip`) | off | off | simple (internal) | - | - | - | - | - | - | UNSUPPORTED (`internal:elf` rejects `dev` `debug` config field) |
| Simple (`Capsule`) | Cranelift | full (`prod/O2`) | off (`--strip`) | off | off | lld | 1,355.0 | 1,193.8 | 150.22 | 32.9 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | full (`dev/O2`) | on (`--debug`) | off | off | lld | 1,383.9 | 1,235.1 | 146.65 | 45.4 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | full (`prod/O2`) | on (`--debug`) | off | off | lld | - | - | - | - | - | - | UNSUPPORTED (`TARGET-PROFILE-E-CONFLICT`: release+dev) |
| Simple (`Capsule`) | Cranelift | full (`prod/O2`) | off (`--strip`) | off | off | ld | 1,453.5 | 1,154.5 | 150.12 | 66.2 KB | 5,504 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | full (`prod/O2`) | off (`--strip`) | off | off | simple (internal) | 3,106.5 | 2,351.9 | 148.80 | 44.3 KB | 5,376 | 1379618796 | PASS |
| Simple (`Capsule`) | Cranelift | full (`prod/O2`) | off (`--strip`) | off | thin / full | lld | - | - | - | - | - | - | UNSUPPORTED (`native-build` has no LTO flag) |
| Simple (`Capsule`) | Cranelift | full (`prod/O2`) | off (`--strip`) | off | off | mold | - | - | - | - | - | - | UNAVAILABLE (`mold` not installed) |

*\*Measured numbers shown for `--lto=thin|full` on positional `native-build` reflect the silent-ignore bug (non-LTO build identical to `lto=off`).*

---

### 4.3 Table 3 — Full Clang (C) / Rust / Go Combinations Matrix

| Lang | Backend | Opt | Debug | Spy | LTO | Linker | Cold Build (ms) | Warm Build (ms) | Run Median (ms) | Binary Size | Max RSS (KB) | Checksum | Status |
|---|---|---|---|---|---|---|---:|---:|---:|---:|---:|---|---|
| C (Clang) | LLVM 23.1.1 | off (`-O0`) | off (`-s`) | off | off | lld | 89.9 | 89.4 | 184.19 | 7.0 KB | 2,908 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | off (`-O0`) | on (`-g`) | off | off | lld | 65.1 | 89.8 | 196.79 | 13.1 KB | 2,908 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | off (`-O0`) | on (`-g`) | on (xray) | off | lld | 65.1 | 78.0 | 182.85 | 721.8 KB | 4,848 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | off (`-O0`) | off (`-s`) | off | off | ld | 41.2 | 40.8 | 143.40 | 66.1 KB | 2,908 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off (`-s`) | off | off | lld | 115.6 | 116.7 | 54.39 | 6.4 KB | 2,912 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | on (`-g`) | off | off | lld | 90.8 | 112.4 | 55.25 | 13.7 KB | 2,912 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off (`-s`) | on (xray) | off | lld | 85.3 | 126.9 | 54.34 | 217.4 KB | 4,848 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | on (`-g`) | on (xray) | off | lld | 131.8 | 137.8 | 64.35 | 657.3 KB | 4,848 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off (`-s`) | off | thin | lld | 147.0 | 127.2 | 58.45 | 6.4 KB | 2,912 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off (`-s`) | off | full | lld | 93.8 | 115.7 | 59.21 | 6.4 KB | 2,912 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off (`-s`) | off | off | ld | 70.7 | 104.4 | 59.39 | 66.1 KB | 2,908 | 1379618796 | PASS |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off (`-s`) | off | thin | ld | - | - | - | - | - | - | FAIL (`ld.bfd`: `LLVMgold.so` not found) |
| C (Clang) | LLVM 23.1.1 | full (`-O3`) | off (`-s`) | off | off | mold | - | - | - | - | - | - | UNAVAILABLE (`mold` not installed) |
| Rust | LLVM (`rustc 1.100`) | off (`-O0`) | off (`strip`) | off | off | lld | 176.9 | 140.2 | 234.32 | 320.2 KB | 3,704 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | off (`-O0`) | on (`-g`) | off | off | lld | 167.4 | 111.8 | 218.56 | 4.50 MB | 3,704 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | off (`-O0`) | off (`strip`) | off | off | ld | 185.9 | 119.9 | 211.55 | 324.9 KB | 3,700 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off (`strip`) | off | off | lld | 199.9 | 87.6 | 51.61 | 309.6 KB | 3,700 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | on (`-g`) | off | off | lld | 315.4 | 186.1 | 61.03 | 4.50 MB | 3,700 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off (`strip`) | off | thin | lld | 2,587.4 | 2,483.2 | 49.94 | 291.8 KB | 3,576 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off (`strip`) | off | full (`fat`) | lld | 3,019.1 | 2,834.9 | 51.12 | 266.4 KB | 3,580 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off (`strip`) | off | off | ld | 220.1 | 166.0 | 49.98 | 324.9 KB | 3,696 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off (`strip`) | off | thin | ld | 2,959.1 | 2,720.4 | 50.97 | 324.8 KB | 3,568 | 1379618796 | PASS |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off (`strip`) | off | full (`fat`) | ld | 2,516.6 | 2,719.8 | 49.98 | 324.7 KB | 3,568 | 1379618796 | PASS |
| Rust | Cranelift (`-Z`) | any | any | off | off | lld | - | - | - | - | - | - | UNAVAILABLE (`rustc-codegen-cranelift` not installed) |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off | on (xray) | off | lld | - | - | - | - | - | - | UNAVAILABLE (no ARM64 XRay flag in `rustc`) |
| Rust | LLVM (`rustc 1.100`) | full (`-O3`) | off | off | off | mold | - | - | - | - | - | - | UNAVAILABLE (`mold` not installed) |
| Go | `gc` | default / `-N -l` / `-s -w` | off / on | off | N/A | internal / `lld` / `ld` / `mold` | - | - | - | - | - | - | UNAVAILABLE (`go` toolchain not installed on host) |

---

## 5. Recommended Profile Combinations (Simple on ARM64)

Based directly on the measured ARM64 build-time, runtime-performance, binary-size, and peak-RSS data above, below are the recommended Simple profile configurations — separating **what is available and verified today on `release/1.0.0`** from the **next-step upgrade target** once LTO, `mold`, Cranelift-P4b, and fast coordinator startup land.

### 5.1 Summary Table — Recommended Profile Combinations

| Profile | Availability Tier | Backend | Opt | Debug | Spy | LTO | Linker | Exact CLI Flags & Env | Measured Cold / Warm Build | Measured Run Median | Binary Size / Max RSS | Key Trade-Offs |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| **`dev` (default)** | **Today (`release/1.0.0`)** | Cranelift (`Capsule`) | `off` (`none`) *(or `standard`/O2 if running heavy loops)* | `on` (`--debug --no-strip`) | `off` | `off` | `lld` | `SIMPLE_LINKER=lld simple native-build <file>.spl --backend=cranelift --profile=dev --debug --no-strip` | **1,364 ms / 1,150 ms** (`link=176–178 ms`) | **553.68 ms** *(or **146.65 ms** with `--opt-level=standard` at **1,384 / 1,235 ms** build!)* | **67.3 KB / 5,376 KB** *(45.4 KB at O2)* | Fastest edit-compile-link turnaround on ARM64 (**1.15–1.38 s**). Adding `--opt-level=standard` (Cranelift O2) costs only **+20–85 ms** build time while cutting runtime **3.8×** (`554 -> 147 ms`)! On LLVM-only `P3B`, substitute `--backend=llvm` (`15.7s / 17.6s` today until P3B host-perf fix lands). |
| **`dev` (default)** | **Next-step upgrade** | Cranelift (`P4b` unified binary) | `standard` (O2) or `none` | `on` (`--debug --no-strip`) | `off` | `off` | `mold` (fallback `lld`) | `SIMPLE_LINKER=mold simple native-build <file>.spl --backend=cranelift --profile=dev --opt-level=standard --debug --no-strip` | Est. `<400 ms` warm once P4b fast startup + `mold` land | ~145 ms | ~45 KB / 5,376 KB | Unifies Cranelift into the pure-Simple `P4b` binary (removing `P3B` trap stubs) and replaces `lld` with `mold` for large multi-file link speedups. |
| **`debug`** | **Today (`release/1.0.0`)** | LLVM 23.1.1 (`Capsule` fast build / `P3B` fastest codegen) | `off` (`none`) for step-debugging; **`full` (`--opt-level=aggressive`)** for perf/Spy profiling | `on` (`--debug --no-strip`) | **`on` (`--xray`)** | `off` | `lld` | `SIMPLE_LINKER=lld simple native-build <file>.spl --backend=llvm --profile=dev --opt-level=aggressive --debug --no-strip --xray` | `P3B`: **15,880 / 16,032 ms** (`link=770–791 ms`); `Capsule` (`none`): **2,458 / 2,373 ms** | `P3B`: **114.85 ms** (`dev/O3 + xray`, only **+5.1%** vs non-xray `109.25 ms`!); `Capsule` (`none`): **596.65 ms** | `P3B`: **398.0 KB / 5,504 KB** (`416.5 KB / 5,632 KB` at O0); `Capsule` (`none`): **415.1 KB / 5,632 KB** | **LLVM is mandatory for Spy/XRay** (Cranelift rejects `--xray` with `XRAY-E-UNSUPPORTED-TARGET`). Using `--profile=dev --opt-level=aggressive --debug --no-strip --xray` keeps full DWARF + XRay sleds at near-release speed (**114.85 ms**, +5.1% overhead) while obeying the `--profile=prod` XRay/debug guard. |
| **`debug`** | **Next-step upgrade** | LLVM 23.1.1 (or native backend with XRay sleds) | `basic`/`aggressive` | `on` (`--debug --no-strip`) | `on` (`--xray`) | `off` | `mold` (fallback `lld`) | Same CLI + fast `P4` coordinator startup + `mold` | Est. `<2 s` cold / `<1 s` warm | ~110–115 ms | ~398 KB / 5,504 KB | Fixes `P3B`'s ~14 s startup penalty and adds fast `mold` linking for large debug binaries (which grow 6–12× when XRay + DWARF are linked). |
| **`release`** | **Today (`release/1.0.0`)** | LLVM 23.1.1 (`P3B` for peak runtime; `Capsule` for fast build) | **`full` (`--profile=prod --opt-level=aggressive`)** | `off` (`--strip`) | `off` | `off` *(not yet exposed)* | **`lld`** *(or `internal` on `Capsule` if zero-external-tool linking required)* | `SIMPLE_LINKER=lld simple native-build <file>.spl --backend=llvm --profile=prod --opt-level=aggressive --strip` | `P3B`: **17,948 / 15,137 ms** (`link=140–236 ms`); `Capsule`: **2,208 / 1,748 ms** | **`P3B`: 107.22 ms** (`Capsule`: 135.28 ms) | **33.6 KB / 5,376 KB** (`Capsule`: 31.1 KB; **2× smaller than GNU `ld`'s 66.2 KB**) | Peak ARM64 runtime speed (**4.33× faster than `dev/none`**, **1.40× faster than Cranelift O2**, within **1.97× of Clang `-O3`**) and compact **31–34 KB** stripped binary via `lld`. `SIMPLE_LINKER=internal` works on `Capsule` (`125.66 ms`, `42.6 KB`) at a `~5–7×` link-time cost (`1,136–1,485 ms` vs `194–228 ms` `lld`). |
| **`release`** | **Next-step upgrade** | LLVM 23.1.1 (`P4` release binary) | `full` (`prod/O3`) | `off` (`--strip`) | `off` | **`thin` (`--lto=thin`)** *(opt-in `--lto=full` for peak size/speed)* | **`lld`** *(required for LLVM ThinLTO)* | `SIMPLE_LINKER=lld simple native-build <file>.spl --backend=llvm --profile=prod --opt-level=aggressive --strip --lto=thin` | Est. `<2.5 s` cold on single TU (parallel ThinLTO scales cleanly on multi-module apps) | Est. `<100 ms` (plus cross-module inlining & array/runtime call devirtualization) | Est. `<30 KB` / `<5,200 KB` | Wiring real `--lto=thin\|full` through `native-build` + `ld.lld` unlocks cross-module inlining between user `.spl` modules and `core-c-bootstrap` runtime helpers (like `rt_array_get`/`set`), directly closing the remaining ~2× gap vs C/Rust. |

### 5.2 Rationale Behind Each Recommendation
1. **Why Cranelift + `--opt-level=standard` + `lld` wins `dev`**: On `Capsule`, Cranelift `dev/O2 + --debug` builds in **1,383.9 ms cold / 1,235.1 ms warm** — essentially identical to `dev/none` (`1,364.3 / 1,150.4 ms`, `<20 ms` cold difference) — while delivering **3.78× faster execution (`146.65 ms` vs `553.68 ms`)** and a **32% smaller binary (`45.4 KB` vs `67.3 KB`)**. Developers get near-instant builds *and* responsive test runs.
2. **Why LLVM + `--profile=dev --opt-level=aggressive --debug --no-strip --xray` + `lld` wins `debug`**: Cranelift cannot emit XRay sleds, and `--profile=prod` forbids both `--debug` and `--xray`. Combining `--profile=dev` with `--opt-level=aggressive --debug --no-strip --xray` keeps full DWARF symbols and runtime Spy instrumentation while incurring only **+5.1% runtime overhead (`114.85 ms` vs `109.25 ms`)**.
3. **Why LLVM `P3B` + `--profile=prod --opt-level=aggressive --strip` + `lld` wins `release`**: `P3B`'s newer LLVM lowering runs **21% faster than `Capsule` LLVM** (`107.22 ms` vs `135.28 ms`) and **29% faster than Cranelift O2** (`150.22 ms`). Pairing with `lld` avoids GNU `ld`'s 64 KB ARM64 page-padding bloat (`33.6 KB` vs `66.2 KB`) and links **5–7× faster** than the pure-Simple internal ELF linker (`140–236 ms` vs `1,003–1,485 ms`).

---

## 6. Deep-Dive Findings, Bottlenecks & Optimization Opportunities

### 6.1 Runtime Variance & Codegen Analysis (5 Paired Interleaved Rounds)
- **C (`-O3`, `lld`)**: `54.39 ms` median `[52.36–107.00 ms]`; `-O0`: `184.19 ms` `[100.38–194.41 ms]` (**3.39× speedup**).
- **Rust (`-O3`, `lld`)**: `51.61 ms` median `[48.85–101.87 ms]` (`lto=thin`: `49.94 ms` `[49.58–95.83 ms]`); `-O0`: `234.32 ms` `[209.27–273.67 ms]` (**4.54× speedup**).
- **Simple `P3B` LLVM (`prod/O3`, `lld`)**: `107.22 ms` median `[106.68–216.36 ms]`; `dev/none`: `463.87 ms` `[444.33–587.64 ms]` (**4.33× speedup**). `standard (O2)` (`108.18 ms`) is within `<1%` of `aggressive (O3)` (`107.22 ms`).
- **Simple `Capsule` Cranelift (`prod/O2`, `lld`)**: `150.22 ms` median `[142.93–310.06 ms]`; `dev/none`: `574.34 ms` `[533.02–629.32 ms]` (**3.82× speedup**).
- **Why Simple `P3B` LLVM is `1.97×` of Clang `-O3` (`107.22 ms` vs `54.39 ms`)**:
  - `kernel_lcg` compiles to tight native ARM64 integer instructions, whereas `kernel_sieve` and `kernel_array` use Simple's dynamic `[i64]` list (`arr.push(...)`, `arr[idx] = ...`), incurring runtime/bounds-checked list accesses and `5,376 KB` RSS vs C's `2,912 KB` and Rust's `3,700 KB`.
  - **Opportunity**: Adding unboxed fixed/slice `i64` buffer lowering or bounds-check hoisting + ThinLTO inlining of `core-c-bootstrap` runtime array accessors can close most of the remaining `2×` gap.

### 6.2 Linker Comparison (`lld` vs `ld` vs `simple` internal ELF linker vs `mold`)
Extracted directly from Simple's `[build] phase=link` telemetry (`dt_ms`):
- **`lld` (LLD 23.1.1)**: **`95–236 ms`** typical link time (non-XRay; one `10,935 ms` concurrent-load cold outlier on `P3B prod/O2`), **`718–923 ms`** (with `--xray` runtime), **`31.1–33.6 KB`** stripped Simple binary, **`6.4 KB`** stripped C binary. Supports Clang `-flto=thin|full`.
- **GNU `ld` (`ld.bfd 2.42`)**: **`189–275 ms`** link time on Simple, **`66.1–66.2 KB`** stripped binaries (**2× larger** on Simple and **10× larger** on C due to GNU `ld`'s 64 KB ARM64 max-page-size ELF segment alignment). Fails on Clang LTO (`LLVMgold.so` missing).
- **`simple (internal)` pure-Simple ELF linker**:
  - Works on `Capsule` (`prod` mode) for **both LLVM (`125.66 ms` run, `42.6 KB`) and Cranelift (`148.80 ms` run, `44.3 KB`)**.
  - Link phase takes **`1,003–1,485 ms`** (**5–7× slower than `lld`** on a single-module binary).
  - Rejects `dev` builds cleanly (`internal engine: unsupported config field 'debug'`).
  - **Regression bug on `P3B`**: panics during `phase=link` with **`PANIC: bounds_check intrinsic index=4 len=4`**.
- **`mold`**: Not installed on host (`UNAVAILABLE`).

### 6.3 Concrete Bugs & High-Leverage Engineering Opportunities Discovered
1. **P0 — `P3B` ~10× Host Build Startup Overhead (`15–18 s` vs `Capsule` `1.35–2.2 s`)**:
   - Even on a warm cache hit (`[mir-shard] resume: adopted=1 requeued=0`, `phase=link = 140–189 ms`), `P3B` spent **`~15 seconds`** before `phase=load_sources`, whereas `Capsule` completed the entire cold compile+link in **`1.35–2.21 s`**.
   - Additionally, default `--threads` (multi-worker pool on a 1-file repo) inflated `P3B` cold/warm builds from `17.9s / 15.1s` (`--threads 1` positional) up to `67.1s / 52.8s`!
   - **Action**: Profile `P3B`'s pre-`load_sources` coordinator/capsule-SHA256 path, skip spawning multi-worker pools when `file_count <= 2`, and verify `P3B` itself is compiled at `prod/O3` without debug/check overhead.
2. **P0 — `P3B` `SIMPLE_LINKER=internal` Regression (`PANIC: bounds_check intrinsic index=4 len=4`)**:
   - `Capsule` links the exact same ARM64 object + `core-c-bootstrap` runtime cleanly with `SIMPLE_LINKER=internal` (`42.6–44.3 KB`, `PASS`), while `P3B` panics in `phase=link`. Fix the 4-element bounds error in the internal ELF linker on `P3B`.
3. **P1 — `SIMPLE_CACHE_MAX_BYTES=200G` Unit-Suffix Parsing Bug**:
   - Passing `SIMPLE_CACHE_MAX_BYTES=200G` parses as **`200` bytes** (ignoring the `G` suffix!), causing `error: cache storage cap reached ... would exceed the hard limit 210; write refused, build continues uncached`. Only numeric bytes (`214748364800`) work today.
   - **Action**: Support `K`/`M`/`G`/`T` (and `KiB`/`MiB`/`GiB`) suffixes in the cache-cap parser, or emit a fail-fast parse error on non-numeric suffixes.
4. **P1 — Silent-Ignore `--lto` Flag Bug & Missing ThinLTO Wiring in `native-build`**:
   - Coordinator route (`--entry --source`) properly rejects `--lto=thin`, but positional `native-build <file>.spl --lto=thin|full` silently drops unknown `--lto=*` flags and emits a byte-identical non-LTO binary (`sha256=fba27122428660a1`).
   - **Action**: Reject unknown flags in positional `native-build` (`bootstrap_main.spl`), then wire `--lto=off|thin|full` through the LLVM backend (`-flto=thin|full` / LLVM bitcode emit + `ld.lld`).
5. **P2 — `P3B` Cranelift Trap Stubs & `internal:elf` Speed**:
   - Ensure the next-stage unified self-hosted binary (`P4b`) links the real Cranelift bridge (matching `Capsule`) so users don't need separate binaries for Cranelift vs LLVM, and optimize `internal:elf` link time (`1,003–1,485 ms` -> `<300 ms`) + debug-section passthrough.
6. **P2 — Install `mold` (and optionally `go` / `rustc-codegen-cranelift`) on ARM64 CI Host**:
   - Installing ARM64 `mold` will allow benchmarking Simple's existing `SIMPLE_LINKER=mold` integration directly against `lld` on large multi-module compiler self-host links.
