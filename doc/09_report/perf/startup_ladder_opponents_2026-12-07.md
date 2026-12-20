# Startup Ladder Against Opponents — ARM64 Linux Host Report (2026-12-07)

**Date:** 2026-12-07 (KST)  
**Branch / Base:** `work/perf-q2-harness-startup-report-20261207` on `release/1.0.0` (`e448b2cd341`)  
**Host:** `Linux 6.17.0-1032-nvidia aarch64` (ARM64)  
**Scope:** 6-tier startup, binary size, `DT_NEEDED`, and true child peak RSS (`wait4(RUSAGE).ru_maxrss`) ladder comparing Simple producers against C (`gcc`, `clang+lld`, `clang+mold`), Rust, Python 3, Node.js, and Java 8 (`go` and `bun` marked `unavailable`).  
**Honesty Rule:** Every number below was directly measured on this host via a dedicated `fork` + `execvp` + `wait4(RUSAGE)` + `CLOCK_MONOTONIC` C meter binary (`2` warmups, `30` measured runs for native/C-runtime/Rust, `20` runs for Python/Node, `15` runs for Java 8 / Simple Seed SMF / Simple Seed Interp) with exact stdout and exit-code oracle verification on every launch. No numbers are fabricated, extrapolated, or relabeled across producers.

---

## 1. Producer Identities, Toolchains & Honest Availability

| Producer Label | Status | Exact Binary / Toolchain Identity | Build / Runtime Notes |
|---|---|---|---|
| `c-gcc-o3` | **Measured** | `/usr/bin/gcc` (`gcc 13.3.0`), GNU `ld` | `-O3 -ffunction-sections -fdata-sections -Wl,--gc-sections`; stripped via `llvm-strip --strip-all` |
| `c-clang-lld` | **Measured** | `/home/yoon/dev/llvm/install/bin/clang` (`clang 23.1.0`) + `ld.lld` | `-O3 -fuse-ld=lld -ffunction-sections -fdata-sections -Wl,--gc-sections`; stripped via `llvm-strip --strip-all` |
| `c-clang-mold` | **Measured** | `/home/yoon/dev/llvm/install/bin/clang` (`clang 23.1.0`) + `/home/yoon/.local/bin/mold` (`2.42.0`) | `-O3 -fuse-ld=/home/yoon/.local/bin/mold -ffunction-sections -fdata-sections -Wl,--gc-sections` |
| `simple-c-rt-gcc` | **Measured** | `src/runtime/runtime_native.c` + `/usr/bin/gcc` | C-runtime driver calling `spl_init_args`, `rt_println_str`, `rt_file_size` (`-O3 -ffunction-sections -fdata-sections -Wl,--gc-sections -lm -pthread -ldl`) |
| `simple-c-rt-clang-lld` | **Measured** | `src/runtime/runtime_native.c` + `clang 23.1.0` + `lld` | Same C-runtime driver compiled & linked with `clang -O3 -fuse-ld=lld --gc-sections` |
| `simple-c-rt-clang-mold` | **Measured** | `src/runtime/runtime_native.c` + `clang 23.1.0` + `mold 2.42.0` | Same C-runtime driver compiled & linked with `clang -O3 -fuse-ld=mold --gc-sections` |
| `simple-seed-native` | **Measured (3/6 tiers)** | `/home/yoon/dev/simple/bin/local/simple compile --native` (`54,601,824 B` Rust seed + LLVM 23 `llc`/`clang`/`lld`) | Succeeds on `exit`, `hello`, `tui-core`; fails `hello-args` & `hello-file` (`exit 2`: runtime `cli_get_args()` empty because seed native stub omits `spl_init_args(argc, argv)`); `tui-heavy` blocked (`seed-native-compile-failed`: 43 functions require interpreter) |
| `simple-seed-smf` | **Measured (3/6 tiers)** | `/home/yoon/dev/simple/bin/local/simple <file.smf>` | Precompiled `.smf` bytecode executed by Rust seed (`exit`, `hello`, `tui-core`) |
| `simple-seed-interp` | **Measured (6/6 tiers)** | `/home/yoon/dev/simple/bin/local/simple run <file.spl>` (`SIMPLE_LIB=src`) | Rust bootstrap seed interpreter executing `.spl` source directly (`54,601,824 B` host binary) |
| `simple-selfhost-native` | **Unavailable** | `bin/release/aarch64-unknown-linux-gnu/simple` | `selfhost-binary-not-found` on this ARM64 checkout |
| `rust-o` | **Measured** | `/home/yoon/.local/bin/rustc` (`rustc 1.99.1 2026-10-13`), `-O` | Unstripped and `llvm-strip --strip-all` ELF sizes recorded |
| `python3` | **Measured** | `/usr/bin/python3` (`Python 3.12.3`, `/usr/bin/python3.12` = `7,845,048 B`) | Script size shown alongside host interpreter binary (`7.85 MB`) |
| `node` | **Measured** | `/home/yoon/.local/bin/node` (`Node.js v22.14.0`, `117,532,552 B`) | Script size shown alongside host V8 binary (`117.53 MB`) |
| `java8-cold` | **Measured** | `/usr/bin/java` (`OpenJDK 1.8.0_502`, launcher `67,576 B` + JRE) | Valid Java 8 `.class` files (`major=50`); `javac` absent so `.class` emitted directly |
| `go` | **Unavailable** | `go` | `toolchain-not-found` on host |
| `bun` | **Unavailable** | `bun` | `toolchain-not-found` on host |

---

## 2. Six-Tier Startup Ladder Results

### Tier 1 — `exit` (`M00`: bare `exit 0`, empty stdout/stderr)

| Producer | Status | Launch p50 (ms) | Launch p95 (ms) | Peak RSS (KiB) | Unstripped (B) | Stripped (B) | `DT_NEEDED` |
|---|---|---:|---:|---:|---:|---:|---|
| `c-gcc-o3` | complete | 0.511 | 0.567 | 876 | 8,576 | 4,560 | `libc.so.6` |
| `c-clang-lld` | complete | 0.518 | 0.569 | 876 | 6,640 | 4,600 | `libc.so.6` |
| `c-clang-mold` | complete | 0.612 | 0.734 | 876 | 8,504 | 4,384 | `libc.so.6` |
| `simple-c-rt-gcc` | complete | 0.677 | 0.776 | 884 | 28,448 | 13,816 | `libc.so.6` |
| `simple-c-rt-clang-lld` | complete | 0.571 | 0.679 | 1,072 | 17,840 | 7,064 | `libc.so.6, libm.so.6` |
| `simple-c-rt-clang-mold` | complete | 0.556 | 0.664 | 1,076 | 34,856 | 13,904 | `libc.so.6, libm.so.6` |
| `simple-seed-native` | complete | 0.807 | 0.891 | 1,072 | 16,928 | 16,664 | `libc.so.6, libgcc_s.so.1, libm.so.6` |
| `rust-o` | complete | 0.498 | 0.982 | 1,660 | 4,634,624 | 302,568 | `libc.so.6, libgcc_s.so.1` |
| `python3` | complete | 9.891 | 17.574 | 9,356 | 5 (script) + 7,845,048 (host) | — | `ld-linux-aarch64.so.1, libc.so.6, libexpat.so.1, libm.so.6, libz.so.1` |
| `node` | complete | 16.425 | 16.962 | 40,412 | 0 (script) + 117,532,552 (host) | — | `ld-linux-aarch64.so.1, libc.so.6, libdl.so.2, libgcc_s.so.1, libm.so.6, libpthread.so.0, libstdc++.so.6` |
| `simple-seed-smf` | complete | 20.379 | 21.217 | 17,176 | 7,414 (`.smf`) + 54,601,824 (seed) | — | `libc.so.6, libgcc_s.so.1, libm.so.6` |
| `simple-seed-interp` | complete | 49.951 | 100.147 | 22,808 | 54,601,824 (seed) | — | `libc.so.6, libgcc_s.so.1, libm.so.6` |
| `java8-cold` | complete | 50.501 | 60.827 | 31,660 | 259 (`.class`) + JRE | — | `libc.so.6, libjli.so, libz.so.1` |
| `simple-selfhost-native` | unavailable | — | — | — | — | — | `selfhost-binary-not-found` |
| `go` / `bun` | unavailable | — | — | — | — | — | `toolchain-not-found` |

### Tier 2 — `hello` (`M01`: print `"Hello World\n"`, exit 0)

| Producer | Status | Launch p50 (ms) | Launch p95 (ms) | Peak RSS (KiB) | Unstripped (B) | Stripped (B) | `DT_NEEDED` |
|---|---|---:|---:|---:|---:|---:|---|
| `c-gcc-o3` | complete | 0.685 | 0.816 | 1,068 | 8,888 | 4,728 | `libc.so.6` |
| `c-clang-lld` | complete | 0.681 | 0.802 | 1,068 | 6,888 | 4,792 | `libc.so.6` |
| `c-clang-mold` | complete | 0.714 | 0.783 | 1,068 | 8,896 | 4,632 | `libc.so.6` |
| `simple-c-rt-gcc` | complete | 0.664 | 0.763 | 1,076 | 29,248 | 14,248 | `libc.so.6` |
| `simple-c-rt-clang-lld` | complete | 0.486 | 0.888 | 1,072 | 18,640 | 7,648 | `libc.so.6, libm.so.6` |
| `simple-c-rt-clang-mold` | complete | 0.788 | 0.927 | 1,076 | 35,648 | 14,320 | `libc.so.6, libm.so.6` |
| `simple-seed-native` | complete | 0.814 | 0.894 | 1,280 | 32,880 | 32,608 | `libc.so.6, libgcc_s.so.1, libm.so.6` |
| `rust-o` | complete | 0.825 | 0.988 | 1,664 | 4,643,632 | 307,848 | `libc.so.6, libgcc_s.so.1` |
| `node` | complete | 13.897 | 20.987 | 42,812 | 28 (script) + 117,532,552 (host) | — | `ld-linux-aarch64.so.1, libc.so.6, libdl.so.2, libgcc_s.so.1, libm.so.6, libpthread.so.0, libstdc++.so.6` |
| `python3` | complete | 15.820 | 17.618 | 9,356 | 21 (script) + 7,845,048 (host) | — | `ld-linux-aarch64.so.1, libc.so.6, libexpat.so.1, libm.so.6, libz.so.1` |
| `simple-seed-smf` | complete | 21.164 | 23.799 | 17,560 | 7,886 (`.smf`) + 54,601,824 (seed) | — | `libc.so.6, libgcc_s.so.1, libm.so.6` |
| `java8-cold` | complete | 49.464 | 52.186 | 31,740 | 285 (`.class`) + JRE | — | `libc.so.6, libjli.so, libz.so.1` |
| `simple-seed-interp` | complete | 61.135 | 191.189 | 23,064 | 54,601,824 (seed) | — | `libc.so.6, libgcc_s.so.1, libm.so.6` |

### Tier 3 — `hello-args` (`M02`: read `argv[1] = "World"`, print `"Hello World\n"`, exit 0)

| Producer | Status | Launch p50 (ms) | Launch p95 (ms) | Peak RSS (KiB) | Unstripped (B) | Stripped (B) | `DT_NEEDED` |
|---|---|---:|---:|---:|---:|---:|---|
| `c-gcc-o3` | complete | 0.668 | 0.813 | 1,260 | 8,952 | 4,760 | `libc.so.6` |
| `c-clang-lld` | complete | 0.681 | 0.825 | 1,068 | 6,912 | 4,808 | `libc.so.6` |
| `c-clang-mold` | complete | 0.681 | 0.786 | 1,068 | 8,928 | 4,648 | `libc.so.6` |
| `simple-c-rt-gcc` | complete | 0.664 | 0.840 | 1,272 | 33,008 | 16,568 | `ld-linux-aarch64.so.1, libc.so.6` |
| `simple-c-rt-clang-lld` | complete | 0.785 | 0.881 | 1,264 | 21,280 | 9,808 | `libc.so.6, libm.so.6` |
| `simple-c-rt-clang-mold` | complete | 0.765 | 0.871 | 1,272 | 38,408 | 16,208 | `libc.so.6, libm.so.6` |
| `simple-seed-native` | failed (`exit_2`) | — | — | — | 35,864 | 35,592 | `libc.so.6, libgcc_s.so.1, libm.so.6` (seed `--native` omits `spl_init_args`) |
| `rust-o` | complete | 0.793 | 0.953 | 1,668 | 4,649,952 | 311,752 | `libc.so.6, libgcc_s.so.1` |
| `python3` | complete | 17.317 | 18.242 | 9,356 | 41 (script) | — | `ld-linux-aarch64.so.1, libc.so.6, libexpat.so.1, libm.so.6, libz.so.1` |
| `node` | complete | 20.082 | 21.029 | 42,812 | 41 (script) | — | `ld-linux-aarch64.so.1, libc.so.6, libdl.so.2, libgcc_s.so.1, libm.so.6, libpthread.so.0, libstdc++.so.6` |
| `java8-cold` | complete | 34.188 | 56.647 | 31,700 | 373 (`.class`) | — | `libc.so.6, libjli.so, libz.so.1` |
| `simple-seed-interp` | complete | 46.023 | 53.474 | 23,512 | 54,601,824 (seed) | — | `libc.so.6, libgcc_s.so.1, libm.so.6` |

### Tier 4 — `hello-file` (`M03`: open/read 4,096-byte file `argv[1]`, print `"bytes=4096\n"`, exit 0)

| Producer | Status | Launch p50 (ms) | Launch p95 (ms) | Peak RSS (KiB) | Unstripped (B) | Stripped (B) | `DT_NEEDED` |
|---|---|---:|---:|---:|---:|---:|---|
| `c-clang-lld` | complete | 0.716 | 0.789 | 1,260 | 7,464 | 5,240 | `libc.so.6` |
| `c-gcc-o3` | complete | 0.738 | 0.828 | 1,260 | 9,776 | 5,176 | `libc.so.6` |
| `c-clang-mold` | complete | 0.756 | 0.830 | 1,260 | 9,768 | 5,080 | `libc.so.6` |
| `simple-c-rt-clang-lld` | complete | 0.732 | 0.972 | 1,456 | 22,000 | 10,376 | `libc.so.6, libm.so.6` |
| `simple-c-rt-gcc` | complete | 0.756 | 0.832 | 1,272 | 33,728 | 17,008 | `ld-linux-aarch64.so.1, libc.so.6` |
| `simple-c-rt-clang-mold` | complete | 0.757 | 0.933 | 1,464 | 39,144 | 16,664 | `libc.so.6, libm.so.6` |
| `simple-seed-native` | failed (`exit_2`) | — | — | — | 38,624 | 38,352 | `libc.so.6, libgcc_s.so.1, libm.so.6` (`rt_cli_get_args` empty) |
| `rust-o` | complete | 0.841 | 0.981 | 1,676 | 4,659,680 | 318,592 | `libc.so.6, libgcc_s.so.1` |
| `python3` | complete | 17.280 | 18.279 | 9,356 | 90 (script) | — | `ld-linux-aarch64.so.1, libc.so.6, libexpat.so.1, libm.so.6, libz.so.1` |
| `node` | complete | 20.350 | 22.333 | 42,812 | 91 (script) | — | `ld-linux-aarch64.so.1, libc.so.6, libdl.so.2, libgcc_s.so.1, libm.so.6, libpthread.so.0, libstdc++.so.6` |
| `simple-seed-interp` | complete | 44.146 | 215.041 | 23,352 | 54,601,824 (seed) | — | `libc.so.6, libgcc_s.so.1, libm.so.6` |
| `java8-cold` | complete | 52.741 | 59.742 | 32,272 | 659 (`.class`) | — | `libc.so.6, libjli.so, libz.so.1` |

### Tier 5 — `tui-core` (minimal ANSI TUI core closure: `direct_ansi_entry.spl` / equivalent)

| Producer | Status | Launch p50 (ms) | Launch p95 (ms) | Peak RSS (KiB) | Unstripped (B) | Stripped (B) | `DT_NEEDED` |
|---|---|---:|---:|---:|---:|---:|---|
| `c-clang-mold` | complete | 0.644 | 0.834 | 1,068 | 8,968 | 4,696 | `libc.so.6` |
| `c-clang-lld` | complete | 0.670 | 0.756 | 1,068 | 6,952 | 4,856 | `libc.so.6` |
| `c-gcc-o3` | complete | 0.696 | 0.755 | 1,068 | 8,960 | 4,792 | `libc.so.6` |
| `simple-c-rt-gcc` | complete | 0.706 | 0.831 | 1,076 | 29,312 | 14,312 | `libc.so.6` |
| `simple-c-rt-clang-lld` | complete | 0.758 | 1.002 | 1,072 | 18,712 | 7,712 | `libc.so.6, libm.so.6` |
| `simple-c-rt-clang-mold` | complete | 0.776 | 0.881 | 1,076 | 35,712 | 14,384 | `libc.so.6, libm.so.6` |
| `simple-seed-native` | complete | 0.858 | 1.025 | 1,440 | 35,808 | 35,536 | `libc.so.6, libgcc_s.so.1, libm.so.6` |
| `rust-o` | complete | 0.909 | 1.017 | 1,664 | 4,643,640 | 307,848 | `libc.so.6, libgcc_s.so.1` |
| `python3` | complete | 17.096 | 18.253 | 9,356 | 80 (script) | — | `ld-linux-aarch64.so.1, libc.so.6, libexpat.so.1, libm.so.6, libz.so.1` |
| `node` | complete | 19.870 | 22.238 | 42,812 | 87 (script) | — | `ld-linux-aarch64.so.1, libc.so.6, libdl.so.2, libgcc_s.so.1, libm.so.6, libpthread.so.0, libstdc++.so.6` |
| `simple-seed-smf` | complete | 22.134 | 23.148 | 17,556 | 46,864 (`.smf`) | — | `libc.so.6, libgcc_s.so.1, libm.so.6` |
| `java8-cold` | complete | 49.781 | 64.952 | 31,724 | 330 (`.class`) | — | `libc.so.6, libjli.so, libz.so.1` |
| `simple-seed-interp` | complete | 78.915 | 343.191 | 24,344 | 54,601,824 (seed) | — | `libc.so.6, libgcc_s.so.1, libm.so.6` |

### Tier 6 — `tui-heavy` & `gui-heavy` (full UI/runtime stack comparison)

| Producer | Workload | Status | Launch p50 (ms) | Launch p95 (ms) | Peak RSS (KiB) | Unstripped (B) | Stripped (B) | `DT_NEEDED` |
|---|---|---|---:|---:|---:|---:|---:|---|
| `simple-c-rt-clang-lld` | `tui-heavy` (`spl_init_args` + `rt_file_size` + 80x24 grid) | complete | 0.429 | 0.767 | 1,072 | 22,112 | 10,488 | `libc.so.6, libm.so.6` |
| `simple-c-rt-clang-mold` | `gui-heavy` (`runtime_framebuffer` `rt_fb_fill32` + `runtime_terminal`) | complete | 0.485 | 0.843 | 1,076 | 36,760 | 14,928 | `libc.so.6, libm.so.6` |
| `simple-c-rt-clang-lld` | `gui-heavy` (`runtime_framebuffer` `rt_fb_fill32` + `runtime_terminal`) | complete | 0.498 | 0.773 | 1,072 | 19,360 | 8,096 | `libc.so.6, libm.so.6` |
| `c-gcc-o3` | `tui-heavy` | complete | 0.573 | 0.655 | 1,260 | 9,472 | 5,080 | `libc.so.6` |
| `c-clang-mold` | `tui-heavy` | complete | 0.573 | 0.664 | 1,068 | 9,464 | 4,984 | `libc.so.6` |
| `c-clang-lld` | `tui-heavy` | complete | 0.581 | 0.747 | 1,068 | 7,256 | 5,096 | `libc.so.6` |
| `simple-c-rt-gcc` | `tui-heavy` | complete | 0.599 | 0.744 | 1,080 | 33,984 | 17,160 | `ld-linux-aarch64.so.1, libc.so.6` |
| `simple-c-rt-clang-mold` | `tui-heavy` | complete | 0.685 | 0.794 | 1,080 | 39,216 | 16,696 | `libc.so.6, libm.so.6` |
| `simple-c-rt-gcc` | `gui-heavy` (`runtime_framebuffer` + `runtime_terminal`) | complete | 0.689 | 0.765 | 1,076 | 30,200 | 14,776 | `libc.so.6` |
| `rust-o` | `tui-heavy` (`Vec` 80x24 + `HashMap`) | complete | 0.963 | 1.062 | 1,828 | 4,671,096 | 320,992 | `libc.so.6, libgcc_s.so.1` |
| `node` | `tui-heavy` (`node:readline` + `node:fs` + 80x24 grid) | complete | 21.928 | 41.781 | 43,356 | 221 (script) | — | `ld-linux-aarch64.so.1, libc.so.6, libdl.so.2, libgcc_s.so.1, libm.so.6, libpthread.so.0, libstdc++.so.6` |
| `python3` | `tui-heavy` (`import curses, json` + 80x24 grid) | complete | 23.607 | 24.452 | 10,544 | 143 (script) | — | `ld-linux-aarch64.so.1, libc.so.6, libexpat.so.1, libm.so.6, libz.so.1` |
| `java8-cold` | `tui-heavy` (`String[1920]` + `HashMap`) | complete | 52.363 | 56.916 | 31,616 | 579 (`.class`) | — | `libc.so.6, libjli.so, libz.so.1` |
| `simple-seed-interp` | `tui-heavy` (`std.common.json.parser` + 1920-cell grid) | complete | 75.891 | 327.604 | 29,944 | 54,601,824 (seed) | — | `libc.so.6, libgcc_s.so.1, libm.so.6` |
| `simple-seed-native` | `tui-heavy` (`app.ui.tui.screen`) | unavailable | — | — | — | — | — | `seed-native-compile-failed` (43 functions require interpreter) |

---

## 3. Linker Layout (`lld` vs `mold` vs GNU `ld`) & Key Takeaways

1. **Linker Binary Footprint (`simple-c-rt` on ARM64):**
   - `clang + lld` (`--gc-sections` + `llvm-strip --strip-all`) produces the smallest Simple C-runtime ELF binaries across every tier: **`7,064 B`** (`exit`), **`7,648 B`** (`hello`), **`9,808 B`** (`hello-args`), **`10,376 B`** (`hello-file`), **`7,712 B`** (`tui-core`), and **`8,096 B`** (`gui-heavy`).
   - `clang + mold` stripped binaries are **`13,904–16,696 B`** (**~1.6–2.0×** larger than `lld`, matching the x86-64 `M00` observation `23,080 B` `lld` vs `49,504 B` `mold` due to `mold` section/page alignment padding), and `gcc` + GNU `ld` stripped binaries are **`13,816–17,160 B`**.
   - Monolithic `runtime_native.o` linking **without** `--gc-sections` fails with undefined references (`spl_str_index_of`, `rt_simd_has_avx2`), confirming that section GC / split archive objects (`libsimple_rt.a`) are mandatory for minimal closures.
2. **Startup Latency & RSS vs Opponents:**
   - **Native C-runtime (`simple-c-rt`):** Launches in **`0.486–0.788 ms` p50** (`0.664–1.002 ms` p95) at **`884–1,464 KiB` peak RSS** — essentially tied with bare C (`0.511–0.756 ms`, `876–1,260 KiB`) and **faster + 30–40× smaller** than stripped Rust (`0.498–0.963 ms`, `302–321 KiB`).
   - **Seed Native (`simple-seed-native`):** On `exit`/`hello`/`tui-core`, launches in **`0.807–0.858 ms` p50** (`1,072–1,440 KiB` RSS, `16.7–35.5 KiB` stripped), beating Python 3 (**~20× faster**, **6.5–8.7× lower RSS**), Node.js (**~20–23× faster**, **30–37× lower RSS**), and Java 8 Cold (**~58–62× faster**, **22–29× lower RSS**). However, `simple-seed-native` fails `hello-args` and `hello-file` (`exit 2`, missing `spl_init_args` argv wiring) and cannot compile `tui-heavy` (`app.ui.tui.screen`).
   - **SMF vs Source Interpreter:** Precompiled `.smf` (`simple-seed-smf`) cuts startup from **`49.95–78.92 ms`** down to **`20.38–22.13 ms` p50** (and tightens p95 from `100–343 ms` down to `21.2–23.8 ms`), reducing RSS from `22.8–24.3 MiB` to `17.2–17.6 MiB`.
   - **Open Release Gap:** `simple-selfhost-native` (`bin/release/aarch64-unknown-linux-gnu/simple`) is absent on this ARM64 host, and `go` / `bun` are unavailable; closing the `spl_init_args` and pure-Simple ARM64 bootstrap artifacts remains owned by `PERF-Q1-BOOT` and `PERF-Q4-BUILD-LDR`.

---

## 4. Wave 5A Update — `spl_init_args` Native Entry, `--as-needed`, and `runtime_native.c` Section-Splitting (2026-12-07)

**Branch / Base:** `work/perf-w5a-startup-native-size-20261207` on `origin/release/1.0.0` (`df3c02f05a6`)  
**Changes Measured:**
1. `src/compiler_rust/compiler/src/linker/native_binary/stubs.rs` (`build_main_shim`): removed the conflicting weak no-op `rt_set_args` stub that shadowed `runtime_native.o` and wired `spl_init_args(argc, argv)` + `__simple_runtime_init()` / `__simple_runtime_shutdown()` for Core-C runtime archives (keeping runtime-free minimal `main(void)` for zero-undefined objects and strong `rt_set_args` when linking the Rust runtime archive).
2. `src/compiler_rust/compiler/src/linker/native.rs` (`link_with_target`) & `src/compiler/70.backend/backend/llvm_native_link_hosted_support.spl`: wrapped dynamic system libraries on ELF (`Linux` / `FreeBSD`) with `--as-needed` / `--no-as-needed` (`-Wl,--as-needed` for hosted minimal/core-C/stripped builds and widened core-C LLD size-linker preference).
3. `src/runtime/runtime_native.c`: added `SPL_BSS_SECTION` / `SPL_DATA_SECTION` ELF attributes to isolate `rt_core_argc`/`rt_core_argv`/`rt_core_filtered_argv` (`.bss.spl_startup_args`) and subsystem static storage from Clang's `.bss..L_MergedGlobals` bundle (`exit` `.bss` reduced from `2,785 B` / `align 64` to `105 B` / `align 8`).

### 4.1 Before -> After: `simple-seed-native` (`compile --native` on ARM64, `2` warmups / `30` runs)

| Tier | Config | Status | Launch p50 (ms) | Launch p95 (ms) | Peak RSS (KiB) | Unstripped (B) | Stripped (B) | `DT_NEEDED` | Unstripped Binary SHA-256 |
|---|---|---|---:|---:|---:|---:|---:|---|---|
| `exit` (`M00`) | **Before** (`bin/local/simple`, `mold`) | complete | 0.836 | 0.996 | 1,072 | 16,864 | 16,600 | `libc.so.6, libm.so.6, libgcc_s.so.1` | `10c0d7046e9540465e52d090ed5e48067c972443679f03472bee86af4fcc2824` |
| `exit` (`M00`) | **After** (`target/bootstrap/simple`, `mold`) | complete | 0.682 | 0.791 | 888 | 18,648 | 18,384 | `libc.so.6` | `b17e0d76b75ff73087c7444e8c8879aa8a2cfe0cc3c725446f7a014ec1f939a9` |
| `exit` (`M00`) | **After** (`target/bootstrap/simple`, `SIMPLE_LINKER=lld`) | complete | 0.671 | 0.765 | 932 | 7,392 | 7,096 | `libc.so.6` | `925864f5978e9d351d7b544a0b48ca7fb6eaa76eeeedd4e230ce9163d30107ce` |
| `hello` (`M01`) | **Before** (`bin/local/simple`, `mold`) | complete | 0.844 | 0.963 | 1,344 | 32,880 | 32,608 | `libc.so.6, libm.so.6, libgcc_s.so.1` | `534c4b832c4aa2d138d5a89a2b98f38c0fca1b08877b6f8fb72a62e2b02fe827` |
| `hello` (`M01`) | **After** (`target/bootstrap/simple`, `mold`) | complete | 0.725 | 0.841 | 1,100 | 39,048 | 38,776 | `libc.so.6` | `ac83e5dfe5c55516bf42f60e91a7aa52d7b141ab34dee036d789a310f01c2cbb` |
| `hello` (`M01`) | **After** (`target/bootstrap/simple`, `SIMPLE_LINKER=lld`) | complete | 0.712 | 0.841 | 1,092 | 28,088 | 27,800 | `libc.so.6` | `d3d5b6dbca0e9cb22de55eddad89474394d0a00b4dd67a336a8f21e1886f1285` |
| `hello-args` (`M02`) | **Before** (`bin/local/simple`, `mold`) | failed (`exit_2`) | — | — | — | 35,864 | 35,592 | `libc.so.6, libm.so.6, libgcc_s.so.1` | `0b0832922eb91fa7a1c7193fe7eaedb60297a2c21a0409ba81baa370365bc8b2` |
| `hello-args` (`M02`) | **After** (`target/bootstrap/simple`, `mold`) | **complete (`exit_0`)** | 0.689 | 0.868 | 1,104 | 42,816 | 42,544 | `libc.so.6` | `894bec3f7aa62cf384be957413dec7999e59822581714eb9280d4096712ebbbf` |
| `hello-args` (`M02`) | **After** (`target/bootstrap/simple`, `SIMPLE_LINKER=lld`) | **complete (`exit_0`)** | 0.499 | 0.845 | 1,092 | 31,888 | 31,600 | `libc.so.6` | `a14ff0bda347854c749b62d89237a0ae6be4fd82b495fcd3e65536d992782277` |
| `hello-file` (`M03`) | **Before** (`bin/local/simple`, `mold`) | failed (`exit_2`) | — | — | — | 39,296 | 39,024 | `libc.so.6, libm.so.6, libgcc_s.so.1` | `77e883e5613273fea271004e078ddab5a93886a9e734a959093dd17a0c1066f3` |
| `hello-file` (`M03`) | **After** (`target/bootstrap/simple`, `mold`) | **complete (`exit_0`)** | 0.795 | 0.874 | 1,112 | 49,192 | 48,920 | `libc.so.6` | `5d250f73d554f36bd58fb08df6b22efb926ba7b920da8045477a0b535773c3d7` |
| `hello-file` (`M03`) | **After** (`target/bootstrap/simple`, `SIMPLE_LINKER=lld`) | **complete (`exit_0`)** | 0.762 | 1.048 | 1,100 | 38,496 | 38,208 | `libc.so.6` | `f43b97b5bf1504d16911f2b754a54b2af3fb3efe225e48ad68ea226bfa7c50a0` |
| `tui-core` | **Before** (`bin/local/simple`, `mold`) | complete | 0.884 | 0.969 | 1,440 | 35,744 | 35,472 | `libc.so.6, libm.so.6, libgcc_s.so.1` | `598ebc38529e3a7d681d3e126388f6db23b0d0162cac2149cb763e1cedf474c1` |
| `tui-core` | **After** (`target/bootstrap/simple`, `mold`) | complete | 0.489 | 0.770 | 1,264 | 42,136 | 41,864 | `libc.so.6` | `68506ff37a87503b77946a6d713e44ac7a91808cbd096ff63775336f715cf4e2` |
| `tui-core` | **After** (`target/bootstrap/simple`, `SIMPLE_LINKER=lld`) | complete | 0.457 | 0.814 | 1,256 | 33,168 | 32,880 | `libc.so.6` | `aa7e2fd10b205f952e56832045a5d4e5cb5543d6734537e290f50ce14d7c4016` |
| `tui-heavy` | **After** (`target/bootstrap/simple`, `mold`) | unavailable (`seed-native-compile-failed`) | — | — | — | — | — | `app.ui.tui.screen` has no `main` / interpreter-only UI constructs | — |

### 4.2 After: `simple-c-rt` with `runtime_native.c` Section-Splitting & `-Wl,--as-needed`

| Tier | Producer | Status | Launch p50 (ms) | Launch p95 (ms) | Peak RSS (KiB) | Unstripped (B) | Stripped (B) | `DT_NEEDED` | Unstripped Binary SHA-256 |
|---|---|---|---:|---:|---:|---:|---:|---|---|
| `exit` (`M00`) | `simple-c-rt-clang-lld` | complete | 0.707 | 0.789 | 932 | 11,672 | 7,632 | `libc.so.6` (dropped `libm.so.6`) | `9c7883282c04bbec6119c9d109a2394a13485262bfeb3498ac056f82ebd1af21` |
| `exit` (`M00`) | `simple-c-rt-clang-mold` | complete | 0.427 | 0.773 | 884 | 27,880 | 13,488 | `libc.so.6` (dropped `libm.so.6`) | `95dfe259717aaefe8347977754afd1843a2343487bc476f432f92a0394bb8d45` |
| `exit` (`M00`) | `simple-c-rt-gcc` | complete | 0.687 | 0.754 | 932 | 29,560 | 14,576 | `libc.so.6, ld-linux-aarch64.so.1` | `ca81e205d7444efbdb58d309b0ff4f268798326e87972295042270a6cf2e0ba0` |
| `hello` (`M01`) | `simple-c-rt-clang-lld` | complete | 0.371 | 0.810 | 1,072 | 12,168 | 7,968 | `libc.so.6` (dropped `libm.so.6`) | `47d5a1af98954cd8126ab6e06dfb24d1c4f8c8d3809b7ed7c573947a00875665` |
| `hello` (`M01`) | `simple-c-rt-clang-mold` | complete | 0.732 | 0.804 | 1,076 | 28,352 | 13,728 | `libc.so.6` (dropped `libm.so.6`) | `635950384ba588bf35d3ae0107442e0b3299178f10f2afa4fb74c5ae8695eae9` |
| `hello` (`M01`) | `simple-c-rt-gcc` | complete | 0.758 | 0.903 | 1,076 | 30,232 | 14,944 | `libc.so.6, ld-linux-aarch64.so.1` | `b7e94cbc6e2a679ab7d058814b472c08daec935c95af6e1b9cc9c98731e374a3` |
| `hello-args` (`M02`) | `simple-c-rt-clang-lld` | complete | 0.428 | 0.754 | 1,120 | 12,144 | 7,912 | `libc.so.6` (dropped `libm.so.6`, `-1,896 B`) | `7cde54a8fb9887c4fee9a02a565bdf25c7a0a0bf081c1e2c15a6ba0f0b7d5b13` |
| `hello-args` (`M02`) | `simple-c-rt-clang-mold` | complete | 0.688 | 0.803 | 1,076 | 28,376 | 13,752 | `libc.so.6` (dropped `libm.so.6`) | `35efbac12c694e46fbdbc709c80c50b1dde674d64f7093a7ef253e43fe8ea3e9` |
| `hello-args` (`M02`) | `simple-c-rt-gcc` | complete | 0.438 | 0.764 | 1,268 | 30,112 | 14,856 | `libc.so.6, ld-linux-aarch64.so.1` | `68842c4e15702229913366e409c4dd46596edef3181833ff0459ded7720ff81f` |
| `hello-file` (`M03`) | `simple-c-rt-clang-lld` | complete | 0.714 | 0.829 | 1,316 | 12,792 | 8,400 | `libc.so.6` (dropped `libm.so.6`, `-1,976 B`) | `e20061c9b52d9e77cd91127af52376f1d93d306ff23aa632557704daacdfc0b8` |
| `hello-file` (`M03`) | `simple-c-rt-clang-mold` | complete | 0.681 | 0.800 | 1,268 | 29,032 | 14,128 | `libc.so.6` (dropped `libm.so.6`) | `cabb130463676c78c89f04572a3dbc56cfe6aff0d747a39c452a2814f68ea0d1` |
| `hello-file` (`M03`) | `simple-c-rt-gcc` | complete | 0.680 | 0.705 | 1,272 | 30,832 | 15,296 | `libc.so.6, ld-linux-aarch64.so.1` | `a2d8c3d87e9f5b9259140cdc9479192fd8b1da6ec22ea29b0ed0e9c4b5fc99ab` |
| `tui-heavy` | `simple-c-rt-clang-lld` | complete | 0.409 | 0.822 | 1,072 | 12,400 | 8,168 | `libc.so.6` (dropped `libm.so.6`, `-2,320 B`) | `dfd1bf84c9ea38c9f19e222cdc94e9ef402a1436e3e11e3c1aa1858595711666` |
| `tui-heavy` | `simple-c-rt-clang-mold` | complete | 0.717 | 0.773 | 1,076 | 28,640 | 13,912 | `libc.so.6` (dropped `libm.so.6`) | `70e07b75b0065765e111cbdeeeb7073c7ad32b402230ba184ef448a994b4d6ca` |
| `tui-heavy` | `simple-c-rt-gcc` | complete | 0.697 | 0.812 | 1,076 | 30,448 | 15,128 | `libc.so.6, ld-linux-aarch64.so.1` | `1d68fa4208ed1e612a60f2bae1149e624f7f4985248717d002e1cf6aeedf8cee` |

**Wave 5A Summary:**
- `simple compile --native` now passes **5/6 tiers** (fixing `hello-args` and `hello-file` from `exit 2` to `exit 0` via `spl_init_args` wiring in `stubs.rs`).
- `--as-needed` eliminates `libm.so.6` and `libgcc_s.so.1` from `DT_NEEDED` across all 5 native-compiled tiers (`libc.so.6` only) and eliminates `libm.so.6` from all `simple-c-rt-clang-lld` / `simple-c-rt-clang-mold` tiers.
- Using `SIMPLE_LINKER=lld` cuts `simple-seed-native` stripped size to **`7,096 B`** (`exit`, **2.34×** smaller than Before `16,600 B`), **`27,800 B`** (`hello`), **`31,600 B`** (`hello-args`), **`38,208 B`** (`hello-file`), and **`32,880 B`** (`tui-core`), with **`0.457–0.762 ms` p50** startup and **`932–1,256 KiB`** peak RSS.

---

## 5. Wave 6C Update — Conditional `stubs.rs` Entry, `runtime_native.c` Dead-Strip, and `--icf=all --build-id=none` (2026-12-07)

**Branch / Base:** `work/perf-w6c-min-binary-parity-20261207` on `origin/release/1.0.0` (`b6f4a4dfe078`)  
**Detail Report:** [w6c_minimal_binary_c_parity_2026-12-07.md](w6c_minimal_binary_c_parity_2026-12-07.md)  
**Changes Measured:**
1. `src/compiler_rust/compiler/src/linker/native_binary/stubs.rs` (`build_main_shim`): inspects relocated undefined symbols in `main.o` (`object::ObjectSection::relocations`), emitting `spl_init_args(argc, argv)`, `__simple_runtime_init()`, `__simple_runtime_shutdown()`, and `__module_init()` only when referenced (`exit` and pure-stdout `hello` skip `spl_init_args` / crash-handler / `fflush` lifecycle; `hello-args` and `hello-file` keep `spl_init_args(argc, argv)` and pass `exit 0`).
2. `src/compiler_rust/compiler/src/linker/native.rs` (`link_with_target`) & `src/compiler/70.backend/backend/llvm_native_link_hosted_support.spl`: add `--build-id=none` on stripped minimal ELF links and `--icf=all` for `lld`/`mold` (guarding GNU `ld`).
3. `src/runtime/runtime_native.c`: adds `SPL_RODATA_SECTION` and `SPL_TEXT_SECTION`, isolates `spl_enum_names` vs `spl_enum_intern`, `spl_immortal_*`, crypto/glyph/xxh3 tables, and eliminates `rt_value_float` / `core_float_slab` / `rt_array_len` / `rt_array_get` pulling from `rt_to_string` (`rt_core_push_array_elements` formats `F64_PACKED` via `rt_raw_f64_to_string`).

### 5.1 Before -> After: `simple-seed-native` (`compile --native` on ARM64, `2` warmups / `30` runs)

| Tier | Config | Status | Launch p50 (ms) | Launch p95 (ms) | Peak RSS (KiB) | Unstripped (B) | Stripped (B) | `DT_NEEDED` | Stripped Binary SHA-256 |
|---|---|---|---:|---:|---:|---:|---:|---|---|
| `exit` (`M00`) | **Before** (Wave 5A `lld`) | complete | 0.671 | 0.765 | 932 | 7,392 | 7,096 | `libc.so.6` | — |
| `exit` (`M00`) | **After** (W6-C `SIMPLE_LINKER=lld`) | complete | **0.629** | **0.755** | **876** | **5,648** | **3,816** | `libc.so.6` | `84af67d77cfae2673d9ab194e9cd127db03a972e719f6e08bf585aef8f43762f` |
| `exit` (`M00`) | **After** (W6-C `mold`) | complete | **0.593** | **0.700** | **888** | 28,624 | **15,832** | `libc.so.6` | `649233518cdc4edc513313646a78bded1317ec88b1b6c821ab7d76e120897dee` |
| `hello` (`M01`) | **Before** (Wave 5A `lld`) | complete | 0.712 | 0.841 | 1,092 | 28,088 | 27,800 | `libc.so.6` | — |
| `hello` (`M01`) | **After** (W6-C `SIMPLE_LINKER=lld`) | complete | **0.689** | **0.833** | **1,080** | **24,184** | **16,320** | `libc.so.6` | `ff40dda273ff9b5495d8808959db8542184b166dbd58a068aa60493090f954cc` |
| `hello` (`M01`) | **After** (W6-C `mold`) | complete | 0.735 | 0.851 | 1,092 | 47,368 | **27,712** | `libc.so.6` | `b4b0224d4ae633948a3f4133b618b6ca981c0eb7dee8c2c4cd3cfa81b27c390a` |
| `hello-args` (`M02`) | **Before** (Wave 5A `lld`) | complete (`exit_0`) | 0.499 | 0.845 | 1,092 | 31,888 | 31,600 | `libc.so.6` | — |
| `hello-args` (`M02`) | **After** (W6-C `SIMPLE_LINKER=lld`) | **complete (`exit_0`)** | 0.717 | 0.817 | 1,084 | 31,472 | **21,784** | `libc.so.6` | `fe65e83d7589f7d44b0e137cf22b3814120c856499636ba787cd3ceae678442e` |
| `hello-args` (`M02`) | **After** (W6-C `mold`) | **complete (`exit_0`)** | 0.748 | 0.957 | 1,096 | 54,552 | **32,696** | `libc.so.6` | `4a694a3744fc8924bf9a4bf91043fb2fe2d01c16add88b31fc16e64eb53812b1` |
| `hello-file` (`M03`) | **Before** (Wave 5A `lld`) | complete (`exit_0`) | 0.762 | 1.048 | 1,100 | 38,496 | 38,208 | `libc.so.6` | — |
| `hello-file` (`M03`) | **After** (W6-C `SIMPLE_LINKER=lld`) | **complete (`exit_0`)** | **0.716** | **0.820** | 1,136 | 37,840 | **26,152** | `libc.so.6` | `ee075b46615d588713cd9037f9b5021ee20df427ca5d03076bb4d4a4fc9eeaa9` |
| `hello-file` (`M03`) | **After** (W6-C `mold`) | **complete (`exit_0`)** | **0.695** | **0.859** | 1,100 | 60,840 | **36,752** | `libc.so.6` | `1b5600a2465028ad35d1a55da2581d60b2b241641c2dc0254a0e0140071e7ff8` |
| `tui-core` | **Before** (Wave 5A `lld`) | complete | 0.457 | 0.814 | 1,256 | 33,168 | 32,880 | `libc.so.6` | — |
| `tui-core` | **After** (W6-C `SIMPLE_LINKER=lld`) | complete | 0.703 | **0.794** | **1,244** | 32,872 | **21,432** | `libc.so.6` | `bf5b0d7a0c357493d9f99120cc47441b3bd390ffe73f356f91fcb0848c1627e9` |
| `tui-core` | **After** (W6-C `mold`) | complete | 0.690 | 0.890 | 1,252 | 52,224 | **30,680** | `libc.so.6` | `72206cb1502daa8c72f0358d6a0ae073ae3f1ed7e2d88d70e4b379bdc229e1c0` |
| `tui-heavy` | **After** (W6-C `lld`) | unavailable (`seed-native-compile-failed`) | — | — | — | — | — | `semantic: native binary requires a main function` | — |

### 5.2 After: `simple-c-rt-clang-lld` with `--icf=all --build-id=none` & Section Isolation

| Tier | Producer | Status | Launch p50 (ms) | Launch p95 (ms) | Peak RSS (KiB) | Unstripped (B) | Stripped (B) | `DT_NEEDED` | Stripped Binary SHA-256 |
|---|---|---|---:|---:|---:|---:|---:|---|---|
| `exit` (`M00`) | `simple-c-rt-clang-lld` | complete | 0.636 | 0.727 | 932 | 10,800 | **7,040** (`-592 B`) | `libc.so.6` | `dde530fec50401fb262df624f1f9c33f02ac12e9df3c29a06fef803bd2583539` |
| `hello` (`M01`) | `simple-c-rt-clang-lld` | complete | 0.625 | 0.768 | 1,072 | 11,552 | **7,504** (`-464 B`) | `libc.so.6` | `f155025a7a59e128452c1aad837e19855d3f5feb1b85aeed157be81652628f14` |
| `hello-args` (`M02`) | `simple-c-rt-clang-lld` | complete | 0.640 | 0.758 | 1,072 | 11,928 | **7,720** (`-192 B`) | `libc.so.6` | `e856a74a42afda23d61b2ad5b0f568bde235e3c758e1643c1c68a4a259a160b6` |
| `hello-file` (`M03`) | `simple-c-rt-clang-lld` | complete | 0.673 | 0.779 | 1,316 | 11,840 | **7,728** (`-672 B`) | `libc.so.6` | `ca4eb35e8e8e8e593061384be2eb502403f1a62c8d12f95ea8584ff79163174f` |

**Wave 6C Summary:**
- `exit` (`M00`) with `SIMPLE_LINKER=lld` shrinks from `7,096 B` to **`3,816 B`** (**-46.2%** vs Wave 5A, **13% smaller than `c-clang-mold` `4,384 B`** and **17% smaller than `c-clang-lld` `4,600 B`**), with `0.629 ms` p50 and `876 KiB` peak RSS.
- `hello` (`M01`) shrinks from `27,800 B` to **`16,320 B`** (**-41.3%**), `hello-args` (`M02`) from `31,600 B` to **`21,784 B`** (**-31.1%**), `hello-file` (`M03`) from `38,208 B` to **`26,152 B`** (**-31.6%**), and `tui-core` from `32,880 B` to **`21,432 B`** (**-34.8%**), with `libc.so.6` as the sole `DT_NEEDED` entry.
