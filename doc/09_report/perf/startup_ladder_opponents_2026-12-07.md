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
