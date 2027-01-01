# Wave 5F-73 Evidence: Pure-Simple ctype Performance on Signed S2_V4 LLVM Backend (2026-12-31)

- **Bug:** `pure_simple_ctype_perf_gap_2026-05-18` (P3, remains **`open`**)
- **Branch:** `work/close-ctype-perf-llvm-wave5f73-20261231` (base `origin/release/1.0.0` `57d53cc18d54c048865433296b84d743c1547dde`)
- **Platform:** `linux-x86_64`
- **C Reference Compiler:** `Ubuntu clang version 23.1.9` (`-O2`)
- **Signed Stage-2 LLVM Binary (`S2_V4`):** `/home/yoon/dev/bootstrap-stage2-tip-v4/stage2/x86_64-unknown-linux-gnu/simple` (`sha256: 970cac46e3870774fe6b69be11c50df26cb298dad2046173b39dc462d5b06fe1`)
- **Rust Seed Binary (spec + interp/JIT reference):** `/home/yoon/dev/simple/bin/local/simple` (`sha256: ce16b73b857f02443b63caf7b4c96ea62c346f1f28e536a907b05ecbe4ba32a1`)
- **Resource envelope:** every build/test executed sequentially under `systemd-run --user --scope -p MemoryMax=5G -- env SIMPLE_FILE_WORKERS=1 MALLOC_ARENA_MAX=2 MALLOC_TRIM_THRESHOLD_=0`

---

## 1. Baseline Measurement (Unmodified `src/lib/common/ctype.spl`)

Before modifying `src/lib/common/ctype.spl`, `test/05_perf/ctype/bench_ctype.spl` was compiled with signed `S2_V4` LLVM in both default `--release` (separate per-module `.o` link) and `native-build --backend llvm --release --lto full --linker lld`:

| Benchmark | `clang -O2` (ops/ms) | `S2_V4` LLVM `--release` non-LTO (ops/ms) | non-LTO / C | `S2_V4` LLVM Full LTO (ops/ms) | Full LTO / C | Checksum |
|---|---:|---:|---:|---:|---:|---|
| `is_digit` | 5,565,217 | 357,541 | 0.06x | 441,379 | 0.08x | 10000 (OK) |
| `is_upper` | 5,565,217 | 361,581 | 0.06x | 507,936 | 0.09x | 26000 (OK) |
| `is_lower` | 5,565,217 | 342,245 | 0.06x | 542,372 | 0.10x | 26000 (OK) |
| `is_alpha` | 3,878,787 | 335,958 | 0.09x | 447,552 | 0.12x | 52000 (OK) |
| `is_alnum` | 2,909,090 | 149,882 | 0.05x | 173,677 | 0.06x | 62000 (OK) |
| `is_xdigit` | 2,909,090 | 153,661 | 0.05x | 166,233 | 0.06x | 22000 (OK) |
| `is_space` | 1,910,447 | 208,469 | 0.11x | 277,657 | 0.15x | 6000 (OK) |
| `to_lower` | 3,282,051 | 133,611 | 0.04x | 187,683 | 0.06x | 8960000 (OK) |
| `to_upper` | 2,976,744 | 138,079 | 0.05x | 183,118 | 0.06x | 7296000 (OK) |

### Assembly Root Cause (`objdump -d`)
1. `src/compiler/50.mir/array_move/boxed_number_rc_v1.spl` emitted `rt_num_box_rc_retain` and `rt_num_box_rc_release` inside every `lib.common.ctype.*` function body (2 calls in `is_digit`/`is_upper`/`is_lower`/`is_alpha`, 5-6 calls in `is_alnum`/`is_xdigit`/`is_space`/`to_lower`/`to_upper`), even though all parameters and return values are unboxed ASCII `i64`/`bool` primitives. Those opaque external runtime calls dominated runtime and blocked LLVM loop vectorization even in same-file `bench_ctype_inline.spl` (where `c_is_digit` capped at 515k ops/ms).
2. Single-command `S2_V4 compile --format=native --backend=llvm --release` links per-module `.o` files without LTO, leaving cross-module `call lib.common.ctype.*` uninlined in `bench_ctype`.

---

## 2. Changes Made

1. **`src/lib/common/ctype.spl`**: annotated all 16 pure integer/bool ASCII classification and conversion functions (`digit`, `upper`, `lower`, `alpha`, `alnum`, `xdigit`, `space`, `is_digit`, `is_upper`, `is_lower`, `is_alpha`, `is_alnum`, `is_xdigit`, `is_space`, `to_lower`, `to_upper`) with the `noalloc` function attribute (zero API or behavioral change; `version_bump_required: 0`).
   - Verified via `objdump -d`: `lib.common.ctype.is_digit` lowers to 4 instructions (`add $-48, %rdi; cmp $10, %rdi; setb %al; ret`) and `lib.common.ctype.to_lower` lowers to 5 branchless instructions (`lea -91(%rdi), %rcx; lea 32(%rdi), %rax; cmp $-26, %rcx; cmovb %rdi, %rax; ret`), with zero `rt_num_box_rc_*` calls in the callee.
2. **`test/05_perf/ctype/run_ctype_benchmarks.shs`** and byte-identical legacy mirror **`test/perf/ctype/run_ctype_benchmarks.shs`**: wired optional `SIMPLE_CTYPE_BENCH_BACKEND=llvm` (`--backend llvm --release --opt-level=aggressive --lto full --linker lld --threads 1` with dedicated cache directory) and optional `SIMPLE_INTERP_BIN` while keeping the `cranelift` default and `0.50x` enforcement floor unchanged.

---

## 3. Post-Optimization Measurements (`SAMPLES=5`)

### A. Interleaved 5-Sample Table: Non-LTO vs Full LTO (`S2_V4` LLVM, `noalloc` `ctype.spl`)

| Benchmark | `clang -O2` (ops/ms) | `S2_V4` LLVM non-LTO (ops/ms) | non-LTO / C | `S2_V4` LLVM Full LTO (ops/ms) | Full LTO / C | Checksum |
|---|---:|---:|---:|---:|---:|---|
| `is_digit` | 5,818,181 | 1,132,743 | 0.19x | 3,657,142 | **0.63x** | 10000 (OK) |
| `is_upper` | 5,818,181 | 1,132,743 | 0.19x | 3,657,142 | **0.63x** | 26000 (OK) |
| `is_lower` | 5,818,181 | 1,132,743 | 0.19x | 3,657,142 | **0.63x** | 26000 (OK) |
| `is_alpha` | 4,000,000 | 1,103,448 | 0.28x | 3,200,000 | **0.80x** | 52000 (OK) |
| `is_alnum` | 2,909,090 | 1,103,448 | 0.38x | 1,684,210 | **0.58x** | 62000 (OK) |
| `is_xdigit` | 2,909,090 | 1,132,743 | 0.39x | 1,662,337 | **0.57x** | 22000 (OK) |
| `is_space` | 1,939,393 | 1,113,043 | 0.57x | 1,580,246 | **0.81x** | 6000 (OK) |
| `to_lower` | 3,368,421 | 363,636 | 0.11x | 649,746 | **0.19x** | 8960000 (OK) |
| `to_upper` | 2,976,744 | 372,093 | 0.12x | 673,684 | **0.23x** | 7296000 (OK) |

### B. Canonical Harness Run (`SIMPLE_CTYPE_BENCH_BACKEND=llvm SIMPLE_CTYPE_BENCH_SAMPLES=5 SIMPLE_CTYPE_BENCH_ENFORCE=1`)

Command:
```sh
systemd-run --user --scope -p MemoryMax=5G -- env SIMPLE_FILE_WORKERS=1 MALLOC_ARENA_MAX=2 MALLOC_TRIM_THRESHOLD_=0 \
  SIMPLE_LIB="$PWD/src" SIMPLE_BIN=/home/yoon/dev/bootstrap-stage2-tip-v4/stage2/x86_64-unknown-linux-gnu/simple \
  SIMPLE_INTERP_BIN=/home/yoon/dev/simple/bin/local/simple CC=clang \
  SIMPLE_CTYPE_BENCH_BACKEND=llvm SIMPLE_CTYPE_BENCH_SAMPLES=5 SIMPLE_CTYPE_BENCH_CLEAN=1 SIMPLE_CTYPE_BENCH_ENFORCE=1 \
  bash test/05_perf/ctype/run_ctype_benchmarks.shs
```

| Benchmark | `clang -O2` (ops/ms) | Seed interp/JIT (ops/ms) | `S2_V4` LLVM Full LTO (ops/ms) | `interp/C` | `native/C` | Floor (`>=0.50x`) | Checksum |
|---|---:|---:|---:|---:|---:|---|---|
| `is_digit` | 5,565,217 | 1,254,901 | 3,459,459 | 0.23x | **0.62x** | PASS (SSE2) | 10000 (OK) |
| `is_upper` | 5,565,217 | 1,084,745 | 3,555,555 | 0.19x | **0.64x** | PASS (SSE2) | 26000 (OK) |
| `is_lower` | 5,565,217 | 1,600,000 | 3,555,555 | 0.29x | **0.64x** | PASS (SSE2) | 26000 (OK) |
| `is_alpha` | 4,000,000 | 1,280,000 | 2,976,744 | 0.32x | **0.74x** | PASS (SSE2) | 52000 (OK) |
| `is_alnum` | 2,909,090 | 524,590 | 1,620,253 | 0.18x | **0.56x** | PASS | 62000 (OK) |
| `is_xdigit` | 2,909,090 | 535,564 | 1,600,000 | 0.18x | **0.55x** | PASS | 22000 (OK) |
| `is_space` | 1,777,777 | 649,746 | 1,471,264 | 0.37x | **0.83x** | PASS | 6000 (OK) |
| `to_lower` | 3,368,421 | 1,471,264 | 680,851 | 0.44x | **0.20x** | FAIL | 8960000 (OK) |
| `to_upper` | 2,976,744 | 1,471,264 | 633,663 | 0.49x | **0.21x** | FAIL | 7296000 (OK) |

Exit code: `1` (`[ctypebench-warn] bench=to_lower native/c=0.20x below=0.50x`, `[ctypebench-warn] bench=to_upper native/c=0.21x below=0.50x`).

---

## 4. Why `to_lower` and `to_upper` Still Fail `< 0.50x` (Compiler-Side Blocker)

Disassembly of the Full LTO binary (`__simple_main`) confirms:
- `is_digit`, `is_upper`, `is_lower`, and `is_alpha` are cross-module inlined and SSE2-vectorized (`paddq`, `pcmpgtd`, `pcmpeqd`, `psubq`, 4 `i64` elements per step), with zero runtime calls in the inner loop.
- `is_alnum`, `is_xdigit`, and `is_space` are cross-module inlined into branchless scalar code with zero runtime calls in the inner loop.
- `to_lower` and `to_upper` are cross-module inlined (`lea`, `cmp`, `cmovb`), **but** the unmodified non-`noalloc` caller (`bench_ctype.spl`) still executes `call rt_num_box_rc_release` on every inner-loop iteration (`128,000` calls per benchmark):
  - `src/compiler/50.mir/array_move/boxed_number_rc_v1.spl` classifies `MirTypeKind.I64` as a potentially boxed word type (`bnr_is_word_type`) and treats every `MirCallOrigin.Source` call returning `i64` as an owning/borrowing numeric-box source, inserting `rt_num_box_rc_release` on temporary overwrite in the caller.
  - Because `rt_num_box_rc_release` is an external C runtime call in `libsimple_native_all.a`, it both adds per-iteration call overhead and blocks LLVM loop vectorization.
  - Control probe (`probe_noalloc.spl` with `noalloc` on both callee and caller loop, 1M x 128) confirms that once `rt_num_box_rc_release` is absent from the caller loop, `S2_V4` LLVM reaches `2,239,093 ops/ms` on `to_lower` (`0.65x` of `clang -O2` at 1M iters).

No further change inside `src/lib/common/ctype.spl` can suppress caller-side `rt_num_box_rc_release` on `i64` return values without changing the public `to_lower(ch: i64) -> i64` / `to_upper(ch: i64) -> i64` signatures or weakening the benchmark. Therefore, `pure_simple_ctype_perf_gap_2026-05-18` remains honestly **`open`** with new blocker `blk_llvm_boxed_number_rc_i64_return`.

---

## 5. Correctness Specs and Controls

- `test/01_unit/lib/common/ctype_spec.spl` (Rust seed `--mode=interpreter --clean`): **10 total, 10 passed, 0 failed** (`outcome=OK`).
- `test/05_perf/ctype/ctype_fast_path_spec.spl` (Rust seed `--mode=interpreter --clean`): **2 total, 2 passed, 0 failed** (`outcome=OK`).
- `sh scripts/check/check-ctype-benchmark-enforcement.shs`: **PASS — 5 ctype benchmark enforcement control(s) checked (native performance NOT_RUN)**.
- `bash scripts/build/build-carbon-libs.shs --check-versions --base HEAD`: **PASS — 16 pack(s) verified (`version_bump_required: 0`)**.
