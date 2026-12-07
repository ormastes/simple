# SIMD Text Search Selectivity & Appendix A Verification (`PERF-Q5A-SIMD`), 2026-12-07

**Lane:** `PERF-Q5A-SIMD`  
**Base Revision:** `origin/release/1.0.0` (`e448b2cd3419a34bc0a9997bd8515adcf991ce88`)  
**Owner File:** [text_level_kernels.c](../../../src/runtime/providers/vector/text_level_kernels.c)  
**Qualification Spec:** [search_and_tile_boundaries_spec.spl](../../../test/05_perf/qualification/search_and_tile_boundaries_spec.spl)  
**Generated Manual:** [search_and_tile_boundaries_spec.md](../../06_spec/05_perf/qualification/search_and_tile_boundaries_spec.md)

---

## 1. Root Cause & Implemented Fix

Before this change, `find_first` and `find_last` in `text_level_kernels.c` used a two-byte Mula filter (`eq_mask(h + i, n[0]) & eq_mask(h + i + span, n[span])`). That caused two severe failure modes:

1. **Interior collision (`aaaaaaaaaaaaaaxa` on `'a'` haystack):** Because `n[0] == 'a'` and `n[span] == 'a'`, every position in the 1 MiB haystack passed the two-byte filter and invoked `bytes_equal` (`100%` false-positive verification), degrading to `8,416.12 µs/scan` (`3.073×` slower than glibc `memmem`). On ARM64 NEON, calling `eq_mask` (two `vaddv_u8` horizontal reductions) separately per byte also throttled distinctive-end throughput (`213.60 µs/scan` vs glibc `66.47 µs/scan`).
2. **Uniform needles (`has_diff == 0`, e.g., `aaaaaaaaaaaaaaaa`) and periodic misses:** Uniform needles had no discriminating byte and ran `bytes_equal` at every position (`O(N * nlen)`).

### Changes in `text_level_kernels.c`

All existing NEON, SSE2, AVX2, AVX-512BW, SVE, and portable SIMD kernels for UTF-8 validation/counting, ASCII check/case folding, and `eq_mask` signatures are preserved:

1. **Three-byte selective filter (`pick_mid` + `eq3_mask`):** At pre-loop setup (`nlen >= 3`), `pick_mid` selects an interior discriminating byte `mid` (`0 < mid < span`) with `n[mid] != n[0] && n[mid] != n[span]` (preferring near-end for `find_first`, near-start for `find_last`), falling back to `n[k] != n[0]` / `n[k] != n[span]` when `n[0] != n[span]` and only two distinct bytes exist. On NEON, `eq3_mask` combines the three `vceqq_u8` predicates in vector registers and uses a single `vshrn_n_u16` fast-zero check + `vpaddq_u8` bitmask extraction only when non-zero; `eq_mask` also uses `vpaddq_u8` instead of dual `vaddv_u8`.
2. **Sparse `4*W` prefilter (`eq_any4`) with density fallback:** For non-uniform needles, the outer loop scans `4 * W` bytes at `h + i + mid` using `eq_any4`. Only chunks with an interior-byte hit enter `eq3_mask`. If observed `mid` chunk hit rate exceeds `25%` after `32` chunks (`blocks >= 32 && mid_hits * 4 > blocks`), the loop switches to the branchless `W`-wide `eq3_mask` loop so dense random text avoids branch mispredictions.
3. **Uniform-needle `O(N)` run tracking (`find_first_same`, `find_last_same`):** When `has_diff == 0` (`n[0..nlen-1]` all identical), single-byte `eq_mask` tracks consecutive matching runs across `FULL_MASK`, `0`, and mixed blocks in strict `O(N)` time without calling `bytes_equal`.
4. **High-density verification fallback (`twoway_find`):** If `nlen > 8` and `bytes_equal` misses reach `64`, search switches to a libc-free Crochemore-Perrin Two-Way `O(N)` scan (`rev=0` for `find_first`, `rev=1` for `find_last`) to prevent `O(N * nlen)` worst-case behavior on adversarial periodic needles.

---

## 2. Host & Appendix A Measurement Protocol

- **Architecture / CPU:** `aarch64` Linux (20 CPUs: Cortex-X925 / Cortex-A725), pinned to CPU 1 (`os.sched_setaffinity(0, {1})`)
- **Compiler / libc:** GCC 13.3.0 (`gcc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0`), Ubuntu GLIBC 2.39-0ubuntu8.8
- **Compile command:** `gcc -O3 -ffunction-sections -fdata-sections -Wl,--gc-sections -Isrc/runtime/providers/vector -o <bin> <driver>.c src/runtime/providers/vector/text_level_kernels.c`
- **Protocol:** `N = 1,048,576` bytes (`1 MiB`), `REP = 96` (`bench`, `needle-at-end-xy`) and `REP = 8` (`collision`, `aaaaaaaaaaaaaaxa`), `2` warmup blocks followed by `31` alternating-order paired blocks (`simple`, `libc`, `noop` on even blocks; `libc`, `simple`, `noop` on odd blocks). `p95` is nearest rank 30 of 31.

### Binary Digests (ARM64)

| Phase | Binary | SHA-256 |
|---|---|---|
| Baseline (`e448b2cd341`) | `bench` | `54925dc3583dde2caa9a637230abb25dcc09a9b31dfcba313357baeff324eb38` |
| Baseline (`e448b2cd341`) | `collision` | `eb11a54c128ca0d255e8cea62d5a0a945b719e7f4d30e05da5186a67bab8ec52` |
| After (`PERF-Q5A-SIMD`) | `bench` | `7af8aa84561dd3d9c1e76518add83cee65762f911135f74d0ea99114afd2e8c7` |
| After (`PERF-Q5A-SIMD`) | `collision` | `3f311d19ded61a65e6f884c42e8e548df3b34310e14e63b5c35d7bcbaa72e508` |

---

## 3. Before / After Appendix A Results (ARM64)

| Corpus | Searches/proc | Phase | Simple p50 / p95 (µs/scan) | glibc p50 / p95 (µs/scan) | Paired median ratio (Simple/glibc) | Proc p50 ms (Simple / glibc / noop) | Median VmHWM KiB (Simple / glibc) |
|---|---:|---|---:|---:|---:|---:|---:|
| Distinctive, `needle-at-end-xy` | 96 | Baseline | 213.60 / 216.98 | 66.47 / 67.16 | 3.213 | 21.933 / 7.781 / 0.835 | 2,252 / 2,252 |
| Distinctive, `needle-at-end-xy` | 96 | **After** | **31.90 / 32.60** | 66.81 / 67.70 | **0.479** | **4.311 / 7.641 / 0.801** | 2,256 / 2,256 |
| Repetitive, `aaaaaaaaaaaaaaxa` | 8 | Baseline | 8,416.12 / 8,592.37 | 2,737.59 / 2,757.76 | 3.073 | 68.675 / 23.318 / 0.817 | 2,256 / 2,256 |
| Repetitive, `aaaaaaaaaaaaaaxa` | 8 | **After** | **32.10 / 35.01** | 2,749.30 / 2,774.41 | **0.012** | **1.408 / 23.263 / 0.829** | 2,260 / 2,256 |

- **`needle-at-end-xy`:** `6.70×` faster than baseline (`213.60 → 31.90 µs/scan`), `2.09×` faster than glibc `memmem`.
- **`aaaaaaaaaaaaaaxa`:** `262.18×` faster than baseline (`8,416.12 → 32.10 µs/scan`), `85.65×` faster than glibc `memmem`.

### Raw Paired Blocks (First 16 of 31, µs/scan)

| Block | Bench Before (S / L) | Bench After (S / L) | Collision Before (S / L) | Collision After (S / L) |
|---:|---:|---:|---:|---:|
| 1 | 213.692 / 66.069 | 32.076 / 66.555 | 8416.120 / 2751.820 | 31.554 / 2743.416 |
| 2 | 214.454 / 66.027 | 31.462 / 67.059 | 8407.044 / 2762.566 | 31.602 / 2749.156 |
| 3 | 212.570 / 65.936 | 32.050 / 66.409 | 8339.872 / 2738.750 | 32.664 / 2748.194 |
| 4 | 213.862 / 66.097 | 31.486 / 66.849 | 8421.012 / 2737.586 | 32.544 / 2747.486 |
| 5 | 214.006 / 66.348 | 31.646 / 67.290 | 8423.974 / 2732.508 | 35.014 / 2745.058 |
| 6 | 213.990 / 66.407 | 32.293 / 67.106 | 8372.914 / 2734.030 | 32.000 / 2749.298 |
| 7 | 214.280 / 66.516 | 31.508 / 66.583 | 8340.152 / 2731.872 | 34.202 / 2751.092 |
| 8 | 214.756 / 66.200 | 32.586 / 66.774 | 8421.676 / 2736.834 | 31.838 / 2739.122 |
| 9 | 214.126 / 68.329 | 31.620 / 67.519 | 8449.390 / 2737.538 | 31.770 / 2757.468 |
| 10 | 213.246 / 67.092 | 31.689 / 66.942 | 8458.582 / 2747.508 | 31.910 / 2742.894 |
| 11 | 216.977 / 66.399 | 31.663 / 65.991 | 8406.686 / 2736.046 | 33.510 / 2767.162 |
| 12 | 217.902 / 66.510 | 32.604 / 65.976 | 8417.800 / 2737.606 | 33.106 / 2762.432 |
| 13 | 212.582 / 67.161 | 32.065 / 65.861 | 8421.476 / 2733.138 | 32.388 / 2748.790 |
| 14 | 213.222 / 66.118 | 31.745 / 66.106 | 8459.596 / 2757.758 | 31.680 / 2763.494 |
| 15 | 213.630 / 66.307 | 33.041 / 66.395 | 8592.374 / 2735.646 | 31.672 / 2771.354 |
| 16 | 213.599 / 66.182 | 32.129 / 67.099 | 8433.088 / 2740.352 | 32.272 / 2749.782 |

### Extended Corpora (1 MiB, CPU 1 pinned, 32 iterations)

| Workload | Simple (µs/scan) | glibc `memmem` (µs/scan) | Ratio |
|---|---:|---:|---:|
| Uniform 16-byte needle `aaaaaaaaaaaaaaaa` on `(15*'a' + 'x')` near-miss haystack | 120.62 | 400.39 | **0.301** |
| `SIMPLE_VECTOR_TEXT_FIND_LAST` on `aaaaaaaaaaaaaaxa` at offset 0 (`'a'` haystack) | 32.68 | — | — |
| Random `[a-z]` haystack with `needle-at-end-xy` (density fallback active) | 91.99 | 100.02 | **0.920** |

---

## 4. Verification Summary

- **C Oracle (`gcc -O3 -Wall -Wextra -Werror` and `-O2 -g -fsanitize=address,undefined`):** `26,873` checks PASS (`nlen = 0..128`, unaligned offsets `0..63`, `mprotect(PROT_NONE)` page-boundary guard, uniform needles, Two-Way periodic fallback, and UTF-8/ASCII sanity).
- **Levelled Vector Provider Wire Parity (`vector_text_level_parity` on Clang L1 NEON / L2 SVE / L3 SVE2 DSO):** `PASS level=3 text_parity_checks=2154075`.
- **SPipe Qualification Spec (`search_and_tile_boundaries_spec.spl`):** `3 total, 3 passed, 0 failed`; `spipe-docgen`: `1 complete, 0 stubs`.
- **Build & Guard Gates:** `scripts/build/build-carbon-libs.shs --check-versions` PASS, `scripts/audit/direct-env-runtime-guard.shs --working` & `--staged` PASS, `find doc/06_spec -name '*_spec.spl' | wc -l` == `0`.
