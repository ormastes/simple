# Wave 7 `W7-RVV`: RISC-V Linux `rv64gcv` RVV 1.0 Text/HTTP/Bitmap SIMD Kernels & Freestanding QEMU Parity Report (2026-12-07)

**Lane:** `W7-RVV`  
**Base Revision:** `origin/release/1.0.0` (`77a28fa43d5`)  
**Owner Files:**
- [text_level_kernels.c](../../../src/runtime/providers/vector/text_level_kernels.c)
- [http_rvv.c](../../../src/runtime/providers/vector/http_rvv.c)
- [bitmap_rvv.c](../../../src/runtime/providers/vector/bitmap_rvv.c)
- [simd_rvv_qemu_freestanding_test.c](../../../src/runtime/test/simd_rvv_qemu_freestanding_test.c)
- [simd_riscv_rvv_spec.spl](../../../test/01_unit/runtime/simd_riscv_rvv_spec.spl)
- [simd_riscv_qemu_spec.spl](../../../test/02_integration/runtime/simd_riscv_qemu_spec.spl)
- [simd_riscv_qemu_spec.md](../../06_spec/02_integration/runtime/simd_riscv_qemu_spec.md)

> [!IMPORTANT]
> **Measurement Scope Disclaimer:** Execution under QEMU user-mode (`/home/yoon/.local/bin/qemu-riscv64 -cpu rv64,v=true,vlen=128` and `vlen=256`, plus `vlen=512`/`vlen=1024` sanity runs) verifies **functional correctness, RVV 1.0 ISA encoding, and multi-VLEN parity** across vector register widths — **NOT physical RISC-V hardware cycle performance**. No hardware RISC-V silicon timing is claimed here.

---

## 1. Summary of Changes

### 1.1 RVV 1.0 Text Kernels (`src/runtime/providers/vector/text_level_kernels.c`)

Added `#elif defined(__riscv) && defined(__riscv_vector)` (`TEXT_RVV_SPAN`) using `<riscv_vector.h>` RVV 1.0 VLEN-agnostic intrinsics (`__riscv_vsetvl_e8m1`, `__riscv_vsetvl_e8m4`, `__riscv_vfirst_m_b8`, `__riscv_vcpop_m_b8`, `__riscv_vmsbf_m_b8`, `__riscv_vmsif_m_b8`, `__riscv_vmandn_mm_b8`, `__riscv_vsm_v_b8`, `__riscv_vxor_vx_u8m1_mu`), preserving all existing x86 (`__AVX512BW__`, `__AVX2__`, `__SSE2__`) and ARM64 (`__ARM_NEON`, `__ARM_FEATURE_SVE`) kernels verbatim:

1. **`utf8_find_invalid` (`UTF8_VALIDATE`, `UTF8_FIND_INVALID`):** Scans `vl = __riscv_vsetvl_e8m1(len - i)` bytes per step, fast-skipping pure ASCII vectors (`__riscv_vfirst_m_b8(vmsgeu_vx(0x80)) < 0`) and jumping directly to `i + first_hi` for shared Unicode Table 3-7 `walk_utf8` boundary verification.
2. **`utf8_count`:** Counts non-continuation bytes (`(b & 0xC0) != 0x80`) via `__riscv_vand_vx_u8m1`, `__riscv_vmsne_vx_u8m1_b8`, and `__riscv_vcpop_m_b8`.
3. **`ascii_check`:** Checks `>= 0x80` via `__riscv_vmsgeu_vx_u8m1_b8` and `__riscv_vfirst_m_b8`.
4. **`ascii_case` (`ASCII_UPPER`, `ASCII_LOWER`):** Computes `(uint8_t)(x - first) < 26` and applies masked bit-5 toggle via `__riscv_vxor_vx_u8m1_mu` (supports disjoint and in-place `out == in`, `len == 0` NULL-safe).
5. **`find_first` / `find_last`:** Integrates seamlessly with shared `pick_mid`, `bytes_equal`, and `twoway_find`:
   - Sparse `e8m4` prefilter (`__riscv_vsetvl_e8m4`) scanning `4 * vlmax_e8m1` interior `cm` bytes per vector load (`64B` at `VLEN=128`, `128B` at `VLEN=256`, `256B` at `VLEN=512`, `512B` at `VLEN=1024`), jumping directly to `hit_m` and switching to dense `e8m1` on `blocks >= 32 && mid_hits * 4 > blocks`.
   - 3-byte selective `rvv_eq3_mask` (`cm`, `c0`, `c1`) with early zero-mask short-circuiting and Crochemore-Perrin `twoway_find` fallback (`nlen > 8 && cmp_misses >= 64`).
   - Uniform-needle `O(N)` run trackers (`find_first_same` via `vmsbf`/`vmsif`/`vmandn`; `find_last_same` via `rvv_mask_to_words` using `__riscv_vsm_v_b8` into little-endian `uint64_t` words, supporting `VLEN` up to `8192` without fixed-128 assumptions).

### 1.2 HTTP & Bitmap RVV Kernel Hardening (`http_rvv.c`, `bitmap_rvv.c`)

- **`http_rvv.c` (`simple_http_kernel`):** Validated non-NULL `found`, `op` in `{SIMPLE_VECTOR_HTTP_FIND_BYTE, SIMPLE_VECTOR_HTTP_FIND_CRLF}`, non-NULL `input` when `bytes > 0`, safe `candidates` bounding for `0`/`1`-byte inputs, and shifted LF load bounded by `vl` so CRLF split at `vl` never reads past `bytes`.
- **`bitmap_rvv.c` (`simple_bitmap_kernel`):** Added missing `op` bounds validation (`SIMPLE_VECTOR_BITMAP_AND_U32`, `SIMPLE_VECTOR_BITMAP_OR_U32` — previously invalid `op` silently fell through to `OR`), added `n > 0 && (!a || !b || !out)` guard returning `UINT64_MAX`, and kept `n == 0` safe without dereferencing pointers.

### 1.3 Freestanding Oracle & SPipe Test Coverage

- **`src/runtime/test/simd_rvv_qemu_freestanding_test.c`:** Freestanding static RISC-V Linux ELF (`_start` + Linux `ecall` `sys_write`/`sys_exit`, zero sysroot/libc) verifying `text_level_kernels.c`, `http_rvv.c`, and `bitmap_rvv.c` against independent scalar oracles (`151,341` checks) across:
  - `n = 0..513` sweeps and unaligned offsets `0..63` (`uint32_t` word offsets `0..7` for bitmap),
  - Empty spans (`n = 0`, NULL pointers), 1-byte inputs, invalid `op` bounds, and past-end canary guards,
  - Appendix A patterns (`needle-at-end-xy`, `aaaaaaaaaaaaaaxa`, uniform `aaaaaaaaaaaaaaaa`), density fallback, and Two-Way periodic fallback,
  - Valid multi-byte UTF-8 boundary straddles (`2/3/4`-byte) and all ill-formed UTF-8 classes,
  - ASCII upper/lower (out-of-place and in-place) across all `256` byte values,
  - HTTP `FIND_BYTE`/`FIND_CRLF` including CRLF split across `vl` (`15/16`, `31/32`, `63/64`, `127/128`, `255/256`) and bare `\r` decoys,
  - Bitmap `AND`/`OR` with pre/post guard words.

---

## 2. Verification Results

### 2.1 Toolchain Used
- **Cross-Compiler / Linker / ELF Tools:** Clang `23.1.2` (`/home/yoon/dev/llvm/install-23.1.2/bin/clang`), `ld.lld`, `llvm-objdump`, `llvm-readobj`, `llvm-nm` (`--target=riscv64-linux-gnu -march=rv64gcv -mabi=lp64d -std=c11 -O2 -Wall -Wextra -Werror -ffreestanding`).
- **QEMU Emulator:** `/home/yoon/.local/bin/qemu-riscv64` (`11.1.1`).

### 2.2 Freestanding RVV QEMU Live Parity (Functional Correctness & Multi-VLEN)

| QEMU CPU Config | `vlmax_e8` | Oracle Checks | Outcome |
|---|---:|---:|---|
| `-cpu rv64,v=true,vlen=128` | `16` | `151,341` | `PASS` |
| `-cpu rv64,v=true,vlen=256` | `32` | `151,341` | `PASS` |
| `-cpu rv64,v=true,vlen=512` | `64` | `151,341` | `PASS` |
| `-cpu rv64,v=true,vlen=1024` | `128` | `151,341` | `PASS` |

### 2.3 SPipe Specs & Generated Manual

| Spec | Verdict | Notes |
|---|---|---|
| `test/01_unit/runtime/simd_riscv_rvv_spec.spl` | `3 total, 3 passed, 0 failed` | Verified RVV cross-compile, `vsetvli`/`vle8.v`/`vmseq.vx`/`vfirst.m`/`vcpop.m`/`vle32.v`/`vse32.v` mnemonics, zero `.init_array`/`.ctors`/`.tdata`/`.tbss`/TLS/undefined symbols |
| `test/02_integration/runtime/simd_riscv_qemu_spec.spl` | `1 total, 1 passed, 0 failed` | Built freestanding ELF and ran live under `qemu-riscv64` at `VLEN=128` (`vlmax_e8=16`) and `VLEN=256` (`vlmax_e8=32`) |
| `spipe-docgen --output doc/06_spec --no-index` | `1 complete, 0 stubs` | Generated `doc/06_spec/02_integration/runtime/simd_riscv_qemu_spec.md` |

### 2.4 Host ARM64 Regression & Cross-Target Gates

- **Host ARM64 Qualification Spec (`test/05_perf/qualification/search_and_tile_boundaries_spec.spl`):** `3 total, 3 passed, 0 failed`.
- **Host ARM64 C ASan/UBSan Parity Oracle (`gcc -O2 -g -fsanitize=address,undefined`):** `PASS arm64_asan_ubsan_checks=13504` (page-boundary `mprotect(PROT_NONE)` + uniform/distinctive needles).
- **Vector Provider Cross-Target Compile Gate (`scripts/check/check-vector-provider-levels.shs ... compile`):** `PASS — 139 checked, 0 failed, 0 skipped` across all 9 freestanding targets (`x86_64`/`aarch64`/`riscv64` FreeBSD, macOS, Windows-ARM, ELF).
- **Vector Provider Host ARM64 Run Gate (`scripts/check/check-vector-provider-levels.shs ... run`):** `PASS — 39 checked, 0 failed, 0 skipped` (`cap0..cap4` L0–L3, `2,154,075` text parity checks, `1,223,212` bitmap/http parity checks, `text route: PASS — 21 checked`).
