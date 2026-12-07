# x86-64 Freestanding QEMU SIMD Parity Specification

> Verifies live x86-64 freestanding execution parity of the levelled SIMD vector provider (`http_sse2.c`/`http_avx2.c`/`http_avx512.c`, `bitmap_sse2.c`/`bitmap_avx2.c`/`bitmap_avx512.c`, `text_level_kernels.c`) and `Engine2D` fill/blend dispatch (`runtime_simd_dispatch.c`) against independent scalar oracles under `qemu-x86_64`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# x86-64 Freestanding QEMU SIMD Parity Specification

Verifies live x86-64 freestanding execution parity of the levelled SIMD vector provider (`http_sse2.c`/`http_avx2.c`/`http_avx512.c`, `bitmap_sse2.c`/`bitmap_avx2.c`/`bitmap_avx512.c`, `text_level_kernels.c`) and `Engine2D` fill/blend dispatch (`runtime_simd_dispatch.c`) against independent scalar oracles under `qemu-x86_64`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Runtime |
| Status | Active |
| Requirements | N/A (REQ-PERF-W7-X86-SIMD) |
| Plan | [simd_x86_riscv_carbon_plan_2026-12-07.md](doc/03_plan/compiler/perf/simd_x86_riscv_carbon_plan_2026-12-07.md) |
| Design | [simd_x86_riscv_carbon_design_v1.md](doc/05_design/compiler/perf/simd_x86_riscv_carbon_design_v1.md) |
| Research | N/A |
| Source | `test/02_integration/runtime/simd_x86_qemu_parity_spec.spl` |
| Updated | 2026-12-07 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Verifies live x86-64 freestanding execution parity of the levelled SIMD vector provider (`http_sse2.c`/`http_avx2.c`/`http_avx512.c`, `bitmap_sse2.c`/`bitmap_avx2.c`/`bitmap_avx512.c`, `text_level_kernels.c`) and `Engine2D` fill/blend dispatch (`runtime_simd_dispatch.c`) against independent scalar oracles under `qemu-x86_64`.

## Purpose and Audience

- **Purpose:** Prove bit-exact runtime parity and CPUID+XCR0 level admission across x86-64 microarchitecture levels (`L1` SSE2, `L3` AVX2, `L4` AVX-512 fallback) without requiring a foreign libc sysroot.
- **Audience:** Runtime, compiler performance, and cross-platform vector provider maintainers.

## Examples

Run in interpreter mode on a host with `clang`, `lld`, and `qemu-x86_64`:

```sh
SIMPLE_LIB=src bin/simple test test/02_integration/runtime/simd_x86_qemu_parity_spec.spl --mode=interpreter
```

Expected QEMU parity output across CPU models:

- `-cpu qemu64`: admits `level=1` (`reason=cpu-missing:ssse3`), `sse=1 avx2=0 avx512=0`
- `-cpu Haswell`: admits `level=3` (`reason=cpu-missing:avx512f`), `sse=1 avx2=1 avx512=0`
- `-cpu max`: admits `level=3` (`reason=cpu-missing:avx512f`) safely when TCG lacks AVX-512
- `SIMPLE_VECTOR_MAX_LEVEL=1` on `-cpu Haswell`: enforces build cap `level=1` (`reason=cap:1`)

## Compatibility and Limitations

- Executes live x86-64 static freestanding ELF binaries (`_start` + Linux `sys_write`/`sys_exit`) under `qemu-x86_64`.
- Live AVX-512 `zmm` instruction execution requires physical AVX-512 hardware because QEMU 11.1.1 TCG does not emulate `avx512f`.
- Windows COFF/PE runtime execution requires physical Windows or Wine (`wine` is unavailable on this ARM64 host).
# @manual: primary

## Scenarios

### x86-64 freestanding QEMU SIMD parity across microarchitecture levels

#### uncapped L4 binary across qemu64, Haswell, and max CPU models

#### admits L1 SSE2 on qemu64 and L3 AVX2 on Haswell/max with zero parity mismatches

- Build freestanding x86-64 Linux parity oracle binary
   - Expected: mk_rc equals `0`
   - Expected: brc equals `0`
- Execute under qemu-x86_64 -cpu qemu64 (L1 SSE2)
   - Expected: rc1 equals `0`
- Execute under qemu-x86_64 -cpu Haswell (L3 AVX2)
   - Expected: rc3 equals `0`
- Execute under qemu-x86_64 -cpu max (CPUID+XCR0 safely gates AVX-512 when TCG lacks AVX-512)
   - Expected: rcm equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 38 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build freestanding x86-64 Linux parity oracle binary")
val clang = find_bin("/home/yoon/dev/llvm/install/bin/clang", "clang")
val qemu = find_bin("/home/yoon/.local/bin/qemu-x86_64", "qemu-x86_64")
val pid = getpid()
val work = "/tmp/w7_qemu_spec_{pid}"
val (_mk_o, _mk_e, mk_rc) = process_run("mkdir", ["-p", work])
expect(mk_rc).to_equal(0)

val bin_l4 = "{work}/simd_test_l4"
val brc = build_freestanding_x86_binary(clang, work, "4", bin_l4)
expect(brc).to_equal(0)

step("Execute under qemu-x86_64 -cpu qemu64 (L1 SSE2)")
val (out1, _err1, rc1) = process_run(qemu, ["-cpu", "qemu64", bin_l4])
expect(rc1).to_equal(0)
expect(out1).to_contain("SIMD_X86_QEMU_PARITY=pass")
expect(out1).to_contain("level=1")
expect(out1).to_contain("reason=cpu-missing:ssse3")
expect(out1).to_contain("sse=1 avx2=0 avx512=0")
expect(out1).to_contain("bitmap_cases=1088 http_cases=768 text_cases=826 engine2d_cases=760")

step("Execute under qemu-x86_64 -cpu Haswell (L3 AVX2)")
val (out3, _err3, rc3) = process_run(qemu, ["-cpu", "Haswell", bin_l4])
expect(rc3).to_equal(0)
expect(out3).to_contain("SIMD_X86_QEMU_PARITY=pass")
expect(out3).to_contain("level=3")
expect(out3).to_contain("reason=cpu-missing:avx512f")
expect(out3).to_contain("sse=1 avx2=1 avx512=0")
expect(out3).to_contain("bitmap_cases=1088 http_cases=768 text_cases=826 engine2d_cases=760")

step("Execute under qemu-x86_64 -cpu max (CPUID+XCR0 safely gates AVX-512 when TCG lacks AVX-512)")
val (outm, _errm, rcm) = process_run(qemu, ["-cpu", "max", bin_l4])
expect(rcm).to_equal(0)
expect(outm).to_contain("SIMD_X86_QEMU_PARITY=pass")
expect(outm).to_contain("level=3")
expect(outm).to_contain("sse=1 avx2=1 avx512=0")

val (_rmo, _rme, _rmrc) = process_run("rm", ["-rf", work])
```

</details>

#### build-capped L1 binary on AVX2-capable CPU model

#### honors SIMPLE_VECTOR_MAX_LEVEL=1 cap even when CPU supports AVX2

- Build L1-capped binary and run under qemu-x86_64 -cpu Haswell
   - Expected: mk_rc equals `0`
   - Expected: brc equals `0`
   - Expected: rcc equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build L1-capped binary and run under qemu-x86_64 -cpu Haswell")
val clang = find_bin("/home/yoon/dev/llvm/install/bin/clang", "clang")
val qemu = find_bin("/home/yoon/.local/bin/qemu-x86_64", "qemu-x86_64")
val pid = getpid()
val work = "/tmp/w7_qemu_cap_spec_{pid}"
val (_mk_o, _mk_e, mk_rc) = process_run("mkdir", ["-p", work])
expect(mk_rc).to_equal(0)

val bin_l1 = "{work}/simd_test_l1"
val brc = build_freestanding_x86_binary(clang, work, "1", bin_l1)
expect(brc).to_equal(0)

val (outc, _errc, rcc) = process_run(qemu, ["-cpu", "Haswell", bin_l1])
expect(rcc).to_equal(0)
expect(outc).to_contain("SIMD_X86_QEMU_PARITY=pass")
expect(outc).to_contain("level=1")
expect(outc).to_contain("reason=cap:1")
expect(outc).to_contain("bitmap_cases=1088 http_cases=768 text_cases=826 engine2d_cases=760")

val (_rmo, _rme, _rmrc) = process_run("rm", ["-rf", work])
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `N/A (REQ-PERF-W7-X86-SIMD)`
- **Plan:** `[simd_x86_riscv_carbon_plan_2026-12-07.md](doc/03_plan/compiler/perf/simd_x86_riscv_carbon_plan_2026-12-07.md)`
- **Design:** `[simd_x86_riscv_carbon_design_v1.md](doc/05_design/compiler/perf/simd_x86_riscv_carbon_design_v1.md)`


</details>
