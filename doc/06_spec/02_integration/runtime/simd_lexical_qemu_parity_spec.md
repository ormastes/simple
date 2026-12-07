# Cross-ISA Freestanding Lexical SIMD QEMU & Host NEON Parity Specification

> Verifies live cross-ISA execution parity of the freestanding 32-byte lexical candidate-mask kernels (`lexical_mask_kernels.c`) and runtime dispatcher (`runtime_simd_lexical.c`) against independent scalar oracles (`simple_lexical_classify_scalar`, `lexical_candidate_masks_scalar_v1`, and `lexical_advisory_scan_v1`) under `qemu-x86_64`, `qemu-riscv64`, and native host ARM64 NEON DSO loading (`lexical_simd_provider_v1.spl`).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Cross-ISA Freestanding Lexical SIMD QEMU & Host NEON Parity Specification

Verifies live cross-ISA execution parity of the freestanding 32-byte lexical candidate-mask kernels (`lexical_mask_kernels.c`) and runtime dispatcher (`runtime_simd_lexical.c`) against independent scalar oracles (`simple_lexical_classify_scalar`, `lexical_candidate_masks_scalar_v1`, and `lexical_advisory_scan_v1`) under `qemu-x86_64`, `qemu-riscv64`, and native host ARM64 NEON DSO loading (`lexical_simd_provider_v1.spl`).

## At a Glance

| Field | Value |
|-------|-------|
| Category | Runtime |
| Status | Active |
| Requirements | N/A (REQ-PERF-W8-LEX-SIMD) |
| Plan | [gpu_frontend_and_portable_simd_plan_2026-12-07.md](doc/05_design/compiler/frontend/gpu_frontend_and_portable_simd_plan_2026-12-07.md) |
| Design | [gpu_frontend_offload_switch_design.md](doc/05_design/compiler/frontend/gpu_frontend_offload_switch_design.md) |
| Research | N/A |
| Source | `test/02_integration/runtime/simd_lexical_qemu_parity_spec.spl` |
| Updated | 2026-12-07 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Verifies live cross-ISA execution parity of the freestanding 32-byte lexical candidate-mask kernels (`lexical_mask_kernels.c`) and runtime dispatcher (`runtime_simd_lexical.c`) against independent scalar oracles (`simple_lexical_classify_scalar`, `lexical_candidate_masks_scalar_v1`, and `lexical_advisory_scan_v1`) under `qemu-x86_64`, `qemu-riscv64`, and native host ARM64 NEON DSO loading (`lexical_simd_provider_v1.spl`).

## Purpose and Audience

- **Purpose:** Prove bit-exact parity across all 9 published lexical candidate classes (`LEX_CAND_*`), partial-tail bit zeroing, small-input (`< 64 B`) scalar bypass, and runtime ISA admission across x86-64 (SSE2/AVX2), RISC-V 64 (`rv64gc`/`rv64gcv`), and ARM64 (NEON).
- **Audience:** Compiler frontend, parser framework, and runtime SIMD maintainers.

## Examples

Run in interpreter mode on a host with `clang`, `lld`, `qemu-x86_64`, and `qemu-riscv64`:

```sh
SIMPLE_LIB=src bin/simple test test/02_integration/runtime/simd_lexical_qemu_parity_spec.spl --mode=interpreter
```

Expected live parity results:

- `qemu-x86_64 -cpu qemu64`: admits `provider=sse2` (`reason=sse2:xcr0-missing-ymm`), `checks=211972`
- `qemu-x86_64 -cpu Haswell`: admits `provider=avx2` (`reason=avx2`), `checks=211972`
- `qemu-riscv64 -cpu rv64,v=true,vlen=128`: admits `provider=rvv`, `vlmax_e8=16`, `checks=211972`
- `qemu-riscv64 -cpu rv64,v=true,vlen=256`: admits `provider=rvv`, `vlmax_e8=32`, `checks=211972`
- `qemu-riscv64 -cpu rv64,v=false` (`rv64gc` baseline dispatcher): admits `provider=scalar` (`reason=scalar:rvv-unavailable`), `checks=211972`
- Native host ARM64 NEON DSO: admits `provider=neon`, `divergence_bits=0` through `lexical_advisory_scan_v1`

## Compatibility and Limitations

- QEMU user-mode execution verifies **functional correctness and ISA encoding** across x86-64 and RISC-V vector widths, not physical x86-64 or RISC-V hardware timing.
- Windows COFF/PE runtime execution requires physical Windows or Wine (`wine` is unavailable on this ARM64 host).
# @manual: primary

## Scenarios

### Cross-ISA lexical SIMD QEMU and native NEON parity

#### live qemu-x86_64 SSE2 and AVX2 parity

#### passes bit-exact parity across qemu64 (SSE2) and Haswell (AVX2)

- Build static freestanding x86-64 lexical parity ELF
   - Expected: file_exists(qemu) is true
   - Expected: mk_rc equals `0`
   - Expected: r1 equals `0`
   - Expected: r2 equals `0`
   - Expected: r3 equals `0`
   - Expected: rl equals `0`
- Execute under qemu-x86_64 -cpu qemu64 (SSE2)
   - Expected: rc_sse equals `0`
- Execute under qemu-x86_64 -cpu Haswell (AVX2)
   - Expected: rc_avx equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 51 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build static freestanding x86-64 lexical parity ELF")
val clang = find_bin("/home/yoon/dev/llvm/install/bin/clang", "clang")
val qemu = find_bin("/home/yoon/.local/bin/qemu-x86_64", "qemu-x86_64")
expect(file_exists(qemu)).to_equal(true)
val pid = getpid()
val work = "/tmp/w8_lex_qemu_x86_{pid}"
val (_mk_o, _mk_e, mk_rc) = process_run("mkdir", ["-p", work])
expect(mk_rc).to_equal(0)

val ok_k = "{work}/k.o"
val ok_d = "{work}/d.o"
val ok_t = "{work}/t.o"
val elf = "{work}/lex_x86.elf"

val (_o1, _e1, r1) = process_run(clang, [
    "--target=x86_64-linux-gnu", "-march=x86-64", "-std=c11", "-O2",
    "-Wall", "-Wextra", "-Werror", "-ffreestanding", "-c", LEX_KERNELS, "-o", ok_k
])
val (_o2, _e2, r2) = process_run(clang, [
    "--target=x86_64-linux-gnu", "-march=x86-64", "-std=c11", "-O2",
    "-Wall", "-Wextra", "-Werror", "-ffreestanding", "-DSIMPLE_LEXICAL_NO_SELF_SCALAR",
    "-c", LEX_DISP_C, "-o", ok_d
])
val (_o3, _e3, r3) = process_run(clang, [
    "--target=x86_64-linux-gnu", "-march=x86-64", "-std=c11", "-O2",
    "-Wall", "-Wextra", "-Werror", "-ffreestanding", "-c", LEX_ORACLE_TEST, "-o", ok_t
])
val (_ol, _el, rl) = process_run(clang, [
    "--target=x86_64-linux-gnu", "-nostdlib", "-static", "-fuse-ld=lld",
    ok_k, ok_d, ok_t, "-o", elf
])
expect(r1).to_equal(0)
expect(r2).to_equal(0)
expect(r3).to_equal(0)
expect(rl).to_equal(0)

step("Execute under qemu-x86_64 -cpu qemu64 (SSE2)")
val (out_sse, _err_sse, rc_sse) = process_run(qemu, ["-cpu", "qemu64", elf])
expect(rc_sse).to_equal(0)
expect(out_sse).to_contain("SIMD_LEX_QEMU_PARITY=pass")
expect(out_sse).to_contain("provider=sse2")
expect(out_sse).to_contain("checks=211972")

step("Execute under qemu-x86_64 -cpu Haswell (AVX2)")
val (out_avx, _err_avx, rc_avx) = process_run(qemu, ["-cpu", "Haswell", elf])
expect(rc_avx).to_equal(0)
expect(out_avx).to_contain("SIMD_LEX_QEMU_PARITY=pass")
expect(out_avx).to_contain("provider=avx2")
expect(out_avx).to_contain("checks=211972")

val (_rmo, _rme, _rmrc) = process_run("rm", ["-rf", work])
```

</details>

#### live qemu-riscv64 RVV 1.0 parity at VLEN=128 and VLEN=256

#### passes bit-exact parity across RVV VLEN=128, VLEN=256, and rv64gc scalar fallback

- Build static freestanding rv64gcv and levelled rv64gc ELFs
   - Expected: cc == "" is false
   - Expected: file_exists(qemu) is true
   - Expected: mk_rc equals `0`
   - Expected: r1 equals `0`
   - Expected: r2 equals `0`
   - Expected: r3 equals `0`
   - Expected: rl equals `0`
- Execute under qemu-riscv64 at VLEN=128 and VLEN=256
   - Expected: rc128 equals `0`
   - Expected: rc256 equals `0`
   - Expected: gr1 equals `0`
   - Expected: gr2 equals `0`
   - Expected: gr3 equals `0`
   - Expected: grl equals `0`
   - Expected: rc_nov equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 92 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build static freestanding rv64gcv and levelled rv64gc ELFs")
val cc = find_rvv_clang()
expect(cc == "").to_equal(false)
val lld = find_bin("/home/yoon/dev/llvm/install/bin/ld.lld", "ld.lld")
val qemu = find_bin("/home/yoon/.local/bin/qemu-riscv64", "qemu-riscv64")
expect(file_exists(qemu)).to_equal(true)
val pid = getpid()
val work = "/tmp/w8_lex_qemu_rv_{pid}"
val (_mk_o, _mk_e, mk_rc) = process_run("mkdir", ["-p", work])
expect(mk_rc).to_equal(0)

val rv_k = "{work}/rv_k.o"
val rv_d = "{work}/rv_d.o"
val rv_t = "{work}/rv_t.o"
val rv_elf = "{work}/lex_rvv.elf"

val (_o1, _e1, r1) = process_run(cc, [
    "--target=riscv64-linux-gnu", "-march=rv64gcv", "-mabi=lp64d",
    "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-ffreestanding",
    "-c", LEX_KERNELS, "-o", rv_k
])
val (_o2, _e2, r2) = process_run(cc, [
    "--target=riscv64-linux-gnu", "-march=rv64gcv", "-mabi=lp64d",
    "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-ffreestanding",
    "-DSIMPLE_LEXICAL_FREESTANDING", "-DSIMPLE_LEXICAL_NO_SELF_SCALAR",
    "-c", LEX_DISP_C, "-o", rv_d
])
val (_o3, _e3, r3) = process_run(cc, [
    "--target=riscv64-linux-gnu", "-march=rv64gcv", "-mabi=lp64d",
    "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-ffreestanding",
    "-c", LEX_ORACLE_TEST, "-o", rv_t
])
val (_ol, _el, rl) = process_run(lld, [
    "-static", "-e", "_start", rv_k, rv_d, rv_t, "-o", rv_elf
])
expect(r1).to_equal(0)
expect(r2).to_equal(0)
expect(r3).to_equal(0)
expect(rl).to_equal(0)

step("Execute under qemu-riscv64 at VLEN=128 and VLEN=256")
val (out128, _err128, rc128) = process_run(qemu, ["-cpu", "rv64,v=true,vlen=128", rv_elf])
val (out256, _err256, rc256) = process_run(qemu, ["-cpu", "rv64,v=true,vlen=256", rv_elf])
expect(rc128).to_equal(0)
expect(out128).to_contain("SIMD_LEX_QEMU_PARITY=pass")
expect(out128).to_contain("provider=rvv")
expect(out128).to_contain("vlmax_e8=16")
expect(out128).to_contain("checks=211972")

expect(rc256).to_equal(0)
expect(out256).to_contain("SIMD_LEX_QEMU_PARITY=pass")
expect(out256).to_contain("provider=rvv")
expect(out256).to_contain("vlmax_e8=32")
expect(out256).to_contain("checks=211972")

# Also verify rv64gc baseline-compiled dispatcher falls back safely when v=false.
val gc_k = "{work}/gc_k.o"
val gc_d = "{work}/gc_d.o"
val gc_t = "{work}/gc_t.o"
val gc_elf = "{work}/lex_rv64gc.elf"
val (_go1, _ge1, gr1) = process_run(cc, [
    "--target=riscv64-linux-gnu", "-march=rv64gcv", "-mabi=lp64d",
    "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-ffreestanding",
    "-Dsimple_lexical_classify_kernel=simple_lexical_classify_l1",
    "-c", LEX_KERNELS, "-o", gc_k
])
val (_go2, _ge2, gr2) = process_run(cc, [
    "--target=riscv64-linux-gnu", "-march=rv64gc", "-mabi=lp64d",
    "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-ffreestanding",
    "-DSIMPLE_LEXICAL_FREESTANDING", "-DSIMPLE_LEXICAL_LEVELLED", "-DSIMPLE_LEXICAL_NO_SELF_SCALAR",
    "-c", LEX_DISP_C, "-o", gc_d
])
val (_go3, _ge3, gr3) = process_run(cc, [
    "--target=riscv64-linux-gnu", "-march=rv64gc", "-mabi=lp64d",
    "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-ffreestanding",
    "-DSIMPLE_LEXICAL_FREESTANDING", "-DSIMPLE_LEXICAL_LEVELLED", "-c", LEX_ORACLE_TEST, "-o", gc_t
])
val (_gol, _gel, grl) = process_run(lld, [
    "-static", "-e", "_start", gc_k, gc_d, gc_t, "-o", gc_elf
])
expect(gr1).to_equal(0)
expect(gr2).to_equal(0)
expect(gr3).to_equal(0)
expect(grl).to_equal(0)

val (out_nov, _err_nov, rc_nov) = process_run(qemu, ["-cpu", "rv64,v=false", gc_elf])
expect(rc_nov).to_equal(0)
expect(out_nov).to_contain("SIMD_LEX_QEMU_PARITY=pass")
expect(out_nov).to_contain("provider=scalar")
expect(out_nov).to_contain("reason=scalar:rvv-unavailable")

val (_rmo, _rme, _rmrc) = process_run("rm", ["-rf", work])
```

</details>

#### native host ARM64 NEON DSO parity against scalar oracle

#### matches lexical_candidate_masks_scalar_v1 and lexical_advisory_scan_v1 with zero divergence

- Build host ARM64 NEON DSO and run differential parity verification
   - Expected: mk_rc equals `0`
   - Expected: src equals `0`
   - Expected: h.available is true
   - Expected: h.provider_id equals `LEX_SIMD_PROVIDER_NEON`
   - Expected: h.provider_name equals `neon`
   - Expected: payload.len() >= 64 is true
   - Expected: verif.provider_available is true
   - Expected: verif.provider_name equals `neon`
   - Expected: verif.total_divergence_bits equals `0u64`
   - Expected: verif.all_agreed is true
   - Expected: verif.block_count equals `3`
   - Expected: verif.blocks[0].advisory.outcome equals `LexicalAdvisoryOutcomeV1.AdvisoryAgreed`
   - Expected: verif.blocks[0].advisory.receipt.masks equals `scalar_b0`
   - Expected: idx.blocks.len() equals `3`
   - Expected: idx.positions.len() > 0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 51 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build host ARM64 NEON DSO and run differential parity verification")
val clang = find_bin("/home/yoon/dev/llvm/install/bin/clang", "clang")
val pid = getpid()
val work = "/tmp/w8_lex_neon_int_{pid}"
val (_mk_o, _mk_e, mk_rc) = process_run("mkdir", ["-p", work])
expect(mk_rc).to_equal(0)

val dso_path = "{work}/libspl_lexical_simd.so"
val (_so, _se, src) = process_run(clang, [
    "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-fPIC", "-shared",
    LEX_DISP_C, "-o", dso_path
])
expect(src).to_equal(0)

val h = lexical_simd_provider_open_v1(dso_path)
expect(h.available).to_equal(true)
expect(h.provider_id).to_equal(LEX_SIMD_PROVIDER_NEON)
expect(h.provider_name).to_equal("neon")

val payload = (
    "fn demo(xs: [i64]) -> {{text}}:\r\n" +
    "    # 'quote' \"dq\" /* * / */\n" +
    "    \"esc:\\\"\\\\\" + (xs[0]:1)\n"
).bytes()
expect(payload.len() >= 64).to_equal(true)

val verif = lexical_simd_scan_and_verify_span_v1(
    h, payload, lexical_block_initial_state_v1(), 11u64).unwrap()
expect(verif.provider_available).to_equal(true)
expect(verif.provider_name).to_equal("neon")
expect(verif.total_divergence_bits).to_equal(0u64)
expect(verif.all_agreed).to_equal(true)
expect(verif.block_count).to_equal(3)

# Verify first 32-byte block explicitly against scalar oracle.
var b0: [u8] = []
var i = 0
while i < 32:
    b0.push(payload[i])
    i = i + 1
val scalar_b0 = lexical_candidate_masks_scalar_v1(b0).unwrap()
expect(verif.blocks[0].advisory.outcome).to_equal(LexicalAdvisoryOutcomeV1.AdvisoryAgreed)
expect(verif.blocks[0].advisory.receipt.masks).to_equal(scalar_b0)

val idx = build_structural_index_simd_with_provider(
    h, make_parity_dialect(), make_parity_snapshot(payload)).unwrap()
expect(idx.blocks.len()).to_equal(3)
expect(idx.positions.len() > 0).to_equal(true)

lexical_simd_provider_close_v1(h)
val (_rmo, _rme, _rmrc) = process_run("rm", ["-rf", work])
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `N/A (REQ-PERF-W8-LEX-SIMD)`
- **Plan:** `[gpu_frontend_and_portable_simd_plan_2026-12-07.md](doc/05_design/compiler/frontend/gpu_frontend_and_portable_simd_plan_2026-12-07.md)`
- **Design:** `[gpu_frontend_offload_switch_design.md](doc/05_design/compiler/frontend/gpu_frontend_offload_switch_design.md)`


</details>
