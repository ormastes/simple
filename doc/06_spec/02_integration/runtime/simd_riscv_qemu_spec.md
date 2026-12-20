# simd_riscv_qemu_spec

> Builds the freestanding static RISC-V Linux RVV 1.0 parity oracle ELF

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# simd_riscv_qemu_spec

Builds the freestanding static RISC-V Linux RVV 1.0 parity oracle ELF

## At a Glance

| Field | Value |
|-------|-------|
| Category | Runtime |
| Status | Active |
| Source | `test/02_integration/runtime/simd_riscv_qemu_spec.spl` |
| Updated | 2026-12-07 |
| Generator | `simple spipe-docgen` (Simple) |

Builds the freestanding static RISC-V Linux RVV 1.0 parity oracle ELF
(`src/runtime/test/simd_rvv_qemu_freestanding_test.c`) against
`text_level_kernels.c`, `http_rvv.c`, and `bitmap_rvv.c`, then executes it
LIVE under `qemu-riscv64` at both `VLEN=128` (`vlmax_e8=16`) and `VLEN=256`
(`vlmax_e8=32`).

## Scenarios

### W7-RVV freestanding RISC-V QEMU live parity

#### multi-VLEN execution under qemu-riscv64

#### passes full text/HTTP/bitmap scalar-oracle parity at VLEN=128 and VLEN=256

- Build freestanding static rv64gcv ELF and run under qemu-riscv64 at VLEN=128 and VLEN=256
   - Expected: file_exists(QEMU_BIN) is true
   - Expected: mk_rc equals `0`
   - Expected: build_rc equals `0`
   - Expected: rc128 equals `0`
   - Expected: rc256 equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-W7-RVV
step("Build freestanding static rv64gcv ELF and run under qemu-riscv64 at VLEN=128 and VLEN=256")
expect(file_exists(QEMU_BIN)).to_equal(true)
val pid = getpid()
val dir = "/tmp/simd_rvv_qemu_spec_{pid}"
val elf = "{dir}/rvv_oracle.elf"
val (_mk_o, _mk_e, mk_rc) = process_run("mkdir", ["-p", dir])
expect(mk_rc).to_equal(0)

val build_rc = build_freestanding_elf(dir, elf)
expect(build_rc).to_equal(0)

val (out128, err128, rc128) = process_run(QEMU_BIN, ["-cpu", "rv64,v=true,vlen=128", elf])
val (out256, err256, rc256) = process_run(QEMU_BIN, ["-cpu", "rv64,v=true,vlen=256", elf])
val (_rm_o, _rm_e, _rm_rc) = process_run("rm", ["-rf", dir])

expect(rc128).to_equal(0)
expect(out128 + err128).to_contain("PASS")
expect(out128 + err128).to_contain("vlmax_e8=16")
expect(out128 + err128).to_contain("rvv_oracle_checks=")

expect(rc256).to_equal(0)
expect(out256 + err256).to_contain("PASS")
expect(out256 + err256).to_contain("vlmax_e8=32")
expect(out256 + err256).to_contain("rvv_oracle_checks=")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
