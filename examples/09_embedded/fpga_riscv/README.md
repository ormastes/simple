<p align="center"><img src="https://raw.githubusercontent.com/ormastes/simple/release/1.0.0/assets/brand/simple-iceman.svg" width="72" alt="Simple"></p>

# simple-riscv

> In-tree copy of [ormastes/simple-riscv](https://github.com/ormastes/simple-riscv); the standalone repository is the source of truth.

VHDL RISC-V cores and SoC wrappers (RV32 and RV64) with simulation testbenches, bare-metal payloads and generated smoke programs, used for SimpleOS FPGA and simulation bring-up.

Part of the Simple ecosystem: [simple](https://github.com/ormastes/simple) (language and compiler) and [simply](https://github.com/ormastes/simply).

This directory is a subset of the standalone repository. The handwritten RV32I single-cycle core, its `STATUS.md`, the Vivado scripts and the `test/run_*.shs` runners described in the upstream README are not present here; see the standalone repository for those.

## Layout

| Path | Contents |
|------|----------|
| `rtl/` | RV32/RV64 execution cores (`rv32_exec_core*.vhd`, `rv64_exec_core*.vhd`), AXI4 memory adapters, BRAM and K26 DDR SoC tops (`soc_top_rv32*.vhd`, `soc_top_rv64*.vhd`), NVMe AXI glue, and `tb_*.vhd` testbenches (SimpleOS boot, NVMe firmware smoke, soak, DDR boot) |
| `payload/` | Bare-metal payloads (`checksum_rv32.s`, `soak_rv32.s`, `soak_rv64.s`) and the payload testbench `tb_rv32_payload.vhd` |
| `sw/` | Generated assembly smoke programs (`generated_rv32_smoke.s`, `generated_rv64_linux_handoff_smoke.s`) |

## Requirements

- `ghdl` for simulation
- RISC-V binutils (`riscv64-linux-gnu-as`, `-ld`, `-objcopy`) to assemble the payloads
- Vivado, only for FPGA synthesis flows (not included here)

## License

No license file is present in this directory; it is distributed with the [Simple](https://github.com/ormastes/simple) project.
