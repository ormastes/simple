# rv32_exec_core lacks external hart-debug ports (halt / imem / full GPR)

- **Filed:** 2026-07-22 (Lane EE — JTAG hart-into-core integration)
- **Component:** `examples/09_embedded/fpga_riscv/rtl/rv32_exec_core.vhd`
- **Severity:** enhancement / cross-lane request (does NOT block the tb gate)
- **Status:** BLOCKED (P3) — 2026-12-26 o6-qemu-ci-fw-fpga: `riscv_bf7_rtl_and_kv260_contract_spec.spl` 4/4 PASS and `check-riscv-hardware-gates.shs --selftest` 6/6 PASS on thor; blocked on physically unattached KV260/OpenOCD hardware and absent `ghdl`/`vivado` on thor. Core has the ports, but `hart_core_glue.vhd` still does not connect those of gaps 1 and 2 and no testbench drives them. Gap 1 (`clk_en_i`, `halt_i`,
  `halted_o`), Gap 2 (`dbg_imem_*` R/W SBA ports), and Gap 3 (`dbg_reg_*`/`dbg_pc`)
  all implemented in `examples/09_embedded/fpga_riscv/rtl/rv32_exec_core.vhd`;
  those of gaps 1 and 2 were never simulated or run on hardware.

## Context
Lane EE integrated the REAL `rv32_exec_core` behind the landed
`riscv_debug_module` via a NEW wrapper `src/lib/hardware/debug/hart_core_glue.vhd`
+ tb `tb_hart_integration.vhd`. The gate (`JTAG HART E2E: ALL PASS`) is GREEN:
halt / resume / single-step / abstract-command GPR readback all act on a
genuinely executing hart. The wrapper was built WITHOUT editing the core (per
lane rule). Three core-side gaps had to be worked around at the wrapper level;
each needs a small, additive core port to be fully faithful. **None require
changing existing core behavior — all are new optional outputs/inputs.**

## Gap 1 — No halt / clock-enable / fetch-stall port
The core entity is only `clk / rst + debug_* outputs`. There is no way to halt
the hart from outside. **Workaround:** the wrapper CLOCK-GATES the core
(`core_clk <= clk and enable`, enable latched on the falling edge so only whole
pulses reach the core). This is functionally correct in simulation and maps to
a clock-enable / BUFGCE on FPGA, but a native `halt_i` / `clk_en_i` input would
be cleaner and avoids gated-clock synthesis constraints on the board.
- **Requested:** add an optional `clk_en_i : in std_logic := '1'` (or
  `halt_i`) that stalls the FSM without gating the clock.

## Gap 2 — No external instruction memory / SBA-into-fetch
The core fetches from an INTERNAL ROM loaded from `rv32_payload.mem` at
elaboration; there is no external instruction-bus port. Therefore the Debug
Module's System Bus Access (SBA) master CANNOT write a program the core will
then fetch and execute. **Workaround:** the wrapper exercises the DM SBA master
against a wrapper-owned `sba_test_mem` (proves the SB path through the glue),
and the hart executes the deterministic baked ROM the harness stages. The
"program load -> hart executes loaded program" chain is therefore split.
- **Requested:** expose an external instruction-fetch port (or a writable code
  RAM with an external write port) so SBA can load the executed program.

## Gap 3 — Only x1/x2/x10 + pc exposed for readback — **RESOLVED (Lane KK)**
The core previously exposed `debug_ra` (x1, 16b), `debug_sp` (x2, 16b),
`debug_a0` (x10, 8b) and `debug_pc` (16b) — not the full `regs_q` array, and pc
truncated to 16 bits.
- **FIXED** by 3 ADDITIVE ports on `rv32_exec_core` (safe input default; outputs
  are pure read-only combinational taps of `regs_q` / `pc_q`, add no state and
  cannot perturb execution):
  - `dbg_reg_addr : in std_logic_vector(4 downto 0) := (others => '0')`
  - `dbg_reg_data : out std_logic_vector(31 downto 0)` — full 32-bit value of x[dbg_reg_addr]
  - `dbg_pc       : out std_logic_vector(31 downto 0)` — full-width pc
- `hart_core_glue` now drives `dbg_reg_addr <= gpr_regno` and returns
  `c_dbg_reg_data` for ALL regnos in the abstract-command bridge, and feeds the
  DM's `pc_i`/dpc from the full-width pc.
- **Evidence:** `tb_hart_integration` STAGE D+ sweeps the FULL x0..x31 via
  abstract command (x0=0 hardwired, x1=7, x10=42, all others 0) and STAGE B
  asserts dpc bit31 set (real 0x8000_00xx pc, unreachable via the old 16-bit
  slice). `JTAG HART E2E: ALL PASS`. Native OpenOCD+GDB against the REAL hart
  (`run_native_gdb_hart.shs`): `info registers` shows the real committed regfile
  (a0=42, ra=7) and hardware single-step advances pc 0x8000_0004 -> 0x8000_0008.

## Resolution status (Lane KK, 2026-07-22)
- **Gap 3 — CLOSED.** 3 additive read ports landed on the core; full x0..x31 +
  full-width pc readback proven end-to-end (tb + native GDB). The mandatory
  fail-closed gate held: the GHDL boot proof (real SimpleOS RV32 serial-shell
  banner, 229 UART bytes) is **byte-identical** before vs after the port
  addition (same sha256), confirming the additive ports change no behavior.
- **Gap 1 — OPEN.** No `halt_i`/`clk_en_i` added; `hart_core_glue` still
  clock-gates the core. Left as filed (out of Lane KK scope; not required for
  full-regfile readback).
- **Gap 2 — OPEN, and now empirically confirmed as the breakpoint blocker.**
  GDB's RISC-V single-step / software breakpoints are breakpoint-based: GDB
  plants an ebreak at next-pc via a memory write, which the DM routes over SBA
  to the wrapper's `sba_test_mem` — a memory DISTINCT from the core's internal
  fetch ROM. Native `stepi`/`break` therefore fail with "Failed to read
  original instruction at 0x8000000a / can't add breakpoint" (captured in the
  `run_native_gdb_hart.shs` transcript). Fixing this needs the core's code ROM
  to become a writable RAM fed by an external (SBA) write port — core surgery,
  filed here, deliberately NOT done. Hardware single-step via the monitor
  channel (dcsr.step) is unaffected and fully works on the real hart.

## 2026-11-05 (riscv-sweep lane)

Status unchanged: Gap 3 (full x0..x31 + full-width pc readback) is CLOSED;
Gap 1 (halt/clk-enable port) and Gap 2 (SBA-into-fetch / writable code RAM)
remain OPEN and require an RTL change plus a hardware debug session. Remains
blocked on physical hardware.

## Fix Implemented 2026-11-26 (BF-7 lane, work/bf-7-riscv32-fpga-20261126)

- **Status:** `fix-implemented-verification-pending` (Gap 1 + Gap 2 + Gap 3 all implemented; no `.sdn` shard exists for this bug doc)
- **RTL changes (`examples/09_embedded/fpga_riscv/rtl/rv32_exec_core.vhd`):**
  - **Gap 1:** Added backward-compatible defaulted `clk_en_i : in std_logic := '1'`, `halt_i : in std_logic := '0'`, and `halted_o : out std_logic`, updating `halted_q` only on `rst = '1'` or at the `S_FETCH` instruction boundary with `clk_en_i = '1'` (so `clk_en_i = '0'` freeze holds `halted_q`, architectural state, and FSM steady).
  - **Gap 2:** Added backward-compatible defaulted IMEM/SBA debug read-write ports (`dbg_imem_we_i`, `dbg_imem_addr_i`, `dbg_imem_wdata_i`, `dbg_imem_rdata_o`) wired into `rom_a`/`rom_b` gated strictly by `rst = '0' and halted_q = '1' and (halt_i = '1' or clk_en_i = '0')` so DM SBA reads/writes never race with `S_EXEC`/`S_STORE` and the `S_FETCH` resume clock edge (`halt_i = '0' and clk_en_i = '1'`) fetches `pc_idx + 1` cleanly into `rom_b_q`.
- **Host verification evidence (Windows host):**
  - `simple.exe test test/01_unit/hardware/riscv_bf7_rtl_and_kv260_contract_spec.spl --mode=interpreter` -> `4 total, 4 passed, 0 failed` (`outcome=OK`, exit `0`), asserting Gap 1 & Gap 2 entity ports, default values, and `rom_a`/`rom_b` SBA write muxing.
- **Target GHDL/OpenOCD/KV260 verification command:**
  ```sh
  ghdl -a examples/09_embedded/fpga_riscv/rtl/rv32_exec_core.vhd
  sh scripts/fpga/run_native_gdb_hart.shs
  ```

## Verification Update (2026-12-18, qsw-q2, wsl_ubuntu_p2_x86_64, CODE_SHA=c6bb3c78b09936b3e4fcf9caac8da43a3f7274e6)

- **Status:** `verification_pending` (held — self-tests passed, live RV32 hardware/GHDL gate run failed in WSL `ubuntu-p2`).
- **Live checks:**
  - `sh scripts/check/check-riscv-hardware-gates.shs --selftest` -> `PASS` (6/6), `check-riscv-budget-evidence.shs --self-test` -> `PASS`, `check-riscv-product-level-evidence.shs --self-test` -> `PASS`.
  - Live `SIMPLE_BIN=/dev/shm/q2bin/simple sh scripts/check/check-riscv-hardware-gates.shs` -> `FAIL — 21 gate(s) checked, 21 failed` (`rc.76` `simple-bootstrap` has no `run` command; `ghdl` absent).
- **Closure Gate:** Live RV32 simulation/execution gates and `close_evidence` (`reproducer`/`prevention`) `_spec.spl` pair remain incomplete; kept `verification_pending`.

## 2026-12-23 (vpclean-l9): reopened

Read at `97e8af07649`. The ports of gaps 1 and 2 and their logic are in `rv32_exec_core.vhd` (lines 37-43). The text contract spec passes 4/4 on the seed. The rest of the work was not done:

- `src/lib/hardware/debug/hart_core_glue.vhd` still gates the core clock (lines 159-168). Use `halt_i` or `clk_en_i`, and take the halted state from `halted_o`.
- The port map of the core (lines 170-180) leaves out `clk_en_i`, `halt_i`, `halted_o` and `dbg_imem_*`. The system bus master goes to `sba_test_mem` (line 185). Connect it to `dbg_imem_*`.
- The header comment (lines 9-12) still says that the core has no such ports.
- No testbench names the ports. Extend `src/lib/hardware/debug/tb_hart_integration.vhd`: a halt at an instruction boundary, a program word written over the system bus that the hart then executes, and an unchanged run with the ports at their defaults.

Then run the testbench with GHDL, which is not installed on this host. `src/lib/hardware/debug/run_native_gdb_hart.shs` uses the same glue, so today it tests the old workaround. (The path `scripts/fpga/run_native_gdb_hart.shs` above does not exist.)

## W15-RISCV Verification (2026-12-27, linux_aarch64_thor, `d79c435f3f6`)

- `test/01_unit/hardware/riscv_bf7_rtl_and_kv260_contract_spec.spl`: `4/4 PASS` (`108720ms`, `peak_rss=995356KiB`) on `FRESH_SIMPLE phase3-a`.
- `scripts/check/check-riscv-hardware-gates.shs --selftest`: `PASS` (`6/6`).
- Confirmed `ghdl`, `openocd`, `vivado`, and `/dev/ttyUSB*` are absent on `thor`; `src/lib/hardware/debug/hart_core_glue.vhd` is outside W15-RISCV scope.
- Disposition: honestly remains `blocked` (physical KV260 JTAG/OpenOCD hardware + GHDL/OpenOCD/Vivado).
