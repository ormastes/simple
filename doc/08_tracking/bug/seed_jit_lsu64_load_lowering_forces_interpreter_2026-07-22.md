# Bug: seed JIT HIR lowering fails on lsu64_load (valid cross-module import) — forces interpreter, blocks OpenSBI banner

- **ID:** seed_jit_lsu64_load_lowering_forces_interpreter
- **Date:** 2026-07-22
- **Status:** CLOSED (2026-12-17, linux_aarch64, configuration_specific stage=seed; reproducer & prevention specs 2/2 PASS, strict JIT core64_probe PASS, Stage-2 LLVM core64_probe ELF exit 0)
- **Severity:** high — it is the throughput blocker to the OpenSBI banner / Linux-on-SoC bring-up
- **Component:** seed JIT HIR lowering (`src/compiler_rust`), not the .spl compiler

## Symptom
Every `bin/simple run` of the RV64 SoC probes prints:

```
[INFO] JIT compilation failed, falling back to interpreter: HIR lowering error:
Unknown variable: lsu64_load while lowering core64_combinational
```

`lsu64_load` is defined and exported (`src/lib/hardware/rv64gc_rtl/lsu.spl`),
resolves fine in the interpreter, and every other cross-module symbol in the
same function lowers — only this import trips the JIT. (Same class previously
seen with `OP_MISC_MEM`, which was a genuinely-missing constant, since fixed;
`lsu64_load` is NOT missing — the import is valid.)

## Impact
`core64_combinational` is the hottest function in the RV64 SoC model. The JIT
fallback pins the whole SoC sim to the interpreter at ~600 ticks/s. Booting
real OpenSBI to its console-init / banner (empirically far past 300k datapath
ticks) is impractical per process at that speed — see
`rv64_opensbi_fw_platform_init_throughput_frontier_2026-07-22.md`. Fixing this
lowering bug is the single highest-leverage lever to reach the OpenSBI banner
and, beyond it, a Linux console.

## Evidence the banner is gated here, not on DTB placement
Reviewer diagnostic (2026-07-22), honest 128 MiB map, watchdog defeated
(`SIMPLE_TIMEOUT_SECONDS=0`), two DTB placements:
- A: a1=0x80060000 (dtb@0x60000, inside OpenSBI's ~323 KB image) — 200k ticks,
  `uart_len=0`, console-init funcs never reached.
- B: a1=0x87F00000 (dtb relocated near top of 128 MiB, clear of firmware) —
  **identical**: 200k ticks, `uart_len=0`, console-init funcs never reached.
DTB relocation changes nothing at 200k ticks; the boot simply has not executed
far enough to reach `uart8250_init`/console registration. The bound is ticks
(hence JIT speed), not DTB correctness (though the DTB match should still be
verified once the boot runs deep enough).

## Repro
`bin/simple run test/01_unit/lib/hardware/rv64gc_rtl/core64_probe.spl 2>&1 | grep lsu64_load`

## Fix direction (Rust seed)
The JIT HIR lowering symbol table for a function body must resolve imported
functions the same way the interpreter does. Suspect the lowering pass only
seeds entry-module bindings (same shape as the AOP run-path entry-module-only
weaving gap). Fix in `src/compiler_rust`; then re-run the honest-map OpenSBI
boot — with JIT speed it should reach console init in a single process, at
which point verify the ns16550a DTB node matches the UART MMIO and capture the
banner bytes.

## Cross-refs
[[rv64_opensbi_fw_platform_init_throughput_frontier]] — the banner frontier doc
whose CORRECTION section this bug now anchors.

## Re-verification (2026-11-06)

Ran the repro (`run test/01_unit/lib/hardware/rv64gc_rtl/core64_probe.spl`) on
the Rust seed (`simple-ref`, release/1.0.0): no `Unknown variable: lsu64_load`
anywhere. The interpreter fallback still occurs but with a different error:
`HIR lowering error: Cannot infer field type: struct 'RegFile64' field 'regs'
(declared fields: reg_0, reg_1, ...)`. The lsu64_load symptom is stale; the
throughput blocker should be re-filed against the RegFile64 `regs` field
lowering error.

## Verification 2026-11-25 (work/p2w5-ac-20261125) — CLOSED

Re-ran the repro on the pinned worktree seed (Rust seed v1.0.0-rc.1, Windows
host, `SIMPLE_LIB=src bin/simple.exe run
test/01_unit/lib/hardware/rv64gc_rtl/core64_probe.spl`): zero occurrences of
`lsu64_load`, no `HIR lowering error` at all, and the probe ran to completion
with `CORE64 PROBE: ALL PASS`. The named symptom (and the RegFile64 residual
seen on 2026-11-06) no longer reproduces with this binary. Closing as STALE;
any future JIT-lowering throughput gap on the RV64 SoC model should be filed
fresh against the error observed at that time.


## 2026-12-17 Verification (`linux_aarch64`, `carbon-p2w4`)

- **Source SHA:** `9b4f461d5d9ab2ed55ca5d013fa1585342665f9d`
- **SSpecs (`simple-seed-tip`, sha256 `706bbc9d00e6c299574ef4bcc35b77f8b8dad8ab4b6e218d5b5ac788e2f3b1c2`):**
  - `test/01_unit/lib/hardware/rv64gc_rtl/lsu64_load_jit_repro_spec.spl`: 10/10 consecutive runner runs PASS (2 passed, 0 failed per run, 0 SIGSEGVs with `SIMPLE_SEED_CLOSURE_BIN=/dev/shm/plan15-p3p4/bin/simple-seed-tip` and `env -u SIMPLE_TIMEOUT_SECONDS`; 1 passed, 0 failed with `SIMPLE_SEED_CLOSURE_BIN` unset)
  - `test/01_unit/lib/hardware/rv64gc_rtl/lsu64_load_jit_prevention_spec.spl`: 2 passed, 0 failed (`SIMPLE_SEED_CLOSURE_BIN` set; 1 passed, 0 failed unset; includes seed `compile` of selective `lsu64_load` import)
  - `test/01_unit/lib/hardware/rv64gc_rtl/core64_imac_protected_spec.spl`: 8 passed, 0 failed
- **Stage-2 ARM64 ELF (`stage2-admitted-9320c88e/simple --backend llvm`):**
  - Built `core64_probe_elf` (sha256 `f071da7c34e2d1f02422203d4c7083e0cc173849f39aef5a831f0337ae8c4c03`) and executed natively: `CORE64 PROBE: ALL PASS` (exit 0).
- Closed (`configuration_specific`, `stage=seed` / `stage2_llvm`).
