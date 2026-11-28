# TRACE32 integration specs need host files under /opt/t32

- status: open
- date: 2026-11-29
- area: test/02_integration/debug/hardware

Two specs cannot pass on a host without a TRACE32 install. The repo cannot ship these files (Lauterbach proprietary), so they are environment-blocked, not code defects. Each now fails with an explicit `precondition:` message naming `/opt/t32` (reported as BLOCKED, not skipped and not a silent assertion failure).

| Spec | Example(s) | Required host files |
|------|-----------|---------------------|
| `t32_native_spec.spl` | requires the Lauterbach startup scripts already present on host | `/opt/t32/stm32wb_startup.cmm`, `/opt/t32/stm32h7_startup.cmm` |
| `t32_semihost_hello_spec.spl` | runner help documents board and build-only options; build-only mode emits the STM smoke ELF | `t32marm64` or `t32marm` in `/opt/t32/bin/pc_linux64` |

Background: `scripts/t32_*.shs` were deleted collaterally by 4cf561567fe and restored in PR #12452; the remaining failures are only the host files above.

Closure: run on a host with TRACE32 under `/opt/t32` (board evidence bar applies), or decide an owner policy for a mock install.
