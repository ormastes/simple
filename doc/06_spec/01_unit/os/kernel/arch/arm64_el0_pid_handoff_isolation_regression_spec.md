# ARM64 EL0 PID-Keyed Handoff Isolation Regression Prevention

**Source Spec:** [arm64_el0_pid_handoff_isolation_regression_spec.spl](../../../../../../test/01_unit/os/kernel/arch/arm64_el0_pid_handoff_isolation_regression_spec.spl)  
**Requirements:** `REQ-QMP-002`, `NFR-QMP-005`  
**Status:** Complete (`0 stubs`)

## Overview

Compiles the ARM64 boot assembly and C runtime stubs with Clang targeting
`aarch64-unknown-none-elf`, verifying all PID-keyed handoff and EL1 resume
text symbols via `llvm-nm` while asserting that inline-asm `wfe` shadowing
and immediate QEMU exit inside `rt_arm64_handle_user_svc` do not regress.

## Scenarios

1. **Cross-Compile & Defined Symbol Check:** Assembles `crt0.S` and compiles `baremetal_stubs.c`, confirming `arm64_enter_user_virtual`, `arm64_user_exit_resume`, and all `*_for_pid` runtime symbols are defined `T` symbols.
2. **No Shadowing or Premature Exit:** Verifies no `static void arm64_enter_user_virtual` shadows `crt0.S` and `rt_arm64_handle_user_svc` returns `a0` instead of terminating QEMU.
