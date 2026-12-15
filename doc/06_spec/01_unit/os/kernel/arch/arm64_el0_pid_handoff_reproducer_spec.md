# ARM64 EL0 PID-Keyed Handoff Reproducer

**Source Spec:** [arm64_el0_pid_handoff_reproducer_spec.spl](../../../../../../test/01_unit/os/kernel/arch/arm64_el0_pid_handoff_reproducer_spec.spl)  
**Requirements:** `REQ-QMP-002`  
**Status:** Complete (`0 stubs`)

## Overview

Verifies removal of the `# ponytail:` deferral comment in
`src/os/kernel/arch/arm64/user_entry.spl`, addition of PID-keyed EL0 handoff
routines with active nesting depth tracking, the 128-byte stack-nested EL1
resume frame in `crt0.S`, and the 64-slot PID handoff table and `128+272`
return-stack page mapping in `baremetal_stubs.c`.

## Scenarios

1. **PID-Keyed Bridge APIs:** Confirms `# ponytail:` is absent and PID-keyed functions + nesting depth exist in `user_entry.spl`.
2. **Nested Frame & SVC-0 Unwind:** Confirms `arm64_enter_user_virtual`, `arm64_user_exit_resume`, 128-byte stack frames, and `.Llower_el_user_exit` unwind in `crt0.S`.
3. **Runtime Slot Table & Return Markers:** Confirms 64-slot PID handoff table, `128+272` stack mapping, `[arm64-user] kernel-resumed exit=37` in `fs_exec_entry.spl`, and live `clang`/`llvm-nm` export of `arm64_user_exit_resume`.
