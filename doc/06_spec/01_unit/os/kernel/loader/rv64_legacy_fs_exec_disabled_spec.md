# RV64 Legacy FS-Exec Policy Symbol Reproducer

**Source Spec:** [rv64_legacy_fs_exec_disabled_spec.spl](../../../../../../test/01_unit/os/kernel/loader/rv64_legacy_fs_exec_disabled_spec.spl)  
**Requirements:** `REQ-QMP-004`  
**Status:** Complete (`0 stubs`)

## Overview

Reproduces and verifies the restoration of `rv64_legacy_fs_exec_disabled_v1()`
in `riscv64_authenticated_media_policy.spl`, its `RV64_LEGACY_FSEXEC_DISABLED`
boot receipt in `examples/09_embedded/simple_os/arch/riscv64/smoke_entry.spl`,
and a `PASS` exit from `scripts/check/check-rv64-inline-asm-operand-transport.shs`.
