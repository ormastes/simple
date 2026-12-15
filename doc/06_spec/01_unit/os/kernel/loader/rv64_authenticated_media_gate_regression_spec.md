# RV64 Authenticated Media Gate Regression Specification

**Source Spec:** [rv64_authenticated_media_gate_regression_spec.spl](../../../../../../test/01_unit/os/kernel/loader/rv64_authenticated_media_gate_regression_spec.spl)  
**Requirements:** `REQ-QMP-004`, `NFR-QMP-005`  
**Status:** Complete (`0 stubs`)

## Overview

Prevents transplant regressions on the RV64 authenticated-media execution
policy by testing `rv64_legacy_fs_exec_disabled_v1()` and pin verification
helpers directly alongside `scripts/check/check-rv64-inline-asm-operand-transport.shs`
and `examples/09_embedded/simple_os/arch/riscv64/smoke_entry.spl`.

## Scenarios

1. **Policy & Pin Verification:** Exercises `rv64_legacy_fs_exec_disabled_v1()`, valid pin match, mismatched key-ID rejection, and canonical mount/file IDs.
2. **Gate & Smoke Entry Parity:** Executes `check-rv64-inline-asm-operand-transport.shs` (`exit_code == 0`, `PASS`) and verifies `smoke_entry.spl` imports `rv64_legacy_fs_exec_disabled_v1()` and logs `RV64_LEGACY_FSEXEC_DISABLED reason=missing-loader-authority-token`.
