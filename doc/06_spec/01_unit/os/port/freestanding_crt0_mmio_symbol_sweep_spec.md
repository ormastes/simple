# Freestanding crt0 `rt_mmio_write8` Cross-Arch Symbol Sweep

**Source Spec:** [freestanding_crt0_mmio_symbol_sweep_spec.spl](../../../../../test/01_unit/os/port/freestanding_crt0_mmio_symbol_sweep_spec.spl)  
**Requirements:** `REQ-QMP-003`, `NFR-QMP-005`  
**Status:** Complete (`0 stubs`)

## Overview

Prevention sweep assembling all six freestanding startup files (`x86_64`,
`i686`, `aarch64`, `arm32`, `riscv64`, `riscv32`) with Clang and verifying that
`bm_putc` and `rt_mmio_write8` are exported as text symbols and dispatch
`addr == 0` console writes cleanly without null pointer dereference.

## Scenarios

1. **All-Arch Assembly & Symbol Verification:** Compiles all 6 `crt0_*.S` files and asserts `llvm-nm` reports both `T bm_putc` and `T rt_mmio_write8` on every architecture.
2. **Null-Address Console Guard:** Verifies each architecture's `rt_mmio_write8` checks `addr == 0` (including two-word 64-bit `i64` decoding on 32-bit targets) before dereferencing MMIO addresses.
