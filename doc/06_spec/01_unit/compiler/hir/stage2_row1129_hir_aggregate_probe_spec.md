# Stage-2 Row 1129 Target Frontend Probe (`TODO 1129`)

**Source Spec:** [stage2_row1129_hir_aggregate_probe_spec.spl](../../../../../../test/01_unit/compiler/hir/stage2_row1129_hir_aggregate_probe_spec.spl)
**Covers:** `src/compiler/70.backend/backend/sdn.spl`, `src/lib/nogc_async_mut/container/providers/linux/primary_attach_v1.spl`, `src/compiler/80.driver/driver_public_compile_backends.spl`
**Tracks:** `TODO 1129`

## Overview

Verifies that all three modules named in `TODO 1129` (`sdn.spl`, `primary_attach_v1.spl`, `driver_public_compile_backends.spl`) parse cleanly with `0` frontend errors on the current `release/1.0.0` tree; full cross-module Stage-2 HIR/MIR closure lowering remains subject to Stage-2 matrix qualification.

## Scenarios

1. **`sdn.spl` Frontend Parse:** Confirms `0` parser errors and struct/impl declarations extracted.
2. **`primary_attach_v1.spl` Frontend Parse:** Confirms `0` parser errors and exported function declarations extracted.
3. **`driver_public_compile_backends.spl` Frontend Parse:** Confirms `0` parser errors and exported function declarations extracted.
