# QEMU, SimpleOS, RISC-V, BSD & Multi-Platform Campaign Inventory

**Source Spec:** [qemu_simpleos_multiplatform_inventory_spec.spl](../../../../test/03_system/os/qemu/qemu_simpleos_multiplatform_inventory_spec.spl)  
**Requirements:** `REQ-QMP-001`, `NFR-QMP-005`  
**Status:** Complete (`0 stubs`)

## Overview

Verifies that all Wave `QMP-W0` saved plan, Carbon review/replan, SPipe local
and domain research, feature and non-functional requirements, architecture,
detail/TUI design, system test plan, agent task breakdown, and machine-readable
96-record SDN inventory files exist and account for every cohort record.

## Scenarios

1. **Wave `QMP-W0` Artifact Presence:** Confirms all 12 planning, Carbon replan, SPipe research/design, and SDN inventory artifacts exist on disk.
2. **96-Record Partition Ledger:** Parses `records |...|` in `qemu_simpleos_riscv_bsd_multiplatform_inventory_2026-12-15.sdn` and asserts `40` bugs + `56` TODOs (`53` target + `43` prerequisite = `96`).
3. **Carbon Finding Coverage:** Confirms `QMP-C1` through `QMP-C12`, waves `QMP-W0`..`QMP-W4`, and representative target/prerequisite IDs in the Carbon replan and SDN inventory.
