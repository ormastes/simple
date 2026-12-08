# Tracker index — `interpreter_same_name_class_method_dispatch_collision_2026_11_26`

- Status: FIXED (2026-12-08 ARM64 Linux verified; owner-identity fix landed in `0f204311f51`, residuals split to dedicated shards)
- Priority: P2
- Canonical record: [doc/08_tracking/bug/db/interpreter_same_name_class_method_dispatch_collision_2026_11_26.sdn](db/interpreter_same_name_class_method_dispatch_collision_2026_11_26.sdn) (row `7` at release `19ec48dba9b802e8ced802065f6e28b292b7cc94`, exact ID `interpreter_same_name_class_method_dispatch_collision_2026_11_26`).
- Source: [src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs](../../../src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs); tracker supplies no source line.
- Existing cited test: [test/01_unit/compiler/codegen/cuda_backend_intensive_contract_spec.spl](../../../test/01_unit/compiler/codegen/cuda_backend_intensive_contract_spec.spl).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row.

## Verification 2026-12-08 (ARM64 Linux, goal-a2-v4)

- Verified via `bin/local/simple` (built post-`0f204311f51` on ARM64 Linux):
  - Reproducer: `test/01_unit/compiler/interpreter/same_name_class_owner_identity_spec.spl`: `5/5` PASS (`RC=0`, interpreter + JIT lanes)
  - Prevention: `test/01_unit/compiler/interpreter/same_name_class_body_identity_spec.spl`: `7/7` PASS (`RC=0`, interpreter + JIT lanes)
  - Sibling: `test/01_unit/compiler/interpreter/same_name_class_mixed_lane_spec.spl`: `1/1` PASS (`RC=0`)
  - `test/01_unit/compiler/codegen/cuda_backend_intensive_contract_spec.spl`: `36/38` (all 3 tracked same-name-class layout examples pass; 2 unrelated pre-existing CUDA backend failures)
