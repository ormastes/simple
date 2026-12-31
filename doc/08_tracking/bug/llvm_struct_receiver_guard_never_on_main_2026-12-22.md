# `llvm_struct_receiver_guard_spec` tested a guard that never worked

**Status:** CLOSED (P3, obsolete): the guard contract was dropped (2026-12-23) and closed 2026-12-31 via `check-bug-close-evidence.shs` obsolete disposition support.
**Date:** 2026-12-22

All 3 examples of `llvm_struct_receiver_guard_spec` failed. They expected the self-hosted LLVM backend to allocate
structs with `rt_struct_alloc` and to call `rt_struct_receiver_valid` before each struct field access. It uses
`rt_alloc` and reads the field.

The guard was on main for less than a day. (An earlier version of this record said it never was. The file name
keeps that wording because it is the row id.)

- `e274cd33719` (2026-08-27, a merge of 557 worktree branches) brought it in. That merge left 1272 `.spl`
  files that did not parse. Nothing shows that the guard ever ran.
- `e9da588ee61` (same day) repaired most of those files. The LLVM backend lost every mention of the guard there.
- The spec stayed. It could not run until the `BlockId` fix of 2026-12-22, so nobody saw it fail.

## Why it is dropped

- No program is known to give a wrong result without it. It would only catch a bad receiver that another
  compiler bug produced.
- Its twin in the Rust seed rejects every struct, and is off
  (`seed_field_receiver_guard_neutralized_and_predicate_unlinkable_2026-10-24.md`).
- It costs a locked hash lookup on each field access.
- The gate script required the guard call in the LLVM IR, so it could not pass. The bootstrap scripts do not
  call it.

## Removed

- `test/01_unit/compiler/backend/llvm_struct_receiver_guard_spec.spl`
- `scripts/check/check-bootstrap-stage2-llvm-struct-receiver.shs`, with its opt-out and baseline lines
- `test/04_smoke/bootstrap_llvm_struct_receiver_guard.spl`
- `test/01_unit/scripts/bootstrap_stage2_llvm_receiver_admission_contract_test.shs`, which failed because
  `bootstrap-from-scratch.sh` does not run that gate
- `bootstrap_stage3_verify_llvm_receiver_evidence`, which nothing else called
- the `receiver_objects` cases in `test/fixtures/check/bootstrap_receipt_inventories.shs` (10 checks, now 6)

The runtime functions and the Cranelift receiver probe stay. The three VHDL specs that set the missing `MirStatic`
field are corrected with `vhdl_backend_specs_eight_failures_after_mirstatic_field_2026-12-22`.

Check: 68 bootstrap contract tests and guard checks give the same exit codes before and after the removal
(34 pass, 34 fail for other reasons).
