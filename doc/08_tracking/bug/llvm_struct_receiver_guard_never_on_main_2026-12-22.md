# `llvm_struct_receiver_guard_spec` tests a guard that main never had

**Status:** OPEN (P3), needs a decision
**Date:** 2026-12-22

All 3 examples of `test/01_unit/compiler/backend/llvm_struct_receiver_guard_spec.spl` fail. They expect the
self-hosted LLVM backend to allocate structs with `rt_struct_alloc` and to call `rt_struct_receiver_valid` before
each struct field access. It does neither: it uses `rt_alloc` and reads the field.

History, from a ref that keeps the commits before the 2026-12-18 squash:

- `e274cd33719` (2026-08-27, a merge of 557 worktree branches) brought in part of the guard: seven files under
  `src/compiler` name the two functions. Its parent on main has none.
- `e9da588ee61` (same day) restored 1070 files that the merge had made unparseable. The LLVM backend lost every
  mention of the guard there.
- The spec stayed. It could not run until the `BlockId` fix of 2026-12-22, so nobody saw it fail.

No program is known to give a wrong result because of this. The guard would only catch a bad receiver that some
other compiler bug produced.

Decide one of:

1. Drop the contract: delete the spec, `scripts/check/check-bootstrap-stage2-llvm-struct-receiver.shs` (it
   requires the same call in the IR, so it cannot pass) and `test/04_smoke/bootstrap_llvm_struct_receiver_guard.spl`.
   Recommended. The seed keeps its own guard off, because it costs a locked hash lookup on each field access
   (`seed_field_receiver_guard_neutralized_and_predicate_unlinkable_2026-10-24.md`).
2. Build the guard. Every struct producer has to use `rt_struct_alloc` first, or valid accesses will trap.

The spec is left red. Three VHDL specs also build a `MirStatic` with the missing field
`is_rt_struct_alloc_registered`: `vhdl_clocked_global_state_contract_spec`, `vhdl_design_catalog_spec` and
`vhdl_hardware_call_lowering_contract_spec`. They also fail (1 of 10, 20 of 24 and 5 of 9 pass), partly for other reasons that nobody has looked at.
