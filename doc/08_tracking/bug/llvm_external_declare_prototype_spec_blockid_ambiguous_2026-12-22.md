# llvm_external_declare_prototype_spec runs no example: `BlockId` is ambiguous

**Status:** CLOSED (P3): fixed in PR `#19647` (`dfbc125a68b`) and verified on `linux_aarch64`
**Date:** 2026-12-22

`test/01_unit/compiler/backend/llvm_external_declare_prototype_spec.spl` stops before its first example (`executed=0`):

```
error: semantic: ambiguous type `BlockId`: defined in src/compiler/50.mir/mir_instruction_support.spl, src/compiler/70.backend/backend/mir_test_builder_full.spl and none of them is imported by <entry>
```

So the prototype rule for automatic `declare` lines has no running test here.

`use compiler.backend.{MirToLlvm}` loads the whole backend package, which includes the test builder and its own `class BlockId`. Other specs were repaired by importing `compiler.backend.mir_to_llvm.{MirToLlvm}` instead (see `rc_graph_tagged_text_extern_abi_2026_11_15.md` and `stage3_numeric_interpolation_slot_corruption_2026-08-13.md`). That change has not been tried here.

Measured on the Rust seed (`ff153e6b44e2`, aarch64 Linux). It failed the same way on `d9e47f21f28`, before the work on `selfhosted_llvm_int_pow_undeclared_simple_pow_2026-12-22`.

## Fix

The same clash stopped at least 28 other LLVM and MIR specs. The class in `mir_test_builder_full.spl` is now `MirTestBlockId`.
## Closure (2026-12-22, wave3-lane11)

- Pure-Simple fix landed in PR `#19647` (`dfbc125a68b`, `compiler_codegen` `2.0.0`): renamed `BlockId` -> `MirTestBlockId` in `src/compiler/70.backend/backend/mir_test_builder_full.spl` and re-exports.
- Verified on `linux_aarch64`: `test/01_unit/compiler/backend/llvm_external_declare_prototype_spec.spl` 3/3 PASS, `test/01_unit/compiler/backend/mir_builder_intensive_spec.spl` 4/4 PASS, `test/01_unit/compiler/backend/mir_instruction_complete_spec.spl` 4/4 PASS.
- Evidence: `doc/08_tracking/evidence/vp_close_wave3_lane11_2026-12-22.md`.
