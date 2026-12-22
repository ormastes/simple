# llvm_external_declare_prototype_spec runs no example: `BlockId` is ambiguous

**Status:** VERIFICATION PENDING (P3): fixed in source; the spec runs and passes on the seed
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
Nine of those specs that now start have failing examples: see `llvm_backend_specs_hidden_failures_2026-12-22`.
