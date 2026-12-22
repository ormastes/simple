# Nine LLVM and MIR lowering specs have failures that a load error had hidden

**Status:** OPEN (P2)
**Date:** 2026-12-22

28 specs ran no example on the seed, because two classes were named `BlockId`
(`llvm_external_declare_prototype_spec_blockid_ambiguous_2026-12-22`). With that fixed, these nine fail:

| Spec (`test/01_unit/compiler/`) | Failing | First failure |
|---|---|---|
| `backend/llvm_direct_extern_abi_spec.spl` | 1 of 15 | an ordinary function treated as an extern declaration |
| `backend/llvm_mutable_global_static_spec.spl` | 1 of 4 | literal types of unannotated module globals |
| `backend/llvm_struct_receiver_guard_spec.spl` | 3 of 3 | `MirStatic` has no field `is_rt_struct_alloc_registered` |
| `backend/naked_no_prologue_spec.spl` | 1 of 11 | `@naked` body with `E-NAKED-BODY` in the output |
| `codegen/value_feature_llvm_shapes_spec.spl` | 1 of 8 | closures capturing by value and by mutation |
| `mir/array_slice_native_lowering_spec.spl` | 1 of 10 | slice bounds: whole array instead of `[20, 30]` |
| `mir/collection_literal_membership_spec.spl` | 4 of 13 | membership rewrite applied where it should not be |
| `mir/scalar_compound_reassign_not_array_merge_spec.spl` | 1 of 3 | `i64` compound assignment routed to the array merge |
| `mir/string_temp_drop_spec.spl` | 1 of 12 | interpolation conversions of a value that may be text |

Not yet known for any of them: whether the expectation is stale or the compiler is wrong. The slice and
compound assignment failures could mean wrong results, so check those first.
