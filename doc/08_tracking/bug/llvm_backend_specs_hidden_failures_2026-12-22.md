# Nine LLVM and MIR lowering specs have failures that a load error had hidden

**Status:** VERIFICATION PENDING (P2): all 8 remaining specs pass (77/77 on tip seed); `llvm_struct_receiver_guard_spec` dropped and removed; Stage 2 receipt waits for the repair of `selfhosted_parser_refuses_tag_after_spec_name_2026-12-24`: three of the eight have `tag: [...]` before the colon.
**Date:** 2026-12-22

28 specs ran no example on the seed, because two classes were named `BlockId`
(`llvm_external_declare_prototype_spec_blockid_ambiguous_2026-12-22`). With that fixed, nine still failed.
In none of the nine did the self-hosted compiler give a wrong result. One was a real fault in the Rust seed.

| Spec (`test/01_unit/compiler/`) | Before | Now | Cause |
|---|---|---|---|
| `mir/array_slice_native_lowering_spec.spl` | 9/10 | 10/10 | **Seed fault, fixed.** The seed interpreter cast the negative bounds of `values.slice(-3, -1)` to unsigned and returned the whole array. |
| `mir/scalar_compound_reassign_not_array_merge_spec.spl` | 2/3 | 3/3 | Stale. The array merge is not called. `inttoptr` came from the `@simple.dense.*` helpers that `589c99514c7` (2026-12-06) put in every module. |
| `backend/llvm_mutable_global_static_spec.spl` | 3/4 | 4/4 | Stale, same commit: `ptrtoint` in those helpers. |
| `backend/naked_no_prologue_spec.spl` | 10/11 | 11/11 | Stale. `f6da00337a2` (2026-12-03) added `@simple.bounds.guard`, which is `alwaysinline` and ends in `ret void`. |
| `mir/collection_literal_membership_spec.spl` | 9/13 | 13/13 | Wrong fixture: the seed reads `{1: 10}` in a string as a format width. Also `Any` is reported since `4b88aebf00b` (MIR) and `239775fd85c` (HIR, 2026-10-25). |
| `mir/string_temp_drop_spec.spl` | 11/12 | 12/12 | Stale. Since `71dbad18ee2` (2026-12-05) and `7272b6c56cf` (2026-12-07) an interpolated `text?` branches on presence, and the fresh string of either branch is freed after the merge. |
| `backend/llvm_direct_extern_abi_spec.spl` | 14/15 | 15/15 | Stale when written: function names carry their module since `59cba6907ad` (2026-09-22), so the callee is `ordinary.identity`. |
| `codegen/value_feature_llvm_shapes_spec.spl` | 7/8 | 9/9 | Wrong fixture: its inline lambda had an assignment as body, which HIR turns into an error node (`inline_lambda_assignment_body_error_node_2026-12-22`). The capture rule was not the cause. |
| `backend/llvm_struct_receiver_guard_spec.spl` | 0/3 | removed | The guard never worked and is dropped: `llvm_struct_receiver_guard_never_on_main_2026-12-22`. |

The commits are older than the 2026-12-18 squash. `origin/work/release/1.0.0-msvc-phase4-20261207` still has them.

How the expectations changed:

- The three preamble cases now check only the function or globals under test. The plain function case of the naked
  spec is stricter: its `ret void` could no longer fail, because the helper always supplied one.
- The membership spec requires exactly the two `Any` reports and nothing else.
- The temporary string spec accepts a merged string only when every branch made a fresh one that nothing else frees.
- The closure fixture writes a field of a captured object instead. A new example with a block lambda requires the
  parser error `cannot assign to captured variable`; it fails with `SIMPLE_CAPTURE_WRITE_CHECK=off`.

rc.78 (`run`, `compile --backend=cranelift`, `native-build`) gives the right answer for array slices with negative
bounds, the scalar `+=`, int-keyed `contains_key` and repeated `text?` interpolation.

Found on the way: `interp_text_bracket_slice_cuts_bytes_2026-12-22`,
`native_closure_index_write_reaches_captured_array_2026-12-22`,
`seed_interpolation_reads_int_dict_literal_as_format_2026-12-22`,
`inline_lambda_assignment_body_error_node_2026-12-22`.
