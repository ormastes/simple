# Four if-val specs that check MIR or source shape are red on release

**Status:** closed (P3)

Run on release 4b64694c258 with the Rust seed, 2026-12-24. The spec files are the same at release aad42e26cbf, where they
were not run.

| Spec (test/01_unit/compiler) | Failed | Case |
|---|---|---|
| 10.frontend/stage2_parser_interpreter_control_if_val_repro_spec.spl | 1 of 3 | does not contain tuple destructuring inside if val/var headers in interpreter_control.spl |
| 50.mir/dict_get_text_if_val_reassignment_prevention_spec.spl | 2 of 4 | clears decoded_text_option_locals when reassigned from an ordinary Option<text>; resets decoded_text_option_locals per function so LocalId reuse does not leak |
| 50.mir/if_val_binder_payload_spec.spl | 1 of 3 | still lowers an annotated bool slot of a text? .? as presence |
| 50.mir/if_val_optional_text_array_spec.spl | 1 of 4 | defers rt_interp_cstr until inside then block and never calls rt_text_eq_any on nil check |

## Root cause & resolution (2026-12-26)

All four failures were outdated source or MIR shape assertions after intentional, verified compiler changes; none was a compiler regression:

1. `stage2_parser_interpreter_control_if_val_repro_spec.spl`: commit `4ce3d2e99c` (`fix(interp): narrow casts and stores in the self-hosted HIR interpreter`) renamed `val (method, owner) = imported_pair` to `val (method_any, owner) = imported_pair` followed by `val method: HirFunction = method_any` while preserving the two-step `if val imported_pair = self.imported_static_method` header (`source_has_tuple_if_or_while_val_v1 == false`). Updated the assertion to check the narrowed binding.
2. `dict_get_text_if_val_reassignment_prevention_spec.spl`: commit `8a360b8fd6` (`fix(mir): preserve tagged text handle when unwrapping text? in option_text_value`) intentionally replaced `rt_interp_cstr` in `option_text_value` with `emit_copy` so unwrapped `text?` preserves its tagged `RuntimeValue` handle. Both cases still call `rt_unwrap_or_self` (proving `decoded_text_option_locals` is cleared on reassignment and reset per function); updated the `rt_interp_cstr` counts to `1` (the earlier `dict.get`) and `0` respectively.
3. `if_val_binder_payload_spec.spl`: explicit `.?` on non-scalar `text?` intentionally lowers its presence test through `exists_check_predicate_v1` -> `rt_is_present` (not `rt_is_some`, which is used for bare `if val` bindings and plain-scalar `.?`). Updated case 2 to assert `rt_is_present >= 1` and `rt_unwrap_or_self == 0`.
4. `if_val_optional_text_array_spec.spl`: per commit `8a360b8fd6`, `decode_present_collection` for `text?` defers `rt_unwrap_or_self` into `if_chain_then` and copies the tagged handle without calling `rt_interp_cstr`. Updated case 1 to assert `rt_unwrap_or_self` is absent from `exists_check_merge` and present in `if_chain_then`, with `rt_interp_cstr` and `rt_text_eq_any` absent.

All 4 specs pass 100% under `--mode=interpreter` (3/3, 4/4, 3/3, 4/4).
