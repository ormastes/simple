# Compiler specs that fail on release/1.0.0 and had no record

**Status:** OPEN (P2). Five of the specs below pass since 2026-12-23, and `interpreter_dict_typed_keys` passes on a newer seed; see doc/08_tracking/evidence/bugclose_o2_2026-12-23.md
**Date:** 2026-12-23

Specs under `test/01_unit/compiler` that fail on the release line at `41bf79135e1`. Lane: the Rust seed (sha256 4656de10f253) running `src/compiler` as source, one spec per run. None of them was fixed here.

| spec | passed | failing test | first bad value |
|---|---|---|---|
| `mir/enum_payload_local_evidence_spec.spl` | 43 of 44 | restores the declared identity of a decoded slot | expected 1 to equal 0 |
| `mir/inferred_callback_word_abi_spec.spl` | 11 of 18 | retains explicit Unit rather than promoting the callback tail | expected true to equal false |
| | | adapts integer and float named and materialized function values; adapts a known scalar call inside a contextual lambda; lowers tagged addition using the actual binary expression span | the result is the text "E-MIR-TYPE-Any: `Any` erased to a tagged i64 slot at MIR lowering" |
| | | rejects an unknown Any callable before tagged indirect emission; rejects an Any callee with no proven callable signature | expected 3 to equal 0 |
| | | visits concretely typed interpolation expressions in contextual lambdas | semantic: spec line 119:9: variable `value` not found |
| `mir/generic_method_lambda_param_type_spec.spl` | 3 of 4 | lowers bare Ok/Err match inside generic FutureBox .then lambda | semantic: spec line 76:9: variable `bytes` not found |
| `mir/generic_trait_object_optional_slot_spec.spl` | 1 failed | refuses Owner<Point> with a named, non-empty actual type | the error is "E-RTI-007: type parameter 'Point' is not bound by the callable or its owner", expected "incompatible native trait object signature ... T=optional[<type parameter Point>]" |
| `mir/native_trait_tail_module_val_conversion_spec.spl` | 2 failed | refuses a disallowed instantiation reached through an implicit tail; refuses both shapes of the refusal fixture in one build | the same E-RTI-007 for 'Flag' in place of the trait object signature error |
| `codegen/int_width_boxing_matrix_class_spec.spl` | 1 of 2 | runs the matrix to completion under the interpreter (control arm) | the probe stops after 31 PASS lines: "method `get` not found on type `tuple`" on the seed interpreter |
| `backend/interpreter_backend_walker_slice2_spec.spl` | 14 of 15 | evaluates HirStmtKind.Block nil-safely, rejects nil HirBinOp, and compares Value lists | semantic: function `interp_block_has_value` not found |
| `backend/interpreter_tier1_behavior_spec.spl` | 4 of 5 | formats integer dictionary keys cleanly in missing-key errors | "error:dict key not found", expected "error:dict key not found: 42" |
| `backend/stage4_contracts_provider_spec.spl` | 4 of 5 | rejects missing-key dict coalescing and counts provider symbols under the pure-Simple interpreter | "error:dict key not found", expected "error:dict key not found: simple_contract_check" |
| `backend/interpreter_dict_typed_keys_spec.spl` | 5 of 7 | compound assign on an int key | "error:index assignment target must be an array or dict", expected int:7 |
| | | get and items keep int keys | "error:unresolved method call: get (receiver kind i64)", expected int:13 |
| `backend/interpreter_backend_hotpath_perf_spec.spl` | 9 of 10 | guards interpolated itrace probes behind interp_trace_enabled | a source scan of the interpreter's call file |
| `interp_jit_perf/hir_execir_hotpath_regression_spec.spl` | 2 of 4 | preserves identical results with SIMPLE_INTERP_TRACE off vs on and guards hot itrace; constructs structs and classes in O(1) and errors cleanly on missing types | expected false to equal true |

## Related records

- `jit_tuple_get_returns_raw_tagged_word_to_i64_sink_2026-08-17` (fixed) names the width matrix spec for the JIT arm, which passes. The failing arm is the seed interpreter, where `tuple.get` is not found.
- `interpreter_dict_int_keys_rejected_2026-12-12` says "fixed in source" for the dict key spec; two of its tests fail on release.
- `backend_spec_groupB_remaining_reds_2026-11-06` names `stage4_contracts_provider` in a list, without this test.

## Checked and not listed

- `backend/llvm_direct_extern_abi_spec.spl`: recorded in `llvm_backend_specs_hidden_failures_2026-12-22`; 15 of 15 on release now.
- `codegen/wide_int_boundary_class_spec.spl` (0 of 3) and `codegen/packed_array_copy_roundtrip_spec.spl` (4 of 5) start `bin/simple`, which a fresh worktree does not have. With `SIMPLE_BIN` set to the seed they pass 3 of 3 and 5 of 5. The width matrix spec above was 0 of 2 for the same reason and is 1 of 2 with it.
