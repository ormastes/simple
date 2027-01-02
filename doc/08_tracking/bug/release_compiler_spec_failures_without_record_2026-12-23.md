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

## Second list, 2026-12-23

Release source at `6c281957acb`, seed sha256 471f3e4839dc, one spec per run. A "source scan" compares the text of a source file; the first message is then the file itself.

| spec | passed | failing test | first bad value |
|---|---|---|---|
| `10.frontend/statement_terminator_and_deref_spec.spl` | 6 of 7 | warns on juxtaposed statements in the pure parser | expected true to equal false, then expected 0 to equal 2 |
| `80.driver/mir_setup_inventory_phase_scope_spec.spl` | 6 of 7 | the registries the phases write reach the lowering (enum, struct, class rows) | expected nil to equal [level, label]. Fixed 2026-12-31 (test only): the fixture gave its three modules one name, so the struct prescan saw only the third and `Knob` was never registered; 7 of 7 with a name of their own. |
| `backend/vhdl_clocked_global_state_contract_spec.spl` | 7 of 10 | lowers an RV32 product entry through frontend MIR and VHDL | VHDL backend does not support Unit local signal |
| |  | resolves and emits the checked-in qualified RV64IMAC entry closure | unresolved name: core64_imac_reset_result (`imac_entry.spl:52`) |
| |  | resolves and emits the checked-in qualified RV32 product entry closure | missing module surface for std.hardware.rv32i_rtl.protected_core |
| `backend/vhdl_hardware_call_lowering_contract_spec.spl` | 6 of 9 | rejects duplicate call-result definitions across branches; rejects branch-local call input definitions | called unwrap_err on Ok: neither is rejected |
| |  | renders an immutable BinOp SSA argument directly into the port map | expected false to equal true |
| `bootstrap/stage4_smoke_gate_spec.spl` | 15 of 17 | gates test lint and duplicate-check on the fresh Stage 4 CLI | a source scan |
| |  | initializes the Engine2D offscreen optional before backend selection | a source scan: expected -1 to be greater than 235413 |
| `bootstrap/stage4_streaming_surfaces_contract_spec.spl` | 10 of 12 | walks retained graphs through raw struct allocations | a source scan of a C runtime file. The other failure, "bounds source 11 ...", has its record: `stage3_source11_interpreter_size_cap_exceeded_2026-11-29` |
| `driver/bootstrap_flat_nonentry_globals_source_spec.spl` | 0 of 1 | recovers the entry HIR and emits every lowered module's globals and initializer | a source scan. `driver_bootstrap_source_contract_anchor_drift_2026-09-15` names this spec for older anchors |
| `driver/bootstrap_indexed_global_dispatch_spec.spl` | 3 of 4 | routes globals through indexed scalar handlers | expected true to equal false |
| `driver/bootstrap_module_initializer_default_arg_source_spec.spl` | 0 of 1 | passes the semantic minus-one default explicitly on the bootstrap call | a source scan |
| `driver/native_mir_selective_worker_spec.spl` | no case runs | | Module "compiler.driver.driver_build" does not export `native_mir_selective_bundle_v1`. `seed_parse_multiline_list_driver_compile_options_2026-11-15` names this spec for a parse error that is gone |
| `driver/parse_shard_fresh_hir_cache_prevention_spec.spl` | 1 of 2 | initializes fresh empty HIR and frontend cache dirs and promotes scope memo | ambiguous call to `env_unset`: 3 co-compiled definitions |
| `frontend/lexer_env_save_slot_empty_array_guard_spec.spl` | 2 of 3 | still seeds the slot defensively before writing it | assert_true failed: got false |
| `hir/join_point_attr_registry_epoch_spec.spl` | 4 of 5 | lowers attributeless functions without empty list allocation and matches partitioned registry contract | a source scan |
| `host_bug_a08_freestanding_array_initializer_spec.spl` | 4 of 5 | retains exactly one caller edge for each discovered initializer | a source scan: no `simpleos_module_init_symbols(user_objects)` |
| `linker/linker_perf_lane_a_spec.spl` | 4 of 5 | links hosted ELF objects with libsimple_rt.a via both external and internal core-c | expected false to equal true, then expected -1 to equal 42 |
| `mir/folded_global_scalar_helper_spec.spl` | 0 of 3 | all three | expected 2 to equal 0 (twice), expected 1 to equal 0. `phase2_immutable_global_address_storage_missing_2026-10-10` records two of them with other values |
| `mir/imported_inline_constant_address_spec.spl` | 2 of 4 | retains child fatal errors and advisories before rejecting publication; keeps warning-only diagnostics non-fatal and preserves prior errors | method `absorb_lifted_diagnostics` not found on type `MirLowering` |
| `mir/module_global_function_pointer_lowering_spec.spl` | 1 of 4 | remaps same-named module statics and their accesses independently | function `bootstrap_mir_static_remap_add` not found |
| |  | loads the mutable slot and calls its current function indirectly; keeps an ordinary top-level function call direct | expected false to equal true |
| `mir/module_global_static_mirror_source_spec.spl` | 4 of 5 | sanitizes windows path characters out of a global link name | a source scan |
| `mir/module_static_diagnostic_context_spec.spl` | 0 of 1 | preserves module static and source identity in fatal diagnostics | a source scan |
| `mir/module_static_global_addr_contract_spec.spl` | 3 of 7 | lowers shared and mutable static references without loading first; merges storage first materialized inside a lifted lambda | expected 2 to equal 0; expected 1 to equal 0 |
| |  | preserves GlobalAddr through SSA rewriting | expected false to equal true |
| |  | emits canonical metadata and rejects unsupported interpretation | variable `g_linkage` not found |
| `mir/module_top_level_expr_initializer_spec.spl` | 0 of 2 | executes the generated expression without inventing a static result | expected 3 to equal 2 |
| |  | orders runtime initializers without a closure-valued comparator | a source scan |
| `mir/mutable_text_literal_initializer_spec.spl` | 4 of 6 | preserves exact symbols owner names mutability and boxed storage type | expected MirTypeKind::I64 to equal MirTypeKind::Opaque(str) |
| |  | stores literals once in declaration order before dependent initialization | expected MirTypeKind::Ptr(U8) to equal MirTypeKind::Opaque(str) |
| `mir/transient_owner_promotes_every_field_spec.spl` | 7 of 10 | promotes every declared MirLowering field as a transient owner root | expected [erased_scalar_result_types] to equal [] |
| |  | discovers both mutable-reference writeback arrays in the builder | expected false to equal true |
| |  | promotes every declared MirBuilder child independently | expected 0 to be greater than 0 |
| `mir/verification_obligation_module_spec.spl` | 0 of 4 | binds an exact pure leaf callee contract into the owner call VC; requires a resolver-backed exact call manifest for the V2 handoff | expected false to equal true |
| |  | invalidates the closure when the callee contract changes | expected true to equal false |
| |  | rejects missing contracts and effectful leaf calls | "FV2-E-REGION-CALL: call has no typed region/effect contract", expected CALL-CONTRACT |
| `mir/verification_region_effects_spec.spl` | 10 of 11 | binds the frame identity to the exact written region set | expected false to equal true |
| `parser/module_noinit_named_nil_parity_spec.spl` | 8 of 9 | retains one owner-qualified global and matching initializer assign and read operands | expected 0 to equal 1 |

Added 2026-12-24, same lane, at `2b6654af882`:

| spec | passed | failing test | cause |
|---|---|---|---|
| `bootstrap_regressions/imported_enum_owner_logical_name_memo_guard_spec.spl` | 7 of 8 | exposes a warm entry point that sets and clears the retaining flag | a source scan: it looks for `module_logical_name_cache_warm(path: text):`, the function is now declared `-> ():` |
| `driver/bootstrap_context_mir_source_spec.spl` | 1 of 16 | all but one | a source scan. `bootstrap_context_mir_source_spec_stale_source_assertions_2026-08-22` recorded it as repaired with 17 of 17 |
| `mir/bootstrap_hir_owner_mir_source_spec.spl` | 0 of 2 | both | a source scan: 20 of its texts (`lower_function_from_module_owner`, `bootstrap_register_flat_type_defs_owner` and others) are not in the files it reads, and no file in `src` has these functions |

`transient_owner_promotes_every_field_spec` is the one that may show a defect in the product, not only in the test: the field `erased_scalar_result_types` of `MirLowering` is not kept when a module scope is released. It is emptied at the start of each function, which limits the effect. Not measured on a native compiler.

## Related records

- `jit_tuple_get_returns_raw_tagged_word_to_i64_sink_2026-08-17` (fixed) names the width matrix spec for the JIT arm, which passes. The failing arm is the seed interpreter, where `tuple.get` is not found.
- `interpreter_dict_int_keys_rejected_2026-12-12` says "fixed in source" for the dict key spec; two of its tests fail on release.
- `backend_spec_groupB_remaining_reds_2026-11-06` names `stage4_contracts_provider` in a list, without this test.

## Checked and not listed

- `backend/llvm_direct_extern_abi_spec.spl`: recorded in `llvm_backend_specs_hidden_failures_2026-12-22`; 15 of 15 on release now.
- `codegen/wide_int_boundary_class_spec.spl` (0 of 3) and `codegen/packed_array_copy_roundtrip_spec.spl` (4 of 5) start `bin/simple`, which a fresh worktree does not have. With `SIMPLE_BIN` set to the seed they pass 3 of 3 and 5 of 5. The width matrix spec above was 0 of 2 for the same reason and is 1 of 2 with it.

## Lane B33 re-check and fixes (2026-12-23, base `443daaa13c7`)

Re-ran 8 specs on `linux_aarch64` (tip seed `e834f73b619`, `--mode=interpreter`, one spec per run):

- Still failing (unchanged counts): `mir/inferred_callback_word_abi_spec.spl` (11/18), `mir/generic_trait_object_optional_slot_spec.spl` (16/17, `E-RTI-007` for `Point`), `mir/native_trait_tail_module_val_conversion_spec.spl` (24/26, `E-RTI-007` for `Flag`), `mir/module_global_function_pointer_lowering_spec.spl` (1/4), `mir/mutable_text_literal_initializer_spec.spl` (4/6), `codegen/int_width_boxing_matrix_class_spec.spl` (1/2 with `SIMPLE_BIN` set to seed).
- Fixed (test-only, zero `src/` edits):
  - `mir/module_global_static_mirror_source_spec.spl` (4/5 -> 5/5): Windows path character sanitization moved into `mir_global_storage_name` (`src/compiler/50.mir/_MirLowering/provider_globals.spl:25`); test now checks both `.replace(":", "_")` / `.replace("\\", "_")` there and both `mir_global_storage_name(...)` call sites in `module_lowering.spl`.
  - `mir/module_top_level_expr_initializer_spec.spl` (0/2 -> 2/2): separated the 1 `rt_panic` call in `initializer_cycle` (`global_initializer_guard.spl:67`) from the 2 user initializer calls, and updated the ordering source scan to verify the scalar-index insertion sort over `order`/`key_span`/`key_symbol`.
- Notes for follow-up: `inferred_callback_word_abi_spec.spl` hits `E-MIR-TYPE-Any` because `src/compiler/50.mir/_MirLowering/function_lowering.spl:2459` records the non-fatal warning via `self.error(...)`; `generic_trait_object_optional_slot_spec.spl` and `native_trait_tail_module_val_conversion_spec.spl` hit `E-RTI-007` in `src/compiler/20.hir/return_type_interface_v1.spl:242` for `Point`/`Flag`.

## Lane 12 re-check and fixes (2026-12-31, base `73aa56d07965` / rebased `a6a88bf53a`)

Host: `linux_x86_64`, authority seed `f5c6e1a64c451055a148867f505c8d9f1b528d9b01f8c3822ca9d476e9f90cc1`, `--mode=interpreter`, one spec per run.

### Already green on `origin/release/1.0.0` (14 specs)

- Prior verified green (12): `mir/generic_trait_object_optional_slot_spec.spl`, `mir/module_global_function_pointer_lowering_spec.spl`, `mir/mutable_text_literal_initializer_spec.spl`, `mir/transient_owner_promotes_every_field_spec.spl`, `backend/stage4_contracts_provider_spec.spl`, `backend/interpreter_backend_walker_slice2_spec.spl`, `backend/interpreter_tier1_behavior_spec.spl`, `backend/interpreter_backend_hotpath_perf_spec.spl`, `mir/enum_payload_local_evidence_spec.spl`, `mir/generic_method_lambda_param_type_spec.spl`, `bootstrap_regressions/imported_enum_owner_logical_name_memo_guard_spec.spl`, `bootstrap/stage4_streaming_surfaces_contract_spec.spl`.
- Newly verified already green on `73aa56d07965` (2, 0 edits):
  - `host_bug_a08_freestanding_array_initializer_spec.spl`: 5/5 PASS.
  - `driver/parse_shard_fresh_hir_cache_prevention_spec.spl`: 2/2 PASS.

### Fixed in Lane 12 (12 specs -> 100% PASS)

| spec | before | after | resolution |
|---|---|---|---|
| `mir/inferred_callback_word_abi_spec.spl` | 21/22 | **22/22 PASS** | Compiler fix in `src/compiler/20.hir/hir_lowering/_Items/declaration_lowering.spl`: explicit `-> ()` (`HirTypeKind.Unit`) now lowers body via `lower_hir_block_unit` instead of promoting tail call into `body.value`. |
| `mir/imported_inline_constant_address_spec.spl` | 2/4 | **4/4 PASS** | Compiler fix in `src/compiler/50.mir/_MirLowering/asm_and_targets.spl` + `calls_lambda_lift_v1.spl`: restored `MirLowering.absorb_lifted_diagnostics` and wired both lambda-lift diagnostic sites so child fatal errors and advisories are both retained (0 spec edits). |
| `driver/bootstrap_flat_nonentry_globals_source_spec.spl` | 0/1 | **1/1 PASS** | Compiler fix in `src/compiler/80.driver/driver_bootstrap.spl:228` (restored `if added < 0:` fatal-error rejection for closure modules) + updated moved/refactored source anchors (`module_build.spl`, `bootstrap_hir_store.spl`, `_sffi_string_builder_push`). |
| `frontend/lexer_env_save_slot_empty_array_guard_spec.spl` | 2/3 | **3/3 PASS** | Updated source guard for strengthened null/empty check `lex_env_save_enabled == nil or lex_env_save_enabled.len() <= 0` in `lexer.spl:271`. |
| `driver/bootstrap_indexed_global_dispatch_spec.spl` | 3/4 | **4/4 PASS** | Stripped `#` comment lines before checking absence of `load_symbol_slot >> 32` (only appeared in explanatory comment at `core_codegen.spl:1947`). |
| `parser/module_noinit_named_nil_parity_spec.spl` | 8/9 | **9/9 PASS** | Matched owner-qualified MIR function names (`named_nil_mir_parity.assign` / `named_nil_mir_parity.read`). |
| `hir/join_point_attr_registry_epoch_spec.spl` | 4/5 | **5/5 PASS** | Updated signature anchor to `pub fn join_point_attr_reset() -> ():` (`join_point_attr_registry.spl:34`). |
| `mir/verification_region_effects_spec.spl` | 10/11 | **11/11 PASS** | Aligned `issue_region_frame_proof_receipt_v1` assertions with intentional fail-closed `FV2-E-REGION-PROOF-EXECUTION-AUTHORITY` and `FV2-E-REGION-PROOF-EVIDENCE` (`independent replay`). |
| `10.frontend/statement_terminator_and_deref_spec.spl` | 6/7 | **7/7 PASS** | Pure parser upgraded juxtaposed statements to hard parse error (`parser_require_statement_boundary` in `parser_stmts.spl`); spec now asserts `parse_module_silent == true` and `"expected newline or ';' after statement"`. |
| `driver/bootstrap_module_initializer_default_arg_source_spec.spl` | 0/1 | **1/1 PASS** | Updated call-site anchor for added 4th arg `providers` (`self.lower_runtime_module_initializers(module, const_vals, -1, providers)`). |
| `bootstrap/stage4_smoke_gate_spec.spl` | 13/17 | **17/17 PASS** | Updated drifted source anchors (`fail_smoke`/`error_smoke` in smoke script, `optional_tool_dispatch_v1("duplicate-check", ...)` in `main_and_help.spl`, `wn_name`/`_parse_mixin_ref_tail` in `fn_struct_decls.spl`, `parser_absorb_optional_suffix_for` in `parser.spl`, 4-branch `offscreen_created` in `draw_ir_adv.spl`). |
| `interp_jit_perf/hir_execir_hotpath_regression_spec.spl` | 2/4 | **4/4 PASS** | Updated for hoisted `val tracing = interp_trace_enabled()` in `interpreter_binop.spl` and `Result<Value, BackendError>?` return type of `try_construct_struct` in `interpreter_places.spl`. |

### Remaining open in this tracking shard (after Lane 12)

Status remained **OPEN** for 12 specs after Lane 12: `mir/native_trait_tail_module_val_conversion_spec.spl`, `codegen/int_width_boxing_matrix_class_spec.spl` (seed interpreter `tuple.get`), `backend/vhdl_clocked_global_state_contract_spec.spl`, `backend/vhdl_hardware_call_lowering_contract_spec.spl`, `driver/native_mir_selective_worker_spec.spl`, `linker/linker_perf_lane_a_spec.spl`, `mir/folded_global_scalar_helper_spec.spl`, `mir/module_static_diagnostic_context_spec.spl`, `mir/module_static_global_addr_contract_spec.spl`, `mir/verification_obligation_module_spec.spl`, `driver/bootstrap_context_mir_source_spec.spl`, and `mir/bootstrap_hir_owner_mir_source_spec.spl`.

## Lane 14 re-check and fixes (2026-12-31, base `06ca52e1ce`)

Host: `linux_x86_64`, authority seed `SEED=/home/yoon/dev/wt-rel100-bug-drain/build/seed_target/bootstrap/simple`, `--mode=interpreter`, one spec per run.

### Verified already green on `origin/release/1.0.0` (2 specs, 0 edits)

- `backend/vhdl_hardware_call_lowering_contract_spec.spl`: **9/9 PASS**.
- `linker/linker_perf_lane_a_spec.spl`: **5/5 PASS**.

### Fixed in Lane 14 (7 specs -> 100% PASS, 1 spec 7/10 -> 8/10)

| spec | before | after | resolution |
|---|---|---|---|
| `mir/folded_global_scalar_helper_spec.spl` | 0/3 | **3/3 PASS** | Compiler fix in `src/compiler/50.mir/_MirLowering/provider_globals.spl`: `register_imported_global_bindings` / `imported_global_demands_with_locals` / `imported_callable_initializer_demands_with_locals` now exclude local `module.constants` / `module.functions` and `module.path` owner so local bindings are never misclassified as missing imported globals (0 spec edits). |
| `mir/verification_obligation_module_spec.spl` | 0/4 | **4/4 PASS** | Compiler fix in `src/compiler/50.mir/verification_contract_bridge.spl` (`verification_state_predicate_bindings_from_module_with_internal_calls_v1` passes `internal_names` into `verification_region_effect_manifest_with_internal_calls_v1`) and `src/compiler/50.mir/verification_obligation_module.spl` (runs `canonical_module_call_closure_v1` before `verification_contract_obligations_from_canonical_module_v2` so canonical `FV2-E-VC-MODULE-CALL-*` diagnostics fire consistently; 0 spec edits). |
| `mir/module_static_global_addr_contract_spec.spl` | 3/7 | **7/7 PASS** | Compiler fixes in `provider_globals.spl` (above) + `src/compiler/60.mir_opt/mir_opt/var_reassign_analysis.spl` (`var_reassign_written_local`) & `src/compiler/60.mir_opt/mir_opt/var_reassign_ssa.spl` (`ssa_rewrite_inst`, `ssa_replace_inst_dest_for_local`) adding `GlobalAddr` and `LoadGlobal` support; spec updated for raw string `r"{g_linkage}..."` and typed lambda slot (`val f: fn(i64) -> &i64 = \x: &IMM`) after intentional lazy-lift change (`mir_lowering_stmts.spl:1152`). |
| `mir/module_static_diagnostic_context_spec.spl` | 0/1 | **1/1 PASS** | Compiler fix in `src/compiler/50.mir/_MirLowering/module_lowering.spl` and `bootstrap_globals.spl`: restored `module_name: text = ""` on `lower_static` and included `module='{effective_module_name}' static='{const_.name}' source='{static_file}:{static_span.line}:{static_span.col}'` in all 3 fatal diagnostics; updated spec for refactored local binding names and default parameter. |
| `mir/native_trait_tail_module_val_conversion_spec.spl` | 13/26 | **26/26 PASS** | Both `E-RTI-007` refusal tests already passed; updated conversion matcher to verify `GlobalAddr` references to emitted `__simple_trait_table_*` vtable statics whose tuple init carries `__simple_trait_cast_*` (matching LLVM constant-vtable lowering in `native_trait_conversion.spl:571,632`). |
| `driver/bootstrap_context_mir_source_spec.spl` | 1/16 | **16/16 PASS** | Aligned 15 drifted source-scan anchors with refactored files (`driver_hir_pipeline_lowering.spl`, `driver_aot_native_output.spl`, `module_build.spl`, `bootstrap_hir_store.spl`, `ssa_alloca_transform_blocks`, `llvm_bootstrap_string_globals_text`, `env_get_opt`/`sosix_env_get_nullable`, `get_operand_type_at`, `value_as_type_signed`, and field-read `local.id` inside `ssa_local_id_value`/`var_reassign_local_id_value`). |
| `mir/bootstrap_hir_owner_mir_source_spec.spl` | 0/2 | **2/2 PASS** | Aligned source-scan anchors from removed `BootstrapHirModuleOwner` to the current `BootstrapHirStore` `module_index: i64` production seam (`bootstrap_hir_store.spl`, `bootstrap_globals.spl`, `bootstrap_type_registration.spl`, `function_lowering.spl`, `module_lowering.spl`, `synthetic_driver_registration.spl`, `synthetic_driver_codegen.spl`). |
| `backend/vhdl_clocked_global_state_contract_spec.spl` | 7/10 | **8/10** | Fixed Test 2 (`lowers an RV32 product entry through frontend MIR and VHDL`) to match qualified MIR entity/static names (`entity core32_product_contract.core32_product_contract is`, `signal global_core32_product_contract__product_state`, consistent with `vhdl_div_zero_check_spec.spl`). Tests 3 & 4 remain open (below). |

### Remaining open in this tracking shard (3 specs)

Status remains **OPEN** for the 3 remaining specs:
- `codegen/int_width_boxing_matrix_class_spec.spl` (1/2): off-limits Rust seed interpreter lacks `tuple.get` on the control arm.
- `driver/native_mir_selective_worker_spec.spl` (0/1, load error): its 4 imported `native_mir_selective_*`/`driver_mir_selective_*` modules were deliberately removed on 2026-10-31 (`40.mono` cleanup) and are already tracked in `doc/08_tracking/bug/specs_import_modules_missing_from_tree_2026-12-23.md` awaiting user disposition ("restore nothing, tag nothing, delete no spec").
- `backend/vhdl_clocked_global_state_contract_spec.spl` (8/10): Tests 3 & 4 (RV64IMAC and RV32 qualified entry closures, also tracked in `vhdl_backend_specs_eight_failures_after_mirstatic_field_2026-12-22.sdn`) pass `SIMPLE_NATIVE_BUILD_ENTRY_CLOSURE=1` which skips `entry_closure_walk` (`missing module surface`), while switching to `0` walks 15,065 lines of RTL and exceeds the 300s seed interpreter timeout (needs compiled native pure-Simple runner to verify).

## Wave 5F-76 fix: `int_width_boxing_matrix_class_spec.spl` (2026-12-31, base `2bbe5ed37d`)

Host: `linux-x86_64`, rebuilt Rust seed `src/compiler_rust/target/debug/simple` (`sha256:1f58b94e128c1844209aef4c0af1fd820aa51d3f9e0d4802114d360d50fee6d2`).

- Fixed `codegen/int_width_boxing_matrix_class_spec.spl`: **1/2 -> 2/2 PASS** (0 spec edits; probe `probe_int_width_boxing_matrix_jit.spl` **37/37 PASS, 0 FAIL, DONE** under both `SIMPLE_EXECUTION_MODE=interpreter` and `=jit`).
- Root cause: `Value::LabeledTuple` method dispatch in `src/compiler_rust/compiler/src/interpreter_method/mod.rs` accidentally placed `collections::handle_tuple_methods(...)` inside `if let Some(index) = labels.iter().position(|label| label == method)`, so calling `.get(1)` (or `.len()`, `.first()`, `.last()`, etc.) on `(left: "label", right: 9)` skipped builtin tuple methods whenever no field shared the method name. Also aligned HIR lowering (`src/compiler_rust/compiler/src/hir/lower/expr/mod.rs`) so all builtin tuple methods take precedence over same-named callable labels on both engines, hardened negative-index bounds in `interpreter_method/collections.rs` via `usize::try_from`, and added `Value::LabeledTuple` parity in trait impl lookup, `tuple.zip`, builtin `len()`, and the `in` operator.
- Verified dual-engine Rust regression tests (`tuple_get_and_int_width_matrix` 2/2 PASS covering all 8 integer widths `i8`/`i16`/`i32`/`i64`/`u8`/`u16`/`u32`/`u64` across all 4 erased-slot boundaries plus labeled/unlabeled `tuple.get` bounds and precedence; `non_callable_callee` 47/47 PASS) and sibling codegen specs (`tuple_destructuring_assign_class_spec.spl` 2/2 PASS, `wide_int_boundary_class_spec.spl` 3/3 PASS, `packed_array_copy_roundtrip_spec.spl` 5/5 PASS).
- Evidence: `doc/08_tracking/evidence/wave5f76_int_width_boxing_matrix_2026-12-31.md`.

### Remaining open in this tracking shard (2 specs)

Status remains **OPEN** for the 2 remaining specs:
- `driver/native_mir_selective_worker_spec.spl` (0/1, load error): 4 removed `40.mono` modules tracked in `doc/08_tracking/bug/specs_import_modules_missing_from_tree_2026-12-23.md` awaiting user disposition.
- `backend/vhdl_clocked_global_state_contract_spec.spl` (8/10): Tests 3 & 4 (RV64IMAC and RV32 qualified entry closures exceeding the 300s seed interpreter timeout when `CLOSURE=0`).
