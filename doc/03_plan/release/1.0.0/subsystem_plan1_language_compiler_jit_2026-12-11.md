# Subsystem plan 1 — Language, compiler and JIT

Baseline: [release/1.0.0 @ cf41d5b724](https://github.com/ormastes/simple/commit/cf41d5b72472b1a2e698b95a3adaa146b6d1dc05), 2026-12-11 14:05 KST.

Scope: open P3 TODOs and open P2/P3 bugs. These six subsystem work packages partition 314 eligible records from the 315 open records in those priorities. TODO #893 is explicitly owned and excluded. Previously assigned, in-progress, blocked, fixing and verification-pending work stays in its existing workflow. This subsystem view is for coordination with the five primary assignment plans; claim each tracker ID with its existing owner only once. No builds or tests were performed for this planning snapshot.

## 1. Allocation

| Subsystem | TODO P3 | Bug P2 | Bug P3 | Total |
|---|---:|---:|---:|---:|
| 1. Language, compiler and JIT | 18 | 33 | 29 | 80 |
| 2. SimpleOS, devices and platforms | 5 | 11 | 43 | 59 |
| 3. Testing, evidence and maintenance | 5 | 9 | 25 | 39 |
| 4. Bootstrap, build and linker | 32 | 4 | 28 | 64 |
| 5. GUI, browser, GPU and multimedia | 12 | 5 | 21 | 38 |
| 6. Libraries, applications and runtime | 9 | 11 | 14 | 34 |
| Total | 81 | 73 | 160 | 314 |

## 2. Implementation and verification

Assigned records: 80. Prioritize P2 bugs before P3 work within each runnable batch.

### Work packages
- Rust seed and pure-Simple parser parity: expressions/statements, literals, patterns, diagnostics, typing and const generics. Use existing parser/HIR SSpecs and verify inferred types across entry points.
- Backend correctness: compare interpreter, JIT and native results for ordinary numeric conversions, floating-point values, optional/enum payloads, lambda and trait calls. Preserve supported semantics; schedule affected-stage verification when required.
- Ownership and performance: qualify allocation and lifetime behavior, including closures, arrays and text, with existing memory and timing checks. Confirm common behavior on Linux and route genuinely platform-specific receipts to the relevant owner.
- Close source TODOs that describe missing features only after the feature and its current spec are complete.

## 3. Execution dependencies

Use Linux x86-64 as the default common host. Preserve the five-plan routing policy for Rust/Phase 1, P0/P1, special environment, common bootstrap and common remaining. Reuse the current admitted artifacts and request only the minimum rebuild stage necessary. The dependency flags below are text-derived hints; a historical build reference does not establish a current blocker. Confirm the original record and ownership before taking work. The bug grouping uses identifier-based first-match categories from the preceding analysis; the TODO grouping uses task IDs and source paths.

## 4. Acceptance and reporting

Retain the baseline commit, owner, spec and actual result, host/target, compiler artifact identity, and performance receipts when required. Validate original acceptance criteria and neighboring tests. If a row becomes fixing, blocked, in progress or verification pending, remove it from the next open-work refresh. Reconcile newly opened rows and cross-linked TODO/bug records with the canonical trackers. Security-sensitive reports should be handled through the project's defensive review and approved tests.

## 5. Complete work register

| Tracker | ID | Priority | Environment signal | Rebuild signal | Referenced phase |
|---|---|---|---|---|---|
| Bug | `BUG-CAPTURED-F64-LAMBDA-TO-INT-JIT-CRANELIFT-20261209` | P2 | unconfirmed | unconfirmed | — |
| Bug | `BUG-CRANELIFT-F32-ENUM-PAYLOAD-ZERO-20261210` | P2 | unconfirmed | unconfirmed | — |
| Bug | `BUG-CRANELIFT-TRAIT-F32-ARG-WRONG-20261209` | P2 | unconfirmed | unconfirmed | — |
| Bug | `BUG-INTERP-U64-MAX-TO-FLOAT-MINUS-ONE-20261210` | P2 | unconfirmed | unconfirmed | — |
| Bug | `BUG-INTERP-UNANNOTATED-RETURN-INT-RESULT-NIL-20261209` | P2 | unconfirmed | unconfirmed | — |
| Bug | `BUG-LLVM-F32-MAX-RETURNS-BITS-20261210` | P2 | unconfirmed | unconfirmed | — |
| Bug | `adaptive_map_nil_payload_key_presence_2026-09-27` | P2 | unconfirmed | unconfirmed | — |
| Bug | `cfg_not_and_match_on_constants_parser_limits_2026-09-26` | P2 | unconfirmed | unconfirmed | — |
| Bug | `cli_run_interpreting_compiler_frontend_fails_2026-11-23` | P2 | unconfirmed | unconfirmed | — |
| Bug | `compiler_parser_accepts_malformed_expression_runs_2026_12_11` | P2 | unconfirmed | unconfirmed | — |
| Bug | `for_loop_struct_copy_per_iteration_alloc_2026-11-05` | P2 | unconfirmed | unconfirmed | — |
| Bug | `interp_private_names_selfhost_check_2026-11-09` | P2 | unconfirmed | yes | 2 |
| Bug | `iterator_protocol_traits_missing_from_src_lib_2026_12_11` | P2 | unconfirmed | unconfirmed | — |
| Bug | `jit_error_paths_followups_2026-12-03` | P2 | unconfirmed | yes | — |
| Bug | `jit_f64_list_get_some_compare_false_2026-12-09` | P2 | unconfirmed | unconfirmed | — |
| Bug | `jit_struct_argument_call_cost_2026-12-01` | P2 | unconfirmed | unconfirmed | — |
| Bug | `native_by_value_array_param_push_copy_retained_2026-12-10` | P2 | unconfirmed | unconfirmed | — |
| Bug | `nil_return_non_optional_deferred_2026-10-31` | P2 | unconfirmed | unconfirmed | — |
| Bug | `parse_family_strips_option_jit_native_2026-08-02` | P2 | unconfirmed | unconfirmed | — |
| Bug | `parser_pure_gap_expressions_2026_12_11` | P2 | unconfirmed | unconfirmed | — |
| Bug | `parser_pure_gap_statements_2026_12_11` | P2 | unconfirmed | unconfirmed | — |
| Bug | `pure_parser_const_generic_params_no_hir_typecheck_2026_12_11` | P2 | unconfirmed | unconfirmed | — |
| Bug | `retained_manual_system_link_old_seed_abi_2026_10_25` | P2 | unconfirmed | yes | 4 |
| Bug | `seed_empty_literal_in_if_arm_tuple_untyped_2026-12-11` | P2 | unconfirmed | unconfirmed | — |
| Bug | `seed_interp_context_and_method_missing_skip_class_instance_2026_12_11` | P2 | unconfirmed | unconfirmed | — |
| Bug | `seed_interp_ide_interaction_evidence_bool_value_field_2026-11-22` | P2 | unconfirmed | yes | 1 |
| Bug | `seed_jit_f64_enum_payload_and_nested_cross_module_pattern_2026_12_11` | P2 | unconfirmed | unconfirmed | — |
| Bug | `seed_lambda_param_not_inferred_from_receiver_element_2026-12-11` | P2 | unconfirmed | unconfirmed | — |
| Bug | `seed_option_equality_unwraps_inconsistently_2026-12-09` | P2 | unconfirmed | unconfirmed | — |
| Bug | `seed_run_public_summary_projector_cannot_order_2026-10-24` | P2 | unconfirmed | unconfirmed | — |
| Bug | `seed_to_be_none_lowered_to_nil_compare_2026-12-09` | P2 | unconfirmed | unconfirmed | — |
| Bug | `seed_typed_f64_option_some_heap_allocates_per_some_never_released_2026-11-27` | P2 | unconfirmed | unconfirmed | — |
| Bug | `std_common_parser_defects_2026_12_11` | P2 | unconfirmed | unconfirmed | — |
| Bug | `BUG-INT-POW-NARROW-WIDTH-NO-WRAP-20261209` | P3 | unconfirmed | unconfirmed | — |
| Bug | `BUG-INT-POW-NEGATIVE-EXPONENT-LANES-DIFFER-20261209` | P3 | unconfirmed | unconfirmed | — |
| Bug | `BUG-NATIVE-F32-INTERP-WIDENED-DIGITS-20261209` | P3 | unconfirmed | unconfirmed | — |
| Bug | `bare_facade_export_unbound_without_sibling_import_2026_12_11` | P3 | unconfirmed | yes | — |
| Bug | `cross_module_public_symbol_collisions_2026-08-16` | P3 | unconfirmed | yes | 3 |
| Bug | `deployed_simple_runtime_missing_blocks_mcdc_rt_hal_2026-08-25` | P3 | unconfirmed | yes | 2,3 |
| Bug | `native_c_runtime_io_file_contract_sentinel_vs_raise_2026-12-09` | P3 | unconfirmed | unconfirmed | — |
| Bug | `native_erased_by_name_method_dispatch_absent_2026-08-18` | P3 | unconfirmed | unconfirmed | — |
| Bug | `native_jit_crypto_tls13_pbkdf2_no_extern_c_implementation` | P3 | unconfirmed | unconfirmed | — |
| Bug | `native_struct_closure_capture_hang_2026-06-05` | P3 | unconfirmed | unconfirmed | — |
| Bug | `parser_deprecation_warnings_only_printed_under_frontend_trace_2026-12-11` | P3 | unconfirmed | unconfirmed | — |
| Bug | `parser_pure_gap_literals_2026_12_11` | P3 | unconfirmed | unconfirmed | — |
| Bug | `parser_pure_gap_patterns_2026_12_11` | P3 | unconfirmed | unconfirmed | — |
| Bug | `parser_recovery_detect_common_mistake_uncalled_false_positives_2026_12_11` | P3 | unconfirmed | unconfirmed | — |
| Bug | `private_import_visibility_remainder_1312_pairs_2026-11-13` | P3 | unconfirmed | unconfirmed | — |
| Bug | `pure_parser_comparison_chain_index_confirmed_as_generic_call_2026-12-11` | P3 | unconfirmed | unconfirmed | — |
| Bug | `pure_parser_no_square_generic_deprecation_warning_2026_12_11` | P3 | unconfirmed | unconfirmed | — |
| Bug | `pure_simple_ctype_perf_gap_2026-05-18` | P3 | unconfirmed | unconfirmed | — |
| Bug | `readonly_struct_receiver_copy_registry_exhaustion_2026-08-12` | P3 | unconfirmed | yes | 2 |
| Bug | `resolve_methods_never_runs_on_real_compile_path_2026-09-01` | P3 | unconfirmed | yes | — |
| Bug | `seed_discard_builtin_not_found_2026-11-15` | P3 | unconfirmed | unconfirmed | — |
| Bug | `simple_frontend_profile_runtime_unavailable_2026-09-03` | P3 | unconfirmed | yes | — |
| Bug | `std_common_parser_number_and_not_gaps_2026-12-11` | P3 | unconfirmed | unconfirmed | — |
| Bug | `string_interp_malformed_brace_warning_to_error_2026-11-09` | P3 | unconfirmed | unconfirmed | — |
| Bug | `struct_param_mutation_semantics_2026-07-03` | P3 | unconfirmed | unconfirmed | — |
| Bug | `undefined_import_called_exits_zero_2026-08-17` | P3 | unconfirmed | unconfirmed | — |
| Bug | `unregistered_extern_silent_nil_2026-08-01` | P3 | unconfirmed | yes | — |
| Bug | `val_array_literal_binding_any_2026-12-08` | P3 | unconfirmed | unconfirmed | — |
| Bug | `vhdl_manifest_selfhosted_test_runtime_misrouted_2026-08-12` | P3 | unconfirmed | yes | — |
| TODO | `1` | P3 | unconfirmed | unconfirmed | — |
| TODO | `102` | P3 | unconfirmed | unconfirmed | — |
| TODO | `103` | P3 | unconfirmed | unconfirmed | — |
| TODO | `105` | P3 | unconfirmed | unconfirmed | — |
| TODO | `1121` | P3 | unconfirmed | yes | 1 |
| TODO | `1124` | P3 | unconfirmed | unconfirmed | — |
| TODO | `1125` | P3 | unconfirmed | unconfirmed | — |
| TODO | `1134` | P3 | unconfirmed | yes | — |
| TODO | `1135` | P3 | unconfirmed | unconfirmed | — |
| TODO | `1138` | P3 | unconfirmed | yes | 3 |
| TODO | `1141` | P3 | unconfirmed | unconfirmed | — |
| TODO | `47` | P3 | unconfirmed | unconfirmed | — |
| TODO | `48` | P3 | unconfirmed | unconfirmed | — |
| TODO | `82` | P3 | unconfirmed | unconfirmed | — |
| TODO | `83` | P3 | unconfirmed | unconfirmed | — |
| TODO | `84` | P3 | unconfirmed | unconfirmed | — |
| TODO | `85` | P3 | unconfirmed | unconfirmed | — |
| TODO | `989` | P3 | unconfirmed | unconfirmed | — |

## 6. Sources

[TODO DB](https://github.com/ormastes/simple/blob/cf41d5b72472b1a2e698b95a3adaa146b6d1dc05/doc/08_tracking/todo/todo_db.sdn) · [Merged bug DB sources](https://github.com/ormastes/simple/tree/cf41d5b72472b1a2e698b95a3adaa146b6d1dc05/doc/08_tracking/bug).

## 7. Execution log

### Batch 1 — 2026-12-11 (`kimi-win-rel100-sub1-716bd966`, branch `work/subsystem1-interp-backend-20261211`)

Host/target: Windows x86-64 (`x86_64-pc-windows-gnu`, ROCm `clang` + `llvm-mingw` `lld`, `nightly-2026-09-15`), synced to `release/1.0.0 @ 15adcb8142f`. Rust seed built with `cargo build --profile bootstrap -p simple-driver --bin simple` (`CARGO_TARGET_DIR=src/compiler_rust/target/win-gnu`). LLVM native lane not built on this host (no LLVM 23 toolchain installed); `BUG-LLVM-F32-MAX-RETURNS-BITS-20261210` remains unclaimed for an LLVM-capable Linux x86-64 host.

| ID | Disposition | Evidence |
|---|---|---|
| `BUG-INTERP-U64-MAX-TO-FLOAT-MINUS-ONE-20261210` | Fixed | `cast_uint_to_numeric` in `semantics/cast_rules.rs`; `u64_to_float_cast_parity.rs` (2/2), `u64_float_cast_spec.spl` (3/3) |
| `BUG-CRANELIFT-F32-ENUM-PAYLOAD-ZERO-20261210` | Fixed | `if_merge_local_ty` widens `F32`+`F64` → `F64` in `mir/lower/lowering_stmt.rs`; `f32_tail_match_merge_jit.rs` (2/2), MIR unit test (1/1) |
| `BUG-CAPTURED-F64-LAMBDA-TO-INT-JIT-CRANELIFT-20261209` | Fixed | `compile_load` recovers float-typed loads from `I64` capture slots in `codegen/instr/memory.rs`; `captured_float_cast_jit.rs` (2/2) |
| `BUG-CRANELIFT-TRAIT-F32-ARG-WRONG-20261209` | Fixed | `compile_method_call_virtual` uses uniform `I64` ABI in `codegen/instr/closures_structs.rs`; `trait_f32_dispatch_jit.rs` (2/2) |
| `BUG-INTERP-UNANNOTATED-RETURN-INT-RESULT-NIL-20261209` | Already fixed on `15adcb8142f`; pinned | `dbl=8 idt=8 f=8 ftext=s` on interpreter and JIT; `unannotated_int_return_spec.spl` (2/2) |

Differential SSpec: `float_backend_parity_spec.spl` (4/4). Neighboring Rust suites (`unsigned_array_sum_engine_parity`, `optional_enum_some_variant_match_parity`, `f64_call_result_cast_jit`, `cross_block_float_cast_jit`) and unit filters (`cast_rules`, `casting`, `seed_regression_tests`, `closure_call_types`) pass; `annotated_local_float_init_coerces_spec.spl` (4/4). Pre-existing, unrelated interpreter mixed int/float `==` gap observed in `u64_to_f64_comparison_spec.spl` (`(0x8000000000000000u64) == 9223372036854775808.0` and `(-5i64) == -5.0` evaluate to `false`; ordering `<`/`>=` passes) — assigned to Lane 2 as `seed_interp_mixed_int_float_equality_false_2026-12-11`.

**Landed:** PR [#16155](https://github.com/ormastes/simple/pull/16155) merged into `release/1.0.0` at `2026-12-11T10:25:59Z` (merge commit `8ac7f4678e47`, exact head `8d1df03c771`; all 16 blocking pre-push gates PASS).

### Batch 2 — 2026-12-11 (parallel lanes off `origin/release/1.0.0`)

| Lane | Branch | Bugs | Status |
|---|---|---|---|
| Lane 2 (`kimi-win-rel100-sub1-lane2`) | `work/subsystem1-seed-interp-20261211` (`f4b633f89dd`) | `seed_interp_context_and_method_missing_skip_class_instance_2026_12_11`, `seed_interp_mixed_int_float_equality_false_2026-12-11`, `seed_empty_literal_in_if_arm_tuple_untyped_2026-12-11`, `seed_lambda_param_not_inferred_from_receiver_element_2026-12-11` | **MERGED** PR [#16176](https://github.com/ormastes/simple/pull/16176) (`3b9ef87e9f6c`); `context_blocks_test` 9/9, `mixed_int_float_equality_parity` 3/3, `u64_to_f64_comparison_spec` 9/9 |
| Lane 3 (`kimi-win-rel100-sub1-lane3`) | `work/subsystem1-parser-20261211` (`5ca1b26622f`) | `std_common_parser_defects_2026_12_11`, `compiler_parser_accepts_malformed_expression_runs_2026_12_11`, `cfg_not_and_match_on_constants_parser_limits_2026-09-26` | **MERGED** PR [#16154](https://github.com/ormastes/simple/pull/16154) (`41e88c578b72`); rebased onto #16135/#16152; `treesitter_parser_spec` 40/40, `match_literal_and_deref_inference_spec` 8/8, `preprocessor_when_cfg_spec` 26/26 |
| Lane 4 (`kimi-win-rel100-sub1-lane4`) | `work/subsystem1-verify-cfg-20261211` (`e03d5467ef2`) | `adaptive_map_nil_payload_key_presence_2026-09-27`, `seed_run_public_summary_projector_cannot_order_2026-10-24`, `cli_run_interpreting_compiler_frontend_fails_2026-11-23` | **MERGED** PR [#16179](https://github.com/ormastes/simple/pull/16179) (`a40af8c2b49c`); `adaptive_generic_collections_spec` 10/10, `ordered_map_spec` 10/10, `public_summary_projector_order_spec` 3/3, `interpreter_binop_bitwise_spec` 11/11, MCP stdio 16/16 |

**Batch 1 + Batch 2 total:** 15 P2 records landed (14 fixed or verified-and-pinned, plus 1 newly discovered P2 fixed). Host note: on this Windows host, running >2 concurrent push hooks or bootstrap builds starves MSYS process spawns in `check-bug-close-evidence.shs` (uncached 14-fixture selftest + dual 1,331-shard `git archive`/`tar`), pushing gate wall time past 1,800s; on a quiet host all 16 blocking gates complete in ~38–45s with `MUST_CHECK_PUSH_BUDGET_S=3600`.

### Batch 3 — 2026-12-11 (parallel lanes off `0669a335258`)

| Lane | Branch | Bugs | Status |
|---|---|---|---|
| Lane 5 (`kimi-win-rel100-sub1-lane5`) | `work/subsystem1-seed-numeric-20261211` (`66ca83b12fc`) | `jit_f64_list_get_some_compare_false_2026-12-09` (P2), `BUG-INT-POW-NARROW-WIDTH-NO-WRAP-20261209` (P3), `BUG-INT-POW-NEGATIVE-EXPONENT-LANES-DIFFER-20261209` (P3) | **MERGED** PR [#16192](https://github.com/ormastes/simple/pull/16192) (`2c4c24415ecc`); 37 Rust integration + 8 unit + 31 C self-checks + 8 new SSpec + 11 neighboring suites PASS |
| Lane 6 (`kimi-win-rel100-sub1-lane6`) | `work/subsystem1-common-parser-20261211` (`abe5522544d`) | `parser_pure_gap_statements_2026_12_11` (P2), `parser_pure_gap_expressions_2026_12_11` (P2), `parser_pure_gap_literals_2026_12_11` (P3), `std_common_parser_number_and_not_gaps_2026-12-11` (P3) | **MERGED** PR [#16188](https://github.com/ormastes/simple/pull/16188) (`53d965025c8c`); 234/234 SSpec examples across 12 suites (`treesitter_facade_compat` 19/19, `ast_convert_expr` 64/64); `simple_common` 2.3.0 |
| Lane 7 (`kimi-win-rel100-sub1-lane7`) | `work/subsystem1-frontend-gaps-20261211` (`de19cf6b9a4`) | `seed_jit_f64_enum_payload_and_nested_cross_module_pattern_2026_12_11` (P2), `seed_discard_builtin_not_found_2026-11-15` (P3), `pure_parser_const_generic_params_no_hir_typecheck_2026_12_11` (P2, already fixed; verified), `pure_parser_no_square_generic_deprecation_warning_2026_12_11` (P3, already fixed; verified) | **MERGED** PR [#16194](https://github.com/ormastes/simple/pull/16194) (`5253310e3008`); 504 parser + 39 `io_print` unit tests, 120/120 SSpec examples; `compiler_front` 1.16.0 |

### Refreshed register after Batch 3 (at `5253310e3008`)

- **Landed by this plan:** 26 records (15 in Batches 1–2, 11 in Batch 3), plus 1 newly filed + fixed P2 (`seed_interp_mixed_int_float_equality_false_2026-12-11`).
- **Remaining open:** 31 bugs (11 P2, 20 P3) and 18 P3 TODOs.
  - Host/design-blocked or multi-PR architecture work (not quick fixes): `BUG-LLVM-F32-MAX-RETURNS-BITS-20261210` (needs LLVM Linux x86-64 host), `parse_family_strips_option_jit_native_2026-08-02` (blocked on shared-representation design review), `seed_typed_f64_option_some_heap_allocates_per_some_never_released_2026-11-27` (multi-word escaping-carrier ABI), `native_by_value_array_param_push_copy_retained_2026-12-10` (native ownership/refcount), `string_interp_malformed_brace_warning_to_error_2026-11-09` (18k-site codemod before lint flip), `undefined_import_called_exits_zero_2026-08-17` (repo-wide policy), `nil_return_non_optional_deferred_2026-10-31` (multi-PR extern/test sweep).
  - Next bounded candidates (Batch 4): `BUG-NATIVE-F32-INTERP-WIDENED-DIGITS-20261209`, `parser_pure_gap_patterns_2026_12_11`, `seed_option_equality_unwraps_inconsistently_2026-12-09` (self-hosted `unify` E1003 parity), `for_loop_struct_copy_per_iteration_alloc_2026-11-05` (Rust seed destructuring parity), `TODO #1124` (boxed closure-call `HeapFloat` leak), `TODO #1125` (fresh text return ownership), `TODO #1138` / `TODO #1141` (`@extern(runtime)` alias/bodied parity), `TODO #102`/`#103`/`#105` (`std.hir` module/lower/eval port).

### Batch 4 — 2026-12-11/12 (parallel lanes off `eb775db7603`)

| Lane | Bugs / TODOs | Status |
|---|---|---|
| Lane 8 (`kimi-win-rel100-sub1-lane8`) | `BUG-NATIVE-F32-INTERP-WIDENED-DIGITS-20261209` (P3), `TODO #1124` (P3), `TODO #1125` (P3) | **MERGED** PR [#16208](https://github.com/ormastes/simple/pull/16208) (`24c435b3092`); f32 shortest round-trip print + interpreter f32 rounding; closure BoxFloat and fresh-text residual leaks fixed (peak RSS flat 22.5 MB at 1e6→2e6 calls vs ~118–205 MB); also fixed a pre-existing `cold_outline` live-in VReg miscompilation |
| Lane 9 (`kimi-win-rel100-sub1-lane9`) | `parser_pure_gap_patterns_2026_12_11` (P3), `TODO #1138` (P3, part a) | **MERGED** PRs [#16203](https://github.com/ormastes/simple/pull/16203) (`f9965813a938`) + [#16204](https://github.com/ormastes/simple/pull/16204) (`c193bd012441`); struct patterns in `std.common.parser` (`simple_common` 2.4.0); imported `@extern(runtime)` alias prescan/surface proof (172/172 SSpec); #1138(c) Stage-3 bootstrap documented |
| Lane 10 (`kimi-win-rel100-sub1-lane10`) | `seed_option_equality_unwraps_inconsistently_2026-12-09` (P2, self-hosted gap), `for_loop_struct_copy_per_iteration_alloc_2026-11-05` (P2, Rust seed parity), `TODO #1141` (P3) | **MERGED** PR [#16207](https://github.com/ormastes/simple/pull/16207) (`f31910f8abd6`); self-hosted `Optional(T)` vs `T` E1003 parity (27/27 SSpec); seed `for`-loop struct copy elision + JIT write-through value-semantics fix (0 `AggregateCopy`, 2.69 MB / 54 ms over 3.1M iterations); bodied `@extern(runtime)` body-wins parity across all lanes |

### Batch 5 — 2026-12-12 (parallel lanes off `24c435b3092`)

| Lane | Bugs / TODOs | Status |
|---|---|---|
| Lane 11 (`kimi-win-rel100-sub1-lane11`) | `seed_interp_ide_interaction_evidence_bool_value_field_2026-11-22` (P2), `TODO #989` (P3) | **MERGED** PR [#16214](https://github.com/ormastes/simple/pull/16214) (`2fa39cc62eb5`); record-unit (`unit Count: i64`) param/`let`/return validation in the seed (bool into `Count` fails fast at the boundary); stale `false` arg in `ide_interaction_evidence_spec.spl` fixed (1/1 PASS); `app_icon_spec_by_id` made `pub` (`simple_common` 2.5.0); `enum_match_divergence_spec` stale `UNEXECUTED` marker removed (8/8 PASS) and `MirTypeKind.Option` lifecycle decision recorded |
| Lane 12 (`kimi-win-rel100-sub1-lane12`) | `TODO #1121` (P3), `seed_to_be_none_lowered_to_nil_compare_2026-12-09` (P2, remaining gap) | **MERGED** PR [#16221](https://github.com/ormastes/simple/pull/16221) (`069dace4c9a3`); fail-closed union-find function-wide inference for unannotated lambda locals (607/607 HIR tests, 10/10 SSpec on interpreter + JIT) + single-use print `BoxFloat` release (22.0 MB RSS at 1e7 calls, was ~1.1 GB); erased `ExpectHelper<T>` `unsafe` boundary documented and pinned (5/5 SSpec) |
| Lane 13 (`kimi-win-rel100-sub1-lane13`) | `bare_facade_export_unbound_without_sibling_import_2026_12_11` (P3), `jit_struct_argument_call_cost_2026-12-01` (P2, perf) | **MERGED** PRs [#16217](https://github.com/ormastes/simple/pull/16217) (`a4625616add3`) + [#16219](https://github.com/ormastes/simple/pull/16219) (`1b2bf1088199`); fail-closed `ImplicitSibling` bare-facade export lookup + driver closure probing (`compiler_hir` 1.17.0, `compiler_driver` 1.32.0); whole-module greatest-fixed-point read-only call-tree struct-copy elision in the seed JIT (non-leaf struct calls 108–177 ns → 2 ns, **54x–88x**; `js_string_unit_at` 257 ns → 38 ns, **6.8x**) |

### Batch 6 — 2026-12-12 (parallel lanes off `9342f9f776e`)

| Lane | Bugs | Status |
|---|---|---|
| Lane 14 (`kimi-win-rel100-sub1-lane14`) | `val_array_literal_binding_any_2026-12-08` (P3) | **MERGED** PRs [#16228](https://github.com/ormastes/simple/pull/16228) (`75645343cc7f`) + [#16229](https://github.com/ormastes/simple/pull/16229) (`85df64eec8f4`); pinned exact upstream root cause (`parse_val_decl_stmt`/`lazy`/`:=` `infer_expr_type_from_parse` returning `TYPE_ARRAY_ANY` vs `var` leaving `Infer`; fixed on `release/1.0.0` by `95550b6de28`); removed the two temporary `: [i64]` annotations in `array_move_lowering_spec.spl` while preserving copies=0 and copies=1 under `SIMPLE_SAFETY_PROFILE=critical`; 124/124 SSpec examples PASS |
| Lane 15 (`kimi-win-rel100-sub1-lane15`) | `pure_simple_ctype_perf_gap_2026-05-18` (P3, static-data checksum + Windows native lane) | **MERGED** PRs [#16226](https://github.com/ormastes/simple/pull/16226) (`539048e77ea8`) + [#16227](https://github.com/ormastes/simple/pull/16227) (`a50d69b970f0`); pinned cross-module module-level `val` array checksum defect as already fixed by strong COFF module-init linkage (`9099be7658f`) and added `native_cross_module_val_array_spec.spl` (3/3 native + 3/3 explicit SKIP); fixed Windows GNU `.exe` output verification in `native_build.rs` (+3 unit tests), `GetSystemTimePreciseAsFileTime` for `rt_time_now_unix_micros`, and the MinGW ctype benchmark harness; static LUT checksums exact (`142000000`); `0.50x` C `-O2` Cranelift loop/safepoint throughput floor documented (`wait-verify`) |

### Final register summary (after Batch 6, at `85df64eec8f4`)

- **Landed by this plan:** **42 of 80 records** across 6 batches (23 PRs), plus 1 newly filed + fixed P2 (`seed_interp_mixed_int_float_equality_false_2026-12-11`). Every landed record has merged code/spec evidence and a sealed tracker row (`verification_pending` for bugs, `closed` for triaged/fixed TODOs; `pure_simple_ctype_perf_gap` is `verification_pending` for its static-data correctness defect with the Cranelift throughput floor documented).
- **Remaining open:** ~19 bugs and 10 TODOs. Every remaining item falls into one of four non-quick-fix categories:
  1. **Host/toolchain-gated:** `BUG-LLVM-F32-MAX-RETURNS-BITS-20261210` (needs an `aya-llvm-sys` build host with `llvm-config`; Scoop LLVM on this Windows host lacks `llvm-config.exe`), `deployed_simple_runtime_missing_blocks_mcdc_rt_hal_2026-08-25`, `retained_manual_system_link_old_seed_abi_2026_10_25` (Stage-3/4 self-hosted bootstrap artifact).
  2. **Owner language-semantics / ABI design decisions:** `parse_family_strips_option_jit_native_2026-08-02` (blocked on shared-representation design review), `seed_typed_f64_option_some_heap_allocates_per_some_never_released_2026-11-27` (multi-word escaping-carrier ABI), `struct_param_mutation_semantics_2026-07-03` (class/struct param-mutation ruling), `native_c_runtime_io_file_contract_sentinel_vs_raise_2026-12-09` (no catchable raise in C runtime), `native_erased_by_name_method_dispatch_absent_2026-08-18`, `resolve_methods_never_runs_on_real_compile_path_2026-09-01`.
  3. **Repo-wide codemods / multi-PR migrations:** `string_interp_malformed_brace_warning_to_error_2026-11-09` (18k-site codemod before lint flip), `undefined_import_called_exits_zero_2026-08-17` (exit-code policy), `nil_return_non_optional_deferred_2026-10-31` (multi-PR extern/`test/**` sweep), `native_by_value_array_param_push_copy_retained_2026-12-10` (native ownership/refcount).
  4. **Unimplemented language features / ports (not bug fixes):** `TODO #47`/`#84` (`@default impl` specialization), `TODO #48`/`#85` (lambda default parameters, 52-site cross-backend AST change), `TODO #82` (union type-based `match` patterns), `TODO #83` (macro `intro`/`emit` runtime hygiene), `TODO #102`/`#103`/`#105` (`std.hir` module/lower/eval port from `compiler_rust`), `TODO #1` (blocked on duplicate-enum-name collision resolver).

### Post-Batch-6 regression sweep — 2026-12-12 (`work/subsystem1-regression-sweep-20261212`, off `5e797a3a20e8`)

Follow-up hardening on top of the 42/80 record landings (no new tracker IDs claimed):
- **Driver `--all-targets` compile break (`E0308`):** `parse_run_args` (`misc_commands.rs`, 3 tests) and `parse_file_execution_options` (`main.rs`, 2 tests) had gained a `link_libs: Vec<String>` tuple element without updating their unit tests. Updated all 5 destructures and pinned `link_libs.is_empty()`.
- **Site-G struct-copy elision overreach:** `plan_struct_copy_elided_lets` (`lowering_core.rs`) used `hir_expr_is_place`, which also matched bare `val b = a` (`HirExprKind::Local`) and elided the copy separating two struct locals (`class_identity_kind_propagation` 2 failures). Narrowed to `Index | FieldAccess` so bare local-to-local bindings keep their `AggregateCopy`.
- **Verified free-count re-pins (MIR-checked, no double-free / use-after-free):** `struct_bind_local_release.rs` (`bind_captured` 0 → 2), `struct_param_copy_exit_free.rs` (`bound_captured` 0 → 2), and `closure_call_copy_free.rs` (5 tests) after concrete inferred lambda signatures (`fn(Memo) -> R`) made caller-side snapshots redundant with lambda entry copies.
- **Receipts (Windows x86-64):** `cargo check --profile dev -p simple-compiler --all-targets` and `-p simple-driver --all-targets` (all 82 integration test targets) both 0 errors; `class_identity_kind_propagation` 32/32, `for_loop_struct_copy_elision` 2/2, `returned_struct_arg_temp_free` 15/15, `returned_struct_free` 15/15, `struct_bind_local_release` 9/9, `struct_param_copy_exit_free` 11/11, `closure_call_copy_free` 7/7; `run_mode_tests` 4/4 and `file_execution_options` 2/2 PASS. Pre-existing Windows-only `simple-driver --lib` failures (10: condvar timing under load, worktree `.git`-file root lookup, mtime granularity, `.exe` suffix assumption, env-var race) left untouched as unrelated.

### Follow-up tracker reconciliation — 2026-12-12 (`work/subsystem1-jit-followups-20261212`, off `02d80ac3b51`)

| ID | Disposition | Evidence |
|---|---|---|
| `jit_error_paths_followups_2026-12-03` (P2) | Closed as `fixed` (all 15 items already resolved on `release/1.0.0` by PRs #13970, #14010, #14018, #14043, #14055, #14102 + item 5 Stage-3 check; header text saying items 1 and 13–14 stayed open was stale) | New `test/01_unit/compiler/jit_parity/jit_error_paths_followups_spec.spl` 4/4 PASS on interpreter + strict Cranelift JIT (Windows x86-64), `jit_error_paths_repro_spec.spl` 1/1, `jit_error_paths_prevention_spec.spl` 2/2; `check-bug-status-consistency.shs` PASS (3148 docs); sealed shard `doc/08_tracking/bug/db/jit_error_paths_followups_2026-12-03.sdn` |

### Reconciled register summary (at `0544e3041d9`, after PR #16250)

Counted directly from `doc/08_tracking/bug/{bug_db.sdn,db/*.sdn}` and `doc/08_tracking/todo/todo_db.sdn` across all 80 planned IDs:
- **Resolved / verification-pending: 47 of 80** — P2 bugs 25/33 (1 `closed`, 1 `fixed`, 23 `verification_pending`), P3 bugs 14/29 (2 `closed`, 12 `verification_pending`), P3 TODOs 8/18 (7 `closed` in `todo_db.sdn`, `#1125` closed and pruned). **42** were landed by this plan's lanes (26 merged PRs: 24 for Batches 1–6 + regression sweep #16245 + JIT follow-up closure #16250, plus 1 newly filed P2 `seed_interp_mixed_int_float_equality_false_2026-12-11` fixed); **5** were resolved by concurrent lanes on `release/1.0.0` (3 P3 parser rulings, TODOs `#1134`/`#1135`).
- **Remaining open: 33** — 8 P2 bugs, 15 P3 bugs, 10 P3 TODOs, all in the four external/decision-gated categories listed above (LLVM/`llvm-config` or Stage-3/4 bootstrap host, owner semantics/ABI rulings, repo-wide codemods/migrations, or unimplemented features requiring user requirement selection).
