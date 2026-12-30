# Non-Closed Essential Bugs — 2026-12-24

- **Base:** `ormastes/simple` `release/1.0.0` @ `25d8b366cb2` (`2026-12-24T10:25:37+09:00`)
- **Source set:** 238 essential bugs of `p3_p4_sdk_important_bugs_fix_plan_2026-12-23.md` (SDK ∪ Phase 3/4 ∪ P0/P1/Important).
- **Non-closed:** **214** of 238 (closed 24).
- **Generated** from `doc/08_tracking/bug/db/*.sdn` (`bugs_active` status/severity, `bug_scope_selectors`, `bug_classification.component_id`).
- **Needs** column: `Host (E1)`/`Host+Bootstrap (E2)` per `essential_easy_fix_bugs_2026-12-24.md`; other rows are derived from scope selectors (`stage1-4`→Bootstrap, `windows/macos/freebsd`→Other OS, `qemu/simpleos`→QEMU, workflow file→CI/release, none→Host). `Host` on a `verification_pending` row means no selector demands another environment; it still requires real reproducer/prevention evidence.

## Summary

| Status | Important | P0 | P1 | P2 | P3 | P4 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| verification_pending |  | 6 | 108 | 38 | 35 |  | 187 |
| open | 1 |  | 12 | 7 | 6 |  | 26 |
| in_progress |  |  | 1 |  |  |  | 1 |

| Needs | in_progress | open | verification_pending | Total |
|---|---:|---:|---:|---:|
| Bootstrap |  | 10 | 116 | 126 |
| CI/release |  | 2 | 2 | 4 |
| Host |  | 1 | 35 | 36 |
| Host (E1) | 1 | 5 |  | 6 |
| Host+Bootstrap (E2) |  | 5 |  | 5 |
| Other OS |  | 2 | 31 | 33 |
| QEMU |  | 1 | 3 | 4 |

## verification_pending (187)

| Pri | Needs | Bug id | Component | Title |
|---|---|---|---|---|
| P0 | Bootstrap | `stage3_bootstrap_closure_mir_lowering_retention_2026_10_20` | compiler.mir | Stage 3 bootstrap-fixed closure MIR lowering retains ~36 MB per module (13 GB -> 53 GB over 1100 modules) \| 2 |
| P0 | Bootstrap | `stage3_current_source_hir_rss_termination_2026_08_14` | compiler.hir | Current-source Stage 3 enum payload closure breaks reentrant keys before recursive descent \| 2026-11-07 v-p0: |
| P0 | Bootstrap | `stage3_hir_contract_model_partial_integration_2026_08_14` | compiler.hir | Stage 3 HIR contract model was only partially integrated \| 2026-11-07 v-p0: acceptance is a fresh Stage 3 bui |
| P0 | Host | `isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12` | compiler.mir | Isolated-thread raw worker argument heuristic is test-order dependent (flaky) |
| P0 | Host | `native_array_alloc_failure_silent_short_array_rc78_2026-12-23` |  | Native rc.78: a failed array allocation gives an empty array and a failed growth drops pushes, silently |
| P0 | Other OS | `stage3_macos_full_graph_hir_sigsegv_2026_09_21` | compiler.hir | macOS Stage3 full-graph HIR crashes with SIGSEGV after 104 of 848 modules |
| P1 | Bootstrap | `build11_stage3_compile_context_corruption_2026-08-14` | compiler.driver | Stage3 context tuple/reinstall hypothesis requires admitted native verification; queued source repairs landed |
| P1 | Bootstrap | `caret_cs_host_provider_exports_2026_10_11` | core_lib.io | CS host provider aliases and missing sleep owner |
| P1 | Bootstrap | `cli_closure_required_field_init_omitted_2026-12-12` | toolchain.cli | Stage 2 compiler_cli_build: E_ATTR_REQUIRED_UNINIT at constructions omitting required fields (2882 modules blo |
| P1 | Bootstrap | `cold_hir_diagnostic_helper_closure_2026_10_11` | toolchain.cli | Extracted cold-HIR diagnostic omits helper closure and uses stale oracle |
| P1 | Bootstrap | `compile_target_profile_optimization_coupling_2026_11_14` | compiler.driver | Optimization silently selects release and managed phases lack normalized target profile identity |
| P1 | Bootstrap | `compiler_cli_native_build_worker_spab_decode_rss_2026-12-17` | compiler.frontend | Compiler-CLI native-build worker hits 5.5 GiB: seed-built .spab round-trip decode retains GBs per module in th |
| P1 | Bootstrap | `entry_closure_substring_policy_probe_misdetect_selfhosted_2026-11-13` | compiler.driver | Stage-2 matrix 2026-11-13 (pin 47e28950755a): compiler_cli_build 241 phase-3 'missing module surface' errors / |
| P1 | Bootstrap | `full_cli_phase3_root_process_exceeds_50g_during_hir_readoption_2026-11-22` | compiler.driver | Full-CLI Phase 3 root process exceeds 50G during HIR re-adoption (OOM rc=137 at 3667/4139) |
| P1 | Bootstrap | `gui_8k_native_renderer_artifact_build_timeout_2026-08-13` | apps.gui | Native renderer artifact build exceeds 30s bound so 8K/80 GUI rows report |
| P1 | Bootstrap | `hir_phase_rss_slope_retained_bodies_2026-11-19` | compiler.driver | HIR phase RSS grows ~6 MiB per module at scale (compiler_cli_build exit 88) |
| P1 | Bootstrap | `hir_semantic_pass_scope_dangling_hirtype_2026-11-24` | compiler.driver | HIR semantic pass transient scope: E-HIR-VISIT-UNHANDLED with `<unknown>` HirTypeKind (2026-11-24) |
| P1 | Bootstrap | `hir_worker_prologue_exceeds_internal_timeout_2026-11-20` | compiler.driver | Profile HIR workers re-parse the whole closure and exceed the 1800 s internal timeout |
| P1 | Bootstrap | `indexed_char_to_i64_silent_zero_family_2026-08-10` | compiler.hir | ADR-005 (PR #6249) seed slice: rt_string_to_digit returns Option never 0 (JIT symbol tables), byte_len in inte |
| P1 | Bootstrap | `item5_native_object_resource_growth_2026_10_14` | compiler.driver | Native object collection exceeds diagnostic memory reserve |
| P1 | Bootstrap | `item5_phase3_early_mir_crash_2026_10_14` | compiler.mir | Phase3 compiler crashes in early MIR after zero unresolved generic calls |
| P1 | Bootstrap | `jit_class_mutation_drop_characterization_2026-07-04` | compiler.backend | Mutations to class instances read out of an array are silently dropped in interpret mode |
| P1 | Bootstrap | `library_unit_activation_spec_exceeds_6gib_2026-12-12` | compiler.driver | Self-hosted library-unit activation spec exceeds the 6 GiB memory budget |
| P1 | Bootstrap | `mir_enum_payload_inline_none_lowered_as_nil_2026-11-10` | compiler.mir | stage2 native: inline None payload arg reaches MIR as NilLit, rejected as nil outside unsafe |
| P1 | Bootstrap | `native_build_fabricates_weak_stub_for_unimplemented_extern_2026-08-18` | linker | native-build fabricates a WEAK stub for an unimplemented extern fn which returns garbage at runtime — and th |
| P1 | Bootstrap | `native_build_tree_rss_no_default_budget_2026-12-16` | compiler.driver | native-build worker pools have no default whole-tree RSS budget and price a worker by its wrapper: --threads=4 |
| P1 | Bootstrap | `native_decoded_hir_functions_dict_listed_key_reads_absent_2026-12-12` | compiler.driver | Native Stage 2: a decoded import's Dict<SymbolId,HirFunction> lists a key in keys() that functions[key] / get( |
| P1 | Bootstrap | `native_generic_body_operator_on_tagged_words_2026-12-23` | compiler.mir | An operator inside a generic body computes on the boxes in native code |
| P1 | Bootstrap | `native_generic_struct_getter_int_field_zero_2026-12-23` | compiler.mir | A bare T field of a generic struct: raw word stored, tagged word read |
| P1 | Bootstrap | `option_pattern_accepted_on_non_option_scrutinee_2026-07-27` | compiler.types | Some(_) patterns and .unwrap_or are silently accepted on non-Option values; engines disa |
| P1 | Bootstrap | `p4b_spec_run_sigsegv_invalid_array_handle_p4b_diagnostic_2026-12-16` | interpreter.module_context | P4b hand-linked binary SIGSEGVs on 21 of 25 cs/cso/scv specs |
| P1 | Bootstrap | `per_file_worker_rss_runaway_stage2_producer_2026-12-17` | compiler.driver | Per-file unit worker grows past any memory cap right after unit picked on the seed-built Stage 2 producer (adv |
| P1 | Bootstrap | `phase2_candidate_native_smokes_access_violation_2026_11_02` | compiler.mir | Phase 2 candidate fails Hello and variable native smokes before execution \| 2026-11-06 p1all: s3_fable46 copy |
| P1 | Bootstrap | `phase2_matrix_hir_cache_decode_refusal_missing_module_surface_2026-11-12` | compiler.driver | Root cause fixed by PR #8728 (see stage2_native_hir_cache_selfcheck_enum_wire_decode_2026-11-12): enum_wire rt |
| P1 | Bootstrap | `placeholder_lambda_as_fn_param_callback_unevaluated_2026-07-20` | compiler.frontend | Placeholder lambda (_1 + 1) passed to a user free-function param is never invoked |
| P1 | Bootstrap | `pure_transient_scope_reused_array_address_2026-12-13` | runtime.memory | Pure transient scope swept a live replacement array at a reused address |
| P1 | Bootstrap | `release_stage2_parse_rss_jump_7gb_2026-12-14` | toolchain.bootstrap_seed | Release Stage 2 parse phase RSS jumps 0.4 GB to 6.8 GB on a small spec (seed copy planner 3655970d9da copied t |
| P1 | Bootstrap | `release_stage2_per_call_rss_slope_2026-12-14` | compiler.backend | Release Stage 2 interpreter keeps ~440-550 never-freed allocations per function call (site-J entry copies; rel |
| P1 | Bootstrap | `s3_selfbuild_stale_surface_index_impls_backend_2026-11-07` | compiler.hir | Stage-3 self-build (s3_fable61) HIR: stale surface index [impls] on backend type_mapper/codegen_types; blocks  |
| P1 | Bootstrap | `scv_chunk_publication_concurrent_reader_2026-10-05` | compiler.driver | SCV final chunk names become visible before complete publication; fix 1862b7d3198 66abb79ba6c, native smoke pe |
| P1 | Bootstrap | `seed_emit_object_superlinear_hang_large_module_2026-07-20` | compiler.backend | native-build --emit-object never emits IR for a 479-fn module; runs killed at 1h, 3h and 6 |
| P1 | Bootstrap | `seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28` | toolchain.bootstrap_seed | Seed: a free fn byte_len in the closure hijacks every text.byte_len(); Stage 2 cold SCV admission refused on a |
| P1 | Bootstrap | `seed_parser_anonymous_fn_same_line_closer_leaks_indent_2026-11-07` | compiler.frontend | Rust anonymous fn same-line closer leaks owned indentation |
| P1 | Bootstrap | `selfhosted_float_pow_answers_one_2026-12-23` | runtime.abi_sffi | Self-hosted compiler: ** on floats answers 1.0, because the runtime archive replaces pow of libm |
| P1 | Bootstrap | `selfhosted_hir_interp_narrow_cast_store_keeps_wide_2026-12-22` | compiler.backend | Self-hosted HIR interpreter: a narrow cast or store keeps the wide value |
| P1 | Bootstrap | `selfhosted_method_overload_runs_last_definition_2026-12-23` | compiler.frontend | Two methods of one name on a type: every lane runs one of them for both calls |
| P1 | Bootstrap | `selfhosted_signed_narrow_int_no_wrap_2026-12-22` | compiler.mir | Self-hosted compiler: signed narrow integer arithmetic does not wrap at its width |
| P1 | Bootstrap | `selfhosted_u64_shift_right_sign_fills_2026-12-22` | compiler.mir | Self-hosted compiler: >> of a u64 fills with the sign bit |
| P1 | Bootstrap | `shard_worker_fallback_import_hir_relowered_2026-12-16` | compiler.driver | Per-file shard workers re-lower every source-loaded (tldr-fallback) import from source: HIR cache key is per-u |
| P1 | Bootstrap | `simpleos_ci_stage2_matrix_refused_whole_program_2026-12-22` |  | SimpleOS CI Stage 2 tool rows are refused because SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1 disables the only one-worke |
| P1 | Bootstrap | `stage2_bootstrap_worker_k1_composition_unbound_2026-11-25` | compiler.driver | Stage-2 bootstrap binary binds the K1 stub in native-build workers (PLUG-E-TABLE) |
| P1 | Bootstrap | `stage2_cache_reuse_sealed_hir_ledger_2026-10-12` | compiler.driver | Stage2 cache reuse lane blocked by admission seal ordering (2026-10-12) |
| P1 | Bootstrap | `stage2_cli_build_file_worker_silent_exit_2026-12-06` | compiler.driver | Stage 2 matrix compiler_cli_build: file-worker pool owner exits 1 with no error text after its first 64-module |
| P1 | Bootstrap | `stage2_dotq_presence_value_is_nil_sentinel_2026-11-03` | compiler.mir | Stage2 MIR fix 2026-11-06: lower_expr_for_slot bool-slot rule (mir_lowering_stmts.spl) routes ExistsCheck into |
| P1 | Bootstrap | `stage2_generic_tail_unwrap_reboxes_record_2026-11-19` | compiler.mir | Erased generic -> T tail .unwrap() int-boxes record payloads via rt_value_int_wide (ROOT-FIXED+STAGE2-GATED pa |
| P1 | Bootstrap | `stage2_if_val_text_option_transport_tls_end_2026-11-04` | compiler.mir | Frozen stage2 binds Option box instead of text payload in if val dict.get(k), causing _tls_end AV in result_er |
| P1 | Bootstrap | `stage2_inline_env_get_boxed_extern_abi_2026-11-03` | compiler.backend | Re-scoped 2026-11-07: not inlining -- MirToLlvm aliased a bare env_get callee to @rt_env_get with one boxed wo |
| P1 | Bootstrap | `stage2_lexer_per_token_lexer_copy_quadratic_parse_rss_2026-12-16` | toolchain.bootstrap_seed | Stage 2 parser copies the whole CoreLexer source_chars array per token (seed value-struct store copy), quadrat |
| P1 | Bootstrap | `stage2_lexer_snapshot_restore_copy_quadratic_parse_rss_2026-12-20` | compiler.frontend.lexer | Stage 2 lexer snapshot rollback copies the whole CoreLexer source_chars array, quadratic parse RSS (full-CLI S |
| P1 | Bootstrap | `stage2_nvfs_posix_driver_dbfs_namespace_and_lambda_slot_mir_2026-12-17` | core_lib.fs_driver | Stage 2 MIR fails on nvfs_posix_driver due to missing dbfs_driver namespace_io methods and capturing closures |
| P1 | Bootstrap | `stage2_unit_mode_float_text_doc_generator_2026-12-17` | compiler.types | Stage 2 test_runner_build fails E-TYPE-FLOAT-TEXT on app.test_runner.nogc_sync_mut.doc_generator only inside a |
| P1 | Bootstrap | `stage2_untyped_receiver_builtin_methods_2026-11-07` | compiler.mir | Stage 2 MIR rejects text parse_i64/parse_float aliases, f64 sqrt, and round on a reassigned numeric var; plus  |
| P1 | Bootstrap | `stage2_whole_program_mir_memory_growth_2026-11-01` | compiler.driver | Stage2 native_compile grows 35->66 GB: dynload mode yields output format Both, which disables staged codegen a |
| P1 | Bootstrap | `stage3_closure_loop_rss_growth_after_provider_feed_2026_10_20` | compiler.mir | Stage 3 closure loop RSS grows 20-36 MB per module with the provider feed (52 GiB cap nearly exhausted) |
| P1 | Bootstrap | `stage3_lookup_or_invalid_returns_unrelated_symbol_id_2026-08-18` | compiler.hir | Stage 3: lookup_or_invalid(name) returns the id of an UNRELATED symbol (2026-08-18) |
| P1 | Bootstrap | `stage3_numeric_interpolation_slot_corruption_2026-08-13` | compiler.backend | Numeric interpolation of rt_heap_registry_count overwrites the ast_gen_harden_slot array |
| P1 | Bootstrap | `stage3_parse_stalls_at_tail_43_files_2026-08-17` | compiler.frontend | Stage-3 parse costs >547s on its last 43 files (superlinear, not a hang) |
| P1 | Bootstrap | `stage3_selfhost_vtable_field_offset_relro_segv_2026-08-06` | toolchain.bootstrap_seed | Cross-module field read on vtable-bearing class uses wrong offset and writes into RELRO |
| P1 | Bootstrap | `text_index_char_compiler_codegen_switch_held_2026-11-03` | compiler.mir | Held until phase 3 passes: pure-Simple compiler MIR/codegen switch so text[i] yields char (stage2 compiles the |
| P1 | Bootstrap | `trace_case_events_mode_unconditionally_refused_blocks_bug_closure_2026_12_12` | testing.test_runner | Test runner refuses SIMPLE_TRACE_CASE_EVENTS=1 unconditionally, so no TestDB run carries trace case events and |
| P1 | Bootstrap | `web_showcase_vector_font_evidence_style_budget_truncation_2026-08-01` | apps.browser | CSS style pass truncates on wall-clock budget so the vector-font marker node keeps |
| P1 | CI/release | `linux_bootstrap_llvm18_vs_llvm23_authority_2026_10_12` | infrastructure.ci | Linux native bootstrap LLVM18 conflicts with LLVM23 authority |
| P1 | CI/release | `phase_ladder_linux_runner_lost_unseen_log_block_2026-12-16` | infrastructure.ci | Phase Ladder linux-x86_64 rung loses its hosted runner; log ends one 2 MiB block early so the cause is unseen |
| P1 | Host | `bootstrap_intensive_acceptance_harness_fabricated_evidence_2026-12-01` | testing.sspec | Bootstrap intensive acceptance harness fabricates all36 acceptance criteria |
| P1 | Host | `bootstrap_scv_literal_brace_source_identity_2026_10_12` | toolchain.scv | SCV guard rejects literal tracked brace filenames \| 2026-11-05: winboot sweep: brace alphabet at BootstrapPro |
| P1 | Host | `cache_authority_fixture_roots_nonportable_2026_12_01` | testing.spipe | Cache authority test roots are nonportable and RR fixture hides first persistence failure |
| P1 | Host | `check_command_rejects_every_file_cold_hir_mismatch_2026-12-23` |  | simple check on the self-hosted compiler rejects every file with cold-hir-module-source-mismatch |
| P1 | Host | `check_token_text_interner_survives_file_scope_teardown_2026-11-07` | toolchain.cli | Checker token text interner retains reclaimed file-scope text |
| P1 | Host | `core_c_archive_failure_diagnostics_2026_10_12` | compiler.native_project | Bootstrap core-C archive failures lose actionable diagnostics |
| P1 | Host | `devhub_secured_db_key_session_open_failure_2026_10_27` | compiler.backend | DevHub secured messenger DB: key-session open fixed by ace3ef1d00b/93a08ab43ab (native_to_i64_compound_receive |
| P1 | Host | `interpreter_index_store_leaves_unknown_value_rc71_2026-12-13` | interpreter.eval | rc.71 interpreter index store leaves a non-integer slot (prints <unknown>; invalid operands for +/-/<=/>=) |
| P1 | Host | `leak_check_missing_canonical_provider_imports_2026_10_12` | compiler.tools | Leak-check consumers lack canonical declaring-provider imports |
| P1 | Host | `llvm_constants_lost_ret_zero_2026_08_01` |  | Flat-bootstrap native SSA alloca rewrite loses definitions and stores through tuple-shaped rewrite results |
| P1 | Host | `mcp_native_array_extend_2026_10_12` | compiler | Native array extend unresolved in MCP |
| P1 | Host | `mcp_native_score_conversion_2026_10_12` | compiler | Native score to_int unresolved in MCP |
| P1 | Host | `mcp_score_tagged_text_local_provenance_2026_10_12` | toolchain.bootstrap_seed | Native MCP score formatter converts tagged text local as integer |
| P1 | Host | `mir_dict_read_bare_struct_provenance_2026-11-07` | compiler.mir | Stage2 MIR: dict/global struct value provenance registered the bare struct name (mir_struct_symbol_name), so D |
| P1 | Host | `native_build_one_worker_pool_oom_14_modules_6gb_2026-12-16` | toolchain.cli | native-build one-worker pool is OOM-killed at 6 GB on a 14-module closure |
| P1 | Host | `native_rt_alloc_null_unchecked_before_field_store_rc78_2026-12-23` |  | Native rc.78: object construction stores through rt_alloc's result without a null check (SIGSEGV at address 0  |
| P1 | Host | `native_script_main_toplevel_state_split_2026-12-22` |  | Native script without fn main: top-level initialisers run twice and main keeps its own copy of each var |
| P1 | Host | `native_u64_array_store_ge_2pow60_leaks_box_2026-12-23` |  | Native rc.78: storing a u64 >= 2^60 into a [u64] allocates a heap box that is never freed |
| P1 | Host | `p3a_k1_composition_symbols_keep_composition_path_prefix_2026-11-30` | compiler.driver | P3a names K1 composition symbols after file path instead of overlaid module |
| P1 | Host | `phase2_crc32_i64_width_spill_2026_10_27` |  | Pinned Phase 2 CRC32 i64 boundary retains unexpected high bits |
| P1 | Host | `release_linux_seed_link_undefined_process_bridge_symbols_2026_11_08` | toolchain.bootstrap_seed | Linux bootstrap Rust seed fails to link on release/1.0.0: five process-bridge symbols owned by runtime_process |
| P1 | Host | `seed_efa9a1b_native_build_threads2_oom_6gb_2026-12-15` | compiler.driver | Seed efa9a1b native-build --threads 2 of a one-module fixture is OOM-killed at the 6 GB cap |
| P1 | Host | `simpleos_x86_64_self_hosted_kernel_link_refused_2026-12-23` |  | Self-hosted compiler cannot link x86_64 SimpleOS kernels |
| P1 | Host | `starfive_check_deployed_simple_segv_2026-08-15` | compiler.driver | Deployed simple check segfaults on StarFive implementation files |
| P1 | Other OS | `ci_stage2_native_build_one_file_fails_windows_msvc_and_linux_2026-12-21` | infrastructure.ci | Strict bootstrap Stage 2 native-build aborts on 1 failing file (Windows MSVC + Linux x86_64) and Stage 2 compi |
| P1 | Other OS | `deployed_selfhost_env_set_miscompile_segv_2026-07-14` | compiler.backend | Tracked release/ pure-Simple CLI SIGSEGVs in setenv: rt_env_set gets a boxed int as char* |
| P1 | Other OS | `nativeall_process_capture_tuple_provider_missing_2026_11_06` | core_lib.sffi | Nativeall lacks the process capture tuple export and consumer does not release result blocks |
| P1 | Other OS | `os_crypto_native_failures_2026_10_31` | core_lib.crypto | OS crypto AES-128 GCM and X25519 fail natively and AES-256 GCM cannot link |
| P1 | Other OS | `phase2_one_thread_mir_admission_frontend_share_2026-12-15` | toolchain.bootstrap_seed | one-build-thread Phase 2 remedy refuses every MIR shard row: Windows two-pass frontend share (3 GB) used as MI |
| P1 | Other OS | `process_session_enumeration_errors_report_empty_2026_11_15` | runtime.process | Session enumeration discards inspection errors and can report an empty session |
| P1 | Other OS | `s3_parse_selected_result_freed_by_transient_scope_2026-11-02` | compiler.driver | Stage3 parse_full_frontend_selected_v1 returns a Result whose discriminant is neither Ok nor Err after the tra |
| P1 | Other OS | `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16` | testing.spec_runtime | bin/simple run <any spec> fails with 'invalid operands for >=' after the describe header on Windows msvc binar |
| P1 | Other OS | `smf_aarch64_elf_relocations_dropped_2026-11-13` | toolchain.bootstrap_seed | Every compiled .smf crashes on aarch64 Linux (SIGBUS on print(\hi\")): object_parser map_relocation_type dropp |
| P1 | Other OS | `stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16` | toolchain.bootstrap_seed | Stage 2 matrix compiler_cli_build on 24 GB macOS arm64: single HIR shard worker ends CRASH exit=-1 near 3600 s |
| P1 | Other OS | `stage3_scv_inventory_noncanonical_2026_09_20` | compiler.driver | Stage 3 SCV source inventory is noncanonical on admitted FreeBSD Stage 2 compiler |
| P1 | Other OS | `win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16` | runtime | Windows has no process observation V4 provider (capabilities stub bits=0 ENOTSUP), so the HIR warm-up pool is  |
| P1 | Other OS | `windows_core_http_client_unavailable_2026_10_27` | runtime.abi_sffi | Windows core runtime native HTTP client provider is unavailable \| 2026-11-05: winboot sweep: rt_http_winhttp_ |
| P1 | Other OS | `windows_production_dynamic_backend_provider_incomplete_2026-10-05` | runtime.abi_sffi | Windows production dynamic backend providers are incomplete \| 2026-12-18: Simple-side admission/targets_wire  |
| P1 | Other OS | `windows_stage4_compiler_backfill_capsule_missing_2026-12-15` | compiler.backend | Windows P4 Stage-4 link fails: no compiler backfill capsule producer for target OS windows |
| P1 | QEMU | `llvm_import_path_mangling_os_prefix_mismatch_2026-06-15` | toolchain.bootstrap_seed | rv64 cross-module calls reference os__kernel__ names while definitions emit bare/weak symbols, link fails |
| P1 | QEMU | `self_hosted_simpleos_target_native_build_crash_2026-07-11` | toolchain.cli | native-build --target x86_64-unknown-simpleos dumps core before writing any cache file or |
| P2 | Bootstrap | `a174_named_enum_payload_owner_2026_10_16` | compiler.hir | retain-declared-owner-through-positional-payloads |
| P2 | Bootstrap | `backend_interpreter_symbol_type_unresolved_monomorphize_2026-08-11` | compiler.hir | backend/interpreter.spl `unresolved type: Symbol` at stage4 native-build |
| P2 | Bootstrap | `check_run_diagnostics_help_text_and_type_check_gaps_2026-07-20` | toolchain.cli | `simple check` misses help: annotations and does not detect type mismatches at all |
| P2 | Bootstrap | `class_field_array_dict_bracket_reads_native_unsafe_2026-11-06` | compiler.mir | 209 class-field array-valued Dict bracket reads in src/compiler (native mis-read class) |
| P2 | Bootstrap | `compiler_driver_v1_bootstrap_activation_blocked_on_callable_loader_2026-08-14` | toolchain.bootstrap_seed | CompilerDriverV1 activation blocked on a callable provider loader |
| P2 | Bootstrap | `credential_kdf_multi_derivation_spec_aborts_runner_2026-08-08` | core_lib.crypto | Multi-derivation bcrypt KDF spec aborts test child rc=255 with no verdict |
| P2 | Bootstrap | `f27_manual_continuation_riscv_formal_overlay_workaround_2026-11-22` | core_lib | Workaround: f27 manual continuation of 10 modules using release riscv_formal.spl overlay (split-brain bare imp |
| P2 | Bootstrap | `first_object_latency_stage2_2026-11-01` | toolchain.cli | First native object shard fan-out clamp (native_build_shard_count_for_closure_v1) implemented and verified; pr |
| P2 | Bootstrap | `hir_shard_worker_env_allowlist_silent_inprocess_fallback_2026-11-22` | compiler.driver | HIR shard worker env allowlist silently degrades to in-process HIR |
| P2 | Bootstrap | `interp_private_names_selfhost_check_2026-11-09` | compiler.hir | RESCOPED 2026-12-16: self-hosted HIR glob import (use m.*) bound private fns of other-directory modules even u |
| P2 | Bootstrap | `interpreter_eval_access_calls_drifted_duplicate_definitions_2026-08-11` | interpreter.eval | Ten drifted duplicate interpreter fn definitions exist and the STALE copies win name resolution |
| P2 | Bootstrap | `len_bounded_byte_scanners_non_ascii_2026_11_14` | core_lib.text | len()-bounded byte scanners truncate non-ASCII text (2026-11-14) |
| P2 | Bootstrap | `native_build_shard_timeout_reported_as_crash_2026_11_11` | compiler.driver | native-build shard worker killed at --timeout deadline is reported as CRASH |
| P2 | Bootstrap | `native_by_value_array_param_push_copy_retained_2026-12-10` | compiler.mir | Native: pushing to a by-value array parameter copies the whole array and the superseded copies are not release |
| P2 | Bootstrap | `native_text_scalar_validation_failure_2026_10_18` | compiler.mir | use-existing-pure-utf8-owners-for-scalar-validation |
| P2 | Bootstrap | `native_theme_package_aggregate_return_nil_2026-07-24` | compiler.driver | Native theme-package aggregate return value comes back nil in theme_sync compile-to-spl |
| P2 | Bootstrap | `native_zero_arg_method_receiver_not_marshalled_2026-07-19` | compiler.backend | Zero-arg method call reads wrong object or nil receiver (cr2=0) in Engine2D._draw_font_b |
| P2 | Bootstrap | `optional_try_nominal_owner_missing_2026_10_21` | compiler.mir | Keep the declared table owner until rebuilt Try metadata recovery is qualified |
| P2 | Bootstrap | `p4b_cso_03_tui_geometry_exceeds_6gb_p4b_diagnostic_2026-12-16` | interpreter.module_context | P4b cso_03 TUI geometry spec exceeds 6 GB cap |
| P2 | Bootstrap | `riscv_gate_evidence_seed_attributed_bin_release_clobbered_2026-07-27` | infrastructure.ci | Every RISC-V gate result is attributed to bin/release/<triple>/simple which is a Rust seed, not self-hosted —  |
| P2 | Bootstrap | `seed_interp_local_to_i64_unwrap_shifts_by_tag_2026_11_09` | toolchain.bootstrap_seed | Seed interpreter: x! on a local holding text.to_i64() yields value>>3 (\20672\".to_i64() then ! = 2584); same  |
| P2 | Bootstrap | `simple_check_diagnostics_contract_raw_parser_error_not_stable_format_2026-07-20` | toolchain.cli | simple check prints raw legacy parser text instead of error[Exxxx]; all 10 contract exa... |
| P2 | Bootstrap | `spec_child_processes_ignore_execution_mode_parity_specs_compare_jit_to_jit_2026_12_12` | testing.test_runner | Inside simple test, child processes spawned by a spec do not see SIMPLE_EXECUTION_MODE (env_set_process/env_se |
| P2 | Bootstrap | `stage3_hir_cache_direct_route_misses_sharded_entries_2026_10_20` | compiler.driver | Stage 3 HIR cache: direct route misses every entry the sharded route stored |
| P2 | Bootstrap | `stage4_post_hir_corrupt_module_runaway_2026-08-02` | compiler.driver | Stage4 post-HIR pass loops unbounded on a corrupt module instead of aborting |
| P2 | Bootstrap | `stage4_resume_from_admitted_gap_2026-08-14` | toolchain.bootstrap_seed | Stage4 cannot continue from an already-admitted resumed Stage 3 artifact |
| P2 | Bootstrap | `system_cover_gate_reports_791_legacy_feature_specs_as_failures_2026-08-04` | testing.test_runner | @cover gate marks 791 un-annotated test/03_system/feature specs as FAILURES not skips |
| P2 | Host | `duplicate_check_eager_semantic_native_closure_2026-07-24` | compiler.driver | Native entry-closure pulls semantic/Ollama modules despite `use lazy`, failing link on |
| P2 | Host | `game_sdk_live_web_window_and_vulkan_present_2026-12-20` | app_lib.ui | Game2D.run() and Game3D.run() run in-memory bridge instead of live Simple Web window and Vulkan swapchain |
| P2 | Host | `seed_native_module_alias_constructor_2026-12-22` |  | Seed native: constructing a class through a module alias fails to build (Cranelift) or segfaults (LLVM) |
| P2 | Host | `seed_runtime_cache_misses_most_headers_2026-12-23` |  | The seed's core-C runtime cache does not see changes in about 100 included files |
| P2 | Other OS | `bootstrap_older_compiler_runtime_source_list_skew_2026-12-15` | toolchain.cli | Bootstrap stage compiler links a hardcoded runtime C list that can skew against a newer runtime tree (rt_packa |
| P2 | Other OS | `host_config_stage3_file_workers_zero_refused_2026-12-17` | infrastructure.ci | config/host/DESKTOP-VMF96U6.sdn pinned stage3_file_workers 0 (phased route), which bootstrap refuses as debug- |
| P2 | Other OS | `host_env_wsl_inherits_windows_host_config_2026-12-17` | infrastructure.ci | WSL distro shares the Windows hostname, so host-env.shs applied config/host/DESKTOP-VMF96U6.sdn (Windows-only  |
| P2 | Other OS | `stage3_resume_darwin_rss_cap_and_self_count_admission_traps_2026-11-13` | toolchain.bootstrap_seed | Stage-3 resume on macOS: hardcoded 6.5 GiB tree-RSS default (resume-stage3-from-admitted.sh) was below the who |
| P2 | Other OS | `test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07` | toolchain.test_runner | plain bin/simple.exe test on a 1-spec dir panics: test-runner: invalid MC/DC manifest contract (interpreter ro |
| P2 | Other OS | `windows_scv_inventory_cold_init_memory_2026-11-07` | toolchain.cli | native-build child JIT-loads the compiler closure from source: ~4.9 GB peak / ~125 s before SCV admission; SCV |
| P2 | QEMU | `simpleos_x64_ssh_live_banner_exchange_timeout_2026-06-29` | testing | OpenSSH times out during banner exchange against the guest sshd; serial shows rt-net |
| P3 | Bootstrap | `bootstrap_stage3_surface_driver_segfault_2026-08-12` | compiler.driver | Bug: admitted Stage2 segfaults while parsing the Stage3 driver surface |
| P3 | Bootstrap | `bootstrap_stage4_selfhost_parse_memory_blowup_2026-07-20` | compiler.frontend | Stage-4 self-host parse-phase memory blowup; native scale admission pending |
| P3 | Bootstrap | `deployed_simple_runtime_missing_blocks_mcdc_rt_hal_2026-08-25` | runtime.abi_sffi | blocked (no admitted Stage 3/4 binary): Deployed Simple Runtime Missing Blocks MC/DC/RT-HAL Implementation |
| P3 | Bootstrap | `method_call_on_result_returns_garbage_sentinel_2026-09-06` | compiler.types | fix implemented: unknown method on Result is now a strict HIR lowering error (seed), inference error (30.types |
| P3 | Bootstrap | `nvme_gen_spec_exceeds_runner_budget_after_rescoring_2026-09-01` | testing.test_runner | Three nvme_gen_* specs exceed the test-runner per-file budget |
| P3 | Bootstrap | `p3_cold_hir_unresolved_public_interfaces_2026-10-05` | compiler.hir | Phase 3 cold HIR public interfaces remain unresolved (cold-hir-abi-unresolved:unresolved-inference) |
| P3 | Bootstrap | `return_type_result_mismatch_class_audit_2026-08-08` | compiler.types | FIXED (typed check pending): last 10 non-Result fns returning Ok/Err in src/compiler (effects, macro_contracts |
| P3 | Bootstrap | `semantic_live_execution_r100_scope_generation_mismatch_2026_12_12` | compiler.driver | semantic_live_execution_r100_v1_spec fails with ScopeGenerationMismatch once the CAS kind allow-list accepts i |
| P3 | Bootstrap | `simpleos_stage3_native_ast_mode_cache_segfault_2026-08-20` | compiler.driver | Stage 3 native compiler corrupts cross-file parser state |
| P3 | Bootstrap | `spkc_p3_authority_publication_atomic_journal_nonadmission_2026-08-26` | toolchain.packaging | SPKC P3 authority-publication atomic journal is non-admitted |
| P3 | Bootstrap | `stage3_driver_hir_lowering_spins_after_parse_fix_2026-09-21` | compiler.driver | Stage 3 makes no observable progress in driver HIR lowering once the parse phase passes |
| P3 | Bootstrap | `stage3_f030_final_parse_marker_rss_growth_2026-08-08` | compiler.driver | Stage 3 self-host at f030 stalls after its final parser-progress marker while RSS grows |
| P3 | Bootstrap | `stage3_mir_runtime_error_trace_segv_2026-08-15` | compiler.mir | Stage 3 MIR lowering SIGSEGV after RuntimeError call trace |
| P3 | Bootstrap | `stage3_mir_values_equal_segv_after_full_hir_2026-08-25` | compiler.mir | Stage 3 self-host SIGSEGV while lowering `values_equal` after full HIR |
| P3 | Bootstrap | `stage3_phase2_surface_stall_after_huffman_46gb_2026-09-14` | compiler.hir | Linux S3-1: Stage-2-native `bootstrap_main.spl` build hangs after the surface phase completes — seed interpret |
| P3 | Bootstrap | `stage3_post_parse_surface_window_has_no_receipts_2026-08-17` | compiler.driver | Stage 3: the post-parse module-surface window emits no progress receipts |
| P3 | Bootstrap | `stage3_scv_inventory_noncanonical_and_stage2_struct_push_segv_2026-09-20` | toolchain.scv | Stage 3 SCV inventory noncanonical; stage 2 compiler SEGV on struct push |
| P3 | Bootstrap | `stage3_worker_reaped_silently_in_hir_typecheck_2026-09-05` | compiler.driver | Stage-3 worker dies silently in phase 3, and it is NOT an OOM |
| P3 | Bootstrap | `stage4_bootstrap_receipt_planner_unavailable_2026-08-15` | compiler.driver | Stage 4 bootstrap receipt planner unavailable |
| P3 | Bootstrap | `stage4_deploy_timeout_blocks_release_path_guard_2026-07-08` | toolchain.cli | stage4 deploy timeout blocks direct release-path guard |
| P3 | Bootstrap | `std_suite_failures_are_unbuilt_features_2026-09-20` | core_lib | std suite unbuilt features: listed mock/spipe/treesitter/codegen/no_paren specs pass; perf_optimization_spec 5 |
| P3 | Host | `llvm_struct_receiver_guard_never_on_main_2026-12-22` | compiler.backend | llvm_struct_receiver_guard_spec tested a guard that never worked |
| P3 | Host | `seed_extern_drift_test_five_unregistered_2026-12-23` |  | Rust extern drift test is red: five externs with live callers are not registered in the seed interpreter |
| P3 | Host | `seed_jit_option_wrapper_per_call_not_released_2026-12-22` |  | Seed JIT: a None, flat f64? or i64? argument to an untyped parameter leaks its Option wrapper per call |
| P3 | Host | `seed_unreachable_format_spec_code_2026-12-23` |  | Rust seed: the code that formats a value by a spec has no source form that reaches it |
| P3 | Host | `simple_lint_ast_rules_unwired_2026-07-19` | developer_tools.compiler_tools | verification pending: production `simple lint` fires STUB002/COLL001/W0406/W0407 end to end on a fresh seed; S |
| P3 | Other OS | `bootstrap_macos_blocked_seed_compile_and_linux_only_stage3_authority_2026-09-06` | toolchain.bootstrap_seed | macOS bootstrap blocked at origin/main: seed compile break + Linux-only Stage-3 authority lib (2026-09-06) |
| P3 | Other OS | `compatibility_aliases_retained_unreachable_targets_2026-07-19` | compiler.linker | Alias _stubs.o section retention: ELF fixed, Mach-O/COFF still pending |
| P3 | Other OS | `hir_worker_12gb_rss_and_silent_kb_override_2026-12-13` | toolchain.cli | [performance] HIR worker priced 11.9 GiB (12,448,632 KiB) limits Phase 3b to 3 workers; SIMPLE_HIR_SHARD_WORKE |
| P3 | Other OS | `self_hosted_symbol_table_hirtype_garbage_at_rest_2026-08-31` | compiler.mir | Self-hosted Stage-2 corrupt HirType (disc=-1, kind raw 0) during MIR lowering — probable producer fixed by 2c8 |
| P3 | Other OS | `spm_windows_sdk_install_path_msvc_abi_gaps_2026-12-21` | app_lib.pkg | spm simple install --profile=sdk on Windows: no PATH update, MSVC ABI not auto-detected, no Windows bootstrap  |
| P3 | Other OS | `stage3_selfhost_zerokind_compile_specialized_template_release_macos_2026-09-05` | compiler.mir | Stage 3 self-host fails: E-MIR-TYPE-ZeroKind on `compile_specialized_template_release` scope-tail (macOS arm64 |
| P3 | Other OS | `std_bcrypt_hash_always_2a_prefix_2026-12-15` | core_lib.crypto | std.bcrypt format_hash always emits $2a$ and parse_hash ignores the version |
| P3 | Other OS | `windows_mcp_native_build_blocked_at_hir_entry_2026-09-01` | compiler.driver | Windows-only: at 32 workers main_dispatch.spl hir 284-348s (42s at --threads 4); sha1.spl:312 E1003 resolved i |
| P3 | Other OS | `wm_scene_web_lane_layout_scrambled_2026-07-03` | app_lib.ui | backdrop-filter blur unimplemented so WM glass shows sharp detail instead of frosted |

## open (26)

| Pri | Needs | Bug id | Component | Title |
|---|---|---|---|---|
| Important | Host (E1) | `ownership_flow_transfer_refinement_verification_2026-11-07` | compiler.hir | Ownership-flow model-to-Simple refinement verification remains open |
| P1 | Bootstrap | `stage2_cranelift_codegen_scope_default_off_2026-11-07` | compiler.backend | Stage 2 Cranelift native codegen keeps ~12 MiB per module (no collector): per-module transient scope was opt-i |
| P1 | Bootstrap | `stage2_native_build_codegen_worker_sigabrt_no_diagnostic_2026-11-12` | compiler.driver | Stage 2 native-build: codegen worker SIGABRT in batch 1 after closure growth, no diagnostic captured |
| P1 | CI/release | `release_stage1_native_build_worker_sigsegv_2026_10_20` | toolchain.bootstrap_seed | release.yml stage1 native-build worker SIGSEGVs before producing a binary (linux HIR worker, windows immediate |
| P1 | CI/release | `sdk_downloads_point_at_deleted_release_no_published_release_2026-12-21` |  | No published ormastes/simple release: simply downloads page and spm simple install --profile=sdk have nothing  |
| P1 | Host (E1) | `duplicate_public_symbols_differing_return_types_jit_misdispatch_2026-08-09` | core_lib.io | 373 co-compiled symbol collisions per spec run; identical-signature ones silently vacate |
| P1 | Host (E1) | `native_u8_array_oob_read_returns_zero_2026-12-23` |  | Native rc.78: an out-of-range [u8] read returns 0 and continues; a negative index counts from the end |
| P1 | Host (E1) | `optional_bool_condition_is_presence_when_compiled_2026-12-23` | toolchain.bootstrap_seed | A bool? used as a condition means present in compiled code and its value after an interpreted Dict.get |
| P1 | Host+Bootstrap (E2) | `caret_cs_jit_lane_never_frees_rss_growth_2026-11-14` |  | native AOT LLVM lane: the pure-Simple-compiled cs dashboard (cs_main.spl live loop) still leaks text/array/tup |
| P1 | Host+Bootstrap (E2) | `enum_bare_name_collision_registry_2026-08-01` | compiler.frontend | Deterministic lookup landed: #6183 (8c7d63e2c36) current-module-first enum lookup in pure-Simple interpreter + |
| P1 | Host+Bootstrap (E2) | `full_cli_unresolved_rt_cli_and_hosted_runtime_symbols_2026-11-30` |  | Full-CLI qualification blocker: rt_cli_* and hosted runtime symbols have no core-C definition |
| P1 | Host+Bootstrap (E2) | `mcp_native_source_form_gaps_2026_10_11` | compiler | MCP native StructLit extend aggregate map and float conversion gaps |
| P1 | Host+Bootstrap (E2) | `selfhosted_u64_divide_and_order_signed_2026-12-23` | compiler.backend | u64 / % < <= > >= are signed on the HIR interpreter, and a signed value against a u64 is ordered unsigned in n |
| P2 | Bootstrap | `app_launchers_no_admitted_runtime_aarch64_linux_2026_10_19` | toolchain.cli | ARM64 Linux launcher candidate paths pinned (spec 2/2 re-run 2026-11-26); seven-wrapper execution blocked: no  |
| P2 | Bootstrap | `stage4_full_cli_pure_runtime_provider_authority_missing_2026-12-14` | toolchain.cli | Canonical Stage 4 full CLI lacks a qualified pure-Simple runtime provider set |
| P2 | Host | `rc74_spk_runtime_missing_spl_cranelift_new_aot_module_config_v2_2026_12_12` | toolchain.packaging | The rc-1.0.0-rc.74 linux-aarch64 bootstrap SPK (GitHub release asset simple-bootstrap-1.0.0-rc.74-linux-aarch6 |
| P2 | Host (E1) | `char_literal_lexer_switch_staged_2026-11-03` | compiler.frontend | Staged lexer switch: single-quoted 'x' becomes char-only (ADR-005, user decision 2026-11-03); multi-scalar leg |
| P2 | Other OS | `bootstrap_portability_stale_owner_contracts_2026_10_12` | infrastructure.ci | Portability gate retains retired compiler source owners \| 2026-11-26: Linux x86_64 bootstrap_portability_owne |
| P2 | Other OS | `windows_p4_scv_admission_compiler_import_rss_2026_11_30` | toolchain.scv | Immutable P4 cold source admission exceeds1021s then compiler import parsing exceeds6GiB before ABI assertions |
| P2 | QEMU | `sosix_qemu_matrix_remaining_owners_2026-08-14` | infrastructure.ci | RV64/x86_32/ARM32 SOSIX QEMU rows lack an admitted Stage-4 runner so no exit-37 reap |
| P3 | Bootstrap | `full_cli_static_fast_path_link_closure_2026-09-03` | linker | Full CLI static fast path retains the product link closure |
| P3 | Bootstrap | `pure_simple_returned_object_scope_parity_2026-12-11` | compiler.mir | Verify pure-Simple returned-object lifetime across scope-control wrappers |
| P3 | Bootstrap | `simple_frontend_profile_runtime_unavailable_2026-09-03` | compiler.frontend | Tiny frontend profiling unavailable in admitted release runtime |
| P3 | Bootstrap | `stage3_no_gc_parse_hir_retention_2026-08-25` | compiler.driver | Stage 3 no-GC parse/HIR retention exceeds bootstrap memory budget |
| P3 | Bootstrap | `stage3_surface_freeze_segv_blocks_mcdc_rt_hal_verification_2026-08-25` | compiler.driver | Stage 3 HIR lowering errors block MC/DC/RT-HAL verification |
| P3 | Bootstrap | `stage4_cli_entry_closure_resolver_probe_unverified_2026-07-26` | compiler.driver | Stage 4 CLI entry-closure resolver candidate remains unverified without a manifest-attested full CLI |

## in_progress (1)

| Pri | Needs | Bug id | Component | Title |
|---|---|---|---|---|
| P1 | Host (E1) | `native_dropped_array_never_freed_rc78_2026-12-23` |  | Native rc.78 never frees a dropped array, text, dict, object or closure |
