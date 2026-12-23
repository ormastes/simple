# Needs-verification cleanup plan, 23 December 2026

Scope: the 404 bug rows that wait for verification on `release/1.0.0` (402 `verification_pending`, 2 `fix-implemented-verification-pending`).
The peer plan [parallel_bug_closure_plan_2026-12-23.md](parallel_bug_closure_plan_2026-12-23.md) (PR #19789) covers lanes C1 C2 V1 O1 Q1 S1 S2 O2 R0 and the lane rules; this plan does not repeat them.
This plan covers the 222 rows of V2, C3, X1, H1, Q2 and five unassigned rows: 105 are being executed in lanes L1-L4, 117 are not. The 117 are grouped below by what is really missing.

Shards were read at `6dcc4d6560d` and compared with `9eeafc0e265`; three of the 117 changed in between and are marked. One line per row, with the exact condition, is in `~/.cache/vpclean-20261223/hold_groups.tsv` (not in git). Closing rules: [tracking_acceptance_policy.md](../../../07_guide/infra/tracking/tracking_acceptance_policy.md).

Host facts used (thor, linux aarch64, 122 GB): QEMU 8.2.2 with `qemu-img` and `xorriso` only after `. ~/.cache/bugclose-20261223/env.sh`; `/dev/kvm` present; `clang-23` 23.1.8 emits ARM Thumb objects; no Xvfb, GHDL or RenderDoc; `nvidia-smi` reports `ERR!`. Stage 2 `stage2-w9` is admitted and was built from commit `eefba6a212f` (the id `2c9421af650` in the peer plan is a file hash, not a commit). Stage 2 has no `test`; a probe of `stage2-b run` on a small compiler spec did not finish in 420 s (HIR at 38 of 378 modules).

## Groups

| Group | Rows | Missing condition | Exit |
|---|---|---|---|
| NOT-LANDED | 17 | The fix or a decision is missing; there is nothing to verify | Reopen (14) or lane work (3); see below |
| S2-REPRO | 4 | One small run on an existing Stage 2 | Run now (2 rows), close or reopen |
| FREEBSD | 3 | FreeBSD guest under QEMU | Smoke run on thor serves 2 rows; 1 needs an in-guest Stage 2 |
| S2-BUILD | 5 | One instrumented full Stage 2 build | Receipts from the one build |
| S2-BOOTSTRAP | 4 | A real bootstrap run, not only a build | Receipts from the same serial slot |
| S3-REPLAY | 8 | One Stage 2 to Stage 3 self-host replay with profiling | Receipts from one replay |
| LINUX-FULL-CLI | 20 | A self-hosted Linux full CLI (Stage 4) that has `test`, `lint`, `check` | Held until that binary is deployed, then one spec batch |
| REWORD | 2 | The criterion cannot be met as written | Owner rewrites the route or marks it obsolete |
| WINDOWS | 32 | Windows host; most need a rebuilt Stage 4 `simple.exe` or a live Stage 2/3 bootstrap | Held, one checklist for the Windows session |
| MACOS | 8 | macOS host (another session has one today) | Held, one checklist to hand over |
| DISPLAY-GPU | 7 | Display, working GPU, RenderDoc or model files | Held |
| BOARD | 4 | Board or lab tool | Held; excluded like the peer plan's board rows |
| IN-FLIGHT | 3 | Another session's open PR edits the shard | Do not touch; recount after merge |

### NOT-LANDED (17)
These rows say "pending verification" but the shard itself says code or a decision is missing. Several have a design decision of 2026-12-23 in `doc/08_tracking/evidence/rel100_c21f_open_row_decisions_2026-12-23.md`. A Fable agent wrote those decisions; the project owner has not confirmed them.
- `BUG-NATIVE-F32-MIXED-ARITH-PRECISION-20261210`
- `cuda_session_unconfirmed_retirement_owner_2026-12-22`
- `doctest_surfaces_registered_but_not_executed_2026-09-19`
- `jit_caret_392_unregistered_externs_hybrid_splice_2026-11-13`
- `mir_runtime_call_origin_ambiguity_2026-07-17`
- `native_cache_mir_fingerprint_prerequisite_blocked_2026-08-02`
- `non_discriminating_spec_family_2026-08-08`
- `prelude_builtins_rebindable_by_transitive_import_2026-08-10`
- `pure_parser_const_generic_params_no_hir_typecheck_2026_12_11`
- `pure_simple_ctype_perf_gap_2026-05-18`
- `pure_simple_returned_object_scope_parity_2026-12-11`
- `seed_array_option_local_memory_growth_2026-12-11`
- `seed_live_scope_object_retention_2026-12-11`
- `sffi_authority_census_ambient_call_gap_2026-08-24`
- `smf_interpret_cache_never_admits_default_writer_rows_2026-12-12`
- `stored_array_copy_exit_before_overwrite_shares_buffer_2026-12-17`
- `trace_seed_interp_refuses_owned_process_v3_2026-11-06`

Two exits, reopen (first two kinds) and lane work (third kind):
- A failure is recorded in the shard, so the lane rule allows a reopen: `BUG-NATIVE-F32-MIXED-ARITH-PRECISION-20261210`, `doctest_surfaces_registered_but_not_executed_2026-09-19`, `jit_caret_392_unregistered_externs_hybrid_splice_2026-11-13`, `mir_runtime_call_origin_ambiguity_2026-07-17`, `native_cache_mir_fingerprint_prerequisite_blocked_2026-08-02`, `seed_live_scope_object_retention_2026-12-11`.
- The code is not written, so the row is reopened with the missing work named. Whether that work belongs in 1.0.0 is for the owner to decide; reopening does not decide it: `pure_simple_returned_object_scope_parity_2026-12-11`, `smf_interpret_cache_never_admits_default_writer_rows_2026-12-12`, `prelude_builtins_rebindable_by_transitive_import_2026-08-10`, `pure_parser_const_generic_params_no_hir_typecheck_2026_12_11`, `pure_simple_ctype_perf_gap_2026-05-18`, `sffi_authority_census_ambient_call_gap_2026-08-24`, `stored_array_copy_exit_before_overwrite_shares_buffer_2026-12-17`, `trace_seed_interp_refuses_owned_process_v3_2026-11-06`.
- A spec, a criterion or a review is missing; this is lane work, not a reopen: `non_discriminating_spec_family_2026-08-08`, `seed_array_option_local_memory_growth_2026-12-11`, `cuda_session_unconfirmed_retirement_owner_2026-12-22`.

Called out:
- `cuda_session_unconfirmed_retirement_owner_2026-12-22`: its criterion points at a file that exists only on the branch of draft PR #19458, which is closed and unmerged. It can never pass as written.
- `pure_simple_ctype_perf_gap_2026-05-18`: asks for loop vectorization in Cranelift; its two criteria (Windows ctype specs) already pass and do not test that.
- `BUG-NATIVE-F32-MIXED-ARITH-PRECISION-20261210`, `seed_array_option_local_memory_growth_2026-12-11`, `stored_array_copy_exit_before_overwrite_shares_buffer_2026-12-17`, `trace_seed_interp_refuses_owned_process_v3_2026-11-06`: every criterion already has a pass; the blocker is tied to no criterion. Add the missing criterion or split.
- `non_discriminating_spec_family_2026-08-08`: two blockers with the same text.

### S2-REPRO (4)
- `jit_interpreter_script_main_global_split_2026-12-16`
- `native_build_target_flag_not_propagated_to_env_target_2026-11-16`
- `puresql_native_mir_failures_2026_10_25`
- `stage2_cranelift_codegen_scope_default_off_2026-11-07`

Actionable now on thor:
- `puresql_native_mir_failures_2026_10_25`: the fix `73aec3f28cd` is an ancestor of the admitted `stage2-w9`. Run `native-build --backend llvm` of `test/fixtures/repro/rel100_c21f_b/puresql_shapes.spl`.
- `native_build_target_flag_not_propagated_to_env_target_2026-11-16`: the blocker says the host clang has no ARM target; `clang-23` here does. Rerun the row's `--target thumbv7em-unknown-none-eabihf` build. If it still writes no object, the compiler picks another clang, and that is the finding.

Both rows have no acceptance rows; add them before a close.

### FREEBSD (3)
- `bootstrap_portability_prefix_owner_drift_2026_10_12`
- `smf_aarch64_elf_relocations_dropped_2026-11-13`
- `stage3_scv_inventory_noncanonical_2026_09_20`

`bootstrap_portability_prefix_owner_drift_2026_10_12`: blocker `qmp_w3_freebsd_vm` is stale (the tools exist now), but a close also needs acceptance rows and two specs that do not exist. `smf_aarch64_elf_relocations_dropped_2026-11-13`: thor boots arm64 FreeBSD guests under KVM (inferred, not run). Both use `check-freebsd-bootstrap-qemu.shs --smoke` through a heavy slot; the wrapper has to download the base image and install a seed in the guest first. `stage3_scv_inventory_noncanonical_2026_09_20` needs a Stage 2 built inside the guest.

### S2-BUILD (5) and S2-BOOTSTRAP (4)
- `hir_phase_rss_slope_retained_bodies_2026-11-19`
- `hir_worker_prologue_exceeds_internal_timeout_2026-11-20`
- `stage2_hir_unresolved_reexport_chase_130s_per_module_2026-12-16`
- `stage2_method_calls_literals_300s_timeout_2026-11-08`
- `stage2_whole_program_mir_memory_growth_2026-11-01`
- `server_compiler_bootstrap_moving_rust_inputs_2026-08-12`
- `sosix_stage2_blocked_by_runtime_wide_int_merge_2026-08-11`
- `stage2_admission_source_quiescence_unsatisfiable_in_shared_tree_2026-08-31`
- `stage2_capsule_source_identity_is_sha256_of_empty_2026-09-13`

The shared blocker `blk_c21fb_run` is on 22 rows, not one condition. 10 are above or in S2-REPRO/REWORD; the other 12 are in lanes L1-L4: `compiler_cli_native_build_worker_spab_decode_rss_2026-12-17`, `core_c_archive_failure_diagnostics_2026_10_12`, `llvm_plugin_pipeline_optional_raw_cast_2026-11-09`, `nativeall_text_byte_facade_exports_missing_2026_11_07`, `native_build_hir_sigsegv_under_20g_cgroup_cuda_port_closure_2026-11-22`, `native_doctest_route_rejects_declaration_only_and_main_examples_2026-11-12`, `per_file_worker_rss_runaway_stage2_producer_2026-12-17`, `ssa_write_count_quadratic_scan_2026_10_25`, `stage2_cli_build_file_worker_silent_exit_2026-12-06`, `stage2_lexer_snapshot_restore_copy_quadratic_parse_rss_2026-12-20`, `stage2_matrix_cg_modules_managed_tool_projection_invalid_2026_10_20`, `stage2_native_build_codegen_worker_sigabrt_no_diagnostic_2026-11-12`.

### S3-REPLAY (8)
- `bootstrap_stage3_surface_driver_segfault_2026-08-12`
- `hir_unresolved_first_decl_is_decimal_digit_full_closure_2026-09-04`
- `stage3_driver_hir_lowering_spins_after_parse_fix_2026-09-21`
- `stage3_f030_final_parse_marker_rss_growth_2026-08-08`
- `stage3_mir_runtime_error_trace_segv_2026-08-15`
- `stage3_mir_values_equal_segv_after_full_hir_2026-08-25`
- `stage3_post_parse_surface_window_has_no_receipts_2026-08-17`
- `stage3_worker_reaped_silently_in_hir_typecheck_2026-09-05`

### LINUX-FULL-CLI (20)
- `browser_renderer_linux_pre_exec_sandbox_gap_2026-07-28`
- `browser_webgpu_js_wasm_spec_perf_2026-06-14`
- `compiler_interpreter_integration_real_gaps_found_2026-09-06`
- `flat_pool_reader_mir_lowering_spec_slow_2026-11-12`
- `layout_gpu_semantic_device_boundary_2026-07-31`
- `leak_check_source_hir_spec_timeout_900s_2026_12_12`
- `lsp_heavy_query_child_exceeds_timeout_2026_11_07`
- `native_test_wrapper_filename_name_max_2026_11_08`
- `nvme_gen_spec_exceeds_runner_budget_after_rescoring_2026-09-01`
- `parser_nested_block_do_import_typed_var_gaps_2026_11_07`
- `return_type_result_mismatch_class_audit_2026-08-08`
- `scv_receipt_bridge_module_surface_name_path_mismatch_2026_12_12`
- `semantic_live_execution_r100_scope_generation_mismatch_2026_12_12`
- `simple_lint_ast_rules_unwired_2026-07-19`
- `smf_manifest_written_but_never_verified_2026-08-17`
- `stage2_interp_unbound_rt_allocation_owner_identity_2026-12-14`
- `stage4_bootstrap_receipt_planner_unavailable_2026-08-15`
- `std_suite_failures_are_unbuilt_features_2026-09-20`
- `test_only_functions_family_census_2026-08-04`
- `web_style_producer_4s_per_node_interpreted_lane_2026-07-29`

Seven of these ask only for a spec or a program on a self-hosted binary, not for `test`: `scv_receipt_bridge_module_surface_name_path_mismatch_2026_12_12`, `semantic_live_execution_r100_scope_generation_mismatch_2026_12_12`, `stage2_interp_unbound_rt_allocation_owner_identity_2026-12-14`, `flat_pool_reader_mir_lowering_spec_slow_2026-11-12`, `leak_check_source_hir_spec_timeout_900s_2026_12_12`, `parser_nested_block_do_import_typed_var_gaps_2026_11_07`, `stage4_bootstrap_receipt_planner_unavailable_2026-08-15` (its route says Stage 4). Whether `stage2-w9 run <spec>` gives a verdict is not proven: the one probe timed out. One run with a 30-minute limit through a heavy slot settles it; if it works, these rows move to "now".

Notes: three rows changed after they were read (`parser_nested_block_do_import_typed_var_gaps_2026_11_07`, `smf_manifest_written_but_never_verified_2026-08-17`, `test_only_functions_family_census_2026-08-04`); a third session (c21f lane-a) is editing them. Blocker `blk_p5a_w3_thor` (3 rows) is a lane timeout note of 16 December, not a condition. `simple_lint_ast_rules_unwired_2026-07-19` has all five criteria passing on the seed.

### REWORD (2)
- `stage2_frontend_smoke_wall_time_120_180s_on_24gb_host_2026-11-17`
- `stage2_parse_shard_segv_named_type_find_2026-11-13`

The first names a 24 GB host (thor has 122 GB; a 24 GB cgroup run needs the owner's word). The second asks for parse shards, which the project rules forbid outside a debug run.

### WINDOWS (32)
- `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout`
- `BUG-STAGE3-RESUME-SOURCE-POLICY-20261011`
- `armv7_windows_backend_plugin_target_rejected_2026_10_26`
- `bootstrap_older_compiler_runtime_source_list_skew_2026-12-15`
- `bug_claim_cross_namespace_lock_recovery_2026_11_29`
- `compatibility_aliases_retained_unreachable_targets_2026-07-19`
- `compiler_lib_order_flakes_condvar_snapshot_discriminants_2026-12-13`
- `coordinator_per_child_blocking_probe_16ms_round_2026-12-16`
- `cross_target_link_no_runtime_2026_10_26`
- `engine2d_vulkan_swapchain_registry_disconnect_2026-08-11`
- `host_config_stage3_file_workers_zero_refused_2026-12-17`
- `host_env_wsl_inherits_windows_host_config_2026-12-17`
- `mem_infra_parity_specs_cranelift_arm_demotes_to_interpreter_2026-08-09`
- `nativeall_process_capture_tuple_provider_missing_2026_11_06`
- `os_crypto_native_failures_2026_10_31`
- `phase2_candidate_native_smokes_access_violation_2026_11_02`
- `phase2_one_thread_mir_admission_frontend_share_2026-12-15`
- `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16`
- `stage2_hir_lower_worker_dies_exit_minus1_no_diagnostic_2026-12-16`
- `stage2_matrix_compiler_cli_build_exceeds_campaign_serial_nm_codegen_2026-12-14`
- `stage3_native_build_heap_corruption_c0000374_2026_11_08`
- `t32_directory_alias_snapshot_provider_missing_2026_10_12`
- `test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07`
- `trace_seed_lacks_owned_process_v3_adapter_2026-11-06`
- `win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16`
- `windows_bootstrap_cmp_authority_missing`
- `windows_core_http_client_unavailable_2026_10_27`
- `windows_mcp_native_build_blocked_at_hir_entry_2026-09-01`
- `windows_p4_scv_admission_compiler_import_rss_2026_11_30`
- `windows_production_dynamic_backend_provider_incomplete_2026-10-05`
- `windows_stage4_compiler_backfill_capsule_missing_2026-12-15`
- `windows_stage_runnable_pe_admission_2026-11-07`

By the condition text in the TSV: 13 rows need a rebuilt Stage 4 `simple.exe` or compiler, 13 a live Stage 2/3 or Phase 2 bootstrap, 6 something else. Five X1 rows that name Windows are in lanes L1-L4 and join this list if their lane holds them: `ci_stage2_native_build_one_file_fails_windows_msvc_and_linux_2026-12-21`, `spm_windows_sdk_install_path_msvc_abi_gaps_2026-12-21`, `stage2_phase_verification_cannot_bind_target_c_inputs_windows_msvc_2026-12-22`, `windows_bootstrap_failure_bundle_collects_zero_files_2026-12-21`, `windows_scv_inventory_cold_init_memory_2026-11-07`. Likely the same fault: `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout` fails on rc.71 with the error of `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16`. `trace_seed_lacks_owned_process_v3_adapter_2026-11-06` has a Linux fail receipt of 21 December while the same spec passes in its sibling row a day later: rerun it on the seed. Six rows in WINDOWS, DISPLAY-GPU and IN-FLIGHT carry fail receipts; they cannot close until the failing route passes or the row is split.

### MACOS (8)
- `bootstrap_macos_blocked_seed_compile_and_linux_only_stage3_authority_2026-09-06`
- `macos_vulkan_2d_vector_font_empty_batch_native_fault_2026-07-26`
- `native_backend_spec_compile_killed_wall_timeout_macos_2026-10-30`
- `self_hosted_symbol_table_hirtype_garbage_at_rest_2026-08-31`
- `stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16`
- `stage3_macos_full_graph_hir_sigsegv_2026_09_21`
- `stage3_resume_darwin_rss_cap_and_self_count_admission_traps_2026-11-13`
- `stage3_selfhost_zerokind_compile_specialized_template_release_macos_2026-09-05`

Six rows need a Stage 2/3 bootstrap run on the mac (two cite the same fix, `2c89727c11c`); two need a Stage 4 binary. `macos_vulkan_2d_vector_font_empty_batch_native_fault_2026-07-26` is the only "frozen source" row, and only by its `file` field; the work is in non-frozen paths.

### DISPLAY-GPU (7), BOARD (4), IN-FLIGHT (3)
- `editor_sdl_dock_visual_placement_2026-09-23`
- `game_sdk_live_web_window_and_vulkan_present_2026-12-20`
- `gui_renderdoc_feature_coverage_spec_daemon_timeout_2026-06-28`
- `gui_vulkan_window_blank_wsi_capture_2026-08-19`
- `gui_widget_renderdoc_goal_blockers_2026-06-23`
- `production_gui_font_offload_runtime_readback_2026-06-23`
- `slang_tts_istft_vocoder_decode_slow_in_spec_2026-11-19`
- `kv260_rv32_fabric_uart_not_routed_golden_is_sim_2026-07-25`
- `rv32_exec_core_no_external_debug_ports_2026-07-22`
- `starfive_check_deployed_simple_segv_2026-08-15`
- `x25519mlkem768_neon_rvv_ntt_not_implemented_2026-08-08`
- `bootstrap_portability_stale_owner_contracts_2026_10_12`
- `mem_guard_owner_attribution_trap_report_missing_2026-08-05`
- `process_session_enumeration_errors_report_empty_2026_11_15`

In flight: PR #19794 closes `mem_guard_owner_attribution_trap_report_missing_2026-08-05` and adds a macOS log to `bootstrap_portability_stale_owner_contracts_2026_10_12` (stays pending). PR #19798 adds macOS pass receipts to `process_session_enumeration_errors_report_empty_2026_11_15` (stays pending: FreeBSD and Windows are left).

No row was placed in NOT-LANDED or in a build group on an ancestry result. NOT-LANDED rests on what the shard logs say is missing; the shas cited by the build-related rows were looked up in `sha_map.tsv` and none is a fix that is missing from `stage2-w9`.

## Order

1. Now, no new build: the two S2-REPRO runs, one FreeBSD smoke run, the seed rerun of the trace spec, one long `stage2-w9 run` of a spec, the 14 reopens, and the owner's word on the 2 REWORD rows.
2. One serial slot, announced to the peer session: the instrumented Stage 2 build, then the bootstrap checks, then the Stage 3 replay with the binary it made. Reuse the Stage 2 matrix run for `922ec935bda` if it recorded the items below.
3. When a Linux full CLI is deployed from that line: the LINUX-FULL-CLI batch (20 rows, the largest single unlock on this host).
4. Hand the WINDOWS and MACOS lists to the sessions that have those hosts.

## What the one Stage 2 build must record

- Source commit (a commit id, not a file hash), binary sha256, host, memory limit. For fixes dated before 2026-12-18 check the content, not ancestry (rule 3 below).
- That `libsimple_native_all.a` was rebuilt and linked: `selfhosted_float_pow_answers_one_2026-12-23` (fix `6835ba2b147`, PR #19791) was merged without compiling the Rust change, and neither existing Stage 2 contains it.
- `SIMPLE_PHASE_RSS=1` phase log, then `hir_rss_slope_budget.shs --phase-log` on it.
- The full `compiler_cli_build` matrix row with the file-worker pool: per-module HIR time, per-module native time (with `method_calls_literals.spl`), worker and producer RSS, a memory log of `native_compile`, and whether any worker was retired by TIMEOUT or exited without a message.
- The bootstrap steps: core-C archive, Stage 2 admission in the shared tree, the Stage 2 capsule and its source identity.
- With the new binary, the small per-row runs of the 12 lane rows that name them (LLVM plugin build with `SIMPLE_JIT_STRICT=1`, the CUDA port closure under 20 GB, `--sdoctest --native-backend`, the `src/app/_cg` matrix, native-all, Cranelift on aarch64, the SSA and lexer reproducers).

## Stop

The campaign ends when a census with `scripts/check/bug-db-shard.shs count` shows that every one of the 404 rows is closed, open with the missing work named, closed as a non-fix with evidence, or held in one of the groups above with one named run on one named host; and no held row has a stale blocker, no acceptance rows, or a blocker tied to no criterion.

## Keeping the pile small

Existing gates only: `check-bug-close-evidence.shs`, `check-bug-status-consistency.shs`, `bug-db-shard.shs`.

1. A row is pending verification only if its fix is merged on the release line. A row whose code or decision is missing is not moved to pending in the first place.
2. A pending row has at least one acceptance row, and each blocker names a host, a command and the criterion it serves.
3. Record the commit a binary was built from. A binary is evidence only if it contains the fix. Commit `7a26d97c111` squashed the history before 2026-12-18, so most fix ids cited in shards fail `git merge-base --is-ancestor` although their content landed. A failed ancestry check proves nothing: find the landed commit by author date and subject, or check the content with `git show <binary commit>:<file>`. A fix whose content is absent from the release tip is a finding to report.
4. A blocker that names a tool, a PR or a host is checked again at each census; one that names a closed PR or a tool that is now present is removed.
5. Each wave ends with a count. A lane that adds a pending row names the run that will clear it.
6. Before editing a shard, look for open PRs that touch it: three sessions wrote to rows of this plan today.
