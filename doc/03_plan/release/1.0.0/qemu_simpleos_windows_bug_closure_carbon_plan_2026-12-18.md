# Carbon Parallel QEMU, SimpleOS & Windows Bug Closure Plan (2026-12-18)

- **Branch:** `release/1.0.0`
- **Baseline SHA:** `18c911600a2afa3478b07850f53788c04487bd3e`
- **Total Disjoint Targets:** `110` (after excluding `2` bug(s) owned by concurrent open PRs)
- **Execution Environment:**
  - Windows x86_64 native (`clang`, `lld-link`, `cargo`, `simple.exe`)
  - WSL `ubuntu-p2` (`qemu-system-x86_64`, `qemu-system-aarch64`, `qemu-system-riscv64`, `qemu-system-i386`, `qemu-system-arm`, `OVMF`, `AAVMF`, `clang 18.1.3`, `ld.lld`, `mtools`)

## Excluded Concurrent Open-PR Bugs (Zero-Collision Ownership)

- `hir_worker_12gb_rss_and_silent_kb_override_2026-12-13` (`open`) — owned by PR #18330 (work/carbon-open2-compiler-cli-20261218)
- `simpleos_ssp_codegen_feature_lag_2026-06-28` (`open`) — owned by PR #18330 (work/carbon-open2-compiler-cli-20261218)

## Lane Summary

| Lane | Wave | Scope | Count | Worktree / Host |
|---|---|---|---:|---|
| `lane_w1_win_ready` | A | Windows `fixed` + `fix-implemented-verification-pending` | 12 | Windows (`lane-w1`) |
| `lane_w2_win_obd` | A | Windows `open` + `blocked` + `deferred` | 9 | Windows (`lane-w2`) |
| `lane_w3_win_vp_a` | A | Windows `verification_pending` Batch A (seed/C/checks priority) | 22 | Windows (`lane-w3`) |
| `lane_q1_qemu_sos_core` | A | QEMU + SimpleOS non-VP (`blocked`/`deferred`) + top VP | 21 | WSL `ubuntu-p2` (`lane-q1`) |
| `lane_q2_qemu_sos_vp` | A | QEMU + SimpleOS `verification_pending` Batch B | 23 | WSL `ubuntu-p2` (`lane-q2`) |
| `lane_w4_win_vp_b` | B | Windows `verification_pending` Batch B | 23 | Windows (reused `lane-w1`) |

## Mandatory Closure Gates (Tracking v2 §9 + Bug DB Checks)

- Every close/fixed transition requires live verification receipt, Tracking v2 §9 `confidence=reviewed` + `review_ref` + `root_owner_ref` + passing `bug_acceptance_receipts` (`source_sha`, `evidence_ref`, `executed_count > 0`, `environment_id`), and `close_evidence reproducer=<path1>_spec.spl prevention=<path2>_spec.spl` (two distinct existing repo-relative `_spec.spl` files).
- Every lane PR must pass `bug-db-shard.shs check`, `check-bug-status-consistency.shs`, `check-bug-close-evidence.shs`, and `check-bug-records-not-truncated.shs` before merging to `release/1.0.0`.

## Per-Lane Assigned Bug IDs

### `lane_w1_win_ready` (12)

- `windows_atomic_write_temp_path_exceeds_max_path_2026-12-16` (`fixed`, `P2`, `windows`)
- `perf_wall_clock_ratio_unmeasurable_on_loaded_host_2026-09-13` (`fixed`, `P3`, `windows`)
- `pipeline_execution_single_file_project_hint_temp_sources_fails_win_2026-12-13` (`fixed`, `P3`, `windows`)
- `msvc_multidrive_retention_loses_stage2_evidence_2026_11_30` (`fix-implemented-verification-pending`, `P1`, `windows`)
- `msvc_private_pin_gitlink_native_reparse_2026_11_30` (`fix-implemented-verification-pending`, `P1`, `windows`)
- `win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16` (`fix-implemented-verification-pending`, `P1`, `windows`)
- `bootstrap_older_compiler_runtime_source_list_skew_2026-12-15` (`fix-implemented-verification-pending`, `P2`, `windows`)
- `host_config_stage3_file_workers_zero_refused_2026-12-17` (`fix-implemented-verification-pending`, `P2`, `windows`)
- `mcp_native_server_exe_not_shipped_in_rc_2026-12-16` (`fix-implemented-verification-pending`, `P2`, `windows`)
- `stage2_matrix_compiler_cli_build_exceeds_campaign_serial_nm_codegen_2026-12-14` (`fix-implemented-verification-pending`, `P2`, `windows`)
- `test_runner_child_exit1_no_diagnostic_rc71_2026-12-16` (`fix-implemented-verification-pending`, `P2`, `windows`)
- `windows_p4_scv_admission_compiler_import_rss_2026_11_30` (`fix-implemented-verification-pending`, `P2`, `windows`)

### `lane_w2_win_obd` (9)

- `native_build_coordinator_silent_death_before_link_windows_2026-12-14` (`open`, `P2`, `windows`)
- `native_build_tiny_probe_compile_hang_900s_2026-12-13` (`open`, `P3`, `windows`)
- `windows_scv_inventory_cold_init_memory_2026-11-07` (`blocked`, `P2`, `windows`)
- `simple_web_layout_corpus_perf_2026-05-31` (`blocked`, `P3`, `windows`)
- `windows_mcp_native_build_blocked_at_hir_entry_2026-09-01` (`blocked`, `P3`, `windows`)
- `armv7_windows_backend_plugin_target_rejected_2026_10_26` (`deferred`, `P2`, `windows`)
- `char_literal_lexer_switch_staged_2026-11-03` (`deferred`, `P2`, `windows`)
- `cross_target_link_no_runtime_2026_10_26` (`deferred`, `P2`, `windows`)
- `pipeline_execution_native_tests_missing_win_runtime_bundle_2026-12-13` (`deferred`, `P3`, `windows`)

### `lane_w3_win_vp_a` (22)

- `2026-12-16_orphaned_simple_mcp_servers_survive_dead_parent_windows` (`verification_pending`, `P1`, `windows`)
- `bootstrap_rust_toolchain_sysroot_resolution_2026-09-08` (`verification_pending`, `P1`, `windows`)
- `nativeall_process_capture_tuple_provider_missing_2026_11_06` (`verification_pending`, `P1`, `windows`)
- `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16` (`verification_pending`, `P1`, `windows`)
- `test_runner_fanout_no_host_memory_admission_windows_2026-12-15` (`verification_pending`, `P1`, `windows`)
- `windows_bootstrap_cmp_authority_missing` (`verification_pending`, `P1`, `windows`)
- `windows_core_http_client_unavailable_2026_10_27` (`verification_pending`, `P1`, `windows`)
- `windows_materialized_consumer_head_inventory_bound_2026-11-08` (`verification_pending`, `P1`, `windows`)
- `windows_runtime_file_publish_noreplace_long_path_2026-09-14` (`verification_pending`, `P1`, `windows`)
- `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout` (`verification_pending`, `P2`, `windows`)
- `bootstrap-builder-owner-native-string-methods-2026-09-30` (`verification_pending`, `P2`, `windows`)
- `coordinator_per_child_blocking_probe_16ms_round_2026-12-16` (`verification_pending`, `P2`, `windows`)
- `native_build_inprocess_link_access_violation_2026-11-05` (`verification_pending`, `P2`, `windows`)
- `stage2_parent_runtime_inheritance_fails_under_parallel_load_2026-11-14` (`verification_pending`, `P2`, `windows`)
- `test_invocation_fixed_setup_cost_caps_every_sweep_2026-08-17` (`verification_pending`, `P2`, `windows`)
- `webgpu_js_wasm_simple_spec_timeout_regression_2026-12-17` (`verification_pending`, `P2`, `windows`)
- `windows_env_snapshot_drops_explicit_empty_2026_11_10` (`verification_pending`, `P2`, `windows`)
- `windows_extern_census_symbol_sources_2026-11-07` (`verification_pending`, `P2`, `windows`)
- `windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22` (`verification_pending`, `P2`, `windows`)
- `windows_stage_runnable_pe_admission_2026-11-07` (`verification_pending`, `P2`, `windows`)
- `windows_unresolved_runtime_guard_ignores_pe_import_owners_2026-11-07` (`verification_pending`, `P2`, `windows`)
- `native_cache_misses_identical_second_build_2026-09-13` (`verification_pending`, `P3`, `windows`)

### `lane_q1_qemu_sos_core` (21)

- `hosted_wm_glyph_oracle_uncalibratable_2026-08-01` (`blocked`, `P2`, `simpleos`)
- `simpleos_wm_lane_not_board_runnable_2026-08-08` (`blocked`, `P2`, `qemu+simpleos`)
- `sosix_qemu_matrix_remaining_owners_2026-08-14` (`blocked`, `P2`, `qemu+simpleos`)
- `architecture_rule_audit_2026-08-10` (`blocked`, `P3`, `qemu`)
- `native_jit_crypto_tls13_pbkdf2_no_extern_c_implementation` (`blocked`, `P3`, `qemu+simpleos`)
- `simpleos_http_ssh_capability_manifest_unwired_2026-08-21` (`blocked`, `P3`, `simpleos`)
- `simpleos_stage3_native_ast_mode_cache_segfault_2026-08-20` (`blocked`, `P3`, `simpleos`)
- `theme_snapshot_catalog_review_hard_stop_2026-07-27` (`blocked`, `P3`, `simpleos`)
- `char_condition_type_check_staged_2026-11-03` (`deferred`, `P2`, `qemu+windows`)
- `cross_clang_codegen_broken_2026-07-06` (`deferred`, `P2`, `simpleos`)
- `simpleos_toolchain_deployment_desktop_boot_blockers_2026-08-14` (`deferred`, `P2`, `qemu+simpleos`)
- `optional_scalar_unwrap_returns_box_address_baremetal_2026-08-31` (`deferred`, `P3`, `qemu`)
- `simpleos_target_struct_receiver_valid_missing_2026-08-11` (`deferred`, `P3`, `qemu+simpleos`)
- `simpleos_freestanding_nil_array_init_optimizer_guard_fold` (`verification_pending`, `P1`, `qemu+simpleos`)
- `build11_stage3_compile_context_corruption_2026-08-14` (`verification_pending`, `P1`, `qemu`)
- `bytespan_starts_with_dropped_from_kernel_closure_weak_nil_stub_2026-07-28` (`verification_pending`, `P1`, `simpleos`)
- `entry_closure_substring_policy_probe_misdetect_selfhosted_2026-11-13` (`verification_pending`, `P1`, `qemu`)
- `linux_bootstrap_llvm18_vs_llvm23_authority_2026_10_12` (`verification_pending`, `P1`, `qemu`)
- `llvm_import_path_mangling_os_prefix_mismatch_2026-06-15` (`verification_pending`, `P1`, `qemu`)
- `seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28` (`verification_pending`, `P1`, `simpleos`)
- `self_hosted_simpleos_target_native_build_crash_2026-07-11` (`verification_pending`, `P1`, `simpleos`)

### `lane_q2_qemu_sos_vp` (23)

- `simpleos_native_build_entry_closure_codegen_defects_2026-07-17` (`verification_pending`, `P1`, `simpleos`)
- `gui_web_2d_retained_metal_simd_wm_perf_evidence_gap_2026-07-06` (`verification_pending`, `P2`, `qemu+simpleos`)
- `hosted_wm_runtime_dso_unadmitted_security_evidence_2026-07-29` (`verification_pending`, `P2`, `qemu+simpleos`)
- `native_tuple_spill_clobber_across_call_2026-07-19` (`verification_pending`, `P2`, `qemu+simpleos`)
- `sfnt_fvar_option_match_nil_baremetal_2026-08-04` (`verification_pending`, `P2`, `qemu+simpleos`)
- `simpleos_baremetal_backend_resolve_empty_override_rt_process_run_trap_2026-08-11` (`verification_pending`, `P2`, `qemu+simpleos`)
- `simpleos_direct_lfb_blend_span_qemu_gate_2026-08-12` (`verification_pending`, `P2`, `qemu+simpleos`)
- `simpleos_simple_web_decode_string_fault_storm_2026-07-12` (`verification_pending`, `P2`, `qemu+simpleos`)
- `simpleos_x64_ssh_live_banner_exchange_timeout_2026-06-29` (`verification_pending`, `P2`, `qemu+simpleos`)
- `wm_glass_qemu_evidence_contract_p1_2026-07-27` (`verification_pending`, `P2`, `qemu+simpleos`)
- `x64_freestanding_push_byte_reassign_byte_packed` (`verification_pending`, `P2`, `qemu+simpleos`)
- `aes_gcm_encrypt_length_unchecked_and_rewound_hardening_2026-11-13` (`verification_pending`, `P2`, `qemu`)
- `bootstrap_portability_prefix_owner_drift_2026_10_12` (`verification_pending`, `P2`, `qemu`)
- `char_code_at_quadratic_scan_and_core_string_ascii_probe_2026-07-30` (`verification_pending`, `P2`, `simpleos`)
- `gpu_probe_then_create_toctou_2026-08-04` (`verification_pending`, `P2`, `qemu`)
- `nvme_rv32_firmware_build_timeout_2026-07-05` (`verification_pending`, `P2`, `qemu`)
- `riscv_gate_evidence_seed_attributed_bin_release_clobbered_2026-07-27` (`verification_pending`, `P2`, `qemu`)
- `shim_init_keepalive_function_ptr_cast_breaks_interpreter_2026-08-06` (`verification_pending`, `P2`, `simpleos`)
- `simpleos_freestanding_kernel_elf32_wrap_and_weak_gate_overbroad_2026-08-06` (`verification_pending`, `P2`, `simpleos`)
- `vulkan_icd_virtio_and_gpu_probe_report_no_real_device_enumeration_2026-08-11` (`verification_pending`, `P2`, `qemu`)
- `x25519mlkem768_neon_rvv_ntt_not_implemented_2026-08-08` (`verification_pending`, `P2`, `simpleos`)
- `rv32_exec_core_no_external_debug_ports_2026-07-22` (`verification_pending`, `P3`, `qemu`)
- `sosix_stage2_blocked_by_runtime_wide_int_merge_2026-08-11` (`verification_pending`, `P3`, `simpleos`)

### `lane_w4_win_vp_b` (23)

- `trace_owned_process_windows_adapter_no_c_unit_test_2026-11-06` (`verification_pending`, `P3`, `windows`)
- `BUG-STAGE3-RESUME-SOURCE-POLICY-20261011` (`verification_pending`, `P1`, `windows`)
- `BUG-WIN-HIR-WORKER-DIAGNOSTICS-20261010` (`verification_pending`, `P1`, `windows`)
- `bootstrap_scv_literal_brace_source_identity_2026_10_12` (`verification_pending`, `P1`, `windows`)
- `phase2_one_thread_mir_admission_frontend_share_2026-12-15` (`verification_pending`, `P1`, `windows`)
- `phase2_windows_one_thread_plan_cannot_run_file_obj_2026-12-16` (`verification_pending`, `P1`, `windows`)
- `release_stage1_native_build_worker_sigsegv_2026_10_20` (`verification_pending`, `P1`, `windows`)
- `t32_directory_alias_snapshot_provider_missing_2026_10_12` (`verification_pending`, `P1`, `windows`)
- `windows_native_checkout_symlinks_materializer_contract_2026_10_12` (`verification_pending`, `P1`, `windows`)
- `windows_production_dynamic_backend_provider_incomplete_2026-10-05` (`verification_pending`, `P1`, `windows`)
- `windows_stage4_compiler_backfill_capsule_missing_2026-12-15` (`verification_pending`, `P1`, `windows`)
- `BUG-GNU-PHASE2-HOST-ALIAS-LINK-20261027` (`verification_pending`, `P2`, `windows`)
- `host_env_wsl_inherits_windows_host_config_2026-12-17` (`verification_pending`, `P2`, `windows`)
- `mem_infra_parity_specs_cranelift_arm_demotes_to_interpreter_2026-08-09` (`verification_pending`, `P2`, `windows`)
- `stage3_native_build_heap_corruption_c0000374_2026_11_08` (`verification_pending`, `P2`, `windows`)
- `stage3_resume_darwin_rss_cap_and_self_count_admission_traps_2026-11-13` (`verification_pending`, `P2`, `windows`)
- `compatibility_aliases_retained_unreachable_targets_2026-07-19` (`verification_pending`, `P3`, `windows`)
- `compiler_lib_order_flakes_condvar_snapshot_discriminants_2026-12-13` (`verification_pending`, `P3`, `windows`)
- `module_loader_project_import_outside_project_cwd_root_fails_win_2026-12-13` (`verification_pending`, `P3`, `windows`)
- `module_resolver_test_single_file_mode_assert_fails_win_2026-12-13` (`verification_pending`, `P3`, `windows`)
- `unwrap_still_rebinds_to_poll_unwrap_at_closure_scale_2026-09-13` (`verification_pending`, `P3`, `windows`)
- `windows_path_duality_native_vs_shell_tmp_2026-09-18` (`verification_pending`, `P3`, `windows`)
- `wsffi_backend_plugin_bridge_lld_link_subsystem_undefined_win_2026-12-13` (`verification_pending`, `P3`, `windows`)
