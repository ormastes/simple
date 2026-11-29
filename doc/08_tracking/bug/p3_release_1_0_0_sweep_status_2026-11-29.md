# Release 1.0.0 P3 Bug Sweep Status — 2026-11-29

- **Target branch:** `release/1.0.0` (verified at merge commit `7ddc0303bfb`)
- **Handoff continuity:** Resumed from Claude session `059512b4-97a6-450e-b66d-a12f3ed18f2c` (continued from Kimi session `e8461231`), which paused after hitting quota limits while coordinating parallel `release/1.0.0` P3 lanes.
- **Scope rules applied:**
  - Dedicated isolated worktrees (`C:/dev/lanes/p3-*`); `C:\dev\simple` kept untouched.
  - Per-bug shards (`doc/08_tracking/bug/db/*.sdn` + 1:1 `.xxh3_<16hex>.csm`); `doc/08_tracking/bug/bug_db.sdn` untouched.
  - CSS/HTML/browser rendering items remain explicitly postponed.
  - Compiler-behaviour / Rust-seed PRs noted for post-Dec-4 Fable re-review once quota resets.

---

## 1. Landed PRs (9 Code & Evidence PRs Merged onto `release/1.0.0`)

| PR | Merge SHA | Merged (UTC) | Lane | Summary & Bug Verdicts |
|---|---|---|---|---|
| **#12528** | `9f863ff6e5f` | `2026-11-29T03:13:13Z` | Lane I (`p3-wd`) | Closed `native_object_cache_ignores_dependency_interface_change_2026-08-17` (fixed check fixture `bias: i64 = 0`, 4/4 scenarios); re-verified `runtime_from_int_still_truncates_61bit_2026-08-17` (7/7 runtime tests); recorded Windows evidence for `windows_mcp_native_build_blocked_at_hir_entry_2026-09-01` and `native_trailing_default_param_guard_three_stage_red_2026-08-17`. |
| **#12533** | `95e491fe797` | `2026-11-29T03:28:11Z` | Lane J1 (`p3-we`) | Implemented Owner Decision 2 (`windows_path_duality_native_vs_shell_tmp_2026-09-18`): mapped `/tmp` -> `%TEMP%` on Windows in `src/lib/nogc_sync_mut/fs/host_path.spl`, added `scripts/setup/setup.shs` warning, pinned `host_path_spec.spl` (9/9), audited 133 raw `rt_file_*` files, `direct-env-runtime-guard.shs` PASS; re-probed `unregistered_extern_silent_nil_2026-08-01` (interp fails closed). |
| **#12538** | `5ed8019a452` | `2026-11-29T03:40:07Z` | Result Sentinel (`p3-wb`) | Fixed `method_call_on_result_returns_garbage_sentinel_2026-09-06` in Rust seed (`hir/lower/expr/mod.rs`, `error.rs`, `expression_tests.rs` 85/85) and pure-Simple (`src/compiler/30.types/type_infer/inference_expr_calls.spl`), admitting UFCS free functions. *(Flagged for post-Dec-4 Fable re-review.)* |
| **#12547** | `0a43d9dae6e` | `2026-11-29T04:39:18Z` | Lane J2 (`p3-we`) | Closed `spl_doctest_variable_not_found_class_2026-08-24` (`spl_doctest_visibility_pin_spec.spl` 3/3 + `--spl-doctest` targets); partial fix on `unit_spec_hangs_42_excluded_2026-08-27` (sparse `Dict<i64, [u8]>` in `mem_block_device.spl` cut `fat32_format_spec.spl` 900s timeout -> 5/5 in 18.1s; fixed loop/lookup in `parser_comparison_chain_not_generic_args_spec.spl` 6/6); documented `stale_spec_cluster_premise_false_148_live_specs_2026-08-23` & `light_test_daemon_lane_slower_than_direct_after_shell_spawn_fix_2026-09-13`. |
| **#12559** | `3ef8752d25e` | `2026-11-29T04:50:35Z` | Lane N (`p3-wd`) | Fixed/closed `unit_specs_that_never_parse_2026-09-13` (`ObjectHandleCapabilityRegistryV1` + `transfer_object_handle_capability_registry_spec.spl` 6/6); stale-closed `simpleos_fabricated_rt_guard_weak_real_false_positive_2026-07-28` + `simpleos_weak_real_rt_guard_spec.spl` (1/1); stale-closed `engine2d_compositor_web_damage_revision_api_missing_2026-11-13` (5/5, 7/7, 2/2). |
| **#12565** | `d8ae3035c7f` | `2026-11-29T04:52:57Z` | Lane K (`p3-wk`) | Stale-closed `list_index_assignment_boxing_mechanism_2026-08-12` (`untyped_list_param_index_assign_spec.spl` 5/5 interp & strict JIT) and `poll_unwrap_second_bind_site_lower_and_check_impl_2026-08-25` (504-module native-build + 0 `*_dot_unwrap` refs + `mangle` 48/48); documented `unwrap_still_rebinds_to_poll_unwrap_at_closure_scale_2026-09-13`; recorded Owner Decision 3 census for `use_list_names_never_checked_2026-08-04` and `undefined_import_called_exits_zero_2026-08-17` (380 exposed files / 409 warned specs -> default stays warn-only). |
| **#12568** | `0c564936f64` | `2026-11-29T04:59:05Z` | Lane L (`p3-wc`) | Fixed `transient_scope_untrack_skipped_cross_thread_or_borrowed_2026-11-26` (`ForeignUntrackInbox` + `unregister_heap_ptr_checked`, 20/20 + 15/15 `bsm`) and `nested_use_in_it_block_cannot_resolve_transitive_enums_2026-09-05` (`owner_module_enum` + `GLOBAL_ENUMS`, 4/4); stale-closed `jit_class_array_field_store_write_lost_2026-11-27` (3/3 interp & JIT) and `method_chain_poisons_receiver_type_2026-09-16` (10/10). |
| **#12572** | `436da3ca723` | `2026-11-29T05:12:53Z` | Lane O (`p3-wb`) | Fixed `coverage_probe_plan_skips_struct_method_decisions_2026-08-15` (`lower_to_mir_jit_with_coverage` + `exec_core.rs`, `coverage_tests` 50/50 + rebuilt seed 5/5 decisions under `SIMPLE_JIT_STRICT=1 SIMPLE_COVERAGE=1`); stale-closed `decorator_fn_arm_drops_implicit_return_2026-11-14`, `jit_dispatch_worklist_2026-07-29`, and `s68_cranelift_interpcall_boxed_result_generic_return_gap_2026-07-18`. *(Flagged for post-Dec-4 Fable re-review; `type_alias_swapped_winner_is_inert_2026-08-01` already landed upstream in `f4b0aa2f525`.)* |
| **#12573** | `7ddc0303bfb` | `2026-11-29T05:16:33Z` | Lane M (`p3-wm`) | Implemented Owner Decisions 1 & 4: `parser_same_indent_leading_operator_continuation_2026-08-17` (all binary ops continue at same indent; `return -1` required; Rust `simple-parser` 488/488 + 4 integration suites + 7 `.spl` specs) and `builtin_type_name_shadowing_is_an_undecided_language_question_2026-08-22` (compile error on built-in name shadowing in Rust seed + `20.hir`, canonical stdlib exemptions, in-tree renames, `builtin_type_name_shadowing_spec.spl` 3/3 + scilib/df/generics specs). *(Flagged for post-Dec-4 Fable re-review; self-hosted stage rebuild pending.)* |

---

## 2. Exact P3 Shard Counts on `release/1.0.0` (`7ddc0303bfb`)

Observed across all `doc/08_tracking/bug/db/*.sdn` (`bugs` / `bugs_active` rows with `severity == P3`):

| Status | Count |
|---|---:|
| `closed` | 302 |
| `fixed` | 146 |
| `fix-implemented-verification-pending` | 94 |
| `verified` | 9 |
| `resolved-duplicate` | 4 |
| `closed-obsolete` | 3 |
| `resolved-disappeared` | 1 |
| `blocked` | 4 |
| `open` | 65 |
| `fixing` | 20 |
| **Total P3 shards** | **648** |
| **Remaining `open` + `fixing`** | **85** |

---

## 3. Categorized Remaining `open` / `fixing` P3 Inventory (85 items)

### A. Postponed CSS / HTML / Web / Browser Rendering & JS Engine (11 items)
Explicitly out of scope / postponed per owner directive:
- `js_subset_interpreter_limitations_2026-06-30` (`fixing`)
- `web_grid_auto_track_takes_full_width_with_flex_item_2026-11-27` (`fixing`)
- `web_inline_block_flex_percent_margin_item_1px_2026-11-27` (`fixing`)
- `web_render_4x_run_phase_glyph_raster_cost_2026-11-28` (`open`)
- `web_render_af_cedilla_hint_differs_from_chrome_2026-11-28` (`open`)
- `web_render_af_latin_port_wall_clock_ab_owed_2026-11-28` (`open`)
- `web_render_af_non_latin_styles_not_ported_2026-11-28` (`open`)
- `web_render_backend_api_spec_perf_2026-06-05` (`fixing`)
- `web_render_flex_button_device_width_gate_mismatch_2026-11-28` (`open`)
- `web_render_sized_button_label_center_subpixel_2026-11-29` (`open`)
- `wm_scene_web_lane_layout_scrambled_2026-07-03` (`fixing`)

### B. Host / Platform / GPU / Hardware / Stage-2 Bootstrap Blockers (18 items)
Blocked on non-Windows OS hosts, hardware/display WSI devices, CUDA/OpenSSL/extern runtime additions, or LLVM stage-2 self-host builds:
- `bin_simple_is_seed_aarch64_stage3_blocked_2026-09-04` (`fixing`)
- `cuda_interpreter_f64_compute_ops_sentinel_2026_11_26` (`open`)
- `deployed_simple_runtime_missing_blocks_mcdc_rt_hal_2026-08-25` (`open`)
- `docker_cross_language_profile_native_link_2026-06-08` (`open`)
- `engine2d_focused_window_corner_aa_device_differs_from_cpu_2026-11-26` (`open`)
- `engine2d_vulkan_window_8k_gate_is_device_present_proxy_2026-08-31` (`open`)
- `gui_vulkan_window_blank_wsi_capture_2026-08-19` (`open`)
- `layout_gpu_semantic_device_boundary_2026-07-31` (`fixing`)
- `macos_full_cli_gui_admission_process_proof_2026-07-27` (`fixing`)
- `native_cache_misses_identical_second_build_2026-09-13` (`open`)
- `native_jit_crypto_tls13_pbkdf2_no_extern_c_implementation` (`fixing`)
- `no_general_spl_to_svmg_path_blocks_dap_gpu_attach_2026-08-09` (`open`)
- `notebook_cuda_exec_jit_lane_not_implemented_2026-08-08` (`fixing`)
- `platform_module_shadowing_and_unknown_import_segv_2026-09-01` (`open`)
- `self_hosted_symbol_table_hirtype_garbage_at_rest_2026-08-31` (`open`)
- `tcp_peer_probe_feature_missing_2026-09-16` (`open`)
- `tls_no_fd_upgrade_blocks_starttls_2026-08-25` (`open`)
- `unwrap_still_rebinds_to_poll_unwrap_at_closure_scale_2026-09-13` (`open`)

### C. Repo-Wide Censuses, Perf/Timeout Budgets, Deferred Features & Structural Follow-ups (56 items)
Larger cross-cutting sweeps, check-script audits, snapshot-clobber recovery, perf/memory ceilings, and deliberately deferred features (`zstd_fse_compressed_block_deferred_2026-06-15`, `lzma_full_range_model_deferred_2026-06-15`, `smf_enum_def_serializes_variant_names_only_2026-08-21`, `use_list_names_never_checked_2026-08-04` / `undefined_import_called_exits_zero_2026-08-17` kept warn-only by Owner Decision 3, `windows_path_duality_native_vs_shell_tmp_2026-09-18` partial 133-file `rt_file_*` migration remaining, `windows_mcp_native_build_blocked_at_hir_entry_2026-09-01` 300s compile-budget follow-up, etc.).
