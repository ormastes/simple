# 116 of 325 C self-checks of the runtime are run by no script or workflow

**Status:** CLOSED (2026-12-29)
**Date:** 2026-12-24
**Closed:** 2026-12-29 (Wave 5F-11b)

## Resolution (2026-12-29)

- Added `scripts/check/check-c-runtime-selfchecks.shs`: a POSIX `sh` runner that parses the canonical core-C source roster directly from `src/compiler/70.backend/backend/runtime_compiler.spl`, builds `libsimple_core_c.a` once in a temp directory, and compiles/executes every `src/runtime/test/*.c` in deterministic sorted order with bounded parallelism (`--jobs 4`), strict verdict classification (`PASS`, `SKIP`, `FIXTURE`, `HARNESS`, `FAIL`, `UNBUILT`), and a 10-fixture `--selftest`.
- Audited all 376 `src/runtime/test/*.c` files on Linux x86_64 (`clang` + `lld`, `--jobs 4`):
  - **255 PASS, 55 SKIP, 21 FIXTURE, 45 HARNESS, 0 FAIL, 0 UNBUILT** in **47s**.
  - Fixed 6 test issues uncovered by the full sweep:
    1. `rt_cranelift_bridge_stub_named_trap_selfcheck.c` & `rt_cranelift_bridge_stub_smoke_selfcheck.c`: set `prctl(PR_SET_DUMPABLE, 0)` on Linux child processes before intentional `SIGABRT` traps so `apport`/coredump handlers do not stall >30s.
    2. `rt_bootstrap_c_lane_fs_env_selfcheck.c`: updated `rt_file_canonicalize` check from stale lexical normalization to the real `realpath(3)` contract (existing path resolution + `nil` on missing path).
    3. `rt_core_exports_behaviour_selfcheck.c`: updated `bytes.round_trip` from stale lossy UTF-8 repair to the strict UTF-8 contract matching `runtime_core_io_exports.c`.
    4. `rt_core_c_utf8_math_array_twin_parity_selfcheck.c`: passed tagged `rt_value_int(...)` to packed `[u8]` `rt_array_push` and checked exact `rt_math_cbrt(-8.0) == -2.0` plus 1-ULP tolerance for glibc `cbrt(-27.0)`.
    5. `runtime_linux_group_start_ownership_selfcheck.c`: resolved `/bin/true` via `realpath()` so `usrmerge`/`uutils` symlinks do not trip `O_NOFOLLOW` `ELOOP`.
- Wired into `.github/workflows/runtime-link-completeness-platforms.yml` (Linux lane + `pull_request`/`push` `paths` filters).
- Pinned by `test/01_unit/runtime/c_runtime_selfcheck_runner_repro_spec.spl` (3/3 PASS) and `test/01_unit/runtime/c_runtime_selfcheck_runner_prevention_spec.spl` (3/3 PASS).

## Original report (2026-12-24)

Found by text search on release 4ad7e1b71c2; `src/runtime/test` is unchanged up to d5e2b129740. None of the 116 was run for
this record, so nothing here says that one of them is red.

- 103 files are named only in `scripts/check/runtime_source_list_parity_baseline.txt`. That is a list; it runs nothing.
- 13 files, marked **no mention**, are named nowhere under `scripts`, `.github`, `config`, `test`, `src/compiler_rust`,
  `src/app` or `src/lib`.

One lane covers them all, and no workflow, gate or script was found that calls it:

```
bin/simple test --kind=c-runtime
```

(`src/app/test_runner/nogc_sync_mut/test_kinds.spl`; `--kind=c-runtime --list` only lists them. A file that cannot be built
counts as UNBUILT, never as passed.)

**Next:** the runtime lane (L33) runs it once, records what is red, and gives it a place in an automatic job.

## The files

- async_driver_iocp_smoke_selfcheck
- credential_atomic_mode_selfcheck **no mention**
- d3d12_core_selfcheck **no mention**
- directx_core_fence_timestamp_selfcheck **no mention**
- directx_core_replay_selfcheck
- enum_mixed_owner_selfcheck
- enum_renderer_selfcheck
- hosted_cocoa_frame_selfcheck
- linux_container_containment_v1_selfcheck
- linux_container_kernel_observation_v1_selfcheck
- linux_container_user_observation_v1_selfcheck
- local_unix_external_peer_v1_selfcheck
- local_unix_fork_origin_v1_selfcheck
- local_unix_scm_receive_v1_selfcheck
- native_shell_thread_isolation_selfcheck
- process_capture_legacy_close_range_selfcheck
- process_owned_child_selfcheck
- process_piped_split_stdin_close_selfcheck **no mention**
- process_tree_retirement_fault_selfcheck
- rt_any_text_entrypoints_lowaddr_sweep_selfcheck
- rt_array_free_deep_selfcheck
- rt_array_get_option_selfcheck **no mention**
- rt_array_hardening_selfcheck
- rt_array_insert_selfcheck
- rt_array_min_selfcheck
- rt_array_take_sum_weak_selfcheck
- rt_bootstrap_c_lane_atomic_math_time_selfcheck
- rt_bootstrap_c_lane_bucket2_misc_selfcheck
- rt_bootstrap_c_lane_fs_env_selfcheck
- rt_bootstrap_c_lane_live_stubs_selfcheck
- rt_carbon_perf_parity_selfcheck
- rt_collection_remove_selfcheck
- rt_console_utf8_selfcheck
- rt_core_abi_untested_selfcheck
- rt_core_c_formula_symbols_selfcheck
- rt_cranelift_bridge_stub_named_trap_selfcheck
- rt_cranelift_bridge_stub_smoke_selfcheck
- rt_dict_float_key_exactness_selfcheck
- rt_dict_free_deep_selfcheck
- rt_dict_registry_selfcheck
- rt_dict_scope_read_selfcheck
- rt_dict_struct_key_hash_selfcheck **no mention**
- rt_driver_eviction_reclaim_selfcheck
- rt_event_loop_token_selfcheck
- rt_f64_array_semantics_selfcheck
- rt_file_atomic_write_concurrent_selfcheck
- rt_file_lock_crt_close_selfcheck
- rt_fork_registry_freeze_selfcheck
- rt_gui_event_dynload_selfcheck
- rt_gui_html_dynload_selfcheck
- rt_heap_aux_live_bytes_selfcheck
- rt_hosted_safe_artifact_v1_selfcheck
- rt_hosted_safe_artifact_v1_unsupported_selfcheck
- rt_host_isa_cpuid_parity_selfcheck
- rt_index_get_text_codepoint_selfcheck
- rt_io_runtime_fs_shell_core_c_selfcheck
- rt_lexer_slice_and_file_read_selfcheck
- rt_literal_intern_sparse_selfcheck **no mention**
- rt_m3_atomic_publication_selfcheck
- rt_memory_headroom_darwin_selfcheck **no mention**
- rt_option_float_tagged_selfcheck
- rt_option_release_local_selfcheck **no mention**
- rt_process_owned_win32_selfcheck
- rt_process_spawn_inherit_selfcheck
- rt_runtime_kind_probes_core_c_selfcheck
- rt_secure_temp_dir_split_handle_abi_selfcheck
- rt_secure_temp_split_native_all_selfcheck
- rt_shared_inline_selfcheck
- rt_shared_win_mprotect_selfcheck
- rt_sosix_darwin_image_selfcheck
- rt_sosix_directory_roots_v1_selfcheck
- rt_stdin_read_char_raw_selfcheck
- rt_terminal_size_selfcheck **no mention**
- rt_text_data_pointer_nul_ops_selfcheck
- rt_text_eq_any_nil_sentinel_selfcheck
- rt_text_eq_any_untagged_smallint_selfcheck
- rt_thread_local_i64_selfcheck
- rt_to_string_registry_selfcheck
- rt_transient_persistent_raw_root_selfcheck
- rt_transient_plan_unbounded_selfcheck
- rt_transient_scope_compact_selfcheck **no mention**
- rt_utf8_freestanding_well_formed_selfcheck
- rt_value_as_int_text_decode_selfcheck
- rt_value_int_wide_selfcheck
- rt_win_crash_mode_selfcheck **no mention**
- rt_windows_env_snapshot_selfcheck
- rt_windows_msvc_entrypoints_selfcheck
- rt_windows_platform_spawn_async_stdio_selfcheck
- rt_windows_private_post_rename_selfcheck
- rt_windows_private_read_v2_selfcheck
- rt_win_excl_file_selfcheck
- rt_win_io_conformance_selfcheck
- rt_write_u32s_to_raw_selfcheck
- runtime_audio_pcm_selfcheck
- runtime_fork_resource_selfcheck
- runtime_glfw_selfcheck
- runtime_host_file_exports_selfcheck
- runtime_linux_group_argv_env_cwd_selfcheck
- runtime_process_deferred_admission_v6_selfcheck
- runtime_process_managed_session_selfcheck
- runtime_process_observation_reserved_v4_darwin_selfcheck
- runtime_process_observation_v4_win32_selfcheck **no mention**
- runtime_process_owned_input_v3_selfcheck
- runtime_process_owned_loader_env_linux_selfcheck
- runtime_process_owned_pinned_integration_selfcheck
- runtime_process_owned_v3_adapter_selfcheck
- runtime_process_pin_dynamic_elf_linux_selfcheck
- runtime_process_submission_admission_v5_darwin_selfcheck
- runtime_process_submission_admission_v5_linux_selfcheck
- runtime_process_submission_admission_v5_selfcheck
- scilib_bits_solver_selfcheck
- text_sort_selfcheck
- workspace_executable_preparation_v1_selfcheck
- workspace_storage_fork_origin_v1_selfcheck
- workspace_storage_owner_v1_selfcheck
- workspace_storage_windows_owner_v1_selfcheck
