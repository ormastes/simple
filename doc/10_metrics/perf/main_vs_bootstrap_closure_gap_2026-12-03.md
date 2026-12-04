# Closure gap: `src/app/cli/main.spl` vs `src/app/cli/bootstrap_main.spl`

- Date: 2026-12-03 (PRE-REBASE snapshot; counts below are NOT current)
- Base commit: a734a058b11 (release/1.0.0 before 854093300ce). After rebasing onto 854093300ce the walks measure main 1851 / bootstrap_main 1667 (ratchet ceilings); this gap table was not regenerated.
- Method: BFS over `driver_closure_import_specs_v1` + `driver_resolve_closure_import_v1` + `driver_closure_native_owner_v1` (as `test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl`); main uses the full root list, bootstrap_main omits `src/compositions/cuda_disabled`. Sets are unique physical files.
- Totals: main 2003, bootstrap_main 1727, only in main 301, only in bootstrap_main 25

## In main only (not in bootstrap_main)

| Group | Files |
|---|---:|
| `src/lib/nogc_sync_mut/test_runner` | 54 |
| `src/compiler/99.loader` | 32 |
| `src/lib/nogc_async_mut/test_runner` | 26 |
| `src/app/build` | 21 |
| `src/app/cli` | 18 |
| `src/compiler/80.driver` | 18 |
| `src/app/io` | 17 |
| `src/os/smf` | 10 |
| `src/app/test_runner_new` | 9 |
| `src/lib/nogc_sync_mut/io` | 7 |
| `src/lib/nogc_async_mut/io` | 6 |
| `src/lib/common` | 5 |
| `src/lib/common/traceability` | 5 |
| `src/app/startup` | 4 |
| `src/lib/nogc_async_mut/daemon_sdk` | 4 |
| `src/lib/nogc_sync_mut/daemon_sdk` | 4 |
| `src/lib/nogc_sync_mut/mcdc` | 4 |
| `src/lib/nogc_sync_mut/sosix` | 4 |
| `src/lib/nogc_sync_mut/spec` | 4 |
| `src/app` | 3 |
| `src/app/check` | 3 |
| `src/lib/common/plugin` | 3 |
| `src/lib/crypto` | 3 |
| `src/app/compiler_entrypoint` | 2 |
| `src/lib/common/compress` | 2 |
| `src/lib/common/crypto` | 2 |
| `src/lib/common/structural` | 2 |
| `src/lib/common/task_runner` | 2 |
| `src/lib/common/test_runner` | 2 |
| `src/lib/gc_async_mut/io` | 2 |
| `src/lib/nogc_async_mut` | 2 |
| `src/lib/nogc_async_mut/cli` | 2 |
| `src/lib/nogc_sync_mut/gpu` | 2 |
| `src/lib/nogc_sync_mut/sffi` | 2 |
| `src/app/build_progress` | 1 |
| `src/app/clean` | 1 |
| `src/app/compile` | 1 |
| `src/app/provider_cli` | 1 |
| `src/app/spipe_docgen` | 1 |
| `src/compiler/00.common` | 1 |
| `src/compiler/10.frontend` | 1 |
| `src/compiler/70.backend` | 1 |
| `src/compositions` | 1 |
| `src/lib/common/mem_infra` | 1 |
| `src/lib/common/processing` | 1 |
| `src/lib/nogc_async_mut/sffi` | 1 |
| `src/lib/nogc_sync_mut/composition` | 1 |
| `src/lib/nogc_sync_mut/fs` | 1 |
| `src/lib/sdn` | 1 |

## In bootstrap_main only (not in main)

| Group | Files |
|---|---:|
| `src/app/cli` | 7 |
| `src/lib/nogc_sync_mut/composition` | 5 |
| `src/compiler/80.driver` | 4 |
| `src/os/posix` | 3 |
| `src/app/io` | 2 |
| `src/os/smf` | 2 |
| `src/lib/common/sffi` | 1 |
| `src/os/kernel` | 1 |

## Appendix: full lists

### main only

<details><summary>full sorted list (301)</summary>

```
src/app/build/bootstrap_receipt_planner.spl
src/app/build/cli_entry.spl
src/app/build/doctor_cli.spl
src/app/build/sources_cli.spl
src/app/build/submodule_cli.spl
src/app/build/submodule_git_adapter.spl
src/app/build/submodule_inventory.spl
src/app/build/targets/backend_contracts.spl
src/app/build/targets/bootstrap_policy.spl
src/app/build/targets/build_explain.spl
src/app/build/targets/build_targets.spl
src/app/build/targets/change_classifier.spl
src/app/build/targets/provider_gate.spl
src/app/build/targets/provider_receipt.spl
src/app/build/targets/target_executor.spl
src/app/build/targets/target_plan_executor.spl
src/app/build/targets/target_resolve.spl
src/app/build/targets/targets_cli.spl
src/app/build/targets/targets_cli_exec.spl
src/app/build/trusted_git_process.spl
src/app/build/units_cli.spl
src/app/build_progress/cli.spl
src/app/check/check_options.spl
src/app/check/concurrency_lint.spl
src/app/check/sspec_source.spl
src/app/clean/main.spl
src/app/cli/_CliMain/args_and_os_commands.spl
src/app/cli/_CliMain/main_and_help.spl
src/app/cli/_CliMain/native_request_policy.spl
src/app/cli/_CliMain/startup_policy.spl
src/app/cli/check.spl
src/app/cli/check_options.spl
src/app/cli/cli_helpers.spl
src/app/cli/command_registry.spl
src/app/cli/dispatch/table.spl
src/app/cli/dispatch/types.spl
src/app/cli/help_surface_generated_data.spl
src/app/cli/help_surface_inventory.spl
src/app/cli/help_surface_report.spl
src/app/cli/main.spl
src/app/cli/optional_tool_dispatch_v1.spl
src/app/cli/repo_hygiene_gate.spl
src/app/cli/standalone_run.spl
src/app/cli/startup_aspect_packs.spl
src/app/compile/native.spl
src/app/compiler_entrypoint/admission.spl
src/app/compiler_entrypoint/index_compatibility.spl
src/app/io/_CliCommands/handler_commands.spl
src/app/io/_CliCommands/profile_policy_helpers.spl
src/app/io/_CliCommands/run_commands.spl
src/app/io/_CliCommands/sdn_config_reader.spl
src/app/io/_CliCompile/compile_opt_and_driver.spl
src/app/io/_CliCompile/native_variant_profile.spl
src/app/io/__init__.spl
src/app/io/aspect_params_env.spl
src/app/io/cli_commands.spl
src/app/io/cli_compile.spl
src/app/io/collection_profile_run.spl
src/app/io/feature_ports.spl
src/app/io/feature_registry.spl
src/app/io/file_shell.spl
src/app/io/jit.spl
src/app/io/jit_sffi.spl
src/app/io/strict_jit_run.spl
src/app/provider_cli/entry.spl
src/app/spipe_docgen/command_help.spl
src/app/startup/dynsmf_autoload.spl
src/app/startup/dynsmf_component_bridge.spl
src/app/startup/dynsmf_status.spl
src/app/startup/startup_planner.spl
src/app/test_cache_shared.spl
src/app/test_dep_graph_shared.spl
src/app/test_incremental_state_shared.spl
src/app/test_runner_new/cover_admission.spl
src/app/test_runner_new/json_wrapper.spl
src/app/test_runner_new/mcdc_gate_seam.spl
src/app/test_runner_new/sdn_worker_args.spl
src/app/test_runner_new/sdn_worker_protocol.spl
src/app/test_runner_new/sdn_wrapper.spl
src/app/test_runner_new/test_daemon_seam.spl
src/app/test_runner_new/test_runner_main.spl
src/app/test_runner_new/test_runner_worker_admission.spl
src/compiler/00.common/shared_lib_flags.spl
src/compiler/10.frontend/core/source_facts.spl
src/compiler/70.backend/linker/lib_smf_writer.spl
src/compiler/80.driver/driver_api.spl
src/compiler/80.driver/driver_api_codegen_backends.spl
src/compiler/80.driver/driver_api_compile_single.spl
src/compiler/80.driver/driver_api_core.spl
src/compiler/80.driver/driver_api_interpret.spl
src/compiler/80.driver/driver_api_native_single.spl
src/compiler/80.driver/driver_api_project_build.spl
src/compiler/80.driver/driver_api_types.spl
src/compiler/80.driver/driver_build/library_unit_digest_v1.spl
src/compiler/80.driver/driver_build/library_unit_role_v1.spl
src/compiler/80.driver/driver_build/source_inventory_v1.spl
src/compiler/80.driver/shb/shb_cache.spl
src/compiler/80.driver/shb/shb_extractor.spl
src/compiler/80.driver/shb/shb_hash.spl
src/compiler/80.driver/shb/shb_writer.spl
src/compiler/80.driver/watcher/watcher_client.spl
src/compiler/80.driver/watcher/watcher_lock.spl
src/compiler/80.driver/watcher/watcher_types.spl
src/compiler/99.loader/aspect_lifecycle_gate.spl
src/compiler/99.loader/aspect_pack_io.spl
src/compiler/99.loader/aspect_pack_section.spl
src/compiler/99.loader/compiler_ffi.spl
src/compiler/99.loader/compiler_sffi.spl
src/compiler/99.loader/hot_swap_pin.spl
src/compiler/99.loader/loader/exec_mapping.spl
src/compiler/99.loader/loader/exec_mapping_cleanup_v1.spl
src/compiler/99.loader/loader/generation_sweeper.spl
src/compiler/99.loader/loader/jit_context.spl
src/compiler/99.loader/loader/jit_instantiator.spl
src/compiler/99.loader/loader/mapping_lifetime_accounting_v1.spl
src/compiler/99.loader/loader/module_loader.spl
src/compiler/99.loader/loader/module_loader_lib_support.spl
src/compiler/99.loader/loader/module_loader_semantic.spl
src/compiler/99.loader/loader/module_loader_services.spl
src/compiler/99.loader/loader/object_mapper.spl
src/compiler/99.loader/loader/object_provider.spl
src/compiler/99.loader/loader/resource_lifecycle.spl
src/compiler/99.loader/loader/smf_cache.spl
src/compiler/99.loader/loader/smf_cache_manager.spl
src/compiler/99.loader/loader/smf_mmap_native.spl
src/compiler/99.loader/loader/smf_reloc_partition.spl
src/compiler/99.loader/metadata_symbols.spl
src/compiler/99.loader/module_loader_compat.spl
src/compiler/99.loader/module_resolver/var_resolution.spl
src/compiler/99.loader/runtime/__init__.spl
src/compiler/99.loader/segment_mapper.spl
src/compiler/99.loader/smf_cache.spl
src/compiler/99.loader/smf_mmap_native.spl
src/compiler/99.loader/smf_segment_load.spl
src/compiler/99.loader/unload_ownership.spl
src/compositions/backends_host_only/plugins/backend_registry/full_static_backend_registry.spl
src/lib/common/aspect_dynload_lifecycle_v1.spl
src/lib/common/aspect_pack.spl
src/lib/common/aspect_readiness.spl
src/lib/common/compress/deflate.spl
src/lib/common/compress/types.spl
src/lib/common/crypto/hmac.spl
src/lib/common/crypto/sha3.spl
src/lib/common/facet_registry.spl
src/lib/common/float_class_pure.spl
src/lib/common/mem_infra/config.spl
src/lib/common/plugin/instrumentation_aspect_pack.spl
src/lib/common/plugin/load_plan_receipt.spl
src/lib/common/plugin/negotiation.spl
src/lib/common/processing/backend_provider_admission.spl
src/lib/common/structural/component/descriptor.spl
src/lib/common/structural/parallel_commit/executable_mapping_receipt.spl
src/lib/common/task_runner/execution_schedule.spl
src/lib/common/task_runner/memory_admission.spl
src/lib/common/test_runner/native_framework_wrapper.spl
src/lib/common/test_runner/wrapper_filename.spl
src/lib/common/traceability/case_events.spl
src/lib/common/traceability/envelope_types_v1.spl
src/lib/common/traceability/model.spl
src/lib/common/traceability/schema.spl
src/lib/common/traceability/trace_ids_v1.spl
src/lib/crypto/sha1.spl
src/lib/crypto/sha3.spl
src/lib/crypto/types.spl
src/lib/gc_async_mut/io/cuda_sffi.spl
src/lib/gc_async_mut/io/vulkan_sffi.spl
src/lib/nogc_async_mut/cli/cli_util.spl
src/lib/nogc_async_mut/cli/log_modes.spl
src/lib/nogc_async_mut/daemon_sdk/client.spl
src/lib/nogc_async_mut/daemon_sdk/lock.spl
src/lib/nogc_async_mut/daemon_sdk/protocol.spl
src/lib/nogc_async_mut/daemon_sdk/types.spl
src/lib/nogc_async_mut/db_atomic.spl
src/lib/nogc_async_mut/io.spl
src/lib/nogc_async_mut/io/cuda_sffi.spl
src/lib/nogc_async_mut/io/event_loop.spl
src/lib/nogc_async_mut/io/pipe.spl
src/lib/nogc_async_mut/io/sysinfo_ops.spl
src/lib/nogc_async_mut/io/tcp.spl
src/lib/nogc_async_mut/io/vulkan_sffi.spl
src/lib/nogc_async_mut/sffi/coverage.spl
src/lib/nogc_async_mut/test_runner/checkpoint.spl
src/lib/nogc_async_mut/test_runner/doctest_runner.spl
src/lib/nogc_async_mut/test_runner/process_tracker.spl
src/lib/nogc_async_mut/test_runner/resource_governor.spl
src/lib/nogc_async_mut/test_runner/runner_lifecycle.spl
src/lib/nogc_async_mut/test_runner/sdoctest/config.spl
src/lib/nogc_async_mut/test_runner/sdoctest/extractor.spl
src/lib/nogc_async_mut/test_runner/sdoctest/glob.spl
src/lib/nogc_async_mut/test_runner/sdoctest/runner.spl
src/lib/nogc_async_mut/test_runner/sdoctest/types.spl
src/lib/nogc_async_mut/test_runner/shutdown.spl
src/lib/nogc_async_mut/test_runner/system_monitor.spl
src/lib/nogc_async_mut/test_runner/test_config.spl
src/lib/nogc_async_mut/test_runner/test_executor_composite.spl
src/lib/nogc_async_mut/test_runner/test_executor_parsing.spl
src/lib/nogc_async_mut/test_runner/test_manifest.spl
src/lib/nogc_async_mut/test_runner/test_manifest_scanner.spl
src/lib/nogc_async_mut/test_runner/test_result_wrapper.spl
src/lib/nogc_async_mut/test_runner/test_runner_args.spl
src/lib/nogc_async_mut/test_runner/test_runner_async.spl
src/lib/nogc_async_mut/test_runner/test_runner_coverage.spl
src/lib/nogc_async_mut/test_runner/test_runner_execute.spl
src/lib/nogc_async_mut/test_runner/test_runner_files.spl
src/lib/nogc_async_mut/test_runner/test_runner_fork.spl
src/lib/nogc_async_mut/test_runner/test_runner_modes.spl
src/lib/nogc_async_mut/test_runner/test_runner_output.spl
src/lib/nogc_sync_mut/composition/cli_registry.spl
src/lib/nogc_sync_mut/daemon_sdk/client.spl
src/lib/nogc_sync_mut/daemon_sdk/lock.spl
src/lib/nogc_sync_mut/daemon_sdk/protocol.spl
src/lib/nogc_sync_mut/daemon_sdk/types.spl
src/lib/nogc_sync_mut/fs/text_io.spl
src/lib/nogc_sync_mut/gpu/engine2d/sffi_dispatch.spl
src/lib/nogc_sync_mut/gpu/engine2d/sffi_vulkan.spl
src/lib/nogc_sync_mut/io/crypto_sffi.spl
src/lib/nogc_sync_mut/io/cuda_sffi.spl
src/lib/nogc_sync_mut/io/file_discovery.spl
src/lib/nogc_sync_mut/io/tcp.spl
src/lib/nogc_sync_mut/io/tcp_socket.spl
src/lib/nogc_sync_mut/io/vulkan_sffi.spl
src/lib/nogc_sync_mut/io/windows_resource_owner.spl
src/lib/nogc_sync_mut/mcdc/dynamic_aspect.spl
src/lib/nogc_sync_mut/mcdc/dynamic_probe.spl
src/lib/nogc_sync_mut/mcdc/probe_registry.spl
src/lib/nogc_sync_mut/mcdc/recorder.spl
src/lib/nogc_sync_mut/sffi/coverage.spl
src/lib/nogc_sync_mut/sffi/net.spl
src/lib/nogc_sync_mut/sosix/host_process_launch.spl
src/lib/nogc_sync_mut/sosix/memory_executable_v1.spl
src/lib/nogc_sync_mut/sosix/network.spl
src/lib/nogc_sync_mut/sosix/test_process.spl
src/lib/nogc_sync_mut/spec/dir_prevention.spl
src/lib/nogc_sync_mut/spec/in_development.spl
src/lib/nogc_sync_mut/spec/platform_os.spl
src/lib/nogc_sync_mut/spec/requires_feature.spl
src/lib/nogc_sync_mut/test_runner/checkpoint.spl
src/lib/nogc_sync_mut/test_runner/child_diagnostics.spl
src/lib/nogc_sync_mut/test_runner/collected_receipts.spl
src/lib/nogc_sync_mut/test_runner/compiler_select.spl
src/lib/nogc_sync_mut/test_runner/doctest_child_execution.spl
src/lib/nogc_sync_mut/test_runner/doctest_runner.spl
src/lib/nogc_sync_mut/test_runner/fixture_discovery.spl
src/lib/nogc_sync_mut/test_runner/gpu_lane_common.spl
src/lib/nogc_sync_mut/test_runner/in_development_policy.spl
src/lib/nogc_sync_mut/test_runner/mode_filter.spl
src/lib/nogc_sync_mut/test_runner/native_compile_contract.spl
src/lib/nogc_sync_mut/test_runner/native_execution_evidence.spl
src/lib/nogc_sync_mut/test_runner/native_owned_process.spl
src/lib/nogc_sync_mut/test_runner/native_test_source_stage.spl
src/lib/nogc_sync_mut/test_runner/parallel_progress.spl
src/lib/nogc_sync_mut/test_runner/process_tracker.spl
src/lib/nogc_sync_mut/test_runner/resource_governor.spl
src/lib/nogc_sync_mut/test_runner/resource_policy.spl
src/lib/nogc_sync_mut/test_runner/runner_lifecycle.spl
src/lib/nogc_sync_mut/test_runner/runner_self_coverage.spl
src/lib/nogc_sync_mut/test_runner/rust_test_runner.spl
src/lib/nogc_sync_mut/test_runner/sdoctest/config.spl
src/lib/nogc_sync_mut/test_runner/sdoctest/discovery.spl
src/lib/nogc_sync_mut/test_runner/sdoctest/extractor.spl
src/lib/nogc_sync_mut/test_runner/sdoctest/glob.spl
src/lib/nogc_sync_mut/test_runner/sdoctest/runner.spl
src/lib/nogc_sync_mut/test_runner/sdoctest/transcript.spl
src/lib/nogc_sync_mut/test_runner/sdoctest/types.spl
src/lib/nogc_sync_mut/test_runner/shutdown.spl
src/lib/nogc_sync_mut/test_runner/source_route.spl
src/lib/nogc_sync_mut/test_runner/system_monitor.spl
src/lib/nogc_sync_mut/test_runner/test_config.spl
src/lib/nogc_sync_mut/test_runner/test_db_record.spl
src/lib/nogc_sync_mut/test_runner/test_db_trace_record.spl
src/lib/nogc_sync_mut/test_runner/test_executor_composite.spl
src/lib/nogc_sync_mut/test_runner/test_executor_lanes.spl
src/lib/nogc_sync_mut/test_runner/test_executor_parsing.spl
src/lib/nogc_sync_mut/test_runner/test_kinds.spl
src/lib/nogc_sync_mut/test_runner/test_lane_plan.spl
src/lib/nogc_sync_mut/test_runner/test_level_detect.spl
src/lib/nogc_sync_mut/test_runner/test_manifest.spl
src/lib/nogc_sync_mut/test_runner/test_manifest_scanner.spl
src/lib/nogc_sync_mut/test_runner/test_result_wrapper.spl
src/lib/nogc_sync_mut/test_runner/test_runner_args.spl
src/lib/nogc_sync_mut/test_runner/test_runner_async.spl
src/lib/nogc_sync_mut/test_runner/test_runner_coverage.spl
src/lib/nogc_sync_mut/test_runner/test_runner_execute.spl
src/lib/nogc_sync_mut/test_runner/test_runner_files.spl
src/lib/nogc_sync_mut/test_runner/test_runner_fork.spl
src/lib/nogc_sync_mut/test_runner/test_runner_metrics.spl
src/lib/nogc_sync_mut/test_runner/test_runner_modes.spl
src/lib/nogc_sync_mut/test_runner/test_runner_output.spl
src/lib/nogc_sync_mut/test_runner/trace_transport.spl
src/lib/nogc_sync_mut/test_runner/worker_memory.spl
src/lib/sdn/__init__.spl
src/os/smf/aspect_pack_directory.spl
src/os/smf/dynsmf_lifecycle.spl
src/os/smf/dynsmf_manifest_contract.spl
src/os/smf/dynsmf_owned_v2.spl
src/os/smf/dynsmf_session.spl
src/os/smf/dynsmf_snapshot.spl
src/os/smf/dynsmf_trust_registry.spl
src/os/smf/dynsmf_types.spl
src/os/smf/host_target.spl
src/os/smf/smf_dynlib.spl
```

</details>

### bootstrap_main only

<details><summary>full sorted list (25)</summary>

```
src/app/cli/bootstrap_driver_provider_client_v1.spl
src/app/cli/bootstrap_focused_native_build.spl
src/app/cli/bootstrap_identity.spl
src/app/cli/bootstrap_main.spl
src/app/cli/bootstrap_native_output_args.spl
src/app/cli/bootstrap_source_authority_route.spl
src/app/cli/bootstrap_surface_inspection_v1.spl
src/app/io/native_build_cache.spl
src/app/io/native_build_output_mode.spl
src/compiler/80.driver/bootstrap_api_fixed.spl
src/compiler/80.driver/bootstrap_api_low_memory.spl
src/compiler/80.driver/driver_native_surface_inspection_v1.spl
src/compiler/80.driver/driver_provider_compile_wire_v1.spl
src/lib/common/sffi/dyn_bytes_abi.spl
src/lib/nogc_sync_mut/composition/abi_digest.spl
src/lib/nogc_sync_mut/composition/cli_command_wire.spl
src/lib/nogc_sync_mut/composition/cli_provider_wire.spl
src/lib/nogc_sync_mut/composition/vector_kernel_contract.spl
src/lib/nogc_sync_mut/composition/vector_kernel_wire.spl
src/os/kernel/errno.spl
src/os/posix/dynlib.spl
src/os/posix/dynlib_sffi.spl
src/os/posix/host_dynlib_sffi.spl
src/os/smf/provider_loader.spl
src/os/smf/provider_query_wire.spl
```

</details>
