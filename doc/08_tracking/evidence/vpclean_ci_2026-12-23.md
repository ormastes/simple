# Bug-tracker cleanup, CI and platform rows (2026-12-23)

The lane had 42 rows. Other lanes had closed four of them before; they are unchanged here:
`armv7_windows_backend_plugin_target_rejected_2026_10_26`,
`coordinator_per_child_blocking_probe_16ms_round_2026-12-16`,
`stage3_native_build_heap_corruption_c0000374_2026_11_08`,
`windows_bootstrap_cmp_authority_missing`.

Host: linux aarch64. Source: `86d1f36225d2b7c5925700795d1aed3e46335532`.
Seed: `7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`.
Stage 2: `12300caf1aed9aeed21b232843595e7bdff750f95257bca5766b48df645b4eb7`,
built from `eefba6a212f834f738da33261ca7a7b9d0d8344f`. It is older than the source above.

## Runs on this host

| Run | Result |
|---|---|
| seed `test test/02_integration/app/compiler_inventory_directory_alias_spec.spl --mode=interpreter` | 1/1, exit 0, 18 s |
| seed `test test/01_unit/lib/scv/alias_inventory_reason_and_plain_checkout_spec.spl --mode=interpreter` | 5/5, exit 0, 8 s |
| `sh scripts/check/check-bootstrap-portability.shs`, before the change | exit 1: `baremetal string char text result missing`, x86_32 |
| the same command, after the change | `Bootstrap portability contract PASS`, exit 0 |

## Reopened

- `mem_infra_parity_specs_cranelift_arm_demotes_to_interpreter_2026-08-09`: guard pages are not
  implemented on Windows. `mem_guard.rs` lines 271 and 346 are stubs that return `None` and `false`.
  The Windows run of 2026-12-19 is 3/5 for this reason (receipt `p5_laneb_w6_guard_parity_fail`).
- `windows_p4_scv_admission_compiler_import_rss_2026_11_30`: the repeated decode is fixed, the
  memory is not. On 2026-12-19 `simple-stage2-gnu.exe` (source
  `2c324509efa352e827ff7352e9f561c3725e8d3b`, sha256
  `0389ffdc3cf73847b0ebc3f6a213879292ecdb2ab6581a368f244c7d6dcfc8c2`), which contains the fix, grew to
  56,349 MiB while it ran `native_build_worker_exit_receipt_spec.spl`. The report was more than 6 GiB.
  This lane did not repeat the measurement on Windows. The value comes from log 4 of the row.

## Fail receipts that are not a reason to reopen

- `win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16`: the provider is
  now implemented and its checks pass. A rebuilt Windows Stage 2 must still start the HIR pool.
- `windows_production_dynamic_backend_provider_incomplete_2026-10-05`: the source is wired. The CI link that failed is
  older than the last change (`9474069292d`).
- `windows_core_http_client_unavailable_2026_10_27`: the failed run was superseded on 2026-12-23; the HTTP probe passes 15/15.
- `test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07`: the failure is a timeout, not the reported panic.
- `stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16`: the run hit the 4500 s limit. A rerun with
  explicit limits was started on 2026-12-23.

## Other rows

- `t32_directory_alias_snapshot_provider_missing_2026_10_12`: closed, see "Second batch".
- `nativeall_process_capture_tuple_provider_missing_2026_11_06`: held, see "Second batch".
- `compiler_lib_order_flakes_condvar_snapshot_discriminants_2026-12-13`: closed, see "Second batch".
- `bootstrap_portability_prefix_owner_drift_2026_10_12`: the old condition said that this host has the FreeBSD 14.4
  images. It has only a cloud-init seed ISO. Corrected.
  The gate `check-bootstrap-portability.shs` had failed since `7aea5901c5c`. That commit dropped a redundant cast in
  `rt_string_char_at` for x86_32; the function is correct. The gate now accepts the call with and without the cast.
- `stage3_scv_inventory_noncanonical_2026_09_20` had no condition. It now has the FreeBSD condition of its sibling
  `stage3_scv_inventory_noncanonical_and_stage2_struct_push_segv_2026-09-20`.

## Held: one condition for each row

These rows stay `verification_pending`. None was run on its platform in this lane. Commands and expected results are in the
shards and in `doc/07_guide/infra/tracking/platform_verification_checklist_1.0.0.md`.

| Bug | Missing condition |
|---|---|
| `windows_stage4_compiler_backfill_capsule_missing_2026-12-15` | Windows x86_64, Stage 4 (MSVC) |
| `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16` | Windows x86_64, Stage 4 (MSVC) |
| `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout` | Windows x86_64, Stage 4 (MSVC) |
| `test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07` | Windows x86_64, Stage 4 (MSVC) |
| `windows_core_http_client_unavailable_2026_10_27` | Windows x86_64, Stage 4 (MSVC) |
| `windows_mcp_native_build_blocked_at_hir_entry_2026-09-01` | Windows x86_64, Stage 4 (MSVC) |
| `windows_production_dynamic_backend_provider_incomplete_2026-10-05` | Windows x86_64, Stage 4 (MSVC) |
| `cross_target_link_no_runtime_2026_10_26` | Windows x86_64, Stage 4 (MSVC) |
| `os_crypto_native_failures_2026_10_31` | Windows x86_64, Stage 4 (MSVC) |
| `compatibility_aliases_retained_unreachable_targets_2026-07-19` | Windows x86_64, Rust seed of Phase 1 (MSVC); macOS arm64, Stage 4 |
| `phase2_candidate_native_smokes_access_violation_2026_11_02` | Windows x86_64, Stage 2 (mingw) |
| `win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16` | Windows x86_64, Stage 2 (mingw) |
| `stage2_matrix_compiler_cli_build_exceeds_campaign_serial_nm_codegen_2026-12-14` | Windows x86_64, Stage 2 (mingw) |
| `stage2_hir_lower_worker_dies_exit_minus1_no_diagnostic_2026-12-16` | Windows x86_64, Stage 2 (mingw) |
| `windows_stage_runnable_pe_admission_2026-11-07` | Windows x86_64, Stage 2 (mingw) |
| `phase2_one_thread_mir_admission_frontend_share_2026-12-15` | Windows x86_64, second Stage 2 (mingw, one thread) |
| `bootstrap_older_compiler_runtime_source_list_skew_2026-12-15` | Windows x86_64, Stage 3 |
| `BUG-STAGE3-RESUME-SOURCE-POLICY-20261011` | Windows x86_64, Stage 3 |
| `host_config_stage3_file_workers_zero_refused_2026-12-17` | Windows x86_64, Stage 3 |
| `nativeall_process_capture_tuple_provider_missing_2026_11_06` | Windows x86_64, no Stage 4 needed |
| `bug_claim_cross_namespace_lock_recovery_2026_11_29` | Windows x86_64, no Stage 4 needed |
| `host_env_wsl_inherits_windows_host_config_2026-12-17` | Windows x86_64, no Stage 4 needed |
| `engine2d_vulkan_swapchain_registry_disconnect_2026-08-11` | Windows x86_64, no Stage 4 needed |
| `bootstrap_macos_blocked_seed_compile_and_linux_only_stage3_authority_2026-09-06` | macOS arm64, Stage 2 and 3 |
| `stage3_macos_full_graph_hir_sigsegv_2026_09_21` | macOS arm64, Stage 2 and 3 |
| `stage3_selfhost_zerokind_compile_specialized_template_release_macos_2026-09-05` | macOS arm64, Stage 2 and 3 |
| `self_hosted_symbol_table_hirtype_garbage_at_rest_2026-08-31` | macOS arm64, Stage 2 and 3 |
| `stage3_resume_darwin_rss_cap_and_self_count_admission_traps_2026-11-13` | macOS arm64, Stage 2 and 3 |
| `stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16` | macOS arm64 24 GB, Stage 2 |
| `native_backend_spec_compile_killed_wall_timeout_macos_2026-10-30` | macOS arm64, Stage 4 |
| `macos_vulkan_2d_vector_font_empty_batch_native_fault_2026-07-26` | macOS arm64, Stage 4 |
| `bootstrap_portability_prefix_owner_drift_2026_10_12` | FreeBSD 14.4 guest, Stage 2 and 3 |
| `smf_aarch64_elf_relocations_dropped_2026-11-13` | FreeBSD 14.4 guest, no Stage 2 |
| `stage3_scv_inventory_noncanonical_2026_09_20` | FreeBSD 14.4 guest, Stage 2 |

## Second batch

Tree `628a7d1b2e2`, same Stage 2 as above.

| Run | Result |
|---|---|
| Stage 2 `native-build` of `test/fixtures/repro/vpclean_ci/directory_alias_import.spl` | exit 0, 378 s; the source snapshot contains `src/app/t32_cli/access_error.spl` |
| the built program | `alias import ok`, exit 0 |
| Stage 2 `native-build` of `test/fixtures/repro/vpclean_ci/dead_function_strip.spl` | exit 0, 33 s; prints `live 3`; `nm` does not list the unreachable function |
| seed `compile` and `run` of `test/fixtures/repro/vpclean_ci/smf_sum.spl` | `sum=45`, both exit 0 |
| `sh test/01_unit/scripts/bootstrap_current_owner_contract_test.shs` | PASS |
| Stage 2 `run` of `native_build_worker_exit_receipt_spec.spl` | stopped at 900 s before the HIR phase, peak 5.2 GB: no result |
| Stage 2 `native-build` of `process_capture_owned_result_spec.spl` | stopped at 1200 s while it compiled modules: no result |

- Closed: `t32_directory_alias_snapshot_provider_missing_2026_10_12`. The children that the report says were
  missing are in the snapshot of a native build, and a program that imports one of them runs. Reproducer:
  `compiler_inventory_directory_alias_spec.spl` 1/1. Prevention:
  `alias_inventory_reason_and_plain_checkout_spec.spl` 5/5. The Windows smoke passed on 2026-12-18. No Stage 3
  bootstrap was run; the native build admits its source snapshot in the same way.
- Unchanged: `windows_p4_scv_admission_compiler_import_rss_2026_11_30` stays open on the Windows measurement, and
  `nativeall_process_capture_tuple_provider_missing_2026_11_06` stays held.
- Five platform rows now name fixtures that exist and full commands. For
  `bootstrap_portability_prefix_owner_drift_2026_10_12` the FreeBSD command is `--full`, because `--smoke` only
  boots the guest.

### Seed test order (`compiler_lib_order_flakes_condvar_snapshot_discriminants_2026-12-13`, closed)

Tree `39cc3f9b0eb`, debug build of `simple-compiler`. "Without the fix" means that the `lock_test_registry()` line at
`concurrency.rs:1368` was removed for one build and then put back; `src` has no difference to the commit.

| Run | As committed | Without the fix |
|---|---|---|
| `seed_concurrency_registry_test_order_reproducer_spec.spl` | 1/1 | 0/1 |
| `seed_process_global_state_tests_parallel_prevention_spec.spl` | 2/2 | 1/2 |
| the two tests alone, eight threads, 20 runs | 20 pass | 17 fail: `unknown SFFI mutex handle` or `unknown SFFI condvar handle` |

- The first version of the reproducer named the tests wrongly, matched no test and failed on its own count check. The
  results above are from the corrected version, run after the source was restored.
- The fault is only in Rust tests, and the close gate accepts only `_spec.spl` files, so the specs run `cargo test`.
- Both specs ran uncommitted on `39cc3f9b0eb` and arrived unchanged in `864d946c5e9`. The copies made at 21:28:38, before
  the runs in this table (21:33 to 21:40), and the committed files have the same sha256: `a67a6800b926fbb4` (reproducer) and
  `1546afaca5b04a3f` (prevention).
- Only the condition variable flake was shown to fail without its fix. The snapshot and ordinal tests pass in the
  prevention spec; their fixes were not reverted.

### Corrections after review

Tree `864d946c5e9` plus the two new fixture files.

- `t32_directory_alias_snapshot_provider_missing_2026_10_12`: the native build log has `phase=smf_package state=failure
  failed=1`. This phase writes a `.smf` copy to the build cache after the link. It does not touch the closure, which rests on
  the source snapshot and on the built program. `compile --format=smf` of the same file gives the reason: `SMF part
  lib.common.types: extracted empty code section`. Filed as `smf_package_refuses_module_without_code_2026-12-23`.
- `windows_production_dynamic_backend_provider_incomplete_2026-10-05`: `native-build` accepts `--backend-plugin`; Stage 2 opens
  the named file with `dlopen`. The Cranelift DLL also needs `--backend cranelift --runtime-bundle core-c-bootstrap`; without
  the bundle the answer is `BUILD-MODE-E-CAPABILITY`. The condition now has one command for each DLL. No real DLL was loaded.
- `compatibility_aliases_retained_unreachable_targets_2026-07-19`, Windows half:

| Run on this host | Result |
|---|---|
| seed `native-build` of `compat_alias_main.spl`, `SIMPLE_NATIVE_BUILD_RUST=1 SIMPLE_NO_STUB_FALLBACK=1` | `Generating 2 compatibility aliases`; prints `alias 42`; `nm` lists the live alias and target, not the dead ones |
| Stage 2 `native-build` of the same file | refused: the `extern fn` is `declared but not implemented anywhere`. Only the Rust seed generates aliases |
| the seed's two `x86_64-pc-windows-msvc` module objects, two aliases written as `stubs.rs` writes them, `lld-link -opt:ref` on Linux, no runtime | the dead alias and its target stay in the image |

The last row predicts a failure on Windows; it is not a Windows run. The function sections of the seed objects are not
COMDAT, so `lld-link` keeps the dead caller, and the caller pulls the alias out of its archive.
