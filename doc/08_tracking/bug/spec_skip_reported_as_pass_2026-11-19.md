# `skip(name, reason)` called inside an `it` body is dropped and the example reports as passed

**Status:** OPEN (P2). `skip()` called in the body and the form `return "skip: <reason>"` are repaired. Open: cases that only print a skip message (section "Open").

## Symptom

`test/03_system/lib/slang/feature/slang_tts_live_spec.spl` run 4 (2026-11-19,
release seed `C:/dev/seeds/simple-release.exe`): `C:/dev/model` had been
deleted, so the gate took its `skip(...)` + `return` path. The runner printed

```
  ✓ synthesizes a sentence that ASR hears back
SPEC FILE VERDICT: ... outcome=OK declared>=1 executed=1 passed=1 failed=0 skipped=0
```

Nothing ran (no wav written, ~1 min instead of ~5), yet the verdict is a pass
with `skipped=0`. Log: `C:/dev/slang-logs/l5/tts_live_run4.log`.

## Where

`src/lib/nogc_sync_mut/spec.spl`:

- `skip()` (line ~651) is a DECLARATION, a sibling of `it`, not a statement for
  use inside an example body.
  - Aggregate mode: it calls `_aggregate_declare` (line ~147), which returns ""
    while `_aggregate_in_test` is set ("case declared from test or hook
    callback"), and `skip` then returns without counting anything.
  - Plain mode: `_run_test("skipped")` (line ~322) is false unless the filter is
    `skipped`, so it returns before `test_skipped` is incremented.
- `_execute_it` (line ~384) then sees `current_test_errors.len() == 0` and no new
  `pending`, and records the enclosing example as `pass` (line ~431).

So every gated spec of the shape

```
it "does the live thing":
    if not _live_enabled():
        skip("does the live thing", "needs ...")
        return
    ...
```

reports a pass when its gate is closed. `pending(reason)` inside a body is
counted correctly (the `test_pending > pending_before` branch). That is the
existing in-body primitive.

## Affected files (candidates)

`grep -rlE '^ {8,}(skip|_skip)\(' test --include=*.spl` = 73 files. Indentation of
8 or more columns means the call sits inside an example body (`describe` at 0,
`it` at 4). None defines its own `fn skip(`. Wrappers named `_skip` that end in
`skip()` are included. Each file still needs a per-call check; a few calls may
be in helpers that are never called from an example.

- `test/01_unit/app/build/clang_policy/native_ninja_controller_spec.spl`
- `test/01_unit/app/build/clang_policy/native_rebuild_barrier_spec.spl`
- `test/01_unit/browser_engine/fractional_advance_accumulation_spec.spl`
- `test/01_unit/lib/gc_async_mut/slang/model_executor/pure/tokenizer_spec.spl`
- `test/01_unit/lib/nogc_sync_mut/sffi/isa_feature_readback_spec.spl`
- `test/01_unit/lib/nogc_sync_mut/text_layout/advance_staging_pen_drift_spec.spl`
- `test/01_unit/lib/nogc_sync_mut/trace/xray_native_inprocess_patch_spec.spl`
- `test/01_unit/lib/runtime_family_forbidden_import_guard_spec.spl`
- `test/02_integration/app/bootstrap_builder/worker_execution_spec.spl`
- `test/02_integration/app/bootstrap_builder/worker_timeout_cleanup_spec.spl`
- `test/02_integration/app/bug_add_database_preservation_spec.spl`
- `test/02_integration/app/cli_debug_probe_live_context_spec.spl`
- `test/02_integration/app/devhub/messenger/devhub1_oss_interop_spec.spl`
- `test/02_integration/app/feature_gen_log_modes_spec.spl`
- `test/02_integration/app/mcpgdb_log_modes_spec.spl`
- `test/02_integration/app/pkg_manifest_write_spec.spl`
- `test/02_integration/app/portal/portal_server_spec.spl`
- `test/02_integration/app/scv_db_local_store_it_spec.spl`
- `test/02_integration/app/scv_db_offline_actor_it_spec.spl`
- `test/02_integration/app/scv_db_quarantine_store_it_spec.spl`
- `test/02_integration/app/scv_event_journal_spec.spl`
- `test/02_integration/app/scv_jj_mutating_adapter_spec.spl`
- `test/02_integration/app/scv_mvp_spec.spl`
- `test/02_integration/app/sj_daemon_mutual_exclusion_spec.spl`
- `test/02_integration/app/spec_coverage_log_modes_spec.spl`
- `test/02_integration/app/test_runner_cached_discovery_prefix_spec.spl`
- `test/02_integration/app/tooling/centralized_storage_roots_spec.spl`
- `test/02_integration/app/ui_access_sqlite_demand_rejection_spec.spl`
- `test/02_integration/app/ui_access_sqlite_provider_spec.spl`
- `test/02_integration/bootstrap/macos_process_live_spec.spl`
- `test/02_integration/bootstrap/macos_process_live_tmpdir_expansion_spec.spl`
- `test/02_integration/bootstrap/stage2_object_path_diagnostic_read_spec.spl`
- `test/02_integration/compiler/backend/cranelift_arithmetic_spec.spl`
- `test/02_integration/compiler/backend/cranelift_narrow_cast_spec.spl`
- `test/02_integration/compiler/backend/gnu_runtime_owner_index_spec.spl`
- `test/02_integration/compiler/backend/guarded_optional_reference_native_spec.spl`
- `test/02_integration/compiler/backend/llvm_env_get_local_owner_native_spec.spl`
- `test/02_integration/compiler/backend/optional_collection_provenance_native_spec.spl`
- `test/02_integration/compiler/frontend_offload_driver_spec.spl`
- `test/02_integration/gpu/engine2d_vulkan_damage_scoped_mirror_spec.spl`
- `test/02_integration/gpu/engine2d_vulkan_readback_unpack_cost_spec.spl`
- `test/02_integration/io/external_file_io_spec.spl`
- `test/02_integration/io/external_text_io_spec.spl`
- `test/02_integration/io/file_handle_nullable_read_spec.spl`
- `test/02_integration/io/file_text_session_spec.spl`
- `test/02_integration/io/sosix_stdin_session_spec.spl`
- `test/02_integration/io/sosix_tool_text_spec.spl`
- `test/02_integration/lib/io/process_observation_hal_capabilities_v4_spec.spl`
- `test/03_system/acceptance/gpu_tutorial_curriculum_acceptance_spec.spl`
- `test/03_system/app/build/feature/dist_build_staged_two_node_spec.spl`
- `test/03_system/app/build/feature/dist_build_two_node_spec.spl`
- `test/03_system/app/buildrunner/feature/hello_buildrunner_acceptance_spec.spl`
- `test/03_system/app/hardware/feature/kv260_simpleos_boot_silicon_spec.spl`
- `test/03_system/check/simpleos_kernel_fabricated_rt_symbol_guard_spec.spl`
- `test/03_system/lib/slang/feature/slang_caret_local_usage_spec.spl`
- `test/03_system/lib/slang/feature/slang_gpu_offload_live_spec.spl`
- `test/03_system/lib/slang/feature/slang_http_server_live_spec.spl`
- `test/03_system/lib/slang/feature/slang_kv_cache_live_exact_output_spec.spl`
- `test/03_system/lib/slang/feature/slang_kv_cache_live_spec.spl`
- `test/03_system/lib/slang/feature/slang_model_variety_live_spec.spl`
- `test/03_system/lib/slang/feature/slang_multimodal_live_spec.spl`
- `test/03_system/lib/slang/feature/slang_openai_conformance_in_development_spec.spl`
- `test/03_system/lib/slang/feature/slang_openai_conformance_live_spec.spl`
- `test/03_system/lib/slang/feature/slang_pooling_live_spec.spl`
- `test/03_system/lib/slang/feature/slang_pure_kv_cache_spec.spl`
- `test/03_system/lib/slang/feature/slang_pure_rocm_generate_spec.spl`
- `test/03_system/lib/slang/feature/slang_pure_sampling_spec.spl`
- `test/03_system/lib/slang/feature/slang_runner_dispatch_live_spec.spl`
- `test/03_system/lib/slang/feature/slang_tts_live_spec.spl`
- `test/03_system/os/rv64_ssh_live_login_in_qemu_spec.spl`
- `test/03_system/runtime/sosix_host_runtime_access_spec.spl`
- `test/03_system/tools/llm/slang_local_model_root_hello_spec.spl`
- `test/fixtures/spec_aggregate_registry/main.spl`

## Fix options (owner decision)

1. Make `skip()` called from inside a running example mark that example
   skipped: count `test_skipped`, and have `_execute_it` return "skip", like the
   pending branch.
2. Or reject it loudly, failing with "skip() inside an example; use pending()
   or a skip_if decorator", and migrate the files above.

Lane L5's spec writes a `SKIPPED:` line to its own record file as a stopgap
(commit dab01a0415a on `work/slang-l5-tts-20261117`).

## Rust seed fix (lane skipfix, 2026-11-23)

Option 1, in the seed's BDD handler (`src/compiler_rust/compiler/src/interpreter_call/bdd.rs`):

- New thread-local `BDD_SKIP_IN_IT`, reset when an `it` starts and in `clear_bdd_state`.
- The `skip` builtin arm: when called while an `it` body runs (`BDD_INSIDE_IT`), it sets the
  flag instead of being left alone. At describe level behaviour is unchanged
  (`record_describe_level_skip`).
- The `it` arm: if the flag is set, the example is recorded skipped
  (`BDD_IGNORED_TESTS`, `record_test_result(..., true, true)`) and printed
  `○ <name> (skip in body)`. Skip wins over a later failing expect or error.
  The Simple `skip()` body still prints its own `skipped (<reason>)` line, which the
  runner's `Results:` counter reads, so the new marker is worded not to count twice.

Tests (fail on old code, pass on new):

- Rust: `skip_in_example_tests` in bdd.rs (2 tests; `cargo test` log
  `C:/dev/slang-logs/skipfix/cargo_test2.log`, 2 passed).
- Spec: `test/01_unit/lib/spec/skip_in_it_body_spec.spl` (1 real pass, 2 in-body skips, one
  followed by a failing expect). Old seed: `passed=2 failed=1 skipped=0`
  (`new_spec_pinned_seed.log`). Fixed seed: `passed=1 failed=0 skipped=2`
  (`final_spec.log`).

Open: the deployed `C:/dev/seeds/simple-release.exe` and the pure-Simple runner
(`spec.spl`, handled by the skipfix-spl lane) do not have this fix until redeployed;
the 73 files above still rely on their `SKIPPED:` stopgap lines until then.

## Pure-Simple fix (lane skipfix-spl, 2026-11-23)

Option 1 is done in `src/lib/nogc_sync_mut/spec.spl`: `skip()` called while an example runs records it, and `_execute_it` returns "skip" and counts `test_skipped` (skip wins over a later pass or fail). Pinned by `test/01_unit/lib/nogc_sync_mut/spec_skip_in_body_spec.spl`, which drives `_execute_it` directly: on the old code 2 of 3 examples fail ("expected pass to equal skip"), on the new code 3 of 3 pass.

The seed's native `it` (bdd.rs, section above) never goes through `_execute_it`, so this test drives it directly.

## 2026-12-23: the same with `return "skip: <reason>"`

`test/fixtures/test_runner_single/all_skipped_spec.spl` returns such a text and prints a check mark: passed=1, skipped=0
(Rust seed 21c05364c248, linux aarch64, interpreter). The spec that guards this form,
`single_structured_evidence_precedence_spec.spl`, is red for that reason. Both seeds 471f3e4839dc and
21c05364c248 do this. The seed drops the value that an example returns, and the self-hosted `it` takes `block: fn()`, so
no runner can see the text. 38 spec files with 106 such cases used the form, besides the fixture of the runner. They are
changed, see the next section.
`skip()` called in the body is counted correctly by this seed.
## Cases that said `return "skip: ..."` (2026-12-23)

A second form of the same defect: a case returned a text that begins with `skip:`. Both runners drop the value, so the
case counted as passed. The condition and the reason of every such case are unchanged; it now calls `skip(name, reason)`
and returns. `check-spec-vacuity.shs` refuses the old form in `test/` and `examples/` (RETURNED_SKIP), without a baseline.

Measured with the Rust seed 21c05364c248 on linux aarch64, one run each before and after, passed / failed / skipped:
64 cases in 26 files counted as passed and are skipped now. A file with nothing but skips proves nothing here; the last
column names what it needs.

| spec | before | after | needs |
|---|---|---|---|
| `test/01_unit/os/crypto/rsa_contract_parity_spec.spl` | 6 / 0 / 0 | 4 / 0 / 2 |  |
| `test/02_integration/lib/security/live_kms_transport_spec.spl` | 4 / 0 / 0 | 0 / 0 / 4 | an enabled KMS or HSM service |
| `test/02_integration/os/port/disk_image_bake_spec.spl` | 9 / 0 / 0 | 3 / 0 / 6 |  |
| `test/02_integration/os/port/llvm/smoke_clang_spec.spl` | 3 / 8 / 0 | 0 / 8 / 3 |  |
| `test/02_integration/os/port/native_convergence_spec.spl` | 5 / 0 / 0 | 1 / 0 / 4 |  |
| `test/02_integration/sffi/rsa_sha512_reference_import_spec.spl` | 2 / 1 / 0 | 1 / 1 / 1 |  |
| `test/03_system/coverage/coverage_check_api_spec.spl` | 24 / 0 / 0 | 23 / 0 / 1 |  |
| `test/03_system/coverage/coverage_runtime_ffi_spec.spl` | 16 / 0 / 0 | 12 / 0 / 4 |  |
| `test/03_system/feature/baremetal/ghdl_generated_riscv32_boot_info_real_dtb_spec.spl` | 2 / 0 / 0 | 1 / 0 / 1 |  |
| `test/03_system/feature/baremetal/ghdl_generated_riscv32_ctrlflow_spec.spl` | 1 / 1 / 0 | 0 / 1 / 1 |  |
| `test/03_system/feature/baremetal/ghdl_generated_riscv32_linux_handoff_spec.spl` | 2 / 0 / 0 | 1 / 0 / 1 |  |
| `test/03_system/feature/baremetal/ghdl_generated_riscv32_loadext_spec.spl` | 1 / 1 / 0 | 0 / 1 / 1 |  |
| `test/03_system/feature/baremetal/ghdl_generated_riscv32_mailbox_spec.spl` | 2 / 0 / 0 | 1 / 0 / 1 |  |
| `test/03_system/feature/baremetal/ghdl_generated_riscv32_semihost_spec.spl` | 3 / 0 / 0 | 1 / 0 / 2 |  |
| `test/03_system/feature/baremetal/ghdl_generated_riscv32_smoke_spec.spl` | 2 / 0 / 0 | 1 / 0 / 1 |  |
| `test/03_system/feature/baremetal/ghdl_generated_riscv32_storestrobe_spec.spl` | 1 / 1 / 0 | 0 / 1 / 1 |  |
| `test/03_system/feature/baremetal/ghdl_generated_riscv32_storewidth_spec.spl` | 1 / 1 / 0 | 0 / 1 / 1 |  |
| `test/03_system/feature/baremetal/ghdl_riscv32_mailbox_spec.spl` | 16 / 0 / 0 | 8 / 0 / 8 |  |
| `test/03_system/hardware/rv32_external_formal_harness_spec.spl` | 10 / 0 / 0 | 8 / 0 / 2 |  |
| `test/03_system/os/port/alt_rootfs_disk_boot_spec.spl` | 3 / 0 / 0 | 0 / 0 / 3 | `SIMPLEOS_ALT_ROOTFS_BOOT=1`, an NVFS image, qemu-system-x86_64 |
| `test/03_system/os/port/disk_boot_spec.spl` | 5 / 0 / 0 | 0 / 0 / 5 | `DISK_IMAGE`, a bootable SimpleOS image |
| `test/03_system/os/port/e2e_qemu_smoke_spec.spl` | 7 / 0 / 0 | 0 / 0 / 7 | `SIMPLEOS_QEMU_SMOKE=1` and its images |
| `test/03_system/os/port/phase3_e2e_spec.spl` | 1 / 0 / 0 | 0 / 0 / 1 | `SIMPLEOS_RUNTIME` and the Phase 3 QEMU smoke build |
| `test/03_system/os/port/rustc_static_e2e_spec.spl` | 1 / 0 / 0 | 0 / 0 / 1 | `SIMPLEOS_RUNTIME` and the static rustc binary |
| `test/03_system/os/vulkan/board_vulkan_intel_gen12_submit_readback_system_spec.spl` | 1 / 0 / 0 | 0 / 0 / 1 | an Intel Gen12 GPU (i915) |
| `test/05_perf/bench/pure_db_micro_spec.spl` | 7 / 0 / 0 | 6 / 0 / 1 |  |

The two `remote_baremetal` specs are not changed, see the next section.

`x86_64_elf_load_spec.spl` had one case for two things. It is two cases now: the build case fails, as before, and the
boot case is skipped.

Not in the table: `callback_roundtrip`, `direction_a_c`, `direction_a_cpp`, `direction_b_import`,
`layout_verification`, `find_simple_binary` and `interpreter_linked_sffi` have the tools they need here, so nothing
skips and the counts are the same. `rv32_multi_backend_boot_spec.spl` and the t32_hw specs 23 and 30 run no case, before
and after (own row for imports that do not resolve).


## Open for a decision of the user: the `blocked:` texts of the two remote_baremetal specs

`remote_baremetal_library_spec.spl` and `remote_baremetal_runtime_spec.spl` build a status text and accept `ok`, `ready`,
`skip:` and `blocked:`. A case with a `blocked:` text therefore passes. To skip or to fail in these cases is a new
condition, so both specs stay as they are here. The change is on the branch `work/rel100-remote-baremetal-skip-c21f`.
14 texts would become a skip or a failure of the host:

| # | text after `blocked:` | proposed result |
|---|---|---|
| 1 | custom qemu-system-riscv32-simple missing (a constant, the case can never run) | skip |
| 2 | custom qemu-system-arm-simple missing | skip |
| 3 | target-aware GDB unavailable for riscv32 remote memory lane | skip |
| 4 | trace32 session not initialized | skip |
| 5 | trace32 display not available | skip |
| 6 | trace32 display authorization required | failure: the display is there, the host is set up wrongly |
| 7 | openocd board config unavailable | skip |
| 8 | stm openocd probe unavailable | skip |
| 9 | no st-link probe detected | skip |
| 10 | probe (serial) not present | skip |
| 11 | st-info returned no probe serials | skip |
| 12 | expected stm probe serials not present | skip |
| 13 | wlink usb permission denied | failure: the board is there, the host is set up wrongly |
| 14 | wlink device not connected | skip |

Every other `blocked:` text becomes a failure: missing fixture ELF, no compiler backend, no or wrong output, a rejected or
lost memory write, a timeout, unknown tool output.

With that branch 14 cases are skipped on this host (linux aarch64, no board): 2 by texts 1 and 2, 1 by text 3, and 11
because `t32rem`, `openocd`, `st-info` or `wlink` is not installed. These 11 had a `skip:` text before and passed.

## Limits of the check

`check-spec-vacuity.shs` sees `return "skip:` on one line inside a case. It does not see a text that a helper returns
(`return status`), a text without the colon, a text in brackets or a `blocked:` text. It keeps the old form from coming
back; it is not a count.

## Open: cases that print a skip message and return

A third form: `if not ghdl_available(): print "SKIP: GHDL not available"; return` inside a case. Nothing calls `skip()`,
so the case counts as passed on a machine without the tool. Found by a text search (an `if` whose body prints a word
with "skip" and ends with `return`, without `skip(`, `expect` or `assert`): 82 places in 38 files. Not converted yet and
not refused by `check-spec-vacuity.shs`: the message has no fixed form, and some places are in helpers, where a return is
right. `ch32v307_composite_runner_path_spec.spl:157` skips because the hardware is present.

Each place becomes `skip(name, reason)` plus `return`, as above. After that the check can refuse the search pattern.

| file | places |
|---|---|
| `examples/10_tooling/mcpgdb/test/unit/cleanup_spec.spl` | 3 |
| `test/01_unit/lib/gpu/engine2d/ffi_dispatch_platform_spec.spl` | 2 |
| `test/01_unit/lib/nogc_sync_mut/sosix/app_container_v1_spec.spl` | 1 |
| `test/02_integration/app/jupyter_kernel_export_comm_spec.spl` | 2 |
| `test/02_integration/app/tools/notebook/lsp_bridge_spec.spl` | 2 |
| `test/02_integration/compiler/riscv_scalar_alu_product_cycle_ghdl_spec.spl` | 1 |
| `test/02_integration/compiler/riscv_scalar_aspect_product_ghdl_spec.spl` | 1 |
| `test/02_integration/compiler/riscv_scalar_control_product_cycle_ghdl_spec.spl` | 1 |
| `test/02_integration/compiler/riscv_scalar_csr_cycle_ghdl_spec.spl` | 1 |
| `test/02_integration/compiler/riscv_scalar_decoded_uop_skid_ghdl_spec.spl` | 1 |
| `test/02_integration/compiler/riscv_scalar_decoder_ghdl_spec.spl` | 1 |
| `test/02_integration/compiler/riscv_scalar_fence_product_cycle_ghdl_spec.spl` | 1 |
| `test/02_integration/compiler/riscv_scalar_muldiv_cycle_ghdl_spec.spl` | 1 |
| `test/02_integration/compiler/riscv_scalar_product_ghdl_spec.spl` | 1 |
| `test/02_integration/compiler/riscv_scalar_runtime_alu_ghdl_spec.spl` | 1 |
| `test/02_integration/compiler/riscv_scalar_system_cycle_ghdl_spec.spl` | 1 |
| `test/02_integration/compiler/vhdl_backend_e2e_spec.spl` | 8 |
| `test/02_integration/gpu/engine2d/directx_draw_ir_parity_spec.spl` | 1 |
| `test/02_integration/gpu/engine2d/directx_dxvk_provider_probe_live_spec.spl` | 2 |
| `test/02_integration/remote_jit/arduino_r4_composite_runner_spec.spl` | 6 |
| `test/02_integration/remote_jit/ch32v307_composite_runner_path_spec.spl` | 3 |
| `test/02_integration/remote_jit/esp32_composite_runner_spec.spl` | 4 |
| `test/02_integration/rendering/web_engine2d_lane_matrix_parity_spec.spl` | 2 |
| `test/03_system/app/container/feature/macos_seatbelt_benchmark_v1_spec.spl` | 1 |
| `test/03_system/app/container/feature/windows_container_benchmark_v1_spec.spl` | 1 |
| `test/03_system/app/debug/remote/protocol/gdb_mi_transport_spec.spl` | 3 |
| `test/03_system/browser_engine/docker_vulkan_browser_spec.spl` | 3 |
| `test/03_system/compiler/backend_system_spec.spl` | 6 |
| `test/03_system/compiler/native_backend_e2e_system_spec.spl` | 7 |
| `test/03_system/compiler/native_cross_module_val_array_spec.spl` | 4 |
| `test/03_system/compiler/vhdl_source_facade_spec.spl` | 2 |
| `test/03_system/feature/baremetal/boot_test_spec.spl` | 1 |
| `test/03_system/feature/baremetal/ghdl_riscv32_semihost_spec.spl` | 2 |
| `test/03_system/os/qemu/rv64_authenticated_execution_evidence_live_spec.spl` | 1 |
| `test/03_system/os/qemu_x64_freestanding_argv_and_packed_bytes_spec.spl` | 1 |
| `test/03_system/os/qemu_x64_freestanding_deep_starts_with_spec.spl` | 1 |
| `test/03_system/os/qemu_x64_freestanding_dynamic_text_char_code_at_spec.spl` | 1 |
| `test/03_system/os/qemu_x64_freestanding_imported_class_spec.spl` | 1 |

## GPU cases that printed the skip line themselves (2026-12-23)

`gpu_lane_report_skip` printed a line that looks like a skip, and the case then asserted that the lane was skipped. The
runner does not count such a line, so the case passed (probe: passed=1, skipped=0). 19 cases in 14 files now call `skip()`
and return when the verdict of the probe is `skip`; a probe that skips on a host with the device fails, as before. The
function is gone. `passed / failed / skipped` with the same seed and host; the other files find their device here:

| spec | before | after |
|---|---|---|
| `test/03_system/acceptance/gpu_backend_portability_acceptance_spec.spl` | 4 / 1 / 0 | 4 / 0 / 1 |
| `test/03_system/gpu_lane/metal_debug_session_conformance_spec.spl` | 2 / 0 / 0 | 1 / 0 / 1 |
| `test/03_system/gpu_lane/metal_vm_executor_conformance_spec.spl` | 4 / 0 / 0 | 2 / 0 / 2 |

The one failure before was "function `gpu_lane_report_skip` not found"; `metal_lane_session_spec.spl` had the same one
(1 of 2 passed, now 2 of 2). The Vulkan specs fail now and then on this host with
`skip:vulkan-instance-init-failed` or with wrong data. The old code calls that a failure too.

With `SIMPLE_REQUIRE_GPU=1` a missing device is a failure. The CUDA and Vulkan debug session specs assert this and called
`skip()` after it, and the seed then reports the case as skipped. They do not call `skip()` in strict mode now. Shown with
a copy of each spec in which the verdict is fixed to `skip`: before 0 failed / 1 skipped, now 1 failed / 0 skipped;
without the variable 1 skipped in both. A search over all `skip()` calls of this change for an earlier check on the same
path found one more, `cuda_resident_session_spec.spl`: it returns now when the kernel file is empty.

Not converted, because the text is what the case checks: the routing case of `metal_vm_executor_conformance_spec.spl`,
`metal_debug_session_spec.spl`, and the notebook specs vulkan_exec, cuda_exec and remote_exec_qemu_rv32, whose
`lane_outcome_is_acceptable` accepts `skip:` and `blocked:`. The notebook specs still count a skipped lane as passed.
