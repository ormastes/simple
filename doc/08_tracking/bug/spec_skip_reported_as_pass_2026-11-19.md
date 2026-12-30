# `skip(name, reason)` called inside an `it` body is dropped and the example reports as passed

**Status:** OPEN (P2). `skip()` called in the body and the form `return "skip: <reason>"` are repaired, and most cases that print a skip message and return. Open: 556 places that print one in another form (section "Open").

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

The two `remote_baremetal` specs came later, see group A of the next section.

`x86_64_elf_load_spec.spl` had one case for two things. It is two cases now: the build case fails, as before, and the
boot case is skipped.

Not in the table: `callback_roundtrip`, `direction_a_c`, `direction_a_cpp`, `direction_b_import`,
`layout_verification`, `find_simple_binary` and `interpreter_linked_sffi` have the tools they need here, so nothing
skips and the counts are the same. `rv32_multi_backend_boot_spec.spl` and the t32_hw specs 23 and 30 run no case, before
and after (own row for imports that do not resolve).

## Decided 2026-12-23 by the user: when may a case skip?

Three groups, done as proposed. The column "proposed" is what the specs do now. No other case got a new skip.

### A. The `blocked:` texts of the two remote_baremetal specs

`remote_baremetal_library_spec.spl` and `remote_baremetal_runtime_spec.spl` build a status text and accept `ok`, `ready`,
`skip:` and `blocked:`. A case with a `blocked:` text therefore passes. To skip or to fail in these cases is a new
condition. 14 texts become a skip or a failure of the host:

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

A text counts the same in every case that calls the same tool: the CH32V307 reads and the live cpuid cases skip on
7, 8, 9 and 14 like the readiness cases. Every other `blocked:` text becomes a failure: missing fixture ELF, no compiler backend, no or wrong output, a rejected or
lost memory write, a timeout, unknown tool output.

14 cases are skipped on this host (linux aarch64, no board): 2 by texts 1 and 2, 1 by text 3, and 11
because `t32rem`, `openocd`, `st-info` or `wlink` is not installed. These 11 had a `skip:` text before and passed.

### B. Three notebook specs that accept a missing device

`cuda_exec_spec.spl`, `vulkan_exec_spec.spl` and `remote_exec_qemu_rv32_spec.spl` in `test/02_integration/app/tools/notebook`
ask the lane for its status. When it is not available, they check that the status text is `available`, `skip:...` or
`blocked:...`, and pass. They print no skip.

| cases | today with the device | today without the device | proposed without the device |
|---|---|---|---|
| CUDA, 6 cases | runs (this host) | passes | skip; failure when the driver finds a device but the lane is not available |
| Vulkan, 3 cases | runs (this host) | passes | the same |
| QEMU RV32, 2 cases | not seen | passes (this host) | skip when QEMU or GDB is missing, failure otherwise |

"The driver finds a device" is `gpu_lane_probe_verdict`: the NVIDIA driver files, or a vendor Vulkan ICD and a render node.

### C. The 32 TRACE32 specs in `test/02_integration/t32_hw`

146 cases, all tagged in-development; the tags stay. The results below are with the repaired import path, on a host
without TRACE32 and without a board. In every group an error that comes after the connection becomes a failure.

| specs | cases | with repaired imports, no board | proposed |
|---|---|---|---|
| 00 | 5 | 4 red, 1 passes (only checks that a path text exists) | skip when no TRACE32 answers |
| 01 (power relay) | 5 | 5 red | skip |
| 02 | 5 | 4 red, 1 passes (a wrong port is refused) | 4 skip, the fifth runs |
| 10 to 30 (21 files) | 82 | the file stops at its first connection, no case runs, exit 1 | skip |
| 40, 50 | 6 | 6 red | skip |
| backends/t32rem, backends/config_file | 16 | 14 red, 2 pass | 14 skip, 2 run |
| backends/ctypes, backends/python_rcl | 16 | 16 pass without a check (`expect("... not available").to_contain("not available")` or an empty return) | skip |
| modes/compiled_smf, modes/interpreter | 11 | 10 red, 1 passes without a check | skip |

- "No TRACE32" means that nothing answers at `T32_HW_HOST` and the port. When `T32_HW_HOST` is set, a board is expected:
  nothing skips and a missing board is red.
- 30 cases in 40, 50, the backends and the modes are red only because the helper calls `rt_tcp_connect`, and no runtime has
  that function. With a working connection test and no other change they would pass on `expect("skipped").to_contain("skip")`.
- With a board, a feature that is absent (AREA, DIALOG, ctypes, python, a GUI) is a failure too: a missing board is the
  only skip condition. The dialog and screenshot cases of 23 and 30 that were never written are red then.
- Not changed: five checks that accept both answers of the board ("error accepted" and "accepted ok") in 13, 15 and 26, and
  one in 40. What the board must answer has to be read from its manual.
- In doubt: `40_window_reopen_spec.spl`, line 52, is red when TRACE32 refuses `Register /SpotLight`. A TRACE32 without a
  screen may refuse the window although the board is good. The manual, or a run without a screen, has to tell.

### Tried in both directions

Rust seed 21c05364c248, linux aarch64, no board, release aa1432a187d before and after this change, cases passed / failed / skipped:

| group | before | after |
|---|---|---|
| A, 2 specs | 38 / 1 / 0 | 24 / 1 / 14 |
| B, 3 specs, with the CUDA and Vulkan device | 11 / 0 / 0 | 9 / 0 / 2 |
| C, 32 specs | 21 / 43 / 0, and 21 files stop before a case | 3 / 0 / 143 |

The failure in A is old: the rv32 ELF fixture is not in the tree.

- A: small programs named `t32rem`, `openocd`, `st-info`, `st-flash` and `wlink` printed the texts. 4, 5, 7 to 12 and 14
  skip; 6, 13, an empty answer and unknown texts fail; a good answer passes the readiness cases. 1 and 2 are constants and
  3 was seen on this host, so for these only the skip was seen.
- B: with the device all 9 cases run. With the device hidden from the library (`CUDA_VISIBLE_DEVICES=-1`, no ICD) but the
  driver present, all 9 fail. With the driver paths of `lane_probe_verdict.spl` changed for the test to absent files, all 9
  skip. QEMU RV32: both cases skip without the tools; with stand-ins for QEMU and GDB both fail. A working QEMU lane was
  not seen.
- C: nothing at the port: 143 skip, 3 run. With `T32_HW_HOST=127.0.0.1` and no board: 0 skips, all 32 files red. With a
  listener at the port that closes each connection: 0 skips, all 32 files red. No board was seen.
- Vulkan sometimes does not start on this host (`vulkan-instance-init-failed`, 1 of 8 runs of the new spec). The old spec
  passed over that; it is a failure now, because the device is there.

## Limits of the check

`check-spec-vacuity.shs` sees `return "skip:` on one line inside a case, and a printed skip text followed by `return`. It does not see a text that a helper returns
(`return status`), a text without the colon, a text in brackets or a `blocked:` text. It keeps the old form from coming
back; it is not a count.

## Cases that print a skip message and return (2026-12-23)

A third form: `if not ghdl_available(): print "SKIP: GHDL not available"; return` inside a case. Nothing calls `skip()`,
so the case counts as passed on a machine without the tool. 59 spec files are changed: 139 places
call `skip(name, reason)` now, and 18 are failures (first point below). `check-spec-vacuity.shs`
refuses the form inside a case, without a baseline; it found 66 of these places after a text search had missed them.

A case that ran and failed must stay red, and the seed lets `skip()` win over an earlier failed check. So:

- Six composite runner specs in `02_integration/remote_jit`: once the board or emulator is connected, a failed manager,
  layout, upload, register write, resume or run fails the case (18 places); it was a printed skip. A connection that is
  refused still skips. An unreadable workload fixture is a failure too.
- `draw_text_bg_spec.spl`: one case checked the CPU and then left without the Vulkan part. The Vulkan part is a case of
  its own now, so a skip there does not hide the CPU result.
- `simpleos_riscv_network_gate_spec.spl`: the checks of the script text are a case of their own, for the same reason.
- `native_cross_module_val_array_spec.spl`: only a missing toolchain skips; every other build failure is red, as before.
- `lsp_bridge_spec.spl` and `vhdl_source_facade_spec.spl`: no skip when the check in front of it failed.

Old and new code with the same seed and host, passed / failed / skipped. 69 cases are skipped now. In the other 22 files
the counts are the same: the tool is here, or the file does not load (three RISC-V specs, modules set aside). Vulkan did
not start in one of the runs of `form_control_authored_size` and `input_ua_box_sizing`; both were green in three more runs
of either version. `draw_text_bg` was red before; the failed comparison is now one case for the CPU and one for Vulkan.

| spec | before | after |
|---|---|---|
| `test/01_unit/lib/gc_async_mut/gpu/engine2d/draw_text_bg_spec.spl` | 3 / 1 / 0 | 3 / 2 / 0 |
| `test/01_unit/lib/gc_async_mut/gpu/engine2d/vulkan_font_lcd_trailer_cache_pixel_parity_spec.spl` | 1 / 0 / 0 | 0 / 0 / 1 |
| `test/01_unit/lib/gpu/engine2d/ffi_dispatch_platform_spec.spl` | 5 / 0 / 0 | 4 / 0 / 1 |
| `test/02_integration/app/jupyter_kernel_export_comm_spec.spl` (no `bin/simple`; with it 1 / 1 / 0, see `notebook_export_fails_sdoctest_without_captured_output_2026-12-23.md`) | 2 / 0 / 0 | 0 / 0 / 2 |
| `test/02_integration/compiler/core_interpreter_intensive_spec.spl` | 6 / 0 / 0 | 0 / 0 / 6 |
| `test/02_integration/compiler/riscv_scalar_alu_product_cycle_ghdl_spec.spl` | 1 / 0 / 0 | 0 / 0 / 1 |
| `test/02_integration/compiler/riscv_scalar_aspect_product_ghdl_spec.spl` | 1 / 0 / 0 | 0 / 0 / 1 |
| `test/02_integration/compiler/riscv_scalar_control_product_cycle_ghdl_spec.spl` | 1 / 0 / 0 | 0 / 0 / 1 |
| `test/02_integration/compiler/riscv_scalar_csr_cycle_ghdl_spec.spl` | 1 / 0 / 0 | 0 / 0 / 1 |
| `test/02_integration/compiler/riscv_scalar_fence_product_cycle_ghdl_spec.spl` | 1 / 0 / 0 | 0 / 0 / 1 |
| `test/02_integration/compiler/riscv_scalar_muldiv_cycle_ghdl_spec.spl` | 1 / 0 / 0 | 0 / 0 / 1 |
| `test/02_integration/compiler/riscv_scalar_product_ghdl_spec.spl` | 1 / 0 / 0 | 0 / 0 / 1 |
| `test/02_integration/compiler/riscv_scalar_system_cycle_ghdl_spec.spl` | 1 / 0 / 0 | 0 / 0 / 1 |
| `test/02_integration/compiler/vhdl_backend_e2e_spec.spl` | 28 / 13 / 0 | 20 / 13 / 8 |
| `test/02_integration/gpu/engine2d/directx_draw_ir_parity_spec.spl` | 4 / 0 / 0 | 3 / 0 / 1 |
| `test/02_integration/gpu/engine2d/directx_dxvk_provider_probe_live_spec.spl` | 3 / 0 / 0 | 1 / 0 / 2 |
| `test/02_integration/lib/database_core_spec.spl` | 35 / 0 / 0 | 33 / 0 / 2 |
| `test/02_integration/remote_jit/arduino_r4_composite_runner_spec.spl` | 4 / 0 / 0 | 0 / 0 / 4 |
| `test/02_integration/remote_jit/ch32v307_composite_runner_path_spec.spl` | 3 / 0 / 0 | 2 / 0 / 1 |
| `test/02_integration/remote_jit/ch32v307_composite_runner_spec.spl` | 4 / 1 / 0 | 0 / 1 / 4 |
| `test/02_integration/remote_jit/esp32_composite_runner_spec.spl` | 4 / 0 / 0 | 0 / 0 / 4 |
| `test/02_integration/remote_jit/ghdl_rv32_composite_runner_spec.spl` | 7 / 0 / 0 | 5 / 0 / 2 |
| `test/02_integration/remote_jit/qemu_arm_composite_runner_spec.spl` | 2 / 0 / 0 | 0 / 0 / 2 |
| `test/02_integration/remote_jit/qemu_rv32_raw_injected_regression_spec.spl` | 2 / 0 / 0 | 0 / 0 / 2 |
| `test/02_integration/remote_jit/stm32h7_composite_runner_spec.spl` | 1 / 0 / 0 | 0 / 0 / 1 |
| `test/02_integration/remote_jit/stm32wb_composite_runner_spec.spl` | 2 / 0 / 0 | 0 / 0 / 2 |
| `test/03_system/app/container/feature/macos_seatbelt_benchmark_v1_spec.spl` | 4 / 0 / 0 | 3 / 0 / 1 |
| `test/03_system/app/container/feature/windows_container_benchmark_v1_spec.spl` | 3 / 0 / 1 | 2 / 0 / 2 |
| `test/03_system/browser_engine/docker_vulkan_browser_spec.spl` | 1 / 0 / 0 | 0 / 0 / 1 |
| `test/03_system/compiler/native_cross_module_val_array_spec.spl` | 2 / 1 / 0 | 0 / 1 / 2 |
| `test/03_system/compiler/vhdl_source_facade_spec.spl` | 42 / 0 / 0 | 40 / 0 / 2 |
| `test/03_system/feature/app/remote_jit/stm32h7_jit_e2e_spec.spl` | 4 / 0 / 0 | 2 / 0 / 2 |
| `test/03_system/feature/app/remote_jit/stm32wb_jit_e2e_spec.spl` | 4 / 0 / 0 | 2 / 0 / 2 |
| `test/03_system/feature/baremetal/ghdl_riscv32_semihost_spec.spl` | 13 / 0 / 0 | 12 / 0 / 1 |
| `test/03_system/os/qemu/rv64_authenticated_execution_evidence_live_spec.spl` | 1 / 0 / 0 | 0 / 0 / 1 |
| `test/03_system/os/simpleos_riscv_network_gate_spec.spl` | 19 / 3 / 0 | 19 / 3 / 1 |
| `test/03_system/stdlib/dynload/dynload_macos_system_spec.spl` | 2 / 0 / 0 | 0 / 0 / 2 |

## Open: places that print a skip message without a return

556 lines in 191 spec files print a text with "skip" (any spelling; comments are not counted): 228 after an `else:`, 180
in an `if` without a return, 67 in a helper that then returns, 81 in a match arm, a function body or elsewhere. An earlier
count here, 390 in 95 files, was too narrow. `check-spec-vacuity.shs` sees none of them: it asks for a printed skip and a
`return` in the same case, so `else: print "SKIP ..."` passes it. Some lines only report a number of skipped items. Each
needs reading. Many only disclose something next to real checks (the `GPU BRANCH SKIPPED` lines), others leave the case
without any check. The two places in the helper `_compare_lane` of `web_engine2d_lane_matrix_parity_spec.spl` are here
too: it is called for several lanes in one case, so a skip there would hide a failure of the other lane.

Read first: the 32 places in the 7 specs that a P0 or P1 row names (six of these rows are closed).

- 11 were cases that passed without a check and call `skip()` now: `core_interpreter_intensive_spec.spl` (6, `_can_run` is
  the constant false), `database_core_spec.spl` in `02_integration/lib` (2; the file tests a stub `SdnDatabase` of its
  own, not the product), `simpleos_riscv_network_gate_spec.spl` (1), `dynload_macos_system_spec.spl` (2).
- 21 stay: disclosures in `web_render_pixel_backend_queue_spec.spl`, `cuda_strict_spec.spl` and `vulkan_strict_spec.spl`.
  The checks beside them still run, but a green file without a `GPU-PROVEN` line says nothing about the device.

| directory | places | files |
|---|---|---|
| `test/01_unit/compiler/50.mir` | 1 | native_const_type_void_unit_tail_if_join 1 |
| `test/01_unit/compiler/bootstrap` | 1 | driver_symlink_source_dedup 1 |
| `test/01_unit/compiler/driver` | 2 | cfg_dup_signature_dispatch 2 |
| `test/01_unit/compiler/semantics` | 1 | rt_criticality_blob_stream 1 |
| `test/01_unit/gpu` | 1 | render_2d_riscv 1 |
| `test/01_unit/jit` | 3 | jit_riscv_hotspot_opt 3 |
| `test/01_unit/lib` | 1 | test_runner_native_spipe_preprocess 1 |
| `test/01_unit/lib/common` | 1 | test_meta 1 |
| `test/01_unit/lib/editor/extensions` | 2 | runtime_security 2 |
| `test/01_unit/lib/gc_async_mut/gpu/browser_engine` | 2 | browser_engine_vulkan_readback 1, tile_paint_parity 1 |
| `test/01_unit/lib/gc_async_mut/gpu/engine2d` | 6 | draw_ir_plain_rect_overhead 1, vulkan_first_frame_barrier_prevention 1, vulkan_font_atlas_overflow_parity 1, vulkan_font_lcd_trailer_cache_pixel_parity 1, vulkan_single_pass_readback_checksum 1, vulkan_text_advances_clip_parity 1 |
| `test/01_unit/lib/gc_async_mut/slang/model_executor/pure` | 2 | tensor_ops_rocm 1, tokenizer 1 |
| `test/01_unit/lib/gc_async_mut/ui` | 6 | web_render_pixel_backend_queue 6 |
| `test/01_unit/lib/gpu/engine2d` | 11 | backend_opencl_facade 5, backend_probe_strict 1, ffi_cuda 2, ffi_vulkan 3 |
| `test/01_unit/lib/gpu_lane` | 2 | metal_debug_session 2 |
| `test/01_unit/lib/nogc_sync_mut/hash` | 1 | xxh3_fuzz 1 |
| `test/01_unit/lib/nogc_sync_mut/sosix` | 2 | app_container_confinement_probe_v1 1, app_container_v1 1 |
| `test/01_unit/lib/nogc_sync_mut/text_layout` | 1 | font_atlas_size_switch_retention 1 |
| `test/01_unit/lib/terminal` | 2 | credential_hardening_provider_rotation 1, credential_store_aead_v3 1 |
| `test/01_unit/os/vulkan` | 2 | headless_readback_capture_lavapipe 2 |
| `test/01_unit/spec` | 1 | skip_helper_discards_block_prevention 1 |
| `test/01_unit/std` | 1 | test_meta 1 |
| `test/02_integration/app` | 2 | spipe_quality_lint 1, verify_test_quality_gate 1 |
| `test/02_integration/compiler` | 15 | c_backend_e2e 15 |
| `test/02_integration/compiler/cache` | 4 | phase2_phase3_compatibility_manifest 4 |
| `test/02_integration/gpu` | 12 | engine2d_backend_matrix 5, engine2d_vulkan_cpu_render_diff 4, engine2d_web_gpu_offload 3 |
| `test/02_integration/lib` | 16 | database_atomic 1, database_e2e 5, persistence_intensive 3, protocol_intensive 7 |
| `test/02_integration/os` | 3 | wm_gate_artifact_evidence 3 |
| `test/02_integration/os/crypto` | 1 | x25519mlkem768_backend_matrix 1 |
| `test/02_integration/remote_jit` | 32 | arduino_r4_composite_runner 7, ch32v307_composite_runner 1, esp32_composite_runner 9, ghdl_rv32_composite_runner 2, qemu_arm_composite_runner 2, qemu_rv32_composite_runner 2, qemu_rv32_library_semihost 1, qemu_rv32_raw_injected_regression 2, stm32h7_composite_runner 2, stm32h7_e2e_jit 4 |
| `test/02_integration/rendering` | 53 | cpu_vulkan_skia_vulkan_fps_parity 1, cuda_strict 8, tile_paint_parity 1, vulkan_instance_reuse 1, vulkan_strict 8, web_engine2d_gpu_offload_parity 10, web_engine2d_lane_matrix_parity 16, webgpu_strict 8 |
| `test/02_integration/runtime` | 1 | excl_copy_link_no_follow 1 |
| `test/03_system/app` | 14 | browser_in_qemu 1, browser_in_qemu_pixel 1, browser_runtime_in_qemu 3, engine2d_in_qemu 1, js_runtime_browser_state_in_qemu 3, js_runtime_in_qemu 3, js_runtime_storage_in_qemu 2 |
| `test/03_system/app/container/feature` | 4 | macos_seatbelt_benchmark_v1 1, native_macos_app_sandbox_live 1, pure_appcontainer_confinement_v1 1, windows_container_benchmark_v1 1 |
| `test/03_system/app/hardware/feature` | 4 | kv260_simpleos_boot_silicon 3, riscv_gen2_scalar_control_projection 1 |
| `test/03_system/check` | 3 | gui_low_res_readability 1, test_runner_single_example_failure_contract 2 |
| `test/03_system/engine` | 2 | engine2d_primitives 2 |
| `test/03_system/feature/app/remote_baremetal` | 4 | remote_baremetal_qemu_hello 4 |
| `test/03_system/feature/app/remote_jit` | 51 | ch32v307_jit_e2e 11, ghdl_rv32_jit_e2e 4, qemu_arm_jit_e2e 11, qemu_rv32_jit_e2e 3, stm32h7_jit_e2e 8, stm32wb_jit_e2e 8, trace32_stm32h7_jit_e2e 3, trace32_stm32wb_jit_e2e 3 |
| `test/03_system/feature/baremetal` | 34 | collections_qemu 4, compressed_logging 5, ghdl_riscv32_semihost 10, hello_riscv32_semihost 11, scheduler_qemu 4 |
| `test/03_system/feature/usage` | 4 | floor_division_fdiv 1, tensor_interface 1, vhdl 1, vulkan 1 |
| `test/03_system/gpu` | 1 | vulkan_glyph_outline_raster_renderdoc 1 |
| `test/03_system/gpu_lane` | 1 | metal_vm_executor_conformance 1 |
| `test/03_system/gui` | 14 | engine2d_gpu_offload_contract 1, gui_entry_engine2d_virtio 2, gui_entry_engine2d_wm_simple_web 1, sys_gui_001_boot_launcher 1, sys_gui_002_compositor_cold_start 1, sys_gui_005_cleanup_lifecycle 3, sys_gui_006_with_apps 1, wm_input_qemu_smoke 4 |
| `test/03_system/gui/draw_backend_matrix` | 3 | proc_draw_combo 3 |
| `test/03_system/os` | 21 | os_filesystem_variants 4, os_tls 2, os_tls_hosted_interop_basic 1, os_tls_hosted_interop_mtls 1, os_tls_system 2, simpleos_cli_app_catalog 1, simpleos_desktop_disk_boot 3, simpleos_desktop_framebuffer 3, simpleos_desktop_with_apps_framebuffer 2, simpleos_riscv_smf_fs_launch 1, simpleos_x86_64_network_gate 1 |
| `test/03_system/os/network` | 1 | ssh_live_login_llvm_backend_in_qemu 1 |
| `test/03_system/os/qemu/os/appscan` | 3 | arm_smf_appscan_qemu 1, riscv_smf_appscan_qemu 1, x86_smf_appscan_qemu 1 |
| `test/03_system/os/qemu/os/boot` | 12 | arm32_boot_qemu 2, arm64_boot_qemu 2, boot_smoke_qemu 2, riscv32_boot_qemu 2, riscv64_boot_qemu 2, x86_64_boot_qemu 2 |
| `test/03_system/os/qemu/os/interrupts` | 10 | arm64_gic_qemu 2, riscv_plic_qemu 2, software_int_qemu 2, timer_qemu 2, x86_64_idt_qemu 2 |
| `test/03_system/os/qemu/os/io` | 4 | serial_input_qemu 2, serial_output_qemu 2 |
| `test/03_system/os/qemu/os/ipc` | 6 | ipc_capability_qemu 2, ipc_message_qemu 2, ipc_port_qemu 2 |
| `test/03_system/os/qemu/os/log_lib` | 2 | log_lib_serial_smoke_qemu 2 |
| `test/03_system/os/qemu/os/memory` | 6 | heap_qemu 2, pmm_qemu 2, vmm_qemu 2 |
| `test/03_system/os/qemu/os/scheduler` | 6 | context_switch_qemu 2, priority_qemu 2, task_create_qemu 2 |
| `test/03_system/os/qemu/os/stress` | 8 | combined_stress_qemu 2, ipc_flood_qemu 2, memory_pressure_qemu 2, task_storm_qemu 2 |
| `test/03_system/os/qemu/os/usermode` | 2 | rv64_user_exec_qemu 2 |
| `test/03_system/stdlib/dynload` | 16 | dynload_freebsd_elf_system 1, dynload_linux_elf_system 10, dynload_simpleos_smf_system 4, dynload_windows_pe_system 1 |
| `test/03_system/tools/daemon_sdk` | 5 | daemon_sdk_lock_system 5 |
| `test/03_system/tools/dap` | 13 | dap_breakpoint_system 4, dap_stack_trace_system 3, dap_stepping_system 3, dap_variables_system 3 |
| `test/03_system/tools/lint` | 9 | app_lint 3, compiler_lint 3, lib_lint 3 |
| `test/03_system/tools/lsp` | 74 | app_lsp 8, compiler_00_15_lsp 8, compiler_20_35_lsp 8, compiler_40_60_lsp 8, compiler_70_lsp 8, compiler_80_99_lsp 8, lib_async_lsp 8, lib_common_lsp 8, lib_nogc_sync_lsp 10 |
| `test/03_system/wm` | 5 | wm_damage_present_skip_system 3, wm_focus_zorder_system 1, wm_window_lifecycle_system 1 |
| `test/05_perf` | 2 | llvm_lib_ffi_perf 2 |
| `test/05_perf/compiler` | 2 | flat_bridge_arena_scope 2 |
| `test/05_perf/compiler/data` | 3 | ast_attr_apply_perf_probe 1, ast_placement_census_probe 1, node_storage_footprint_probe 1 |
| `test/05_perf/graphics_2d` | 8 | backend_probe 8 |
| `test/feature/usage` | 4 | floor_division_fdiv 1, tensor_interface 1, vhdl 1, vulkan 1 |
| `test/perf` | 2 | llvm_lib_ffi_perf 2 |
| `test/perf/bench` | 1 | pure_db_micro 1 |
| `test/perf/graphics_2d` | 1 | backend_probe 1 |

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
`metal_debug_session_spec.spl`.

## `else:` printed-skip batch — dynload & daemon_sdk (2026-12-23)

19 vacuous `else: print("SKIP: ...")` branches across 5 system specs now call `skip(name, reason)` from
`std.nogc_sync_mut.spec` (matching `dynload_macos_system_spec.spl`):

| spec | sites | linux_aarch64 interpreter (`passed / failed / skipped`) |
|---|---|---|
| `test/03_system/stdlib/dynload/dynload_freebsd_elf_system_spec.spl` | 1 | `1 / 0 / 1` (`skip in body`) |
| `test/03_system/stdlib/dynload/dynload_windows_pe_system_spec.spl` | 1 | `9 / 0 / 1` (`skip in body`) |
| `test/03_system/stdlib/dynload/dynload_linux_elf_system_spec.spl` | 10 | `10 / 0 / 0` |
| `test/03_system/stdlib/dynload/dynload_simpleos_smf_system_spec.spl` | 4 | `4 / 0 / 0` |
| `test/03_system/tools/daemon_sdk/daemon_sdk_lock_system_spec.spl` | 3 | `10 / 0 / 0` |

The 2 module-load helper prints inside `_check_process_exists_works()` in `daemon_sdk_lock_system_spec.spl` remain as
diagnostic prints before returning `false` into `_can_run`. All other printed-skip sites remain open.

## `else:` printed-skip batch — DAP, lint & LSP tool specs (2026-12-24)

80 vacuous `else: print "SKIP: Simple runtime not available"` branches across 16 system specs now call
`skip(name, "Simple runtime not available")` from `std.nogc_sync_mut.spec`:

- `test/03_system/tools/dap/` (4 files, 5 sites): `dap_breakpoint_system_spec.spl` (2), `dap_stack_trace_system_spec.spl` (1), `dap_stepping_system_spec.spl` (1), `dap_variables_system_spec.spl` (1)
- `test/03_system/tools/lint/` (3 files, 3 sites): `app_lint_spec.spl` (1), `compiler_lint_spec.spl` (1), `lib_lint_spec.spl` (1)
- `test/03_system/tools/lsp/` (9 files, 72 sites): `app_lsp_spec.spl`, `compiler_00_15_lsp_spec.spl`, `compiler_20_35_lsp_spec.spl`, `compiler_40_60_lsp_spec.spl`, `compiler_70_lsp_spec.spl`, `compiler_80_99_lsp_spec.spl`, `lib_async_lsp_spec.spl`, `lib_common_lsp_spec.spl`, `lib_nogc_sync_lsp_spec.spl` (8 each)

Verified `_can_run = false` skip verdicts (`passed / failed / skipped`): `dap_breakpoint_system_spec.spl` `0 / 0 / 2`,
`app_lint_spec.spl` `0 / 0 / 1`, `lib_nogc_sync_lsp_spec.spl` `0 / 0 / 8` (all `skip in body`). The module-level
`_check_release_binary()` diagnostic prints before returning `false` into `_can_run` remain unchanged, and the rest of
the printed-skip backlog stays open.
