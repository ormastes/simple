# Platform verification checklist for 1.0.0

These 34 bugs have a fix that nobody has verified on the platform where the bug occurs. Linux aarch64 cannot settle them. Use this list if you have a Windows, macOS or FreeBSD machine.

State of 2026-12-23. The bug shards in `doc/08_tracking/bug/db/<bug id>.sdn` hold the same conditions and have priority over this list.

## How to record a result

1. Use a commit of `release/1.0.0` and write down its full SHA and the SHA-256 of the compiler you ran.
2. If the result is as expected, add a `pass` receipt to `bug_acceptance_receipts`. Close the bug only if `tracking_acceptance_policy.md` allows it. A close also needs two spec files that you ran.
3. If you see the reported fault again, add a `fail` receipt and set the bug to `open`.
4. A timeout, a missing tool or a refused build is not a result. Write it in the log and leave the status.
5. Reseal the shard: `sh scripts/check/reseal-sdn-crc32.shs <shard>`.

`<Stage 2 simple.exe>`, `<output>` and similar names in angle brackets are paths from your own build. Never build with GCC.

## 1. Windows x86_64: Stage 4, MSVC

Build once: `sh scripts/bootstrap/bootstrap.shs --full --msvc`. The first row is this build. The other rows use its `simple.exe`.

| Bug | Command or check | Expected result |
|---|---|---|
| `windows_stage4_compiler_backfill_capsule_missing_2026-12-15` | sh scripts/bootstrap/bootstrap.shs --full --msvc | the Stage 4 self-link passes and does not print: Stage4 compiler backfill has no capsule producer for target OS windows |
| `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16` | bin/release/x86_64-pc-windows-msvc/simple.exe run and bin/release/x86_64-pc-windows-msvc/simple.exe test on test/01_unit/lib/test_runner/resource_governor_avail_fallback_spec.spl and test/01_unit/app/mcp/ctx_parse_string_array_spec.spl | all examples pass, exit 0, no invalid operands for any comparison |
| `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout` | bin/release/x86_64-pc-windows-msvc/simple.exe test on the four test/01_unit/app/mcp/ctx_capture_*_spec.spl files of this row, with Git usr/bin on PATH | 4/4, 2/2, 4/4 and 5/5; no WallTimeout with 0 bytes |
| `test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07` | SIMPLE_MCDC_TEST_RUNNER=<Stage 4 simple.exe> SIMPLE_MCDC_TEST_RUNNER_SHA256=<its sha256> bin/release/x86_64-pc-windows-msvc/simple.exe test test/02_integration/app/test_runner/interpreter_mcdc_manifest_acceptance.spl | 4/4, and no panic: invalid MC/DC manifest contract. This replaces the timeout receipt of 2026-12-19 |
| `windows_core_http_client_unavailable_2026_10_27` | bin/release/x86_64-pc-windows-msvc/simple.exe native-build --entry test/fixtures/devhub/native_minio_binary_put/main.spl -o minio_put.exe, then verify_loopback.py in the same directory; then test/03_system/app/devhub/feature/minio_binary_put_spec.spl | text, binary and SigV4 transfers are byte-exact and the script reports failures=[] |
| `windows_mcp_native_build_blocked_at_hir_entry_2026-09-01` | bin/release/x86_64-pc-windows-msvc/simple.exe native-build --source src/compiler --source src/app --source src/lib --entry-closure --entry src/app/mcp/main.spl -o simple_mcp.exe, without SIMPLE_NATIVE_BUILD_RUST | exit 0 and a linked simple_mcp.exe; record the hir time of main_dispatch.spl (42 s at 4 threads, 284 to 348 s at 32 when filed) |
| `windows_production_dynamic_backend_provider_incomplete_2026-10-05` | sh scripts/release/native-platform-rc.shs --platform windows-x86_64-msvc --compiler bin/release/x86_64-pc-windows-msvc/simple.exe --out build/rc-win --backends llvm,cranelift --skip-bin --verify. Then bin/release/x86_64-pc-windows-msvc/simple.exe native-build test/fixtures/repro/rel100_c21f_b/hello.spl --backend llvm --backend-plugin build/rc-win/lib/libbackend_llvm-x86_64-pc-windows-msvc-v1.dll -o hello.exe, and run hello.exe. Then bin/release/x86_64-pc-windows-msvc/simple.exe native-build test/fixtures/repro/rel100_c21f_b/hello.spl --backend cranelift --runtime-bundle core-c-bootstrap --backend-plugin build/rc-win/lib/libbackend_cranelift-x86_64-pc-windows-msvc-v1.dll -o hello.exe, and run hello.exe | build/rc-win/lib/STATUS has backend_llvm=ok and backend_cranelift=ok, and hello.exe prints hello native both times |
| `cross_target_link_no_runtime_2026_10_26` | sh scripts/check/check-cross-target-link.shs --bin bin/release/x86_64-pc-windows-msvc/simple.exe --target i686-w64-mingw32 | PASS, and the result is a PE32 Intel 80386 executable |
| `os_crypto_native_failures_2026_10_31` | bin/release/x86_64-pc-windows-msvc/simple.exe native-build --entry test/fixtures/devhub/native_os_crypto_kat/main.spl -o os_crypto_kat.exe, then run it | no undefined rt_tls13_aes256_gcm symbol, 20/20 vectors, KAT FAILURES 0, exit 0 |

## 2. Windows x86_64: Stage 2, mingw

Build once: `sh scripts/bootstrap/phase2.shs --mingw`. Two rows only read the log `compiler_cli_build.log` of this run.

| Bug | Command or check | Expected result |
|---|---|---|
| `phase2_candidate_native_smokes_access_violation_2026_11_02` | with a fresh SIMPLE_HIR_CACHE_DIR, <Stage 2 simple.exe> native-build test/fixtures/repro/rel100_c21f_b/hello.spl and variable.spl, then run both | both exit 0 and print hello native and total=42; no 0xC0000005 |
| `win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16` | read compiler_cli_build.log of the Stage 2 compiler tests | no [hir-shard] BLOCKED: HIR worker process observation unavailable, and the HIR pool starts more than one worker |
| `stage2_matrix_compiler_cli_build_exceeds_campaign_serial_nm_codegen_2026-12-14` | read compiler_cli_build.log and the campaign summary of the same run | the codegen pool uses more than one worker and the row passes inside the default campaign time |
| `stage2_hir_lower_worker_dies_exit_minus1_no_diagnostic_2026-12-16` | <Stage 2 simple.exe> native-build of src/app/cli/main.spl with a native-internal timeout of 60 s | the ICE receipt and the last lines say timed out, not exited abnormally |
| `windows_stage_runnable_pe_admission_2026-11-07` | put the Stage 2 simple.exe (GNU, and MSVC if there is one) at bootstrap/stage2/<triple>/simple.exe, git add it in the index only, and run sh scripts/check/check-stage-binaries-runnable.shs | PASS with 0 crashes; --version, compile and native-build all exit 0. The MSVC Stage 3 of 2026-12-23 failed compile (180 s timeout) and native-build (exit 2) |

## 3. Windows x86_64: Stage 2, mingw, one thread

A second build with one thread. The command is in the table.

| Bug | Command or check | Expected result |
|---|---|---|
| `phase2_one_thread_mir_admission_frontend_share_2026-12-15` | BOOTSTRAP_VERIFY_BUILD_THREADS=1 sh scripts/bootstrap/phase2.shs --mingw | no line: memory budget cannot fit a MIR worker alongside the coordinator; the Stage 2 tool rows build |

## 4. Windows x86_64: Stage 3

Needs the Stage 2 of section 2 and a receipt with the target `//bootstrap:stage3`. See `doc/07_guide/tooling/bootstrap_options.md`, "Stage-3 admission runbook". Run the first row first; the resume row uses its output.

| Bug | Command or check | Expected result |
|---|---|---|
| `bootstrap_older_compiler_runtime_source_list_skew_2026-12-15` | sh scripts/bootstrap/phase2.shs --mingw --produce-receipt=verify-landed-compiler-fix, from a Stage 2 at b930779c4dfa or later and a newer src/runtime | the Stage 3 link reports no unimplemented extern function (rt_package_chmod when filed) |
| `BUG-STAGE3-RESUME-SOURCE-POLICY-20261011` | sh scripts/bootstrap/bootstrap-from-scratch.sh --resume-stage3-from-admitted=<output> --bootstrap-receipt=<stage3 receipt> --jobs=1 | VERDICT is a pass, and the Stage 3 source digest contains the ordered source roots and the entry-closure policy of Stage 2 |
| `host_config_stage3_file_workers_zero_refused_2026-12-17` | on DESKTOP-VMF96U6: the same Stage 3 run, without a SIMPLE_FILE_WORKERS override | Stage 3 starts with stage3_file_workers 1 and is not refused as a debug-only build. The two specs that a close needs exist since 2026-12-19 |

## 5. Windows x86_64: other checks

These rows do not share a build.

| Bug | Command or check | Expected result |
|---|---|---|
| `compatibility_aliases_retained_unreachable_targets_2026-07-19` | with the Rust seed of Phase 1 (MSVC), not Stage 4: (a) in Git Bash, with clang-cl, lld-link and llvm-lib on PATH: SIMPLE_NATIVE_BUILD_RUST=1 SIMPLE_NO_STUB_FALLBACK=1 SIMPLE_DUMP_STUBS=stubs.txt LINK=-map:$(cygpath -am alias.map) src/compiler_rust/target/bootstrap/simple.exe native-build --source src/lib --source test/fixtures --entry-closure --entry test/fixtures/repro/vpclean_ci/compat_alias_main.spl -o alias.exe, then ./alias.exe, then grep compat_alias alias.map. (b) sh scripts/check/check-windows-coff-compat-alias-gc.shs (needs kernel32.lib of the Windows SDK) | both must pass. (a) stubs.txt lists the two aliases compat_alias_lib__compat_alias_live_target and compat_alias_lib__compat_alias_dead_target, alias.exe prints alias 42, and alias.map lists the live target but no compat_alias_dead_target. (b) PASS. The map replaces llvm-nm, because lld-link writes no symbols into the .exe. A cross link on Linux predicts that (a) keeps the dead target; if it does, this is a fail receipt |
| `nativeall_process_capture_tuple_provider_missing_2026_11_06` | SIMPLE_MEM_HARDEN=1; build test/fixtures/compiler/process_capture_owned_block/main.spl against the Windows native-all archive with a Stage 2 or later, and run it | exit 0 and the line: process capture owned block OK |
| `bug_claim_cross_namespace_lock_recovery_2026_11_29` | run sh scripts/check/bug-claim.shs claim and heartbeat on one test row from Git Bash and from WSL ubuntu-p2 at the same time, on a scratch copy of the tracker | neither side removes the live lock of the other. A close also needs two specs for this case, which do not exist |
| `host_env_wsl_inherits_windows_host_config_2026-12-17` | in a WSL2 distro with LLVM 23 and more than 32 GiB: sh scripts/bootstrap/phase2.shs --backend=llvm | the log skips DESKTOP-VMF96U6.sdn (platform windows), and Stage 2 and its compiler tests pass |
| `engine2d_vulkan_swapchain_registry_disconnect_2026-08-11` | on a Windows machine with a Vulkan driver: simple test test/03_system/app/game/feature/live_window_vulkan_present_spec.spl | the examples pass with a Vulkan window backend. offscreen_compositor in the output means that no window was used, and is not a pass |

## 6. macOS arm64: Stage 2 and Stage 3

Start the first row. The next three rows read the Stage 2 and the Stage 3 log of the same run. The resume row needs its admitted Stage 2.

| Bug | Command or check | Expected result |
|---|---|---|
| `bootstrap_macos_blocked_seed_compile_and_linux_only_stage3_authority_2026-09-06` | sh scripts/bootstrap/bootstrap-from-scratch.sh --full-bootstrap --deploy, with nothing else running | the Stage 3 manifest verifies. On 2026-12 CI (run 50893076788) it stopped earlier: could not publish the admitted Phase 2 runtime capsule |
| `stage3_macos_full_graph_hir_sigsegv_2026_09_21` | read the Stage 3 log of the same run | HIR finishes every module of the graph (848 when filed) without exit 139 |
| `stage3_selfhost_zerokind_compile_specialized_template_release_macos_2026-09-05` | grep -c E-MIR-TYPE-ZeroKind in the Stage 3 log of the same run | 0, and the log reaches phase5:mode_dispatch |
| `self_hosted_symbol_table_hirtype_garbage_at_rest_2026-08-31` | SIMPLE_MIR_TAG_PROBE=1 <Stage 2 simple> native-build scripts/check/cert/redeploy_gate/fixtures/stage2_module_path_naming.spl, and the Stage 3 log of the same run | no HirType with disc=-1, and 0 ZeroKind errors |
| `stage3_resume_darwin_rss_cap_and_self_count_admission_traps_2026-11-13` | sh scripts/bootstrap/bootstrap-from-scratch.sh --resume-stage3-from-admitted=<output> --bootstrap-receipt=<stage3 receipt> --jobs=1 | VERDICT is a pass; no exit 88 (rss-cap-exceeded), and the wrapper processes are not counted as other builds |

## 7. macOS arm64, 24 GB: Stage 2 compiler tests

Check first whether the rerun of 2026-12-23 has a result.

| Bug | Command or check | Expected result |
|---|---|---|
| `stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16` | on the 24 GB arm64 Mac: BOOTSTRAP_VERIFY_* limits 57600, 61200 and 172800 s; sh scripts/bootstrap/admit-built-stage2-compiler-tests.shs --source-root=<checkout> --output=<output> --platform=aarch64-apple-darwin | compiler_cli_build result=PASS and no worker exit -1. The run of 2026-12-23 hit the 4500 s limit; a rerun at 67a0e56aaf4 was started that day |

## 8. macOS arm64: Stage 4

Needs the Stage 4 compiler of the run in section 6.

| Bug | Command or check | Expected result |
|---|---|---|
| `native_backend_spec_compile_killed_wall_timeout_macos_2026-10-30` | <Stage 4 simple> test test/02_integration/app/test_runner_native_backend_spec.spl --mode=interpreter | 2/2 inside the test deadline, no unbound extern malloc |
| `macos_vulkan_2d_vector_font_empty_batch_native_fault_2026-07-26` | with MoltenVK 1.4.1: <Stage 4 simple> native-build --entry test/01_unit/lib/gpu/engine2d/vulkan_font_empty_batch_native_probe_spec.spl, then run it | the empty batch is refused by the guard, the program exits 0, no native fault |
| `compatibility_aliases_retained_unreachable_targets_2026-07-19` | <Stage 4 simple> native-build --source src/lib --entry-closure --entry test/fixtures/repro/vpclean_ci/dead_function_strip.spl -o dead_strip, then ./dead_strip, then nm dead_strip | the output is live 3, and nm does not list vpclean_unreachable_helper. The alias case itself passed on macOS on 2026-12-17 (macho_subsections_dead_strip_darwin_test.shs); this run shows that Stage 4 passes -dead_strip to the linker |

## 9. FreeBSD 14.4: no Stage 2 needed

Use any arm64 FreeBSD guest; the seed must be built in it.

| Bug | Command or check | Expected result |
|---|---|---|
| `smf_aarch64_elf_relocations_dropped_2026-11-13` | in a FreeBSD 14.4 arm64 guest with a seed built there: simple compile test/fixtures/repro/vpclean_ci/smf_sum.spl -o smf_sum.smf, then simple run smf_sum.smf | both exit 0, output: sum=45 (Linux aarch64 passes with the seed) |

## 10. FreeBSD 14.4: Stage 2 and Stage 3

The script of the first row starts the guest, downloads the image and builds Stage 2, 3 and 4. The second row needs the same guest with one more variable, so it has its own three commands.

| Bug | Command or check | Expected result |
|---|---|---|
| `bootstrap_portability_prefix_owner_drift_2026_10_12` | QEMU_ARCH=amd64 sh scripts/check/check-freebsd-bootstrap-qemu.shs --full (any Linux host with QEMU; it downloads the FreeBSD 14.4 image) | exit 0. This run uses the parts that the gate only compares as text: the LLVM 23 packages and environment, --jobs=full, and the Stage 3 binary path. The --smoke mode only boots the guest. The reported fault itself, a gate that rejects current sources, is shown by sh scripts/check/check-bootstrap-portability.shs, which passes on Linux aarch64 since 2026-12-23. A close also needs acceptance rows and two specs, which do not exist |
| `stage3_scv_inventory_noncanonical_2026_09_20` | in the checkout in a FreeBSD amd64 guest with 32 GB: (1) sh scripts/bootstrap/bootstrap-from-scratch.sh --backend=llvm --mode=dynload --full-bootstrap --stop-after-stage2 --no-mcp --jobs=full (2) sh scripts/bootstrap/produce-bootstrap-planner-admission-v2.shs --target=//bootstrap:stage3 --reason=verify-landed-compiler-fix --parent-compiler=build/bootstrap/stage2/x86_64-unknown-freebsd/simple --out=$PWD/build/bootstrap/stage3-receipt.env (3) SIMPLE_SCV_INVENTORY_COLD_INIT=1 sh scripts/bootstrap/bootstrap-from-scratch.sh --bootstrap-receipt=$PWD/build/bootstrap/stage3-receipt.env --resume-stage3-from-admitted=build/bootstrap --mode=dynload --no-mcp --jobs=1 | step 3 does not print inventory-noncanonical; record the peak memory (26 GiB when filed) |

## Not in this list

- `mem_infra_parity_specs_cranelift_arm_demotes_to_interpreter_2026-08-09` is open: guard pages for Windows are not written.
- `windows_p4_scv_admission_compiler_import_rss_2026_11_30` is open: the compiler import still needs too much memory.
