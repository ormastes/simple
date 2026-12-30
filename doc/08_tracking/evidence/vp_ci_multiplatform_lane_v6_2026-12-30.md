# Lane V6 Evidence — CI / Multiplatform VP Audit (`release/1.0.0`)

- **Base SHA:** `024b1423cf73e5eab1d623f13fad4e59b2526f77` (`origin/release/1.0.0`)
- **Date:** 2026-12-30
- **Scope:** 18 CI-gated / Linux / macOS / Windows `verification_pending` bugs

## Code Fix Landed

- `scripts/release/cross-compile-platform-tools.shs`: Pass `--target=$T_CLANG_TRIPLE` in the `darwin-clang` wrapper whenever building cross-arch Darwin targets (e.g. `darwin-x86_64` on `macos-15-arm64`), and ensure the wrapper is always created for cross-arch Darwin even if link-guard env vars are unset.
  - Root cause observed in `platform-wide-tools-rc.yml` run `52434007107` job `162207462021` (`Tools & MCP darwin-x86_64 [1/simple_mcp_server,simple_lsp_mcp_server]`): all 446/252 objects compiled cleanly to `unknown-x86_64`, then linking failed across all 8 executable shards (`[1..8]`) with `ld: warning: ignoring file .../libspl_objects.a, building for macOS-arm64 but attempting to link with file built for unknown-x86_64`.
  - Regression assertion added to `cross-compile-platform-tools.shs --selftest`; verified `sh -n` and `--selftest` PASS.

## Closed Bug (Tracking v2 §9 Verified)

- `darwin_ci_tools_link_clang_probe_launch_failure_2026-12-23` (`P1`, macOS):
  - Producer `rc-1.0.0-rc.88` (`8964950abd3cde514a4822979cf994fb26f211b8`) contains both `933469727f2e922343c83e9e30c2c6b694a7a85a` and `9c95a80c140e1c4e338bd2e44945bf84fa025783`.
  - `platform-wide-tools-rc.yml` run `52434007107` (`headSha=ace0789040d433b694c3a8368e98f8dfadbe390e`, ancestor of `024b1423cf73e`): 10/11 `darwin-arm64` jobs completed `success` (`overall_status: ok`) linking via `darwin-clang`, including `162207462051` (`[4/spm,simple_lint]`) and `162207462050` (`[1/simple_mcp_server,simple_lsp_mcp_server]`). Shard `[3]` (`162207461987`) also linked `simple_build_runner` (3229 KB, `0 failed`) before hitting timeout (`exit 124`) on `simple_interpreter`.

## Notes on Other Workflows Checked

- `release.yml` runs `52109106441` and `52027598211` completed `success` only because every build job was skipped after `Check Version Change`; no Stage-1 proof exists.
- `macos-arm64-p4-ci.yml` run `52074695385` completed `success` only because `P3a->P3b`, `P4a`, and `P4b` were all skipped after `resolve darwin-arm64 RC`.
- `simpleos-build.yml` runs `52447699874` / `52676767362` ran on `main` (`f4095fd1e1`), which lacked `release/1.0.0`'s `bootstrap_phase_c_small_host_single_unit_active` fix (verified passing locally on `release/1.0.0` via `bootstrap_phase_c_small_host_single_unit_test.shs` and `bootstrap_stage2_matrix_whole_program_test.shs`).
- `platform-wide-rc.yml` run `52608343066` failed on `main` (`f4095fd1e1`) at `SELFTEST FAIL: SIMPLE_RUNTIME_PATH was dropped across nonstreaming env -i`; `cross-compile-platform-rc.shs --selftest` already PASSES on `release/1.0.0`.
- Active runs at audit time (not yet completed, not used to close): `windows-build.yml` `52686804220` (`d657b9eea7`, step 27 `Build Rust seed`) and `phase-ladder.yml` `52669710664` (`da5dcbbd8e`, `rung 1 linux-aarch64` success, `linux-x86_64` and `windows-x86_64` in progress).
- `rust-bootstrap-multiplatform.yml` `52522723114` (`123a92b712`) passed Stage-2 native build (2037 modules) & capsule publish, then failed `stage2-compiler-tests (status=88)`.
- `rt_process_start_identity` fix verified present at `src/runtime/runtime_process_tree.c:623`.
- SDK run `52351654725` (`Assemble SDK (windows-x86_64-msvc)` job `162056291562`) completed `cancelled`.

## Full 18-Bug Status Table

| # | Bug ID | Status | Key Run / Job / Blocker |
|---|--------|--------|-------------------------|
| 1 | `linux_bootstrap_llvm18_vs_llvm23_authority_2026_10_12` | `BLOCKED_ON_TARGET_CI` | RBM `52522723114` job `162495969729` failed `stage2-compiler-tests (status=88)` after Stage-2 build (2037 modules) |
| 2 | `simpleos_ci_stage2_matrix_refused_whole_program_2026-12-22` | `BLOCKED_ON_TARGET_CI` | Local unit tests PASS on `release/1.0.0`; `simpleos-build.yml` on `main` (`52447699874`/`52676767362`) fails pre-fix; `release/1.0.0` runs cancelled |
| 3 | `release_stage1_native_build_worker_sigsegv_2026_10_20` | `BLOCKED_ON_TARGET_CI` | `rt_process_start_identity` fixed at `runtime_process_tree.c:623`; `release.yml` `52109106441` skipped all build jobs |
| 4 | `ci_stage2_native_build_one_file_fails_windows_msvc_and_linux_2026-12-21` | `BLOCKED_ON_TARGET_CI` | `windows-build.yml` `52686804220` in progress (step 27); `platform-wide-rc.yml` `52255153098` timed out (`exit 124`) |
| 5 | `phase2_candidate_native_smokes_access_violation_2026_11_02` | `BLOCKED_ON_TARGET_CI` | Needs native Windows x86_64 MinGW Stage-2 smoke of `hello.spl` + `variable.spl` |
| 6 | `stage3_macos_full_graph_hir_sigsegv_2026_09_21` (P0) | `BLOCKED_ON_TARGET_CI` | `macos-arm64-p4-ci.yml` `52074695385` skipped `P3a->P3b`/`P4a`/`P4b`; needs live macOS arm64 Stage-3 full-graph HIR run |
| 7 | `stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16` | `BLOCKED_ON_TARGET_CI` | Needs live 24 GB macOS arm64 `admit-built-stage2-compiler-tests.shs` PASS (`compiler_cli_build`) |
| 8 | `darwin_ci_tools_link_clang_probe_launch_failure_2026-12-23` | `CLOSED` | `platform-wide-tools-rc.yml` `52434007107` (`rc-1.0.0-rc.88`): 10/11 `darwin-arm64` jobs green incl. `162207462051`, `162207462050` |
| 9 | `coff_weak_external_judged_by_nm_size_refuses_windows_link_2026-12-25` | `BLOCKED_ON_TARGET_CI` | SDK run `52351654725` job `162056291562` cancelled; needs rebuilt Windows GNU `libbackend_c` link proof |
| 10 | `stage2_compiler_tests_rss_cap_memory_growth_2026-12-24` | `BLOCKED_ON_TARGET_CI` | Needs `admit-built-stage2-compiler-tests.shs` completing without RSS-cap kill or timeout |
| 11 | `candidate_hir_typekind_escapes_codec_visitor_2026-11-14` | `BLOCKED_ON_TARGET_CI` | Needs fresh post-split Windows MSVC Stage-2 uncached `watcher_client.spl` encode |
| 12 | `resume_stage3_materialized_links_dir_junction_refusal_2026-11-14` | `BLOCKED_ON_TARGET_CI` | Needs live resumed Windows MSVC Stage-3 replay after full Stage-2 admission |
| 13 | `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16` | `BLOCKED_ON_TARGET_CI` | 3 Windows Stage-2 8 GiB `fail` receipts (2026-12-29); needs Windows MSVC P4 passing all 4 specs |
| 14 | `stage2_candidate_trait_dispatch_and_mir_segv_2026-11-14` | `BLOCKED_ON_TARGET_CI` | Needs Windows MSVC Stage-2 `compiler_cli_build` with 48-64 GiB pagefile (no SIGSEGV/SIGABRT) |
| 15 | `windows_core_http_client_unavailable_2026_10_27` | `BLOCKED_ON_TARGET_CI` | Needs Windows MSVC P4 `simple.exe` loopback run of `minio_binary_put_spec.spl` + `minio_put_object_bounded_read_spec.spl` |
| 16 | `windows_production_dynamic_backend_provider_incomplete_2026-10-05` | `BLOCKED_ON_TARGET_CI` | Needs Windows MSVC P4 `windows_backend_plugin_dll_hello_spec.spl` (1/1) with LLVM & Cranelift DLLs |
| 17 | `windows_stage2_tests_exceed_hosted_job_limit_2026-12-23` | `BLOCKED_ON_TARGET_CI` | `windows-build.yml` `52686804220` still in progress (step 27 `Build Rust seed`) |
| 18 | `windows_stage4_compiler_backfill_capsule_missing_2026-12-15` | `BLOCKED_ON_TARGET_CI` | Needs live Windows Stage-4 self-link consuming `libsimple_compiler_backfill.a` capsule |
