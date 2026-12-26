# Carbon Parallel Windows-Only Bug & Todo Closure Plan (2026-12-26)

- **Branch:** `release/1.0.0`
- **Baseline SHA:** `4056601cd6c` (supersedes `windows_only_bug_todo_closure_carbon_plan_2026-12-19.md`)
- **Merged Sessions:**
  - **Session 1 (MSVC Bootstrap, PID `23360`):** Kept alive during Phase 2 (`C:\dev\wt-win-bootstrap-restart` pinned at `3b3bc9c6213`, 32 GiB Job Object cap, 24h timeouts, `p2-msvc-p2.log`). Advance through P3 -> P4 -> P5 once Phase 2 finishes, then close PID `23360`.
  - **Session 2 (Windows SDK Handover, PID `27044`):** Closed cleanly (idle shells only). Continued from `doc/03_plan/release/1.0.0/windows_sdk_handover_2026-12-25.md` and `start_here.md` (`C=4c7b648b53d18a2c19e631a76b28204191ebf08c`, ladder run `51855880082`).
- **Audited Scope:** `36` true Windows-only non-closed bugs + `28` true Windows-only non-closed TODOs (`64` total).
- **Concurrency & Memory Policy:** At most `4` concurrent fix subagents; local fix-lane tests/compiles capped at `8 GiB` one at a time while MSVC Phase 2 holds up to `32 GiB` on the `64 GiB` host. Default build route: `file -> obj` via `simple_build_runner`.
- **Single-Writer TODO Rule:** Parallel bug lanes emit JSON receipts (`todo_receipts_<lane>.json`); only Lane `W6` edits and reseals `doc/08_tracking/todo/todo_db.sdn`.
- **Closure Gate:** Real fixes first -> `verification_pending` once fix + local spec passes -> `closed` ONLY with passing Windows acceptance receipts (`source_sha`, `evidence_ref`, `executed_count > 0`, `environment_id=windows_x86_64`, `confidence=reviewed`, `review_ref`, `root_owner_ref`) and `check-bug-close-evidence.shs` (2 distinct existing repo-relative `_spec.spl` paths). Unverifiable/host-blocked items remain open/blocked with honest blockers.

## Lane & Wave Matrix

| Lane | Wave | Scope | Bugs | TODOs | Branch | Status |
|---|---|---|---:|---:|---|---|
| `C0` | 0 | Remake Carbon plan (this document) | - | - | `work/win-only-carbon-plan-20261226` | in_progress |
| `B1` | 1 | Windows owned-process `_SIMPLE_STACK_SET` stripping | 1 | - | `work/win-stack-marker` | pending |
| `B2` | 1 | Windows `host_os()` without `OS` env var (`env_ops.spl`) | 1 | 1 (1598 receipt) | `work/win-host-os-env` | pending |
| `B3` | 1 | Resumed Stage 3 materialized dir-junction acceptance | 1 | - | `work/win-stage3-junction` | pending |
| `B4` | 1 | Windows `mem_guard.rs` guard pages + COFF weak external verification | 2 | - | `work/win-mem-guard-coff` | pending |
| `B5` | 2 | MSVC bootstrap config cleanup + FreeBSD QEMU Windows prereq | 2 | - | `work/win-msvc-config-bsd-prereq` | pending |
| `B6` | 2 | Pure-Simple `SIMPLE_JIT_SPEC_ENTRY=1` & LLVM plugin specs | 1 | - | `work/win-llvm-plugin-jit` | pending |
| `B7` | 2 | SCV RSS, Stage 2 RSS cap/growth, hosted 6h limit, seed retention | 4 | - | `work/win-scv-and-stage2-rss` | pending |
| `S1` | 2 | SDK handover: TODO 1599 (README/logo), run `51855880082`, TODO 1597, tools RC, SDK RC.2, TODO 1596 | 1 | 3 (1596, 1597, 1599) | `work/win-sdk-readme-and-ci` | pending |
| `V1` | 3 | Early Windows verification wave (non-P4 gated) | 4 | 6 | `work/win-early-verify-20261226` | pending |
| `M1` | 3-4 | MSVC bootstrap completion (Phase 2 -> P3 -> P4 -> P5 deploy) | - | - | `C:\dev\wt-win-bootstrap-restart` | running (P2) |
| `V2` | 4 | Post-P4 Windows verification & closure sweep | 19+ | 18 | `work/win-p4-verify-20261226` | pending |
| `W6` | 5 | Single-writer `todo_db.sdn` consolidation & reseal | - | 28 | `work/win-only-todo-close-20261226` | pending |

## True Windows-Only Non-Closed Bugs (36)

### `in_progress` (1)
- `coff_weak_external_judged_by_nm_size_refuses_windows_link_2026-12-25` (P1) — Lane `B4` (fixes `38d64fe3845` + `d8f58521fb1` landed; verify spec, release claim, -> `verification_pending`)

### `open` (11)
- `windows_owned_process_child_inherits_stack_marker_2026-12-25` (P2) — Lane `B1`
- `windows_host_os_depends_on_os_env_variable_2026-12-25` (P3) — Lane `B2`
- `resume_stage3_materialized_links_dir_junction_refusal_2026-11-14` (P1) — Lane `B3`
- `mem_infra_parity_specs_cranelift_arm_demotes_to_interpreter_2026-08-09` (P2) — Lane `B4`
- `windows_msvc_bootstrap_has_no_release_compiler_2026-12-23` (P2) — Lane `B5`
- `freebsd_qemu_check_windows_host_prereq_2026-12-24` (P3) — Lane `B5`
- `llvm_plugin_specs_windows_surface_missing_and_timeout_2026-12-24` (P3) — Lane `B6`
- `windows_p4_scv_admission_compiler_import_rss_2026_11_30` (P2) — Lane `B7`
- `stage2_compiler_tests_rss_cap_memory_growth_2026-12-24` (P1) — Lane `B7`
- `windows_stage2_tests_exceed_hosted_job_limit_2026-12-23` (P1) — Lane `B7`
- `bootstrap_stage2_seed_parent_retention_oom_2026-10-22` (P3) — Lane `B7`

### `verification_pending` (24)
- `BUG-STAGE3-RESUME-SOURCE-POLICY-20261011` (P1) — Lane `V2`
- `os_crypto_native_failures_2026_10_31` (P1) — Lane `V2`
- `phase2_one_thread_mir_admission_frontend_share_2026-12-15` (P1) — Lane `V2`
- `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16` (P1) — Lane `V2`
- `win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16` (P1) — Lane `V2`
- `windows_core_http_client_unavailable_2026_10_27` (P1) — Lane `V2`
- `windows_stage4_compiler_backfill_capsule_missing_2026-12-15` (P1) — Lane `V2`
- `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout` (P2) — Lane `V2`
- `bootstrap_older_compiler_runtime_source_list_skew_2026-12-15` (P2) — Lane `V2`
- `cross_target_link_no_runtime_2026_10_26` (P2) — Lane `V2`
- `native_build_threads1_specs_vs_fail_closed_pool_2026-12-22` (P2) — Lane `V2`
- `stage2_matrix_compiler_cli_build_exceeds_campaign_serial_nm_codegen_2026-12-14` (P2) — Lane `V2`
- `test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07` (P2) — Lane `V2`
- `trace_seed_lacks_owned_process_v3_adapter_2026-11-06` (P2) — Lane `V1`
- `windows_balloon_memory_headroom_false_refusal_2026-11-13` (P2) — Lane `V1`
- `windows_package_compiler_has_no_asset_root_2026-12-23` (P2) — Lane `V1` / `S1`
- `windows_scv_inventory_cold_init_memory_2026-11-07` (P2) — Lane `V2`
- `windows_stage_runnable_pe_admission_2026-11-07` (P2) — Lane `V2`
- `hir_worker_12gb_rss_and_silent_kb_override_2026-12-13` (P3) — Lane `V2`
- `link_library_paths_split_on_colon_on_windows_2026-12-25` (P3) — Lane `V1`
- `spm_windows_sdk_install_path_msvc_abi_gaps_2026-12-21` (P3) — Lane `S1`
- `std_bcrypt_hash_always_2a_prefix_2026-12-15` (P3) — Lane `V1` / `V2`
- `windows_mcp_native_build_blocked_at_hir_entry_2026-09-01` (P3) — Lane `V2`
- `wm_scene_web_lane_layout_scrambled_2026-07-03` (P3) — Lane `V1` / `V2`

### Excluded Non-Windows-Only Bugs (4)
- `release_stage1_native_build_worker_sigsegv_2026_10_20` (Linux x86_64)
- `mir_builder_take_window_whole_copy_superlinear_lowering_rss_2026-12-20` (Linux aarch64)
- `stage2_compiler_cli_build_rss_exceeds_63gib_cap_aarch64_2026-12-19` (Linux aarch64)
- `web_css_package_authority_adapter_2026-07-27` (macOS Darwin Electron)

## True Windows-Only Non-Closed TODOs (28)

### `blocked` (2)
- `344` (P2) — blocked by cross-platform `todo:341` (Lane `V1` check)
- `1579` (P2) — Windows native application & rendering qualification (Lane `V1` check)

### `open` (10)
- `767` (P1) — COFF weak fallback acceptance on admitted FullCLI (Lane `V2`)
- `986` (P1) — WSL `ubuntu-p2` filesystem health (Lane `V1` check / blocker)
- `998` (P1) — RC75 bootstrap-only producer compatibility with P3b route (Lane `V2`)
- `1136` (P1) — R0-R5 Windows bootstrap benchmark handover (Lane `V2`)
- `1137` (P1) — R6-R7 quiet Windows benchmark window (Lane `V2` / blocker if noisy)
- `1590` (P1) — Native `os_crypto` KAT on Windows rebuilt compiler (Lane `V2`)
- `1596` (P1) — Publish Windows SDK `sdk-1.0.0-rc.2` + download test (Lane `S1`)
- `1597` (P1) — Windows `std` `native-build` with ladder run `51855880082` phase 1 compiler (Lane `S1`)
- `1598` (P3) — Make both `host_os` sources agree on Windows without `OS` env (Lane `B2` receipt)
- `1599` (P3) — README and logo second review (`#18849`, `#18906`) (Lane `S1`)

### `verification_pending` (16)
- `726` (P1), `862` (P1), `919` (P1), `929` (P1), `931` (P1), `936` (P2, Lane `V1`), `941` (P2), `948` (P2, Lane `V1`), `1292` (P1, Lane `V1`), `1439` (P2), `1440` (P2), `1504` (P2), `1505` (P1), `1506` (P1), `1560` (P2), `1568` (P3)

### Excluded Non-Windows-Only TODOs (5)
- `588`, `904`, `1321`, `1324`, `1098`

## Mandatory Closure Gates (All Lanes)
- `sh scripts/check/bug-db-shard.shs check`
- `sh scripts/check/check-bug-status-consistency.shs`
- `sh scripts/check/check-bug-records-not-truncated.shs`
- `sh scripts/check/check-bug-close-evidence.shs origin/release/1.0.0..HEAD`
- `sh scripts/audit/direct-env-runtime-guard.shs --working`
- Lane `W6` additionally: `check-todo-db-ids.shs`, `check-tracking-db-unique-ids.shs`, `check-open-bug-todos.shs`, `check-todo-seal-sidecar-count.shs`
