# Carbon Parallel Windows-Only Bug & Todo Closure Plan (2026-12-26)

- **Branch:** `release/1.0.0`
- **Baseline SHA:** `4056601cd6c` (supersedes `windows_only_bug_todo_closure_carbon_plan_2026-12-19.md`; refreshed at `4686d7d7061`)
- **Merged Sessions:**
  - **Session 1 (MSVC Bootstrap, PID `23360`):** **Closed** (abrupt exit at `14:14:30 KST` leaving dead PID `12852`'s `stage2-native-cache.writer` lock in `pinned-3b3bc9c6213a`; run-2 and run-3 logs archived to `build/restart-logs/p2-msvc-p2.3b3bc-run2.log` and `p2-msvc-p2.3b3bc-run3-writerlock.log`). Abandoned `12/25` `pinned-*` directories reclaimed and `C:\dev\wt-win-bootstrap-restart` advanced to latest `origin/release/1.0.0` (1,210+ commits newer than `3b3bc9c6213`), running clean MSVC Phase 2 under `jobrun.ps1` (`MSYS2_PATH_TYPE=inherit`, 32 GiB Job Object cap, 86400s timeouts). Advance P3 -> P4 -> P5 once Phase 2 finishes.
  - **Session 2 (Windows SDK Handover, PID `27044`):** **Closed** cleanly (idle shells only). Continued from `doc/03_plan/release/1.0.0/windows_sdk_handover_2026-12-25.md`: ladder run `51855880082` published `rc-1.0.0-rc.86` (`C=4c7b648b53d18a2c19e631a76b28204191ebf08c`); TODO `1597` closed via PR `#21081`; `platform-wide-tools-rc.yml` run `51886239397` is in progress (102 jobs at `05:35Z`: 4 success, 6 in_progress, 89 queued, 1 skipped, 2 non-SDK failures).
- **Audited Scope:** `36` true Windows-only non-closed bugs + `28` true Windows-only non-closed TODOs (`64` total), plus `2` additional Windows-facing release/SDK bugs updated in Wave 3 (`released_compiler_unusable_in_user_git_project_2026-12-23`, `sdk_downloads_point_at_deleted_release_no_published_release_2026-12-21`).
- **Concurrency & Memory Policy:** At most `4` concurrent subagents; local fix-lane tests/compiles capped at `8 GiB` one at a time while MSVC Phase 2 holds up to `32 GiB` on the `64 GiB` host. Default build route: `file -> obj` via `simple_build_runner`.
- **Single-Writer TODO Rule:** Parallel bug lanes emit JSON receipts (`todo_receipts_<lane>.json`); only single-writer sync PRs edit and reseal `doc/08_tracking/todo/todo_db.sdn`.
- **Closure Gate:** Real fixes first -> `verification_pending` once fix + local spec passes -> **mandatory independent read-only Carbon review (`0 P0, 0 P1`)** before merge -> `closed` ONLY with passing Windows acceptance receipts (`source_sha`, `evidence_ref`, `executed_count > 0`, `environment_id=windows_x86_64`, `confidence=reviewed`, `review_ref`, `root_owner_ref`) and `check-bug-close-evidence.shs` (2 distinct existing repo-relative `_spec.spl` paths). Unverifiable/host-blocked items remain open/blocked with honest blockers.

## Live Status Summary (at `ce0f8574a90`, post-Wave-3)

- **36 true Windows-only bugs:** `2` closed | `30` `verification_pending` | `4` `open` (`bootstrap_stage2_seed_parent_retention_oom_2026-10-22`, `freebsd_qemu_check_windows_host_prereq_2026-12-24`, `stage2_compiler_tests_rss_cap_memory_growth_2026-12-24`, `windows_p4_scv_admission_compiler_import_rss_2026_11_30`)
- **2 extra Windows-facing bugs updated in Wave 3:** `released_compiler_unusable_in_user_git_project_2026-12-23` (`verification_pending`, PR `#21087`), `sdk_downloads_point_at_deleted_release_no_published_release_2026-12-21` (`open`, PR `#21089`)
- **28 true Windows-only TODOs:** `2` closed (`1597`, `1599`) | `21` `verification_pending` | `3` `blocked` (`344`, `986`, `1579`) | `2` `open` (`1137`, `1596`)

## Lane & Wave Matrix

| Lane | Wave | Scope | PR | Status |
|---|---|---|---|---|
| `C0` | 0 | Remake Carbon plan (this document) | `#20985` | merged (`0ecff2a0093`) |
| `B1` | 1 | Windows owned-process `_SIMPLE_STACK_SET` stripping (`closed`) | `#20995` | merged (`168adea8d78`) |
| `B2` | 1 | Windows `host_os()` without `OS` env var + TODO `1598` receipt | `#20993` | merged (`a060c880b72`) |
| `B3` | 1 | Resumed Stage 3 materialized dir-junction acceptance | `#20994` | merged (`bda7516561a`) |
| `B4` | 1 | Windows `mem_guard.rs` guard pages + COFF weak external verification | `#20997` | merged (`dd1d3158867`) |
| `B5` | 2 | MSVC bootstrap config cleanup + FreeBSD QEMU Windows prereq | `#21000` | merged (`90f49181bce`) |
| `B6` | 2 | Pure-Simple `SIMPLE_JIT_SPEC_ENTRY=1` & LLVM plugin specs | `#21007` | merged (`2972fec9c02`) |
| `B7` | 2 | SCV RSS, Stage 2 RSS cap/growth, hosted 6h limit, seed retention | `#21006` | merged (`5cf6e3b5ac3`) |
| `S1` | 2 | TODO `1599` README/logo review (`closed`) | `#21008` | merged (`2b353ce3443`) |
| `V1c` | 2 | Audit 10 VP Windows bugs (23/24 specs + cross-target selftest) | `#21014` | merged (`fbc6100f8bd`) |
| `V1b` | 2 | Fix `localize-windows-compiler-backfill.shs` 64-bit tool selection + verify | `#21017` | merged (`78f679578a9`) |
| `V1d` | 2 | SCV cold-init + TODO `1440`/`1439`/`726`/`767`/`862`/`941`/`998`/`1136` audit | `#21021` | merged (`7c1b4591e1a`) |
| `V1` | 2 | Early Windows verification wave (`bcrypt`, `wm_scene`, `balloon`, `trace_seed`) | `#21027` | merged (`309c2648fba`) |
| `W6-pre` | 2 | Single-writer `todo_db.sdn` consolidation (+32 receipts, `1599` closed) | `#21029` | merged (`28a3cf944e6`) |
| `S1-1597` | 2 | Close TODO `1597` on `rc-1.0.0-rc.86` (`std ok` in `3.24 s`) | `#21081` | merged (`6fbe6f41302`) |
| `V1e` | 2 | Close `link_library_paths_split_on_colon_on_windows_2026-12-25` + asset-root check | `#21032` | merged (`ba7c43e85e3`) |
| `F1` | 3 | Fix relative backslash identity + snapshot/checkout guard (Carbon APPROVE) | `#21087` | merged (`736b582916d`) |
| `F2` | 3 | Fix `simple.nsi` headers/`RequestExecutionLevel`/`un.WordReplace` + specs (Carbon APPROVE) | `#21086` | merged (`d538aeb920d`) |
| `F3` | 3 | Fix Stage 3 PS1/lineage/COFF fence/RC level3 specs (Carbon re-review APPROVE) | `#21091` | merged (`cecfa327e5d`) |
| `F4` | 3 | Windows Stage 2 cache resume workflow + FreeBSD/SDK specs (Carbon APPROVE) | `#21089` | merged (`90ea36b0dfb`) |
| `W3-sync` | 3 | Consolidate `todo_receipts_f4.json` (TODO `1596` acceptance + receipt) + update this plan | `#21101` | in_progress |
| `F5` | 4 | Harden `windows-build.yml` cache staging/pruning/env fallback marker (PR `#21089` P2s) | `#21102` | merged |
| `M1` | 3-4 | Clean MSVC Phase 2 on latest `origin/release/1.0.0` (`jobrun.ps1` 32 GiB) -> P3 -> P4 -> P5 | - | restarting (P2) |
| `W-BLK` | 5 | Transition host/CI-blocked Windows-only bugs (`freebsd_qemu`, `sdk_downloads`) & TODOs (`1098`, `1137`, `1596`) `open` -> `blocked` | pending | in_progress |
| `S1-rc2` | 4 | Tools RC `51886239397` -> `sdk-release.yml` trial -> real -> `spm.exe` test -> close TODO `1596` | - | waiting CI |
| `V2` | 4 | Post-P4 Windows verification & closure sweep | - | pending |
| `W6` | 5 | Final single-writer `todo_db.sdn` consolidation & reseal | - | pending |

## True Windows-Only Bugs (36)

### `closed` (2)
- `windows_owned_process_child_inherits_stack_marker_2026-12-25` (P2) — PR `#20995`
- `link_library_paths_split_on_colon_on_windows_2026-12-25` (P3) — PR `#21032`

### `open` (4)
- `bootstrap_stage2_seed_parent_retention_oom_2026-10-22` (P3) — v2 classified (PR `#21006`)
- `freebsd_qemu_check_windows_host_prereq_2026-12-24` (P3) — `blk_missing_rsync`, `blk_offline_freebsd_media` (PR `#21000`, `#21089` 10/10 preflight)
- `stage2_compiler_tests_rss_cap_memory_growth_2026-12-24` (P1) — MIR peak blocker (PR `#21006`)
- `windows_p4_scv_admission_compiler_import_rss_2026_11_30` (P2) — awaiting P4 measurement (PR `#21006`)

### `verification_pending` (30)
- `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout` (P2) — Lane `V2`
- `BUG-STAGE3-RESUME-SOURCE-POLICY-20261011` (P1) — PR `#21091` lineage test PASS; Lane `V2`
- `bootstrap_older_compiler_runtime_source_list_skew_2026-12-15` (P2) — Lane `V2`
- `coff_weak_external_judged_by_nm_size_refuses_windows_link_2026-12-25` (P1) — PR `#20997`, `#21091` (33/33 PASS); Lane `V2`
- `cross_target_link_no_runtime_2026_10_26` (P2) — Lane `V2`
- `hir_worker_12gb_rss_and_silent_kb_override_2026-12-13` (P3) — Lane `V2`
- `llvm_plugin_specs_windows_surface_missing_and_timeout_2026-12-24` (P3) — PR `#21007`; Lane `V2`
- `mem_infra_parity_specs_cranelift_arm_demotes_to_interpreter_2026-08-09` (P2) — PR `#20997`; Lane `V2`
- `native_build_threads1_specs_vs_fail_closed_pool_2026-12-22` (P2) — PR `#21091` (`env_get_opt` fix); Lane `V2`
- `os_crypto_native_failures_2026_10_31` (P1) — Lane `V2`
- `phase2_one_thread_mir_admission_frontend_share_2026-12-15` (P1) — Lane `V2`
- `resume_stage3_materialized_links_dir_junction_refusal_2026-11-14` (P1) — PR `#20994`, `#21091` (PS1 PASS); Lane `V2`
- `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16` (P1) — Lane `V2`
- `spm_windows_sdk_install_path_msvc_abi_gaps_2026-12-21` (P3) — Lane `S1-rc2`
- `stage2_matrix_compiler_cli_build_exceeds_campaign_serial_nm_codegen_2026-12-14` (P2) — Lane `V2`
- `std_bcrypt_hash_always_2a_prefix_2026-12-15` (P3) — PR `#21027`; Lane `V2`
- `test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07` (P2) — Lane `V2`
- `trace_seed_lacks_owned_process_v3_adapter_2026-11-06` (P2) — PR `#21027`; Lane `V2`
- `win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16` (P1) — Lane `V2`
- `windows_balloon_memory_headroom_false_refusal_2026-11-13` (P2) — PR `#21027` (18/18); Lane `V2`
- `windows_core_http_client_unavailable_2026_10_27` (P1) — Lane `V2`
- `windows_host_os_depends_on_os_env_variable_2026-12-25` (P3) — PR `#20993`; Lane `V2`
- `windows_mcp_native_build_blocked_at_hir_entry_2026-09-01` (P3) — Lane `V2`
- `windows_msvc_bootstrap_has_no_release_compiler_2026-12-23` (P2) — PR `#21000`; Lane `M1`
- `windows_package_compiler_has_no_asset_root_2026-12-23` (P2) — PR `#21032`, `#21086` (`blk_nsis_makensis_verify`)
- `windows_scv_inventory_cold_init_memory_2026-11-07` (P2) — PR `#21021` (9/9); Lane `V2`
- `windows_stage2_tests_exceed_hosted_job_limit_2026-12-23` (P1) — PR `#21089`, `#21102` (`blk_hosted_cache_resume_proof`)
- `windows_stage4_compiler_backfill_capsule_missing_2026-12-15` (P1) — PR `#21017`; Lane `V2`
- `windows_stage_runnable_pe_admission_2026-11-07` (P2) — Lane `V2`
- `wm_scene_web_lane_layout_scrambled_2026-07-03` (P3) — PR `#21027` (5/5); Lane `V2`

### Excluded Non-Windows-Only Bugs (4)
- `release_stage1_native_build_worker_sigsegv_2026_10_20` (Linux x86_64)
- `mir_builder_take_window_whole_copy_superlinear_lowering_rss_2026-12-20` (Linux aarch64)
- `stage2_compiler_cli_build_rss_exceeds_63gib_cap_aarch64_2026-12-19` (Linux aarch64)
- `web_css_package_authority_adapter_2026-07-27` (macOS Darwin Electron)

## True Windows-Only TODOs (28)

### `closed` (2)
- `1597` (P1) — PR `#21081` (`rc-1.0.0-rc.86` `std ok` in `3.24 s`, `57 MiB` RSS)
- `1599` (P3) — PR `#21008` / `#21029` (README + logo second review)

### `blocked` (3)
- `344` (P2) — blocked by cross-platform `todo:341`
- `986` (P1) — WSL `ubuntu-p2` filesystem health
- `1579` (P2) — Windows native application & rendering qualification

### `open` (2)
- `1137` (P1) — R6-R7 quiet Windows benchmark window
- `1596` (P1) — Publish Windows SDK `sdk-1.0.0-rc.2` + download test (`W3-sync` acceptance + receipt from PR `#21089`, waiting on `51886239397`)

### `verification_pending` (21)
- `726` (P1), `767` (P1), `862` (P1), `919` (P1), `929` (P1), `931` (P1), `936` (P2), `941` (P2), `948` (P2), `998` (P1), `1136` (P1), `1292` (P1), `1439` (P2), `1440` (P2), `1504` (P2), `1505` (P1), `1506` (P1), `1560` (P2), `1568` (P3), `1590` (P1), `1598` (P3)

### Excluded Non-Windows-Only TODOs (5)
- `588`, `904`, `1098`, `1321`, `1324`

## Mandatory Closure Gates (All Lanes)
- `sh scripts/check/bug-db-shard.shs check`
- `sh scripts/check/check-bug-status-consistency.shs`
- `sh scripts/check/check-bug-records-not-truncated.shs`
- `sh scripts/check/check-bug-close-evidence.shs origin/release/1.0.0..HEAD`
- `sh scripts/audit/direct-env-runtime-guard.shs --working`
- Single-writer TODO PRs additionally: `check-todo-db-ids.shs`, `check-tracking-db-unique-ids.shs`, `check-open-bug-todos.shs`, `check-todo-seal-sidecar-count.shs`
