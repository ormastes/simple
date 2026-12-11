# Carbon Review & Replan — Plan 4: Common Bootstrap on Linux (`release/1.0.0`)

**Date:** 2026-12-11 (KST)
**Pinned Plan Snapshot:** `origin/release/1.0.0` @ `7dfdc5d890bcc08165a690383caa75f53a71683d` (`PR #15981`)
**Audited & Synchronized Base:** `origin/release/1.0.0` @ `f53641eedff` (`PR #15986`)
**Source Decision Plan:** [plan4_common_bootstrap_linux_plan_2026-12-11.md](plan4_common_bootstrap_linux_plan_2026-12-11.md)
**Carbon Architecture v1:** [plan4_common_bootstrap_linux_carbon_v1.md](../../../04_architecture/infra/plan4_common_bootstrap_linux_carbon_v1.md)
**Carbon Detail Design v1:** [plan4_common_bootstrap_linux_carbon_design_2026-12-11.md](../../../05_design/infra/plan4_common_bootstrap_linux_carbon_design_2026-12-11.md)
**Research & Requirements:** [Local Research](../../../01_research/local/plan4_common_bootstrap_linux_carbon.md) · [Domain Research](../../../01_research/domain/plan4_common_bootstrap_linux_carbon.md) · [Feature Reqs](../../../02_requirements/feature/plan4_common_bootstrap_linux_carbon.md) · [NFR Reqs](../../../02_requirements/nfr/plan4_common_bootstrap_linux_carbon.md)
**Agent Tasks & System Test Plan:** [Agent Tasks](../../agent_tasks/plan4_common_bootstrap_linux_carbon.md) · [System Test Plan](../../sys_test/plan4_common_bootstrap_linux_carbon.md)

---

## 1. Live `release/1.0.0` Carbon Baseline & Zero-Duplication Ledger

Auditing the 76 open Plan 4 records (`26` TODOs + `50` Bugs from `7dfdc5d890`) against synchronized `origin/release/1.0.0` (`f53641eedff`) establishes the live Carbon library packs, closure ceilings, and PR overlaps:

- **Live Carbon 16-Pack Baseline (`config/build/carbon_lib_packs.sdn`, `simple.carbon-lib-packs/v1`, `0` cycles):**
  - Wave 0: `simple_common` `1.24.0`
  - Wave 1: `simple_nogc_sync_immut` `1.0.0`, `simple_nogc_async_immut` `1.0.0`, `simple_nogc_noalloc` `1.1.0`, `simple_gc_sync_immut` `1.0.0`, `simple_gc_async_immut` `1.0.0`
  - Wave 2: `simple_nogc_async_mut` `1.18.0`, `simple_gc_sync_mut` `1.4.0`, `simple_gc_async_mut` `1.13.0`
  - Wave 3: `simple_nogc_sync_mut` `1.32.3`
  - Wave 4: `compiler_front` `1.12.2`
  - Wave 5: `compiler_hir` `1.13.2`
  - Wave 6: `compiler_mir` `1.9.2`
  - Wave 7: `compiler_codegen` `1.14.0`, `compiler_interp` `1.3.0`
  - Wave 8: `compiler_driver` `1.26.2`
- **Slim-Core Closure Ceilings:** `CLI_MAIN_CLOSURE_CEILING = 1669`, `DEFAULT_COMPOSITION_CLOSURE_CEILING = 26`.
- **Synchronized Delta (`7dfdc5d890..f53641eedff`):**
  - `PR #15983` (`bdc6721f17f`): Pure-Simple `[T]` warning position dedupe + `FLAT_POOL_CODEC_VERSION` v20.
  - `PR #15985` (`b68f6670075`): Pure-Simple runtime/startup/bootstrap M2–M5 parallel cutover (`simple_common 1.24.0`, `compiler_codegen 1.14.0`, `authority-check-shs.shs`).
  - `PR #15986` (`f53641eedff`): Moved `app.interpreter` off vendored tree-sitter snapshot onto `std.common.parser`.
- **Open In-Flight PR Coordination:** `#15984` (typed-array concat), `#15982` (`todo 1124`/`1140`, adjacent to `TODO 1121` & 4 `seed_*_2026-12-10` bugs), `#15979` (fast-gates host fix), `#15974` (`-lsqlite3` omission on Linux `native_all` links), `#15973` (`lib-split` back-edges `174 -> 145`).

### Zero-Duplication Carbon Ownership Ledger

| Plan 4 Subsystem | Live `release/1.0.0` Owner(s) | Carbon Pack / Capsule | Zero-Duplication Carbon Decision |
|---|---|---|---|
| **7-Phase Bootstrap Orchestrator** | `scripts/bootstrap/bootstrap.shs`, `phase1.shs`..`phase7.shs`, `build-phase3-phase4.shs` | Bootstrap Shell / `app/bootstrap_manager` | Use canonical `bootstrap.shs` (`--dry-run`, `--path-check`, `--from=N --to=N`); preserve protected banners (`fast-verify-bootstrap-scripts.shs`). |
| **Rust Seed HIR & Closure Lowering** | `src/compiler_rust/compiler/src/hir/lower/{context,stmt_lowering,expr/calls,expr/control}.rs`, `mangle.rs` | Phase-1 Rust Seed | Batch all `src/compiler_rust/**` Plan 4 fixes upfront before Phase-2 admission to avoid repeated cold seed rebuilds. |
| **Pure-Simple Frontend & Lexer** | `src/compiler/10.frontend/core/{parser_stmts,lexer_struct,frontend}.spl` | `compiler_front` | Fix indented `if`-expression `else:` parity in `parse_if_expr`; keep staged lexer/text switches behind Phase-3 self-host flags. |
| **HIR, Semantics & Trait/Method Resolve** | `src/compiler/20.hir/**`, `src/compiler/35.semantics/resolve.spl`, `src/compiler/25.traits/**` | `compiler_hir` | Resolve undeclared import census, `resolve_methods` default path, and Stage-2 HIR aggregate targets inside `compiler_hir`. |
| **MIR, Borrow Checker & `@extern` Alias** | `src/compiler/50.mir/_MirLowering/{module_lowering,provider_metadata}.spl`, `src/compiler/55.borrow/borrow_check/mod.spl`, `array_move/text_accum_release_v1.spl` | `compiler_mir` | Fix `TODO 1142` short-borrow escape and `TODO 1138` prescan/surface alias link names directly in existing owners. |
| **Codegen, Link Closure & SFFI Audit** | `src/compiler/70.backend/backend/{sdn,native_all_support,llvm_native_link_runtime_owner}.spl`, `src/compiler/90.tools/sffi_audit/` | `compiler_codegen` | Drive single resolved `sffi_hir_call_rows` (`TODO 895`), drop unnecessary `-lsqlite3` (`#15974`), resolve Stage-4 symbol closure. |
| **Driver, Worker Pricing, CAS & Loader** | `src/compiler/80.driver/{driver_public_compile_backends,cache/cas/verified_cas_store}.spl`, `src/app/cli/{file_worker_pool_refusal,shard_mem_clamp}.spl`, `src/compiler/99.loader/hot_swap_pin.spl` | `compiler_driver` / `app-cli` | Fix `TODO 881` worker RSS pricing (12 GiB measured vs 30 GiB estimate), `TODO 437` warm SCV latency, and `TODO 990` ABI migration. |
| **Stdlib Platform & Runtime UTF-8** | `src/lib/nogc_sync_mut/platform.spl`, `platform/__init__.spl`, `src/runtime/runtime_native.c` (`rt_string_char_code_at` + Rust twin) | `simple_nogc_sync_mut` + Runtime C/Rust | Consolidate `platform.spl` / `platform/__init__.spl` ambiguity; add thread-local UTF-8 cursor resume cache to C + Rust `rt_string_char_code_at`. |
| **Check Scripts, Test Runner & Specs** | `scripts/check/lib/require-self-hosted.shs`, `scripts/check/*.shs`, `src/app/test_runner_new/` | Tooling / `app-test` | Harden remaining fail-open scripts (`TODO 324`), qualify `TODO 510` tiny-spec RSS, repair nonexistent-path specs, and restore `TODO 976..979`. |
| **Tracker & Sharded Closure Gates** | `scripts/check/{bug-claim,bug-db-shard,check-bug-close-evidence,reseal-sdn-crc32}.shs`, `doc/08_tracking/{todo/todo_db.sdn,bug/db/*.sdn}` | Tracking Infra | Require two distinct existing `*_spec.spl` paths in `close_evidence` + `.csm` / CRC32 seals on every closed/updated row. |

---

## 2. Twelve Carbon Architectural Findings & Mandatory Corrections (`P4L-C1`–`P4L-C12`)

| ID | Severity | Audit Finding / Live Risk | Mandatory Carbon Correction |
|---|---|---|---|
| **P4L-C1** | **P0** | Tracker `bug/db/*.sdn` `open` rows desync from companion `.md` status (`2` rows already `Closed/SUPERSEDED` or `STALE`, `6` rows explicitly `BLOCKED`, plus stale `bug-claim.shs list-active` holds). | Run `bug-claim.shs reap` + DB-vs-MD status audit before claiming any ID (`REQ-P4L-002`); never claim rows held by live sessions or blocked on missing external targets. |
| **P4L-C2** | **P0** | `8` Plan 4 rows touch `src/compiler_rust/**`; rebuilding the Rust seed mid-campaign invalidates every Stage-2/3/4 producer fingerprint and object cache. | Group all Phase-1 Rust seed fixes (`seed_*_2026-12-10`, `TODO 1121`, `TODO 1134`, `TODO 1141`, `jit_error_paths_followups_2026-12-03`) into one upfront Phase-1 batch before Stage-2 admission (`REQ-P4L-004`). |
| **P4L-C3** | **P0** | Stage-2/3/4 builds in `< 31 GiB` cgroups fail with `exit=143` (kernel memcg OOM -> systemd `SIGTERM`), while `TODO 881`'s 30 GiB HIR worker estimate starves a 31 GiB tree to 1 serial worker (~17 h vs 4 h cap). | Mandate `MemoryMax=64G` for Stage-2/3/4 scopes (`NFR-P4L-001`) and price Stage-2 per-file/HIR workers from measured `12 GiB` RSS (`TODO 881`), admitting `2` parallel workers safely. |
| **P4L-C4** | **P0** | `TODO 1142` blocks Stage-5 `simple_build_runner` release build because `record_call_result_loans` (`borrow_check/mod.spl:702`) taints `Result<[u8], text>` returned from `_cas_buffered_read_slice_v1` with `&fview`'s short borrow despite a deep byte copy. | Teach `borrow_check/mod.spl` / `verified_cas_store.spl` to respect non-retaining `short_call_contracts` / fresh copied `[u8]` results without weakening genuine short-borrow escape detection. |
| **P4L-C5** | **P0** | Protected bootstrap scripts (`phase3.shs`, `phase4.shs`, `phase5.shs`, `build-phase3-phase4.*`) fail CI (`check-protected-bootstrap-user-permission.shs` + `fast-verify-bootstrap-scripts.shs`) if modified without `allow-protected-bootstrap-change`. | Keep protected bootstrap scripts untouched (`0` edits unless user explicitly authorizes) and run `fast-verify-bootstrap-scripts.shs` once per wave. |
| **P4L-C6** | **P1** | `todo_db.sdn` row `804` and `.claude/rules/bootstrap.md` claim `phase7.shs` always exits `75` (`SKIP`), whereas live `scripts/bootstrap/phase7.shs` already drives `SIMPLE_LINKER=internal` relinks of `simple`, `simple-debug`, Stage-5 tools, and `bootstrap_hello_world.spl`. | Re-scope `TODO 804` to running `phase7.shs` against an admitted Phase-4 `simple` binary and fixing any remaining internal-linker defects exposed by that run. |
| **P4L-C7** | **P1** | `25` Plan 4 rows carry `TBD` as their referenced phase, preventing deterministic stage-gated batching. | Assign concrete minimum phases (`P1..P7` or `Cross-Host/Blocked`) to all `25` `TBD` rows in the Detail Design master register (`REQ-P4L-010`). |
| **P4L-C8** | **P1** | Flipping staged ADR-005 syntax/UTF-8 switches (`char_literal_lexer_switch_staged_2026-11-03`, `text_len_codepoint_switch_2026-11-03`) or `undeclared_imported_symbols_census` before Stage-3 self-build passes breaks frozen Stage-2 compilation. | Keep staged switches behind their opt-in gates until Stage-3 self-host and census burn-down reach `0` regressions; fix `parser_parity_if_expression_else_indent_2026-11-15` in pure-Simple parser first. |
| **P4L-C9** | **P1** | Stage-4 full-CLI link closure (`579` unresolved runtime symbols / undefined peer symbols) intersects open PR `#15974` (`-lsqlite3`), `sffi_hir_call_rows` (`TODO 895`), and `v2-pure-simple` ABI cutover (`PR #15985`). | Reconcile Stage-4 symbol manifests against `v2-pure-simple` provenance (`runtime_std_package_membership_v1.spl` + `TODO 895`) and PR `#15974` before re-running full Phase-4b linking. |
| **P4L-C10** | **P1** | Editing any `pub` symbol in `src/lib/*` or `src/compiler/*` without bumping `carbon_lib_packs.sdn`, or adding `== nil` on `Option`s / unannotated primitive params / `std.platform` duplicate modules, fails Carbon and idiom ratchets. | Bump owning packs (`compiler_front`, `compiler_mir`, `compiler_driver`, `simple_nogc_sync_mut`) per wave; collapse `platform.spl` / `platform/__init__.spl` ambiguity; run all ratchet scripts before push. |
| **P4L-C11** | **P1** | `TODO 324` (`~29` fail-open check scripts using `bin/simple` without `require-self-hosted.shs`) and `specs_assert_against_nonexistent_product_paths_2026-08-10` mask regressions with false greens. | Harden remaining self-hosted check scripts with `require-self-hosted.shs` + `scripts/lib/host.shs` (zero raw `uname`), and repair nonexistent product-path assertions in specs. |
| **P4L-C12** | **P1** | `check-bug-close-evidence.shs` rejects any bug transitioned to `fixed`/`closed` without two distinct existing `*_spec.spl` files in `close_evidence`, and hardware/cross-OS rows cannot be falsely closed on Linux-only runs. | Supply distinct `reproducer` + `prevention` `*_spec.spl` files + mirrored `doc/06_spec/` `.md` manuals for every closed bug; delegate hardware/non-Linux tails to platform owners with explicit dispositions. |

---

## 3. Unified Carbon Wave Execution Blueprint (`P4L-W0`–`P4L-W7`)

| Wave | Scope & Target Owners | Min Stage | Planned `carbon_lib_packs.sdn` Bump | Primary Exit Gate |
|---|---|---|---|---|
| **P4L-W0 (Plan & Governance Sync)** | 10 Plan 4 Carbon docs, 3 additive ledger addenda, `plan4_common_bootstrap_linux_governance_spec.spl` + manual | Docs / Governance | None (`0` code edits) | `76/76` IDs mapped, `broken_links == 0`, `doc/06_spec *_spec.spl == 0`, `build-carbon-libs --check-versions` PASS, PR merged. |
| **P4L-W1 (Phase-1 Seed Crossover)** | `src/compiler_rust/compiler/src/hir/lower/**` (4 `seed_*_2026-12-10` bugs, `TODO 1134`, `TODO 1141`, `jit_error_paths_followups_2026-12-03`, `TODO 1121`) | Phase 1 (Rust seed) | None (`src/compiler_rust` only) | `cargo test -p simple-compiler --lib` + bootstrap seed SPipe `reproducer`/`prevention` specs PASS, shards closed, PR merged. |
| **P4L-W2 (Pure-Simple Borrow, Parser & `@extern`)** | `borrow_check/mod.spl` + `verified_cas_store.spl` (`TODO 1142`), `parser_stmts.spl` (`parser_parity_if_expression_else_indent_2026-11-15`), `module_lowering.spl` + `provider_metadata.spl` (`TODO 1138`) | Phase 2 / Stage-2 | `compiler_front`, `compiler_mir`, `compiler_driver` (if `pub` edited) | Stage-2 `simple` SPipe unit/integration specs PASS, `check-bug-close-evidence.shs` PASS, `16/16` Carbon packs valid, PR merged. |
| **P4L-W3 (Stage-2 Admission, Worker Pricing & `std.platform`)** | `shard_mem_clamp.spl` / `file_worker_pool_refusal.spl` (`TODO 881`), Stage-2 HIR aggregate probe (`TODO 1129`), `platform.spl` / `platform/__init__.spl` unification | Phase 2 (Linux `x86_64`) | `simple_nogc_sync_mut`, `compiler_codegen` / `compiler_driver` | Stage-2 Hello + worker pricing specs PASS, `check-module-file-dir-ambiguity.shs` PASS, `platform_*` shard closed, PR merged. |
| **P4L-W4 (Check Hardening & Tracker Reconciliation)** | `scripts/check/*.shs` (`TODO 324`), `bootstrap_diagnostic_multifile_check_startup_blocker_2026-08-02` & `docker_cross_language_profile_native_link_2026-06-08` closure, `specs_assert_against_nonexistent_product_paths_2026-08-10` | Tooling / Phase 2+ | None | Seed refusal (`exit 2`) verified on hardened scripts, `check-shs-host-constructs.shs` PASS, `check-bug-close-evidence.shs` PASS, PR merged. |
| **P4L-W5 (Runtime UTF-8 Cursor & Closure Settlement)** | `src/runtime/runtime_native.c` + Rust `rt_string_char_code_at` (`string_char_code_at_o_index_fallback_on_non_ascii_text_2026-08-28`), Plan 4 execution ledger settlement | Phase 1 / C+Rust Runtime | None | `check-c-runtime-compiles-push.shs` + `cargo test -p simple-runtime` + linear vs random-seek SPipe specs PASS, shard closed, PR merged. |
| **P4L-W6 (Stage-3 / Stage-4 / Stage-5 Full Bootstrap Cohort)** | Stage-3 HIR/MIR/RSS/SEGV (`TODO 437/439/440/923`), Stage-4 symbol closure (`579` runtime/peer symbols, `TODO 895/976..979`), Stage-5 RSS (`TODO 510`) | Phase 3 -> 5 (`MemoryMax=64G`) | Per modified pack | `phase2`..`phase5` receipts published to Plans 2 & 3; `G-P4A-DYN-SPY-SANITY` & Stage-5 tools PASS. |
| **P4L-W7 (Optional P6/P7 & Cross-Host Tails)** | `phase6.shs` Cranelift, `phase7.shs` (`TODO 804`), platform-owner delegation (`Vulkan/RenderDoc`, `RV64`, `SimpleOS`, `Windows SCV/Job`) | Phase 6 / 7 / Cross-Host | None | `phase7.shs` internal-linker smoke PASS or explicit platform-owner receipts linked. |

---

## 4. Risk Register & Carbon DOD Gates

| Risk | Likelihood | Impact | Mitigation |
|---|---|---|---|
| Rebuilding Rust seed or editing `/home/yoon/dev/simple` breaks another active session | High | High | All Plan 4 work executes strictly inside `/home/yoon/dev/simple-plan4-bootstrap-20261211`; `/home/yoon/dev/simple` stays read-only. |
| Root filesystem (`/dev/sda2`, `6.8G` free) fills up during Rust/Stage-2 builds | High | High | Point all `CARGO_TARGET_DIR` and build/test caches to `/tmp/plan4-goal/` (`21G` tmpfs) and clean intermediates after each PR merges. |
| Closing a bug shard without two distinct `*_spec.spl` paths fails `check-bug-close-evidence.shs` | Medium | High | Always create/cite two distinct `*_spec.spl` files (`reproducer=` + `prevention=`) and run `check-bug-close-evidence.shs origin/release/1.0.0..HEAD` prior to push. |
| Stale notes on `phase7.shs` (`TODO 804`) or desynced `.md` rows cause wasted Phase-7 work | Medium | Medium | Verified live `phase7.shs` (`SIMPLE_LINKER=internal`) and audited every DB-vs-MD desync in `P4L-W0`. |

---

## 5. Waves 1–5 Execution & Closure Receipt Ledger (2026-12-11)

Executed against `release/1.0.0` (baseline `7dfdc5d890bcc08165a690383caa75f53a71683d`) inside isolated worktree `/home/yoon/dev/simple-plan4-bootstrap-20261211`:

- **PRs Landed on `release/1.0.0`:** `#15990` (Wave 1 governance, `6097b4d9567`), `#15997` (Wave 2 parser/`TODO 1142`/`TODO 1138(a)`, `be9bb9cd3cb`), `#15999` (Wave 4 `std.platform` unification/`TODO 881`/`TODO 1129`/`TODO 324`, `a9d25f5793c`), `#16003` (Wave 3 4 P2 `seed_*_2026-12-10` HIR bugs, `ecc4426c53a`), plus Wave 5 PR (UTF-8 cursor closure & ledger settlement).
- **Closed Records (`8` total — `1` TODO + `7` Bugs, each with distinct `*_spec.spl` + `doc/06_spec/` manuals):**
  - `TODO 1142` (`closed` in `todo_db.sdn`), `parser_parity_if_expression_else_indent_2026-11-15` (`fixed`), `platform_module_shadowing_and_unknown_import_segv_2026-09-01` (`fixed`), `seed_array_literal_lambda_into_typed_fn_local_false_e1003_2026-12-10` (`fixed`), `seed_bound_closure_direct_call_not_checked_2026-12-10` (`fixed`), `seed_closure_alias_escapes_fn_signature_binding_2026-12-10` (`fixed`), `seed_named_fn_array_literal_result_false_e1003_2026-12-10` (`fixed`), `string_char_code_at_o_index_fallback_on_non_ascii_text_2026-08-28` (`fixed`).
- **Source-Advanced Open Records (`5` rows, truthfully kept `open` for full downstream gates):**
  - `TODO 1138` (`(a)` HIR/surface `extern_link_name` landed; `(c)` awaits Stage-3 rebuild).
  - `TODO 881` (Linux `SIMPLE_FILE_WORKERS=1` HIR pricing `13107200` KiB landed; full timed matrix awaits admitted Stage-2/3 run).
  - `TODO 1129` (`sdn.spl`, `primary_attach_v1.spl`, `driver_public_compile_backends.spl` parse clean; full Stage-2 HIR/MIR closure matrix awaits admitted Stage-2 run).
  - `TODO 324` (`check-aot-smoke.shs`, `check-app-root-dynload-startup.shs`, `check-binary-sspec-evidence.shs` wired to `require-self-hosted.shs`; remaining CI/hardware opt-outs open).
  - `specs_assert_against_nonexistent_product_paths_2026-08-10` (6-control selftest + `19/20` Plan 4 specs clean, `1` intentional deletion tripwire; full-corpus backlog open).
- **Retained Open Dispositions (`63` remaining rows, zero dropped or double-assigned):**
  - **`runtime-held` (Stage-2/3/4/5/7 producer gates, `57` rows):** `TODO 1121/1134/1141/171/330/437/439/440/510/804/895/923/957/973/975/976/977/978/979/988/990`, `jit_error_paths_followups_2026-12-03`, `char_literal_lexer_switch_staged_2026-11-03`, `text_len_codepoint_switch_2026-11-03`, `undeclared_imported_symbols_census`, `interp_private_names_selfhost_check_2026-11-09`, `retained_manual_system_link_old_seed_abi_2026_10_25`, `bootstrap_diagnostic_multifile_check_startup_blocker_2026-08-02`, `bootstrap_stage3_surface_driver_segfault_2026-08-12`, `bootstrap_stage4_segfault_and_native_all_60s_file_timeout_2026-08-17`, `cross_module_public_symbol_collisions_2026-08-16`, `deployed_simple_runtime_missing_blocks_mcdc_rt_hal_2026-08-25`, `effect_glass_screenshot_specs_exceed_solo_timeout_2026-08-19`, `formal_verification_2_0_execution_linkage_and_test_runtime`, `ora_batch_aa_pre_existing_red_specs_2026-08-26`, `readonly_struct_receiver_copy_registry_exhaustion_2026-08-12`, `resolve_methods_never_runs_on_real_compile_path_2026-09-01`, `robust_lint_lane_scan_latency_2026-08-21`, `simple_frontend_profile_runtime_unavailable_2026-09-03`, `stage2_per_module_codegen_scales_with_closure_2026-11-02`, `stage3_*` (`8` rows), `stage4_*` (`4` rows), `tiny_ui_web_wm_integration_blockers_2026-08-14`, `vhdl_manifest_selfhosted_test_runtime_misrouted_2026-08-12`, `web_draw_ir_8k_frame_switch_native_build_timeout_2026-08-11`. Retained `open` pending admitted 64 GiB full bootstrap producer run.
  - **`cross-host` / unavailable hardware (`6` rows):** `gui_web_2d_vulkan_renderdoc_blockers_2026-06-23` (Vulkan/RenderDoc GPU), `stage2_binary_vulkan_backend_init_segfault_2026-08-09` (Vulkan GPU), `layout_gpu_semantic_device_boundary_2026-07-31` (GPU device boundary), `windows_scv_inventory_cold_init_memory_2026-11-07` (Windows host), `docker_cross_language_profile_native_link_2026-06-08` (Docker daemon unavailable in container), `simpleos_native_performance_campaign_runtime_admission_blocked_2026-08-20` & `simpleos_stage3_native_ast_mode_cache_segfault_2026-08-20` & `starfive_dtb_policy_rv64_object_link_2026-08-20` (SimpleOS/RV64 targets — `6` non-Linux hardware/OS/daemon lanes plus the 2 SimpleOS rows included in the `63` retained rows). Retained `open` for platform owners per Closure Contract.
