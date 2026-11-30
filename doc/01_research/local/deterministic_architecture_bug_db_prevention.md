# Bug Database Prevention Research — Deterministic Architecture for AI Development

**Date:** 2026-11-30
**Branch Audited:** `release/1.0.0` (worktree at `001c8b8035c`)
**Reference Architecture:** [deterministic_architecture_for_ai_development.md](../../04_architecture/infra/deterministic_architecture_for_ai_development.md)

## 1. Audited Bug Database Scope & Totals

Audited the canonical deduplicated union of `doc/08_tracking/bug/bug_db.sdn` (2,928 rows) and `doc/08_tracking/bug/db/*.sdn` (1,005 shard files; 787 overlapping with 454 newer `updated_at`, 218 shard-only), yielding **3,146 unique bugs**:

| Severity | Total | Active Open (`open`/`fixing`/`blocked`) | Fix Pending Verify | Closed / Fixed / Verified | Deferred |
|---|---:|---:|---:|---:|---:|
| P0 | 42 | 0 | 10 | 32 | 0 |
| P1 | 732 | 2 | 178 | 551 | 1 |
| P2 | 1,177 | 51 | 334 | 792 | 0 |
| Important | 2 | 1 | 0 | 1 | 0 |
| P3 | 1,193 | 183 | 122 | 888 | 0 |
| **Total** | **3,146** | **237** | **644** | **2,264** | **1** |

Notice that **644 bugs (20.5%)** sit in `fix-implemented-verification-pending` / `verification-pending`, highlighting the admission and verification bottleneck addressed by scoped verification receipts and trusted CI/admission gates.

---

## 2. Preventable P0 / P1 / P2 Root-Cause Classes (783 / 1,953 = 40.1%, including 39 / 42 P0 = 92.9%)

| # | Root-Cause Class | Count (P0/P1/P2) | Concrete Bug IDs | Architecture Prevention & Non-Slowing Enforcement Tier |
|---|---|---:|---|---|
| 1 | **Stale Cache / Epoch / Lock / Scheduler / Concurrency Race** | **42** (9/15/18) | `hir_shard_claim_failure_blocks_ledger_2026_10_27`, `daemon_sdk_lock_check_then_write_not_exclusive_2026-11-02`, `database_filelock_stale_break_steals_live_lock_2026-11-02`, `seed_rt_file_lock_steals_live_lock_and_timeout_zero_fails_2026-11-04`, `test_daemon_ensure_daemon_deletes_live_lock_and_shared_tmp_claim_2026-11-02`, `provider_loader_path_digest_toctou_2026-08-16`, `native_method_call_hir_lowering_invalid_array_handle_2026-11-07`, `wal_disk_replay_blank_row` | **Applied:** TLA+/TLC models (`specs/tla/BuildRunner.tla`, `BuildRunnerProd.tla`, `ProviderLoader.tla`, `FileLockProtocol.tla`), `ActivationEpochFenceV1` (`Loader.NoUnloadInUse`), `DET003` (check-then-write lock race) & `DET004` (unguarded `g_*` globals / sleep-sync). **Tier:** `simple verify` (C3/C4) + `simple lint`/`--analytic` (Medium). Zero normal-build overhead. |
| 2 | **Invalid Receipt / Untrusted CI / Fail-Open Gate / Provenance Gap** | **85** (7/33/45) | `bootstrap_capsule_permission_scan_failure_admitted_2026-09-21`, `capsule_immutability_check_fail_open_gnu_find_perm_2026-08-30`, `bootstrap_preflight_pass_not_retained_or_resume_bound_2026-09-21`, `BUG-STAGE3-RESUME-SOURCE-POLICY-20261011`, `sffi_admitted_receipt_open_handle_binding_gap_2026-08-24`, `guard_wiring_optout_false_exemptions_2026-08-06` | **Applied:** `scripts/check/run-trusted-base-gate.shs` + `.github/workflows/required-gates.yml` closing BASE-policy vs HEAD-checker trust gap; `ScopedVerificationReceiptV1` + `TrustedAdmissionPolicyV1`; `DET008` (fail-open / non-portable GNU `find -perm /`). **Tier:** CI Admission (`V4`) + `simple lint` (Medium). |
| 3 | **Silent Fallback / False Success / Placeholder / Stub / Vacuous Test** | **50** (2/17/31) | `spec_it_block_last_expect_wins_masks_earlier_failure_2026-07-03`, `seed_setter_forwarding_silent_noop_2026_10_26`, `specs_assert_against_nonexistent_product_paths_2026-08-10` (835 specs), `gpu_compute_offload_not_wired_to_sffi_launch_2026-07-06`, `cuda_runtime_not_cuda_stubs_no_dlopen_2026-11-26` | **Applied:** `DET001` (`High` — SSpec vacuity / `pass_todo` / `expect(true).to_equal(true)` / empty `it` / missing-path vacuity), `DET002` (`Medium` — silent stub/env-faked GPU provenance). **Tier:** `simple lint` / `--diagnostic` / `--analytic` (`NormalBuild` skips!). |
| 4 | **MDSOC Layer / Architecture Boundary / Visibility / Import-Alias Collision** | **23** (2/5/16) | `bootstrap_main_closure_pulls_src_os_hir_failures_2026_10_20`, `direct_arch_imports_outside_arch_2026-08-11`, `seed_import_alias_resolves_to_colliding_global_fn_2026-11-27`, `test_mode_bare_name_resolves_wrong_ecdsa_p256_verify_2026-11-30` | **Applied:** `src/compiler/85.mdsoc/strict_coverage.spl` (`CoverageStatus`, `ARCH-BE-001/002`, `ARCH-OS-001`, `ARCH-HAL-001`, `EadrRecord`, `ARCH-01..04`); `src/compiler/15.blocks/blocks/session_catalog.spl` (import-scoped alias collision rejection); `DET006` (`Medium`). **Tier:** `simple arch check --affected` / `simple lint` (Medium). |
| 5 | **Duplicate Live Implementation / Orphaned Split File / Unwired Subsystem** | **14** (1/2/11) | `stage2_split_impl_modules_missing_from_entry_closure_2026-08-22`, `compositor_backend_duplicate_trait_owner_2026-11-07`, `2026-08-01_interpreter_eval_text_method_duplicate_live_subset.md`, `vulkan_damage_plan_present_api_absent_orphaned_specs_2026-11-28` | **Applied:** `DET007` (`Medium` — duplicate symbol/trait definitions and cross-module private `_` imports). **Tier:** `simple lint` / `--diagnostic` / `--analytic`. |
| 6 | **Missing / Unwired Exports & Cross-Module ABI / Layout Drift** | **52** (7/23/22) | `arm64_framebuffer_color_struct_return_abi_2026-08-21`, `stage2_struct_field_offset_model_mismatch_oob_read_2026-08-30`, `smf_writer_kernel_trailer_layout_skew`, `hosted_bundle_legacy_cli_args_wins_weak_tie_2026-11-07` | **Applied:** `src/compiler/00.common/extension_sdk/target_preflight.spl` (`preflight_abi_layout`, `ProviderManifestV1`). **Tier:** `V2` preflight (`<=3%` budget, domain-gated). |
| 7 | **Unvalidated Extern / SFFI / Platform & Target Call** | **138** (5/48/85) | `macos_seed_unbuildable_metal_module_ungated_2026-08-30`, `jit_caret_392_unregistered_externs_hybrid_splice_2026-11-13`, `stage2_binary_vulkan_backend_init_segfault_2026-08-09` | **Applied:** `preflight_extern_symbols` in `target_preflight.spl` + `DET006` (`Medium`). **Tier:** `V0`/`V2` preflight + `simple lint`. |
| 8 | **Missing Required Lowering / Capability Mismatch** | **54** (2/17/35) | `stage3_hir_contract_model_partial_integration_2026-08-14`, `mir_lowering_codegen_error_first_call_zero_core_dump_2026-08-06`, `native_build_mir_entry_sigsegv_cuda_backend_closure_2026-10-10` | **Applied:** `GeneratedLoweringTable` + `preflight_v2_target_requirements` (`E-DOM-021`, `BE-01..03`) in `src/compiler/00.common/extension_sdk/`. **Tier:** `V2` preflight before codegen. |
| 9 | **Quadratic / Full-State Scan / Unbounded Memory & Process-Storm** | **37** (1/17/19) | `hir_shard_worker_alloc_failure_2026_10_27`, `rt_text_slice_cp_index_quadratic_scv_prime_hang_2026-11-12`, `stage3_rt_criticality_validation_memory_spike_2026-10-19`, `stage3_bootstrap_closure_mir_lowering_retention_2026-10-20` | **Applied:** `src/lib/common/verification/runtime_invariants.spl` (full scans diagnostic-only, `INV-01`), `src/compiler/00.common/verification_cost.spl` (`AnalysisBudget`), `DET005` (`High` — loop slice/find & unguarded full scan). **Tier:** `--diagnostic` / `--analytic` / `simple verify`. |
| 10 | **Swallowed Error / Missing Guard / Memory Safety & OOB** | **33** (2/10/21) | `zerokind_is_a_corrupt_aggregate_2026-09-03`, `comment_only_block_swallows_next_statement_2026-10-04`, `bitbucket_5xx_error_drops_http_status_2026-10-31`, `option_struct_none_box_freed_by_transient_scope_2026_11_09` | **Applied:** `DET010` (`Medium` — ignored `Result`/error status & unchecked slice bounds), mandatory `INV-08` runtime policy. **Tier:** `simple lint` / `--diagnostic`. |
| 11 | **Type / Numeric / Option / Pattern / Cross-Backend Semantic Drift** | **255** (1/109/145) | `native_to_i64_compound_receiver_2026-10-31`, `stage2_try_unwrap_text_typed_as_i64_2026-11-02`, `case_none_on_scalar_subject_silent_2026-11-03`, `seed_stage2_optional_dot_question_collection_semantics_divergence_2026-11-22` | **Applied:** `DET009` (`Medium` — `case nil`/`None` on non-Optional scalar & byte-indexed char assumptions), `NumericMode` in `TransitionIR`, `reference_eval.spl` cross-route oracle. **Tier:** `simple lint` + `simple verify`. |

Also open: `Important` bug `ownership_flow_transfer_refinement_verification_2026-11-07`, directly addressed by `verify_dsl_bridge.spl` (`LEAN-01..04`).

---

## 3. Repeated P3 Bug Families (>= 2 Occurrences, 397 / 1,193 = 33.3%)

| Family | Count | Representative Bug IDs | Enforcement Applied | Tier (Normal Build Safe) |
|---|---:|---|---|---|
| **P3-1** Vacuous / Fake-Green Specs | 25 | `fake_gate_audit_2026-08-11`, `gate_oracle_soundness_census_2026-08-11` | `DET001` + `TRUST-01` | `simple lint` (`High`) / Admission |
| **P3-2** Unwired Check Scripts / Receipt Drift | 55 | `check_script_wiring_orphans_2026-08-01` (364/413 unwired), `verification_layer_orphans_and_dangling_refs_2026-08-02` | `run-trusted-base-gate.shs` + `strict_coverage.spl` (`ARCH-02`) + `DET008` | Admission (`V4`) + `simple lint` (`Medium`) |
| **P3-3** Unwired Lint Rules & Full-Tree Latency | 33 | `simple_lint_ast_rules_unwired_2026-07-19`, `robust_lint_lane_scan_latency_2026-08-21` | `rule_cost_tier.spl` + `verification_cost.spl` (`NormalBuild` = Low only) | `Diagnostic`/`Analytic`/`DefaultLint` |
| **P3-4** Private Import Visibility & Shadowing | 19 | `private_import_visibility_remainder_1312_pairs_2026-11-13`, `platform_module_shadowing_and_unknown_import_segv_2026-09-01` | `DET007` + `session_catalog.spl` + MDSOC ratchet | `simple lint` (`Medium`) + `V1` |
| **P3-5** Layer / Direct-Env / HAL / Shell Boundaries | 4 | `wm_lane_boundary_7_new_violations_2026-08-08`, `direct_abi_syscall_enforcement_coverage_2026-08-11` | `ARCH-HAL-001`, `ARCH-OS-001`, `DET006` | `simple arch check --affected` / `lint` (`Medium`) |
| **P3-6** Unwired Stubs & Silent Fallbacks | 38 | `unwired_extractions_audit_2026-08-11`, `unregistered_extern_silent_nil_2026-08-01` | `DET002` + `preflight_extern_symbols` | `simple lint` (`Medium`) + `V2` |
| **P3-7** Duplicate Implementations & Orphaned Files | 18 | `web_engine2d_two_backend_resolvers_disagree_2026-11-26`, `ipc_wire_canonical_recv_abi_never_landed_2026-09-06` | `DET007` + single `ProviderManifestV1` catalog | `simple lint` (`Medium`) |
| **P3-8** Global Hard-Keyword Pollution & Grammar Drift | 6 | `admit_is_a_hard_keyword_unusable_as_identifier_2026-08-21`, `feature_block_not_a_bdd_keyword_2026-08-04` | `SessionBlockCatalog` (`DomainRegion` seam, `FE-01..04`) | `V1` slim capture seam |
| **P3-9** SFFI / Extern / ABI Symbol Gaps | 86 | `native_jit_crypto_tls13_pbkdf2_no_extern_c_implementation`, `baremetal_bool_macros_disagree_with_codegen_tags_2026-09-01` | `target_preflight.spl` + `DET006` | `V0`/`V2` preflight + `lint` (`Medium`) |
| **P3-10** Determinism, TOCTOU & Non-Atomic Writes | 15 | `bootstrap_determinism_check_races_live_working_tree_2026-08-21`, `simpleos_installer_host_file_read_toctou_2026-08-20` | `FileLockProtocol.tla` + `DET003` + `CACHE-02` | `simple verify` (C3/C4) + `lint` (`Medium`) |
| **P3-11** Swallowed Errors & Unchecked Inputs | 30 | `stage3_worker_reaped_silently_in_hir_typecheck_2026-09-05`, `aes_gcm_encrypt_length_unchecked_and_rewound_hardening_2026-11-13` | `DET010` | `simple lint` (`Medium`) + `--diagnostic` |
| **P3-12** Value Semantics, Option & UTF-8 Encoding | 32 | `struct_param_mutation_semantics_2026-07-03`, `string_char_code_at_o_index_fallback_on_non_ascii_text_2026-08-28` | `DET009` + `DET005` | `simple lint` (`Medium`/`High`) |
| **P3-13** Perf Regressions & RSS/Quadratic Bloat | 13 | `native_build_interpreted_worker_rss_blowup_2026-08-18`, `wm_local_lane_clock_tick_full_repaint_2026-11-26` | `DET005` + `runtime_invariants.spl` + `AnalysisBudget` | `--diagnostic` / `--analytic` / `verify` |
| **P3-14** Cross-Engine Parity & Capability Gaps | 23 | `browser_has_no_vulkan_render_lane_2026-08-15`, `engine_specs_spec_runner_interpreter_divergence_2026-09-16` | `target_preflight.spl` (`BE-01..02`) + `reference_eval.spl` | `V2` preflight + `simple verify` |

---

## 4. Normal Build Performance Isolation Guarantee

Every deterministic AI rule (`DET001`–`DET010`) is registered in `src/compiler/90.tools/lint/_LintMain/rule_cost_tier.spl` strictly under `Medium` or `High` tiers (never `_low_cost_rules()`):
- **`NormalBuild` / `--profile=fast` / `lint --fast` (`--quick`)**: skips all `DET001`–`DET010`, skips `C2`/`C3`/`C4`, skips full runtime invariant scans (`INV-01`), and performs zero provider loads or per-node callbacks when no domain regions are imported (`FE-03`).
- **`--profile=diagnostic` / `--profile=analytic` / `--analytic` / `simple lint` (default) / `simple verify`**: automatically runs applicable affected `C2`/`C3` checks, `DET001`–`DET010`, strict MDSOC+ coverage, and formal TLA+/Lean/runtime obligations within `AnalysisBudget` limits.
