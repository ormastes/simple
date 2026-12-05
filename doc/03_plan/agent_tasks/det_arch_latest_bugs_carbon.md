<!-- codex-design -->
# Agent Tasks: Deterministic Architecture Follow-Up Bug Preventions & Carbon DOD Pass

**Status:** Complete / All Wave 1 & Wave 2 Lanes Verified and Merged (2026-11-30)  
**Base Branch:** `release/1.0.0` (starting from `91c80c00ee9`)  
**Owner Scope:** Follow-up `2026-11-30` Bug-DB prevention clusters (Clusters A–E) + Carbon DOD single-pass optimization + Parallel Carbon Lanes C1–C3 + independent review & Wave 2 SPipe integration.

---

## 1. Parallel Carbon Lanes Coordination & Exclusive Ownership

- **Isolated worktrees:** Every lane operated in its own `/tmp/simple-det-carbon-*` worktree branched from `origin/release/1.0.0` and landed via PR targeting `--base release/1.0.0`. `/home/yoon/dev/simple` was never modified.
- **Independent review:** Coordinator performed independent `gh pr diff <N> --name-only`, guard checks, and `gh pr review` before `--admin` merging each PR in order.
- **Appendix A immutability:** `spec/tla/BuildRunner.tla` (`cca6ed2444a6bf780912c0dad69f3eab2698ae1a6067911be7b9cf329c006a6d`) and `spec/tla/BuildRunner.cfg` (`5b0ed036534344af693f748ad64a4c3e2cc3c9a20e54bfb3f4cce431dc79b776`) remained byte-identical.

| Wave | Lane | Merged PR | Exclusive Owned Files | Verified Checks |
|---|---|---|---|---|
| Wave 1 | **C1** (`DOD Rules & DET011-012`) | [#13018](https://github.com/ormastes/simple/pull/13018) | `src/compiler/35.semantics/lint/deterministic_ai_rules.spl`, `src/compiler/90.tools/lint/_LintMain/rule_cost_tier.spl`, `src/compiler/90.tools/lint/_LintMain/lint_checks.spl`, `test/01_unit/compiler/lint/deterministic_ai_rules_spec.spl` | `deterministic_ai_rules_spec` 3/3, `lint_preexec_cost_admission_spec` 8/8, `NormalBuild` 0 DET invocations |
| Wave 1 | **C2** (`TLA+, Cache Equivalence & Budget`) | [#13015](https://github.com/ormastes/simple/pull/13015) | `spec/tla/BuildRunnerProd.{tla,cfg}`, `spec/tla/FileLockProtocol.{tla,cfg}`, `src/lib/common/verification/cache_equivalence.spl`, `src/compiler/00.common/verification_cost.spl`, `test/01_unit/lib/common/verification/cache_equivalence_spec.spl`, `test/01_unit/compiler/assurance/verification_cost_spec.spl` | `cache_equivalence_spec` 4/4, `verification_cost_spec` 3/3 |
| Wave 1 | **C3** (`Preflight Inventory & MDSOC Ratchet`) | [#13016](https://github.com/ormastes/simple/pull/13016) | `src/compiler/00.common/extension_sdk/target_preflight.spl`, `src/compiler/85.mdsoc/strict_coverage.spl`, `test/01_unit/compiler/extension_sdk/target_preflight_spec.spl`, `test/01_unit/compiler/mdsoc/strict_coverage_spec.spl` | `target_preflight_spec` 5/5, `strict_coverage_spec` 5/5, `primitive-api` gate PASS |
| Wave 2 | **W2** (`SPipe Integration & Carbon Review`) | Wave 2 PR | `src/compiler/35.semantics/lint/deterministic_ai_rules.spl` (self-pattern exemption), `test/03_system/app/verify/feature/deterministic_architecture_spec.spl`, `doc/06_spec/03_system/app/verify/feature/deterministic_architecture_spec.md`, `doc/03_plan/agent_tasks/det_arch_latest_bugs_carbon.md` | `lint --analytic` 8-file 0 errors, `deterministic_ai_rules_spec` 3/3, `deterministic_architecture_spec` 4/4, `direct-env-runtime-guard` PASS |

---

## 2. `2026-11-30` Bug Records Mapped to Enforced Preventions

| Cluster | `2026-11-30` Bug Records Covered | Prevention Enforced (Tier) |
|---|---|---|
| **A. Worker-Death Ledger, Daemon Recovery & Session Durability** | `mir_shard_ledger_seals_finished_claims_as_crash_on_worker_death_2026-11-30.md`, `mir_shard_worker_death_seals_finished_claims_crash_2026-11-30.md`, `wm_daemon_posix_stopped_recovery_2026-11-30.md`, `caret_linux_podman_launch_no_session_record_2026-11-30.md` | `BuildRunnerProd.tla` `WorkerCrash` + `MonotonicBatchPass`; `FileLockProtocol.tla` `procState`/`StopProc`/`DieProc`/`ReclaimDeadLock` + `ReclaimGuardSafety`; `DET011` (`det_unchecked_daemon_kill_or_session_drop`, Medium). |
| **B. Cache Self-Eviction & Clean-vs-Cached Equivalence** | `native_build_relaunch_reuses_no_frontend_or_hir_cache_2026-11-30.md`, `spab_frontend_cache_hit_empty_custom_primitive_symbol_ids_hir_panic_2026-11-30.md`, `windows_cached_write_at_delete_path_identity_2026-11-30.md`, `phase4_snapshot_source_read_diagnostics_2026-11-30.md` | `BuildRunnerProd.tla` `NoEvictActiveSessionEntries`; `cache_equivalence.spl` (`canonicalize_cache_path_key`, `check_frontend_cache_equivalence` `E-CACHE-002`, `evaluate_cache_eviction_guard` `E-CACHE-003`). |
| **C. Fail-Open Capacity Probes & Memory-Cap Drift** | `disk_headroom_extern_zero_under_test_runner_reserve_fails_open_2026-11-30.md`, `p4_single_mir_worker_over_60gb_2026-11-30.md`, `no_direct_rt_frozen_baseline_exceeded_2026-11-30.md` | `DET008` fail-open headroom probe check (Medium); `target_preflight.spl` `preflight_capacity_probe_fail_closed` (`E-CAP-001`, V4); `verification_cost.spl` `calibrate_worker_memory_budget` (`E-MEM-001`); `strict_coverage.spl` `check_baseline_ratchet` (`ARCH-RATCHET-001`, `ARCH-04`). |
| **D. Preclosed Inventory, Unbraced Re-Exports & Bare Global Assigns** | `phase3_preclosed_provider_loader_source_inventory_2026-11-30.md`, `p3a_rti_004_nominal_type_through_unbraced_pub_use_reexport_2026-11-30.md` (P1), `interpreter_bare_module_const_assign_resolves_foreign_const_2026-11-30.md` | `target_preflight.spl` `preflight_preclosed_source_inventory` (`E-INV-001`, V0); `DET012` (`det_bare_global_or_unbraced_reexport`, Medium). |
| **E. Option/Sentinel Coercion, Alias Bypass & Unbounded Paint Loops** | `bug_native_optional_presence_array_element_2026-11-30.md`, `phase4_native_optional_i64_json_three_collision_2026-11-30.md`, `generic_need_any_alias_bypasses_text_check_2026-11-30.md`, `db/web_render_draw_ir_full_document_visibility_4x_slowdown_2026-11-30.sdn` (P2) | `DET009` `.push(x.?)` + compiler `== "any"` raw check (Medium); `DET005` unguarded `full_document`/`doc_bottom_y` renderer scan check (High). |

---

## 3. Carbon DOD & Normal-Build Performance Verification

- **Single-pass batching (`DetSourceIndex` + `run_deterministic_ai_rules_batch`):** Splits and trims source once across all admitted `DET*` rules per file, short-circuiting with zero string splits when `rule_names.is_empty()` or `_is_det_rule_definition_file(path)`.
- **Measured 8-file corpus (`verification_cost`, `target_preflight`, `session_catalog`, `deterministic_ai_rules`, `strict_coverage`, `cache_equivalence`, `runtime_invariants`, `stile_domain`) using `bin/simple` on `aarch64` Linux:**
  - `simple lint --fast`: `[16655.4, 21625.5, 16490.5]` ms — **median 16,655.4 ms**, exit `0` across all 3 runs (`NormalBuild` skips all 12 `DET001`–`DET012` rules).
  - `simple lint --quick`: `[17583.7, 16663.4, 17080.2]` ms — **median 17,080.2 ms**, exit `0` across all 3 runs.
  - `simple lint --analytic`: verified after self-exclusion fix with **exit `0` (`lint completeness: pass`, `0 error(s)`)**.
