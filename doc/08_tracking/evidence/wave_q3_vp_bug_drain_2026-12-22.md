# Wave Q3 — `verification_pending` Bug Drain & False-Close Hole Audit (2026-12-22)

- **Lane:** Q3 (`wave-f-worker`)
- **Branch:** `work/rel100-carbon-wave-q3-vp-bug-drain-20261222`
- **Base commit (`Q_BASE`):** `6cf648788ca05b658d01734fd5a251a34648fc90`
- **Host:** `linux_aarch64` (NVIDIA GB10 GPU)
- **Frozen bootstrap seed:** `<wave-q-base-seed>` (`sha256: b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`)
- **Scope:** 4 strictly disjoint `verification_pending` bug shards whose existing criteria all read `pass` with `0 fail` receipts. No Cargo commands run. No `todo_db.sdn` edits.

## Summary Matrix

| Bug ID | Severity | Before `tracking close` | After `tracking close` | Disposition | New `.csm` Seal |
| --- | --- | --- | --- | --- | --- |
| `deployed_selfhost_env_set_miscompile_segv_2026-07-14` | P1 | `allowed_route_complete` (`rc=0`) | `verification_pending` (`rc=1`) | `verification_pending` (false-close hole plugged) | `xxh3_6014c82df4f952d4` |
| `test_only_functions_family_census_2026-08-04` | P3 | `allowed_common_global` (`rc=0`) | `verification_pending` (`rc=1`) | `verification_pending` (false-close hole plugged) | `xxh3_2707f70a11d29f97` |
| `nativeall_process_capture_tuple_provider_missing_2026_11_06` | P1 | `allowed_route_complete` (`rc=0`) | `verification_pending` (`rc=1`) | `verification_pending` (false-close hole plugged) | `xxh3_da888ed2d5447a4d` |
| `compatibility_aliases_retained_unreachable_targets_2026-07-19` | P3 | `allowed_route_complete` (`rc=0`) | `verification_pending` (`rc=1`) | `verification_pending` (false-close hole plugged) | `xxh3_9c2c1efa84e2a285` |

All 4 bugs had **false-close holes**: `src/app/tracking/main.spl close bug <id> --db <shard> --dry-run` returned `rc=0` (`allowed_*`) despite real unmet requirements documented in each bug record and investigation log. None of the 4 could be honestly closed at `Q_BASE`.

### Root Policy Observation (Out of Lane — Reported Only)

Two general gaps in `src/lib/common/database/tracking_policy_v2.spl` / `src/app/tracking/cli_verify_close.spl` allowed the false closes (not edited here; outside owned files):

1. `tracking_policy_evaluate_acceptance` does not consult `bug_blockers` rows, so open blockers do not refuse closure unless modeled as unmet `bug_acceptance` criteria with non-pass/missing receipts.
2. `_tpol_selectors_for_group` returns `[]` when no `bug_scope_selectors` row shares `group_id == route_ref`, and `_tpol_receipt_matches_group(r, [])` returns `(true, "")` (vacuous match).

## Live Verification Commands & Results at `Q_BASE`

| Command | Result | Details |
| --- | --- | --- |
| `sh scripts/check/check-env-runtime-abi.shs` | PASS (`rc=0`) | `env_runtime_abi_source=pass`, `env_runtime_abi_runtime=not_checked` |
| `<seed> test test/01_unit/compiler/backend/text_extern_abi_ptr_len_registry_spec.spl --mode=interpreter --no-session-daemon` | PASS (`rc=0`) | `Results: 5 total, 5 passed, 0 failed` (`16143ms`) |
| `<seed> test test/01_unit/compiler/backend/env_runtime_abi_lowering_spec.spl --mode=interpreter --no-session-daemon` | PASS (`rc=0`) | `Results: 1 total, 1 passed, 0 failed` (`7671ms`) |
| `<seed> test test/01_unit/compiler/hygiene/test_only_function_isolation_spec.spl --mode=interpreter --no-session-daemon` | PASS (`rc=0`) | `Results: 4 total, 4 passed, 0 failed` (`317ms`) |
| `<seed> test test/03_system/compiler/hygiene/test_only_function_isolation_acceptance_spec.spl --mode=interpreter --no-session-daemon` | PASS (`rc=0`) | `Results: 4 total, 4 passed, 0 failed` (`355ms`) |
| `<seed> test test/01_unit/compiler/driver/bootstrap_post_entry_lowering_source_spec.spl --mode=interpreter --no-session-daemon` | PASS (`rc=0`) | `Results: 3 total, 3 passed, 0 failed` (`315ms`) |
| `<seed> test test/01_unit/lib/nogc_sync_mut/process_capture_owned_result_spec.spl --mode=interpreter --no-session-daemon` | FAIL (`rc=1`) | `Results: 5 total, 3 passed, 2 failed` (`306ms`; 2 `only-compiled` examples hit `semantic: unknown extern function: rt_process_run_tuple`) |
| `sh scripts/check/check-process-tuple-owner-free.shs` | ERROR (`rc=2`) | `nothing was checked (test is macOS-only: malloc_zone_statistics)` |
| `<seed> test test/01_unit/compiler/linker/coff_macho_alias_subsection_gc_spec.spl --mode=interpreter --no-session-daemon` | PASS (`rc=0`) | `Results: 3 total, 3 passed, 0 failed` (`641ms`) |
| `<seed> test test/01_unit/compiler/linker/coff_macho_alias_subsection_prevention_spec.spl --mode=interpreter --no-session-daemon` | PASS (`rc=0`) | `Results: 2 total, 2 passed, 0 failed` (`294ms`) |
| `<seed> test test/01_unit/compiler/linker/elf_alias_section_gc_spec.spl --mode=interpreter --no-session-daemon` | PASS (`rc=0`) | `Results: 1 total, 1 passed, 0 failed` (`367ms`) |

Note: `test_only_functions_family_census_2026-08-04` Rust-seed residuals re-confirmed via `git grep` at `Q_BASE`:
- `src/compiler_rust/compiler/src/interpreter_module/module_loader.rs:539`: `fn should_keep_selective_export`
- `src/compiler_rust/compiler/src/module_resolver/resolution.rs:1228`: `pub fn filter_glob_import`
- `src/compiler_rust/parser/src/ast/nodes/definitions.rs:119,127,135`: `is_property_test`, `is_snapshot_test`, `is_test`

Note: `scripts/check/check-nvme-fw-xc-build.shs` (referenced by historical criterion `fw_xc_elf_6_targets` in `compatibility_aliases_retained_unreachable_targets_2026-07-19`) is absent at `Q_BASE`; historical row preserved.

Note: all seed interpreter runs printed the expected bootstrap-seed `MC/DC: mode=on evidence=absent DEGRADED` notice.

## Per-Bug False-Close Hole Plug Details

### 1. `deployed_selfhost_env_set_miscompile_segv_2026-07-14` (P1)
- **Before:** `verdict: allowed_route_complete` (`rc=0`), 0 `bug_blockers`, vacuous `primary` selector only.
- **Unmet gates:** GitHub Issue `#497` Phase 4 full CLI surface (`--version` + `test --help` pure-Simple runtime), external Simply consumer project-proof SSpec, and downloaded immutable tagged release asset verification on a clean Ubuntu runner.
- **Added:** Explicit non-vacuous `bug_scope_selectors` for `stage2-admitted-9320c88e`, `windows_x86_64`, `linux_x86_64_stage4`, and `linux_x86_64_phase4_release`; 3 criteria (`issue497_phase4_cli_surface`, `issue497_consumer_sspec`, `issue497_tagged_release_asset`) with `not_run` receipts; 3 matching `bug_blockers` rows.
- **After:** `verdict: verification_pending` (`rc=1`), `missing_criteria: issue497_phase4_cli_surface, issue497_consumer_sspec, issue497_tagged_release_asset`.

### 2. `test_only_functions_family_census_2026-08-04` (P3)
- **Before:** `verdict: allowed_common_global` (`rc=0`) despite open blocker `blk_stage2_owner_triage`.
- **Unmet gates:** Stage II owner triage of 170 whole-module + 1,111 single-test `src/compiler` candidates, Rust seed residuals, lint/ratchet replacement, and native self-hosted compiler verification (existing receipts are `stage1` seed interpreter only).
- **Added:** Explicit `bug_scope_selectors` for `interpreter`, `stage2_owner_triage`, and `native_selfhost`; 2 criteria (`crit_stage2_owner_triage`, `crit_native_selfhost_verify`) with `not_run` receipts; blocker `blk_native_selfhost_verify` (preserving `blk_stage2_owner_triage`).
- **After:** `verdict: verification_pending` (`rc=1`), `missing_criteria: crit_stage2_owner_triage, crit_native_selfhost_verify`.

### 3. `nativeall_process_capture_tuple_provider_missing_2026_11_06` (P1)
- **Before:** `verdict: allowed_route_complete` (`rc=0`) because `qsw_w3_20261218_win_unbounded_facade` (`cargo test` 2/2) satisfied the combined criterion despite unrun P2 compiled SSpec and timed-out Windows native-all `proc_owned` link/run.
- **Unmet gates:** P2 compiled SSpec runner for `process_capture_owned_result_spec.spl` (5 `only-compiled` examples; fails 3/5 in seed interpreter) and Windows `nativeall` link/run of `process_capture_owned_block/main.spl` (prior native-build timed out >50m).
- **Added:** Explicit `bug_scope_selectors` for `p2_compiled_sspec` and `windows_nativeall_link_run`; 2 criteria (`process_capture_p2_compiled_sspec`, `process_capture_windows_nativeall_link_run`) with `not_run` receipts; 2 matching `bug_blockers` rows (preserving `blk_windows_nativeall_and_p2_compiled`).
- **After:** `verdict: verification_pending` (`rc=1`), `missing_criteria: process_capture_p2_compiled_sspec:p2_compiled_sspec, process_capture_windows_nativeall_link_run`.

### 4. `compatibility_aliases_retained_unreachable_targets_2026-07-19` (P3)
- **Before:** `verdict: allowed_route_complete` (`rc=0`) despite open blocker `win_coff_native_parity` and vacuous `primary` selectors.
- **Unmet gates:** Windows x86_64 COFF native link/run parity (`stubs.rs` C stub-body path) and Windows acceptance receipts (prior `rc.71` runs failed), plus Darwin Mach-O Stage-4 projection dead-strip verification.
- **Added:** Explicit non-vacuous `bug_scope_selectors` for `cross-compile-check`, `interpreter-unit`, `darwin-clang-dead-strip`, `windows-coff-native-parity`, and `darwin-macho-stage4-projection`; 2 criteria (`win_coff_native_link_run`, `macho_stage4_projection_dead_strip`) with `not_run` receipts; blocker `macho_stage4_projection` (preserving `win_coff_native_parity`).
- **After:** `verdict: verification_pending` (`rc=1`), `missing_criteria: win_coff_native_link_run, macho_stage4_projection_dead_strip`.

## Reseal & Table-Shape Verification

- `deployed_selfhost_env_set_miscompile_segv_2026-07-14.sdn`: `PASS — resealed, xxh3_6014c82df4f952d4` (`csm_count=1`), `PASS — 53 row(s) checked across 11 table(s), 0 malformed (0 baselined)`
- `test_only_functions_family_census_2026-08-04.sdn`: `PASS — resealed, xxh3_2707f70a11d29f97` (`csm_count=1`), `PASS — 33 row(s) checked across 11 table(s), 0 malformed (0 baselined)`
- `nativeall_process_capture_tuple_provider_missing_2026_11_06.sdn`: `PASS — resealed, xxh3_da888ed2d5447a4d` (`csm_count=1`), `PASS — 31 row(s) checked across 9 table(s), 0 malformed (0 baselined)`
- `compatibility_aliases_retained_unreachable_targets_2026-07-19.sdn`: `PASS — resealed, xxh3_9c2c1efa84e2a285` (`csm_count=1`), `PASS — 55 row(s) checked across 11 table(s), 0 malformed (0 baselined)`
