# Wave R2 Evidence — Tracking Policy v2 Closure Gaps & SPK `(g3)` Fix

- **Date:** 2026-12-22
- **Lane:** R2 (`wave-f-worker`)
- **Branch:** `work/rel100-carbon-wave-r2-tracking-policy-and-spk-g3-fix-20261222`
- **Base (`R_BASE`):** `f44a9429e0d97992418a0350c917d821af11e994`
- **Fix Commit (Commit 1, `FIX_SHA`):** `cf1f43a799032822019dd1f38f5bea5ecf6a2ad5`
- **Host / Env:** `linux_aarch64` (NVIDIA GB10 GPU)
- **Bootstrap Seed:** `<wave-r-base-seed>` (`sha256: b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`)
- **Cargo invocations:** 0

## 1. Root Causes & Fixes (Commit 1)

### 1.1 `tracking_policy_v2.spl` — Gap A (Dangling non-empty `route_ref`)
- **Root cause:** When `crit.route_ref != ""` had zero matching selectors in `selectors`, `_tpol_selectors_for_group(selectors, crit.route_ref)` returned `[]`, and `_tpol_receipt_matches_group(r, [])` vacuously returned `(true, "")`.
- **Fix (`src/lib/common/database/tracking_policy_v2.spl`):** Added an explicit fail-closed check at the top of the criteria loop: when `crit.route_ref != ""` and `_tpol_selectors_for_group(selectors, crit.route_ref).len() == 0`, set `saw_wrong_route = true`, `detail_reason = "wrong_route: no scope selector matches route_ref '{crit.route_ref}'"`, append `crit.criterion_id` to `missing`, and continue. This covers all acceptance policies (`AllRequiredRoutes`, `OneEligible`, `SpecificEnv`, `ArtifactReview`) and fails closed even with zero receipts.

### 1.2 `tracking_policy_v2.spl` — Gap B (Active blockers)
- **Root cause:** `tracking_policy_evaluate_acceptance` did not inspect active `TrackingBlockerRecord` rows, so `tracking close` / `show --explain-closure` / `stats` could allow fix closure while blockers remained active.
- **Fix:**
  - Added `pub fn tracking_policy_evaluate_acceptance_with_blockers(c: TrackingClassification, selectors: [TrackingScopeSelector], criteria: [TrackingAcceptanceCriterion], receipts: [TrackingAcceptanceReceipt], blockers: [TrackingBlockerRecord], disposition: TrackingDispositionKind) -> TrackingClosureEvaluationV2` (zero bare primitive parameters/returns).
  - Kept the existing 5-arg `tracking_policy_evaluate_acceptance` as a backwards-compatible wrapper passing `blockers = []`.
  - For fix dispositions (everything except `Duplicate`, `Obsolete`, `Invalid`, `Wontfix`, `Superseded`), active blockers are appended to `missing_criteria` as `"blocker:" + b.blocker_id` **after** the `for crit in criteria:` loop (immediately before `if missing.len() > 0:`). This preserves exact §9 refusal precedence (`NeedsTriage`, `RefusedUnreviewedScope`, `RefusedMissingEvidence`, `RefusedContradictoryFailure`, `RefusedWrongPlatform`, `RefusedWrongRoute`, `RefusedInvalidReceipt`) and reports both unmet criteria and active blockers when neither higher-priority refusal fired.
  - Wired `src/app/tracking/cli_verify_close.spl`, `src/app/tracking/cli_query.spl` (SDN, Markdown, and JSON `--explain-closure` renderers), and `src/app/tracking/cli_stats.spl` to call `tracking_policy_evaluate_acceptance_with_blockers(..., item.blockers, ...)`.

### 1.3 `scripts/check_release_payload.shs` — `spk_bootstrap_runtime_symbols_test.shs (g3)` on `linux_aarch64`
- **Root cause:** On a stripped `linux_aarch64` ELF executable compiled with `clang -s`, `nm` reports `no symbols`, while `nm -D` reports dynamic undefined symbols including weak undefined `w __cxa_finalize@GLIBC_2.17`. The awk filter in `scripts/check_release_payload.shs` matched `[TtDdBbRrWwVvGgSsIiAa]` (including lowercase `w` and `v`, which represent **weak undefined** symbols in GNU/LLVM `nm`), falsely counting `defined_count = 1` and bypassing the `defined_count == 0` `"no symbol table"` check.
- **Fix (`scripts/check_release_payload.shs`):** Restricted both `nm` awk patterns to `[TtDdBbRrWVGgSsIiAa]`, keeping defined weak symbols (`W`, `V`) while ignoring undefined weak symbols (`w`, `v`). No macOS/Windows PE behavior or stripped-binary enforcement was weakened.

## 2. Verification Results (Commit 1)

1. `sh test/01_unit/scripts/spk_bootstrap_runtime_symbols_test.shs`
   - **Pre-fix:** Failed on `(g3)` (`diagnostic missing 'no symbol table': [FAIL] bootstrap runtime binary simple.exe missing required defined symbol(s) ...`).
   - **Post-fix:** `PASS — spk_bootstrap_runtime_symbols_test (9 checks passed)` — `(a)` through `(h)` incl. `(g1)-(g4)` all passed (exit 0).
2. `SIMPLE_LIB=src <wave-r-base-seed> test test/01_unit/lib/database/tracking_policy_v2_spec.spl`
   - `SPEC FILE VERDICT: test/01_unit/lib/database/tracking_policy_v2_spec.spl outcome=OK declared>=14 executed=14 passed=14 failed=0 skipped=0 blocked=0 dropped=0`
   - Includes 2 expanded tests: dangling non-empty `route_ref` refusal (`refused_wrong_route`) across `OneEligible`/`AllRequiredRoutes`/`SpecificEnv`, and active blocker refusal across `Fixed`/`Completed`/`Verified` with §9 refusal precedence (`fail` receipt, `unknown` applicability, `unreviewed` confidence, dangling `route_ref`) plus non-fix terminal dispositions allowed.
3. `SIMPLE_LIB=src <wave-r-base-seed> test test/01_unit/app/bug_resolve/bug_close_gate_spec.spl`
   - `SPEC FILE VERDICT: test/01_unit/app/bug_resolve/bug_close_gate_spec.spl outcome=OK declared>=6 executed=6 passed=6 failed=0 skipped=0 blocked=0 dropped=0`

## 3. Shard Update & Closure Check (Commit 2)

Shard: `doc/08_tracking/bug/db/rc74_spk_runtime_missing_spl_cranelift_new_aot_module_config_v2_2026_12_12.sdn`

- Marked prior `(g3)` fail receipt `rcpt_q4_spk_sym_test_20261222` as `stale` (row preserved).
- Preserved `rcpt_q4_rc74_superseded_20261222` as `not_run`.
- Appended fresh passing receipt `rcpt_r2_spk_sym_test_20261222` (`crit_spk_symbol_contract`, `result=pass`, `executed_count=9`, `source_sha=cf1f43a799032822019dd1f38f5bea5ecf6a2ad5`, `evidence_ref=doc/08_tracking/evidence/wave_r2_tracking_policy_and_spk_g3_fix_2026-12-22.md`).
- Appended `bug_investigation_logs` line 5.
- Removed resolved blocker `blk_spk_sym_test_g3_linux_elf`; kept existing active release-asset blocker `blk_rc74_newer_spk_asset` (referenced in task prompt as `blk_spk_release_asset_unavailable`; retained canonical on-disk ID `blk_rc74_newer_spk_asset` rather than renaming).
- Kept bug status `open` honestly.
- `tracking close --dry-run` verified to refuse with exit code `1` (`verdict: verification_pending`, `missing_criteria: crit_linux_aarch64_spk_published_and_verified:seed, blocker:blk_rc74_newer_spk_asset`).
