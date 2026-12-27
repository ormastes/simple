# Wave 5 Resume, Guards & Vacuous-Spec P2 Evidence Receipt (2026-12-27)

- **Lane:** `W5-STAGE4-RESUME-GUARDS-P2`
- **Branch:** `work/rel100-w5-resume-guards-p2-20261227` (base `origin/release/1.0.0` @ `f698b8ce8c`)
- **Host / Runner:** Linux, `/home/yoon/dev/wt-rel100-bootstrap/build/rust-target/bootstrap/simple test --mode=interpreter --no-db` (`SIMPLE_LIB=src`) + POSIX shell guards
- **Single-writer compliance:** `doc/08_tracking/bug/bug_db.sdn` and `doc/08_tracking/bug/db/*.sdn` untouched; protected bootstrap scripts (`config/check/bootstrap_protected_scripts.sdn`) and frozen migrated sources (`config/check/frozen_migrated_sources.sdn`) untouched.

---

## Summary Table

| Bug ID | Recommended Disposition | Action Taken in This PR | Distinct Existing `_spec.spl` Passing | Shell/Guard Controls |
|---|---|---|---|---|
| `stage4_resume_from_admitted_gap_2026-08-14` | `STAYS BLOCKED` | Audited only (protected `scripts/bootstrap/bootstrap-from-scratch.sh` + open owner decision `blk_owner_resume_stage4_20261225`) | 3 specs (6/6 PASS) | Contract test fails as documented (`RC=1`) |
| `guard_wiring_optout_false_exemptions_2026-08-06` | `STAYS BLOCKED` (3 active regressions fixed; domain-owner RED opt-outs + Stage-4 NVMe self-test remain) | Cleared `blk_r3c_llm_caret_trace_20261225` (1572/1572 symbols, 72/72 files), fixed `check-stage3-rss-policy-transfer.shs` repo `bin/dash` shadowing, wired `sdk-observer-evidence-v1.shs` (30 cases) in `repo-hygiene.yml`, removed stale `check-mir-idle-worker.shs` opt-out, opted out retired manual harness `run-sdk-observer-cycle1.shs` | 3 specs (12/12 PASS) | `guard_optout_wave4_batch_test.shs` 31/31 PASS (`RC=0`), `guard_optout_fail_closed_test.shs` 18/18 PASS (`RC=0`), `check-llm-caret-claude-cli-trace.shs` PASS (`RC=0`), `check-stage3-rss-policy-transfer.shs` PASS (`RC=0`), `sdk_observer_evidence_test.shs` 30/30 PASS (`RC=0`), `check-guard-wiring.shs` 0 new unwired / 0 stale / 49/49 selftests |
| `non_discriminating_spec_family_2026-08-08` | `STAYS BLOCKED` (3 detector defects fixed; umbrella V0/V3 corpus remediation remains) | Fixed 2 Opus-review detector limits in `scripts/check/check-vacuous-specs.shs` (`mask_strings` raw-string `r"..."` backslash handling; paren-form `it("...")` per-block V1–V7 analysis) + added `expect_panic`/`expect_panic_with` builtin recognition + 3 selftest fixtures F25–F27 | 5 specs (153/153 PASS) | `check-vacuous-specs.shs --selftest` 27/27 PASS (`RC=0`), `vacuous_specs_range.shs` PASS (`RC=0`), `--root test --report-only`: 28,478 scanned, V0 `50 -> 49`, surfaced 18 previously hidden findings in paren-form `it("...")` specs |

---

## Bug 1: `stage4_resume_from_admitted_gap_2026-08-14`

### Audit Findings on `origin/release/1.0.0` (`f698b8ce8c`)
- **Protected script constraint:** `scripts/bootstrap/bootstrap-from-scratch.sh` is sealed in `config/check/bootstrap_protected_scripts.sdn` (`sha256=41c52755cb3e996bb4c1e60682d55986d59b4d4e9082a0c904384c6d6b40b45b`).
- **Intentional wrapper refusal:**
  - `scripts/bootstrap/bootstrap-from-scratch.sh:4910-4912` unconditionally rejects `--resume-stage4-from-admitted` (`error: direct Stage 4 resume bypasses the admitted Phase 2 build manager`).
  - `scripts/bootstrap/bootstrap-from-scratch.sh:7994-7998` unconditionally rejects deployment for resumed Stage 4 (`ERROR: deploy refused - resumed Stage 4 is a partial generation`).
- **Contract test failure reproduced:** `sh test/01_unit/scripts/bootstrap_resume_stage4_from_admitted_contract_test.shs` exits `1`:
  - `FAIL: effective jobs missing from continuation receipt` (line 16).
  - Also requires `stage3_jobs_receipt_path`, `stage3_jobs_receipt_sha256`, `bootstrap_build_jobs_verify_receipt`, `stage4_write_current_tree_identity`, `stage4_verify_current_tree_identity`, `stage4_verify_stage3_identity_fields` (undefined across `scripts/`), and protected-script deploy receipt fields `repository_root` and `stage3_producer_sha256` (lines 38–39).
- **Open blocker (`blk_owner_resume_stage4_20261225`):** Owner has not decided whether `--resume-stage4-from-admitted` is retired (remove from help text, rules, and contract test, close as obsolete) or re-admitted under the build manager (requires editing protected `scripts/bootstrap/bootstrap-from-scratch.sh` + `resume-stage4-from-admitted.sh` and running a live admitted Stage-3 -> Stage-4 continuation).

### Existing Passing `_spec.spl` Verification (>= 2 distinct specs)
1. `test/01_unit/scripts/bootstrap_phase_command_owner_spec.spl`: `outcome=OK declared>=2 executed=2 passed=2 failed=0` (`RC=0`)
2. `test/01_unit/scripts/bootstrap_cache_and_seed_stop_policy_spec.spl`: `outcome=OK declared>=3 executed=3 passed=3 failed=0` (`RC=0`)
3. `test/01_unit/scripts/bootstrap_portability_owner_contract_spec.spl`: `outcome=OK declared>=1 executed=1 passed=1 failed=0` (`RC=0`)

### Recommended Disposition
- **`STAYS BLOCKED`** (awaiting owner decision `blk_owner_resume_stage4_20261225` and protected-bootstrap-script authorization).

---

## Bug 2: `guard_wiring_optout_false_exemptions_2026-08-06`

### Audit Findings on `origin/release/1.0.0` (`f698b8ce8c`)
Before fixes, three active regressions were red on `release/1.0.0`:
1. **`check-llm-caret-claude-cli-trace.shs` (`RC=1`, `blk_r3c_llm_caret_trace_20261225`):** Reported 2 untraced symbols in frozen `src/app/llm_caret/cs_options.spl` (`fn:cs_option_takes_value`, `fn:cs_unknown_option`, 1570/1572 traced) and 2 unmapped files (`cs_options.spl`, `hook_launch_checkpoint.spl`, 70/72 mapped).
2. **`check-stage3-rss-policy-transfer.shs` (`RC=1`, broke `guard_optout_wave4_batch_test.shs`):** `shutil.which('dash')` resolved to `<repo>/bin/dash` (Simple's Dashboard CLI wrapper) whenever repo `bin/` preceded `/usr/bin` on `PATH`, hanging ~35s and failing with `FileNotFoundError: '.../capture'`.
3. **`check-guard-wiring.shs` (`RC=1`):** Commit `0a949b9017` retired `.github/workflows/sdk-worker-observer-cycle1.yml` (orphaning `run-sdk-observer-cycle1.shs` and `sdk-observer-evidence-v1.shs`, `guard_unwired_new=2`) and added `scripts/audit/phased-build-guard.shs` allowlisting `scripts/check/check-mir-idle-worker.shs` (`stale_optout_now_wired=check-mir-idle-worker.shs`, `stale=1`).

### Fixes Landed in This PR
1. **`doc/09_report/llm_caret_claude_cli_symbols.tsv` & `doc/09_report/llm_caret_claude_cli_traceability.md`** (non-frozen report artifacts; `src/app/llm_caret/**` untouched):
   - Added `src/app/llm_caret/cs_options.spl` rows `fn:cs_option_takes_value` and `fn:cs_unknown_option` in `LC_ALL=C` sorted order.
   - Mapped `src/app/llm_caret/cs_options.spl` and `src/app/llm_caret/hook_launch_checkpoint.spl` in the traceability table (72/72 files = 100%, 25764/25764 LOC = 100%).
2. **`scripts/check/check-stage3-rss-policy-transfer.shs`**:
   - Replaced bare `shutil.which('dash')` with `_find_posix_dash()` which prefers system `/bin/dash` / `/usr/bin/dash` on POSIX hosts and skips Simple's `bin/dash` dashboard launcher script across all `PATH` entries.
3. **`.github/workflows/repo-hygiene.yml` & `scripts/check/guard_wiring_optout.txt`**:
   - Wired `scripts/check/sdk-observer-evidence-v1.shs` into `.github/workflows/repo-hygiene.yml` via its 30-case regression test `test/01_unit/scripts/sdk_observer_evidence_test.shs`.
   - Removed the stale `check-mir-idle-worker.shs` opt-out row from `scripts/check/guard_wiring_optout.txt`.
   - Added an honest, closure-backed opt-out row for `run-sdk-observer-cycle1.shs` (manual workflow harness requiring `GITHUB_WORKSPACE`, pinned `$workspace/data` commit `0d9debaf39e604c531b5214f014c290c7c3e044f`, and instrumented Phase-1 compiler `handoff/linux-x86_64-p1/simple`).

### Post-Fix Verification
- `sh scripts/check/check-llm-caret-claude-cli-trace.shs`: `STATUS: PASS llm-caret-claude-cli-trace files=72 checked symbols=1572` (`RC=0`)
- `sh scripts/check/check-stage3-rss-policy-transfer.shs`: `PASS — 5 platform route(s) and worker RSS/ABI transfer controls checked` (`RC=0`)
- `sh test/01_unit/scripts/guard_optout_wave4_batch_test.shs`: `PASS — 31 Wave 4/5 guard opt-out control(s) checked` (`31/31`, `RC=0`, up from 29/31)
- `sh test/01_unit/scripts/guard_optout_fail_closed_test.shs`: `PASS — 18 guard opt-out fail-closed control(s) checked` (`18/18`, `RC=0`)
- `SDK_OBSERVER_EVIDENCE="sh scripts/check/sdk-observer-evidence-v1.shs" sh test/01_unit/scripts/sdk_observer_evidence_test.shs`: `PASS: sdk-observer-evidence-v1 30 cases` (`RC=0`)
- `sh scripts/check/check-guard-wiring.shs`: `selftest 49/49`, `guard_total=2296`, `guard_invoked=1150`, `guard_unwired_new=0` (was 2), `stale=0` (was 1), `guard_optout_duplicate=0`, `guard_optout_claim_unbacked=0`, `dead_dispatch_arms=0`. (Host-local parent gitdir hook `/home/yoon/dev/simple/.git/hooks/post-checkout` is outside this worktree and untouched per isolation rules.)

### Existing Passing `_spec.spl` Verification (>= 2 distinct specs)
1. `test/01_unit/app/nvme_firmware/nvme_gen_budget_prevention_spec.spl`: `outcome=OK declared>=6 executed=6 passed=6 failed=0` (`RC=0`)
2. `test/01_unit/scripts/check_scripts_self_hosted_guard_spec.spl`: `outcome=OK declared>=2 executed=2 passed=2 failed=0` (`RC=0`)
3. `test/01_unit/app/llm_caret/workbench_generation_guard_spec.spl`: `outcome=OK declared>=4 executed=4 passed=4 failed=0` (`RC=0`)

### Recommended Disposition
- **`STAYS BLOCKED`** — Blocker `blk_r3c_llm_caret_trace_20261225` and the 2026-12-27 `0a949b9017` wiring regressions are RESOLVED, and `guard_optout_wave4_batch_test.shs` (31/31) + `guard_optout_fail_closed_test.shs` (18/18) both PASS. However, historical blockers `blk_o3_b1_wiring_owners_20261218` (domain-owner RED opt-outs such as `check-api-arch-guard.shs`, `check-runtime-bundle-duplicate-symbols.shs`, `check-simpleos-byl-sby-artifacts.shs`) and `blk_s4_nvme_stage4_selftest_20261222` (live Stage-4 NVMe `package_boot.shs --self-test`) remain open for their domain owners.

---

## Bug 3: `non_discriminating_spec_family_2026-08-08`

### Audit Findings on `origin/release/1.0.0` (`f698b8ce8c`)
- Baseline `sh scripts/check/check-vacuous-specs.shs --root test --tsv` scanned 28,478 files and reported `50` `V0_NO_ASSERT_FILE` (down from 73 on 2026-12-23), `500` `V3_TAUTOLOGY`, `597` `V1_ZERO_ASSERT`, `9185` `V2_CONST_ASSERT`, `1725` `V4_WEAK_CONTAIN`, `1342` `V5_SHAPE_ONLY`, `65` `V6_STUB_HELPER`.
- Three concrete detector defects existed in `scripts/check/check-vacuous-specs.shs`:
  1. **Opus re-review limit #1 (`vpclean_l5_2026-12-23.md`):** `mask_strings()` treated a trailing backslash inside a raw string `r"C:\"` as an escape for the closing quote, hiding any real assertion later on the same line.
  2. **Opus re-review limit #2 (`vpclean_l5_2026-12-23.md`):** Per-`it` block scanning matched only `it "..."` and skipped paren-form `it("..."):` blocks (used across ~283 spec files), giving them zero V1–V7 checks.
  3. **False-positive V0 on `expect_panic` / `expect_panic_with`:** `builtin_assert()` matched `expect(` but not `expect_panic(` / `expect_panic_with(` (`src/lib/nogc_sync_mut/spec.spl:2403,2413`), falsely flagging `test/01_unit/compiler/interpreter/worker_thread_panic_catch_spec.spl` as `V0_NO_ASSERT_FILE`.

### Fixes Landed in This PR (`scripts/check/check-vacuous-specs.shs`)
1. Updated `mask_strings()` to track `raw_q` for raw double-quoted strings (`r"..."`), matching `strip_doc_comments()`.
2. Updated `builtin_assert()` to recognize `expect_panic(...)` and `expect_panic_with(...)`.
3. Extended per-`it` block recognition and name extraction to cover both `it "..."` and paren-form `it("...")`.
4. Added selftest fixtures `F25` (raw trailing backslash + same-line assertion -> clean), `F26` (paren-form `it("...")` constant assertion -> `V2_CONST_ASSERT`), and `F27` (`expect_panic`/`expect_panic_with` -> clean), raising selftest coverage from `24/24` to `27/27`.

### Post-Fix Verification
- `sh scripts/check/check-vacuous-specs.shs --selftest`: `PASS — selftest only, 27 fixtures checked, 0 flagged in corpus` (`27/27`, `RC=0`).
- `sh test/fixtures/check/vacuous_specs_range.shs`: `PASS — V0 corpus and committed range verdicts` (`RC=0`).
- `sh scripts/check/check-vacuous-specs.shs --root test/01_unit/compiler/interpreter`: `PASS — 281 files scanned, 20 advisory findings` (`0` V0 assertion-free, `RC=0`; `worker_thread_panic_catch_spec.spl` false positive cleared).
- `sh scripts/check/check-vacuous-specs.shs --root test --report-only`: `REPORT — 28478 files scanned, 13478 flagged, 49 assertion-free` (`V0: 50->49`, `V1: 597->594`, `V2: 9185->9195`, `V3: 500->502`, `V4: 1725->1726`, `V5: 1342->1347`, `V6: 65->65` — surfacing 18 previously hidden vacuous blocks in paren-form `it("...")` specs).

### Existing Passing `_spec.spl` Verification (>= 2 distinct specs)
1. `test/01_unit/compiler/hir/hir_types_spec.spl`: `outcome=OK declared>=96 executed=96 passed=96 failed=0` (`RC=0`)
2. `test/01_unit/compiler/parser/treesitter_parser_real_spec.spl`: `outcome=OK declared>=45 executed=45 passed=45 failed=0` (`RC=0`)
3. `test/01_unit/compiler/parser/treesitter_lexer_real_spec.spl`: `outcome=OK declared>=9 executed=9 passed=9 failed=0` (`RC=0`)
4. `test/01_unit/app/mcp_unit/mcp_pipeline_tools_retirement_prevention_spec.spl`: `outcome=OK declared>=2 executed=2 passed=2 failed=0` (`RC=0`)
5. `test/03_system/check/vacuous_specs_range_spec.spl`: `outcome=OK declared>=1 executed=1 passed=1 failed=0` (`RC=0`)

### Recommended Disposition
- **`STAYS BLOCKED`** — All 3 detector defects (including both Opus re-review gaps) are fixed and selftest-verified (`27/27`). Umbrella corpus remediation of the remaining 49 `V0_NO_ASSERT_FILE` files (9 test-runner calibration fixtures + 40 orchestrator/SimpleOS/in-development specs) and 502 `V3_TAUTOLOGY` findings remains open under `blk_p2w5_b5_corpus_review`.
