# Wave N Lane 1 — TODO `#912` Forced Timeout Exit-137 vs Hard-Failure Classification & Lint Budget Verification (2027-01-02)

- **Host:** `linux_x86_64`
- **Worktree / Branch:** `/home/yoon/dev/wt-rel100-wA-lane2` (`work/rel100-wN-lane1-todo-912-lint-timeout`)
- **Base Commit (`origin/release/1.0.0`):** `99cd7ce17289f4be7da2e0466aea1d2641e26525`
- **Binaries Verified:**
  - **Rust seed (`SEED`):** `/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple`
    - `sha256`: `c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`
  - **Admitted Pure-Simple Stage-2 LLVM (`S2_WM2`):** `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wM2_out/stage2/x86_64-unknown-linux-gnu/simple`
    - `sha256`: `e4579aced2c94bd78b0129a45d5aa2fc8297fd2c553fde1c38a66a456f6d5a07`

---

## Summary Table

| TODO ID | Area | Prior Status | New Status | Pure-Simple Fixes Landed | Verification Summary | Remaining Blocker |
|---|---|---|---|---|---|---|
| `#912` | `lint` (`compiler.driver`) | `open` | `verification_pending` | Supervisor forced-timeout window tracking (`cli_parallel_children.spl`), explicit forced-timeout exit-137 stats parser (`legacy_adapter.spl`), CLI fan-out wiring (`cli_lint_commands.spl`), reproducer + prevention specs | **8/8 specs (32/32 examples) PASS** + `check-lint-cost-budget.shs --selftest-only` **4/4 PASS** + live `--jobs 2 --budget-ms 1 --json` verified on `SEED` (`rc=1`, `partial`/`incomplete`, `budget_exhausted=true`) | `blk_wn_l1_912_stage4_lint_cli_20270102`: admitted `S2_WM2` is slim-core without `lint` (`CORE-E-OPTIONAL-TOOL`, `rc=2`); `stage4_native_lint_dir_latency_rss` awaits a full Stage-4 pure-Simple CLI binary with `lint` subcommand |

---

## 1. Root Cause & Fix Summary

### 1.1 Defect

When `cli_run_children_bounded` (`src/app/io/cli_parallel_children.spl`) runs parallel lint workers under a wall budget (`wall_ms > 0`), it wraps each worker in `/usr/bin/timeout -k 1 <duration>`.
- If the worker exceeds `<duration>` and exits on `SIGTERM`, `timeout` returns `124`.
- If the worker ignores `SIGTERM` and exceeds the `-k 1` kill-grace window (`1000 ms`), `timeout` sends `SIGKILL` and exits **`137`** (`128 + 9`).
- Previously, `CliChildResult` carried no timeout/forced-kill provenance, and `lint_parse_child_stats_v1` only checked `exit_code == 124`, misclassifying forced-timeout cleanup (`137`) as a generic crash. Conversely, naively treating every `137` as a timeout would misclassify OOM kills or external `kill -9` (which also produce `137` / `-137` well before the timeout + kill-grace window, or when `-k` was never active) as budget-exhausted timeouts instead of hard failures.

### 1.2 Pure-Simple Changes Landed

1. **`src/app/io/cli_parallel_children.spl`**
   - Extended `CliChildResult` with `timed_out: bool`, `forced_timeout_kill: bool`, and `elapsed_ms: i64`.
   - Added pure classifiers:
     - `cli_child_limit_ms(child_s, remaining_ms) -> i64` (exact millisecond counterpart of `cli_child_duration`)
     - `cli_child_is_forced_timeout_kill_v1(exit_code, has_timeout, child_limit_ms, kill_after_ms, elapsed_ms) -> bool`: returns `true` **only** when `exit_code == 137`, `has_timeout` is `true`, `child_limit_ms > 0`, `kill_after_ms > 0` (`-k` active), and `elapsed_ms >= child_limit_ms + kill_after_ms - 50` (clock-slack bound).
     - `cli_child_is_timeout_v1(exit_code, spawned, has_timeout, child_limit_ms, kill_after_ms, elapsed_ms) -> bool`.
   - Recorded per-slot monotonic launch timestamp, exact timeout limit, and `-k` kill grace (`1000 ms` iff `has_timeout and wall_ms > 0`) in `cli_run_children_bounded`, computing `forced_timeout_kill`, `timed_out`, and `elapsed_ms` on reap.
2. **`src/compiler/90.tools/lint/_LintMain/legacy_adapter.spl`**
   - Added `lint_parse_child_stats_with_timeout_v1(stdout, exit_code, forced_timeout_kill)` classifying missing-stats child exits as timeout iff `exit_code == 124 or (exit_code == 137 and forced_timeout_kill)`.
   - Kept `lint_parse_child_stats_v1(stdout, exit_code)` backward-compatible (`forced_timeout_kill = false`), so raw `137` without supervisor proof is always treated as a hard failure (`crashed: true`, `failed_files: 1`).
3. **`src/app/io/cli_lint_commands.spl`**
   - Exported `cli_lint_parse_child_stats_with_timeout_v1` and wired `fan_run.forced_timeout_kill` into fan-out result aggregation, emitting a distinct diagnostic `"Error: lint child killed after timeout grace (exit 137)"` for forced timeout cleanup while preserving hard-failure accounting for unrelated `137`/`-137`/`143`/`139` kills.
4. **`config/build/carbon_lib_packs.sdn`**
   - Bumped `compiler_codegen` `2.146.0` -> `2.147.0` (`abi_minor` `146` -> `147`) for the additive public function in `src/compiler/90.tools/lint/_LintMain/legacy_adapter.spl`, and resealed.

---

## 2. Verification Evidence

### 2.1 TDD Red -> Green

- **Before fix:** `test/01_unit/app/cli/cli_lint_forced_timeout_137_repro_spec.spl` **FAILED (`1/3` passed, `2` failed)** on `SEED`.
- **After fix:** `test/01_unit/app/cli/cli_lint_forced_timeout_137_repro_spec.spl` **PASSED (`3/3`)** and `test/01_unit/app/cli/cli_lint_forced_timeout_137_prevention_spec.spl` **PASSED (`4/4`)**.

### 2.2 Spec Suite Results (`linux_x86_64`, `SEED` `--mode=interpreter`)

| Spec | Examples | Result |
|---|---|---|
| `test/01_unit/app/cli/cli_lint_forced_timeout_137_repro_spec.spl` | 3/3 | **PASS** |
| `test/01_unit/app/cli/cli_lint_forced_timeout_137_prevention_spec.spl` | 4/4 | **PASS** |
| `test/01_unit/app/cli/cli_lint_wall_budget_spec.spl` | 6/6 | **PASS** |
| `test/01_unit/app/cli/cli_lint_chunk_fanout_spec.spl` | 4/4 | **PASS** |
| `test/01_unit/compiler/lint/semantic_api_manifest_parse_cache_spec.spl` | 2/2 | **PASS** |
| `test/01_unit/app/lint_coverage_receipt_budget_spec.spl` | 11/11 | **PASS** |
| `test/02_integration/compiler/lint/lint_dir_scan_manifest_reuse_spec.spl` | 1/1 | **PASS** |
| `test/03_system/compiler/lint/robust_lint_scan_latency_spec.spl` | 1/1 | **PASS** |
| **Total** | **32/32** | **PASS** |

### 2.3 Shell Selftest & Live CLI Probes

- `sh scripts/check/check-lint-cost-budget.shs --selftest-only`:
  ```
  selftest: 4 fixture(s) passed
  PASS — 4 fixture(s) checked, selftest only, no lint cost measured
  ```
- Live `SEED lint a_clean.spl c_clean.spl --jobs 2 --budget-ms 1 --json` (`rc=1`):
  ```json
  {"type":"lint-summary","status":"partial","failed_files":0,"not_linted_files":2,"completed_files":0,"completeness":"incomplete","timed_out_files":0,"budget_exhausted":true,"requested_rules":130,"completed_rules":0,"skipped_rules":130,"exempted_rules":0,"unsupported_rules":0,"timed_out_rules":0}
  ```
- Live `S2_WM2 lint --help` (`rc=2`):
  ```
  CORE-E-OPTIONAL-TOOL: optional command 'lint' is not installed in this slim-core binary; run 'simple pkg tools install' or install package 'simple-lint' providing 'simple_lint' into SIMPLE_TOOL_DIR, next to the 'simple' executable, or on PATH (or run source entry 'src/app/cli/lint_entry.spl' directly if present)
  ```

### 2.4 Honest Disposition

TODO `#912` is advanced `open -> verification_pending` with fresh passing receipts for `lint_manifest_and_chunk_unit_specs`, `lint_forced_timeout_137_unit_specs`, and `lint_cost_budget_selftest`, plus explicit blocker `blk_wn_l1_912_stage4_lint_cli_20270102` for `stage4_native_lint_dir_latency_rss` until a full Stage-4 pure-Simple CLI binary with the `lint` subcommand is available to measure warm directory latency/RSS and verify deployed `--jobs 2 --budget-ms 1 --json` counters natively.
