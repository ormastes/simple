# Wave M Lane M3 — P2/P3 Verification-Pending TODO Drain Evidence (2026-12-21)

- **Session ID:** `wave-m3-vp-todo-drain`
- **Branch:** `work/rel100-carbon-wave-m3-vp-todo-drain-20261221`
- **Base Commit (`M_BASE`):** `de1317e686e168f694df64385c4bd6a212204d8d` (`release/1.0.0`)
- **Host / Environment ID:** `linux_aarch64_gb10` (Linux aarch64, NVIDIA GB10 GPU)
- **Frozen Seed Binary (`<frozen-seed>`):** `/tmp/wave-m-base-seed` (`sha256: a4f0c1cc5eab853aa2946113be84f7b10d85845ef65130a20a3c4b526346436e`, `stage=seed`, `execution_mode=interpreter`, `backend=rust_seed`)
- **Cargo Runs / Rust Edits / Bug Shard Edits:** **0** (strictly zero-cargo lane; only `doc/08_tracking/todo/todo_db.sdn` + its `.csm` seal and this evidence file)
- **Shell Script Digests (SHA-256):**
  - `scripts/vcs/pr-fix-land.shs`: `69846aa4f26fa32653c3b953312382c54f9e232ab6dcb649161d44d03a56a366`
  - `scripts/check/check-sdn-crc32-sealed.shs`: `8b0c0defc7e13f556f9199a14f574e9e927bc55ed15d3a528e28ff04f17118c0`
  - `scripts/check/check-todo-seal-sidecar-count.shs`: `5a5d22ebc50c60989ae20aa0a46e76ff42b9b2798bbf4771bcb515b8cdf63c09`
- **Deployed Pure-Simple Binary Status:** `bin/release/` and `bin/simple` are absent in `<worktree>`.

## Summary Table (4 Assigned TODOs: 0 `CLOSED`, 4 `HELD` at `verification_pending`)

| TODO ID | Area | Prio | Applicability | Disposition | Live Evidence at `de1317e686e` | Unsatisfied Criterion / Blocker | Canonical `unknown_reason` |
|---|---|---|---|---|---|---|---|
| `#1251` | `cli` | P2 | `configuration_specific` | **HELD** (`verification_pending`) | **40/40 PASS** on `<frozen-seed>` (`check_diagnostics_contract_spec` 23/23, `run_diagnostics_contract_spec` 3/3, `cli_semantic_diagnostic_spec` 7/7, `check_semantic_transport_spec` 7/7) | `crit_contract_stage3` (`stage3_cli`); `todo:1302` still `open`, `bin/release/` absent (`blk_1251_stage3_full_cli`) | `missing_artifact` |
| `#1259` | `compiler` | P2 | `configuration_specific` | **HELD** (`verification_pending`) | **14/14 PASS** on `<frozen-seed>` (`toolchain_detection_spec` 9/9, `native_cache_granularity_contract_spec` 3/3, `file_worker_hir_error_visible_exit_repro_spec` 2/2) | `crit_stage2_deployed_runner` (`primary` -> `stage=stage2`); `goal_win_w5_stage2_verify_2026-12-20.md` confirms slim-core `P2_EXE test` rc=2 (`blk_1259_deployed_stage2_test_runner`) | `missing_artifact` |
| `#1288` | `infrastructure` | P2 | `common` | **HELD** (`verification_pending`) | `pr_fix_land_seal_test.shs` 16+4 PASS, `todo_seal_sidecar_count_test.shs` PASS, `reseal-sdn-crc32.shs --selftest` 9/9 PASS (native XXH3 skipped, no `xxhsum`), `check-todo-seal-sidecar-count.shs --rev HEAD` 1 sidecar PASS, `check-sdn-crc32-sealed.shs --rev HEAD` 3093/0 PASS, `sdn_seal_merge_replay_spec.spl` 2/2 PASS | `server_side_ruleset_serialization` (`github_ruleset_server`); live `gh api repos/ormastes/simple/rulesets/21573650` still has `actor_id=2378857 bypass_mode=always` and no `merge_queue` rule (`blk_1288_github_ruleset_merge_queue`) | `other` |
| `#1315` | `testing` | P3 | `common` | **HELD** (`verification_pending`) | **11/11 PASS** on `<frozen-seed>` (`collector_directive_spec.spl` 8/8, `env -u SIMPLE_COVERAGE ... coverage_unary_not_probe_spec.spl` 3/3) | `stage4_deployed_runner_e2e` (`stage4_deployed_runner` -> `stage=stage4`); `bin/release/` absent, `P2_EXE test` rc=2 (`blk_1315_deployed_stage4_test_runner`) | `missing_artifact` |

## Detailed Live Verification Logs (`de1317e686e168f694df64385c4bd6a212204d8d`)

### `#1251` (`cli`, P2) — Held `verification_pending`

- `SIMPLE_LIB=src SIMPLE_BINARY=<frozen-seed> <frozen-seed> test test/02_integration/app/diagnostics/check_diagnostics_contract_spec.spl --mode=interpreter --no-session-daemon`: **23 total, 23 passed, 0 failed** (`RC=0`, `Duration: 468749ms`, wall `7m49.932s`). Initial concurrent 120s and 300s attempts without `SIMPLE_BINARY`/`--no-session-daemon` timed out (`RC=124`).
- `SIMPLE_LIB=src <frozen-seed> test test/02_integration/app/diagnostics/run_diagnostics_contract_spec.spl --mode=interpreter`: **3 total, 3 passed, 0 failed** (`RC=0`).
- `SIMPLE_LIB=src <frozen-seed> test test/02_integration/app/diagnostics/cli_semantic_diagnostic_spec.spl --mode=interpreter`: **7 total, 7 passed, 0 failed** (`RC=0`).
- `SIMPLE_LIB=src <frozen-seed> test test/02_integration/app/diagnostics/check_semantic_transport_spec.spl --mode=interpreter`: **7 total, 7 passed, 0 failed** (`RC=0`).
- Pre-edit policy dry-run: `verdict: verification_pending` (`missing_criteria: crit_contract_stage3`, `RC=1`).
- Selector hygiene fix: added explicit `todo_scope_selectors` rows for `seed_interp` (`stage=seed`) and `stage3_cli` (`stage=stage3`) so every non-empty `route_ref` matches a selector, plus `blk_1251_stage3_full_cli` in `todo_blockers`.

### `#1259` (`compiler`, P2) — Held `verification_pending`

- `SIMPLE_LIB=src <frozen-seed> test test/01_unit/compiler/verification/toolchain_detection_spec.spl --mode=interpreter`: **9 total, 9 passed, 0 failed** (`RC=0`).
- `SIMPLE_LIB=src <frozen-seed> test test/01_unit/compiler/driver/native_cache_granularity_contract_spec.spl --mode=interpreter`: **3 total, 3 passed, 0 failed** (`RC=0`).
- `SIMPLE_LIB=src <frozen-seed> test test/01_unit/compiler/driver/file_worker_hir_error_visible_exit_repro_spec.spl --mode=interpreter`: **2 total, 2 passed, 0 failed** (`RC=0`).
- **False-close policy hole caught & fixed:** pre-edit `tracking close todo 1259 --dry-run` falsely returned `verdict: allowed_route_complete` (`RC=0`) because `todo_acceptance` only held `crit_s1w3l3a_1259_seed_specs` (`route_ref=linux_aarch64_seed_interp`) and lacked any criterion for `primary` (`stage=stage2`). Added:
  - `todo_acceptance`: `crit_stage2_deployed_runner` (`route_ref=primary`, `policy=specific_env`)
  - `todo_scope_selectors`: `linux_aarch64_seed_interp, stage, seed`
  - `todo_acceptance_receipts`: `rcpt_m3_1259_stage2_20261221` (`result=not_run`, `executed_count=0`, empty `artifact_digest`)
  - `todo_blockers`: `blk_1259_deployed_stage2_test_runner`

### `#1288` (`infrastructure`, P2) — Held `verification_pending`

- `sh test/01_unit/scripts/pr_fix_land_seal_test.shs`: **PASS** — 16 selftest fixture(s) + 4 race/bypass landing cases passed (`RC=0`).
- `sh test/01_unit/scripts/todo_seal_sidecar_count_test.shs`: **PASS** (`RC=0`).
- `sh scripts/check/reseal-sdn-crc32.shs --selftest`: **PASS** — 9 fixture(s) checked (`RC=0`; note: native XXH3 batch controls skipped, no `xxhsum`).
- `sh scripts/check/check-todo-seal-sidecar-count.shs --rev HEAD`: **PASS** — 1 todo seal sidecar at HEAD (`doc/08_tracking/todo/todo_db.xxh3_a5e3af181c83cd71.csm`, `RC=0`).
- `sh scripts/check/check-sdn-crc32-sealed.shs --rev HEAD`: **PASS** — 3093 sealed `.sdn` file(s) checked at HEAD, 0 stale (`RC=0`).
- `SIMPLE_LIB=src <frozen-seed> test test/01_unit/scripts/sdn_seal_merge_replay_spec.spl --mode=interpreter`: **2 total, 2 passed, 0 failed** (`RC=0`).
- Live GitHub ruleset check: `gh api repos/ormastes/simple/rulesets/21573650` returns `name=spipe-vcs-v3-release-lines`, `updated_at=2026-12-20T16:15:20.927+09:00`, `bypass_actors=[{"actor_id":2378857,"actor_type":"User","bypass_mode":"always"}]`, rules `[deletion, non_fast_forward, pull_request, required_status_checks]` (**no `merge_queue` rule**).
- Live GitHub Actions check: `gh run list --repo ormastes/simple --workflow=release-seals.yml --limit 8` shows all 8 recent runs (including `50736511648` for `de1317e686e168f694df64385c4bd6a212204d8d`) in `status=queued`.
- Note on `git diff 5e148303bae..HEAD` for `#1288` paths: only `.github/workflows/required-gates.yml` changed (+59/-9, sidecar count gate); `scripts/vcs/pr-fix-land.shs`, `.github/workflows/release-seals.yml`, and `sdn_seal_merge_replay_spec.spl` are unchanged since `5e148303bae`.

### `#1315` (`testing`, P3) — Held `verification_pending`

- `SIMPLE_LIB=src <frozen-seed> test test/01_unit/app/test_runner_new/collector_directive_spec.spl --mode=interpreter`: **8 total, 8 passed, 0 failed** (`RC=0`).
- `env -u SIMPLE_COVERAGE SIMPLE_LIB=src <frozen-seed> test test/01_unit/compiler_core/interpreter/coverage_unary_not_probe_spec.spl --mode=interpreter`: **3 total, 3 passed, 0 failed** (`RC=0`).
- Pre-edit policy dry-run: `verdict: refused_wrong_route` (`expected stage 'stage4', got 'seed'`, `RC=1`).
- Unmet: deployed rebuilt pure-Simple `simple_test_runner` + Stage-4 `simple test` CLI (`bin/release/` absent; `doc/08_tracking/evidence/goal_win_w5_stage2_verify_2026-12-20.md` confirms slim-core `P2_EXE test` exits `rc=2`, no Stage-4 full CLI producer landed).

## Post-Edit Policy Dry-Runs (`<frozen-seed> run src/app/tracking/main.spl -- close todo <id> --db doc/08_tracking/todo/todo_db.sdn --dry-run`)

- **`#1251`**: `verdict: verification_pending`, `summary: missing passing receipt(s): crit_contract_stage3:stage3_cli`, `missing_criteria: crit_contract_stage3:stage3_cli`, `RC=1`
- **`#1259`**: `verdict: verification_pending`, `summary: missing passing receipt(s): crit_stage2_deployed_runner`, `missing_criteria: crit_stage2_deployed_runner`, `RC=1` (fixed false-close `allowed_route_complete` hole)
- **`#1288`**: `verdict: refused_wrong_route`, `summary: wrong_route: selector 'github-ruleset-21573650' unmatched`, `missing_criteria: local_csm_merge_hardening, merge_replay_spec, server_side_ruleset_serialization`, `RC=1`
- **`#1315`**: `verdict: refused_wrong_route`, `summary: wrong_route: expected stage 'stage4', got 'seed'`, `missing_criteria: collector_unit_spec, deployed_runner_e2e, stage4_deployed_runner_e2e`, `RC=1`

## Seal Sidecar Update

- Resealed via `sh scripts/check/reseal-sdn-crc32.shs doc/08_tracking/todo/todo_db.sdn`: `todo_db.xxh3_a5e3af181c83cd71.csm` -> `todo_db.xxh3_afcaee5b209162d8.csm` (single sidecar, `R100` rename).
