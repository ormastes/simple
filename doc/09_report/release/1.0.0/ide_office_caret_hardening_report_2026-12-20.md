# IDE, Office & Caret Suite Plugin Hardening Report (release/1.0.0)

**Date:** 2026-12-20  
**Plan:** `doc/03_plan/release/1.0.0/ide_office_caret_suite_plugin_hardening_2026-12-20.md` (PR #18723)  
**Baseline Inventory:** `doc/09_report/release/1.0.0/ide_office_caret_baseline_2026-12-20.sdn`  
**Host / Runtime:** `thor` (`aarch64-unknown-linux-gnu`), `bin/local/simple` (Rust bootstrap seed `1.0.0-rc.1`; **seed-interpreter diagnostic, MC/DC absent**)

## 1. Merged Pull Requests on `release/1.0.0`

| Wave / Lane | PR | Branch Commit | Merge Commit | Scope |
|---|---|---|---|---|
| Wave 0–1 · Extension Kernel | **#18735** | `a7b78b6bf54` | `1cbeae453d181ed10e732b4a77cf3169b922e8ca` | Baseline SDN, `lifecycle_kernel.spl`, `di_aop_router.spl`, `event_backpressure.spl`, `worker_isolation.spl`, O(1) `registry.spl`, staged `host.spl`, migrated `activation_hook_spec.spl` (PH-01..PH-08) |
| Lane B1 · Simple IDE | **#18747** | `350f16b7898` | `7cbc4ffcdb93b9dddb6fdd909ce924fb137cd935` | Exact tag matching & per-operation truth in `capabilities.spl`, narrow `editor` profile & `caret.*` key cleanup in `profile_plan.spl`, singleton refusal/revocation/drain in `scoped_view_service.spl`, error-preserving/revision-checked/deduped `a2ui_bridge.spl`, bounded undo/redo depth+byte cap in `transaction.spl` (PH-09) |
| Lane B2 · Simple Office | **#18752** | `f97d2d39c50` | `f36ad2e7a8490d8625305758e5c31e390a41debe` | Versioned exact alias map in `plugins.spl`, `WordApp.dispose()` + Korean IME + bounded undo in `word_app.spl`, epoch-scoped `workbook_eval_context.spl`, live-revision `calc_gui_host.spl`, batched redraw `calc_session_host.spl`, O(1) `access_controller.has_canonical_id`, stable IDs + thumbnail window cap in `slides_app.spl` (PH-10..PH-12) |
| Lane B3 · Caret Suite | **#18750** | `0ca6513f638` | `53e927348635e86d9e7b264780215ebb4fd696ca` | Bound `caret.agent.next_attention` in `caret_workbench_ext.spl`, detach/rejoin + explicit stop + revision-gated `sync_dashboard` in `cs_live_host.spl`, capped `_cs_activity_entries` + evidence-based status classifier in `cs_monitor_v1.spl`, typed `pane_send_typed` without unconditional 150 ms sleep in `pane_backend.spl`, virtualized roster window + dirty-generation gating in `cs_gui_native_host.spl` (PH-13..PH-15 contract) |

All three product lanes ran in parallel in isolated git worktrees with zero source file overlap.

## 2. Verification Matrix (PH-01..PH-16)

All executed specs ran under `bin/local/simple` (seed-interpreter diagnostic on `thor`, MC/DC absent):

| Area | New Specs | Regressions | Total Executed | Generated Manual (`doc/06_spec/`) | Status |
|---|---|---|---|---|---|
| PH-01..PH-08 · Extension Kernel (#18735) | `lifecycle_di_aop_spec` (5/5), `backpressure_worker_isolation_spec` (4/4), `plugin_hardening_kernel_spec` (2/2) | 10 suites, 85/85 | **96/96 PASS** | `03_system/ide/feature/plugin_hardening_kernel_spec.md` (1/1, 0 stubs) | PASS (seed-diagnostic) |
| PH-09 · Simple IDE (#18747) | `ide_plugin_hardening_spec` unit (6/6) + SPipe (1/1) | 13 suites, 89/89 | **96/96 PASS** | `03_system/ide/feature/ide_plugin_hardening_spec.md` (1/1, 0 stubs) | PASS (seed-diagnostic) |
| PH-10..PH-12 · Simple Office (#18752) | `office_plugin_hardening_spec` unit (8/8) + SPipe (1/1) | 8 suites, 54/54 | **63/63 PASS** | `03_system/app/office/feature/office_plugin_hardening_spec.md` (1/1, 0 stubs) | PASS (seed-diagnostic) |
| PH-13..PH-15 contract · Caret Suite (#18750) | `caret_suite_plugin_hardening_spec` unit (8/8) + SPipe (1/1) | 3 suites, 26/26 | **35/35 PASS** | `03_system/app/llm_caret/feature/caret_suite_plugin_hardening_spec.md` (1/1, 0 stubs) | PASS (seed-diagnostic) |
| **Combined Executed** | **36/36 new examples** | **254/254 regression examples** | **290/290 PASS** | **4/4 manuals, 0 stubs, 0 `_spec.spl` in `doc/06_spec`** | **PASS (seed-diagnostic)** |

## 3. Repository & Push Gates Verified

Across PRs #18735, #18747, #18750, and #18752:
- `direct-env-runtime-guard.shs --staged`: PASS on all 4 PRs.
- `numbered-artifact-guard.shs --staged`: PASS on all 4 PRs (0 numbered artifacts).
- `check-primitive-api-added.shs --changed origin/release/1.0.0..HEAD`: PASS on all 4 PRs (0 public primitive violations).
- `push-nil-outside-unsafe-added`: PASS on all 4 PRs (0 new `nil` outside `unsafe`).
- `push-text-len-unit-mix`: PASS on all 4 PRs (fixed byte-consistent `_last_index_of` in `workbook_eval_context.spl`).
- `build-carbon-libs.shs --check-versions --base origin/release/1.0.0`: PASS (16 packs UP_TO_DATE, `version_bump_required: 0`).
- `push-frozen-migrated-sources`: Authorized via scoped commit trailers where touching `phase1_frozen` legacy mirrors:
  - PR #18747: `Allow-Frozen-Legacy-Update: simple-ide` (`src/app/ide/capabilities.spl`)
  - PR #18750: `Allow-Frozen-Legacy-Update: simple-caret-llm-caret` (`src/app/llm_caret/**`; mirror to `ormastes/simple-caret-suite` for Phase 2 cutover)
  - PR #18752: `Allow-Frozen-Legacy-Update: simple-office` (`src/app/office/**`)
- `find doc/06_spec -name '*_spec.spl' | wc -l`: `0`.

## 4. Pre-Existing Unrelated Drifts (Untouched)

Recorded honestly without modifying unrelated failing specs:
1. `test/01_unit/lib/editor/extensions/lifecycle_spec.spl` — 9/10 (self-contradictory `is_active("simple-language")` true/false assertion from July 31 lazy-builtin migration).
2. `test/01_unit/lib/editor/extensions/manifest_sdn_spec.spl` — 10/11 (legacy quote-style manifest index-out-of-bounds).
3. `test/01_unit/app/llm_caret/cs_monitor_and_broadcast_spec.spl` — fails in seed interpreter (`sys_getpid not found` in `src/lib/nogc_sync_mut/io/host_identity_store_linux_v1.spl:225:1`).
4. `test/01_unit/app/office/sheets/access_controller_spec.spl` — 7/7 controller-only examples pass in <1s; last 3 examples trigger pre-existing quadratic widget-registry cost in the Rust seed interpreter on 20×30 `ui_tree()`/`UISession.new()` (>4m).

## 5. Honestly Gated / Pending Lanes (`blocked-env` / `pending-host`)

None of the following were fabricated or marked passing on `thor`:
- **PH-13 Windows / ConPTY:** Live native Windows ConPTY terminal/pane send, resize, IME, and generation rejection checks require a Windows host.
- **PH-15 Soak & Remote Workers:** 24-hour CoreMux backend soak and live separate-host remote worker dispatch with independent receipts remain pending dedicated hosts/duration.
- **PH-16 Native Benchmarks & Memory Cycles:** Cold/warm startup, RSS, and 100-cycle memory traces require a published Stage-4 `aarch64-unknown-linux-gnu` tools binary (current `bin/simple` is Stage-3 compiler-only; `bin/local/simple` is the Rust bootstrap seed).
- **Coverage & Formal Verification:** MC/DC coverage is absent on the seed interpreter; `tlc` (TLA+) and `lean` (Lean 4) are not installed on `thor`.

## 6. Follow-Up Mirrors / Recommendations

1. Mirror PR #18750 (`src/app/llm_caret/**`), PR #18747 (`src/app/ide/capabilities.spl`), and PR #18752 (`src/app/office/**`) into their Phase 2 split repositories when cutting over.
2. Execute PH-16 benchmarks on Stage-4 native builds once `aarch64-unknown-linux-gnu` tools RC is published.
3. Run PH-13 on Windows/ConPTY and PH-15 24-hour soak / separate-host dispatch on dedicated qualification runners.
4. Repair the 4 pre-existing unrelated spec drifts in dedicated scoped PRs.
