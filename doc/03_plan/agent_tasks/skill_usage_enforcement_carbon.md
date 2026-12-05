<!-- codex-design -->
# Agent Tasks: SPipe Skill Usage Enforcement, Caret Runtime Evidence & Typed File Tools (5 Carbon Lanes)

**Status:** Active / 2026-12-05
**Base Branch:** `release/1.0.0` (`0f3e2a95e97`)
**Active Branch:** `work/skill-usage-enforcement-carbon-20261205`
**Sidecar Lanes:** `N/A` (single-session Carbon 5-lane implementation with mandatory higher-model `enter_plan_mode` P0/P1 review before final commit/PR)
**Merge Owner / Final Reviewer:** Coordinator + higher-capability planner review (`enter_plan_mode`)

## 1. Carbon DOD & Architecture Principles Applied

1. **Disjoint 5-Lane Ownership:** Each lane owns an exclusive file set across `config/spipe/`, `src/lib/nogc_sync_mut/spipe/`, `src/lib/common/sdn/`, `src/app/{sdn,inspect,spipe_mcp,cli,llm_caret}/`, `.claude/hooks/`, `test/`, and `doc/`.
2. **Layer Purity & Module Size:** `src/lib/common/sdn/` uses zero host I/O; `src/lib/nogc_sync_mut/spipe/` never imports `src/app/**`; all `.spl` files remain `< 800` lines; cross-module exports are marked `pub`/`export`; `gui_page.spl` avoids `Option<T>`.
3. **Honest Qualification Boundaries:** Every claim separates Windows host interpreter/CLI/MCP/hook verification from external live-client (`Claude`, `Codex`, `Antigravity`, `Kimi`) qualification, which stays `external_client_pending` until exercised on each installed client.
4. **Stop Guard:** Max 6 verify/fix cycles; NEVER touch `C:\dev\simple`; run specs sequentially inside `D:\t\wt-release-100-20261205`; restore `doc/08_tracking/test/` if dirtied; confirm `doc/06_spec` has `0` `*_spec.spl` files.

## 2. 5-Lane Disjoint File-Ownership Matrix

| Lane | Focus | Exclusive Owned Files | Target Gate / Verification |
|---|---|---|---|
| **Lane 1** | SPipe Policy, Hook Protocol v2, Enforcement & TestDB Bridge | `config/spipe/file_tool_policy.sdn`, `src/lib/nogc_sync_mut/spipe/file_role_registry.spl`, `src/lib/nogc_sync_mut/spipe/hook_event.spl`, `src/lib/nogc_sync_mut/spipe/skill_enforcement.spl`, `src/lib/nogc_sync_mut/spipe/testdb_reader_bridge.spl` | `file_role_registry_spec.spl`, `hook_event_spec.spl`, `skill_enforcement_spec.spl` PASS |
| **Lane 2** | Native SDN Query Engine, `simple sdn`, `simple inspect` & SPipe MCP | `src/lib/common/sdn/query.spl`, `src/app/sdn/main.spl`, `src/app/inspect/main.spl`, `src/app/cli/_CliMain/main_and_help.spl`, `src/app/spipe_mcp/skill_enforce_tools.spl`, `src/app/spipe_mcp/main.spl` | `sdn_query_spec.spl`, `sdn_log_modes_spec.spl`, `skill_enforcement_cli_mcp_spec.spl`, `mcp_stdio_integration_spec.spl` PASS |
| **Lane 3** | Caret Runtime Evidence Journal & Inspector | `src/app/llm_caret/observer/skill_enforcement_journal.spl`, `src/app/llm_caret/observer/session_status.spl`, `src/app/llm_caret/workbench/tui_view.spl`, `src/app/llm_caret/workbench/gui_page.spl` | `skill_enforcement_journal_spec.spl`, `observer_live_spec.spl`, `provider_skill_report_spec.spl`, `tui_workbench_layout_spec.spl` PASS |
| **Lane 4** | Provider Shell Hooks | `.claude/hooks/read_analysis_hint.shs`, `.claude/hooks/agent_routing.shs` | `read_analysis_hint.shs --selftest` & `agent_routing.shs --selftest` PASS |
| **Lane 5** | Unit, Integration, System SSpec, Generated Manual & Guide | `test/01_unit/**/spipe/*`, `test/01_unit/lib/common/sdn/sdn_query_spec.spl`, `test/01_unit/app/llm_caret/observer/skill_enforcement_journal_spec.spl`, `test/02_integration/app/spipe/skill_enforcement_cli_mcp_spec.spl`, `test/03_system/app/spipe/feature/skill_usage_enforcement_spec.spl`, `doc/06_spec/03_system/app/spipe/feature/skill_usage_enforcement_spec.md`, `doc/07_guide/app/spipe/skill_usage_enforcement.md` | All specs PASS, `doc/06_spec` manual `0 stubs` & `0` `*_spec.spl`, `direct-env-runtime-guard.shs` PASS |

## 3. Qualification Scope Matrix

| Surface | Scope & Provenance | Status |
|---|---|---|
| Pure-Simple SPipe / SDN / Inspect / Caret modules + CLI/MCP specs | Host Windows (`D:\t\cargo-target-script-perf\release\simple.exe --mode=interpreter`) | PASS (7/7 new specs = 35/35, 6/6 regression specs = 62/62) |
| `.claude/hooks/read_analysis_hint.shs` & `agent_routing.shs` `--selftest` | Windows Git Bash (`C:\dev\tool\Git\bin\sh.exe`) + `jq` | PASS (2/2 selftests) |
| Live installed `Claude Code`, `Codex`, `Antigravity (agy)`, `Kimi Code` sessions | External client binaries across Linux/macOS/Windows | `external_client_pending` (documented in `spipe doctor skills` matrix) |

## 4. Observed Results

| Check | Result | Notes |
|---|---|---|
| `test/01_unit/lib/nogc_sync_mut/spipe/file_role_registry_spec.spl` | **PASS (5/5)** | Policy SDN load, alias retention, compound suffixes, POSIX `.shs` probe, traversal/conflict checks |
| `test/01_unit/lib/nogc_sync_mut/spipe/hook_event_spec.spl` | **PASS (5/5)** | v1 backward compat + `kimi`/`antigravity` (`agy` != `gemini`) + `child_start`/`child_stop`/`context_compact` + v2 |
| `test/01_unit/lib/nogc_sync_mut/spipe/skill_enforcement_spec.spl` | **PASS (5/5)** | Managed deny on 3-line/windowed DB, unbound child deny, diagnostic grant, `doctor`/`status` |
| `test/01_unit/lib/common/sdn/sdn_query_spec.spl` | **PASS (4/4)** | Worked `sdn_seal_policy.sdn` oracle (`xxh3`), jq-get, pagination cursor + `stale_snapshot`, corrupt `.sdn` |
| `test/01_unit/app/llm_caret/observer/skill_enforcement_journal_spec.spl` | **PASS (3/3)** | `Restored` non-verified, child-only credit, idempotent replay, unknowns in denominator, `session_status` |
| `test/02_integration/app/spipe/skill_enforcement_cli_mcp_spec.spl` | **PASS (4/4)** | SPipe MCP v2 tools, `sdn` CLI `tables`/`rows`/`set` (`unsupported`), static `inspect`, TestDB `NoRows` bridge |
| `test/03_system/app/spipe/feature/skill_usage_enforcement_spec.spl` | **PASS (9/9)** | All 9 proposal §7 acceptance scenarios executed |
| `simple spipe-docgen ... --output doc/06_spec --no-index` | **PASS (1/1, 0 stubs)** | Generated `doc/06_spec/03_system/app/spipe/feature/skill_usage_enforcement_spec.md` |
| `test/01_unit/app/test_runner_new/test_query_cli_spec.spl` | **PASS (26/26)** | Existing regression spec |
| `test/02_integration/app/sdn_log_modes_spec.spl` | **PASS (8/8)** | Updated `--plan-only` flag + real `tables` query on `sdn_seal_policy.sdn` |
| `test/01_unit/app/llm_caret/observer/observer_live_spec.spl` | **PASS (3/3)** | Existing Caret observer regression |
| `test/01_unit/app/llm_caret/observer/provider_skill_report_spec.spl` | **PASS (4/4)** | Existing Caret skill-report regression |
| `test/01_unit/app/llm_caret/workbench/tui_workbench_layout_spec.spl` | **PASS (5/5)** | Existing Caret TUI layout regression |
| `test/02_integration/app/mcp_stdio_integration_spec.spl` | **PASS (16/16)** | Existing MCP stdio integration regression |
| `.claude/hooks/read_analysis_hint.shs --selftest` | **PASS** | Role-aware routing before window/line-count checks + `managed` deny + `.csm` + Windows path |
| `.claude/hooks/agent_routing.shs --selftest` | **PASS** | Legacy advisory routing + `SPIPE_MANAGED_SPAWN=1` least-privilege child spawn |
| `scripts/audit/direct-env-runtime-guard.shs --working` | **PASS** | Zero direct `rt_env_get`/`rt_process_run*` violations |
| `doc/06_spec` `*_spec.spl` layout guard | **PASS (0)** | Zero executable `.spl` files under `doc/06_spec` |

## 5. Wave 2 Parallel Execution (4 Disjoint Lanes, 2026-12-06)

| Parallel Lane | Role | Exclusive Files | Observed Result |
|---|---|---|---|
| **P1** | Domain & Buffer Reader Engineer | `src/lib/common/sdn/buffer_edit.spl`, `src/lib/nogc_sync_mut/spipe/domain_readers.spl`, `test/01_unit/lib/common/sdn/buffer_edit_spec.spl`, `test/01_unit/lib/nogc_sync_mut/spipe/domain_readers_spec.spl` | `buffer_edit_spec.spl` **PASS (7/7)**, `domain_readers_spec.spl` **PASS (7/7)** |
| **P2** | Provider Wire Adapter Engineer | `src/lib/nogc_sync_mut/spipe/provider_hook_adapters.spl`, `test/01_unit/lib/nogc_sync_mut/spipe/provider_hook_adapters_spec.spl` | `provider_hook_adapters_spec.spl` **PASS (10/10)** |
| **P3** | Caret Hook Bridge Engineer | `src/app/llm_caret/messaging/adapter/agent/hook_bridge.spl`, `src/app/llm_caret/observer/provider_adapters.spl`, `test/01_unit/app/llm_caret/observer/caret_spipe_hook_bridge_spec.spl` | `caret_spipe_hook_bridge_spec.spl` **PASS (3/3)** |
| **P4** | Inspect & SPipe MCP Integrator | `src/app/inspect/domain_dispatch.spl`, `src/app/inspect/main.spl`, `src/app/spipe_mcp/skill_enforce_tools.spl`, `src/app/spipe_mcp/main.spl`, `test/02_integration/app/spipe/skill_enforcement_wave2_spec.spl` | `skill_enforcement_wave2_spec.spl` **PASS (3/3)** |

Wave 2 regression & hygiene re-checks: `observer_live_spec.spl` **3/3 PASS**, `provider_skill_report_spec.spl` **4/4 PASS**, `skill_enforcement_cli_mcp_spec.spl` **4/4 PASS**, `skill_usage_enforcement_spec.spl` **9/9 PASS**, `direct-env-runtime-guard.shs --working` **PASS**, all `.spl` files `< 800` lines, `0` stubs, `0` `*_spec.spl` under `doc/06_spec`.
