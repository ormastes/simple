# System Test Plan: SPipe Skill Usage Enforcement & Typed File Tools

**Date:** 2026-12-05
**Status:** Active
**Requirements:** [skill_usage_enforcement.md](../../02_requirements/feature/skill_usage_enforcement.md)
**System Spec:** [skill_usage_enforcement_spec.spl](../../../test/03_system/app/spipe/feature/skill_usage_enforcement_spec.spl)
**Generated Manual:** [skill_usage_enforcement_spec.md](../../06_spec/03_system/app/spipe/feature/skill_usage_enforcement_spec.md)

## 1. Requirement-to-Test Traceability

| Requirement | Unit / Integration Coverage | System SSpec Scenario (`skill_usage_enforcement_spec.spl`) |
|---|---|---|
| `REQ-SUE-001` | `skill_enforcement_spec.spl`, `skill_enforcement_cli_mcp_spec.spl` | Scenario 1: Delegated TestDB lookup resolves role, skill, and child-only credit |
| `REQ-SUE-002` | `file_role_registry_spec.spl` | Scenario 3 & 8: Role precedence, alias retention, conflict block, compound/fixture classification |
| `REQ-SUE-003` | `skill_enforcement_spec.spl`, `read_analysis_hint.shs --selftest` | Scenario 3: Short 3-line DB, windowed read, and alias all deny raw access in managed mode |
| `REQ-SUE-004` | `hook_event_spec.spl` | Scenario 2 & 4: Unique `invocation_id`, `kimi`/`agy` rules, `diagnostic_hook` non-elevation |
| `REQ-SUE-005` | `skill_enforcement_spec.spl`, `agent_routing.shs --selftest` | Scenario 1 & 4: Bound child acknowledgment & least-privilege spawn |
| `REQ-SUE-006` | `skill_enforcement_spec.spl` | Scenario 3: Managed deny + one-shot command; diagnostic grant non-satisfaction |
| `REQ-SUE-007` | `skill_enforcement_spec.spl` | Scenario 5: `planned_only` exit 0 & manual self-report rejected; empty query distinguished |
| `REQ-SUE-008` | `sdn_query_spec.spl`, `skill_enforcement_cli_mcp_spec.spl` | Scenario 7: Worked `sdn_seal_policy.sdn` oracle, cursor pagination, mid-pagination mutation -> `stale_snapshot` |
| `REQ-SUE-009` | `file_role_registry_spec.spl`, `skill_enforcement_cli_mcp_spec.spl` | Scenario 6 & 8: Static `.snb.sdn`, `.ui.sdn`, POSIX `.shs`, `.sdn.fixture`, corrupt `.sdn`, buffer version mismatch |
| `REQ-SUE-010` | `skill_enforcement_cli_mcp_spec.spl`, `test_query_cli_spec.spl` | Scenario 5: TestDB `NoRows` (exit 1) -> `empty_completed` preserving `original_exit_code: 1` |
| `REQ-SUE-011` | `skill_enforcement_journal_spec.spl`, `observer_live_spec.spl` | Scenario 2 & 9: Caret detach/reconnect, out-of-order/duplicate replay, unknowns in denominator, no pane attribution |
| `REQ-SUE-012` | `skill_enforcement_spec.spl`, `skill_enforcement_cli_mcp_spec.spl` | Scenario 1 & 4: `spipe doctor skills` & `spipe status skills --tree` |

## 2. Verification Commands

- Sequential unit, integration, and system SSpec runs via `D:\t\cargo-target-script-perf\release\simple.exe test <spec> --mode=interpreter`
- Regression runs: `test_query_cli_spec.spl`, `sdn_log_modes_spec.spl`, `observer_live_spec.spl`, `provider_skill_report_spec.spl`, `tui_workbench_layout_spec.spl`, `mcp_stdio_integration_spec.spl`
- Hook selftests: `sh .claude/hooks/read_analysis_hint.shs --selftest` and `sh .claude/hooks/agent_routing.shs --selftest`
- Audits: `sh scripts/audit/direct-env-runtime-guard.shs --working` and `0` `*_spec.spl` under `doc/06_spec`.
