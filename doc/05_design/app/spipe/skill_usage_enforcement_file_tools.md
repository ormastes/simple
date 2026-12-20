# Design — SPipe Skill Usage Enforcement, Caret Runtime Evidence & Typed File Tools

**Date:** 2026-12-05
**Status:** Active (Implementation & Verification)
**Architecture:** [doc/04_architecture/app/spipe/skill_usage_enforcement_file_tools.md](../../../04_architecture/app/spipe/skill_usage_enforcement_file_tools.md)
**Requirements:** [skill_usage_enforcement.md](../../../02_requirements/feature/skill_usage_enforcement.md)
**NFR:** [nfr/skill_usage_enforcement.md](../../../02_requirements/nfr/skill_usage_enforcement.md)
**TUI/GUI Design:** [skill_usage_enforcement_file_tools_tui.md](skill_usage_enforcement_file_tools_tui.md)

## 1. Context & Layering Constraints

This design implements the 5 Dec 2026 decision proposal across the three existing owners (`Simple`, `SPipe`, `Caret`) while honoring repository layering:
- `src/lib/common/**` has zero host-I/O dependencies (`std.common.sdn.query` operates purely on `source: text`, `path: text`, `cursor: text`).
- `src/lib/nogc_sync_mut/spipe/**` never imports `src/app/**` (`testdb_reader_bridge.spl` translates pure exit codes/text/metadata from `simple test query`).
- `src/app/sdn/`, `src/app/inspect/`, `src/app/spipe_mcp/`, and `src/app/llm_caret/` own filesystem reads, CLI rendering, MCP dispatch, and UI state.
- All `.spl` modules stay strictly `< 800` lines; `src/app/llm_caret/workbench/gui_page.spl` avoids `Option<T>` generics per its existing module constraint.

## 2. Components & File Map

| Owner | Module / File | Responsibility |
|---|---|---|
| Policy SDN | `config/spipe/file_tool_policy.sdn` | Canonical versioned registry of `registered_stores`, `file_routes`, and `skill_rules`. |
| SPipe Registry | `src/lib/nogc_sync_mut/spipe/file_role_registry.spl` | Path normalization, store/compound/suffix/probe resolution, rule-conflict detection, policy-digest caching. |
| SPipe Hooks v1+v2 | `src/lib/nogc_sync_mut/spipe/hook_event.spl` | Preserves v1 (`spipe_hook_event`, `spipe_hook_render`, `spipe_hook_rules`), adds `kimi` & `antigravity` (`agy` != `gemini`), `child_start`/`child_stop`/`context_compact`, `HookEventV2`, `HookDecisionV2`. |
| SPipe Enforcer | `src/lib/nogc_sync_mut/spipe/skill_enforcement.spl` | `ChildAssignmentV2` bind/ack, role-first access evaluation (`managed`/`hook_guided`/`observe_only`), `DiagnosticAccessGrant`, `spipe_validate_obligation`, `spipe_doctor_skills`, `spipe_status_skills_tree`. |
| TestDB Bridge | `src/lib/nogc_sync_mut/spipe/testdb_reader_bridge.spl` | Pure adapter translating `test query` exit 0/1/2 into unified `SkillOperationReceiptV2` / `FileInspectResult` semantics (`NoRows` exit 1 -> `empty_completed`, `original_exit_code: 1`). |
| SPipe MCP & CLI | `src/app/spipe_mcp/main.spl` + `src/app/spipe_mcp/skill_enforce_tools.spl` | Exposes `spipe_hook_event_v2`, `spipe_skill_enforce`, `spipe_file_inspect`, `spipe_doctor_skills`, `spipe_status_skills` over MCP JSON-RPC & CLI. |
| Native SDN Query | `src/lib/common/sdn/query.spl` | `sdn_query_tables`, `sdn_query_schema`, `sdn_query_keys`, `sdn_query_get` (jq-like subset), `sdn_query_rows` (bounded `--eq`, `--columns`, `--limit`, `--cursor`, `stale_snapshot`), `file_inspect_render` (`table`/`json`/`jsonl`/`sdn`). |
| SDN CLI | `src/app/sdn/main.spl` | Native `tables`, `schema`, `keys`, `get`, `rows`, `next`, `check`, `to-json`, `fmt`, read-only `shell`, plus preserved `--log-mode=json` / `--plan-only` contracts. |
| Inspect CLI & Dispatch | `src/app/inspect/main.spl` + `src/app/cli/_CliMain/main_and_help.spl` | `simple inspect FILE [--format ...]` static front door across all registered Simple/SDN/MD/SHS/CSM/SMF/compound/fixture types; zero execution or reseal on open. |
| Caret Journal & UI | `src/app/llm_caret/observer/skill_enforcement_journal.spl`, `session_status.spl`, `workbench/tui_view.spl`, `workbench/gui_page.spl` | Bounded append-only journal (`256` events/run), idempotent replay, 4-axis tracking, generation-scoped attribution, coverage summary with unknowns in denominator, TUI/GUI inspector hooks. |
| Provider Shell Hooks | `.claude/hooks/read_analysis_hint.shs`, `.claude/hooks/agent_routing.shs` | Role-aware routing before line-count/window checks; `SPIPE_ENFORCE_MODE=managed|hook_guided|observe_only`; `SPIPE_MANAGED_SPAWN=1` least-privilege child binding. |

## 3. Data Model & Cursor Format

### `FileInspectResult` (`src/lib/common/sdn/query.spl`)
- `status`: `"completed"` | `"empty_completed"` | `"unsupported"` | `"invalid_query"` | `"stale_snapshot"` | `"denied"` | `"corrupt"` | `"unavailable"` | `"planned_only"`
- `kind`: e.g. `"sdn.table"`, `"sdn.map"`, `"sdn.seal"`, `"simple.source"`, `"simple.spec"`, `"shell.posix"`, `"markdown.skill"`
- `operation`: `"inspect"` | `"tables"` | `"schema"` | `"keys"` | `"get"` | `"rows"` | `"next"` | `"query_case_attempts"`
- `snapshot`: deterministic FNV-style 64-bit hex revision token over file bytes (`"snap-<hex>"`)
- `next_cursor`: `"<scope>|<snapshot>|<query_hash>|<next_offset>"` (or `""` when complete)
- `original_exit_code`: `0` for native reads, `1` preserved when TestDB `NoRows` translates to `empty_completed`.

### Precedence & Dialect Disambiguation (`file_role_registry.spl`)
1. Normalize path (`\` -> `/`, collapse `./`, fail closed on `..`). Check both `path` and `alias_target`.
2. **Registered store match**: `test_db.sdn`, `bug_db.sdn`, `doc/08_tracking/bug/db/*.sdn`, `feature_db.sdn`, `sdn_seal_policy.sdn`.
3. **Compound suffix match (longest first)**: `.snb.sdn`, `.ui.sdn`, `.sdn.fixture`, `.shs.sig`, `.spl.t`, `*_spec.spl`, `SKILL.md`.
4. **Ordinary suffix + bounded probe (<= 512 bytes)**:
   - `.shs`: if header starts with `#!/bin/sh` or `#!/usr/bin/env sh`, dialect = `posix_shell`; else `simple_shell`.
   - `.smf` / `.swbc` / `.sqlite` / binary bytes (`NUL` or non-text header on `.sdn`): static binary/corrupt diagnostic, never executed or downgraded.
   - `.spl.t`: fixture/zero-byte guard, never treated as Simple source.

## 4. Failure & Edge-Case Handling

| Scenario | Response |
|---|---|
| Corrupt SDN or binary file named `.sdn` | `status: "corrupt"` with parser error detail; never downgraded to plain text. |
| SDN mutated between `rows` and `next` | `snapshot` mismatch -> `status: "stale_snapshot"`, `returned: 0`, zero mixed rows. |
| Unbound child accesses protected store | `HookDecisionV2(decision: "deny", reason: "unbound_child", replacement_command: ...)`. |
| Conflicting required rules for `(file_role, intent)` | `HookDecisionV2(decision: "block_conflict", reason: "conflicting_rules: <id1>, <id2>")`. |
| Caller-submitted hook payload or `Restored` skill claims `Verified` | `evidence_source` stays `"diagnostic_hook"` / delivery `"Restored"`; `spipe_validate_obligation` & Caret journal reject elevation. |
| `planned_only` CLI output or manual self-attestation | Rejected by `spipe_validate_obligation`; Caret marks obligation pending/blocked, never `Verified`. |
