# Opening Simple Files Through the Right Tool (TLDR)

**Purpose:** Decision proposal (5 Dec 2026) for routing Simple files through typed readers (`simple inspect`, `simple sdn`, LSP/MCP), enforcing skill usage via SPipe, and displaying verified runtime evidence in Caret.

## Core Architecture (3 Owners)

- **Simple** — identifies file roles/formats and runs typed readers (`simple inspect`, `simple sdn`, `bin/simple test query`, LSP/MCP).
- **SPipe** — resolves required skills and file policy, binds main/child attempts, and mediates access in three modes: **managed**, **hook-guided**, or **observe-only**.
- **Caret** — displays **Skills & file tools** status per agent, attempt, module, and skill, keeping assignment, delivery, observation, and verified execution distinct.

## Hot-Path, Caching & Performance Targets

- **Targets:** p95 <=5 ms warm in-process policy resolution; <=25 ms warm local broker/IPC overhead (excluding reader work); <=250 ms from receipt to visible local Caret update.
- **Hot-path rules:** Put role-aware routing before line-count checks; avoid source-tree walks or full-file line counts in policy decisions; normal compiles outside agent sessions make zero new calls to SPipe or the reader registry.
- **Caching & invalidation:** Cache registry rules per policy digest; bind query cursors and buffer edits to store revision/snapshot or document version; invalidate cached provider qualification on client, policy, or sandbox changes.

## Delivery Order

1. **TestDB pilot:** Adapt read-only case query, version SPipe hook events (`v2`) with child binding, and add Caret timeline row/summary.
2. **Full SDN reader:** Add `inspect`, `tables`, `schema`, `keys/get`, bounded `rows/next`, CLI shell, and matching MCP calls.
3. **Editor & compound types:** Versioned LSP excerpts/edits, Markdown outline, POSIX/Simple `.shs` dialect handling, `.snb.sdn` / `.ui.sdn`, no-execution-on-open.
4. **Provider qualification:** Qualify Claude Code, Codex, Antigravity (`agy`), and Kimi Code with `spipe doctor skills --provider PROVIDER --exercise-child`.
5. **Expand registry & editors:** Incrementally register remaining formats with fixtures and domain-owner mutation APIs.

## Open Next

- Full decision proposal: [skill_usage_enforcement_file_tools.md](skill_usage_enforcement_file_tools.md)
- SPipe hook model & dispatch: `src/lib/nogc_sync_mut/spipe/hook_event.spl`, `src/app/spipe_mcp/main.spl`
- SDN & TestDB CLIs: `src/app/sdn/main.spl`, `src/app/test_runner_new/test_query_cli.spl`
- Caret session contract: `src/app/llm_caret/workbench/session_contract.spl`
