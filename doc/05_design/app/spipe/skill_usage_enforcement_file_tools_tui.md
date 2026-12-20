# TUI & GUI Design — Caret "Skills & File Tools" Inspector

**Date:** 2026-12-05
**Status:** Active
**Parent Design:** [skill_usage_enforcement_file_tools.md](skill_usage_enforcement_file_tools.md)

## 1. Layout & Visual Projection

Caret adds a **Skills & file tools** inspector summary to the active session view and status bar, backed by `SkillEnforcementJournal` (`src/app/llm_caret/observer/skill_enforcement_journal.spl`) and mirrored by `spipe status skills --run RUN --tree`.

### TUI Box-Drawing Mockup

```text
+----------------------------------------------------------------------------------+
| Skills & file tools  [run: r-100]  [scope: current_attempts]  [coverage: 1/4]   |
+----------------------------------------------------------------------------------+
| Agent & module             | Skill                 | Delivery   | Latest / Mode  |
|----------------------------+-----------------------+------------+----------------|
| Main · claude · verify     | verify                | Preloaded  | Pending        |
|                            |                       |            | HookGuided     |
| ↳ codex · TestDB           | testdb-readonly-query | Bound(a=2) | Verified(s=18) |
|                            |                       |            | Managed        |
| ↳ kimi · build scripts     | script-navigation     | Delivered  | Blocked        |
|                            |                       |            | HookGuided     |
| ↳ agy · docs               | markdown-navigation   | Unknown    | Unknown        |
|                            |                       |            | ObserveOnly    |
+----------------------------------------------------------------------------------+
| Summary: required=4 verified=1 pending=1 blocked=1 unknown=1 dup_ignored=0       |
| Debug[kimi]: shs_dialect_lacks_references -> use: simple inspect scripts/a.shs   |
+----------------------------------------------------------------------------------+
```

## 2. Invariants & GUI Rules

1. **Four independent axes**: `Assignment` (required vs optional), `Delivery` (`Preloaded`, `Bound`, `Delivered`, `Restored`, `Unknown`), `Observed` (`invocation_id`), and `Verified` (`evidence_source == "trusted_reader"`).
2. **Unknowns stay in the denominator**: Coverage is `verified_count / required_count`, where `Unknown` rows remain in `required_count`.
3. **`Restored` is visible, never `Verified`**: Restored context after compaction renders `Delivery: Restored` and keeps `Latest: Pending` until a fresh `trusted_reader` operation runs on the current generation.
4. **GUI HTML parity (`gui_page.spl`)**: Renders an accessible `<section class='skills-inspector' aria-label='Skills and file tools'>` summary block with explicit text + state badge + copyable replacement command when blocked, using concrete lookup structs (no `Option<T>`).
5. **Non-breaking workbench status**: Existing compact `Focus: ... Status: ...` line in `tui_view.spl` appends skill enforcement summary cleanly via `session_skill_enforcement_text(view)` only when journal entries exist for the session, keeping existing layout tests intact when the journal is empty.
