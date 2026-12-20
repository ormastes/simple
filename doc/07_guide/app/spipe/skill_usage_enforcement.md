# SPipe Skill Usage Enforcement & Typed File Tools Guide

**Status:** Active (`release/1.0.0`)
**Architecture:** [skill_usage_enforcement_file_tools.md](../../../04_architecture/app/spipe/skill_usage_enforcement_file_tools.md)

## Quick Commands

| Task | Command |
|---|---|
| Discover kind & next commands | `simple inspect <file> --format json` |
| List SDN tables | `simple sdn tables <file> --format json` |
| Inspect SDN table schema | `simple sdn schema <file> <table>` |
| Query SDN rows | `simple sdn rows <file> <table> --eq <col> <val> --columns c1,c2 --limit 20 --format json` |
| Continue SDN pagination | `simple sdn next <file> <table> --cursor <token> --format json` |
| Query SDN map/list | `simple sdn get <file> '.build.targets[0]' --format json` |
| Read-only SDN shell | `simple sdn shell <file>` |
| Read-only TestDB attempts | `bin/simple test query '<path>::<case>' --limit 20 --format table` |
| Provider skill doctor | `spipe doctor skills --provider claude --exercise-child` |
| Run skill status tree | `spipe status skills --run <run_id> --tree` |
| Provider capability matrix | `spipe_provider_matrix` (MCP) / `spipe_mcp provider-matrix` (CLI) |
| Versioned buffer excerpt & patch preview | `spipe_buffer_excerpt`, `spipe_buffer_patch_preview` (MCP) / `buffer-excerpt`, `buffer-patch-preview` (CLI) |

## Wave 2 Domain Readers (`simple inspect`)

`simple inspect <file>` statically inspects `.snb.sdn`, `.ui.sdn`, `.sdnstream` (flags incomplete trailing records as `pending`), `.spipe`, `.feature`, `.csm` (verifies `EMPTY_VALID` / `OK` / `CORRUPT` / `POLICY_MISMATCH` against `config/check/sdn_seal_policy.sdn` without resealing), `.sui`, `.simple-theme`, `.cmm`, `.t32`, `.lean`, `.tla`, `.vhd`, `rules.sdl`, `.byl`, `.saml`, and `.smf` headers without executing or modifying any file.

## Policy & Hook Enforcement Modes

Policy lives in `config/spipe/file_tool_policy.sdn`. Provider hooks in `.claude/hooks/read_analysis_hint.shs` and `.claude/hooks/agent_routing.shs` resolve file roles **before** line-count or window checks:

- `SPIPE_ENFORCE_MODE=managed`: denies raw `Read` of protected stores (`test_db.sdn`, `bug_db.sdn`, `feature_db.sdn`) and prints the copyable one-shot replacement command.
- `SPIPE_ENFORCE_MODE=hook_guided` (default): emits an advisory hint naming the typed command.
- `SPIPE_ENFORCE_MODE=observe_only`: diagnostic observation only.
- `SPIPE_MANAGED_SPAWN=1`: preserves least-privilege subagent types instead of widening `Bash` to `general-purpose`, and injects `<spipe_skill_assignment ...>` into the child prompt.

## Caret "Skills & File Tools" Inspector

Caret's `SkillEnforcementJournal` (`src/app/llm_caret/observer/skill_enforcement_journal.spl`) tracks Assignment, Delivery (`Preloaded`/`Bound`/`Delivered`/`Restored`/`Unknown`), Observed invocation, and Verified execution separately. Only `evidence_source == "trusted_reader"` results verify an obligation; `Restored` skills, diagnostic hook payloads, and pane text never elevate to `Verified`.
