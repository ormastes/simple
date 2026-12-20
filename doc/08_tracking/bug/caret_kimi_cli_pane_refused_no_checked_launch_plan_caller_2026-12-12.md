# Kimi CLI panes are refused because build_checked_agent_launch_plan_v1 has no product caller

Status: SUPERSEDED (migrated to https://github.com/ormastes/simple-caret-suite/blob/f13b8e11639c04602083e9b465e0b6649f94ac7c/doc/08_tracking/bug/db/caret_kimi_cli_pane_refused_no_checked_launch_plan_caller_2026-12-12.sdn)
Date: 2026-12-12

## Symptom

Kimi CLI panes are refused. The mode they need is produced only by
`build_checked_agent_launch_plan_v1` (`src/app/llm_caret/agent_plan.spl`), and
no product code calls it: `git grep` over `src/` finds the definition and its
export only.

## Acceptance

A product launch path calls the checked builder and a Kimi pane launches. No
spec yet.
