# Design Skill — Detail Design

## Prerequisites
| Artifact | Path | If missing |
|----------|------|-----------|
| Requirements | `doc/02_requirements/<domain>/<topic>/<feature>.md` | Run `/research` first |
| Architecture | `doc/04_architecture/<domain>/<topic>/<feature>.md` | Run `/arch` first |

## Workflow

1. Create detailed design: data structures, algorithms, module interactions, error handling
2. Output: `doc/05_design/<domain>/<topic>/<feature>.md`
3. Agent task breakdown: `doc/03_plan/agent_tasks/<feature>.md`

## Quality Check

1. Ask user: "Should design change?"
2. If yes, loop back

## Outputs
| Artifact | Location |
|----------|----------|
| Detail design | `doc/05_design/<domain>/<topic>/<feature>.md` |
| Agent tasks | `doc/03_plan/agent_tasks/<feature>.md` |

Broad-lane agent-task docs must list lower-model sidecar lanes or `N/A`, such
as Codex Spark, Claude Haiku, or Claude Sonnet for parallel exploration, plus
merge owner and final normal/highest-capability reviewer. Before those sidecars
start, the primary/best model defines the shared interface names, manual
`step("...")` flow helper names, setup/checker helper names, and placeholder
fail-fast helpers (`assert(false)` or `fail(...)`) that sidecars must target.
The final normal/highest-capability reviewer must accept the merged sidecar
design and generated-manual quality before implementation handoff.
If design changes workflow/tooling,
evidence wrappers, generated spec shape, or verification contracts, update the
matching `doc/07_guide`, `doc/06_spec`, `.codex/skills/`, `.agents/skills/`,
`.claude/skills/`, `.claude/agents/spipe/`, and `.gemini/commands/`
instructions before implementation handoff.

## Critical Rules

- Never design without approved architecture (`/arch`)
- If another LLM already created artifacts, review and extend — never overwrite

## Tracking v2 Applicability, Root Component, Work Kind, Estimates & Closure Policy (§10)

- **Classify before closing:** Every tracked work item (`bug`, `todo`, `feature`, `task`) uses v2 side tables (`*_classification`, `*_scope_selectors`, `*_acceptance`, `*_effort`, `*_acceptance_receipts`, `*_disposition`, `*_blockers`) with primary table widths frozen (`bugs` 10, `todos` 11, `features` 27, `tasks` 7).
- **Root applicability & confidence:** Classify root `applicability` (`common`, `platform_specific`, `multi_platform`, `configuration_specific`, `environment_specific`, `not_applicable`, `unknown`) and `confidence` (`unreviewed`, `candidate`, `reviewed`). Never treat unreviewed or shared-looking file paths as `reviewed` `common`; `reviewed` `common` requires non-empty `review_ref` and `root_owner_ref`.
- **Root component & work kind:** Assign a canonical 18-family `component_id` (`<family>` or `<family>.<child>`) and 16-value `work_kind` orthogonal to tracker kind.
- **Honest minute estimates (`unknown` allowed):** Effort uses minute triples (`low_min`, `likely_min`, `high_min`) per `metric` (`active`, `machine`, `lead`, `actual_*`) and `state` (`unknown`, `estimated`, `measured`, `not_applicable`). Keep numeric fields empty when `state` is `unknown` or `not_applicable`; never fabricate placeholder numbers.
- **Common one-lane closure policy (§9):** Fix closure (`fixed`, `completed`, `verified`) requires `confidence=reviewed`, non-`unknown` applicability, `>= 1` acceptance criterion, zero `fail` receipts, and valid passing receipts (`source_sha`, `evidence_ref`, `executed_count > 0`, `environment_id` for execution policies). Reviewed `common` closes globally on one eligible passing lane (`allowed_common_global`) while keeping other-OS release qualification gates independent. See `doc/07_guide/infra/tracking/tracking_acceptance_policy.md`.
