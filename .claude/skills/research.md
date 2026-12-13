# Research Skill (Claude) — Step 1: Local + Domain Research

See `lib/research_common.md` for shared format and templates.

## Cooperative Phase
**Step 1 of 5** in multi-LLM cooperative pipeline.
- Solo mode: Full research (local + domain + requirements)
- Cooperative mode: Local research + domain research, then hand off to `/research_codex` (Step 2)

**Always capture the user's original request verbatim in the research doc under `## User Request`.**

## Local Implementation Research

### Tools
- **Simple MCP:** `bin/simple query workspace-symbols`, `bin/simple query references`, `bin/simple query hover`
- **LSP Plugin:** `bin/simple query definition`, `bin/simple query completions`, `bin/simple query call-hierarchy`
- **Obsidian CLI:** Search `doc/` vault for existing research/design/requirement docs

### Agent Team
Spawn parallel agents:
- **Agent 1:** Source code exploration via MCP + LSP (search `src/`)
- **Agent 2:** Doc exploration via Obsidian CLI (search `doc/`)
- For broad lanes, prefer lower-model sidecars such as Codex Spark, Claude
  Haiku, or Claude Sonnet, or mark sidecars `N/A`
- Merge sidecar results into the research summary, then require a
  normal/highest-capability review before accepting final research/options

### Output
- `doc/01_research/<domain>/<topic>/<feature>.md`

## Domain Research

### Tools
- **Web Search:** Search for external references, API docs, papers
- **Obsidian CLI:** Search existing `doc/01_research/` for prior work

### Workflow
1. Search existing research docs for prior analysis
2. Web search for external knowledge
3. Synthesize into research document

### Output
- `doc/01_research/<domain>/<topic>/<feature>.md`

## Requirement Samples

Generate draft requirement options:
- Feature requirements -> `doc/02_requirements/<domain>/<topic>/<feature>_draft.md`
- NFR requirements -> `doc/02_requirements/nfr/<feature>_draft.md`

## Handoff
Pass research results to `/research_codex` (Step 2) or proceed to `/arch` (solo mode).

## Tracking v2 Applicability, Root Component, Work Kind, Estimates & Closure Policy (§10)

- **Classify before closing:** Every tracked work item (`bug`, `todo`, `feature`, `task`) uses v2 side tables (`*_classification`, `*_scope_selectors`, `*_acceptance`, `*_effort`, `*_acceptance_receipts`, `*_disposition`, `*_blockers`) with primary table widths frozen (`bugs` 10, `todos` 11, `features` 27, `tasks` 7).
- **Root applicability & confidence:** Classify root `applicability` (`common`, `platform_specific`, `multi_platform`, `configuration_specific`, `environment_specific`, `not_applicable`, `unknown`) and `confidence` (`unreviewed`, `candidate`, `reviewed`). Never treat unreviewed or shared-looking file paths as `reviewed` `common`; `reviewed` `common` requires non-empty `review_ref` and `root_owner_ref`.
- **Root component & work kind:** Assign a canonical 18-family `component_id` (`<family>` or `<family>.<child>`) and 16-value `work_kind` orthogonal to tracker kind.
- **Honest minute estimates (`unknown` allowed):** Effort uses minute triples (`low_min`, `likely_min`, `high_min`) per `metric` (`active`, `machine`, `lead`, `actual_*`) and `state` (`unknown`, `estimated`, `measured`, `not_applicable`). Keep numeric fields empty when `state` is `unknown` or `not_applicable`; never fabricate placeholder numbers.
- **Common one-lane closure policy (§9):** Fix closure (`fixed`, `completed`, `verified`) requires `confidence=reviewed`, non-`unknown` applicability, `>= 1` acceptance criterion, zero `fail` receipts, and valid passing receipts (`source_sha`, `evidence_ref`, `executed_count > 0`, `environment_id` for execution policies). Reviewed `common` closes globally on one eligible passing lane (`allowed_common_global`) while keeping other-OS release qualification gates independent. See `doc/07_guide/infra/tracking/tracking_acceptance_policy.md`.
