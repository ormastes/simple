---
name: research
description: "Codex research skill (Step 2 in cooperative pipeline). Forked parallel research: spawn multiple research threads, generate requirement options with pros/cons/effort, user selection workflow. Self-sufficient — does local + domain research if prior steps missing."
---

# Research — Codex (Cooperative Step 2)

**Cooperative Phase:** Step 2 — Research & Requirement Options
**Self-sufficient.** Does local + domain research if Step 1 (Claude local research) was skipped. Does not depend on any prior step or other LLM.

## Tools

- **Simple MCP** — query codebase structure, module graph
- **Simple LSP MCP** — symbol lookup, go-to-definition, references
- **Context7 MCP** — external library documentation
- **Playwright CLI** — web research for domain knowledge, papers, prior art

## Phase 1: Local Research

Before repository research, locate common SPipe through the shared locator when
available. The target order is `SPIPE_HOME`, the project's configured common
route, `{home}/.spipe`, `{home}/spipe/common`, then legacy `.spipe/spipe` compatibility.
Load applicable common and authorized scope `skills/`, the ownership/setup
guides, and `wiki/index.md` before selecting leaves. A path is not authorization;
do not probe denied scopes or recursively scan every wiki. If common cannot be
located, report the setup error rather than silently skipping SPipe guidance.

Resolve the exact feature and planned source paths through
`doc/00_llm_process/knowledge_registry.sdn`. Retain exact feature-group and
longest-prefix layer-base selection in `.spipe/<feature>/knowledge_selection.sdn`.
Missing/ambiguous routes are research gaps; kernel/drivers are `mdsoc_only`.

Search `src/` and `doc/` for related code, types, call chains, prior research, ADRs.

- Use forked parallel threads: one for `src/compiler/`, one for `src/lib/`, one for `doc/`
- For broad lanes, record lower-model sidecars to use or merge, such as Codex
  Spark, Claude Haiku, or Claude Sonnet, or mark `N/A`; require a
  normal/highest-capability review before accepting final research/options
- Merge findings into a single local research document

Output: `doc/01_research/local/<feature>.md`

## Phase 2: Domain Research

Web search for external knowledge, papers, language design references, prior art.

- Spawn parallel research threads per sub-topic (e.g., type system, optimization, runtime)
- Each thread produces a summary with citations
- Merge into domain research document

Output: `doc/01_research/domain/<feature>.md`

## Phase 3: Requirement Options

Generate 2-4 options per feature requirement, each with:
- **Description** — what the option does
- **Pros** — benefits, alignment with existing architecture
- **Cons** — risks, complexity, breaking changes
- **Effort** — T-shirt size (S/M/L/XL) with estimated file count

Output:
- Feature options: `doc/02_requirements/feature/<feature>_options.md`
- NFR options: `doc/02_requirements/nfr/<feature>_options.md`

## Phase 4: User Decision

Ask: **"Which feature option and NFR targets do you want?"**

After selection:
- Remove unchosen option files
- Write final requirements:
  - `doc/02_requirements/feature/<feature>.md`
  - `doc/02_requirements/nfr/<feature>.md`

## Forked Parallel Research Pattern (Codex Strength)

Codex excels at forked parallel research. When investigating a feature:

1. **Fork** — identify 3-5 independent research threads
2. **Execute** — run each thread in parallel (local code search, web search, doc scan), using lower-model sidecars for broad lanes when available
3. **Merge** — combine findings, resolve contradictions, synthesize
4. **Review** — have the normal/highest-capability model check contradictions and coverage
5. **Rank** — order options by feasibility and alignment with existing codebase

## Multi-LLM Collaboration

- If Claude (Step 1) already produced `doc/01_research/local/<feature>.md`, **extend it** — never overwrite
- If skipping to Step 2 directly, do all research phases yourself
- Tag Codex-produced artifacts with `<!-- codex-research -->` comment

## Artifacts Produced

| Artifact | Path |
|----------|------|
| Local research | `doc/01_research/local/<feature>.md` |
| Domain research | `doc/01_research/domain/<feature>.md` |
| Feature options | `doc/02_requirements/feature/<feature>_options.md` |
| NFR options | `doc/02_requirements/nfr/<feature>_options.md` |
| Final feature req | `doc/02_requirements/feature/<feature>.md` |
| Final NFR | `doc/02_requirements/nfr/<feature>.md` |

## Rules

- NEVER skip local research — always check `src/` and `doc/` first
- Draft requirements are OPTIONS — user MUST select
- All code examples in `.spl` — no Python, no Bash
- Generics use `<>` for type parameters — `Option<T>`, `Result<T, E>`; arrays use `[]` like `[i64]`
- NO inheritance — use composition, traits, mixins
- Use `Result<T, E>` + `?` for error handling (no try/catch/throw)

## Tracking v2 Applicability, Root Component, Work Kind, Estimates & Closure Policy (§10)

- **Classify before closing:** Every tracked work item (`bug`, `todo`, `feature`, `task`) uses v2 side tables (`*_classification`, `*_scope_selectors`, `*_acceptance`, `*_effort`, `*_acceptance_receipts`, `*_disposition`, `*_blockers`) with primary table widths frozen (`bugs` 10, `todos` 11, `features` 27, `tasks` 7).
- **Root applicability & confidence:** Classify root `applicability` (`common`, `platform_specific`, `multi_platform`, `configuration_specific`, `environment_specific`, `not_applicable`, `unknown`) and `confidence` (`unreviewed`, `candidate`, `reviewed`). Never treat unreviewed or shared-looking file paths as `reviewed` `common`; `reviewed` `common` requires non-empty `review_ref` and `root_owner_ref`.
- **Root component & work kind:** Assign a canonical 18-family `component_id` (`<family>` or `<family>.<child>`) and 16-value `work_kind` orthogonal to tracker kind.
- **Honest minute estimates (`unknown` allowed):** Effort uses minute triples (`low_min`, `likely_min`, `high_min`) per `metric` (`active`, `machine`, `lead`, `actual_*`) and `state` (`unknown`, `estimated`, `measured`, `not_applicable`). Keep numeric fields empty when `state` is `unknown` or `not_applicable`; never fabricate placeholder numbers.
- **Common one-lane closure policy (§9):** Fix closure (`fixed`, `completed`, `verified`) requires `confidence=reviewed`, non-`unknown` applicability, `>= 1` acceptance criterion, zero `fail` receipts, and valid passing receipts (`source_sha`, `evidence_ref`, `executed_count > 0`, `environment_id` for execution policies). Reviewed `common` closes globally on one eligible passing lane (`allowed_common_global`) while keeping other-OS release qualification gates independent. See `doc/07_guide/infra/tracking/tracking_acceptance_policy.md`.
