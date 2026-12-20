---
name: research
description: Run local + domain research for a feature. Search src/ and doc/ for related code, web search for external knowledge, generate requirement options, ask user to select. Self-sufficient — does not depend on any prior step.
---


## SPipe home routing

Reusable core lives at `{home}/.spipe` (`SPIPE_HOME`); private/local knowledge lives
at `{home}/spipe` (`SPIPE_WORKSPACE`). `{home}/spipe/common` links to core and project
`.spipe/common` routes through it. Keep private wiki, credentials, mounts, and
runtime state out of core. Preserve existing reversed layouts and pinned legacy
submodules until explicit migration; never overwrite an occupied route.
See `doc/07_guide/app/llm/spipe_local_knowledge_setup.md` for setup and ownership.
# Research — Self-Sufficient

Resolve exact feature-group plus longest-prefix layer-base knowledge through
`doc/00_llm_process/knowledge_registry.sdn` and retain its receipt. Kernel and
driver paths are always `mdsoc_only`.

**Self-sufficient.** Does not depend on any prior step or other LLM.

## Phase 1: Local Research

Search `src/` and `doc/` for related code, types, call chains, prior research, ADRs.
For broad lanes, record lower-model sidecars to use or merge, such as Codex
Spark, Claude Haiku, or Claude Sonnet, or mark `N/A`; require a
normal/highest-capability review before accepting final research/options.

Output: `doc/01_research/local/<feature>.md`

## Phase 2: Domain Research

Web search for external knowledge, papers, language design references, prior art.

Output: `doc/01_research/domain/<feature>.md`

## Phase 3: Requirement Options

Generate options with pros/cons/effort for user selection:
- Feature: `doc/02_requirements/feature/<feature>_options.md`
- NFR: `doc/02_requirements/nfr/<feature>_options.md`

## Phase 4: User Decision

Ask: **"Which feature option and NFR targets?"**

After selection:
- Remove unchosen files
- Write final: `doc/02_requirements/feature/<feature>.md` and `doc/02_requirements/nfr/<feature>.md`

## Multi-LLM Collaboration (optional)

If another LLM already did research, **extend it** — never overwrite.

## Rules

- NEVER skip local research — always check `src/` and `doc/` first
- Draft requirements are OPTIONS — user MUST select
- All code in `.spl` — no Python, no Bash

## Tracking v2 Applicability, Root Component, Work Kind, Estimates & Closure Policy (§10)

- **Classify before closing:** Every tracked work item (`bug`, `todo`, `feature`, `task`) uses v2 side tables (`*_classification`, `*_scope_selectors`, `*_acceptance`, `*_effort`, `*_acceptance_receipts`, `*_disposition`, `*_blockers`) with primary table widths frozen (`bugs` 10, `todos` 11, `features` 27, `tasks` 7).
- **Root applicability & confidence:** Classify root `applicability` (`common`, `platform_specific`, `multi_platform`, `configuration_specific`, `environment_specific`, `not_applicable`, `unknown`) and `confidence` (`unreviewed`, `candidate`, `reviewed`). Never treat unreviewed or shared-looking file paths as `reviewed` `common`; `reviewed` `common` requires non-empty `review_ref` and `root_owner_ref`.
- **Root component & work kind:** Assign a canonical 18-family `component_id` (`<family>` or `<family>.<child>`) and 16-value `work_kind` orthogonal to tracker kind.
- **Honest minute estimates (`unknown` allowed):** Effort uses minute triples (`low_min`, `likely_min`, `high_min`) per `metric` (`active`, `machine`, `lead`, `actual_*`) and `state` (`unknown`, `estimated`, `measured`, `not_applicable`). Keep numeric fields empty when `state` is `unknown` or `not_applicable`; never fabricate placeholder numbers.
- **Common one-lane closure policy (§9):** Fix closure (`fixed`, `completed`, `verified`) requires `confidence=reviewed`, non-`unknown` applicability, `>= 1` acceptance criterion, zero `fail` receipts, and valid passing receipts (`source_sha`, `evidence_ref`, `executed_count > 0`, `environment_id` for execution policies). Reviewed `common` closes globally on one eligible passing lane (`allowed_common_global`) while keeping other-OS release qualification gates independent. See `doc/07_guide/infra/tracking/tracking_acceptance_policy.md`.
