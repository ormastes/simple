# Agent Task Plan: Simple Tracking Database v2

**Date:** 2026-12-13
**Feature ID:** `tracking_database_v2`
**Sidecar Lanes:** Multi-subagent parallel execution (Subagent A: Core Library/CLI/Tests; Subagent B: Canonical Specs, Guides & Mirrored Repo Skills; Subagent C: Unit/System Verification — or `N/A` for unused slices)
**Merge Owner:** `work/tracking-database-v2-20261213` coordinator session
**Final Reviewer:** Carbon / highest-capability exact-head review pass (`gh pr diff` + `gh pr review` + full check suite)

---

## Lanes

| Lane | Scope | Status | Owner |
|---|---|---|---|
| L1 | Pure Domain Taxonomy & §9 Closure Policy (`src/lib/common/database/tracking_taxonomy.spl`, `tracking_policy_v2.spl`) | Implemented | Subagent A / Primary |
| L2 | SDN Side-Table Codecs, Shards, Locked `.csm` Byte-Preserving Persistence (`src/lib/nogc_sync_mut/database/{tracking_v2_tables,tracking_classification,bug,todo,feature,task}.spl`, unit manifests) | Implemented | Subagent A / Primary |
| L3 | Canonical Specs, §9/§10 Policy Guide, Pipeline Docs, Tracking READMEs, Claim Guides & Mirrored Repo Skills (`AGENTS.md`, `GEMINI.md`, `.agents/`, `.codex/`, `.claude/`, `.gemini/`) | In Progress | Subagent B (Canonical Docs & Skills) |
| L4 | Canonical CLI & Report Integration (`simple tracking list\|show\|classify\|estimate\|acceptance\|verify\|close\|stats\|migration`, `bug-gen`, `todo-gen`, `feature-gen`) | Planned / Subagent A | Subagent A / Coordinator |
| L5 | Unit, System SPipe, `spipe-docgen` Manual, Link/TOML/Guard Audits, Final Carbon Review & PR Land | Pending | Coordinator / Carbon Reviewer |
