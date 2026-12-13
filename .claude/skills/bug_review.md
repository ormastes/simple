---
name: bug_review
description: Unified bug tracking — list, view, triage, fix from GitHub Issues + Jira. Routes to bug sub-skills.
---

# Bug Review Skill — Dispatcher

Unified bug tracking across GitHub Issues and Jira with AI-powered triage and fix.

## Usage

```
/bug_review <command> [args]
```

## Commands

| Command | Example | Description |
|---------|---------|-------------|
| `setup` | `/bug_review setup` | Setup bug tracking integration |
| `list` | `/bug_review list` | List bugs from all sources |
| `view <id>` | `/bug_review view gh#42` | View bug details |
| `search <query>` | `/bug_review search crash` | Search bugs |
| `triage` | `/bug_review triage` | AI-powered bug classification |
| `fix <id>` | `/bug_review fix gh#42` | Analyze bug + propose code fix |
| `triage loop` | `/bug_review triage loop` | Start periodic triage (every 4h) |

## Dispatch Logic

Argument: `$ARGUMENTS`

### Route

**`setup`:**
Read `tools/claude-plugin/repo-and-pull-req/skills/bug_setup/SKILL.md` and follow.

**`list`:**
Run `bin/bug list` with any extra flags passed through.

**`view <id>`:**
Run `bin/bug view <id>`.

**`search <query>`:**
Run `bin/bug search <query>`.

**`triage`:**
Read and follow `tools/claude-plugin/repo-and-pull-req/skills/bug_review/SKILL.md` (AI-powered analysis).

**`fix <id>`:**
Read and follow `tools/claude-plugin/repo-and-pull-req/skills/bug_fix/SKILL.md`.

**`triage loop`:**
Start scheduled triage: `/schedule 4h /bug_review triage`

## Prerequisite Checks

- `bin/bug version` — CLI available
- For GitHub: `gh auth status`
- For Jira: `bin/jira auth status` (optional)

## Integration

| Skill | When Used |
|-------|-----------|
| `/repo_and_pull_req push` | After fixing a bug, create PR |
| `/repo_and_pull_req review` | Review the fix PR |

## Bug fix claims

Before fixing a tracked bug-DB bug (not GitHub/Jira issues): Bug fix claims (see `doc/07_guide/infra/tracking/bug_fix_claims.md`): run `sh scripts/check/bug-claim.shs reap` before triage; request bug details with `show <bug_id> --intent for_fixing --session <id>` when you intend to fix (claims it atomically; exit 3 = held by another live session, pick another bug) or `--intent not_for_fixing` otherwise (read-only); heartbeat at least every 2 h (`heartbeat <bug_id> <session>`); finish with `done <bug_id> <session> <pr>` after the PR merges or `release <bug_id> <session>`; never fix a bug whose status is `fixing` under another session.

## Tracking v2 Applicability, Root Component, Work Kind, Estimates & Closure Policy (§10)

- **Classify before closing:** Every tracked work item (`bug`, `todo`, `feature`, `task`) uses v2 side tables (`*_classification`, `*_scope_selectors`, `*_acceptance`, `*_effort`, `*_acceptance_receipts`, `*_disposition`, `*_blockers`) with primary table widths frozen (`bugs` 10, `todos` 11, `features` 27, `tasks` 7).
- **Root applicability & confidence:** Classify root `applicability` (`common`, `platform_specific`, `multi_platform`, `configuration_specific`, `environment_specific`, `not_applicable`, `unknown`) and `confidence` (`unreviewed`, `candidate`, `reviewed`). Never treat unreviewed or shared-looking file paths as `reviewed` `common`; `reviewed` `common` requires non-empty `review_ref` and `root_owner_ref`.
- **Root component & work kind:** Assign a canonical 18-family `component_id` (`<family>` or `<family>.<child>`) and 16-value `work_kind` orthogonal to tracker kind.
- **Honest minute estimates (`unknown` allowed):** Effort uses minute triples (`low_min`, `likely_min`, `high_min`) per `metric` (`active`, `machine`, `lead`, `actual_*`) and `state` (`unknown`, `estimated`, `measured`, `not_applicable`). Keep numeric fields empty when `state` is `unknown` or `not_applicable`; never fabricate placeholder numbers.
- **Common one-lane closure policy (§9):** Fix closure (`fixed`, `completed`, `verified`) requires `confidence=reviewed`, non-`unknown` applicability, `>= 1` acceptance criterion, zero `fail` receipts, and valid passing receipts (`source_sha`, `evidence_ref`, `executed_count > 0`, `environment_id` for execution policies). Reviewed `common` closes globally on one eligible passing lane (`allowed_common_global`) while keeping other-OS release qualification gates independent. See `doc/07_guide/infra/tracking/tracking_acceptance_policy.md`.
