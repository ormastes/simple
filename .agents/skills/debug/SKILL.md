---
name: debug
description: Diagnose and repair Simple compiler, bootstrap, build or executable failures using real artifacts, independent failure collection and focused regressions.
---

# Debug

Bug fix claims (see `doc/07_guide/infra/tracking/bug_fix_claims.md`): run `sh scripts/check/bug-claim.shs reap` before triage; request bug details with `show <bug_id> --intent for_fixing --session <id>` when you intend to fix (claims it atomically; exit 3 = held by another live session, pick another bug) or `--intent not_for_fixing` otherwise (read-only); heartbeat at least every 2 h (`heartbeat <bug_id> <session>`); finish with `done <bug_id> <session> <pr>` after the PR merges or `release <bug_id> <session>`; never fix a bug whose status is `fixing` under another session.

Read the [shared build collection policy](../../../doc/07_guide/tooling/bootstrap_failure_collection.md)
for continuation, diagnostic exceptions and finite repair budgets.

- Identify the actual producer, source revision, runtime, toolchain and first
  failing boundary. Preserve failed commands, logs, exit status and artifacts;
  a generic label is not proof of its root cause.
- Finish independently runnable modules/tests and group failures by cause.
  Delegate independent repairs to agents with explicit file/cache ownership;
  keep performance and correctness changes separate when requested.
- Reproduce the smallest real failing operation, repair its owner, and execute
  a meaningful regression. Reuse unchanged green evidence and compatible caches.
- Apply an already authorized diagnostic checker exception only in a separate
  recorded attempt with resource/progress monitoring. Keep failures visible and
  restore normal checks before admission or release.
- A new compiler must compile Hello World and run its output successfully before
  its dependent provisional phase. A linked binary alone is not sufficient.
- Stop a cause's repair loop at its declared budget; continue independent work.
  Report unresolved causes and exact resume inputs rather than repeating the
  same failing command or claiming completion from missing tests.

For LLVM boundaries use [LLVM debugging](../../../doc/07_guide/app/llm/llm_bootstrap_llvm_debugging.md).
For unstable native builds use [cache-preserving repairs](../../../.codex/skills/unstable-build-fixes/SKILL.md).

## Tracking v2 Applicability, Root Component, Work Kind, Estimates & Closure Policy (§10)

- **Classify before closing:** Every tracked work item (`bug`, `todo`, `feature`, `task`) uses v2 side tables (`*_classification`, `*_scope_selectors`, `*_acceptance`, `*_effort`, `*_acceptance_receipts`, `*_disposition`, `*_blockers`) with primary table widths frozen (`bugs` 10, `todos` 11, `features` 27, `tasks` 7).
- **Root applicability & confidence:** Classify root `applicability` (`common`, `platform_specific`, `multi_platform`, `configuration_specific`, `environment_specific`, `not_applicable`, `unknown`) and `confidence` (`unreviewed`, `candidate`, `reviewed`). Never treat unreviewed or shared-looking file paths as `reviewed` `common`; `reviewed` `common` requires non-empty `review_ref` and `root_owner_ref`.
- **Root component & work kind:** Assign a canonical 18-family `component_id` (`<family>` or `<family>.<child>`) and 16-value `work_kind` orthogonal to tracker kind.
- **Honest minute estimates (`unknown` allowed):** Effort uses minute triples (`low_min`, `likely_min`, `high_min`) per `metric` (`active`, `machine`, `lead`, `actual_*`) and `state` (`unknown`, `estimated`, `measured`, `not_applicable`). Keep numeric fields empty when `state` is `unknown` or `not_applicable`; never fabricate placeholder numbers.
- **Common one-lane closure policy (§9):** Fix closure (`fixed`, `completed`, `verified`) requires `confidence=reviewed`, non-`unknown` applicability, `>= 1` acceptance criterion, zero `fail` receipts, and valid passing receipts (`source_sha`, `evidence_ref`, `executed_count > 0`, `environment_id` for execution policies). Reviewed `common` closes globally on one eligible passing lane (`allowed_common_global`) while keeping other-OS release qualification gates independent. See `doc/07_guide/infra/tracking/tracking_acceptance_policy.md`.
