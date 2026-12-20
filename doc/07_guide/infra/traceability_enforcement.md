# Traceability Enforcement & Caret Traceability View Guide

**Applies to:** `release/1.0.0` (`simple.trace-policy/v1`, `simple.spipe-artifact-ensure/v1`)
**Designs:**
- [traceability_enforcement_v2.md](../../05_design/infra/traceability_enforcement_v2.md)
- [caret_traceability_view_v2.md](../../05_design/app/llm_caret/caret_traceability_view_v2.md)

## 1. Allocating IDs & Documents (`spipe artifact ensure`)

Never invent `REQ-*` IDs or create a second canonical design/requirement document manually:

```sh
bin/simple run src/app/spipe/main.spl -- artifact ensure \
  --feature queue_ctrl --kind requirement --owner agt-1 \
  --purpose "reset idle" --request-key key-q1 --ns QUEUE --mode online
```

- Retrying the same `(feature, kind, request_key)` returns `status: "existing"` with the same ID and anchor.
- Offline agents use `--mode leased` or `--mode provisional` (`PROV-*`), then settle before landing via `spipe artifact settle --id PROV-...`.

## 2. Structural Traceability Checks

```sh
sh scripts/check/trace-enforce-gate.shs --range origin/release/1.0.0..HEAD
sh scripts/check/trace-enforce-gate.shs --staged
sh scripts/check/trace-enforce-gate.shs --worktree
sh scripts/check/trace-enforce-gate.shs --selftest
```

The fast CI gate checks the PR endpoint range or the merge queue's combined Git
candidate. It rejects executable `*_spec.spl` under `doc/06_spec/`, unsettled
provisional declarations, and deleted or renamed files still referenced by the
candidate's trace declarations. Update the references in the same change as a
rename. Exit `1` reports a rule violation. Exit `2` reports missing inputs or an
incomplete scan. Unrelated source changes exit at path triage without reading
documents.

`scv trace-gate [--freeze] <paths...>` invokes the typed Carbon evaluator. The
shell gate above covers structural rules. Complete qualification also requires
resolved scenario coverage, admitted execution evidence, and formal writer
coverage where policy requires it.

`sh scripts/check/bench-trace-enforce-warm-build.shs` times the shell gate over
five synthetic Git ranges. Its SDN table reports candidate blobs read, including
policy files, when the gate supplies a count. Extra process counts and Markdown
reads are unavailable. J13 requires separate measurements on the production
compiler and SCV paths.

## 3. Caret Traceability View

- **Left Column (`F2`):** Toggle between `Agents` and `Trace` (`Follow` vs `Pin` snapshot toggle `p`).
- **Right Workspace (`F3`):** Toggle between live `smux` `Session` and read-only `Evidence` (`Alt+B` pops `back_stack`).
- Requirement matrix (`Requirements`) and Scenario->MDSOC (`Canonical Modules`) denominators are always reported separately alongside explicit `CaptureOff` / `Partial` / `Stale` / `PartialPage` statuses.
