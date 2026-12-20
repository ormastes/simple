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

## 2. Fast-Path Enforcement (Zero Warm-Build Tax)

- **CI / Merge-Queue / Local Range Gate:**
  ```sh
  sh scripts/check/trace-enforce-gate.shs --range origin/release/1.0.0..HEAD
  sh scripts/check/trace-enforce-gate.shs --selftest
  ```
- **SCV Gate:** `scv trace-gate [--freeze] <paths...>` evaluates the exact same Carbon DOD rules (`TRACE-PATH`, `TRACE-ID`, `TRACE-REF`, `TRACE-STAGE`, `TRACE-EVIDENCE`, `TRACE-FORMAL`).
- **Warm-Build Benchmark:**
  ```sh
  sh scripts/check/bench-trace-enforce-warm-build.shs
  ```
  Unrelated `.spl` changes exit at path triage with `0 docs_read` and `0 extra_procs`.

## 3. Caret Traceability View

- **Left Column (`F2`):** Toggle between `Agents` and `Trace` (`Follow` vs `Pin` snapshot toggle `p`).
- **Right Workspace (`F3`):** Toggle between live `smux` `Session` and read-only `Evidence` (`Alt+B` pops `back_stack`).
- Requirement matrix (`Requirements`) and Scenario->MDSOC (`Canonical Modules`) denominators are always reported separately alongside explicit `CaptureOff` / `Partial` / `Stale` / `PartialPage` statuses.
