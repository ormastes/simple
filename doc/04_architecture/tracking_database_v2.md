# Architecture: Simple Tracking Database v2

**Date:** 2026-12-13
**Feature ID:** `tracking_database_v2`
**Architecture Profile:** MDSOC+ (Views/CLI -> Queries/Adapters -> Pure Domain -> SDN Storage; strict acyclic downward dependencies; **zero** domain -> GUI/LLM dependencies)
**Authoritative Spec:** [tracking_db_v2.md](../05_design/infra/tracking/tracking_db_v2.md)
**Acceptance Policy:** [tracking_acceptance_policy.md](../07_guide/infra/tracking/tracking_acceptance_policy.md)

---

## 1. MDSOC+ Layered Dependency Architecture

```mermaid
flowchart TD
    V["Views & CLI Layer (src/app/tracking/, bug_add/, *_gen/)<br/>list | show | classify | estimate | acceptance | verify | close | stats | migration"]
    Q["Queries & Persistence Adapters (src/lib/nogc_sync_mut/database/)<br/>tracking_v2_tables.spl | tracking_classification.spl<br/>bug.spl | todo.spl | feature.spl | task.spl<br/>(nogc_async_mut/database/* facades)"]
    D["Pure Domain & Policy Layer (src/lib/common/database/)<br/>tracking_taxonomy.spl | tracking_policy_v2.spl | tracking_lifecycle.spl<br/>ZERO I/O, ZERO GUI, ZERO LLM"]
    S["SDN Storage, Shards & Seals<br/>core.spl | csm_seal.spl | atomic.spl<br/>bug/db/<id>.sdn (.csm) | todo_db.sdn (.csm) | feature_db.sdn | task_db.sdn"]

    V -->|"calls queries & renders SDN/MD/JSON"| Q
    V -->|"consumes pure enums & verdicts"| D
    Q -->|"validates & evaluates via pure domain"| D
    Q -->|"reads/writes side tables atomically"| S
```

### Strict Dependency Invariants
1. **Views -> Queries -> Domain -> SDN:** App/UI/CLI views (`src/app/**`) depend on persistence queries (`src/lib/nogc_sync_mut/database/`) and pure domain types (`src/lib/common/database/`).
2. **Pure Domain Isolation:** `tracking_taxonomy.spl` and `tracking_policy_v2.spl` have **zero I/O**, **zero process spawns**, **zero GUI imports**, and **zero LLM/agent runtime imports**. They can be compiled and tested in isolation (`std-database-sql`).
3. **SDN Persistence Layer:** `tracking_v2_tables.spl` and `tracking_classification.spl` depend downward on `core.spl`, `checker.spl`, `atomic.spl`, `csm_seal.spl`, and `std.common.database.*` only.

---

## 2. Storage & Sharding Topology

1. **Primary Tables Remain Width-Frozen:**
   - `bugs_active`, `bugs`: **10** columns
   - `todos`: **11** columns
   - `features`: **27** columns
   - `tasks`: **7** columns
2. **Eight Canonical Side Tables per Tracker (`<kind>_*`):**
   - `<kind>_classification` (9 cols)
   - `<kind>_scope_selectors` (4 cols)
   - `<kind>_affected_components` (2 cols)
   - `<kind>_acceptance` (6 cols)
   - `<kind>_effort` (13 cols, append-only)
   - `<kind>_acceptance_receipts` (13 cols, append-only)
   - `<kind>_disposition` (6 cols)
   - `<kind>_blockers` (6 cols)
   - Plus `<kind>_environments` for `bug` and `todo`.
3. **Bug Shard Topology:**
   - `doc/08_tracking/bug/bug_db.sdn` is frozen and read-only.
   - `bug_shard_tables()` in `src/lib/nogc_sync_mut/database/bug.spl` registers all 19 shard tables (the 11 legacy/environment tables + all 8 `bug_*` v2 tables).
   - `BugDatabase.save()` diffs canonical per-bug shard payloads and rewrites only changed `doc/08_tracking/bug/db/<bug_id>.sdn` shards with `.csm` resealing.
4. **Unsharded DB Topology (`todo_db.sdn`, `feature_db.sdn`, `task_db.sdn`):**
   - Side-table mutations route through `batch_write_side_tables_preserving_bytes` under `FileLock`, `.wal` check, `.csm` verification/rotation, and `file_atomic_write`.

---

## 3. Candidate Projection & Closure Evaluation Pipeline

- **Read-Time Candidate Projection (`project_*_v2_candidate`):**
  - Resolves explicit `<kind>_classification` first (`effective_classification_in_db`, newest `assessed_at`).
  - When absent, derives non-reviewed candidate metadata (`confidence=candidate` or `unreviewed`) from `bug_scope`, `todos.area`, `features.component`/`group`, `tasks.category`, and path heuristics (`tracking_component_candidate_for_path`).
  - Never assumes shared-looking paths or unclassified items are `reviewed` `common`, and never fabricates numeric minute estimates (`default_unknown_effort_candidate`).
- **§9 Closure Evaluation (`tracking_policy_evaluate_acceptance`):**
  - Pure deterministic state machine evaluating non-fix terminals -> applicability triage -> confidence review -> acceptance criteria -> contradictory failures -> route/platform/receipt validity -> `allowed_common_global` vs `allowed_route_complete`, always preserving `release_qualification_independent = true`.
