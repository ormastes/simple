# Tracking Database v2 — Canonical Specification

**Status:** Authoritative Specification (16-Section Spec)
**Date:** 2026-12-13
**Library Owners:**
- Pure taxonomy: [tracking_taxonomy.spl](../../../../src/lib/common/database/tracking_taxonomy.spl)
- Closure & acceptance policy: [tracking_policy_v2.spl](../../../../src/lib/common/database/tracking_policy_v2.spl)
- Side-table codecs & validators: [tracking_v2_tables.spl](../../../../src/lib/nogc_sync_mut/database/tracking_v2_tables.spl)
- Storage, candidate projection & byte-preserving upsert: [tracking_classification.spl](../../../../src/lib/nogc_sync_mut/database/tracking_classification.spl)
**Acceptance Policy Companion:** [tracking_acceptance_policy.md](../../../07_guide/infra/tracking/tracking_acceptance_policy.md)

---

## 1. Purpose & Scope

Tracking Database v2 unifies work-item classification, structured applicability scoping, component ownership, work-kind taxonomy, minute-based effort estimation, acceptance criteria/receipts, dispositions, and blockers across all four core Simple work-item trackers:

| Kind (`TrackingKind`) | Primary DB Path | Primary Table(s) | ID Column in Side Tables |
|---|---|---|---|
| `bug` | `doc/08_tracking/bug/bug_db.sdn` (frozen) + `doc/08_tracking/bug/db/<id>.sdn` shards | `bugs_active`, `bugs` | `bug_id` |
| `todo` | `doc/08_tracking/todo/todo_db.sdn` (`.csm`-sealed) | `todos` | `todo_id` |
| `feature` | `doc/08_tracking/feature/feature_db.sdn` | `features` | `feature_id` |
| `task` | `doc/08_tracking/task/task_db.sdn` | `tasks` | `task_id` |

`test/test_db.sdn` remains dedicated test-run telemetry and is not merged into work-item rows.

---

## 2. Frozen Base Row Contract

Primary tables MUST retain their exact column widths and schemas so legacy readers, `check-bug-db-table-shape.shs`, `check-tracking-db-unique-ids.shs`, `bug-gen`, `todo-gen`, `feature-gen`, `todo-scan`, and Rust bootstrap seed readers continue operating without breakage:

| Table(s) | Column Count | Exact Column Header |
|---|---|---|
| `bugs_active`, `bugs` | **10** | `\|id, severity, status, title, file, line, reproducible_by, created_at, updated_at, valid\|` |
| `todos` | **11** | `\|id, keyword, area, priority, description, file, line, issue, blocked, status, valid\|` |
| `features` | **27** | `\|id, group, device, component, title, description, status, priority, source_file, requirement, research, plan, architecture, design, system_spec, spec_doc, implementation, unit_tests, integration_tests, guide, external_system, external_id, external_url, last_synced_at, created_at, updated_at, valid\|` |
| `tasks` | **7** | `\|id, category, name, description, priority, status, valid\|` |

All v2 fields live exclusively in side tables (`<kind>_*`), never as extra columns on primary tables.

---

## 3. Canonical SDN Side-Table Schemas

For `<kind>` in `{bug, todo, feature, task}` and `<id_col>` = `<kind>_id`:

### 3.1 `<kind>_classification` (9 columns)
```sdn
<kind>_classification |<id_col>, applicability, component_id, work_kind, confidence, root_owner_ref, review_ref, assessed_at, assessed_by|
```
- Stores the root applicability (`TrackingApplicability`), primary root component (`TrackingComponent`), work kind (`TrackingWorkKind`), scope confidence (`TrackingScopeConfidence`), `root_owner_ref`, `review_ref`, `assessed_at` (ISO-8601 date or UTC timestamp), and `assessed_by`.
- Latest `assessed_at` wins when resolving effective row in read-only scans; explicit upserts replace existing rows for `<id_col>`.
- When `applicability == common` and `confidence == reviewed`, BOTH `review_ref` and `root_owner_ref` MUST be non-empty (`tracking_policy_classify`).

### 3.2 `<kind>_scope_selectors` (4 columns)
```sdn
<kind>_scope_selectors |<id_col>, group_id, dimension, value|
```
- Binds structured applicability selectors grouped by `group_id` (e.g., `"primary"`, `"windows_llvm"`, `"linux_interp"`).
- `platform_specific`, `multi_platform`, `configuration_specific`, and `environment_specific` items MUST declare at least one selector (`tracking_policy_validate_scope`).
- `common`, `not_applicable`, and `unknown` do not require selectors.
- Selector `value` MUST NOT be empty, `"unknown"`, or `"*"`.

### 3.3 `<kind>_affected_components` (2 columns)
```sdn
<kind>_affected_components |<id_col>, component_id|
```
- Secondary or downstream impacted components beyond the primary root `component_id` in `<kind>_classification`.

### 3.4 `<kind>_acceptance` (6 columns)
```sdn
<kind>_acceptance |<id_col>, criterion_id, test_ref, route_ref, policy, requirement_ref|
```
- `policy`: `one_eligible | all_required_routes | specific_env | artifact_review` (`TrackingAcceptancePolicy`).
- `route_ref`: optional selector `group_id` restricting which route(s) satisfy the criterion.

### 3.5 `<kind>_effort` (13 columns, append-only history)
```sdn
<kind>_effort |<id_col>, estimate_id, phase, metric, state, low_min, likely_min, high_min, confidence, unknown_reason, basis_ref, assessed_at, assessed_by|
```
- Append-only history; latest row per `(item_id, phase, metric)` is active (`read_latest_estimates_in_db`).
- See §7 for metric, state, confidence, unknown reason, and numeric minute rules.

### 3.6 `<kind>_acceptance_receipts` (13 columns, append-only)
```sdn
<kind>_acceptance_receipts |<id_col>, criterion_id, receipt_id, result, executed_count, environment_id, execution_mode, backend, stage, source_sha, artifact_digest, evidence_ref, recorded_at|
```
- `result`: `pass | fail | skip | timeout | not_run | stale | invalid` (`TrackingReceiptOutcome`).
- `executed_count`: non-negative integer; must be `> 0` for execution-based passing receipts.

### 3.7 `<kind>_disposition` (6 columns)
```sdn
<kind>_disposition |<id_col>, disposition, accepted_receipt_set, decision_ref, decided_at, decided_by|
```
- `disposition`: `fixed | completed | verified | duplicate | obsolete | invalid | wontfix | superseded` (`TrackingDispositionKind`).

### 3.8 `<kind>_blockers` (6 columns)
```sdn
<kind>_blockers |<id_col>, blocker_id, kind, target_ref, resume_condition, recorded_at|
```
- Records active or historical external/internal blockers and explicit resume conditions.

### 3.9 Companion Environment Table (`bug_environments`, `todo_environments`)
```sdn
bug_environments |bug_id, found_env, reproduction_env, reproduction_state, evidence, recorded_at|
```
- Preserved alongside the 8 v2 tables in `bug_shard_tables()` and `v2_side_table_names()`.

---

## 4. Applicability Scopes, Scope Confidence & 14 Selector Dimensions

### 4.1 7 Applicability Scopes (`TrackingApplicability`)
| Token | Meaning | Selector Requirement | Closure Rule Summary |
|---|---|---|---|
| `common` | Root cause / behavior is platform- and config-independent across shared code | Optional | Once `reviewed`, one eligible passing lane closes item (`allowed_common_global`); other OS suites remain independent release gates |
| `platform_specific` | Scoped to a single target/host OS, arch, ABI, or object format | Required (`>= 1`) | Passing receipt must match declared selector group |
| `multi_platform` | Affects multiple distinct platform/route groups | Required (`>= 1` per group) | `one_eligible` promotes to `all_required_routes`; every declared group must pass |
| `configuration_specific` | Scoped to execution mode, backend, stage, memory profile, or toolchain | Required (`>= 1`) | Passing receipt must match declared execution/backend/stage/config |
| `environment_specific` | Scoped to host environment, external provider, or physical/virtual device | Required (`>= 1`) | Passing receipt must match declared environment/provider/device |
| `not_applicable` | Item does not apply to target/scope | None | Closes via `allowed_route_complete` when criteria satisfied or non-fix terminal |
| `unknown` | Root scope not yet triaged | None | Blocks fix closure (`needs_triage`) even if a single host passed |

### 4.2 3 Scope Confidences (`TrackingScopeConfidence`)
1. `unreviewed` — default initial or fallback state; blocks fix closure (`refused_unreviewed_scope`).
2. `candidate` — projected from legacy `bug_scope` / path heuristics; blocks fix closure until reviewed (`refused_unreviewed_scope`).
3. `reviewed` — explicitly verified scope; required for any fix/completion closure. When paired with `applicability=common`, requires non-empty `review_ref` and `root_owner_ref`.

### 4.3 14 Structured Selector Dimensions (`TrackingSelectorDim`)
| Dimension | Normalized Values / Rules |
|---|---|
| `host_os` | `linux`, `windows` (alias `win32`), `macos` (alias `darwin`), `freebsd`, `simpleos` (alias `sosix`), `baremetal`, `web` |
| `target_os` | Same `TrackingPlatform` values as `host_os` (never `unknown` or `*` inside a selector) |
| `host_arch` | `TrackingArch` canonical tokens + aliases (see table below) |
| `target_arch` | Same `TrackingArch` canonical tokens + aliases as `host_arch` |
| `abi` | Lowercase token (e.g., `sysv`, `msvc`, `eabi`, `gnu`, `musl`) |
| `object_format` | Lowercase token (e.g., `elf`, `coff`, `pe`, `macho`, `smf`, `wasm`) |
| `execution` | Lowercase token (e.g., `interpreter`, `jit`, `aot`, `native`, `smf`, `bootstrap`) |
| `backend` | Lowercase token (e.g., `llvm`, `cranelift`, `c`, `wasm`, `interpreter`) |
| `stage` | Lowercase token (e.g., `stage1`, `stage2`, `stage3`, `stage4`, `seed`) |
| `memory_profile` | Lowercase token (e.g., `gc`, `nogc`, `arena`, `low_mem`) |
| `environment` | Lowercase identifier (e.g., `linux-x86_64`, `windows-x86_64`, `qemu-freebsd`) |
| `toolchain` | Lowercase token (e.g., `clang`, `lld`, `mold`, `msvc`, `rust_seed`) |
| `provider` | Lowercase token (e.g., `llvm_lib`, `vulkan`, `metal`, `renderdoc`) |
| `device` | Lowercase token (e.g., `cpu`, `gpu`, `rv64_board`, `qemu`) |

#### Architecture Canonical Tokens & Aliases (`tracking_arch_parse`)
| Canonical Token | Accepted Aliases |
|---|---|
| `x86_64` | `amd64`, `x64` |
| `aarch64` | `arm64` |
| `riscv64` | `rv64`, `rv64gc` |
| `arm32` | `armv7` |
| `x86_32` | `x86`, `i686` |
| `riscv32` | `rv32` |
| `wasm32` | — |
| `wasm64` | — |
| `unknown` | (rejected in selectors; allowed only on `TrackingArch` general parsing) |

---

## 5. 18 Component Families (`TrackingComponentFamily`)

Component IDs follow `<family>`, `<family>.<child>`, or `<family>.<child1>.<child2>` (lowercase `[a-z0-9_]` child tokens; `/` in input normalizes to `.`). Family `unknown` forbids child segments.

| # | Family (`TrackingComponentFamily`) | Example Child Segments & Mapped Codebase Roots |
|---|---|---|
| 1 | `language` | `language.semantics` (`src/compiler/35.semantics/`) |
| 2 | `compiler` | `compiler.frontend`, `compiler.hir`, `compiler.types`, `compiler.mir`, `compiler.optimization`, `compiler.backend`, `compiler.driver`, `compiler.resolver` (`src/compiler/**`) |
| 3 | `interpreter` | `interpreter.eval`, `interpreter.mir` |
| 4 | `jit` | `jit.tiered`, `jit.exec` |
| 5 | `loader` | `loader.module_resolution` (`src/compiler/99.loader/`) |
| 6 | `linker` | `linker.object_parsing` (`src/compiler/70.backend/linker/`) |
| 7 | `runtime` | `runtime.abi_sffi`, `runtime.gc`, `runtime.memory` (`src/runtime/**`) |
| 8 | `core_lib` | `core_lib.database`, `core_lib.sdn`, `core_lib.crypto`, `core_lib.io` (`src/lib/common/**`, `src/lib/nogc_*/**`) |
| 9 | `platform` | `platform.sosix`, `platform.posix`, `platform.windows` (`src/os/sosix/`, host HALs) |
| 10 | `simpleos` | `simpleos.kernel`, `simpleos.driver`, `simpleos.nvfs` (`src/os/kernel/`, `src/os/drivers/`) |
| 11 | `toolchain` | `toolchain.bootstrap_seed`, `toolchain.cli`, `toolchain.scv`, `toolchain.debugger`, `toolchain.packaging` (`src/compiler_rust/`, `scripts/bootstrap/`, `src/app/scv/`) |
| 12 | `testing` | `testing.test_runner`, `testing.spipe`, `testing.sspec` (`src/app/test_runner/`, `src/app/spipe/`, `test/`) |
| 13 | `developer_tools` | `developer_tools.mcp`, `developer_tools.lsp`, `developer_tools.caret`, `developer_tools.devhub`, `developer_tools.tracking`, `developer_tools.compiler_tools` (`src/app/mcp/`, `src/app/simple_lsp_mcp/`, `src/app/llm_caret/`, `src/app/devhub/`, `src/app/tracking/`, `src/compiler/90.tools/`) |
| 14 | `app_lib` | `app_lib.ui` (`src/lib/*/gpu`, `ui`, `browser`) |
| 15 | `apps` | `apps.office`, `apps.browser`, `apps.editor` (`src/app/office/`) |
| 16 | `infrastructure` | `infrastructure.ci` (`scripts/`, `.github/`) |
| 17 | `docs` | `docs.design`, `docs.guide` (`doc/` excluding `doc/08_tracking/`) |
| 18 | `unknown` | (no child segments allowed) |

---

## 6. 16 Work Kinds & 6 Claim States

### 6.1 16 Work Kinds (`TrackingWorkKind`)
`implementation`, `verification`, `investigation`, `research`, `design`, `test_development`, `refactor`, `performance`, `documentation`, `migration`, `integration`, `maintenance`, `release_qualification`, `triage`, `mixed`, `unknown`.

### 6.2 6 Claim States (`TrackingClaimState`)
`unclaimed`, `claimed` (aliases: `fixing`, `working`), `awaiting_verifier` (alias: `waiting_verify`), `released`, `done`, `stale`.

---

## 7. Minute-Based Effort Estimation

Tracking v2 replaces legacy 1–5 difficulty buckets with structured minute-range estimates (`<kind>_effort`, 13 columns) while leaving legacy `bug_difficulty` intact and readable.

- **6 Metrics (`TrackingEstimateMetric`):**
  - Forecast: `active` (hands-on active engineering minutes), `machine` (build/CI/QEMU/test execution minutes), `lead` (calendar/blocked lead minutes)
  - Actuals: `actual_active`, `actual_machine`, `actual_elapsed`
- **4 States (`TrackingEstimateState`):**
  - `unknown` — effort is not yet known (MUST keep `low_min`, `likely_min`, `high_min` empty)
  - `not_applicable` — metric does not apply to this item/phase (MUST keep `low_min`, `likely_min`, `high_min` empty)
  - `estimated` — forecast minute triple `(low_min, likely_min, high_min)`
  - `measured` — observed actual minute triple `(low_min, likely_min, high_min)`
- **4 Confidences (`TrackingEstimateConfidence`):** `low`, `medium`, `high`, `unknown`.
- **8 Unknown Reasons (`TrackingUnknownReason`):** `""` (empty / none), `untriaged`, `root_cause_unknown`, `missing_artifact`, `unavailable_host`, `novel_work`, `estimate_not_reviewed`, `other`.
- **Numeric Validation Rules (`tracking_validate_estimate`):**
  1. `item_id`, `estimate_id`, and `phase` MUST be non-empty.
  2. When `state` is `unknown` or `not_applicable`, `low_min`, `likely_min`, and `high_min` MUST ALL be empty (`None`). Never fabricate numeric placeholders (like `0` or `1`) for unassessed estimates.
  3. When `state` is `estimated` or `measured`, `low_min`, `likely_min`, and `high_min` MUST ALL be present integers satisfying `0 <= low_min <= likely_min <= high_min`.
  4. Any `0` minute value (`low_min == 0` or `likely_min == 0` or `high_min == 0`) MUST provide a non-empty `basis_ref` justifying why zero minutes is accurate.

---

## 8. Closure & Acceptance Policy (§9 Summary)

Fix/completion closure (`fixed`, `completed`, `verified`) is governed by the deterministic pure evaluator `tracking_policy_evaluate_acceptance` in [tracking_policy_v2.spl](../../../../src/lib/common/database/tracking_policy_v2.spl) and documented normatively in [tracking_acceptance_policy.md](../../../07_guide/infra/tracking/tracking_acceptance_policy.md):
- `unknown` applicability -> `needs_triage` (even if a host passed)
- `unreviewed` / `candidate` confidence -> `refused_unreviewed_scope`
- No acceptance criteria -> `refused_missing_evidence`
- Any `fail` receipt -> `refused_contradictory_failure`
- `multi_platform` upgrades `one_eligible` to `all_required_routes`
- Reviewed `common` with valid passing eligible lane(s) -> `allowed_common_global` with `release_qualification_independent = true`
- Non-fix terminals (`duplicate`, `obsolete`, `invalid`, `wontfix`, `superseded`) -> `allowed_non_fix_terminal`

---

## 9. Sharding, `.csm` Seals & Atomic Logical Transaction / Journal Rules

### 9.1 Bug DB Shards (`doc/08_tracking/bug/db/<bug_id>.sdn`)
- `doc/08_tracking/bug/bug_db.sdn` is **frozen** and never rewritten by v2 writers.
- `bug_shard_tables()` in `src/lib/nogc_sync_mut/database/bug.spl` registers all 19 shardable tables:
  `bugs_active`, `bugs`, `bug_descriptions`, `bug_investigation_logs`, `bug_fix_strategies`, `bug_difficulty`, `bug_fix_claims`, `bug_scope`, `bug_environments`, `bug_token_usage`, `bug_closure`, `bug_classification`, `bug_scope_selectors`, `bug_affected_components`, `bug_acceptance`, `bug_effort`, `bug_acceptance_receipts`, `bug_disposition`, `bug_blockers`.
- Loader merges shards in C-sorted filename order; a shard replaces legacy rows for `<bug_id>`. Every row inside `<bug_id>.sdn` MUST carry `id`/`bug_id == <bug_id>`.
- Each shard carries its own `.csm` sidecar seal (`xxh3` per `config/check/sdn_seal_policy.sdn`).

### 9.2 Unsharded DBs (`todo_db.sdn`, `feature_db.sdn`, `task_db.sdn`)
- Writes use `batch_write_side_tables_preserving_bytes` (or `upsert_side_classification_preserving_bytes`):
  1. Validate single-line safety and enum/estimate invariants in memory before taking locks.
  2. Acquire `FileLock.for_file(path)` (`5000 ms` timeout).
  3. **Pending WAL check:** Fail closed if `<path>.wal` exists and is non-empty.
  4. **Fail-closed `.csm` verify:** Reject `CSM_CORRUPT` or policy-listed `CSM_MISSING`.
  5. **Primary ID check:** Reject unknown `item_id` values not present in primary tables.
  6. **Byte-preserving splice:** Replace or append only the targeted side-table rows while preserving every primary table line, sibling table line, comment, and CRLF/LF line-ending style byte-for-byte.
  7. **Atomic publish & seal rotation:** When the target DB is sealed, call `csm_seal_add(path, updated, csm_writer_algo(path))` BEFORE `file_atomic_write(path, updated)`, then `csm_seal_prune(path, seal)`.

### 9.3 Atomic Logical Transaction & Journal Rules
- Multi-table logical updates (e.g., writing `<kind>_classification` + `<kind>_scope_selectors` + `<kind>_acceptance` + `<kind>_effort`, or closing an item with `<kind>_disposition` + status transition) execute all pure validations BEFORE opening any write lock.
- A pending `.wal` journal file blocks subsequent writers fail-closed until resolved so partial transactions cannot be silently overwritten.
- Temporary staging files (`file_atomic_write`) and `.csm` sidecar seals ensure readers never observe half-written SDN tables or unsealed mutations.

---

## 10. Canonical CLI Contract (SDN by Default)

All `simple tracking` subcommands use **SDN as the canonical default structured format** (`--format=sdn`), offering `--format=json` and `--format=markdown` only as explicit interoperability or human-readable output options:

| Subcommand | Purpose |
|---|---|
| `simple tracking list [--tracker=<all\|bug\|todo\|feature\|task>] [--scope=...] [--component=...] [--include-affected] [--kind=...] [--estimate=<known\|unknown\|all\|not_applicable>] [--priority=...] [--status=...] [--format=sdn\|markdown\|json]` | List items with resolved v2 classification, estimate state, and status |
| `simple tracking show <bug\|todo\|feature\|task> <id> [--explain-closure] [--format=sdn\|markdown\|json]` | Show primary row, classification, selectors, affected components, acceptance criteria, latest effort estimates, receipts, disposition, blockers, and closure verdict explanation |
| `simple tracking classify <bug\|todo\|feature\|task> <id> --scope=<...> --component=<...> [--work-kind=<...>] [--confidence=<...>] [--owner=...] [--review=...] [--selector=<[group:]dim=val>]... [--affected=<comp>]...` | Persist v2 classification, affected components, and scope selectors |
| `simple tracking estimate <bug\|todo\|feature\|task> <id> [--phase=<ph>] [--metric=<active\|machine\|lead\|actual_*>] (--unknown --reason=<r> \| --minutes=<low:likely:high> --confidence=<low\|medium\|high>) [--basis=<ref>]` | Append minute-based effort estimate (`tracking_validate_estimate` enforced; zero minutes require `--basis`) |
| `simple tracking acceptance <bug\|todo\|feature\|task> <id> --criterion=<cid> --policy=<one_eligible\|all_required_routes\|specific_env\|artifact_review> [--test=...] [--route=...] [--req=...]` | Upsert acceptance criterion and optional route selectors |
| `simple tracking verify <bug\|todo\|feature\|task> <id> --criterion=<cid> --receipt=<rid> --result=<pass\|fail\|skip\|timeout\|not_run\|stale\|invalid> --executed=N [--env=<env_id>] [--mode=<exec>] [--backend=<be>] [--stage=<st>] --source-sha=<sha> --evidence=<ref>` | Record an `acceptance_receipts` row (never auto-closes) |
| `simple tracking close <bug\|todo\|feature\|task> <id> [--dry-run] [--disposition=<fixed\|completed\|verified\|duplicate\|obsolete\|invalid\|wontfix\|superseded>] [--decision=<ref>\|--review=<ref>]` | Run `tracking_policy_evaluate_acceptance`; persist disposition and close item iff verdict is `allowed_*` |
| `simple tracking stats [--tracker=...] [--by=...] [--include-estimates] [--format=sdn\|markdown\|json]` | Aggregate v2 classification counts and `TrackingEstimateRollup` minute totals (`known` vs `unknown` kept strictly separate) |
| `simple tracking migration [--dry-run\|--apply-candidates] [--tracker=...] [--priority=...] [--open-only] [--report-out=<path>] [--format=sdn\|markdown\|json]` | Preview or emit candidate projections from legacy `bug_scope`, `bug_difficulty`, `todos.area`, `features.component`, `tasks.category`, and paths (`confidence=candidate` or `unreviewed`, never auto-promoted to `reviewed`, skipping active claims) |

Compatibility aliases (`export`, `import`, `sync`, `check`, `add-feature`) remain supported alongside the v2 subcommands.

---

## 11. Legacy Migration Candidate Rules (§12)

Migration helpers (`project_bug_v2_candidate`, `project_todo_v2_candidate`, `project_feature_v2_candidate`, `project_task_v2_candidate` in `tracking_classification.spl`):
1. NEVER promote an unclassified or shared-looking file path directly to `applicability=common, confidence=reviewed`.
2. Preserve explicit `platform-only:<target>` `bug_scope` rows as `applicability=platform_specific, confidence=candidate` with a `target_os` or `target_arch` selector.
3. Map `shared-layer` / `compiler` / `lib` `bug_scope` rows to `applicability=unknown, confidence=candidate` so human/agent triage must still review root applicability.
4. Default unassessed effort to `state=unknown, unknown_reason=untriaged` with empty numeric fields (`default_unknown_effort_candidate`).
