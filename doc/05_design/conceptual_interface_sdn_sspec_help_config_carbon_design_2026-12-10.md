# Detail Design v1 — Conceptual Interface, SDN Contracts, SSpec Help & Configuration Architecture (Carbon)

**Date:** 2026-12-10 (KST)
**Architecture:** [conceptual_interface_sdn_sspec_help_config_carbon_v1.md](../04_architecture/conceptual_interface_sdn_sspec_help_config_carbon_v1.md)
**Synchronized Baseline:** `origin/release/1.0.0` at `6510f4de3fb`

---

## 1. Module Inventory

| File | Carbon Pack / Unit | Responsibility | Key Contracts & Error Codes |
|---|---|---|---|
| `src/lib/common/sdn/lossless_patch_v1.spl` | `simple_common` / `std-encoding` | Comment/order-preserving structural SDN patcher | `SdnSpanLineV1`, `SdnLosslessPatchOpV1`, `SdnLosslessPatchPlanV1`, `SDN_CONCURRENT_MODIFICATION`, `SDN_PATCH_PATH_NOT_FOUND` |
| `src/lib/common/structural/cid_types_v1.spl` | `simple_common` / `std-structural` | Pure CID domain IR, constraints, value presence, surface schemas | `CidConceptKindV1`, `CidValuePresenceV1`, `CidConversionKindV1`, `CidBundleV1`, `CidSurfaceExemptionV1` |
| `src/lib/common/structural/cid_sdn_codec_v1.spl` | `simple_common` / `std-structural` | Strict `sdn_parse_strict_v1` decoders, canonical SDN encoders, graph validator | `CID_DUPLICATE_ID`, `CID_UNKNOWN_CONCEPT`, `CONFIG_SECRET_LITERAL_FORBIDDEN`, `CONFIG_GROUP_DEPENDENCY_CYCLE` |
| `src/lib/common/structural/cid_sync_v1.spl` | `simple_common` / `std-structural` | 3-way field-level lens reconciliation, conflict detection, transactional apply | `CidSyncDirectionV1`, `CidSyncPlanV1`, `SYNC_DIVERGENT_SHARED_FIELD`, `SYNC_LOSSY_CONVERSION_REFUSED`, `SYNC_GENERATED_EDITED` |
| `src/lib/common/structural/cid_config_runtime_v1.spl` | `simple_common` / `std-structural` | 7-layer precedence, authority lock, single-flight lazy group leases, cohort reload | `CidConfigGroupRuntimeV1`, `ConfigAuthorityLockV1`, `ConfigGroupLeaseV1`, `CONFIG_AUTHORITY_LOCK_VIOLATION`, `CONFIG_OUT_OF_RANGE` |
| `src/lib/common/structural/cid_help_catalog_v1.spl` | `simple_common` / `std-structural` | `HelpCatalogV1` join, target overlays, receipt freshness verification, CLI/F1/Config renderers | `HelpCatalogV1`, `CidVerificationReceiptV1`, `HelpTopicProjectionV1` |
| `src/lib/common/structural/cid_trace_verify_v1.spl` | `simple_common` / `std-structural` | Unified 8-state rollup, 11-edge graph, `IFTR001..IFTR010` evaluator, scoped suppressions | `CidVerificationStateV1`, `CidTraceSuppressionV1`, `CidTraceReportV1`, `IFTR001`..`IFTR010` |
| `src/lib/common/ui/access_cli_grammar.spl` | `simple_common` / `std-ui-model` | Add `ACCESS_OUTPUT_SDN` + deterministic `simple.access/v1` SDN renderer | `ACCESS_OUTPUT_SDN`, `access_render_sdn`, `access_error_to_sdn` |
| `src/lib/common/ui/access_adapter.spl` | `simple_common` / `std-ui-model` | Fix `UiAccessAdapterRegistry.adapt` to dispatch enabled adapters & report unregistered/disabled | `"adapter_not_registered"`, `"adapter_disabled"` |
| `src/lib/common/ui/semantic_contract.spl` | `simple_common` / `std-ui-model` | Define `SemanticUiRecentEvent` + interface/help binding projection | `SemanticUiRecentEvent`, `semantic_element_bind_interface_v1` |
| `src/app/spipe_docgen/spipe_docgen/{parser,generator}.spl` | `app-test` | Fix `# @manual_section` collision; parse `# @help_topic`, `# @interface`, `# @targets` | `manual_section_from_metadata_line`, `help_topic_from_metadata_line`, `interface_id_from_metadata_line` |
| `src/app/cli/help_surface_generated_data.spl` | `app-cli` | Refresh SHA-256 identity receipt for `main_and_help`/`command_registry`/`table`/`args` | `CLI_SURFACE_GENERATION_ID_V1` |
| `src/compiler/90.tools/lint/_LintMain/{config_and_model,rule_cost_tier}.spl` | `compiler_codegen` / `c-tools` | Register `IFTR001..IFTR010` (`interface_*`) at default `"warn"`, `Medium` cost tier | `interface_missing_concept` .. `interface_invalid_suppression` |
| `src/app/interface/main.spl` | `app-tools` | Standalone `simple_interface` CLI (`scan`, `check`, `sync`, `generate`, `explain`, `help`, `config-help`, `config-explain`) | SDN default + `--format=json` interop |

---

## 2. Normalized `strict_v1` SDN Contracts

All SDN inputs conform to `sdn_parse_strict_v1` (`schema_version: 1`, quoted strings containing `:` or `=`, explicit `{}` / `[]` / `null`, spaces only):

```sdn
schema: "simple.interface/v1"
namespace: "simple.build"
schema_version: 1
concepts:
  parallel_jobs:
    id: "simple.build.parallel_jobs"
    kind: parameter
    type: jobs_count
    min: 1
    max: 1024
    special: [auto]
    default_presence: auto
    default_value: auto
    conversion: identity
    feature: "BUILD-PARALLEL"
    requirements: ["REQ-BUILD-PARALLEL-001"]
    cli_links: ["simple.build.jobs"]
    ui_links: ["ide.build.jobs"]
    config_links: ["build.execution.jobs"]
    not_applicable: {}
```

---

## 3. Core Algorithms & State Machines

### 3.1 7-Step 3-Way Lens Reconciliation (`cid_sync_v1.spl`)
1. Capture immutable `CidBundleV1` + SHA-256 digests of `app.interface.sdn`, `cli.interface.sdn`, `ui.interface.sdn`, `config.schema.sdn`, and optional baseline.
2. Verify `@generated` artifact hashes; if hand-edited, emit `SYNC_GENERATED_EDITED` conflict and refuse reverse write.
3. Align items strictly by stable `id` (never auto-link UI controls by display label alone -> `SYNC_AMBIGUOUS_DISPLAY_LABEL_ONLY`).
4. Compute 3-way deltas `(base, cid, surface)` over shared semantic fields (`type_name`, `min_int`, `max_int`, `default_value`, `default_presence`). Local surface fields (`spellings`, `gui.widget`, `tui.key_binding`, `scope`) remain surface-owned.
5. One-sided shared change generates a deterministic `CidSyncFilePatchV1`; identical two-sided edits reconcile cleanly; divergent shared edits emit `SYNC_DIVERGENT_SHARED_FIELD`; reverse edits on `OneWayProjection` concepts emit `SYNC_LOSSY_CONVERSION_REFUSED`.
6. Empty delta produces `ops = []` and writes zero bytes.
7. `cid_apply_sync_plan_transactional_v1` verifies all SHA-256 preconditions, stages patches via `sdn_lossless_apply_fenced_v1`, re-parses and validates the staged `CidBundleV1` (`cid_validate_bundle_v1`), and rolls back completely if any step fails.

### 3.2 Single-Flight Config Group State Machine (`cid_config_runtime_v1.spl`)
- Group slots transition `Unloaded -> Loading -> Ready -> Retired` (or `Failed` on decode/validation/authority error).
- `begin_acquire_group(group_id, generation)` returns `ShouldLoad` exclusively to the first caller (`leader`) and `JoinInFlight` to all concurrent callers (`1` physical load per 100+ waiters).
- `acquire_cohort_leases(group_ids)` pins a consistent `ConfigGroupLeaseV1` across multiple groups; staged reload publishes `generation + 1`, marks `generation` as `Retired` while `active_lease_count > 0`, and reclaims it only on final `release_lease`.
- `RestartRequired` groups record `pending_restart_value` without mutating the active runtime effective value until explicit restart.

### 3.3 Unified 8-State Rollup & `IFTR001..IFTR010` Evaluation
`CidVerificationStateV1` precedence in `cid_rollup_verification_states_v1`:
`Failed` > `Stale` > `Planned` > `NeverRun` > `Pending` > `Skipped` > `LinkedOnly` > `Verified`.
Thus any `Planned` or `NeverRun` sibling prevents a parent concept/feature from claiming `Verified`.
