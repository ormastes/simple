# Local Research — Conceptual Interface, SDN Contracts, SSpec Help & Configuration Architecture (Carbon WP0)

**Date:** 2026-12-10 (KST)
**Feature Slug:** `conceptual_interface_sdn_sspec_help_config_carbon`
**Synchronized Baseline:** `origin/release/1.0.0` at `6510f4de3fb2eb0a7f1dba8975a2fc7a64bd7706`
**Decision Plan:** [conceptual_interface_sdn_sspec_help_config_plan_2026-12-10.md](../../03_plan/release/1.0.0/conceptual_interface_sdn_sspec_help_config_plan_2026-12-10.md)

---

## 1. WP0 Live Owner Inventory & Measured Gaps

### 1.1 SDN Grammar, Schema, Strict Parsing & Editing (`src/lib/common/sdn/`)
- **`src/lib/common/sdn/value.spl` (`std-encoding`, `simple_common`):** `SdnSpan`, `SdnValue` (`Null | Bool | Int | Float | String | Array | Dict | Table`). Native codegen pitfalls observed in source: `Dict.len()` returns `-1` (`value.spl:195`), requiring `d.keys().len()`; `SdnValue.insert()` on a returned value mutates a dead copy (`value.spl:173-180`), requiring local `var d: Dict<text, SdnValue> = {}` construction before wrapping `SdnValue.Dict(d)`.
- **`src/lib/common/sdn/parser.spl` & `strict_v1.spl`:** Canonical permissive parser (`parse`, `parse_with_issues`) vs fail-closed strict parser (`sdn_parse_strict_v1`, `sdn_parse_strict_bytes_v1`).
  - **Grammar divergence & normalization findings:**
    1. `1.0` parses as `SdnValue.Float(1.0)`; schema headers MUST use `schema_version: 1` or `"simple.interface/v1"` (`strict_v1.spl:296` rejects unquoted `:`/`=` inside scalars as `"unexpected_delimiter"`).
    2. Empty block keys (`foo:` with no children) yield `SdnValue.Null` in `strict_v1.spl:433` vs `SdnValue.Dict({})` in `parser.spl:334-338`; always emit `{}` or `null` explicitly.
    3. `strict_v1` rejects tabs (`L154`), trailing commas in `[...]`/`{...}`, missing commas in `[...]`, unquoted multi-word scalars in inline collections (`L301`), and `=` inside `{...}` (`L273`).
- **`src/lib/common/sdn/schema.spl` & `encode.spl`:** Typed accumulators (`SdnDecodeIssues`, `sdn_get_*`, `sdn_require_*`, `sdn_locate_issues`) and `sdn_canonical_key_order` (UTF-8 byte-order merge sort avoiding raw pointer `<` on `text` in native codegen).
- **`src/lib/common/sdn/buffer_edit.spl` & `src/lib/scv/`:** `buffer_edit.spl` only splices raw line ranges; `src/lib/scv/solver_config_v1.spl` re-encodes via `sdn_encode_canonical`, stripping all `#` comments. **Zero lossless comment-preserving SDN structural patcher existed prior to this lane.**
- **CDN Check:** Zero `.cdn` files or CDN config notations exist in `src/`, `doc/`, `test/`, or `config/`; all occurrences of `CDN` in `doc/` refer to HTTP Content Delivery Networks.

### 1.2 A2UI & Application Interface Owners (`src/lib/common/app_interface/`, `src/lib/common/ui/a2ui/`)
- **`src/lib/common/app_interface/`:** Already implements `AppOpKind`, `ReleaseAudience`, `CommandDeliveryState`, `AppRevisionState`, `AppFieldSchema`, `ResourceDescriptor`, `QueryDescriptor`, `CommandDescriptor`, `DraftContract`, `AppInterfaceRegistry`, `AuthorityPolicy`, `AuthorityGate`, `QueryPlan`, and `AppInterfaceRuntime`.
- **Measured Gaps:**
  1. Zero `*.interface.sdn` / `simple.interface/v1` files or SDN decoders exist; `src/app/llm_caret/a2ui/cs_app_interface.spl` builds `AppInterfaceRegistry` imperatively in `.spl`.
  2. `contracts.spl` lives in `std-tooling` (L12) and imports `std.common.ui.a2ui.types` (`std-ui-model`, L11), so UI-independent CID/config/CLI domain contracts must live in `src/lib/common/structural/` (`std-structural`, L4) to keep `lib-split` DAG acyclic.
  3. `src/app/dev_server/identity_and_devhub_v1.spl:45-53` defines `OperationSpecV1` (`canonical_operation_catalog_v1()`), mapping `operation_id` <-> `cli_command` <-> `http_method/http_path` <-> `caret_action` imperatively in `.spl` without SDN schema, config links, or SSpec help refs.

### 1.3 CLI, SCI Composition & Closure Ratchet (`src/app/cli/`, `src/lib/nogc_sync_mut/composition/`)
- **Ratchets (`test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl`):** `DEFAULT_COMPOSITION_CLOSURE_CEILING = 26`, `CLI_MAIN_CLOSURE_CEILING = 1669`. Adding even 1 net file to `src/app/cli/main.spl`'s closure fails the ratchet, so new CLI tooling belongs in a standalone `app-tools` capsule (`src/app/interface/main.spl`) plus SCI/registry projections.
- **Measured Live Drift:**
  1. `src/app/cli/help_surface_generated_data.spl` carried stale `CLI_SURFACE_*_SHA256_V1` hashes relative to `main_and_help.spl`, causing workspace Stage-2 `simple --help` to emit `Core commands unavailable: generated CLI surface is stale.`!
  2. `test/01_unit/app/cli_help_alignment_spec.spl` scraped dead strings (`name: "` in `dispatch/table.spl` and `print "  simple "` in `cli_helpers.spl`) instead of validating `command_registry.spl` + `help_surface_inventory.spl`.
  3. `doc/06_spec/03_system/feature/usage/cli_args_help_spec.md` was stale (2026-06-01 expectations vs real `cli_parser.generate_help` calls in `test/03_system/feature/usage/cli_args_help_spec.spl`).

### 1.4 UI Semantic Access, Rendering & Live Adapters (`src/lib/common/ui/`, `src/app/{office,ide,t32_cli}/`)
- **Existing Owners:** `access_cli_grammar.spl`, `access_types.spl` (`UiAccessSnapshot`, `ui_access_canonical_id`), `access_semantic.spl` (`ui_access_semantic_query`, `ui_access_semantic_actions`), `semantic_contract.spl` (`SemanticUiSnapshot`, `SemanticUiCommand`, `SemanticUiDispatchResult`), `src/app/office/sheets/access_controller.spl` (`CalcAccessController`), `src/app/t32_cli/bridge_access.spl`.
- **Measured Defects:**
  1. `access_cli_grammar.spl` lacked `ACCESS_OUTPUT_SDN = "sdn"` and `access_render_sdn`.
  2. `UiAccessAdapterRegistry.adapt` (`access_adapter.spl:91-99`) unconditionally returned `ui_access_null_adapter_new()`, ignoring registered adapters and hiding unregistered/disabled adapter errors.
  3. `semantic_contract.spl:556` exported undefined symbol `SemanticUiRecentEvent`.
  4. `doc/06_spec/unit/app/ui/semantic_contract_spec.md` was stale (9 tests vs 12 tests in `test/01_unit/app/ui/semantic_contract_spec.spl`).
  5. `src/app/ide/gui_native_host.spl` returned a bespoke JSON blob rather than `UiAccessSnapshot`, and layout `.ui.sdn` parsers (`src/lib/common/ui/parse/sdn*.spl`) duplicated parsing separately from `config/ui-locks/*.ui.sdn`.

### 1.5 SSpec / SPipe Docgen & Maintenance (`src/app/spipe_docgen/`, `src/app/sspec_maintain/`)
- **Measured Defect (`src/app/spipe_docgen/spipe_docgen/parser.spl:614-635`):** `manual_visibility_from_metadata_line` matched `# @manual_section` under `lower.starts_with("# @manual")`, falsely emitting `# @manual-warning` or misclassifying visibility via substrings (`edge`, `detail`, `show`)! Furthermore, `# @help_topic`, `# @interface`, and `# @targets` had no parsers, and `# @include("...")` was the actual inline-expansion directive while `# @inline` mapped to `"skip"`.

### 1.6 Config, Async Single-Flight, Traceability & Lint Owners
- **Config & Async Reuse:** `src/app/llm_caret/messaging/config.spl` (`secret://` + `schema.spl`), `src/lib/scv/scv_config_*_v1.spl` (`read_only_file_view_read_beneath_bounded_v1` + monotone authority), `AnalysisSingleFlightV1` (`src/lib/common/task_runner/analysis_single_flight.spl`), `AspectDynloadLifecycleHandleV1` (`src/lib/common/aspect_dynload_lifecycle_v1.spl`), `PhaseCellTableV1` (`node_lifecycle_contracts.spl`), and `SosixHostedFs` (`src/lib/nogc_async_mut/sosix/fs.spl`) provide pure-Simple single-flight, generation lease, and bounded I/O primitives without new `rt_*` calls. Legacy `src/lib/nogc_sync_mut/src/config.spl` uses `rt_env_get`/`rt_sdn_parse` (forbidden in new `src/app/**` per `direct-env-runtime-guard.shs`).
- **Traceability 8-State Gap:** `TraceLinkStatus`, `TraceQualificationStatus`, `EvidenceBadge`, and `TestQueryStatus` split verification status into incompatible subsets, collapsing `planned`/`never_run`/`pending`/`skipped`/`stale`/`failed` into `Linked`. `TraceSelectionV1` is duplicated in `qualification_types_v1.spl` and `selection_v1.spl`.
- **Lint Registry & `@allow` Constraints:** Zero collisions for `IFTR001..IFTR010` / `interface_*` in `src/compiler/90.tools/lint/_LintMain/{config_and_model,rule_cost_tier}.spl`. `LintConfig` uses `lints:` SDN (`Moderate | Strict | Robust | Critical` profiles — `doc/07_guide/language/strictness_tiers.md` was outdated!) and requires `@allow(rule) # reason: <text>` at file/decl scope; scenario-level SSpec suppressions must use `# @allow(...) # reason: ...` comments so Rust seed and core parsers never reject statement-level attributes.
