# Simple — Conceptual Interface, SDN Contracts, SSpec Help and Configuration Architecture

**Date:** 2026-12-10 (KST)  
**Status:** Proposed consolidated architecture and implementation plan; source audit only, not runtime qualification.  
**Repository:** ormastes/simple, release/1.0.0 (audited baseline; synchronized with `origin/release/1.0.0` at `6510f4de3fb` on 2026-12-10 for Carbon review, detail design, and SPipe/SSpec verification execution).  
**Scope:** CLI, GUI, TUI, web/mobile UI, configuration, SSpec, SPipe, SCI, Caret, LSP and plugin/app packaging.

> **Carbon Synchronized Companion Suite (`release/1.0.0` at `6510f4de3fb`, 2026-12-10):**
> - **Local Research (WP0 Baseline):** [conceptual_interface_sdn_sspec_help_config_carbon.md](../../../01_research/local/conceptual_interface_sdn_sspec_help_config_carbon.md)
> - **Domain Research:** [conceptual_interface_sdn_sspec_help_config_carbon.md](../../../01_research/domain/conceptual_interface_sdn_sspec_help_config_carbon.md)
> - **Feature & NFR Requirements:** [Feature Requirements](../../../02_requirements/feature/conceptual_interface_sdn_sspec_help_config_carbon.md) · [NFR Requirements](../../../02_requirements/nfr/conceptual_interface_sdn_sspec_help_config_carbon.md)
> - **Carbon Review & Replan (WP0–WP11):** [conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md](conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md)
> - **Carbon Architecture v1:** [conceptual_interface_sdn_sspec_help_config_carbon_v1.md](../../../04_architecture/conceptual_interface_sdn_sspec_help_config_carbon_v1.md)
> - **Carbon Detail Design v1:** [conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md](../../../05_design/conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md)
> - **TUI & GUI Mockups:** [TUI Design](../../../05_design/conceptual_interface_sdn_sspec_help_config_carbon_tui.md) · [GUI Design](../../../05_design/conceptual_interface_sdn_sspec_help_config_carbon_gui.md)
> - **System Test Plan & Agent Tasks:** [System Test Plan](../../sys_test/conceptual_interface_sdn_sspec_help_config_carbon.md) · [Agent Tasks](../../agent_tasks/conceptual_interface_sdn_sspec_help_config_carbon.md)

## 1. Decision

Introduce a shared **Conceptual Interface Definition (CID)** in existing SDN syntax. It defines application-facing intents, parameter and result types, stable identities, constraints, and relationships to concrete surfaces. It is not a new language or an application execution engine.

Use three existing surface families — CLI, UI and configuration — plus executable SSpec help scenarios for each. Generate all public help and examples from their contracts and SSpec. Support a deliberate, loss-aware reverse synchronization tool for changes made in existing concrete definitions. Prefer reusing existing CLI/SCI, UI, SDN, traceability and docgen owners.

“CDN config item definition” is interpreted here as an SDN-based configuration definition (schema), distinct from runtime configuration values. If CDN is intended as a named existing Simple format, map that format to the same IR rather than introduce a second schema syntax. No distinct CDN configuration format was established in the inspected sources.

### 1.1 Authoring and execution ownership

| Artifact | Owns | Does not own |
|---|---|---|
| app.interface.sdn | Conceptual operations, typed parameters/results, IDs, shared semantic constraints, stable mappings | Executable handlers, physical widgets, user values, authority grants |
| Existing CLI declaration / composition SDN / SCI source | Command paths, aliases, positional grammar, flags, CLI-only constraints, availability, route bindings | Independent copies of conceptual parameter types/defaults |
| Existing .ui.sdn / UI code | Surface IDs, controls, layout, keybindings, labels, roles and renderer extensions | Independent copies of conceptual operations |
| app.config.schema.sdn (or current equivalent) | Groups, keys, typed schema, defaults, sources, reload and validation policy, custom handler IDs | Actual user values/secrets |
| *.config.sdn or existing config files | User/environment-specific values | Schema, runtime help, authority policy |
| CLI/UI/config help SSpec | Help narrative, examples, error/recovery guidance, real assertions and evidence | Redefining option types/defaults or granting permissions |
| Existing app implementation | Business operations, state, invariants and side effects | Duplicated public metadata |
| Trusted policy | Permission decisions, allowed providers, grants | Help or presentation |
| Generated artifacts | Read-only projections of inputs, tagged with hashes | New editable authority |

CID is the authoring anchor for semantics; concrete surfaces remain authoritative for their own local presentation fields. SSpec is the authoring anchor for help prose/examples and verification. The help catalog is a generated join, not manually authored.

## 2. Current infrastructure audit

These are observations from specific files on release/1.0.0. Presence of a source file or a document is not proof that the deployed binaries pass its tests.

| Existing owner / evidence | Verified source or design observation | Update required |
|---|---|---|
| [CLI help generator](https://github.com/ormastes/simple/blob/release/1.0.0/src/lib/nogc_sync_mut/composition/cli_help_gen.spl) | SCI option-route projection includes spelling, aliases, value mode, scope and short help; deterministic help index | Extend route metadata and link stable concept/parameter/topic IDs. Reuse renderer and completion logic. |
| [SCI extension builder](https://github.com/ormastes/simple/blob/release/1.0.0/src/lib/nogc_sync_mut/composition/sci_extension_builder.spl) | SDN composition source lowers to section-10 extension routes, validating provider binding | Add interface-to-existing-route adapter; no competing command registry |
| [Minimal bootstrap composition guide](https://github.com/ormastes/simple/blob/release/1.0.0/doc/07_guide/compiler/minimal_bootstrap_configuration_composition.md) | static core, immutable SCI, admitted provider artifacts; no runtime text merging/scanning for launcher | Keep this invariant. Build-time projection only for core/SCI; separate app settings runtime path. |
| [CLI args spec](https://github.com/ormastes/simple/blob/release/1.0.0/test/03_system/feature/usage/cli_args_help_spec.spl) | Calls real cli_parser.generate_help; explicitly not end-to-end compiler test | Add deployed CLI help/parse/dispatch/completion tests |
| [Generated CLI manual](https://github.com/ormastes/simple/blob/release/1.0.0/doc/06_spec/03_system/feature/usage/cli_args_help_spec.md) | Inspected mirror retains old hand-typed expectations whereas executable spec calls real generator | Freshness check and qualified docgen refresh; never use stale mirror as authority |
| [CLI alignment spec](https://github.com/ormastes/simple/blob/release/1.0.0/doc/06_spec/unit/app/cli_help_alignment_spec.md) | Documents drift among handwritten help, dispatch and table; tests compare source inventories | Keep drift gate until generated parsing/register/dispatch equivalence is proven; current drift count not measured |
| [UI semantic contract](https://github.com/ormastes/simple/blob/release/1.0.0/doc/06_spec/unit/app/ui/semantic_contract_spec.md) | Semantic snapshots include stage/status, IDs, capabilities and command dispatch | Add concept/topic/scenario references, query source-spans and revision binding |
| [UI CLI grammar](https://github.com/ormastes/simple/blob/release/1.0.0/src/lib/common/ui/access_cli_grammar.spl) | Shared list/snapshot/surface/find/act/history, typed request/result/error and action safety | Extend same owner with help and awaited semantic observations |
| [UI rendering guide](https://github.com/ormastes/simple/blob/release/1.0.0/doc/07_guide/app/ui/ui_render.md) | Text/HTML rendering and SSpec screenshot/TUI capture conventions | Publish per-surface verified help steps and captures |
| [A2UI dynamic interface design](https://github.com/ormastes/simple/blob/release/1.0.0/doc/05_design/a2ui_dynamic_app_interfaces.md) | Proposes trusted app.interface.sdn, resource/query/command declarations, screen SDN, separate authority | Extend its interface contract rather than invent unrelated schema; verify implementation separately |
| [SDN schema helpers](https://github.com/ormastes/simple/blob/release/1.0.0/src/lib/common/sdn/schema.spl) | Typed optional/required decoding, accumulated errors and span mapping | Generate group decoders on existing helpers, strict profile where needed |
| [Legacy app config](https://github.com/ormastes/simple/blob/release/1.0.0/src/lib/nogc_sync_mut/src/config.spl) | Typed Log/DI/Parser/AOP/Execution and aggregate AppConfig; legacy rt_file_read/rt_sdn_parse | Migrate to common pure-Simple SDN and typed group access without breaking compatibility |
| [Caret messaging config](https://github.com/ormastes/simple/blob/release/1.0.0/src/app/llm_caret/messaging/config.spl) | Typed SDN groups and explicit validation | Pilot schema import, group validators and secret references; preserve current behavior |
| [DI config loader](https://github.com/ormastes/simple/blob/release/1.0.0/src/compiler/00.common/di_config.spl) | Existing lazy/eager service profiles; lightweight line parser for bootstrap | Separate service laziness from configuration-group laziness; avoid enlarging bootstrap closure |
| [SCV config architecture](https://github.com/ormastes/simple/blob/release/1.0.0/doc/05_design/scv_config_v1.md) / [commands](https://github.com/ormastes/simple/blob/release/1.0.0/src/app/scv/config_commands.spl) | Strict versioned config, bounded capture, effective inspection and separate authority | Pilot config schema/help/config effective projection; do not relax strict decoding/authority |
| [SSpec maintenance architecture](https://github.com/ormastes/simple/blob/release/1.0.0/doc/04_architecture/sspec_documentization_maintenance.md) | Canonical spipe-docgen, parser reuse, rules, EasyFix, score, suppression | Add interface help quality and trace edges through current owners |
| [Traceability SDN design](https://github.com/ormastes/simple/blob/release/1.0.0/doc/05_design/app/traceability_cli_sdn_v1.md) | Shared traceability owner and bounded analyzed snapshots; qualification limitations explicitly recorded | Add typed interface nodes/edges to existing graph; preserve incomplete/qualified distinction |
| [Strictness tiers](https://github.com/ormastes/simple/blob/release/1.0.0/doc/07_guide/language/strictness_tiers.md) | Stable lint names, @allow/@warn/@deny and tracking_traceability | Register per-edge warning codes and scoped suppressions, not a separate lint engine |

**Gap conclusion:** The existing parts are complementary, but a unified conceptual contract, round-trip synchronization, per-item help SSpec links, grouped lazy config and an end-to-end interface graph were not established by this audit. Verify current implementation breadth in work package WP0; do not reinterpret absence from this sampled inventory as a proof of absence.

## 3. Architecture

```mermaid
flowchart TD
    CID[Conceptual interface SDN] <--> SYNC[Interface sync and validation]
    SYNC <--> CLI[CLI definitions]
    SYNC <--> UI[UI definitions]
    SYNC <--> CFG[Config schema]
    CLI --> IR[Typed interface IR]
    UI --> IR
    CFG --> IR
    CID --> IR
    IR --> P[Runtime projections]
    IR --> H[Help catalog projection]
    S[SSpec help and scenarios] --> H
    S --> T[SSpec runner]
    P --> APP[Live app]
    APP --> T
    T --> E[Qualified evidence]
    E --> H
    H --> TRACE[Traceability and Caret]
    IR --> TRACE
```

The development pipeline may parse, synchronize and validate all inputs. The runtime uses only compiled descriptors, indexed help and configuration group readers. Neither runtime startup nor F1 runs SSpec or generates documentation.

### 3.1 MDSOC+ responsibilities

Use existing capsule/module paths when found; names below are proposed logical roles, not mandatory new directories.

| Layer | Owner / module responsibilities |
|---|---|
| Common pure domain | Interface IDs, type/value constraints, descriptor IR, provenance, link graph, normalized field comparison |
| Common SDN | Canonical parser, AST/span access, strict validation, lossless edit support where available |
| Interface application capsule | Scan, resolve, import/export, diff, synchronize, plan/apply, generate, report |
| CLI projection | Existing CLI parser/spec and SCI option-route owners; generated help/route tables |
| UI projection | Existing common.ui access and A2UI/SimpleUI interface adapters; context help |
| Config projection | Generated group schema/typed decoder/accessors; canonical settings service |
| Help projection | Existing SPipe docgen, plus indexed topic bundles, format renderers |
| Devtools | LSP diagnostics, EasyFix, SCV-aware editing, Caret traceability, SSpec runner adapters |
| Runtime | Pure Simple nogc_async_mut group service; common synchronous/noalloc views where possible, adapters to GC/sync profiles |

Keep domain pure and inward dependency direction. Do not import UI, network, compiler or test runner from config/CLI/help core. The app composition root wires ports and optional providers. No new rt_* dependencies; use existing pure Simple SDN and sosix/HAL-based I/O ports. Preserve stable provider ABI boundaries.

## 4. SDN conceptual contract and three surface definitions

### 4.1 Example (proposal, normalize to actual SDN grammar in WP1)

Concept: parallel build jobs, available as CLI input, GUI/TUI preference, and persistent setting. A single typed constraint is shared; the user preference is distinct from an explicit invocation override.

```sdn
schema: simple.interface.v1
namespace: simple.build
version: 1
concepts:
  parallel_jobs:
    id: simple.build.parallel_jobs
    kind: parameter
    type: jobs_count
    constraints:
      min: 1
      max: 1024
      special: auto
    default: auto
    feature: BUILD-PARALLEL
    requirements: ["REQ-BUILD-PARALLEL-001"]
    links:
      cli: ["simple.build.jobs"]
      ui: ["ide.build.jobs"]
      config: ["build.execution.jobs"]
  build:
    id: simple.build.run
    kind: command
    parameters: ["simple.build.parallel_jobs"]
    result: BuildResult
    handler: build.run.v1
```

Keep globally unique qualified IDs independent from spellings, labels, paths and source locations. A concept can map to zero or multiple surfaces. Explicit not-applicable declarations (with reason) are valid. No forced fake GUI for a headless flag, no fake CLI for a visual gesture. Parameter mapping can be identity, reversible named conversion, or one-way projection; loss of information must be explicit.

CLI surface (overlay on existing cli:/SCI metadata, not a second command catalog):

```sdn
schema: simple.cli.interface.v1
items:
  jobs:
    id: simple.build.jobs
    concept: simple.build.parallel_jobs
    command: simple.build.run
    spellings: ["--jobs", "-j"]
    value_mode: required
    value_name: N
    value_source: invocation_override
    help_spec: help.cli.build.jobs
```

UI surface (extend existing .ui.sdn or extracted live binding):

```sdn
schema: simple.ui.interface.v1
items:
  jobs:
    id: ide.build.jobs
    concept: simple.build.parallel_jobs
    role: input
    value_binding: build.execution.jobs
    action: build.settings.set_jobs
    help_spec: help.ui.build.jobs
    gui:
      widget: spinbox_with_auto
      placement: settings.build
    tui:
      widget: select_or_number
      key_binding: ctrl_j
```

Config definition (schema only, not values):

```sdn
schema: simple.config.schema.v1
groups:
  execution:
    id: build.execution
    owner: build
    load: lazy
    reload: transactional
    depends_on: []
    items:
      jobs:
        id: build.execution.jobs
        concept: simple.build.parallel_jobs
        key: jobs
        persistent: true
        scope: [user, workspace]
        help_spec: help.config.build.jobs
```

A separate existing app config can contain user data such as `execution: {jobs: 8}`. No user data is imported into CID. The example is design notation: use the real parser's admitted mapping/table syntax and typed union representation, not a new parser extension merely for compact notation.

### 4.2 Concept vs binding vs resolved value

- A concept describes what a parameter/action means; a binding describes how one surface exposes it.
- Use field references rather than copied types/defaults. Generated legacy duplicate fields must carry provenance and match their source.
- Parameter defaults are canonical; any legitimate surface-specific default must be declared as an explicit override with its scope and rationale. User preferences are values, not defaults.
- Distinguish omitted, null, auto, literal zero, explicit default, and value from a lower precedence layer. Never collapse them to a string.
- Keep command, parameter, config key, widget, shortcut, help topic, requirement and scenario as separate node kinds.
- Support computed/derived read-only settings and a separate explicit setter command with a reversible mapping where appropriate.
- Keep error IDs, effects, permissions, aliases, introduced/deprecated versions, capability predicates, units, secret classification and localization message keys in typed metadata.

## 5. Bidirectional synchronization (safe authoring, deterministic build)

### 5.1 Field-level ownership

Forward: CID shared fields -> concrete schema/CLI/UI references or generated projections. Backward: changes in legacy typed declarations or editable concrete bindings -> candidate patches of CID/shared links. Local fields stay local. SSpec help text is not reconstructed from a rendered tooltip, README or help output.

| Change | Default synchronization behavior |
|---|---|
| New CLI command or arg | Propose concept and binding; propose skeleton CLI help SSpec |
| New config schema key | Propose typed concept/link and config help scenario; do not read user value files |
| New UI action/control ID | Link existing concept by explicit ID, or propose a new concept; do not infer from display label alone |
| CID range/type change | Regenerate dependent descriptors, list incompatible values or handlers; require migration |
| CLI alias added | Update CLI binding only |
| GUI control style / TUI shortcut change | Surface-only change, update affected help variant and tests |
| New help example | Update authored help SSpec only, then regenerate examples |
| Hand edit generated file | Warn, no automatic reverse; optionally inspect as unsupported diff |
| Rename / removal | Preserve stable ID, aliases/deprecation or tombstone; require explicit mapping for breaking removal |

### 5.2 Existing-owner integration

Prefer SPipe/EasyFix previews and SCV structural SDN diff/merge over a custom text rewrite framework. Reuse SDN spans and parsed SPL declarations; avoid regex-based semantic extraction. Support edits to manual CLI and UI registration during migration with source AST patches only when representable.

Proposed CLI (route through existing tools if suitable; do not duplicate their core logic):

```sh
simple interface scan --app build
simple interface check --app build
simple interface sync --app build --direction from-cli --dry-run
simple interface sync --app build --direction from-config --dry-run
simple interface sync --app build --direction from-ui --dry-run
simple interface sync --app build --direction reconcile --dry-run
simple interface sync --apply-plan PLAN_ID
simple interface generate --app build
simple interface explain simple.build.parallel_jobs
```

### 5.3 Reconciliation algorithm

1. Capture immutable source revision / exact content hashes for CID, definitions, help SSpec and previous successful sync base. Parse each with canonical owner.
2. Normalize shared fields and preserve local/unknown fields, comments, source spans and ordering in editable AST. Use semantic identity; label similarity can suggest but cannot auto-link.
3. Compute three-way field-level delta from base, CID and each surface. If baseline absent, only explicit stable-ID matches can auto-propose; unresolved duplicates are conflicts.
4. One-sided change: update the field owner or regenerate the dependent projection. Both sides same semantic change: reconcile. Divergent shared values, ownership ambiguity, delete/modify or non-invertible conversion: conflict, no silent winner.
5. Create a deterministic patch plan with preconditions, affected IDs, dependency closure, diagnostics and rollback record. Empty diff must produce no writes.
6. Apply only explicitly selected plan to authored files after hash recheck. Validate staged entire graph before atomic commit or transactional multi-file journal with crash recovery. Abort on concurrent edits.
7. Generate affected assets from the validated revision, then publish a manifest only after all outputs succeed. Leave previous generation usable. Preserve independent local data and runtime settings.

Use lens-inspired round-trip properties over the representable portion: read-after-write equals desired normalized view; no-op write preserves source; repeated generation produces identical bytes. For lossy mapping, reverse edits are refused or require an explicit reducer. Do not claim unrestricted reversible generation.

## 6. Three SSpec help families and generated outputs

Use current SSpec executable .spl, existing describe/it/expect/step, @req, @manual_section and @capture metadata. Add typed help bindings via existing metadata parsing. Example annotations below are proposed, not current syntax.

| SSpec family | Link | Generated outputs |
|---|---|---|
| CLI help SSpec | Command/option/arg ID, concept ID | short/long help, usage, man page, completions, JSON/SDN/LLM help, error/hint examples |
| UI help SSpec | Action/widget/topic ID, concept ID | F1, tooltip, field hint, command palette, tutorial, keybinding guide, GUI/TUI/web/mobile variants |
| Config help SSpec | Group/key ID, concept ID | schema reference, typed default/range, example config, precedence/reload/restart information, config detail/doctor, settings form guidance |

Example CLI help SSpec:

```simple
# @help_topic help.cli.build.jobs
# @interface simple.build.jobs
# @req REQ-BUILD-PARALLEL-001
# @manual_section Parallel build jobs
describe "Configure build jobs":
    it "Accepts an explicit worker count":
        step("Build a fixture using four jobs")
        val result = run_deployed_cli(["build", "--jobs", "4"])
        expect(result.exit_code).to_equal(0)
        expect(result.effective_jobs).to_equal(4)

    it "Rejects a non-positive count":
        val result = run_deployed_cli(["build", "--jobs", "0"])
        expect(result.error_id).to_equal("CONFIG-RANGE")
```

Config help SSpec:

```simple
# @help_topic help.config.build.jobs
# @interface build.execution.jobs
describe "Persistent build worker settings":
    it "Resolves a workspace preference":
        val config = fixture_config(workspace_jobs: 8)
        expect(config.execution().jobs).to_equal(8)

    it "CLI explicit value overrides workspace":
        val effective = resolve_fixture(workspace_jobs: 8, cli_jobs: 4)
        expect(effective.jobs).to_equal(4)
        expect(effective.jobs_source).to_equal("cli")
```

UI help SSpec:

```simple
# @help_topic help.ui.build.jobs
# @interface ide.build.jobs
# @targets gui,tui
describe "Set the build worker preference":
    it "Updates the setting through the live UI":
        step("Open Build settings")
        ui.invoke("settings.build")
        ui.set_value("ide.build.jobs", 8)
        ui.invoke("settings.apply")
        ui.wait_value("settings.status", "saved")
        expect(ui.value("ide.build.jobs")).to_equal(8)
        expect(config_read("build.execution.jobs")).to_equal(8)
        # @capture: ui_state("build_jobs_saved")
```

All helper APIs are illustrative. Implement using existing runner and UI transport; no generated hardcoded expected string pretending to be real output. Assertions may use an independent fixture expectation; generator must not be the only oracle for its own output.

### 6.1 Generation rules

- Extract typed public metadata from the resolved graph and narrative from authored help SSpec. Never guess semantics from arbitrary imperative test statements.
- Short descriptions, prerequisites, warnings, troubleshooting, examples and procedure steps are authored in SSpec; structural values are joined from contract IDs. Do not require duplicate prose across surfaces: inherit concept-level narrative with surface overlays, locale keys and target qualifiers.
- Help examples should be public-marked and run with deterministic fixtures; draft or unverified examples labeled accordingly. Internal-only tests excluded.
- Generate short static CLI help independently of expensive detail. Detailed catalog lazy-loaded by topic and locale; use existing spipe-docgen for manual output.
- Verification receipt binds source SSpec, contract generation, live binary/provider IDs, target, fixture, result and captured artifacts. Only matching passing receipts may mark a scenario verified. Unavailable or skipped is not passed; stale evidence not shown as fresh.
- For GUI/TUI extensions, a common scenario provides shared intent, while target-specific steps capture actual navigation/control differences. No assumption that GUI and TUI layout or shortcuts are identical.

### 6.2 User-facing surfaces

| CLI | GUI/TUI equivalent | Notes |
|---|---|---|
| `simple build --help` | Build help topic | Basic static help; no provider initialization |
| `simple help build --option jobs` | F1 on Build Jobs | One semantic/topic ID |
| `simple config help build.execution.jobs` | Settings field help | Schema, default, example, reload semantics; no secret values |
| `simple config explain build.execution.jobs` | Settings “why this value?” | Explicit authorized effective-value inspection with source/layer, redaction |
| `simple config schema --group build.execution` | Generated settings editor | Schema only; no reads of unrelated settings |
| `simple help search jobs` | Help center search | Indexed topic data |
| `simple help build --format sdn` | LLM/Caret structured view | Versioned bounded response |
| `simple help build --verify` | Evidence tab | Per-target receipt status |

All spellings in this table are proposed extensions subject to existing command compatibility. Existing command paths remain supported.

## 7. UI testing using the same textual semantic interface

Reuse common.ui.access_cli_grammar, UiAccessSnapshot, SemanticUiCommand, live T32/GUI/WM adapters and current UI capture infrastructure. SSpec's typed in-process adapter and independent CLI process transport use the same descriptor/action/query logic. Add only missing operations for wait, help resolution, target-specific navigation and capture.

```mermaid
flowchart TD
    S[Portable SSpec scenario] --> T[Typed UI test client]
    T --> A[Existing semantic access grammar]
    A --> G[Live GUI adapter]
    A --> U[Live TUI adapter]
    A --> W[Live web or mobile adapter]
    G --> R[Snapshot, actions, events]
    U --> R
    W --> R
    R --> E[Assertions and evidence]
```

Semantic snapshot fields: stable instance and contract IDs; surface/window; role, name, capabilities; enabled/visible/focus/state; typed redacted value; permitted actions; help/feature refs; frame/revision. Repeated widgets use stable domain keys. Do not expose sensitive fields, internal tokens or unrelated app data.

Use bounded event-driven waits rather than sleeps; fail on unavailable adapter, stale revision, ambiguous target, unsupported action, timeout or incomplete snapshot. Record session ID and causally correlated action/outcome. Destroy fixture sessions cleanly. Never route test actions through a shadow model that bypasses the live app/UI event handler.

Test hierarchy:
1. unit: domain, descriptor, parser/decoder, renderer and binding invariants;
2. integration: live semantic tree, actions, config write outcomes, F1 resolution;
3. deployed system: real CLI/TUI/GUI transport, actual provider and executable;
4. actual physical input: keyboard, pointer/touch, focus, hit-test, accessibility;
5. targeted visuals and animation: native renderer, theme, clipping, frame progression.

Existing screenshot/TUI artifact paths remain authoritative. Use real UI capture and comparisons for renderer-sensitive tests. Semantic tests alone cannot establish visual correctness. GUI/TUI-specific scenarios may supplement the shared suite. Do not generate and execute arbitrary product actions merely from untrusted help content.

## 8. Configuration definition and high-performance grouped runtime

### 8.1 Configuration schema (declaration) vs value (instance)

The canonical config definition describes each group, key, data type and schema version, default factory/constant, bounds, enum, aliases, migrations, merge rule, origin sources, access policy, secret classification, lifecycle, help SSpec ID and owner. A config file supplies values only. Schema lookup and generated config help must not initialize any provider or load actual credentials.

Support three workloads, with the same logical schema:

| Workload | Storage and load policy |
|---|---|
| Bootstrap/launcher composition | Existing immutable admitted SCI, built from SDN before launch; no overlays/scan at startup |
| Ordinary app configuration | Typed independent groups; indexed snapshot/manifest; async lazy resolution on first consumer |
| Embedded/noalloc | Generated static constants/packed bounded tables; explicit group initialization, no heap or filesystem required |

Do not apply app hot-reload or overlays to trusted launcher/provider lock tables. Their publication and admission stay with SCI.

### 8.2 Group design

Group by consumption and consistency, not by arbitrary line count. Example groups:

| Group | When loaded | Dependencies | Lifecycle |
|---|---|---|---|
| bootstrap | Required startup only | None | Immutable/restart |
| build.execution | First build request | optional platform limits | Per-invocation snapshot |
| build.backends | First backend resolution | execution if necessary | Per-session or restart |
| ui.theme | First renderer/appearance screen | none | Live reload |
| ui.keybindings | First interactive input routing | none | Live reload |
| debug.session | First debug operation | none | Per-debug-session |
| db.connection | First database use | secret ref metadata | Reconnect/restart |
| telemetry | Only if enabled/admitted | none | Live reload |
| help.catalog | First detailed help request | static topic index only | Package generation |

Cross-group constraint dependencies form an explicit DAG. Detect cycles at definition validation; coalesce groups that need atomic cross-group updates or select a consistency cohort. Never load all groups merely because one getter is called. Avoid one-file-per-key overhead; use group blocks within a package or per logical group files, chosen by measurements.

### 8.3 Typed API and custom interface

Generated typed facade with optional app-owned extensions; conceptual signature, not a claim of existing APIs:

```simple
struct BuildExecutionConfig:
    jobs: JobsCount
    optimize: BuildOptimization
    incremental: bool

trait ConfigGroupCodec<G>:
    fn decode(input: ConfigGroupView) -> Result<G, ConfigIssues>
    fn validate(value: G, context: ValidationView) -> Result<(), ConfigIssues>

# Async acquisition; no synchronous I/O on the calling UI thread.
async fn execution_config(ctx: AppConfigContext) -> Result<ConfigLease<BuildExecutionConfig>, ConfigError>:
    await ctx.groups.acquire(BuildExecutionGroup)

fn effective_jobs(config: BuildExecutionConfig, overrides: BuildArgs) -> JobsCount:
    overrides.jobs ?? config.jobs
```

Custom code may implement a typed codec, pure normalizer, schema migration, cross-field validator, computed default, UI editor or CLI converter using registered stable handler IDs. It must declare read dependencies, version, failure semantics, supported target, memory/latency bounds and secret classification. Validate that custom handler type matches schema during build/registration. Do not dynamically eval expressions from config. Help uses declarative metadata and SSpec, not execution of custom code. Custom validators do not implicitly grant permissions. Changes with effects use normal application commands and separate authority.

Generate:
- typed enums/records/default constructors and immutable snapshot accessors;
- generated strict decoder on shared SDN helpers, preserving missing vs invalid vs omitted distinctions;
- constraints, editor hints, enum completion and error IDs;
- config schema docs, minimal and complete sample configuration, annotated defaults;
- schema and group dependency manifest;
- migration stubs (complex migrations explicitly authored and tested);
- UI settings descriptors and CLI config get/set schema metadata;
- optional JSON Schema export with limitations stated (e.g. custom constraints not representable).

Bind types rather than parse stringly-typed paths on hot paths. Runtime field IDs may be compact dense integers local to a schema generation; canonical cross-version links retain stable text IDs.

### 8.4 Resolution and layering

Resolve policy in two distinct steps: permitted value sources, then ordered overlay.

Recommended ordinary precedence (adapt existing behavior and explicitly mark per-item overrides): built-in default -> installed app defaults -> system policy-allowed defaults -> user profile -> workspace/project -> permitted environment -> explicit invocation CLI/session/UI override. An administrator lock or separate authority constraint is not merely a lower-priority default. No override can bypass it.

Specify merge by item: replace scalar, keyed map merge, explicitly append set/list, or reject multiple definitions. Reject ambiguous duplicate key, unknown required field, invalid types and incompatible schema version. Unknown optional fields may be retained only under explicitly permitted extension namespaces. Do not silently replace an invalid provided value with its default. Produce aggregate diagnostics with spans. Keep source/layer provenance for explain, config diff and audit, subject to redaction.

A GUI setting change should call the same typed setting write port as config CLI; never overwrite an unrelated higher precedence value without showing the addressed layer. Distinguish temporary override and persistent user action. Preserve comments and unknown extension data in supported editable value sources.

### 8.5 Async lazy load, single flight and immutable revisions

```mermaid
stateDiagram-v2
    [*] --> Unloaded
    Unloaded --> Loading: first acquire
    Loading --> Ready: decode and validate
    Loading --> Failed: typed failure
    Ready --> Ready: acquire shared lease
    Failed --> Loading: explicit retry or new revision
    Ready --> Retired: publish new generation
    Retired --> [*]: no outstanding leases
```

Implementation:
1. Open a lightweight group index or immutable in-memory manifest. Core initialization must not parse all value groups or help detail.
2. First async acquisition by group ID and snapshot generation registers a single-flight task. Concurrent readers await the same future; independent groups pipeline I/O and decode.
3. Bounded async read (sosix I/O) -> strict typed decode -> merge allowed layers -> validate -> immutable publish. Avoid holding locks across await, file I/O, decoder or user validator.
4. Use immutable / revision-immutable group buffers and typed lease handles. Retain active revision until readers release. Common hot access = already acquired typed reference; no per-field awaiting, allocations, hashing, lock or SDN parse.
5. Cancellation of one waiter must not cancel shared initialization needed by others. Bound work; handle all-waiter cancellation, retries, timeout, and dependency cycle errors.
6. Cache explicit failed status for current revision, with retry policy; never publish a partial value. Distinguish missing permitted optional file from unreadable/corrupt file.
7. Eviction retains tiny metadata; only idle/unpinned groups can be reclaimed. Bound cache by bytes and group count; pin startup/active hot groups, optional prefetch based on measured domain usage.
8. A read obtains an explicit generation/cohort. If multiple groups participate in one action, resolve consistent group leases from one snapshot; no mixture of old/new required cohorts.

Performance options:
- Small apps: one compact SDN document, laziness for decoded/materialized groups only; parse/index once on first demand, not on every access.
- Large apps: build-time static schema pack + indexed group blocks or partitioned config inputs. Lazy I/O claims require actual section/group offsets or separate files. A full SDN parse followed by delayed struct construction is not lazy disk I/O.
- Package-generated defaults: mmap/read-only packed data where supported; validate offsets, version and artifact identity. No pointer/layout-dependent stable ABI.
- Editable text: capture a consistent source revision, then build group index or compiled normalized cache at controlled load/update boundary. If a monolithic source must be fully scanned, measure and disclose that cost.
- Cache key = schema revision, source snapshot/content digests, precedence policy, relevant environment/CLI inputs, target and dependency revisions. Never include secret bytes in public hashes or logs; use protected origin identity/version where appropriate.
- Do not pre-generate large duplicate manuals or schemas per config group; deduplicate shared strings and common metadata; package detailed docs separately/load on demand.

### 8.6 Reload and configuration updates

Config changes are staged. Validate new changed group(s) and their dependent consistency cohort before publishing one immutable generation. Unchanged groups can share prior immutable buffers when provenance permits. Failed validation leaves current generation active and reports candidate errors. Required startup settings missing on an initial load fail explicitly. A setting with restart-required lifecycle is accepted as pending only if policy permits; runtime effective value stays current until restart.

Write path:
- typed update command validates input, permission, target layer and expected revision;
- preview effective changes and reload implications;
- stage minimal editable AST changes using existing SDN tooling;
- apply atomically (or journaled multi-file update), conditional on version; preserve external edits via conflict response;
- publish only after durable write and required validation, then notify subscribers with changed IDs; rollback on failure;
- async watcher debounces changes, uses hashes rather than mtime as sole signal, handles deletion and resource limits.

Config **help** never needs user values. Config **explain** may inspect authorized current values, never reveal secret material; show secret references as redacted. Documentation, receipts and traces contain only sanitized fixtures. Keep secrets in existing credential/secret storage, not generated schema or help assets.

## 9. Traceability, warning and individual suppression

Extend existing traceability and lint engines, retaining their snapshot identity rules. Add graph nodes for concept, concrete CLI arg, UI control/action, config item/group, help topic, SSpec scenario, source binding, provider capability, generated artifact and test receipt. Typed edges: defined_by, implements, exposes, maps_to, reads, writes, documented_by, tested_by, generated_from, verified_by, requires. Each edge records owner, target predicate, source span, revision/semantic digest and optional explicit not-applicable reason.

Minimum checks:
- public item -> concept -> feature/requirement (both directions except documented exemptions);
- public item -> help SSpec topic -> generated output;
- help example -> executable SSpec -> evidence matched to target and revision;
- conceptual operation -> admitted handler and relevant concrete binding;
- config key -> group + type/default/source/reload policy -> runtime reader/writer when applicable;
- actual UI semantic element -> action/help topic -> live test;
- missing references, stale mirrors, orphan help, duplicate IDs, invalid type mapping, mismatched scope/capability, stale artifact digest and unsupported platform claim;
- declared reference to a nonexistent target is a broken link, not merely unverified.

### 9.1 Lint codes and default severity

These are proposed stable codes; check collision with current registry before assignment.

| Rule | Default | Meaning |
|---|---|---|
| IFTR001 / interface_missing_concept | warn | Concrete public item lacks concept link |
| IFTR002 / interface_dangling_link | warn | Linked target cannot be resolved |
| IFTR003 / interface_missing_help | warn | Public CLI/UI/config item lacks linked help SSpec |
| IFTR004 / interface_missing_scenario | warn | User-facing contract missing required executable coverage |
| IFTR005 / interface_stale_artifact | warn | Help/catalog projection hash mismatches source |
| IFTR006 / interface_orphan_topic | warn | Help topic no longer has public binding |
| IFTR007 / interface_unverified_claim | warn | Published example/evidence not qualified for target |
| IFTR008 / interface_mapping_drift | warn | Shared type/default/range differs across authored surfaces |
| IFTR009 / interface_missing_binding | warn | Concept or declared action lacks applicable real binding |
| IFTR010 / interface_invalid_suppression | warn | Expired, unmatched, unowned or excessive suppression |

Structural admission errors (duplicate identity, malformed schema, incompatible generated handler types, dangerous/invalid authority, corrupt data, conflict at apply, broken mandatory runtime binding) must remain errors and cannot be downgraded by trace suppression. Warnings describe traceability gaps and never silently activate invalid contracts. In ordinary development, broken links warn without making unrelated compilations fail. Release/reliable policy may deny selected **unsuppressed** rules and require evidence for public supported surfaces.

### 9.2 Individual scoped suppression tags

Reuse existing @allow/@warn/@deny severity vocabulary; extend parser/linter for exact item+rule+edge selectors, reason, owner, tracking ID and optional expiry. Keep backward compatibility with current simple @allow(rule). Examples below are proposed metadata forms, not assertions of current grammar.

SPL source item:

```simple
# @allow(interface_missing_help) subject=ide.debug.legacy_console reason="Migration to shared topic pending" issue=HELP-218 owner=debug until=2027-02-01
```

SDN item-local metadata:

```sdn
items:
  legacy_console:
    id: ide.debug.legacy_console
    trace_suppress:
      - rule: interface_missing_help
        edge: documented_by
        reason: Migration to shared help topic pending
        issue: HELP-218
        owner: debug
        until: "2027-02-01"
```

SSpec source:

```simple
# @allow(interface_unverified_claim) subject=help.ui.debug.legacy_console target=tui reason="Target not shipped yet" issue=HELP-219 owner=debug until=2027-02-01
```

Prefer a typed not_applicable record for genuinely absent surfaces (e.g. CLI-only tool) rather than suppressing an expected edge. Suppression matches one rule and scoped subject/edge/target, not every trace warning in a file. Record reason, issue, owner and expiry; stale suppression itself warns. Review expiring suppressions. No broad wildcard suppression for supported public APIs without separately reviewed policy.

Warning example:

```text
warning[IFTR003]: public UI action has no help SSpec
  subject: ide.debug.legacy_console
  missing edge: documented_by
  source: apps/ide/debug.ui.sdn:42
  suggestion: add a help topic link or scoped @allow with reason
```

Reports include both visible and suppressed diagnostics, reason and expiration. Suppressed does not mean verified, complete or passing; report coverage denominators honestly. A CLI warning should go to diagnostics/stderr, not break structured stdout. LSP provides go-to-definition across SDN/SPL/SSpec, code actions to scaffold missing links, and related spans; Caret shows graph edges and per-rule warning filters including suppressed/stale.

### 9.3 Incremental checking

Reuse immutable parsed source view and stable graph index. Reverse dependency index identifies affected edges when CID/config/UI/SSpec changes. Do item-local warnings in editor/normal builds; full graph CI validates cross-app/plugin edges. No full repository traversal for single-file compilation or help display. Use content-addressed graph shards and existing SCV snapshots, not a parallel VCS database. Report incomplete capture/evaluation distinctly; no clean result from a timed-out scan.

## 10. Generation, packaging and performance

Artifacts:
- compact command/option descriptor sections projected into existing SCI or current app metadata;
- standard config schema and group indexes, generated typed SPL accessors;
- UI binding metadata referencing stable semantic IDs and help keys;
- HelpCatalog per app/locale/version, compact topic/alias/search index and optional compressed article/evidence blocks;
- generated CLI short text, completions, man page, help schema, GUI/TUI articles and guide Markdown via SPipe;
- source provenance + receipt manifest for traceability.

Reuse existing app/SPK/SCI package identity and provider loader. Optional apps/plugins contribute their own namespaced schema/help sections, with generation compatibility validation. Host loads catalog index only upon discovery as appropriate; help must not execute plugin constructors. Missing plugin/target displays unavailable; do not advertise inaccessible actions as available. Built-in basic help stays usable without heavy dynamic libraries.

### 10.1 Performance and resource guardrails

Do baseline measurements before migration, per host/target (Linux x86/ARM, Windows, macOS, supported embedded). Platforms unable to run a test are marked blocked or unsupported, not passed.

| Metric | Proposed budget / gate |
|---|---|
| Existing core startup and plain --help | No statistically credible regression vs baseline; aspirational <=1 ms additional CPU work, ideally zero |
| Normal source-change build | <=2% wall-clock overhead with interface checks enabled; report median/p95; incremental no-op cache hit |
| Loaded config group access | Typed reference/field path, zero allocs and zero I/O; microbenchmark no slower than equivalent handwritten access |
| First group acquisition | No unrelated group read/decode; concurrent callers 1 physical load per group/generation |
| CLI help, already loaded short metadata | <=1 ms render overhead excluding terminal/process |
| Context help, already loaded catalog | <=5 ms P95; no SSpec execution |
| Search 10k topics | <=20 ms P95 warm, benchmark index build separately |
| Semantic UI query | <=1 ms in-process moderate tree, <=10 ms local session transport target; measure real renderer/event wait separately |
| RSS/storage | No unbounded growth, no duplicate schema/help catalogs across frontends; measure peak RSS and package bytes against migration baseline |
| Reload | Async, no blocking UI thread; only changed dependency cohorts rebuilt, old revisions reclaimed |

Benchmark cold and warm OS caches, 1/10/100/1000 config groups, small/large help catalogs, multi-reader single flight, load failure, reload bursts, optional plugins, disabled features, compiled and interpreted routes when supported. Measure time to first actionable UI, parser allocations/I/O bytes, memory retention, code/package size and build cache hit ratio. Use existing Spy/profiling infra where appropriate, with instrumentation off for final comparable benchmarks. Report actual measurements, not target values as results.

## 11. Compatibility migration and implementation work packages

All phases are pure Simple-first; use current SHS/build/CI infrastructure and canonical test/docgen owner. Start with a narrow real end-to-end slice, then scale. No blanket language grammar changes or new global registry. Use schema evolution, aliases and adapters; preserve CLI behavior/output formats, UI keybindings and config semantics until explicit approved migration.

| WP | Priority | Task and deliverable | Acceptance / dependency |
|---|---|---|---|
| WP0 | P0 | Inventory current SDN interface declarations, SCI commands/args routes, UI semantic registrations, config readers/keys/groups, help SSpec, trace rules; identify duplicate owners and stale mirrors. Pin branch revision. | Source owner map, measured baselines, categorized gaps; no unsupported presence/absence claims |
| WP1 | P0 | Extend canonical SDN interface profile (reuse A2UI design) with typed CID + stable IDs, reference validation; trace graph extractor. | Strict valid/invalid fixtures, versioning, non-UI apps supported; WP0 |
| WP2 | P0 | Implement scan and three-way sync preview/apply using existing SDN/SCV/EasyFix. Initial legacy importer for CLI, UI, config. | Round trip, conflict/refusal, no-op, comments/unknown fields preserved, transactional rollback; WP1 |
| WP3 | P0 | Extend SPipe help metadata/SSpec catalog projection, help topics, receipt freshness and missing-help rules. | Generated CLI/UI/config manuals from one input graph; stale mirror detected; WP1 |
| WP4 | P0 | Project CID and CLI binding to existing CLI spec/SCI/route/help/completion and runtime handler registry. | Deployed CLI parser/dispatch/help parity, no phantom commands; WP1/3 |
| WP5 | P0 | Config schema compiler and typed group runtime, async single-flight, grouped decoder, custom handlers, merge/explain/set/reload. Migrate existing sdns. | Correct precedence, no unrelated reads, concurrency/reload tests, performance gates; WP1/3 |
| WP6 | P1 | Live semantic UI help integration, F1, tooltip, command palette, shared HelpCatalog GUI/TUI adapters and target variants. | Real live controls and contextual topics; WP1/3 |
| WP7 | P1 | Shared typed and textual UI SSpec adapter through existing access grammar, events, wait and captures. | Same scenarios on real targets; independent assertions/evidence, negative adapters fail; WP6 |
| WP8 | P1 | Traceability warnings, exact suppression, LSP, Caret graph, SPipe lint/docgen/EasyFix + CI policy. | All rules individually testable, correct warning/deny/allow scopes, no fake pass; WP1-7 |
| WP9 | P1 | Pilot migration: Simple CLI + build settings, IDE/Office GUI/TUI, Caret messaging, SCV config, T32 semantic access. | Full applicable feature matrix, migration receipts and old interface compatibility |
| WP10 | P2 | Expand app/plugin ecosystem, package integration, offline help, translations, docs and LLM wiki/skills. Retire handwritten metadata only after proving replacement. | Per-app supported-surface inventory and zero unexplained drift |
| WP11 | P2 | Performance, cross-platform verification and release qualification. | Measured resource budgets, test receipts, final audit and rollback plan |

Order: WP0 -> WP1 -> WP2/3 -> WP4/5/6 -> WP7/8 -> WP9 -> WP10/11. Independent activities may overlap, but don't generate production metadata from incomplete admission. Where a pure Simple SSpec runner or provider is not qualified, record TEST_BLOCKED with precise blocker; do not use seed execution as release evidence.

### 11.1 Pilot sequence

1. **Build jobs**: one concept linking existing CLI option, one config group and an IDE setting. Use actual supported spellings/types discovered in WP0; the examples in this document are not a commitment to change existing names/defaults.
2. **Caret messaging**: import existing typed groups and custom validators; demonstrate async lazy config acquisition and secret reference redaction.
3. **SCV config**: preserve strict native validation and effective config semantics; generate help from existing contracts without loosening authority.
4. **Office Calc**: verify real GUI/TUI semantic actions and screenshots; reuse existing test runners and capture infrastructure.
5. **T32**: preserve existing external tool compatibility while mapping existing descriptors/semantic snapshots to CID and help SSpec. Unsupported features explicitly marked.
6. Migrate remaining compiler tools, build/test runners, browser, Caret, IDE, office, developer servers, services and independent projects.

## 12. Acceptance tests and release gates

| Test class | Required examples |
|---|---|
| Contract parsing | Type/default/range validation, invalid references, duplicates, aliases, removed IDs, one-to-many mappings, version mismatch, target applicability |
| Sync | Forward/backward clean edit; disjoint fields; divergent shared field; rename; delete/modify; lossy conversion refusal; unknown fields; edited generated file; concurrent change; partial failure; deterministic no-op |
| CLI | Actual deployed --help/-h, command-specific options, parser acceptance/rejection, default/effective precedence, completions alignment, no initialization on help |
| UI | Actual GUI/TUI live semantic IDs, help resolution/action state, keyboard focus, target overlays, dynamic plugin load, unavailable adapter failure, target screenshots |
| Config | Default/omitted/null, strict errors and aggregate diagnostic spans, all precedence and merge policies, custom validation, migration, permission, secrets redacted, actual read/write |
| Async | 100 parallel first accesses -> one load; independent groups overlap; cancellation/error and retry; no lock across await; consistent revision/cohort; idle eviction while leased; watcher burst |
| Docgen | Public scenarios generate correct outputs, failed/skipped/stale evidence not labeled verified, locale fallback, no internal fixture leakage, deterministic artifacts |
| Trace | Each broken edge warning, source span, per-item suppression isolation, expiry, policy escalation, orphan, incomplete scan, no global wildcard bypass |
| Performance | Startup/build/parse/cache/RSS/storage budgets and resource bounds measured with actual production routes |

Release targets:
- 100% supported public CLI commands/args, UI actions and config items linked or explicitly applicable/exempt with justification.
- Zero phantom CLI routes, undocumented dispatchable public commands, invalid runtime contract, broken generated references and stale claimed verification.
- Zero unsuppressed release-blocking warnings; suppression inventory separately reported, not counted as verified coverage.
- Unit coverage >=95%, integration coverage >=85% for new shared owners, consistent with project policy; use meaningful independent oracles.
- Supported-target acceptance matrix complete or release disposition explicit. Do not silently count blocked targets as passed.
- All generated output reproducible from admitted contracts and matching source receipts.
- No performance, memory or storage regression beyond explicitly approved measured budget; retain baseline comparisons and rollback.

## 13. SPipe, LLM wiki and Caret update

Extend existing SPipe development workflow and LLM wiki:
1. Start from concept/requirement and existing registrations; identify owner before adding anything.
2. Add or update CID item, concrete binding, help SSpec and actual test scenario together.
3. Run focused interface check and preview sync; inspect conflicts rather than blindly applying.
4. Run qualified targeted SSpec, generate catalog/manuals with existing docgen, refresh graph and evidence.
5. Update existing guides on CLI/GUI/TUI/config help, config grouping, custom validators, source precedence and suppression.
6. Provide a compact textual interface catalog for LLM tools (stable IDs, types, examples, errors and available capabilities). No need to scan source to learn basic app commands.
7. Caret presents concept-centered graph, coverage, warnings, suppressed/expired warnings, source locations, generated help previews and per-target verification. LSP provides matching navigation and EasyFix previews.

Suggested Caret view: Feature -> Concept -> {CLI bindings, UI bindings, Config item/group} -> {Help SSpec, generated topic, live scenario, receipts}. Graph links resolve to current admitted revision; stale links are marked, not silently redirected.

## 14. Research / design references

These references motivate the approach; Simple-specific implementation choices remain based on repository contracts and measured evidence.

- Cucumber BDD / executable specs and documentation: https://cucumber.io/docs/ and https://cucumber.io/docs/guides/10-minute-tutorial/
- Clap shared command description, shell completion and man-page generation: https://docs.rs/clap/latest/clap/builder/struct.Command.html ; https://docs.rs/clap_complete/latest/clap_complete/ ; https://docs.rs/clap_mangen/latest/clap_mangen/
- Playwright semantic locators / accessibility snapshots: https://playwright.dev/docs/locators ; https://playwright.dev/docs/aria-snapshots ; https://playwright.dev/docs/accessibility-testing
- JSON Schema annotations: https://json-schema.org/understanding-json-schema/reference/annotations — descriptive annotations and schema defaults are not automatic runtime value application; Simple must define resolution explicitly.
- Foster et al., matching lenses (semantic identity/alignment across reordered structures): https://doi.org/10.1145/1932681.1863572
- Existing Simple sources and designs: linked in section 2. These were read selectively; some repository code searches were rate-limited, and no repository-wide completeness or runtime regression-test result is claimed.

## 15. Final implementation principles

- **One conceptual contract, multiple concrete interfaces, SSpec-derived help.**
- Intents and shared constraints are canonical; CLI/UI/config presentation and runtime values have distinct ownership.
- Bidirectional editing is reviewed synchronization, not two independent authorities or automatic overwrites.
- Do not implement another source parser, command registry, help engine, UI access protocol, config loader or trace graph when a current owner can be extended.
- Keep SSpec and generation costs in devtools; runtime is compact, typed, async where needed, lazy by actual consumption and allocation-free on acquired hot paths.
- Warn broken traceability at the exact item, permit reviewed individual suppression, and preserve strict structural validity and trustworthy release evidence.
- Migrate existing apps incrementally, prove compatibility and performance before retiring old paths.
