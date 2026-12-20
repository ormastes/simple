# Domain Research — Conceptual Interface, SDN Contracts, SSpec Help & Configuration Architecture (Carbon)

**Date:** 2026-12-10 (KST)
**Feature Slug:** `conceptual_interface_sdn_sspec_help_config_carbon`
**Synchronized Baseline:** `origin/release/1.0.0` at `6510f4de3fb2eb0a7f1dba8975a2fc7a64bd7706`

---

## 1. Prior Art & Architectural Lessons Applied to Simple

| Reference Domain | Source | Key Principle Adopted | Simple Carbon Boundary / Guardrail |
|---|---|---|---|
| **BDD Executable Specs** | Cucumber (`cucumber.io/docs`) | Scenario prose, `step("...")` narrative, and assertions live in one executable specification rather than unverified manual markdown. | `spipe-docgen` + `sspec-maintain` generate `doc/06_spec/` and `HelpCatalogV1`; failed, skipped, or hash-mismatched receipts never promote an example to `verified`. |
| **Single-Descriptor CLI Projection** | Rust `clap`, `clap_complete`, `clap_mangen` | One typed command/arg descriptor emits CLI parsing, `--help`, shell completions, and man pages without duplicate tables. | Reuse `CliCommandSpecV1` (`command_registry.spl`), `CliHelpRouteV1` (`cli_help_gen.spl`), and `SciExtensionArtifactV1` (`sci_extension_builder.spl`) rather than building a second command registry. |
| **Semantic UI Accessibility Snapshots** | Playwright locators & ARIA snapshots | Portable UI scenarios address stable semantic roles, names, states, and actions rather than fragile pixel coordinates. | Reuse `UiAccessSnapshot` (`simple.access/v1`) + `SemanticUiCommand` + `ACCESS_OUTPUT_SDN`; semantic snapshot parity complements (never replaces) real pixel/TUI capture tests. |
| **Descriptive Schema vs Runtime Resolution** | JSON Schema Annotations (`json-schema.org`) | Declaring schema defaults/constraints is metadata; runtime resolution, layering, and secret redaction require an explicit policy engine. | Separate `simple.config.schema/v1` (schema/metadata) from `workspace.config.sdn` (values) and `ConfigAuthorityLockV1` (non-bypassable ceilings). |
| **Bidirectional Matching Lenses** | Foster et al., *Matching Lenses* (POPL 2012) | Stable semantic IDs align reordered records across edits while preserving unmodeled local fields (`PutGet` / `GetPut` round-trip laws over representable fields). | Lossless comment-preserving SDN patcher (`lossless_patch_v1.spl`) + explicit `OneWayProjection` reverse-edit refusal + 3-way hash-fenced reconciliation (`cid_sync_v1.spl`). |

---

## 2. Key Design Constraints Derived from Domain Literature

1. **No Total Bidirectional Magic:** General bidirectional AST rewriting across lossy transformations (`OneWayProjection`) is unsound. Carbon restricts automatic reverse sync to identity and explicitly named reversible mappings (`CidConversionKindV1`), refusing lossy reverse edits with `SYNC_LOSSY_CONVERSION_REFUSED`.
2. **Oracle Independence:** Executable SSpec help scenarios must assert against independent fixture oracles (exit codes, resolved config values, semantic UI state, error IDs) rather than comparing generated help text against itself.
3. **Zero Runtime Docgen Cost:** Matching `clap_mangen` build-time generation, SSpec parsing and catalog indexing occur in devtools (`simple_interface`, `spipe-docgen`); runtime `--help`, F1, and config reads consume pre-indexed descriptors with bounded O(1)/indexed lookup.
4. **Honest Denominators in Coverage & Traceability:** Matching `sspec-maintain` and Caret trace v2 policies, suppressed (`@allow`) and `not_applicable` items are tracked in separate buckets and never inflated into `verified` coverage counts.
