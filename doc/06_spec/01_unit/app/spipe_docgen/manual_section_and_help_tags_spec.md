# SPipe Docgen Help Metadata & Manual Section Parser — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [manual_section_and_help_tags_spec.spl](../../../../../test/01_unit/app/spipe_docgen/manual_section_and_help_tags_spec.spl))
**Source SHA-256:** `f96ab6af9bc591d32ba3f9b3153b24c025c4682004e16c9425196cfbe820e3a7`
**Requirements Covered:** `REQ-CID-005`
**Plan, Architecture & Design:** [conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md](../../../../03_plan/release/1.0.0/conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md) · [conceptual_interface_sdn_sspec_help_config_carbon_v1.md](../../../../04_architecture/conceptual_interface_sdn_sspec_help_config_carbon_v1.md) · [conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md](../../../../05_design/conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md)

## Purpose

Documents `# @manual_section` / `# @manual-section` exemption from `manual-warning` visibility diagnostics and extraction/rendering of `# @help_topic`, `# @interface`, and `# @targets` tags in `spipe_docgen.parser`.

## Audience

SPipe documentation engine maintainers and help SSpec authors on `release/1.0.0`.

## Scope

Covers `manual_section_from_metadata_line`, `help_topic_from_metadata_line`, `interface_id_from_metadata_line`, `help_targets_from_metadata_line`, visibility warning suppression, and `extract_test_structure`.

## Assumptions and Preconditions

- Source specs use standard SPipe `# @tag:` or `# @tag value` metadata comments above `describe`/`it` blocks.

## Primary Workflow

1. Parse individual metadata lines with parser extractors and confirm `# @manual_section` emits empty visibility/warning results.
2. Render a full multi-tag `it` scenario via `extract_test_structure` and verify structured Markdown projections without tag leakage.

## Unsupported and Limitations

- Tests in-memory `extract_test_structure` rather than invoking disk-writing `spipe-docgen` batch directories.

## Scenarios

- **Metadata Tag Extractors (`REQ-CID-005`):** Extracts `# @manual_section`, `# @help_topic`, `# @interface`, and comma-separated `# @targets` without triggering visibility warnings.
- **Rendered Manual Projections (`REQ-CID-005`):** Produces `_Section:_`, `_Help Topic:_`, `_Interface:_`, and `_Targets:_` annotations while stripping raw tags from executable snippets.

## Evidence Captures

```text
exec captures:
- sec_u=Parallel build jobs;sec_d=build-jobs;vis_u=;warn_u=;topic=help.cli.build.jobs;iface=simple.build.jobs;targets=gui|tui|cli
- warn=false;sec=true;topic=true;iface=true;targets=true;leaked=false
```

## Verification and Troubleshooting

- Run `SIMPLE_LIB=src bin/simple test test/01_unit/app/spipe_docgen/manual_section_and_help_tags_spec.spl`.

## Generation History

- `2026-12-10`: Authored unit manual (`AUTHORED`).