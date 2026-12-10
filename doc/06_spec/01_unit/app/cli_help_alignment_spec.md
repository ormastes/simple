# CLI Help Alignment — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [cli_help_alignment_spec.spl](../../../../test/01_unit/app/cli_help_alignment_spec.spl))
**Source SHA-256:** `f2f50df78f0582e6b5c44f85da246bb951ef0849189aba33c91a0275168b28bf`
**Requirements Covered:** `REQ-CID-007`
**Plan, Architecture & Design:** [conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md](../../../03_plan/release/1.0.0/conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md) · [conceptual_interface_sdn_sspec_help_config_carbon_v1.md](../../../04_architecture/conceptual_interface_sdn_sspec_help_config_carbon_v1.md) · [conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md](../../../05_design/conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md)

## Purpose

Documents exact parity verification across the executing CLI dispatch chain (`src/app/cli/_CliMain/main_and_help.spl`), canonical structured registry (`src/app/cli/command_registry.spl`), dispatch table projection (`src/app/cli/dispatch/table.spl`), generated help text (`cli_registry_render_help_v1`), and SHA-256 identity receipt (`src/app/cli/help_surface_generated_data.spl`).

## Audience

CLI, composition, and release engineers.

## Scope

Verifies structural validity, live source inventory extraction, anchor command parity (`compile`, `build`, `check`), flag/placeholder exclusion, zero phantom commands, and live SHA-256 receipt currency.

## Assumptions and Preconditions

- `src/app/cli/help_surface_generated_data.spl` is kept synchronized with `main_and_help.spl`, `command_registry.spl`, `dispatch/table.spl`, and `args_and_os_commands.spl`.

## Primary Workflow

1. Compute `cli_surface_snapshot_v1()` and verify `cli_surface_generated_sources_current_v1()`.
2. Extract executing branches from `main_and_help.spl` and compare against `command_registry.spl` and `dispatch/table.spl`.
3. Confirm anchor commands appear in rendered help and zero phantom or undocumented dispatch commands remain.

## Unsupported and Limitations

- Tests in-process CLI registry/dispatch source parity; deployed native binary `--help` execution is tested separately.

## Scenarios

- **Generated Inventory Parity (`REQ-CID-007`):** Verifies `cli_registry_structurally_valid_v1()`, `cli_surface_exact_help_dispatch_parity_v1()`, and `cli_surface_generated_sources_current_v1()`.
- **Extraction Controls (`REQ-CID-007`):** Confirms non-empty realistic counts (`>20` dispatch, `>40` table/registry) and anchor commands `compile`, `build`, `check` across all surfaces.
- **No Phantom Commands (`REQ-CID-007`):** Confirms `missing_from(inventory_help, inventory_dispatch) == []` and `missing_from(extract_dispatch_commands(), inventory_help) == []`.

## Evidence Captures

```text
exec captures:
- cli_help_surface_codegen=PASS detail=current
- zero phantom commands and zero undocumented dispatch branches
```

## Verification and Troubleshooting

- Run `SIMPLE_LIB=src bin/simple test test/01_unit/app/cli_help_alignment_spec.spl`.
- Run `SIMPLE_LIB=src bin/simple src/app/cli/help_surface_codegen.spl`.

## Generation History

- `2026-12-10`: Repaired spec and refreshed manual against canonical `command_registry.spl` and `help_surface_generated_data.spl`.
