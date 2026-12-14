# CLI Help Alignment — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [cli_help_alignment_spec.spl](../../../test/01_unit/app/cli_help_alignment_spec.spl))
**Source SHA-256:** `f2f50df78f0582e6b5c44f85da246bb951ef0849189aba33c91a0275168b28bf`
**Requirements Covered:** `REQ-CID-007`
**Canonical 01_unit Mirror:** [cli_help_alignment_spec.md](../../01_unit/app/cli_help_alignment_spec.md)

## Purpose

Documents exact parity verification across the executing CLI dispatch chain (`src/app/cli/_CliMain/main_and_help.spl`), canonical structured registry (`src/app/cli/command_registry.spl`), dispatch table projection (`src/app/cli/dispatch/table.spl`), generated help text (`cli_registry_render_help_v1`), and SHA-256 identity receipt (`src/app/cli/help_surface_generated_data.spl`).

## Scenarios

- **Generated Inventory Parity (`REQ-CID-007`):** Verifies `cli_registry_structurally_valid_v1()`, `cli_surface_exact_help_dispatch_parity_v1()`, and `cli_surface_generated_sources_current_v1()`.
- **Extraction Controls (`REQ-CID-007`):** Confirms anchor commands `compile`, `build`, and `check` across dispatch, table, registry, and rendered help.
- **No Phantom Commands (`REQ-CID-007`):** Confirms zero phantom commands and zero undocumented dispatch branches.

## Verification

- Run `SIMPLE_LIB=src bin/simple test test/01_unit/app/cli_help_alignment_spec.spl`.
- Run `SIMPLE_LIB=src bin/simple src/app/cli/help_surface_codegen.spl`.
