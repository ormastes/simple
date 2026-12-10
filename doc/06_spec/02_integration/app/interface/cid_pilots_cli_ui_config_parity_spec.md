# CID Pilots CLI, UI & Config Parity — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [cid_pilots_cli_ui_config_parity_spec.spl](../../../../../test/02_integration/app/interface/cid_pilots_cli_ui_config_parity_spec.spl))
**Source SHA-256:** `2556c49cda7bae353a960afb34c24e3d436ab683dc5bbd26f68023e9caa48014`
**Requirements Covered:** `REQ-CID-001`, `REQ-CID-007`, `REQ-CID-014`
**Plan, Architecture & Design:** [conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md](../../../../03_plan/release/1.0.0/conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md) · [conceptual_interface_sdn_sspec_help_config_carbon_v1.md](../../../../04_architecture/conceptual_interface_sdn_sspec_help_config_carbon_v1.md) · [conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md](../../../../05_design/conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md)

## Purpose

Documents cross-surface integration across all five section-11.1 CID pilot bundles (`build`, `caret_messaging`, `scv_config`, `office_calc`, `t32`) under `config/interface/pilots/`, checking CLI registry alignment, A2UI op contracts, and secret-ref redaction.

## Audience

Pilot app maintainers and Carbon interface integration reviewers on `release/1.0.0`.

## Scope

Covers disk-backed strict decoding and validation of all 5 pilots, CLI registry structural checks, `AppOpKind` alignment, and `caret.messaging.auth_secret_ref` explain redaction.

## Assumptions and Preconditions

- Pilot SDN bundles live under `config/interface/pilots/{build,caret_messaging,scv_config,office_calc,t32}`.

## Primary Workflow

1. Read and strictly decode/validate every pilot bundle on disk.
2. Verify CLI `build` command parity, `AppOpKind.InvokeCommand` mapping, and `[REDACTED:secret_ref]` enforcement.

## Unsupported and Limitations

- Uses fixture workspace values in memory for `caret.messaging` explain rather than reading host secrets.

## Scenarios

- **Five-Pilot Bundle Validation (`REQ-CID-001`, `REQ-CID-014`):** Decodes and validates all five pilot bundles cleanly (`ok=true`).
- **Registry Parity & Secret Redaction (`REQ-CID-007`, `REQ-CID-014`):** Confirms `cli_registry` / generated help alignment and zero credential handle leakage in `explain_item_sdn`.

## Evidence Captures

```text
exec captures:
- build=[ok=true;ns=simple.build...];caret=[ok=true;ns=caret.messaging...];scv=[ok=true;ns=simple.scv...];calc=[ok=true;ns=office.calc...];t32=[ok=true;ns=t32.debug...]
- cli_valid=true;has_build=true;gen_build=true;op=invoke;redacted=true;no_leak=true;poll=true
```

## Verification and Troubleshooting

- Run `SIMPLE_LIB=src bin/simple test test/02_integration/app/interface/cid_pilots_cli_ui_config_parity_spec.spl`.

## Generation History

- `2026-12-10`: Authored integration manual (`AUTHORED`).