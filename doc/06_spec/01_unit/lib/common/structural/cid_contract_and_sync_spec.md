# CID Contracts and Bidirectional Sync — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [cid_contract_and_sync_spec.spl](../../../../../test/01_unit/lib/common/structural/cid_contract_and_sync_spec.spl))
**Source SHA-256:** `f5b6a5167577dc78c5a0fe3f4b6e0fe4084f7dea34401199136f125e86449b6b`
**Requirements Covered:** `REQ-CID-001`, `REQ-CID-002`, `REQ-CID-004`
**Plan, Architecture & Design:** [conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md](../../../../03_plan/release/1.0.0/conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md) · [conceptual_interface_sdn_sspec_help_config_carbon_v1.md](../../../../04_architecture/conceptual_interface_sdn_sspec_help_config_carbon_v1.md) · [conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md](../../../../05_design/conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md)

## Purpose

Documents strict SDN decoding of `app.interface.sdn`, `cli.interface.sdn`, `ui.interface.sdn`, and `config.schema.sdn` bundles, cycle/duplicate rejection, value-presence discrimination, and 3-way lens synchronization.

## Audience

Interface, CLI, UI, and config schema engineers on `release/1.0.0`.

## Scope

Covers `cid_decode_bundle_sdn_v1`, `cid_validate_bundle_v1`, cyclic `depends_on` detection, `CidValuePresenceV1`, `cid_plan_sync_v1`, and `cid_apply_sync_plan_transactional_v1`.

## Assumptions and Preconditions

- Source schemas conform to `simple.interface/v1`, `simple.cli.interface/v1`, `simple.ui.interface/v1`, and `simple.config.schema/v1`.

## Primary Workflow

1. Decode 4-surface CID bundles and validate cross-surface constraints and presence tags (`LiteralZero` vs `Omitted`).
2. Compute 3-way sync plans and assert transactional apply for clean edits vs refusal on divergent or lossy reverse edits.

## Unsupported and Limitations

- Operates on in-memory SDN sources without performing OS disk I/O directly.

## Scenarios

- **Strict Decode & Cycle Refusal (`REQ-CID-001`, `REQ-CID-002`):** Validates canonical 4-surface bundles and flags cyclic config group DAGs (`CONFIG_GROUP_DEPENDENCY_CYCLE`).
- **3-Way Sync & Conflict Refusal (`REQ-CID-004`):** Applies one-sided `FromCli` updates cleanly and blocks `SYNC_DIVERGENT_SHARED_FIELD` and lossy conversions.

## Evidence Captures

```text
exec captures:
- valid=true;has_ns=true;cyc=true;zero=literal_zero;omit=omitted
- applied8=true;div=SYNC_DIVERGENT_SHARED_FIELD;lossy=SYNC_LOSSY_CONVERSION_REFUSED;plan_has=true
```

## Verification and Troubleshooting

- Run `SIMPLE_LIB=src bin/simple test test/01_unit/lib/common/structural/cid_contract_and_sync_spec.spl`.

## Generation History

- `2026-12-10`: Authored unit manual (`AUTHORED`).