# CID Config Async Single-Flight Runtime — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [cid_config_async_runtime_spec.spl](../../../../../test/01_unit/lib/common/structural/cid_config_async_runtime_spec.spl))
**Source SHA-256:** `fac6da1c51bd15338d9b5a5a7c9c00b259e6799ba28f3d355cde2d89a1ea120a`
**Requirements Covered:** `REQ-CID-007`, `REQ-CID-013`
**Plan, Architecture & Design:** [conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md](../../../../03_plan/release/1.0.0/conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md) · [conceptual_interface_sdn_sspec_help_config_carbon_v1.md](../../../../04_architecture/conceptual_interface_sdn_sspec_help_config_carbon_v1.md) · [conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md](../../../../05_design/conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md)

## Purpose

Documents grouped lazy config acquisition, single-flight coalescing across concurrent readers, 7-layer precedence + non-overridable authority locks, staged generation reload, lease-pinned eviction, and secret redaction.

## Audience

Runtime config, security authority, and server infrastructure engineers on `release/1.0.0`.

## Scope

Covers `CidConfigGroupRuntimeV1`, `ConfigPrecedenceLayerV1`, `ConfigAuthorityLockV1`, generation cohort leasing, idle eviction guards, and redacted `explain_item_sdn`.

## Assumptions and Preconditions

- Config groups declare `load`, `reload`, `depends_on`, and `secret_ref_only` explicitly in `config.schema.sdn`.

## Primary Workflow

1. Resolve 7 precedence layers under strict bounds and authority locks; fail closed on invalid overrides.
2. Coalesce concurrent `begin_acquire_group` requests into one physical load, verify lease protection against eviction, and verify redacted `explain`.

## Unsupported and Limitations

- Uses synchronous state-machine transitions for deterministic unit testing of single-flight invariants.

## Scenarios

- **7-Layer Precedence & Authority Locks (`REQ-CID-007`):** Enforces explicit invocation overrides while blocking lower/user attempts to violate admin bounds.
- **Single-Flight, Cohort Leases & Secret Redaction (`REQ-CID-013`):** Keeps `physical_load_count=1` across concurrent acquisitions, protects active leases on eviction, and redacts `secret://` values.

## Evidence Captures

```text
exec captures:
- physical_load_count == 1 across repeated acquire intents
- active leased snapshots retained during eviction while unleased idle slots evict cleanly
- explain_item_sdn emits [REDACTED:secret_ref] without raw credential handle leakage
```

## Verification and Troubleshooting

- Run `SIMPLE_LIB=src bin/simple test test/01_unit/lib/common/structural/cid_config_async_runtime_spec.spl`.

## Generation History

- `2026-12-10`: Authored unit manual (`AUTHORED`).