# UI Access SDN Grammar, Adapter Registry & Semantic Bindings — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [access_sdn_and_adapter_spec.spl](../../../../../test/01_unit/app/ui/access_sdn_and_adapter_spec.spl))
**Source SHA-256:** `0c406b3508c1eccede1aa91d80ba7a66804bfa81d738726f703f313ca92cfe93`
**Requirements Covered:** `REQ-CID-008`, `REQ-CID-009`, `REQ-CID-010`
**Plan, Architecture & Design:** [conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md](../../../../03_plan/release/1.0.0/conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md) · [conceptual_interface_sdn_sspec_help_config_carbon_v1.md](../../../../04_architecture/conceptual_interface_sdn_sspec_help_config_carbon_v1.md) · [conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md](../../../../05_design/conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md)

## Purpose

Documents canonical `ACCESS_OUTPUT_SDN` rendering in `access_cli_grammar.spl`, live vs unregistered/disabled adapter handling in `UiAccessAdapterRegistry`, and `SemanticUiRecentEvent` / `SemanticInterfaceRefV1` contracts.

## Audience

UI framework, accessibility automation, and cross-target SSpec engineers on `release/1.0.0`.

## Scope

Covers `access_render_sdn`, `access_error_to_sdn`, `UiAccessAdapterRegistry.adapt`, `SemanticUiRecentEvent.from_access`, and `semantic_element_bind_interface_v1`.

## Assumptions and Preconditions

- Live UI automation registers targets explicitly via `register_target`; missing adapters must fail closed.

## Primary Workflow

1. Validate `ACCESS_OUTPUT_SDN` and render both `AccessResult` and `AccessError` in strict SDN.
2. Exercise unregistered, enabled, and disabled targets in `UiAccessAdapterRegistry` alongside semantic element interface binding.

## Unsupported and Limitations

- Tests in-memory adapter envelopes rather than OS window compositor IPC.

## Scenarios

- **Access SDN Rendering (`REQ-CID-008`):** Emits `simple.access/v1` KV SDN output and structured `ok: false` errors for `adapter.unavailable`.
- **Fail-Closed Adapters & Interface Refs (`REQ-CID-009`, `REQ-CID-010`):** Emits `adapter.not_registered` and `adapter.disabled` negatives, clean active envelopes, and bound `SemanticInterfaceRefV1`.

## Evidence Captures

```text
exec captures:
- mode_ok=true;has_schema=true;has_kv=true;err_false=true;err_code=true
- unreg=adapter.not_registered;ok_issues=0;ok_nodes=1;dis=adapter.disabled;ev_seq=9;iref=office.calc.formula_confirm|help.ui.calc.formula_confirm
```

## Verification and Troubleshooting

- Run `SIMPLE_LIB=src bin/simple test test/01_unit/app/ui/access_sdn_and_adapter_spec.spl`.

## Generation History

- `2026-12-10`: Authored unit manual (`AUTHORED`).