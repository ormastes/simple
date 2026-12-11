# Conceptual Interface SSpec End-to-End Verification — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [conceptual_interface_sspec_verification_e2e_spec.spl](../../../../../../test/03_system/app/interface/feature/conceptual_interface_sspec_verification_e2e_spec.spl))
**Source SHA-256:** `bdb29f2c5f1417819dacfe9f84cc1c476efd5d15ec9169db8fd8438d516f7714`
**Requirements Covered:** `REQ-CID-003`, `REQ-CID-005`, `REQ-CID-006`, `REQ-CID-011`, `REQ-CID-012`, `REQ-CID-014`
**Plan, Architecture & Design:** [conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md](../../../../../03_plan/release/1.0.0/conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md) · [conceptual_interface_sdn_sspec_help_config_carbon_v1.md](../../../../../04_architecture/conceptual_interface_sdn_sspec_help_config_carbon_v1.md) · [conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md](../../../../../05_design/conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md)

## Purpose

Documents the end-to-end join between `config/interface/pilots/build` contracts, the three SSpec help families (`CLI`, `UI`, `Config`), indexed `HelpCatalogV1` renderers, SHA-256 receipt freshness validation, and idempotent 3-way sync reconciliation.

## Audience

Release qualification reviewers, Caret/LSP developers, and interface platform owners on `release/1.0.0`.

## Scope

Covers `cid_build_help_catalog_v1`, `cid_evaluate_traceability_v1`, CLI short help / UI F1 help / Config schema help rendering, stale/skipped receipt rejection, and zero-diff transactional sync.

## Assumptions and Preconditions

- Pilot bundle `config/interface/pilots/build` passes strict validation before catalog join.

## Primary Workflow

1. Join CLI, UI (`gui`, `tui`), and Config SSpec scenarios with digest-matched receipts and confirm `rollup=verified` and `unver=0`.
2. Supply a stale `contract_sha256` receipt and a `skipped` target receipt and confirm both refuse `verified` promotion, alongside zero-patch no-op sync.

## Unsupported and Limitations

- Tests catalog join and traceability gates in-process; live native Stage-2 binary invocations are recorded separately in the Stage-2 qualification receipt.

## Scenarios

- **HelpCatalogV1 Multi-Surface Verification (`REQ-CID-005`, `REQ-CID-006`, `REQ-CID-011`):** Projects CLI/UI/Config topics cleanly (`topics=3`), validates matching receipts (`rollup=verified`), and exports valid SDN.
- **Stale/Skipped Rejection & Idempotent Sync (`REQ-CID-003`, `REQ-CID-006`, `REQ-CID-012`):** Flags outdated hashes `stale` and skipped runs `skipped` (`ui_ver=false`), while preserving authored files identically (`patches=0`).

## Evidence Captures

```text
exec captures:
- topics=3;hits=3;rollup=verified;unver=0;cli=true;f1=true;cfg=true;sdn=true
- ui_ver=false;gui=stale;tui=skipped;patches=0;preserved=true
```

## Verification and Troubleshooting

- Run `SIMPLE_LIB=src bin/simple test test/03_system/app/interface/feature/conceptual_interface_sspec_verification_e2e_spec.spl`.

## Generation History

- `2026-12-10`: Authored system manual (`AUTHORED`).