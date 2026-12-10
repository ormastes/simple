# Lossless SDN Patch Engine v1 — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [lossless_patch_v1_spec.spl](../../../../../test/01_unit/lib/common/sdn/lossless_patch_v1_spec.spl))
**Source SHA-256:** `6e4d46116335d728cb94be6cc9cbe365fed615fae58f288f4f7a3f6575820a2c`
**Requirements Covered:** `REQ-CID-004`, `REQ-CID-015`
**Plan, Architecture & Design:** [conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md](../../../../03_plan/release/1.0.0/conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md) · [conceptual_interface_sdn_sspec_help_config_carbon_v1.md](../../../../04_architecture/conceptual_interface_sdn_sspec_help_config_carbon_v1.md) · [conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md](../../../../05_design/conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md)

## Purpose

Documents span-preserving, comment-preserving SDN scalar/keyed-block patching with strict re-parse verification and snapshot token stale-edit refusal (`LOSS_LESS_CONCURRENT_EDIT`, `HAND_EDITED_GENERATED_FILE`).

## Audience

Interface tooling, SDN codec, and bidirectional synchronization engineers on `release/1.0.0`.

## Scope

Covers `sdn_lossless_patch_apply_v1`, `sdn_lossless_detect_hand_edited_generated_v1`, snapshot token precondition checks, comment/unknown-extension preservation, and negative control refusals.

## Assumptions and Preconditions

- Inputs conform to `strict_v1` SDN encoding rules via `std.common.sdn.lossless_patch_v1`.

## Primary Workflow

1. Apply surgical dot-path key patches and verify leading comments and unknown extension keys stay byte-intact.
2. Supply stale snapshot tokens, missing keys, or `@generated` hand-edit markers and confirm fail-closed refusals.

## Unsupported and Limitations

- Structural rewrites outside dotted scalar/item paths require higher-level `cid_sync_v1` staging.

## Scenarios

- **Comment-Preserving Patch (`REQ-CID-004`):** Updates targeted SDN values, verifies `sdn_parse_strict_v1`, and retains comments and unknown sibling keys.
- **Concurrent Edit & Hand-Edit Refusal (`REQ-CID-015`):** Refuses stale `base_snapshot_token` revisions and `@generated` files with explicit error codes.

## Evidence Captures

```text
exec captures:
- lossless patch applied cleanly with comments and unknown extension fields intact
- concurrent edit and @generated hand-edit checks rejected fail-closed
```

## Verification and Troubleshooting

- Run `SIMPLE_LIB=src bin/simple test test/01_unit/lib/common/sdn/lossless_patch_v1_spec.spl`.

## Generation History

- `2026-12-10`: Authored unit manual (`AUTHORED`).