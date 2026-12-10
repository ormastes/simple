# Semantic Contract Specification — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [semantic_contract_spec.spl](../../../../test/01_unit/app/ui/semantic_contract_spec.spl))
**Source SHA-256:** `53e6b426a63612dcec19414c66a59ad670efc4020b5a3381835c66cf0f2d5ca5`
**Scope:** 12 active scenarios covering `src/lib/common/ui/semantic_contract.spl` and `UISession`.

## Purpose

Documents the surface-neutral semantic UI contract (`SemanticUiSnapshot`, `SemanticElementInfo`, `SemanticUiStateInfo`, `SemanticUiCommand`, `SemanticUiDispatchResult`, `SemanticUiRecentEvent`, `SemanticInterfaceRefV1`, and `UISession` read-after-write dispatch evidence).

## Scenarios (12 Active)

1. Builds semantic state from `UIState` / `UiAccessSnapshot` (`SEMANTIC_UI_STAGE_STATE`, `main#` canonical IDs).
2. Reports unavailable semantic adapters explicitly (`SemanticUiSnapshot.unavailable`).
3. Serializes semantic snapshots (`element_count: 4`) and transport envelopes (`web_render_snapshot_envelope_to_json`).
4. Carries backend capability vocabulary (`Capability.Mouse`, `Capability.Color`).
5. Creates shared `SemanticUiCommand` records (`click`, `type`, `key`).
6. Maps semantic commands to `UIEvent` (`InputChange`, `FocusEvent`).
7. Records dispatch success and failure with `snapshot_revision`.
8. Validates `semantic_ui_command_dispatch_evidence` read-after-write snapshots.
9. Dispatches semantic commands through `UISession` state and access history.
10. Routes semantic commands to named surfaces (`popup#popup_ok`).
11. Refuses unsupported commands without switching active surface or advancing revision.
12. Orders staged contract maturity (`S1 < S2 < S3 < S4`).

## Verification

- Run `SIMPLE_LIB=src bin/simple test test/01_unit/app/ui/semantic_contract_spec.spl`.

## Generation History

- `2026-12-10`: Refreshed stale 9-test / `element_count:3` mirror to match live 12-test `semantic_contract_spec.spl`.
