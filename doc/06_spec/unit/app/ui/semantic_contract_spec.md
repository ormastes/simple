# Semantic Contract Specification — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [semantic_contract_spec.spl](../../../../test/01_unit/app/ui/semantic_contract_spec.spl))
**Source SHA-256:** `53e6b426a63612dcec19414c66a59ad670efc4020b5a3381835c66cf0f2d5ca5`
**Canonical 01_unit Mirror:** [semantic_contract_spec.md](../../../01_unit/app/ui/semantic_contract_spec.md)

## Scenarios (12 Active)

1. Semantic state from `UIState` / `UiAccessSnapshot` (`main#` canonical IDs).
2. Explicit `SemanticUiSnapshot.unavailable` reporting.
3. JSON & transport snapshot serialization (`"element_count":4`).
4. Backend `Capability` vocabulary projection.
5. Surface-neutral `SemanticUiCommand` records (`click`, `type`, `key`).
6. Mapping commands to `UIEvent` (`InputChange`, `FocusEvent`).
7. `SemanticUiDispatchResult` success/failure revisions.
8. `semantic_ui_command_dispatch_evidence` read-after-write validation.
9. `UISession` semantic command dispatch & access history.
10. Multi-surface command routing (`popup#popup_ok`).
11. Unsupported command rejection without surface/revision mutation.
12. Staged maturity ordering (`S1 < S2 < S3 < S4`).

## Verification

- Run `SIMPLE_LIB=src bin/simple test test/01_unit/app/ui/semantic_contract_spec.spl`.
