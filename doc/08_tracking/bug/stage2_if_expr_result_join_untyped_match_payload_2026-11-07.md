# stage2_if_expr_result_join_untyped_match_payload_2026-11-07

- Bug ID: `stage2_if_expr_result_join_untyped_match_payload_2026-11-07`
- Status: wait-verify
- Priority: P2
- Canonical record: [doc/08_tracking/bug/db/stage2_if_expr_result_join_untyped_match_payload_2026-11-07.sdn](db/stage2_if_expr_result_join_untyped_match_payload_2026-11-07.sdn) (exact ID `stage2_if_expr_result_join_untyped_match_payload_2026-11-07`).
- Source: [src/compiler/50.mir/mir_lowering_stmts.spl](../../../src/compiler/50.mir/mir_lowering_stmts.spl); historical source line `3878`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux Audit (`goal-a2-v11`)

- **Disposition:** `wait-verify` (native Stage-2 rebuild verification remains rebuild-gated).
- **Specs (`bin/local/simple --mode=interpreter`):**
  - `test/01_unit/compiler/20.hir/binding_join_type_unresolved_arm_spec.spl`: `6 passed, 0 failed`.
  - `test/01_unit/compiler/50.mir/untyped_if_result_ctor_join_spec.spl`: timed out (`>50s`).
