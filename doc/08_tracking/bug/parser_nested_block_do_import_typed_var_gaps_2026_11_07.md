# parser_nested_block_do_import_typed_var_gaps_2026_11_07

- Bug ID: `parser_nested_block_do_import_typed_var_gaps_2026_11_07`
- Status: fix-implemented-verification-pending
- Priority: P2
- Canonical record: [doc/08_tracking/bug/bug_db.sdn](bug_db.sdn) (exact ID `parser_nested_block_do_import_typed_var_gaps_2026_11_07`).
- Source: [test/01_unit/compiler/frontend/parser_contextual_new_scope_spec.spl](../../../test/01_unit/compiler/frontend/parser_contextual_new_scope_spec.spl); historical source line `172`.
- Existing cited test: [test/01_unit/compiler/frontend/parser_contextual_new_scope_spec.spl](../../../test/01_unit/compiler/frontend/parser_contextual_new_scope_spec.spl).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-19 Verification Check (`rel100-p1vp-V4`, `linux_aarch64`, `84a3d6579e0`)

- **Verdict:** `verification_pending` (held; partial repair only).
- **`SEED_TIP` (`59dced1d2b11`) `--mode=interpreter`:**
  - `test/01_unit/compiler/frontend/parser_contextual_new_scope_spec.spl`: `22 total, 22 passed, 0 failed` (`28.0s`).
  - `test/01_unit/compiler/frontend/flat_ast_do_block_bridge_spec.spl`: `9 total, 9 passed, 0 failed` (`20.5s`).
  - `test/01_unit/compiler/frontend/flat_bridge_coverage/flat_expr_unsupported_loud_spec.spl`: `4 total, 4 passed, 0 failed` (`6.0s`).
  - `test/01_unit/compiler/parser/do_block_spec.spl`: `1 total, 1 passed, 0 failed` (`0.14s`).
- **Blockers:** Subcause (1) (`EXPR_DO_BLOCK` flat AST bridge) is verified, while subcause (2) dynamic-array `var new: [i64]` declare-without-initializer remains rejected at `src/compiler/10.frontend/core/parser_stmts.spl:1916` (`parser_contextual_new_scope_spec.spl:267` uses `[i64; 2]`) and subcause (3) block-scoped `use provider.{items as new}` remains opaque to parser contextual-new tracking (`parser_contextual_new_scope_spec.spl:343` asserts `ExprKind.New` allocation).
