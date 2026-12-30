# stage2_bare_tuple_return_type_index_arity_2026-11-07

- Bug ID: `stage2_bare_tuple_return_type_index_arity_2026-11-07`
- Status: fix-implemented-verification-pending
- Priority: P2
- Canonical record: [doc/08_tracking/bug/db/stage2_bare_tuple_return_type_index_arity_2026-11-07.sdn](db/stage2_bare_tuple_return_type_index_arity_2026-11-07.sdn) (exact ID `stage2_bare_tuple_return_type_index_arity_2026-11-07`).
- Source: [src/compiler/20.hir/hir_lowering/_Items/module_callable_types.spl](../../../src/compiler/20.hir/hir_lowering/_Items/module_callable_types.spl); historical source line `346`.
- Specs:
  - [test/01_unit/compiler/hir/bare_tuple_return_arity_infer_spec.spl](../../../test/01_unit/compiler/hir/bare_tuple_return_arity_infer_spec.spl) (4/4 PASS, interpreter seed `f9e2a738...`)
  - [test/01_unit/compiler/hir/bare_tuple_return_contract_spec.spl](../../../test/01_unit/compiler/hir/bare_tuple_return_contract_spec.spl) (6/6 PASS, interpreter seed `f9e2a738...`)
  - [test/01_unit/lib/editor/editor_tuple_return_arity_spec.spl](../../../test/01_unit/lib/editor/editor_tuple_return_arity_spec.spl) (3/3 PASS, interpreter seed `f9e2a738...`)
- Evidence (2026-12-22): [evidence/stage2_bare_tuple_return_type_index_arity_2026-11-07_2026-12-22.md](evidence/stage2_bare_tuple_return_type_index_arity_2026-11-07_2026-12-22.md)

## 2026-12-22 Update (Lane 12)

- Audit on `origin/release/1.0.0` (`db3a96212122f81ec96c3d548ad499688c3a93c2`): **92** pure-Simple `-> tuple:` declarations remain (down from 126; 64 literal-returning, 28 non-literal: 2 `MatchCase`, 18 forwarding wrappers, 8 CLI local/helper returns), plus **15** `-> tuple?:`.
- Minimal HIR fix (`e7b6322267ef5c0411fa8f407f74534b14ef2be1`): added `ExprKind.IfChain` and `ExprKind.MatchCase` handling to `bare_tuple_literal_elements_v1`.
- Kept `verification_pending`: Stage-2/3 native verification (`blk_stage2_native_verify`) cannot run in this no-compile lane.
