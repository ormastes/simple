# struct_two_traits_same_method_resolve_silently_native_2026-11-26

- Bug ID: `struct_two_traits_same_method_resolve_silently_native_2026-11-26`
- Status: wait-verify
- Priority: P2
- Canonical record: [doc/08_tracking/bug/db/struct_two_traits_same_method_resolve_silently_native_2026-11-26.sdn](db/struct_two_traits_same_method_resolve_silently_native_2026-11-26.sdn) (exact ID `struct_two_traits_same_method_resolve_silently_native_2026-11-26`).
- Source: [src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl](../../../src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl); historical source line `3170`.
- Existing cited test: [test/01_unit/compiler/50.mir/struct_two_traits_same_method_ambiguity_spec.spl](../../../test/01_unit/compiler/50.mir/struct_two_traits_same_method_ambiguity_spec.spl).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux Audit (`goal-a2-v11`)

- **Disposition:** `wait-verify` (native Stage-2/3 rebuild verification remains rebuild-gated).
- **Spec (`bin/local/simple --mode=interpreter`):** `test/01_unit/compiler/50.mir/struct_two_traits_same_method_ambiguity_spec.spl` timed out (`>50s`).
