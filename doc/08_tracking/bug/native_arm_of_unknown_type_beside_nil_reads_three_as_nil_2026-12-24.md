# Native: an arm whose type HIR does not know, beside nil, reads 3 as nil

**Status:** FIXED (P1)
**Severity:** P1
**Found:** 2026-12-24

`val r = if c: v else: nil` is typed as an option only when HIR knows the type of `v`. A loop variable, `xs[0]`, `d["a"]`, `xs.len()`, `o!`, `o ?? 0`, a part of a tuple and a shift stay unknown, and a present 3 reads as nil.

Measured in the review of the optional joins on b39058ff6cf; the same on release 21f717c4bd5.

## 2026-12-26 resolution (Lane C43, `3cc3fa8269`)

Combined with prior MIR `option_beside_absent_arm_v1` coverage (`8745e1a6d4`, covering loop variables, `xs[0]`, `d["a"]`, `xs.len()`, `o ?? 0`, tuple elements, and shifts), the remaining failing arm `o!` (`HirExprKind.Unwrap`) beside `nil` (which still read present `3` as `nil` natively and failed `r.is_some()` in both lanes) is now fixed in HIR and MIR:
- Taught `binding_kind_type` and `join_arm_value_type_v1` (`src/compiler/20.hir/hir_lowering/statements.spl`) to derive the payload type of `HirExprKind.Unwrap(operand)` from `binding_optional_read_element` / `hir_binding_try_payload`, so `val r = if c: o! else: nil` and `match` joins over `o!` settle as `Optional(T)`.
- Updated `case Unwrap(base):` (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`) to retain concrete non-erased payload HIR types on `result_local_uw`, mark `static_scalar_locals` for concrete scalar payloads, and propagate `option_value_locals` for nested optionals, so even untyped-source `o!` arms are wrapped by `option_beside_absent_arm_v1`.

Evidence:
- Reproducer: `test/01_unit/compiler/50.mir/unknown_type_arm_beside_nil_repro_spec.spl` (2/2 PASS: HIR interpreter + native LLVM across all 8 documented arm forms)
- Prevention: `test/01_unit/compiler/50.mir/unknown_type_arm_beside_nil_prevention_spec.spl` (3/3 PASS: HIR+MIR lowering + HIR interpreter + native LLVM across reversed arms, `match`, untyped `o!`, `xs.first()!`, `0`/`3`/`-3`/`u8`/`f64`, tuple destructuring)
