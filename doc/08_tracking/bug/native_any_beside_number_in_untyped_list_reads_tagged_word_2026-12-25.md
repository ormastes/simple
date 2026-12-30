# Native: an `any` beside a number in an undeclared list literal reads as another number

**Status:** FIXED (P1)
**Severity:** P1
**Found:** 2026-12-25

`val a = [1.5, v]` with a `v: any` that holds 3: `a[1]` prints 0.000...; the interpreter prints 3. The tagged word of `v` is read as an element of the first kind.

```simple
fn j(v: any):
    val a = [1.5, v]
    print "{a[1]}"
j(3)
```

```text
interpreter: 3
native: 0.000...
```

Measured 2026-12-25. A declared `[f64]` with `v` is refused by the type checker (E1003). Expected: a `list`, or the refusal of decision 37.

## 2026-12-26 resolution (Lane C41, `76a52bc983`)

Fixed in pure-Simple MIR lowering (Decision 37):
- Added `case HirTypeKind.Any: "any"` to `array_literal_kind_v1` (`src/compiler/50.mir/_MirLoweringExpr/mixed_array_literal_v1.spl`), so an untyped array literal mixing `any` with a number, text, bool, call, field, or record emits `W-ARRAY-MIXED-LITERAL` and lowers as a heterogeneous `list` (`[any]`) rather than taking element 0's type.
- Preserved `HirTypeKind.Any` across `nil` merges (`[v, nil]` / `[nil, v]`) and cleared `elem_struct_name` whenever a literal widens to `[any]` in `lower_array_lit` (`src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`).
- Refused mixing a typed optional (`T?`) with `any` in `option_element_of_v1` (`src/compiler/50.mir/_MirLoweringExpr/array_accessor_plain_v1.spl`).

Evidence:
- Reproducer: `test/01_unit/compiler/50.mir/any_beside_number_untyped_list_repro_spec.spl` (2/2 PASS: HIR interpreter + native LLVM)
- Prevention: `test/01_unit/compiler/50.mir/any_beside_number_untyped_list_prevention_spec.spl` (3/3 PASS: W-ARRAY-MIXED-LITERAL + HIR interpreter + native LLVM)
- Regressions: `test/01_unit/compiler/50.mir/mir_verify/mixed_array_literal_advisory_spec.spl` (13/13 PASS), `test/01_unit/compiler/mir/float_list_literal_spec.spl` (11/11 PASS)
