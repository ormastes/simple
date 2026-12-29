# Native: `find` over a list of structs or classes is refused

**Status:** verification_pending (P2, fix landed in 50.mir; awaiting Stage-2 bootstrap refresh)
**Date:** 2026-12-30

```simple
struct Pt:
    x: i64
struct Node:
    position: Pt?
fn f(ns: [Node]) -> bool: ns.find(\n: n.position.is_none()).is_some()
```

The self-hosted MIR lowering previously answered "unsupported in stage2:
array.find() over a non-primitive element type (only integer, float, bool and
text elements are lowered); write the loop". It was a loud compile error, not a
crash or a wrong answer. `any`, `all`, `filter` and `map` over the same list
were already lowered.

Place: `try_lower_array_builtin_extra` and `lower_array_find_inline` in
`src/compiler/50.mir/_MirLoweringExpr/builtin_method_extras.spl`.
Related: `array_find_over_optional_elements_refused_2026-12-24`.

Measured on release/1.0.0 at 42120d530e6 by lowering the program to LLVM IR.

## Repair (2026-12-30, Wave 5F-32)

- Updated `try_lower_array_builtin_extra` to admit struct, class, and enum
  elements (and `char`) in `array.find()` while keeping `[T?]` optional
  elements fail-closed and leaving `array.reduce()` unchanged.
- Updated `lower_array_find_inline` to resolve record owner metadata
  (`note_array_hof_receiver_hir_v1`, `array_hof_element_record_owner`,
  `struct_value_syms`), preserve pointer/handle words without calling
  `rt_value_as_int_wide`, and build `Option::Some` directly via
  `emit_option_handle_with_disc(elem_raw, option_type, 0)`.
- Regression coverage: `test/01_unit/compiler/50.mir/array_find_record_elements_spec.spl`
  and `test/fixtures/native/array_find_record_elements/main.spl` (4/4 PASS,
  including linked LLVM IR + C runtime `M_PERTURB` native execution matching
  interpreter output).
- Status remains `verification_pending` until a refreshed Stage-2 binary
  verifies native self-hosted execution directly.
