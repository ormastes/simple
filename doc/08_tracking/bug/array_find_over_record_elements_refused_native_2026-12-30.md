# Native: `find` over a list of structs or classes is refused

**Status:** closed (fixed) (2026-12-30, Wave 6A-4a)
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

## Stage-2 Closure Verification (2026-12-30, Wave 6A-4a)

- Verified on genuine managed `stage=stage2` compiler (`source_sha=6092edd06d1c694e8d178b9288e4bdf03f578e97`, `sha256=e7dde9c10790da5638e07460a7118c809b0bdc1778104e88af08ccdcff694bad`, `linux-x86_64`, `--backend llvm`, `MALLOC_PERTURB_=165`):
  - `test/fixtures/native/array_find_record_elements/main.spl` builds `RC=0` and runs `RC=0` matching `expected.txt` bit-for-bit (`diff -u` RC=0).
  - Negative controls `[i64?].find(\e: true)` and non-lambda predicate `ps.find(is_big)` remain fail-closed (`BUILD_RC=1`).
- Fresh seed replay: `test/01_unit/compiler/50.mir/array_find_record_elements_spec.spl` 4/4 PASS and `test/01_unit/compiler/50.mir/lambda_optional_field_spec.spl` 11/11 PASS.
- Evidence: `doc/08_tracking/bug/evidence/wave6a4a_stage2_p2_vp_closures_2026-12-30.md`.
