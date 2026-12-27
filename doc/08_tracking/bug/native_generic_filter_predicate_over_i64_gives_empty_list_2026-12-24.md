# Native: `xs.filter(p)` in a generic function gives an empty list for T = i64

**Status:** CLOSED (2026-12-27)
**Severity:** P1, silent wrong value.
**Found:** review 157 on release/1.0.0, native LLVM, linux aarch64.

```
fn has<T>(xs: [T], p: fn(T) -> bool) -> bool: xs.filter(p).len() > 0
fn main():
    print "{has([1, 2], \x: x > 1)}"
```

Wanted `true`; native printed `false` (and `keep_matching([10, 20, 30, 40], \x: x >= 20)` returned `[]`). With `T = text` the result was right.

## Root Cause

1. At a generic call site `has([1, 2], \x: x > 1)`, the lifted callback for `p: fn(T) -> bool` uses the tagged `RuntimeValue` word ABI and unboxes its incoming `T` slot once (`rt_value_as_int_wide` for `i64`, `rt_value_as_float` for `f64`, etc.).
2. Inside the erased generic body `has<T>`, `emit_array_slot_word_v1` reads each element via `rt_index_get` (already a tagged `RuntimeValue` word), and then `hof_element_value_v1` consulted `hof_element_is_pointer_word_v1` in `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`. Because `hof_element_is_pointer_word_v1` omitted bare type parameters (`HirTypeKind.TypeParam`), `hof_element_value_v1` called `rt_value_as_int_wide` a second time before invoking `p`, double-untagging `0x10 -> 2 -> 0`.
3. In addition, `lower_lambda_value_for_type` in `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl:14954` called `self.unwrap_unit_runtime_word_v1(argument_local)` on the enclosing function builder instead of `lw.unwrap_unit_runtime_word_v1(argument_local)` on the lifted lambda sub-lowering builder.

## Repair

- Updated `hof_element_is_pointer_word_v1` in `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl` to return `true` for bare type parameter elements (`self.hir_type_is_bare_type_param(item)` / `HirTypeKind.TypeParam`), while keeping `HirTypeKind.Any` out of `hof_element_is_pointer_word_v1` so declared `list` (`[any]`) lifted scalar callbacks continue decoding raw integers.
- Marked inline `[T]` HOF element locals as `RuntimeValue` words with their `TypeParam` HIR type (`hof_remember_inline_element_hir_v1`) and routed non-returning inline lambda literals on `[T]` receivers (`filter`, `any`, `all`, `count`, `fold`) through in-place lowering so inline generic callbacks do not double-box or untag `T` words.
- Switched `self.unwrap_unit_runtime_word_v1(argument_local)` to `lw.unwrap_unit_runtime_word_v1(argument_local)` in `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`.

## Verification Evidence (`linux_aarch64`, 2026-12-27)

- Reproducer spec: `test/01_unit/compiler/mir/generic_filter_predicate_i64_native_repro_spec.spl` (`1/1` PASS)
- Prevention spec: `test/01_unit/compiler/mir/generic_array_hof_type_param_native_prevention_spec.spl` (`3/3` PASS)
- Regression specs:
  - `test/01_unit/compiler/mir/list_callback_types_native_spec.spl` (`8/8` PASS)
  - `test/01_unit/compiler/mir/packed_u64_array_ops_native_spec.spl` (`7/7` PASS)
  - `test/01_unit/compiler/mir/list_u64_above_i63_native_prevention_spec.spl` (`2/2` PASS)
  - `test/01_unit/compiler/mir/native_map_over_mixed_list_prevention_spec.spl` (`1/1` PASS)
