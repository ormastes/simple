# Native: the None payload of a Some(None) reads as `!= nil`

**Status:** fixed (2026-12-27)
**Severity:** P1
**Found:** 2026-12-25

After `if val w = f()` with `Some(None)` the branch is entered, but there `w != nil` is true and `w == nil` and `w.is_none()` are false. The interpreter answers by the payload. The same for an option from a function, a generic container, a field and a list element, and in `elif val` and `while val`.

```simple
fn f() -> Option<i64?>: Some(None)
fn main():
    if val w = f(): print "{w != nil}"
```

```text
native: true
interpreter: false
```

Measured 2026-12-25 on cc59b10c83a. The entry itself is right in both lanes (interpreter_if_val_present_none_spec). Decision 53 covers the written test.

## Resolution (2026-12-27, C12b-MIR + Wave 2E-1)

- `c899b54a43` (`C12b-MIR`): detached the outer `presence_word_locals` bit onto a fresh inner `Option<T>` binder copy in `mir_lowering_stmts.spl` (`present_option_binding` / `detach_present_option_binding`), skipped re-wrapping `option_value_locals` in `switch_operators_calls.spl:presence_word_as_option_handle`, and read `presence_word_bit` in `scalar_optional_is_none_v1`.
- Wave 2E-1 (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`): deferred the `optional_inner_eq_type_v1` `NilLit` shortcut when `presence_word_bit(left_local.id) >= 0` so `Option<R?>` and `Option<[T]?>` take the outer presence guard directly.
- Verified natively: `test/01_unit/compiler/mir/if_val_nested_option_native_spec.spl`, `test/01_unit/compiler/mir/nested_option_if_val_native_repro_spec.spl`, and `test/01_unit/compiler/mir/nested_option_if_val_native_prevention_spec.spl`.
