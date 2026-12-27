# Native: `case Some(1)` misses the 1 when the option holds a `list` element

**Status:** FIXED (2026-12-27, W11-C + wave2d2) — `emit_deep_literal_test` in `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl` now compares tagged `Any`/erased-`T` payload slots against tagged RuntimeValue representations (including negative integers, floats, bools without 0/false collision, and guarded strings). Verified natively via `test/01_unit/compiler/mir/native_some_of_list_element_int_case_repro_spec.spl` and `test/01_unit/compiler/mir/native_some_of_list_element_int_case_prevention_spec.spl`.
**Date:** 2026-12-24

```
fn q(d: list) -> text:
    val p = Some(d[0])
    match p:
        case Some(true): "T"
        case Some(1): "1"
        case Some(_): "s"
        case None: "n"
print q([true]) + q([1]) + q([false]) + q(["a"])     # T1ss; native code printed Tsss
```

`d.first()` in the place of `Some(d[0])` gives the same. The same on release b916df4db01. The payload is the tagged word, the integer case compares it with
the plain number; bool cases compare both forms since #20288. Not repaired.
