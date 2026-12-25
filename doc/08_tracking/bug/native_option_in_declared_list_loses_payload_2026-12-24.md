# Native: an optional number stored in a `list` prints as Some(nil)

**Status:** open
**Severity:** P1
**Found:** 2026-12-24

`val l: list = [x, "s"]` with `x: i64?` and 3 in it: `l[0]` prints `Option::Some(nil)`. The interpreter prints 3.

```simple
fn a(x: i64?) -> text:\n    val l: list = [x, "s"]\n    "{l[0]} {l[1]}"\nprint a(Some(3))
```

```text
native: Option::Some(nil) s\ninterpreter: 3 s
```

Measured 2026-12-25 on 414d9f81c97, a path that the option-operand lane does not change. Related: native_optional_text_in_untyped_list_stays_wrapped_2026-12-24.
