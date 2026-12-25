# Interpreter: an integer beside a float in a list literal stays an integer

**Status:** open
**Severity:** P2
**Found:** 2026-12-24

`val l = [f, 1]` with an `f: f64?` of 2.5: `l[1]` prints 1 in the self-hosted interpreter and 1.0 natively. Native is right: a static integer beside a float is a float (decision 37).

```simple
fn j(f: f64?) -> text:\n    val l = [f, 1]\n    "{l[0]} {l[1]}"\nprint j(Some(2.5))
```

```text
interpreter: 2.5 1\nnative: 2.5 1.0
```

Measured 2026-12-25 on 07e2dc1e4c1. The native half is native_list_of_optional_float_and_integer_literal_crashes_2026-12-24. The specs of the lane do not pin the interpreter value.
