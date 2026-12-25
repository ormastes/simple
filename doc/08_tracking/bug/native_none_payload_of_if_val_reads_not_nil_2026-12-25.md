# Native: the None payload of a Some(None) reads as `!= nil`

**Status:** open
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
