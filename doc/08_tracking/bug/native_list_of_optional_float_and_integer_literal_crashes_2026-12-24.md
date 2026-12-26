# Native: [f, 1] with f: f64? stops without a message

**Status:** verification_pending
**Severity:** P2
**Found:** 2026-12-24

`val l = [f, 1]` with `f: f64?` ends the native program with no output. The interpreter gives 2.5 and 1.

```simple
fn j(x: f64?) -> text:
    val l = [x, 1]
    "{l[0]} {l[1]}"
print j(Some(2.5)) + " | " + j(None)
```

```text
native: exit -1, no output
interpreter: 2.5 1 | nil 1
```

By decision 37 an integer literal beside a float is a float, so the list is a `[f64?]`. Repaired: the integer is converted (elements_for_option_slot_v1), so native prints 1.0 where the interpreter prints 1. Spec: option_number_places_native_spec.
