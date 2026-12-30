# A text, a bool or nil enters an f64 place (self-hosted interpreter)

**Status:** Verification pending (P2), 2026-12-25. Repaired for text, bool and nil; an integer converts until the compiler warns.
**Date:** 2026-12-25

```
val h: any = "q"
val y: f64 = h        # y was the text q
val n: any = 3
take(n) / 2           # fn take(x: f64) -> f64: gave 1, an integer division
```

**Rule (Fable 2026-12-25):** an `any` never becomes an f64 or f32 on its own; `v as f64` is the conversion. First step:
a text, a bool, nil and a collection end the program with status 70 and the line

`Runtime error: f64 value: text, bool and nil do not convert to f64. Write the value as a float.`

An integer still converts. It stops too once the compiler has reported it as an error.

**Places:** argument (functions, methods, closures), result, declared variable (local and module), assignment, field
(constructor, literal, default, assignment), dict value (literal and `d[k] = v`), enum payload.

**Fix:** `interp_float_place` (`interpreter_calls.spl`). Lowering already casts a statically typed integer, u64 included,
so an integer that arrives there comes from an `any`. An assignment, a push and an index store
look up a type only when a variable or field of that name may refuse or change the value (`Environment.place_checks`).

**Order, as measured in compiled code:** an argument, a field and an enum payload stop before the next one is evaluated.
A store evaluates the value, then the owner and the index, then stops; an index out of range is the error then.
`x += text` stops with the line above; `x += bool` and `x += nil` keep the error of the operator.
A stop inside a body skips its pending `defer`, as in compiled code (measured with a bad push into a list of f64). A bad
result is found after the `defer` ran: the shared frontend turns the result into an untyped local, runs the deferred
statements and returns the local. That form reaches compiled code too, but no compiler stops at a bad result yet, so it
is not measured there.

**Also repaired:** a cast lost the sign of an unsigned call result: `big() as f64`, with `big() -> u64` giving 2^63, was
negative, and so was every f64 place that took `big()`.

**Spec:** `test/01_unit/compiler/backend/interpreter_any_into_float_place_spec.spl`

## Open

- **An `f64?` place still takes a text or a bool from an `any`**, as before this change. With `fn idv(x: any) -> any: x`:
  `var o: f64? = nil` and `o = idv("t")` prints t; `val o: f64? = Some(idv(true))` prints true; `P(x: idv("t"))` with
  `x: f64?` prints t; `take(idv(true))` with `a: f64?` prints true; `fn r() -> f64?: idv("t")` prints t. The rule holds for
  the payload as well: such a value has to stop, and nil stays legal. Follow-up change.
- The result of an instance method that returns u64, 2^63 or more, still converts as a negative number, also with a
  written `as f64`: lowering leaves that call unresolved. Functions and static methods are right.
- In `[h, side()]` and `{"a": h, "b": side()}` for a declared list or dict, `side()` runs before the stop; compiled
  code stops first.
- An unsigned integer above the i64 range that comes from an `any` converts as a negative number: the value does not
  carry its sign.
- Compiled code prints this line in its next change, not yet.
