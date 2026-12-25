# Native: an integer beside a float in a list literal reads as a number near 0

**Status:** open
**Severity:** P1
**Found:** 2026-12-24

`val m = [1.5, 1]`: `m[1]` prints 0.000... instead of 1.0; the bits of the integer are read as a float. A variable (`[f, n]`) is the same. The interpreter prints 1.

```simple
fn main():\n    val m = [1.5, 1]\n    print "{m[1]}"
```

```text
native: 0.000... (a value near 0)\ninterpreter: 1
```

The same on release 311ecf7ceff and on the option-operand branch, 2026-12-25. Beside an optional float the integer is converted (elements_for_option_slot_v1); a plain float list has no such step. Expected by decision 37: 1.0.
