# Native: an integer beside a float in a list literal reads as a number near 0

**Status:** verification_pending
**Severity:** P1
**Found:** 2026-12-24

`val m = [1.5, 1]`: `m[1]` prints 0.000... instead of 1.0; the bits of the integer are read as a float. A variable (`[f, n]`) is the same. The interpreter prints 1.

```simple
fn main():
    val m = [1.5, 1]
    print "{m[1]}"
```

```text
native: 0.000... (a value near 0)
interpreter: 1
```

The same on release 311ecf7ceff and on the option-operand branch, 2026-12-25. Beside an optional float the integer is converted (elements_for_option_slot_v1); a plain float list has no such step. Expected by decision 37: 1.0.

2026-12-25: repaired. HIR writes a statically known integer beside a float in a list literal as a float (float_list_literal_v1.spl), nested lists and f32 included. Spec: float_list_literal_spec, 11 of 11, 2 of 11 before. Open beside it: a list variable without a declared type inside the literal (native_untyped_list_beside_integer_list_reads_near_zero_2026-12-25) and an any (native_any_beside_number_in_untyped_list_reads_tagged_word_2026-12-25).
