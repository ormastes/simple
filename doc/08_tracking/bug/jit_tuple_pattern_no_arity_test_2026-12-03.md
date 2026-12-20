# Seed JIT: a tuple pattern has no arity test

- **Filed:** 2026-12-03
- **Severity:** P2
- **Status:** FIXED (same PR as the item 3 fix, #14018)
- **Found by:** item 3 of `doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md`
- **Affects:** seed Cranelift JIT lane (untyped match subject or destructured value)

## Symptom

```simple
fn anyt(n: i64):
    if n > 0:
        return (1, 2, 3)
    (1, 2)
fn main():
    val t = anyt(0)
    match t:
        case (a, b, c): print "three"
        case (a, b): print "two"
        case _: print "other"
```

| engine | result |
|---|---|
| interpreter | `two` |
| JIT before the item 3 fix | `three` (binds `c` to nil, takes the first arm) |
| JIT with the item 3 fix alone | `error: semantic: tuple index out of bounds: index is 2 but length is 2`, exit 1 |
| JIT with this fix | `two` |

`val (a, b, c) = two_tuple` bound `c` to nil on the JIT; it is now the same
tuple error. The interpreter stops there too (`variable c not found`).

A statically typed subject is not affected: its pattern reads use literal
indices inside the arity.

## Cause

`sequence_condition_typed`
(`src/compiler_rust/compiler/src/hir/lower/expr/control.rs`) adds a length
test for an array pattern (`rt_array_len(slot) == n`, or `>=` with a rest
pattern) and none for a tuple pattern. The element reads are plain index
expressions on the subject, so a pattern longer than the tuple reads past its
end. That read was nil until the tuple arm of `rt_index_get` began reporting
it on a JIT run.

A typed case broke outright with the item 3 fix alone: `val t = (1, 2)`
matched against `case (x, y, 0)` then `case (x, y)` printed `pair` on the
interpreter and on the old JIT (the read past the end was nil, and nil is not
0), and stopped with the tuple error once that read was checked.

## Fix

`sequence_condition_typed` now leads a tuple pattern's condition with an
arity test unless the subject's declared type is a tuple of the pattern's
arity: `rt_tuple_len(slot) == n or rt_array_len_safe(slot) == n` (`>=` with a rest
pattern). The second reader accepts an array that flowed into a tuple slot;
`rt_tuple_len` answers -1 for it. The element tests follow under `and`, so a
pattern of the wrong arity never reads an element.

The subject need not be a sequence (`case (0, y)` on `5`; the nested
`(0, b)` of `((0, b), c)` on `(1, 2)`, which exited 139 with the first form
of this fix). A subject declared as a raw scalar makes the condition `false`
without a call. Otherwise:

- a tuple pattern asks the type-checked readers: `rt_tuple_len`, and for a
  pattern with at least one element `rt_array_len_safe` (it answers 0 for a
  non-array, so it is never asked about an empty pattern);
- an array pattern on a subject not declared an array first asks
  `rt_value_is_array` (item 8 of the follow-ups record; it replaced the
  earlier `rt_value_is_nil/int/float/bool` exclusions below, which let a text,
  dict or tuple of the right length match), then keeps `rt_array_len`,
  the reader it always used. The JIT inlines that reader unchecked, which is
  why a scalar faulted (also before this change); on a heap value its answers
  are the old ones, so `case []` matches an empty array and not a text or a
  tuple. A second form of this fix used `rt_array_len_safe` here and `[]`
  matched every non-array.

This is HIR lowering, shared by every lane: an AOT build gains the same test
for a tuple pattern on a subject not declared as a tuple of that arity.
Declared tuples of the right arity lower exactly as before.

Not changed: a destructuring `val (a, b, c) = two_tuple` has no arm to fall
to; it is an error on both engines (the interpreter's text is
`variable c not found`, the JIT's the tuple index error).

Tests (`driver/tests/jit_error_paths_parity.rs`):
`tuple_pattern_longer_than_a_typed_tuple_falls_through`,
`tuple_pattern_longer_than_an_untyped_tuple_falls_through`,
`tuple_patterns_of_the_right_arity_are_unchanged`,
`tuple_pattern_on_a_scalar_subject_falls_through`,
`nested_tuple_pattern_on_a_scalar_element_falls_through`,
`array_pattern_on_a_scalar_subject_falls_through`,
`empty_array_pattern_matches_only_an_empty_array`.
