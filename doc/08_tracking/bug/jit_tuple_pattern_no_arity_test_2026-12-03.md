# Seed JIT: a tuple pattern has no arity test

- **Filed:** 2026-12-03
- **Severity:** P2
- **Status:** OPEN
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
| JIT after the item 3 fix | `error: semantic: tuple index out of bounds: index is 2 but length is 2`, exit 1 |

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

## Fix direction

Add the arity test to the tuple arm, with a length reader that also accepts
an array (array literals flow into tuple-typed slots, and `rt_tuple_len`
answers -1 for an array), then pin `two` for the program above on both
engines in `driver/tests/jit_error_paths_parity.rs`.
