# An operator on the untested result of `pop()` uses the option, not its value

**Status:** VERIFICATION PENDING (P1, silent wrong value in native code; repaired in source, no Phase 3 binary measured)
**Date:** 2026-12-24

```
fn popped(d: list) -> i64:
    var e = d
    val x = e.pop()
    x + 5
print popped([1, 2])      # expected 7
```

- Native: an address (210372033555382 in one run), on release 2f27e95dcbb and on `work/rel100-list-any-land-c21f`. `val x = d.first()`
  followed by `x + 5` does the same (measured on the branch).
- Self-hosted interpreter: stops with "invalid operands for +", on release and on the branch (measured by review 94).
- Seed interpreter: 7.

Decision 21: a binding that was not tested is a plain `T` place, so the value is taken out of the option, and an absent one stops.
`d.pop()! + 5` and `(d.pop() ?? 0) + 5` are right.

Repaired by the native part of decision 21: in a place of type `T` the accessor stops on an empty array ("pop on empty array") and gives the element; an
element of a `list` or `[T]` stays the tagged word that `d[i]` gives. Spec: `test/01_unit/compiler/mir/array_accessor_absent_native_spec.spl`.
