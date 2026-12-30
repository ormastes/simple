# Interpreter: an element of a `list` is not checked at a typed place

**Status:** FIXED (P1, self-hosted HIR interpreter repaired 2026-12-26)
**Date:** 2026-12-24

```
fn whole(d: list) -> i64:
    d[0]
```

| Element | Self-hosted interpreter | Seed interpreter | Native, `work/rel100-list-any-land-c21f` |
| --- | --- | --- | --- |
| 4.5 | 4.5 | 4.5 | stops |
| true | true | true | stops |
| `[1, 2]` | [1, 2] | [1, 2] | stops |
| a struct | the struct | the struct | an address, see `native_list_element_kind_unchecked_places_2026-12-24` |
| nil | nil | refused | stops |

A bool place takes `[5]` as true in the self-hosted interpreter; native code gives false. `var s = 0; s = d[0]` and
`for e in d: s += e` with a float element do not stop either (4.5 and 5.5).

The self-hosted interpreter was measured by review 94, the same on release 2f27e95dcbb; the seed and native code by the lane.
For a bool native code stops in an integer place while both interpreters return `true`: one of the two has to change, and the rule for
floats says it is the interpreters.
By the owner's decision of 2026-11-24 a float in an integer place is a type error.

## Repaired: the result of a function

The self-hosted interpreter stops when a function that declares an integer, a float or a bool returns another kind, from its tail or an early `return`:
`'whole' is declared to return i64, but its result is of another kind`. A char, Unit and an opaque pointer pass as before.
Spec: `test/01_unit/compiler/backend/interpreter_scalar_return_kind_spec.spl`.

Still open: a binding with a declared type, a parameter, a field, `s = d[0]` and `s += e` in the self-hosted interpreter; every place in the seed
(only nil is refused in a result).
