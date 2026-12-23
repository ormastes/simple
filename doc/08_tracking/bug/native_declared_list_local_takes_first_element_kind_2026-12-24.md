# Native: a local declared `list` reads every element as the kind of its first one

**Status:** VERIFICATION PENDING (P1, silent wrong value; repaired in source, no Phase 3 binary measured)
**Date:** 2026-12-24

```
struct S:
    n: i64
enum E:
    A
    B(n: i64)
fn mk(v: i64) -> i64?: if v >= 0: Some(v) else: None
fn main():
    val d: list = [true, 1, false, 0, nil, "x"]
    var o = ""
    for x in d:
        o = o + (match x:
            case true: "T"
            case false: "F"
            case _: "-")
    print o
```

A plain read is wrong as well, and that is the common form:

```
val d: list = [true, 1, false, "x", 2.5]
print "{d[0]} {d[1]} {d[2]} {d[3]} {d[4]}"     # true 1 false x 2.5; native code printed <value:0x1> 0 0 0 0
```

All measured on release b916df4db01. By index, in a loop and in a match (`TFFFFF` for `T-F---` above); after a first text every other element is `""`; after a
first float it is 0. `d = ["a", true]` on a `var d: list = [1, 2]` prints an address, and `d.push("x")` made later elements texts. `val d: list = [1]` with
`val a: bool = d[0]` gave true and did not stop. Through a parameter (`fn q(d: list)`) it was right.

A struct field was worse: `H(d: [7, 8])` with `d: list` stored 0 in the field, so `h.d.len()` was 0 and a loop over it did nothing.

**Causes and repair**

- `lower_array_lit` typed a literal by its first element even in a slot declared `list`; it takes the element type of the slot now.
- the binding copied the literal's type over the declared `list`; the declaration wins, except over a packed `[f64]`.
- a push, an insert or `d[i] = v` changed the element type of the whole list; it does not for a `list`.
- a literal for a `list` field went through the check for enum payloads; it is lowered like a declared local.
- `h.d[1]` was untagged twice when the literal stood in the constructor.

Spec: `test/01_unit/compiler/mir/list_declared_native_spec.spl`, 0 of 4 on release, 4 of 4 with the repair.

**Still open:** `var d: list = ints` (an `[i64]` variable), then `d.push("x")`: `d[0]` prints as an empty text. An unannotated `val d = [1, "x", true]` has a row of
its own, `native_unannotated_mixed_literal_takes_first_element_kind_2026-12-24`.
