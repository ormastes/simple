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

- `lower_array_lit` typed every literal by its first element. In a slot declared `list`, a literal whose elements are of different kinds now holds elements of any
  kind. Elements of one kind keep their type: a tagged word tells its kind, but not the parts of a tuple or an option.
- a push, an insert, `d[i] = v` or `d = [..]` with another kind makes such a binding a list of any kind from that line on.
- a list that came from elsewhere (a parameter) is no longer typed by the first push.
- a literal for a `list` field went through the check for enum payloads; it is lowered like a declared local.
- `h.d[1]` was untagged twice when the literal stood in the constructor.

Spec: `test/01_unit/compiler/mir/list_declared_native_spec.spl`.

**Still open (as on release):**

- a tuple or option beside another kind in one list: `[(1, "a"), 5]` reads the tuple, `[5, (1, "a")]` prints an address for it.
- a literal of another kind assigned in one branch only: after the `if` the list is read as the kind that stands last in the text.
- a literal of mixed kinds inside another list, `[[1, "a"], [true, 2]]`, is still typed by its first element.
- the kind changes later in the text than a read in the same loop (`while ..: print e[0]; e = ["w", i]`): the second round prints an address.
- `var d: list = ints` (a typed array, also `[bool]`, `[u8]`), then `d.push("x")`: the elements are read as those of the source. A `[f64]` source refuses the push.
- `val d: list = [1]`, then `val a: bool = d[0]` gives true; with a literal of several kinds it stops.
- a store of another kind into, or another literal for, a list that began as `[1.5, 2.5]`: the elements are read as floats.
- `val d: list = [1.5, 2]` gives 2 for `d[1]`; the interpreter makes a float array of it, 2.0.
- a literal as a branch value (`val d: list = if c: [true, 1] else: ..`) and in an enum payload is typed by its first element.
- an unannotated `val d = [1, "x", true]` has a row of its own, `native_unannotated_mixed_literal_takes_first_element_kind_2026-12-24`.

## Status: CLOSED (2026-12-28)
- Verified on `5407e3c33b06fda94360bc71ab92a393a2433cd6` (`native`/`llvm`/`stage2`): list_declared_native_spec 11/11, declared_list_u64_prevention_spec 2/2, Stage-2 native list_declared.spl LIST_DIFF=0 PASS.
- `close_evidence reproducer=test/01_unit/compiler/mir/list_declared_native_spec.spl prevention=test/01_unit/compiler/mir/declared_list_u64_prevention_spec.spl`
