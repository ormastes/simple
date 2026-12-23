# Native: a local declared `list` reads every element as the kind of its first one

**Status:** OPEN (P1, silent wrong value)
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

Native code prints `TFFFFF`, the interpreter `T-F---`. The same on release b916df4db01. Plain reads are wrong too: of `[true, 1, false, nil, "x", 2.5]`
`"{d[1]}"` prints 0. By index and in a loop; with integer cases a list that starts with `true` takes `case 1` for it; after a first text every other element is
`""`. `val d: list = [1]` and then `val a: bool = d[0]` gives true and does not stop. Through a parameter (`fn q(d: list)`) it is right.

The binding keeps the type of the literal, which is that of its first element, and drops the declared `list`. Repair in work.
