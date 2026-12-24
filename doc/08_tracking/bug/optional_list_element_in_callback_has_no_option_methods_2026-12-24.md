# is_none() on an element of a [i64?] in a fold callback is an unresolved method

**Status:** open (P2, a right program is refused)

```simple
fn main():
    val ys: [i64?] = [1, None, 3]
    val n = ys.fold(0, \a, x: if x.is_none(): a else: a + 1)
    print "{n}"     # expected 2
```

Both lanes refuse it: "unresolved method call: is_none (receiver kind i64)". The same with a `return` in the callback. The callback parameter is taken as `i64` instead of `i64?`.

## What was run

Measured on 0fc016da2a0 (release/1.0.0 with the join check), the pure-Simple compiler run from source: its interpreter, and native LLVM on linux aarch64.
