# Native: a `return` in a `map` callback leaves the calling function

**Status:** open
**Severity:** P1, silent wrong behaviour
**Found:** 2026-12-24 on release/1.0.0, native LLVM, linux aarch64

```simple
fn main() -> i64:
    val xs: [i64] = [1, 2, 3]
    val m = xs.map(\x:
        if x > 1:
            return 9
        x)
    print "map {m[0]} {m[1]} {m[2]}"     # expected "map 1 9 9"
    0
```

The Rust seed's interpreter prints `map 1 9 9`. The native program prints nothing and ends with
exit code 9: the `return` left `main`.

`lower_array_map` lowers the callback body in place through
`lower_inline_lambda_with_locals`, and `Return` in that body becomes the return of
the enclosing function. Every caller of that helper has the same shape; only `map`
was run.

`fold`, `filter`, `any` and `all` are not affected: with a `return` in the callback
they call a lifted function, or refuse the program when that function would lose a
float, bool, text or record type (`hof_callback_in_place_v1`, `am_has_return`).

Repair idea: give a body lowered in place its own result local and exit block, and
let `Return` go there. That would also let the four methods above accept such callbacks.
