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

## Second entry: a direct call

`val h = \j: ..` called as `h(i)` was written in place too (`try_inline_lambda_call`), also with a
written type on the variable. A `return` and a `?` in it both left the function around it. A lambda
that is passed to a function, stored in a field or returned from a function was right.

```simple
fn f(i: i64) -> i64:
    val h = \j:
        if j % 2 == 1: return 7
        j
    val a = h(i)
    mark(2)
    val b = h(i + 1)
    mark(3)
    a + b          # marks for i = 0..3: expected 23 23 23 23, native 2 0 2 0
```

After the repair of `?` and `defer` (question_mark_err_return_skips_defer_pure_simple_2026-12-24)
the wrong exit also left without the defers of the function around it. No function in `src` has
both a `defer` and a lambda.

## Repair (2026-12-24)

`lower_inline_lambda_body_with_locals` gives a lambda with a `return` or `?` to
`call_leaving_lambda_v1` (`leaving_lambda_v1.spl`): it is lifted with the types of its
arguments and called. This covers `map`, `reduce`, `find`, the `map` of an optional or a
result, and a direct call of `val h = \x: ..`. Spec: `lambda_exit_native_spec`. Open until
a compiler built from the repair shows it.
