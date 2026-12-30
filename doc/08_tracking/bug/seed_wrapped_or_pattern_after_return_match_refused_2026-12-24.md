# The seed refuses an or-pattern over two lines in `return match`

**Status:** OPEN (P3, Rust seed)

```
enum E:
    A
    B
    C
fn f(e: E) -> bool:
    return match e:
        case E.A |
            E.B: true
        case _: false
```

`compile failed: parse: Unexpected token: expected = or ~=, found Colon`. The
same `match` without `return`, and the pattern on one line, are accepted.
Workaround: two `case` arms. The pure-Simple parser was not tried.
