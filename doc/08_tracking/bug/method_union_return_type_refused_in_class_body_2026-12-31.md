# A union return type on a method in a class or struct body is refused

```simple
class CErr:
    m: text
class P:
    n: i64
    fn g(k: i64) -> i64 | CErr:
        k
fn main():
    print("x")
```

The pure-Simple `check` reports `E0002: unexpected token` at the `|`. Measured
2026-12-31 on linux_aarch64 with `src/app/check/main.spl` built natively from
release 5455f1b143e:

| place of `g` | E0002 |
|---|---|
| `class P:` body | 3 |
| `struct P:` body | 3 |
| `impl P:` | 0 |
| free function | 0 |

The Rust seed accepts the method. After the error the body is lowered without
`self` and the parameters, so the same file also reports `unresolved name`.

Status: open. The place in the parser is not located.
