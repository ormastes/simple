# Native: `xs.push(n)` with an integer `n` on `var xs = [1.5]` reads near 0

**Status:** open
**Severity:** P1
**Found:** 2026-12-25

`push(1)` and `xs[0] = 3` with a literal convert; an integer variable does not. The interpreter keeps the integer (4 instead of 4.0).

```simple
fn j(n: i64) -> text:
    var xs = [1.5, 2.5]
    xs.push(n)
    "{xs[2]}"
fn main(): print j(4)
```

```text
native: 0.000...
interpreter: 4
expected: 4.0
```

Measured 2026-12-25 on the float list branch over 36dbf25f7f3. The push in the seed JIT is separate work.
