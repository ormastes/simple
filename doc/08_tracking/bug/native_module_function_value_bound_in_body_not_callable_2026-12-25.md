# A module lambda bound to a local cannot be called natively

**Status:** open (P2)

```simple
val INC = \n: n + 1
fn main() -> i64:
    val f = INC
    print "{f(4)}"
    0
```

Expected: `5`. The native build says "indirect callable lacks a proven function signature". `val fs = [INC]` with
`val f = fs[0]` gives the same message.

Release 865e737ea64 gives the same message for both. A typed local works: `val f: fn(i64) -> i64 = INC`.
