# Interpreter: join accepts a bound text? that native and the direct form refuse

**Status:** open (P3)

Decision 39: an element of any type `T?` is not a text, so a `join` over it stops.

| program | interpreter | native |
|---|---|---|
| `[xs.last(), "b"].join(",")` | stops | stops |
| `val w = xs.last()`, then `[w, "b"].join(",")` | `q,b` | stops |
| `fn f(w: text?)`, called with a plain text, then `[w, "p"].join(",")` | `x,p` | stops |
| a struct field `o: text?` set to a plain text, `[w, "b"].join(",")` | `so,b` | stops |
| `val w = opt(true)` (a function returning `text?`) | stops | stops |

Native is right. The interpreter sees the value only: when the binding, the parameter or the field holds the bare text, nothing says that its type is `text?`.

## What was run

Measured on 51358deddd0 (release/1.0.0 with the join check 0fc016da2a0), the pure-Simple compiler run from source: its interpreter, and native LLVM on linux aarch64.
