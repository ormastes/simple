# Interpreter: join accepts a text? parameter or field that holds a plain text

**Status:** fixed 2026-12-26 (P3) — `join` in the HIR interpreter now rejects non-empty arrays containing any declared optional element (`text?` param, struct/class field, local, `[text?]`) with `"join needs text elements"`, while preserving untested `[text]` accessors (decision 21 rule 3).

Decision 39: an element of a declared type `T?` is not a text, so a `join` over it stops.

| program | interpreter | native |
|---|---|---|
| `fn f(w: text?)`, called with a plain text, then `[w, "p"].join(",")` | `x,p` | stops |
| a struct field `o: text?` set to a plain text, `val w = s.o`, `[w, "b"].join(",")` | `so,b` | stops |
| `val w = opt(true)` (a function returning `text?`) | stops | stops |

Native is right. The interpreter sees the value only: when the parameter or the field holds the bare text, nothing says that its type is `text?`.

**Not this row:** `val w = xs.last()`, never tested, then `[w, "b"].join(",")`. That `w` is a plain text by decision 21 rule 3, so `q,b` is right. Native stopped there on 0fc016da2a0 and is right on ef8753b3616.

## What was run

Two trees, the pure-Simple compiler run from source, its interpreter and native LLVM on linux aarch64: 0fc016da2a0 (release/1.0.0 with the join check) and ef8753b3616 (with the native half of decision 21, PR #20467). The parameter and the field were run on 51358deddd0 only.
