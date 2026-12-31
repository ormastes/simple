# An importer gets a wrong value from a function with an untyped default

Status: open 2026-12-31, P1: a wrong value without an error. Seen natively on release/1.0.0
(adbaa759039), Windows x86_64, with the compiler sources run by the seed.

Module `own` declares the function, module `app` imports and calls it.

| in `own` | call in `app` | wanted | printed |
|---|---|---|---|
| `pub fn h(s = 2 as f64) -> f64: s + 1.0` | `h()`, `h(3.5)` | 3.0, 4.5 | 0, 0 |
| `pub fn g(on = not true) -> text: if on: "true" else: "false"` | `g()`, `g(true)` | false, true | two addresses |

The same calls inside one module are right, and so is, from an importer, `n = 10u8`.
A default `n = K` with `K = 10` is right as well: an earlier version of this record said
81 for it, which was a mistake of the test helper.

Read in the source, not proven by a repair: the importer finds no type for such a default.

Workaround: write the type of the parameter, and the result, in `own`.
