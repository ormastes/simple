# An importer gets a wrong value from a function with an untyped default

Status: open 2026-12-31, P1: a wrong value without an error. Seen natively on release/1.0.0
(adbaa759039), Windows x86_64, with the compiler sources run by the seed.

Module `own` declares the function, module `app` imports and calls it.

| in `own` | call in `app` | wanted | printed |
|---|---|---|---|
| `pub val K = 10`, `pub fn k(n = K) -> i64: n as i64 + 1` | `k()` | 11 | 81 |
| `pub fn h(s = 2 as f64) -> f64: s + 1.0` | `h()`, `h(3.5)` | 3.0, 4.5 | 0, 0 |
| `pub fn g(on = not true) -> text: if on: "true" else: "false"` | `g()`, `g(true)` | false, true | two addresses |

The same calls inside one module are right, and so are, from an importer, `n = 10u8`
and `n = K` with `K = 10u64`.

Read in the source, not proven by a repair: the surface an importer reads knows the type of
a default only when it is a plain literal (`_surface_param_default_type_name_v1`), so
the importer passes a boxed value; the owner settles `K` as `i64` and reads a plain
one (80 is 10 with its tag). The cause of the other two rows is not looked for.

Workaround: write the type of the parameter, and the result, in `own`.
