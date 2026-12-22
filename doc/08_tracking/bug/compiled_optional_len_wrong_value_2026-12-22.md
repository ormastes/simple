# Compiled `len()` of an optional list or text gives a wrong value

**Status:** OPEN (P1): silent wrong value
**Date:** 2026-12-22

For `o: [i64]?`, both `len(o)` and `o.len()` compile without a diagnostic. Seed JIT on
linux-aarch64, with the fix of `compiled_free_len_call_wrong_value_2026-12-22`, result stored
as `i64` (both forms give the same):

| Items | `o` holds the plain list | `o` holds `Some(list)` | `len(o!)` |
|---|---|---|---|
| 0, 1, 2 | right | -1 | right |
| 3 | nil | -1 | 3 |
| 8 | 1 | -1 | 8 |
| 40 | 5 | -1 | 40 |

- `len(o) == 2` is false for two items, although the stored value is 2.
- `text?` holding `Some("hello world")` prints an opaque value; `len(s!)` is 11.
- `o = nil` gives -1.
- The interpreter gives the right count for a plain list, and an error for `Some(list)` and nil.

The plain-list values look like the raw count read as a tagged word (40 / 8 = 5). The lowering
step was not traced.

Not checked: native binaries and the self-hosted compiler.
