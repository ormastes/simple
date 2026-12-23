# Native: an element of a `list` parameter is untagged twice

**Status:** VERIFICATION PENDING (P1)
**Date:** 2026-12-23

```
fn at0(d: list) -> i64:
    d[0] as i64
print "{at0([200, 100, 8])}"      # rc.78 native-build: 25, seed: 200
```

| Use of `d[0]` or of `x` in `for x in d` | rc.78 `native-build` | Seed |
| --- | --- | --- |
| `d[0] as i64` | 25 | 200 |
| sum of `x as i64` over [200, 100, 8] | 126 | 308 |
| `"{d[0]} {d[1]}"` | `25 <value:0x64>` | 200 100 |
| `d[0] == 200` | false | true |
| `val v: i64 = d[0]` | 200 | 200 |

It is the same for `[i64]`, `[u64]` and, since the repair of `native_u8_array_insert_stores_an_eighth_2026-12-23`, for `[u8]`.
Text and f64 elements are right.

The index read decodes the element to an integer. The type of the expression stays `Any`, so the cast, the interpolation and the
comparison take the integer for a tagged word and untag it again if its low three bits are zero. `d.get(0)` and `d.last()` are right.
