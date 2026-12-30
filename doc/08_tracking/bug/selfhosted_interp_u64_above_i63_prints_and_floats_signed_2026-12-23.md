# The self-hosted interpreter prints and float-converts a u64 above 2^63 as signed

**Status:** VERIFICATION PENDING (P2)
**Date:** 2026-12-23

## What goes wrong

On the self-hosted HIR interpreter a `u64` of 2^63 or more is printed and converted to a float as a negative `i64`, also for a plain `u64` parameter. Found by review 75 on release `37031b3216f` and on the tip of `work/rel100-u64-narrow-unsigned-c21f`.

| program (a: u64 above 2^63) | right | interpreter | native |
|---|---|---|---|
| `"{a}".len()` | 19 | 20 (a minus sign) | 19 |
| `(a as f64) > 9.0e18` | true | false | true |

Native code is right. Since the u64 repair it is right also for `"{a + b}"` and `(a + b).to_text()` with a narrower unsigned `b` (20 on release, 19 on the tip).

## Also the implicit conversion in `+` (2026-12-26)

`1.0 + u` with `u: u64 = 16000000000000000000` is below 0 on the self-hosted interpreter and above 0 in native code and in the seed interpreter (release `d776189cb8c`, seed s198h). It is the same defect as `a as f64`: a verification has to test both. `1.0 / u` is right.

## Related

- `selfhosted_u64_divide_and_order_signed_2026-12-23`: `/ % < <= > >=` of a u64 on the interpreter, repaired. Printing and the float conversion were not part of it.

## Not measured

rc.78 or another self-hosted binary, the Rust seed's own lanes. The numbers are the reviewer's (irprobe, seed 21c05364c248).
