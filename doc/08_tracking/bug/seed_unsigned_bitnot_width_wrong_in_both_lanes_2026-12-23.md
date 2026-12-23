# Rust seed: `~` of an unsigned value is wrong, and its two lanes disagree

**Status:** OPEN (P2)
**Date:** 2026-12-23

`test/fixtures/repro/rel100_value_gaps/unsigned_bitnot.spl` with `a` of 0, seed sha256 `7822808ad2d7`, linux aarch64:

| Expression | Value of the type | Interpreter | JIT |
|---|---|---|---|
| `(~a) as i64`, `u32` | 4294967295 | -1 | -1 |
| `~a == 4294967295u32` | true | false | false |
| `(~a) >> 4u32` | 268435455 | -1 | 1152921504606846975 |
| `~a` returned as `u32` | 4294967295 | 4294967295 | -1 |
| `(~a) as i64`, `u8` | 255 | -1 | -1 |
| `(~a) >> 60u64`, `u64` | 15 | -1 | 15 |

The self-hosted half is `selfhosted_unsigned_bitnot_lanes_disagree_2026-12-22`, fixed and closed. A seed change needs a seed
build and a redeploy.
