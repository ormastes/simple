# Rust seed JIT: a u64 above 2^63 beside a float converts as signed

**Status:** OPEN (P2)
**Date:** 2026-12-26

## What goes wrong

`u: u64 = 16000000000000000000`, typed parameters. Is the result above 0?
Measured on release `d776189cb8c`, seed s198h, aarch64 Linux.

| operation | self-hosted interpreter | native | seed interpreter | seed JIT |
|---|---|---|---|---|
| `1.0 + u` | no | yes | yes | no |
| `1.0 / u` | yes | yes | yes | no |

## Rule (decided 2026-12-26)

A u64 converts to a float as unsigned, in every lane and for every operator: always "yes".
**The seed interpreter is right in both and must not be changed.** This row is about the seed JIT only.

## Related

- `selfhosted_interp_u64_above_i63_prints_and_floats_signed_2026-12-23`: the "no" of the self-hosted interpreter.
