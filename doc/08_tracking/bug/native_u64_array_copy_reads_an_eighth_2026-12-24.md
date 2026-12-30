# Native: a copy of a `[u64]` reads an eighth of every value

**Status:** VERIFICATION PENDING (P1), repaired together with `native_u64_optional_payload_read_as_box_2026-12-24`
**Date:** 2026-12-24

`val xs: [u64] = [7u64, 8u64]`, native code. Nothing stops and nothing is reported: `var y = xs`, then `y[1]`, is 1.

| Form | rc.78 | Stage 2 of cdc0412cf66 | Release source 476aa20ce43 |
|---|---|---|---|
| `var y = xs`, `val y = xs`, `xs.copy()` | 8 | 8 | 1 |
| `var y = h.items` (a field) | 8 | 8 | 1 |
| `var y = xs` where `xs` is a parameter | 8 | 8 | 1 |
| `y = xs` later; a field read, set, or copied with its record; a returned array; `xs[0:2]` | 8 | 8 | 8 |
| the first three forms on i8, u8, i16, u16, i32, u32, i64, f32, f64, bool, text | right | right | right |

It came with 081d2e5fffa (2026-12-23, release only): a `[u64]` became packed, but the copy loop still read raw words and pushed them into
an array of tagged slots. Every compiler built from release source since then, with an own native backend, has it; rc.78 has not.

Repair: one `rt_array_copy`, as for `[u8]`.

Do not build another compiler with one whose own source lies between 081d2e5fffa and this repair.

## Places that copy a `[u64]` this way (search by name in src/compiler, src/lib and src/app, not by type checker)

The `src/lib` places are affected in programs built with a compiler from that window.

- `80.driver/environment_variant_build_planner_v1.spl` 164 and 318, `comparison_words`: CPU feature words of parser variants.
- `lib/common/math/field/fe_p256.spl` 220 and 272: P-256 field reduction. ECDH over P-256 (`ecdh_p256.spl`,
  web push, TLS key exchange) computes wrong results in every program that such a compiler built.
- `lib/common/hash/xxh3.spl` 60 and `lib/common/crypto/xxh3.spl` 286: the streaming XXH3 state; no caller found outside the file. The one-shot
  hash keeps its lanes in locals and is not affected.
- `lib/common/structural/resolve/resolve_frontier.spl` 196: constraint values, used by the GPU SMF linker.
