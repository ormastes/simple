# Rust seed: a declared narrow return type is not applied when the call is used directly

**Status:** OPEN (P2). Still wrong on the seed of 25680dca932 (24 Dec 2026)
**Date:** 2026-12-23

## What goes wrong

On the Rust seed, a function with a declared narrow integer return type (`-> i32`, `-> u8`) hands back the wide value when the call is used directly in an expression. Bound to a `val` first, the value is wrapped.

```
fn r8(a: i64) -> u8:
    val wide = a + 1
    return wide

fn r32(a: i64) -> i32:
    a * 2

fn main():
    val c = r8(299)
    print "{c} {r8(299)} {(r8(299) as i64) + 1} {r32(4000000000)}"
```

| | right | seed, `run` and `run --interpret` |
|---|---|---|
| `val c = r8(299)` then `c` | 44 | 44 |
| `r8(299)` in the string | 44 | 300 |
| `(r8(299) as i64) + 1` | 45 | 301 |
| `r32(4000000000)` | -589934592 | 8000000000 |

Seen first on `smf_name_hash` (`src/compiler/80.driver/smf_writer.spl`, declared `-> i32`, an FNV hash kept in an untyped local): `"{smf_name_hash("main")}"` prints -6822530480331496952 on the seed; the i32 value is -359603704.

## Lanes

- Rust seed (private build, sha256 471f3e4839dc), `run` and `run --interpret`: wrong, the same values. Which of the two is the JIT was not established.
- Self-hosted HIR interpreter and LLVM IR of release built with clang and the C runtime (both from source on that seed): right, -359603704, -359603703 and 45 for `h("main")` bound, `(h("main") as i64) + 1` and `(r8(299) as i64) + 1`.
- rc.78 and Cranelift: not run.

So only the seed is wrong: a candidate for seed 7 (lane A).

## Related

- `selfhosted_signed_narrow_int_no_wrap_2026-12-22` notes in passing that "the seed does not use the return type" (`(s.get() + s.get()) as i64` with `-> i32`); it has no row of its own there.
- `selfhosted_hir_interp_narrow_cast_store_keeps_wide_2026-12-22` covers the return value on the self-hosted interpreter, which is right today.

## Effect

Code that the seed runs as source during bootstrap and that relies on the wrap of a narrow return (a hash, a checksum) computes with the wide value on the seed and with the wrapped one in the self-hosted binary. `smf_name_hash` is such a site: its one caller (`smf_writer.spl:446`) writes the value with `smf_u32_to_bytes`. Whether that keeps only the low four bytes on the seed was not checked.
