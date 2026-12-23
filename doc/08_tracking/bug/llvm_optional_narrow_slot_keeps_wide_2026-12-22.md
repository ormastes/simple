# Native LLVM: an optional narrow integer slot keeps the wide value

**Status:** CLOSED (P2, 2026-12-23, fixed in MIR lowering)
**Date:** 2026-12-22

```simple
fn id(n: i64) -> i64:
    n

fn main():
    val n = id(300)
    val o: u8? = n
    print "{(o ?? 0) as i64}"
```

| slot | `n` | seed JIT | rc.78 LLVM `native-build` |
|---|---|---|---|
| `u8?` | 300 | 44 | 300 |
| `i8?` | 200 | -56 | 200 |
| `i16?` | 40000 | -25536 | 40000 |
| `i32?` | 4294967297 | 1 | 4294967297 |
| `u16?` | 70000 | 4464 | 70000 |
| `u32?` | -1 | 4294967295 | -1 |

A plain `u8` slot is narrowed in both. The seed interpreter and the self-hosted HIR interpreter keep the wide value, like LLVM.

Found while fixing `selfhosted_hir_interp_narrow_cast_store_keeps_wide_2026-12-22`. The payload was boxed at 64 bits; the slot now casts it first. The two interpreters still keep the wide value.
