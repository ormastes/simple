# Native: insert into a `u8` array stores an eighth of a `u8` value

**Status:** CLOSED (P1, 2026-12-23, fixed in MIR lowering)
**Date:** 2026-12-23

```
val a: u8 = id(200) as u8     # fn id(x: i64) -> i64: x
var xs: [u8] = [1]
xs.insert(0, a)
print "{xs[0]}"
```

| Lane | `insert(0, a)` | `insert(0, a + a)` |
| --- | --- | --- |
| rc.78 `native-build` (LLVM) | 25 | 18 |
| seed 471f3e4839dc, interpreter and JIT | 200 | 144 |
| rc.78 `run` | 200 | 400 |

25 is 200 / 8 and 18 is 144 / 8, without a message. `push` and `xs[0] = a + a` give 144 in native code, and `insert` on
`[i32]` is right. The 400 is the repaired
`selfhosted_hir_interp_narrow_cast_store_keeps_wide_2026-12-22`.

Where to look: `lower_unresolved_array_insert_v1` boxes the value and passes it to `rt_array_set`, whatever the storage of
the receiver is; `lower_unresolved_array_push` has its own path for `[u8]`. The cause is read from the source, not proven.
