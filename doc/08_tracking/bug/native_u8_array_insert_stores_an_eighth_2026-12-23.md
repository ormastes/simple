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

25 is 200 / 8 and 18 is 144 / 8, without a message. Only a multiple of eight, from 8 up, is damaged, and only at or after
the insert position: `insert(0, 8)` into [200, 100, 7] gives [1, 25, 100, 7]. `push` and `xs[0] = a + a` give 144 in native
code, and `insert` is right on every other element type. The 400 is the repaired
`selfhosted_hir_interp_narrow_cast_store_keeps_wide_2026-12-22`.

`lower_unresolved_array_insert_v1` moves the slots with `rt_array_get` and `rt_array_set`. For a `[u8]` the first returns
the raw byte and the second untags any word whose low three bits are zero.

The same raw byte is untagged by `pop`, `first`, `last`, `get`, `map`, `filter`, `any` and `all`: `pop()` of [160, 168] gives 21,
`filter(\x: x > 160)` gives an empty array. A `[u8]` that arrives as a bare `list` or as a generic `[T]` is also wrong for `d[0]`,
and as a `list` for `for x in d`.

## Repair

`emit_array_slot_word_v1` answers a tagged word for every storage and is now the only reader in `insert`, `map`, `filter`, `any`, `all`,
`fold`, `first`, `last`, `get` and `pop`. A known `[u8]` uses `rt_bytes_u8_at`; a `list`, a `[T]` or an unknown element uses `rt_index_get`,
which looks at the array; every other type keeps `rt_array_get`. `d[i]`, `for` and the array copy use it for `list` and `[T]`.

`array_element_native_reads_spec` runs the table natively, `u8_array_insert_native_repro_spec` and
`u8_array_element_methods_native_prevention_spec` (PR #19855) the insert and the methods. Not proven with a self-hosted binary. Cost: a read `d[i]` on a `list` or `[T]` took 1.13 to 1.45 s for 10^8 reads
before and 1.74 to 3.00 s after, on a loaded host. Typed arrays are unchanged.

Not covered: a `[u8]` accepted as `[i64]` (`native_u8_array_as_i64_array_reads_an_eighth_2026-12-23`) and the integer elements of a
`list` (`native_list_element_untagged_twice_2026-12-23`).
