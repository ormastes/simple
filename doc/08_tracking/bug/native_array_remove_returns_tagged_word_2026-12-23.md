# Native: `xs.remove(i)` returns the tagged word instead of the element

**Status:** VERIFICATION PENDING (P1), repaired in the source (`eb7b6cc9e8e`), awaiting rebuilt Stage 2 / RC verification
**Date:** 2026-12-23

| Program | rc.78 `native-build` | Seed |
| --- | --- | --- |
| `[200, 100].remove(0)` on `[i64]`, `[i32]`, typed or not | 1600 | 200 |
| `val r: u8 = xs.remove(0)` with 200 | 64 | 200 |
| `["x", "y"].remove(0)`, `[1.5, 2.5].remove(0)` | a raw handle, printed as a number | x, 1.5 |
| `[true, false].remove(0)` | true | true |

The array that stays behind is right. The seed is 471f3e4839dc. `rt_array_remove` returns a tagged word for every storage;
the lowering only marked that word as a runtime value and passed it on, and its readers took it for the element.

## Repair

`remove` decodes the word with the element type of the receiver. A record keeps its owner, as in the loop over a record
array. If the element type is not known, the word stays a runtime value as before.

`array_element_native_reads_spec` lowers `test/fixtures/compiler/array_element_reads/remove.spl` with this tree's compiler,
links the C runtime and runs it: 0 of 1 before, 1 of 1 after, for u8, i64, i32, text, f64, bool, struct, class, optional
and nested array. The Phase 3 objects of 2026-12-23 were scanned: all eight calls in the 1031 finished objects drop the result.

A `[char]` slot holds a text handle, because a character literal is still a text; `remove` reads it as text (`chars.spl` in the same spec).

Ownership: 600,000 removes each on `[text]`, `[[i64]]` and `[class]`, result kept, passed on and dropped, give the right sums and
leave the right array, at the default and with `SIMPLE_NATIVE_TEXT_RC=3`, also when freed memory is overwritten
(`MALLOC_PERTURB_`). Nothing is freed twice. A removed element is not released with `SIMPLE_NATIVE_TEXT_RC=3`: 200,000 rounds on
`[text]` grow by 12,159 pages, by 12,158 before the repair, while the same loop with `pop` grows by 27: row `native_array_remove_leaks_element_rc3_2026-12-23`.

Not covered: an index out of range (`native_array_remove_out_of_range_gives_zero_2026-12-23`).

Joined with `native_array_remove_result_is_raw_word_2026-12-23` (PR #19855), which measured the same fault on another tree: 1600 for an
i64 and for a u8 of 200, an address for a text and an f64. Its program is
`test/fixtures/repro/rel100_p3p4_sdk/native_array_remove_result.spl`. `remove(i)` has the type `T`, like an index read, not `T?` like `pop`.

## Re-verification (2026-12-23, `ae4c42548b5`, Linux `aarch64`)

- `test/01_unit/compiler/mir/native_array_remove_result_spec.spl`: 1/1 PASS (`i64 200 201`, `text a`, `f64 1.5`, `u8 200` via LLVM + clang).
- `test/01_unit/compiler/mir/array_element_native_reads_spec.spl`: 10/11 PASS (`remove.spl`, `bytes.spl`, `chars.spl`, and all 7 bounds-check stop cases PASS). The 1 failure is unrelated to `remove`: in `other_types.spl`, `[u64]` reads/pops `20` instead of `160` and `insert` stores `1280` instead of `160` (suspect recent `u64` PR #20052).
