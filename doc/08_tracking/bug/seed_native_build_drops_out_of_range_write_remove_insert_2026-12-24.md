# Seed, `native-build`: a write, `remove` or `insert` outside the array is dropped without an error

**Status:** open. **Severity:** P1 (silent loss of data). **Date:** 2026-12-24

The JIT and interpreter part is `seed_jit_drops_out_of_range_write_remove_insert_2026-12-23`, which has its own repair. This
row is what remains: programs that the seed compiles, Stage 2 included.

Measured on aarch64 Linux with a seed built from release 2d6841e1801, Cranelift, `[1, 2, 3]`:

| Line | Compiled program | Wanted |
| --- | --- | --- |
| `xs[3] = 9`, `xs[-4] = 9` | nothing written, exit 0 | stops: "array index out of bounds: index is 3 but length is 3" |
| `xs.remove(3)` | nothing removed | stops with the same text |
| `xs.remove(-1)` | nothing removed | stops with the same text |
| `xs.insert(4, 9)`, `xs.insert(-1, 7)` | nothing inserted | stops with the same text |

Stores at 3 to 39 in a `while` and in a `for` loop, into `u8`, `u32`, `u64`, `i32`, `i64`, `f64`, `text` and `bool` arrays: all
dropped, and the arrays declared before and after keep their values.

Not measured: LLVM.

## An inline store without a check

`xs.push(v)` in `while i < cap` on an array from `rt_array_new_with_cap(cap)` becomes a plain store at index `i`
(`loop_append_bound_proof`, `compile_inline_typed_words_store_known_data_at`). Nothing checks that `i` starts at 0 and grows
by 1. Measured on the JIT with `[u64]`, `cap = 4` and `i = i + 3`: two pushes give an array of length 4 with 5, 5, 114, 0, so the
length is wrong and elements were never written. By reading, a `cap` that grows in the body lets the store write behind the
buffer. Repair with the bounds step: take the proof only when `i` starts at 0, its last statement is `i = i + 1`, and `cap` does
not change.

## Repair

The native bounds step: compiled programs stop with the index message for all three and for reads outside the array. It
needs `rt_trap_index_oob` in the simple-os boot runtimes first, or no kernel image links. `tests/field_array_insert_jit.rs` pins
the unchanged array without the JIT flag, and changes with it.
