# Seed JIT: a write, `remove` or `insert` outside the array is dropped without an error

**Status:** CLOSED on 2026-12-24, checked with a seed built from 2d6841e1801 (evidence/rel100_c21f_seed6_rows_2026-12-24.md). Covers the JIT and the interpreter only: objects that the seed compiles with native-build still drop such writes, and session 1857306 files its own row for that.
**Date:** 2026-12-23

Measured with seed 63c7adbec804 (`run --mode=jit`) on `[1, 2, 3]`. The interpreter part is
`seed_interpreter_negative_index_write_and_remove_2026-12-23`.

| Line | Seed JIT | Wanted |
| --- | --- | --- |
| `xs[3] = 9`, `xs[-4] = 9` | nothing written, exit 0 | stops: "array index out of bounds: index is 3 but length is 3" |
| `xs.remove(3)`, `xs.remove(-1)` | nil, nothing removed | stops with the same text |
| `xs.insert(4, 9)` | nothing inserted | stops with the same text |
| `xs.insert(-1, 7)` | `[1, 2, 7, 3]` | stops with the same text |

`xs[-1] = v` writes the last element and `xs.insert(xs.len(), v)` appends, as before.
`xs.set(i, v)` keeps its answer `false`, and `remove` of a missing dict key keeps nil.

## Repair

- `remove` and `insert`: `rt_array_remove` and `rt_array_insert` report while JIT code runs.
- `xs[i] = v`: generated code reports when the writer wrote nothing. A writer call without a result register is the
  assignment; `.set` keeps its register, also when its answer is not read.
- LLVM JIT: the same check in its own code generator.

## Open

- Objects that the seed compiles (Cranelift and LLVM, Stage 2 too) still drop the write, as their reads still give nil. The same
  holds for `insert` and `remove` in them: `rt_array_insert` answers false and `rt_array_remove` nil unless the JIT flag
  (`rt_is_jit_runtime`) is set. This exception is temporary: session 1857306 makes compiled programs stop with the index
  message for all three, in its own pull request after this one lands.
  `tests/field_array_insert_jit.rs` runs without the flag and pins the unchanged array.
- A receiver that is not an array (nil) still drops the write.

## Places in `src` and `examples` that could depend on the old behaviour

Text search, read by hand; `src/compiler_rust/lib` was not read.

- `insert` with a position that can be negative: none. All positions are insertion-sort places from 0 to `len`.
- `insert` behind the end: one. `src/app/mcp/nogc_async_mut/editor.spl` (`replace`) with a start line behind the end of the
  file: the new lines were dropped and the answer was `Ok`. It is an error on work/rel100-mcp-editor-replace-c21f. Its `insert` (line 102) limits the position.
- `xs[xs.len()] = v`: none in `src` or `examples`. In `test` only `test/fixtures/compiler/u8_ill_typed_store_lane_probe.spl:17` and
  `:19`, which no spec runs.
- A counter that runs to the length (`xs[count] = v`): 200 lines. For about 40 arrays the declaration was read: all have their full
  size at the start, or use `push` when the counter reaches the length. Not read: most of `src/os`, `src/app`, and the crypto and
  Vulkan files.
- An array that starts as `[]` and is written by index first: 27 matches; the 6 that were read are behind a search or a length check, the others by their line only.
- Byte arrays: the interpreter used to fill the gap with zeros and append. Census of all index stores into a local `[u8]` in `src`
  (1,056 lines, frozen folders included): 114 arrays do not start with a repeat literal of their size. 100 of them have a `push`,
  an append or a new value between the declaration and the first store (10 of these functions were read, the others by the
  presence of that line only). The other 14 get their value from a call or a literal; their declaration and first store were
  read. No caller was found that fills a byte array by a store behind its end.
- Every other element type, `src`: 10 stores into an array that starts as `[]` and is never filled by name in its function. All 10
  are coverage counters (`x[i] = x[i] + 1`, filled by a helper that gets the arrays); the read before the store already stopped.
- Not covered by the census: a store into an array parameter or a field.
