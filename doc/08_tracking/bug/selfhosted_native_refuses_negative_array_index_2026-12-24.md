# Self-hosted compiler: `xs[-1]` on an array stops in a compiled program

**Status:** open. **Severity:** P2 (loud, a correct program does not run). **Date:** 2026-12-24

Measured with rc.78 on aarch64 Linux, `var xs: [i64] = [1, 2, 3]`:

| Line | `simple run` | `native-build` |
| --- | --- | --- |
| `xs[-1]` read | 3 | stops: "array index out of bounds: index is -1 but length is 3" |
| `xs[-1] = 9` | last element is 9 | stops with the same text |
| `xs[i] = 9`, `i: i64` with the value -1 | not run | stops with the same text |

`syntax_quick_reference.md`, "Negative Indexing", says `lst[-1]` is the last element. The seed's compiled programs do that too.

A `u64` index of 2^63 or more is right for the same reason: `xs[i - 1]` with `i: u64 = 0` stops, measured for stores into
struct, `i64`, `u64`, `u8`, `f64` and `text` arrays and for reads of `text`, `f64` and `i32`. The text prints the index as -1.

## Repair

Belongs to the native bounds step, which sets one rule for both compilers: `xs[-1]` is the last element for a signed index,
everything else outside the array stops. The lowering must then tell signed from unsigned: a `u64` index must go on stopping.
`max_store.spl` in `test/fixtures/compiler/array_store_index_types` pins that no element changes.
