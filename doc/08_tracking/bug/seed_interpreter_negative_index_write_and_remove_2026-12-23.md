# Seed interpreter: a negative index in a write or in `remove`

**Status:** CLOSED on 2026-12-24, checked with a seed built from 2d6841e1801 (evidence/rel100_c21f_seed6_rows_2026-12-24.md).
**Date:** 2026-12-23

Measured with seed 471f3e4839dc in interpreter mode. The seed's JIT, rc.78 and native code are right for the write.

| Program | Seed interpreter | Wanted |
| --- | --- | --- |
| `xs[-1] = 9` on `[1, 2, 3]` | the process grows to 39 GB and is killed | `[1, 2, 9]`, as `xs[-1]` reads the last element |
| `xs.remove(-1)`, `-3` or `-5` on `[1, 2, 3, 4]` | removes the first element | stops with "array index out of bounds" |
| `xs.remove(9)` | nil, nothing removed | stops with "array index out of bounds" |

The write casts the index with `as usize` (`interpreter/node_exec.rs`, about 20 places), and `assign_index` pads the array up to it.
`remove` reads its index with `eval_arg_usize`, which turns a negative number into 0 (`interpreter_method/collections.rs`, "remove").

Run the first program only under a memory limit.
