# Native: `remove` with an index out of range gives 0 instead of an error

**Status:** CLOSED (P1), fixed 2026-12-23 for native code and the self-hosted interpreter
**Date:** 2026-12-23

| `val x: i64 = a.remove(9)` on a short array | Result |
| --- | --- |
| interpreter | nil; the next use fails with `invalid operands for +` |
| native before `native_array_remove_returns_tagged_word_2026-12-23` | 3, the nil word |
| native after it | 0 |

An index of -1 gives the same. For text, `len()` of the result is -1. The array does not change. `xs[i]` with the same index is a
run-time error on every lane; `remove` should be one too.

## Repair

`remove(i)` gives a `T`, so an index that names no element stops the program with "array index out of bounds: index is 3 but length
is 3". A negative index is out of range too; it does not count from the end. Lowering emits the bounds check of `xs[i]` before
`rt_array_remove`. The runtime function keeps its answer (nil) for direct callers; its twin tests pin it. The self-hosted interpreter
gives the same text. `Table.delete_row(index)` in `src/lib/nogc_sync_mut/src/db.spl` checks the index itself and changes nothing when
no row has it, as before.

#19952 put the check of `remove` on release first; its form is kept. Without the check in `delete_row`, release stops there: at
3a60feda174 a native program with the method's source and two rows exits 1 on `delete_row(5)` with "array index out of bounds: index
is 5 but length is 2". With this change the same program runs on and keeps both rows. `remove` has one check, in lowering; the runtime
function does not stop.

`insert(i, v)` has the same rule: at the length it appends, a negative index or one behind the length stops with the same text. Native code
took a negative index for 0 and ignored one behind the length; the interpreter had the text "insert index out of bounds". Writes
`xs[i] = v` and reads in the self-hosted interpreter give the same text now.

`bounds_check_elim` took the size of an array literal for a proof after a call had made the array shorter: with
`var xs: [i64] = [7]`, a second `xs.remove(0)`, or `xs[0]` after `xs.pop()`, printed 0. The size is no proof any more for a local, or a
copy of it, that goes to a runtime call that can shorten the array.

No caller in `src` or `test` reads the nil. The Rust seed is `seed_interpreter_negative_index_write_and_remove_2026-12-23`.

Reproducer: `test/01_unit/compiler/mir/array_element_native_reads_spec.spl` ("stops at an index that names no element").
Prevention: `test/01_unit/compiler/backend/interpreter_array_remove_range_spec.spl` and
`test/01_unit/compiler/mir_opt/bounds_check_elim_spec.spl` ("takes the size of a literal for a proof only while no call can make the array shorter").
