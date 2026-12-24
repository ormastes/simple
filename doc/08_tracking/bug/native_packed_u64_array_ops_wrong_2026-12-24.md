# Native: filter/any/all/fold, `op=`, `+` with a literal and a `mut` element of a `[u64]` give wrong values

**Status:** verification pending (needs a rebuilt Phase 3 binary)
**Severity:** P1, silent wrong values, regression against rc.78
**Found:** 2026-12-24, second look at the packed `[u64]` change

## What happened

`081d2e5fffa` made a `[u64]` literal packed (raw 64-bit words instead of tagged
slots) and `c10edd3ef5f` moved the first readers to the raw accessors. These
places still read or wrote the slot as a tagged word:

| Form | Before the repair |
|---|---|
| `xs.filter / any / all / fold(callback)` | the callback got the word shifted by three bits |
| `xs[i] += v` and the other `op=` | read shifted, so a wrong sum was stored |
| `raise(xs[0])` with `x: mut u64` | 840 instead of 105 |
| `val [a, b] = pair` | shifted values |
| `xs + [1u64]`, `[1u64] + xs` | the tagged literal was joined to raw words |

A callback parameter of type `u64` also arrived as a signed word, so
`x > 7u64` was false for 2^64-1.

## Repair

- The places above use `rt_typed_words_u64_at / _set / _push`. These look at the
  form of the list, so a tagged list is still read correctly. They need no box.
- `[]` and `[..]` in a declared `[u64]` place are packed at compile time:
  binding, record field, enum payload, argument, `return`, last expression of a
  function, reassignment (`acc = []`), field assignment, and an operand of `+`
  beside a `[u64]`.
- `filter` on a `[u64]` gives a packed list.

- A number without a suffix (`xs[0] = 6`) is stored as the raw word. It was
  stored tagged, and 6 was read back as 48. This was wrong before for a list
  bound to a packed literal; the change above made more lists packed.
- `a + b` of two `[u64]` is a copy of `a` with the elements of `b` appended
  (`rt_array_copy`, `rt_array_extend_i64`). The result has the form of `a`, and
  packed and tagged lists can be mixed. `rt_array_concat` gave an empty list for
  a mixed pair.
- `map` on a slice, and an untyped callback parameter on any `[u64]` (slice,
  filter or map result, dict value), use the element type of the list. See
  `native_u64_list_map_after_slice_or_filter_zero_2026-12-24`.

## Still tagged (read, stored and joined correctly)

A literal in an arm of an `if` or `match` expression, a dict value, and an inner
list of a `[[u64]]`. Comparison and interpolation of such a list are still wrong
from 2^63 up: `native_tagged_u64_list_equality_and_print_2026-12-24`.

The mixed append is right in the C runtime (`runtime_native.c`), which native
programs link. The Rust and Simple runtimes copy the words without conversion
until the repair of `rt_array_extend_i64` (lane L16) is in.

`find`, `min`, `max`, `reduce`, `enumerate` and comprehensions over a `[u64]` are
refused at compile time with a message, as on rc.78. `val h: [u64] = ["a"]` is
accepted without a message; the record field form is refused.

## Test

`test/01_unit/compiler/mir/packed_u64_array_ops_native_spec.spl` (native programs
in `test/fixtures/compiler/packed_u64_array_ops/`).
