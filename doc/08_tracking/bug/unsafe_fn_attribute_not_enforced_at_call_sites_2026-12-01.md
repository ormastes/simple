# `@unsafe` on a function with a body is not enforced at its call sites (2026-12-01)

**Status:** open. **Severity:** safety-contract gap (no crash on its own).

## Symptom

A `pub fn` marked `@unsafe(reason: ..., capabilities: [...])` can be called
from safe code with no `unsafe(capabilities: [...]):` block, and nothing
rejects it.

Reproducer (`no_unsafe.spl`):

```simple
use std.nogc_sync_mut.io.descriptor_stat_v1.{descriptor_stat_word_v1}
fn main():
    print "{descriptor_stat_word_v1(0, 3)}"
```

`descriptor_stat_word_v1` is `@unsafe` (raw read from a caller-supplied
address) as of the fix that introduced this record.

| tool | result |
|---|---|
| seed interpreter `f43f68c218e` `run` | runs, prints `0` |
| `scripts/check/lint-cached.shs` with `bin/local/simple` | `PASS — 0 error(s)` |

## Impact

The attribute is a declaration, not a check: the codebase's `@unsafe pub fn`
pattern (`async_ref.spl`, `lockless_i64_core.spl`, `descriptor_stat_v1.spl`,
...) relies on reviewers, not tooling, to keep raw-pointer and raw-index APIs
out of safe callers. The "`any` and `nil` only inside unsafe" rules depend on
the same safe/unsafe boundary.

## Expected

A call to an `@unsafe` function outside an `unsafe(capabilities: ...)` scope
that grants at least the declared capabilities is a lint error (and, once the
self-hosted checker owns it, a compile error).

## Mitigation in place

`descriptor_stat_word_v1` bounds-checks its index (0..9) and rejects a null
buffer, so the read cannot leave the fixed 80-byte layout even when called
from safe code. `descriptor_stat_snapshot_into_v1` still writes 80 bytes to a
caller-supplied address and is protected only by the attribute.
