# Seed: a `me` method writes a non-receiver struct argument back to the caller

- **Severity:** P2 (silent wrong value semantics)
- **Found:** 2026-12-15, review of `work/seed-toplevel-me-20261215`
- **Component:** Rust seed interpreter method-call write-back (`src/compiler_rust/compiler/src/interpreter_method/`)
- **Status:** open (pre-existing: identical on the release seed and the branch seed)

## Reproduction (under `use std.spec`)

```simple
struct PBox:
    n: i64

impl PBox:
    me absorb(other: PBox) -> i64:
        other.n = 99
        self.n = self.n + 1
        self.n

var a = PBox(n: 0)
var c = PBox(n: 0)
a.absorb(c)      # c.n is 99, expected 0 (`other` is a by-value, non-mut parameter)
```

The same happens for a trait-impl `me` method. Only the receiver may be written back.

## Related shape

A non-`me` (`fn`) method of a value struct that passes `self.inner` to a free `me`
function (`fn poke(v): r_push(self.inner, v)`) leaves the caller's `h.inner` mutated
(`h.inner.n == 3` on the branch seed; container fields already leaked on the release
seed). Under the fn-self ruling (`fn_self_mutation_migration_2026-12-14`) a plain `fn`
receiver is a value copy, so this should either be refused or not propagate.
