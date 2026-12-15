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

The plain-`fn` receiver hop is tracked separately in
`seed_plain_fn_receiver_hop_propagates_to_caller_2026-12-15`.
