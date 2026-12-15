# Seed: UFCS call of a free `me` function drops the receiver write

- **Severity:** P3
- **Found:** 2026-12-15, review of `work/seed-toplevel-me-20261215`
- **Component:** Rust seed interpreter method dispatch (`src/compiler_rust/compiler/src/interpreter_method/`)
- **Status:** open

## Reproduction (under `use std.spec`)

```simple
struct PBox:
    n: i64

me free_bump(w: PBox, v: i64) -> i64:
    w.n = w.n + v
    w.n

var a = PBox(n: 0)
a.free_bump(4)   # a.n stays 0, expected 4
```

The direct call `free_bump(a, 4)` writes back (fixed with
`seed_toplevel_me_no_writeback_under_interpreter_2026-12-15`); the UFCS form resolves
through method dispatch, which does not apply `me` receiver write-back to a free function.
