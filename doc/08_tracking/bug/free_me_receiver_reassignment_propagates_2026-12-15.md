# Free `me` receiver: whole-receiver reassignment reaches the caller

- **Severity:** P3 (semantics decision)
- **Found:** 2026-12-15, review of `work/seed-toplevel-me-20261215`
- **Component:** Rust seed interpreter `write_back_mutable_arguments`
  (`src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs`)
- **Status:** open

## Reproduction (under `use std.spec`)

```simple
struct PBox:
    n: i64
    items: [i64]

me free_reassign(w: PBox):
    w = PBox(n: 77, items: [1])

var a = PBox(n: 0, items: [])
free_reassign(a)   # a.n is 77 on the branch seed, 0 on the release seed
```

Since the receiver now writes back like a `mut` parameter, rebinding the whole receiver
inside the body replaces the caller's value. Whether a `me` receiver may be rebound (and
whether that must propagate, as for `mut`, or be rejected) needs a ruling; the engines
must then agree.
