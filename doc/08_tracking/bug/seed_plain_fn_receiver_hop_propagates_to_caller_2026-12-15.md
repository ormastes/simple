# Seed interpreter: a plain `fn` method's receiver write escapes through a `me`/`mut` callee

- **Severity:** P2 (silent wrong value semantics; interpreter and JIT disagree)
- **Found:** 2026-12-15, Fable review of `work/seed-toplevel-me-20261215`
- **Component:** Rust seed interpreter call write-back
  (`src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs`,
  method-call self write-back in `src/compiler_rust/compiler/src/interpreter_method/`)
- **Status:** open
- **Related:** `immutable_receiver_field_passed_to_me_param_no_diagnostic_2026-12-15`
  (filed on `work/free-me-copyback-20261215`)

## Reproduction (under `use std.spec`, seed interpreter)

A plain `fn` method of a value struct hands its receiver, or a field of it, to a callee
that writes back; the write reaches the caller's value.

```simple
struct RBox:
    n: i64
    items: [i64]

struct RHolder:
    inner: RBox

me r_push(w: RBox, v: i64):
    w.items.push(v)
    w.n = w.n + v

impl RHolder:
    fn poke(v: i64) -> i64:
        r_push(self.inner, v)    # plain fn: self is a value copy
        self.inner.items.len()

var h = RHolder(inner: RBox(n: 0, items: []))
h.poke(3)                        # h.inner.n is 3 on the branch seed; expected 0
```

| shape inside a plain `fn` method | release seed interpreter | branch seed interpreter | seed JIT (both) |
|---|---|---|---|
| `self.inner.me_method(3)` | 3 | 3 | 0 |
| `free_me(self.inner, 3)` | 0 | 3 | 0 |
| `free_me(self, 3)` | 0 | 3 | 0 |
| `mut_fn(self.inner, 3)` | 0 | 3 | 0 |

The first shape predates the branch; the other three were widened by the free-`me`
receiver write-back fix (`seed_toplevel_me_no_writeback_under_interpreter_2026-12-15`),
which writes the receiver back into the plain method's local `self`, and the method call
then publishes that local `self` to the caller.

## Target semantics

The JIT's: a plain `fn` receiver is a value copy, so nothing done to it, or to a field
of it, reaches the caller. Ideally the frontend diagnoses passing an immutable receiver
(or its field) to a `me`/`mut` parameter (see the related bug).
