# Stored-array copy: early exit before overwrite shares buffer when the exit fires

- **Date:** 2026-12-17
- **Status:** OPEN (P2). 2026-12-23: the filed shape is right on the seed JIT; exits that depend on the new value or on a call still share the buffer, and Stage 2 Cranelift programs are wrong for every shape tried. See `doc/08_tracking/evidence/vpclean_l5_2026-12-23.md`.
- **PR:** #17960 (`work/rel100-copy-planner-fixfwd-20261216`)
- **Component:** `src/compiler_rust/compiler/src/mir/lower/stored_array_copy.rs` (`StoredArrayCopyPlanner::read_after`)

## Symptom

When a loop stores an array or value struct into a temporary and overwrites the source afterwards, with an early exit (`break`, `continue`, or `return`) that does not itself read the source sitting between the store and the overwrite:

```simple
var nx = pack(acc.items, j)
nx.items.push(j)
if c:
    break
acc = nx
```

When `c` triggers before `acc = nx`, `nx.items.push(j)` mutates the buffer that `acc.items` still holds after the loop:

- **Interpreter:** `3`
- **JIT (PR #17960 fix and base `49f747e0fc7`):** `4`

## Why it is kept open (perf trade-off)

Stopping `read_after`'s overwrite scan on any `stmt_may_exit` forces a per-iteration `rt_array_copy` even when `c` is false on every iteration, turning the loop quadratic:

| | base (`49f747e0fc7`) | PR #17960 pre-fix (`7daf9132179`) | PR #17960 fixed |
|---|---|---|---|
| 16k iterations | 0.05 s / 48 MB | 1.62 s / 2.0 GB | linear (matches base) |
| 32k / 64k | linear | killed at 8 GiB cap | linear (matches base) |

Per the perf gate rule, base linear cost on the non-exiting path takes precedence over this rare early-exit aliasing edge case, and the wrong answer (same as base `49f747e0fc7`) is tracked here.
