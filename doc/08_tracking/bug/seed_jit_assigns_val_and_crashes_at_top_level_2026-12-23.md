# Seed JIT: a second assignment to a val is accepted, and crashes for a top-level val

Status: open. Found on 2026-12-23 (linux_aarch64, seed `471f3e4839dc`).

| Program | interpreter | JIT |
|---|---|---|
| `val a = 1`, `a = 2` at top level | `cannot assign to const 'a'` | signal 11 (rc 139) |
| the same in `fn main` | `cannot assign to const 'a'` | runs, prints 2 |
| `val b = [1]`, `b = [2]` at top level | `cannot assign to const 'b'` | runs, prints 2 |

A function's write to a top-level `val` also crashes the JIT, and the
interpreter performs it.

Repair, written and not built. A module-level `val` is checked on the parsed
tree, beside the captured-write check, for both engines: later passes turn
module initializers into assignments of the same shape. A local `val` is checked
in HIR lowering. A `val` declared without a value may still be assigned. A
text census of 55,146 files found 28 sites, all in 8 files of
`src/compiler_rust/lib/std`; their 13 declarations are `var` now. Spec:
`test/01_unit/bugs/seed_jit_refuses_second_val_assignment_spec.spl` (3 of 4 fail
on the unrepaired seed).
