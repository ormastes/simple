# Seed interpreter: appending to a module variable drops what a function wrote to it

Status: CLOSED on 2026-12-24, checked with a seed built from 2d6841e1801 (evidence/rel100_c21f_seed6_rows_2026-12-24.md). Found on 2026-12-23 (linux_aarch64, seed `471f3e4839dc`).

```simple
var name = "a"
fn f():
    name = name + "b"
f()
name = name + "c"
print "{name}"
```

| Lane | Result |
|---|---|
| seed, interpreter | `ac` |
| seed, JIT | `abc` |

An `i64` variable is right (111 for `1 + 10 + 100`). In an `it` block `+=` is
wrong for text and for arrays, and the plain assignment is right.

Cause: `try_string_append_in_place` and `try_array_append_in_place` take the
value from `env`. For a module variable `MODULE_GLOBALS` holds the current value,
which every ordinary read prefers (`expr/literals.rs`).

Repair, written and not built: `exec_assignment` and
`exec_augmented_assignment` call `refresh_module_global_root` before the fast
path. Spec: `test/01_unit/bugs/seed_interp_module_var_append_stale_spec.spl`
(2 of 4 fail on the unrepaired seed).
