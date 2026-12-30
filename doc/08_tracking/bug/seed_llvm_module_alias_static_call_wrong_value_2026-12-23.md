# Seed LLVM native: `alias.Type.static_fn()` returns a wrong value

Status: closed

Found 2026-12-23 while fixing `seed_native_module_alias_constructor_2026-12-22`. P2.

`lib/shapes.spl`:

```simple
class TimeState:
    deterministic: bool
    in_callback: bool
    simulated_step_ns: i64
    rng_state: i64

impl TimeState:
    static fn make(n: i64) -> TimeState:
        TimeState(deterministic: true, in_callback: false, simulated_step_ns: n, rng_state: 0)
```

Entry:

```simple
use lib.shapes as dg
fn main():
    val m = dg.TimeState.make(5)
    print "{m.simulated_step_ns}"
```

Seed `native-build` (Rust handler) on linux x86_64:

| backend | `use lib.shapes as dg` | `use lib.shapes.{TimeState}` |
|---|---|---|
| cranelift | 5 | 5 |
| llvm | 64483345 (differs per build) | 5 |

The value looks like a pointer read as the field. Not investigated further.

## Root cause (2026-12-23, boot-seed-s3)

Reproduced on a seed built at `fd07c02661d` (sha256 `4a6175db90e2…`):
cranelift prints 5, llvm prints 578457617.

The fault is in HIR lowering, not in the LLVM backend. In
`hir/lower/expr/mod.rs` the receiver shape `ns.Type` of a method call was
resolved as a type only for flatten namespaces
(`resolve_flatten_namespace_type`). For a module import alias it fell through
to `lower_expr(receiver)`, so `dg.TimeState` became a value (MIR:
`EnumUnit { enum_name: "dg", variant_name: "TimeState" }`) and the call became
`MethodCallStatic { receiver, func_name: …TimeState_dot_make, args: [5] }`.
The static function then took that receiver word as `n`. The selective import
lowers to a plain `Call(…make, [5])`. Why cranelift still printed 5 was not
checked.

Fix: when `ns.Type` names a class of the aliased module (the same lookup
`alias.Type(...)` uses, `qualified_import_constructor_type`), lower the call
with `lower_static_member_call_with_sugar`, as `Type.static_fn(...)` is. It
applies only when the type has that static member; anything else keeps the
old path. A bare `Type` that already names another class in the module is
refuses and the call keeps the old path (not fixed, not a new error).

Test: `pipeline::native_project::tests::native_module_alias_static_call_lowers_as_a_plain_call`
compares the MIR of the alias form with the selective import (no
`MethodCallStatic`, one plain one-argument call of `make`).
