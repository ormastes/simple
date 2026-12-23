# Seed LLVM native: `alias.Type.static_fn()` returns a wrong value

Status: open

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
