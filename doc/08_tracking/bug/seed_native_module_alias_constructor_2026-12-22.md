# Seed native: constructing a class through a module alias fails

Status: fix on work/boot-seed-s2-20261223, verification pending (see the shard)

Found 2026-12-22. P2, open.

```simple
use std.nogc_async_mut.game2d.time.det_guard as dg
fn main():
    val s = dg.TimeState(deterministic: false, in_callback: false, simulated_step_ns: 7, rng_state: 1)
    print "{s.deterministic}"
```

Interpreter and strict JIT work. `native-build --backend cranelift` stops with
"cross-module call ... resolved to data/type export"; `--backend llvm` builds a
binary that dies with SIGSEGV. The same program with
`use ...det_guard.{TimeState}` works on both.
