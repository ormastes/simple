# Native CLI compile ignores `@layout(phase=...)` and `--layout-optimize` (2026-12-11)

**Status:** open. **Area:** compiler / native backend. **Host:** aarch64 Linux, Rust seed `bin/simple`.

## Observation

`bin/simple compile <src> --native --no-strip [--layout-optimize] -o <out>` on

```
@layout(phase="cold")
fn error_handler(code: i64): print "Error! {code}"
@layout(phase="startup")
fn init_system() -> i64: ...
fn main(): val rc = init_system(); if rc != 0: error_handler(rc)
```

produces byte-identical binaries (54824 bytes) with and without
`--layout-optimize`, and `nm -n` puts the cold `error_handler` (0x13f80)
**before** the startup `init_system` (0x14010) in both: plain source order,
no phase grouping, no 4 KiB page padding.

The in-process solver (`src/compiler/70.backend/backend/native/layout_solver.spl`,
unit-tested by `test/01_unit/compiler/backend/native_layout_spec.spl`) exists,
but its plan does not reach the linked binary on this path.

## Consequence

Placeholder scenarios that claimed phase ordering, layout-vs-baseline cold
start, scattered-vs-grouped page faults and padding size overhead were removed
from `test/02_integration/compiler/native_backend_e2e_spec.spl` and
`test/05_perf/native_layout_performance_spec.spl` (TODOs 71, 72, 162, 164, 166,
168): there is no difference to measure.

## Unblock

When the native CLI applies the layout plan, re-add an e2e scenario asserting
startup-phase symbols precede cold-phase symbols in `.text` (reachable cold
functions — unreferenced ones are dead-stripped) and a perf scenario comparing
`--layout-optimize` against the baseline.
