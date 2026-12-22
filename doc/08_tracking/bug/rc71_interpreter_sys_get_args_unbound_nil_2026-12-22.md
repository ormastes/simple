# rc.71 interpreter: cli_get_args returns nil because sys_get_args is unbound

- Status: fix-implemented-verification-pending (source on release/1.0.0 carries the change; no binary built from it was run for this record)
- Severity: P2
- Observed: 2026-12-22 on rc.71 `simple.exe run`, Windows x86_64 (sha256 3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f, tag commit 8d226d6a95bd; the binary itself looks older)
- Separate from `interpreter_index_store_leaves_unknown_value_rc71_2026-12-13`: the failing program below has no index store.

## Symptom

```
use std.nogc_sync_mut.sffi.cli_args.{cli_get_args}
fn main():
    val a = cli_get_args()
    print "raw {a}"
    print "len {a.len()}"
```

prints `raw nil`, then stops with `unresolved method call: len (receiver kind nil)`.

## Cause

`cli_get_args` calls the extern `sys_get_args`. The rc.71 interpreter's extern
table (`interpreter_run_abi.spl`) has no arm for it, and an unbound extern
silently returned nil at that version. `rt_get_args` is bound there only for
three declaring modules (line 112).

## State on release/1.0.0

`interpreter_run_abi.spl:4010` binds `sys_get_args` for every declaring module.
Existing cover: `native_interpreter_gaps_spec.spl`, "binds sys_get_args to the
program arguments". Not run here.
