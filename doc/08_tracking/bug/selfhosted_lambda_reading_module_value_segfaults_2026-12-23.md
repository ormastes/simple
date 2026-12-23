# A self-hosted compiler crashes on a named lambda that reads a module-level value

Status: open, P1. Found 2026-12-23 (linux_aarch64).

## Reproducer

`SIMPLE_LIB=src <Stage 2> compile test/fixtures/repro/bugclose_c1/lambda_reads_module_val.spl --format=native --backend=cranelift -o out`

Expected: rc 0, and the program prints `h1 10 want 10`. Observed: SIGSEGV in the compiler.

```
val BASE = 9

fn main():
    val g = \y: y + BASE
    print "h1 {g(1)} want 10"
```

| Lambda | Stage 2 `12300caf...` and `c977f89e...` |
|---|---|
| named, reads a module `val` or `var`, alone or with a local | crash |
| named, reads only a local, or calls a function | right |
| passed as an argument, reads a module `val` | right (`12300caf...` only) |
| the reproducer with `run` | right (`12300caf...` only) |

LLVM was not tried. The crash is in MIR lowering, before the backend.

## Where

`bind_local` <- `lower_inline_lambda_body_with_locals` <- `try_inline_lambda_call`. The register that holds the local is nil (3).
A module-level value has no local, so `snapshot_lambda_capture` puts no entry in the snapshot. The caller binds
`snap[id]` only after `snap.has(id)`. So that test probably answers true for an absent id. This is inferred, not shown.
