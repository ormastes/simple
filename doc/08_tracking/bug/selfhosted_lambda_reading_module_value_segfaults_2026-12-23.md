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

| Lambda | Stage 2 `12300caf...` |
|---|---|
| named, reads a module `val` or `var`, alone or with a local | crash |
| named, reads only a local, or calls a function | right |
| passed as an argument, reads a module `val` | right |
| the reproducer with `run` | right |

LLVM was not tried. The crash is in MIR lowering, before the backend.

## Cause

`bind_local` <- `lower_inline_lambda_body_with_locals` <- `try_inline_lambda_call`
(`src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`).

A module-level value has no local, so the snapshot of captured values has no entry for it. The code asks
`snap.has(id)` before it binds. In the compiled Stage 2 that is a call to `PhysicalTldCoreBoundsReaderV1.has`
(`src/compiler/00.common/cache_contract/physical_tld_v1.spl:248`), an unrelated method. In gdb the map is empty and `rt_contains`
answers 0, but the called method's result counts as true. The lookup returns nil (3), and `bind_local` reads it.

The seed chose that method. `snap` comes from `if val snap = snap_opt`, where `snap_opt` is `Dict<i64, LocalId>?`. That
the seed loses the type there and picks a method by name is inferred from the emitted call. Lambdas whose captured
values are all locals work only because the wrong answer is then the right one.

Two other calls in the same Stage 2 go to that method: `colopt_optimize_concat_in_loop` and
`colopt_optimize_concat_all_blocks` in `src/compiler/60.mir_opt/mir_opt/collection_opt_patterns.spl`.
