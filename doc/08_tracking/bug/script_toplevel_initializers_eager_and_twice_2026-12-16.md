# Script top-level initializers run eagerly at entry, and again in the synthetic main

- **Severity:** P2 (a valid script fails before `main` runs)
- **Found:** 2026-12-16, Fable review of PR #17796
- **Component:** compiler.backend / interpreter
  - interpreter lane: `InterpreterBackendImpl.init_hir_eval_context_and_consts_v1`
    (`src/compiler/70.backend/backend/interpreter.spl`, constant binding loop about lines 481-510)
  - JIT interpreter lane: `JitInterpreterBackend.process_module`
    (`src/compiler/70.backend/backend/jit_interpreter.spl:969`), which shares that entry
    context since PR #17796
- **Status:** fixed (`9771ee2d16af3c04d63adcf87b0a22d93cbcefb3`)
- **Related:** `jit_interpreter_script_main_global_split_2026-12-16`,
  `stage2_spec_closure_module_global_write_lost_2026-12-15`

## Problem 1: an initializer that depends on earlier top-level statements

The entry context evaluates every top-level `val`/`var` initializer before
`main`. In a script (no `fn main`) the top-level statements between two
bindings have not run yet, so an initializer that depends on them sees the
wrong state and the module fails at entry.

```simple
var xs: [i64] = []
xs.push(4)
val first = xs[0]
first
```

Expected `int:4`. Both lanes: `error:array index out of bounds`.

```simple
var d = 0
d = 2
val q = 10 / d
q
```

Expected `int:5`. Both lanes: `error:division by zero`.

Measured 2026-12-16 at PR #17796 head `85b8863046c`, seed-run (seed sha256
`d99f98ab558214aa`), through `InterpreterBackendImpl.interpret_hir_module` and
`JitInterpreterBackend.process_module` (interpret-only). Before PR #17796 the
JIT interpreter lane bound no constants and returned `int:4` / `int:5` for these
two programs (review measurement); the interpreter lane already failed.

## Problem 2: initializers are evaluated twice

A script's top-level initializers are evaluated once by the entry pass and once
more when the synthetic main replays the same bindings, so a side-effecting
initializer runs twice. A counter probe (`var n = 0`, `val t = tick()` where
`tick` increments `n`) still returns `int:11` on both lanes, because the replay
re-initialises `n`; an externally visible effect (output, file write) was not
probed. No spec pins once-only evaluation.

## Direction

For the entry module of a script, bind the names without evaluating the
initializers at entry (or evaluate only those the synthetic main does not
replay), so each initializer runs once, in source order.

## Resolution (2026-12-17)

Fixed in `src/compiler/70.backend/backend/interpreter.spl`
(`init_hir_eval_context_and_consts_for_entry_v1`, `interp_script_replayed_starts`,
`interp_entry_const_indexes`):

- When entering `main` and `main.span.line == 0` (the frontend's synthetic
  script `main`), top-level `val`/`var` bindings replayed by `main.body.stmts`
  (matched by name and `span.start`) are excluded from eager entry constant
  evaluation and from pre-binding `Value.Function` placeholders in `globals`, so
  they execute once in source order inside synthetic `main`.
- Explicit `fn main` modules (`span.line != 0`), non-`main` entry functions,
  non-replayed module constants, and imported provider modules continue to
  initialize their constants eagerly before `main`.
- Verified RED->GREEN on both `InterpreterBackendImpl` and
  `JitInterpreterBackend` (`interpret_only` and `default`) in
  `test/01_unit/compiler/backend/script_toplevel_initializer_order_spec.spl` (6/6
  PASS), plus existing regression specs
  `interpreter_script_module_global_spec.spl` (9/9 PASS),
  `jit_interpreter_script_module_global_spec.spl` (6/6 PASS), and
  `jit_interpreter_entry_context_spec.spl` (6/6 PASS).
