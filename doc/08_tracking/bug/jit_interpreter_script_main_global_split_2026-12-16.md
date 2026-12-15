# JIT interpreter entry context lacks the synthetic-main module-global fix

- **Severity:** P3. The `simple run` path does not use it.
- **Found:** 2026-12-16, in review of `work/stage2-only-bugs-20261216`
- **Component:** `src/compiler/70.backend/backend/jit_interpreter.spl`
  (`JitInterpreterBackend.process_module`, about line 979)
- **Status:** open
- **Related:** `stage2_spec_closure_module_global_write_lost_2026-12-15`

## Problem

A file with no `fn main` gets a frontend-generated main. That main copies each
top-level `var`/`val` in as a local, while the same name is also a module
constant. The interpreter backend fixes this: `arm_script_main_v1` in
`interpreter.spl` makes the generated main write the module global, so the
program has one cell.

`JitInterpreterBackend.process_module` builds its own `EvalContext`
(`_build_eval_context`) and calls `main` through `_jit_dispatch_step`. It never
arms that check: `Environment.script_main_base` and `script_binding_starts` stay
unset. If that path binds module constants as globals, a script run through it
can still split a top-level variable into a main local and a global.

## Not yet verified

- Whether this path binds module constants as globals at all.
- Which drivers route a script here.

No repro has been written. Start from
`test/01_unit/compiler/backend/interpreter_script_module_global_spec.spl` and
drive the script through `JitInterpreterBackend` instead.
