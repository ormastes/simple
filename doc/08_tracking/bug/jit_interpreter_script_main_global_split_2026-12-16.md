# JIT interpreter entry context lacks the synthetic-main module-global fix

- **Severity:** P3. The `simple run` path does not use it.
- **Found:** 2026-12-16, in review of `work/stage2-only-bugs-20261216`
- **Component:** `src/compiler/70.backend/backend/jit_interpreter.spl`
  (`JitInterpreterBackend.process_module`, line 948)
- **Status:** verification_pending (interpreted entry fixed; compiled-callee lane unverified)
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

## 2026-12-16 fix (interpreted entry)

The path bound no module constant at all: `_build_eval_context` defined only
functions as globals, so even a user `fn main` reading a module `val` failed.
`process_module` now uses the interpreter's entry context
(`init_hir_eval_context_and_consts_v1`) and calls `arm_script_main_v1`.

- Reproducer: `test/01_unit/compiler/backend/jit_interpreter_script_module_global_spec.spl`
  (seed-run: 1/6 before, 6/6 after; 2/6 with constants bound but the arm call removed).
- Prevention: `test/01_unit/compiler/backend/jit_interpreter_entry_context_spec.spl`
  (0/6 before, 6/6 after).

Still unverified: a Cranelift-compiled callee that reads or writes a module
global. The compile step does not run under seed-run
(`unknown static method new_for_target on class MirLowering`), so this needs a
native binary that links the JIT backend.

## 2026-12-22 lane-vp-3 (`verification_pending`, `linux_aarch64`)

- Re-verified at `205bda09dc5ef79bfad6f29845e0e35584c1748b` on `bin/local/simple` (`380c1296513a66266a61d2ea6f57e28aea4a4a12`, SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`):
  - `test/01_unit/compiler/backend/jit_interpreter_script_module_global_spec.spl`: 6/6 PASS (`--mode=interpreter`).
  - `test/01_unit/compiler/backend/jit_interpreter_entry_context_spec.spl`: 6/6 PASS (`--mode=interpreter`).
- Kept `verification_pending` honestly: executing a Cranelift-compiled callee reading/writing a module global and compiling `jit_interpreter.spl` itself requires a full self-hosted Stage-2/3/4 native binary linking the self-hosted Cranelift JIT backend (`doc/08_tracking/evidence/lane_vp3_jit_interp_runtime_closures_2026-12-22.md`).
