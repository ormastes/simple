# Free `me` function whose receiver is not named `self` loses its receiver writes

- **Severity:** P2 (silent lost write)
- **Found:** 2026-12-15, Fable review of `530aa98a9bb` (fix for
  `backend_interp_free_me_fn_self_not_copied_back_2026-12-14`)
- **Component:** `src/compiler/70.backend/backend/interpreter_calls.spl`,
  `src/compiler/50.mir/_MirLowering/function_lowering.spl`
- **Status:** open

## Reproduction

```simple
struct W:
    n: i64

me bump(w: W):
    w.n = w.n + 1

fn main():
    var w = W(n: 0)
    bump(w)
    print "{w.n}"    # expected 1
```

## Cause

Since the frontend fix a free `me` function is `HirFunction.is_mutable`, but receiver
copy-out still keys on the parameter **name**:

- `interpreter_calls.spl:157` `interp_copyout_struct_receiver` and `:201-213` accept only
  `self` / `me`;
- `function_lowering.spl:1158` `is_me_receiver` requires `param.name == "self" or "me"`.

A free `me f(x: T)` therefore neither publishes `x` back (interpreter) nor skips the
entry copy (native).

## Impact

22 functions in `src/lib` + `src/app`, e.g. `src/lib/nogc_sync_mut/file_system/watch.spl:27`
`me watch_update(watcher: FileWatcher)`, `src/lib/common/js/builtins/typed_array.spl:199/288/301`,
`src/lib/common/js/builtins/error.spl:45`; 1 in `src/compiler`.

## Ruling A (2026-12-15): position semantics, language-wide

Parameter 0 of a free (module-level), non-static `me` function is its receiver whatever
it is named. Every engine must write it back; no engine may key on the name `self`/`me`.

## Seed side (fixed in source, `work/seed-toplevel-me-20261215`)

- Interpreter: `param_writes_back` in
  `src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs` selects
  parameter 0 by position.
- JIT: `src/compiler_rust/compiler/src/hir/lower/module_lowering/function.rs` makes
  parameter 0 of a free `me` function mutable whatever its name.
  `mir/lower/object_borrow.rs` `param_field_uses` still names `self`/`me`; that check
  resolves bare receiver fields for methods, which a free function does not have, so it
  does not decide write-back.
- Specs: `test/01_unit/compiler/backend/seed_interpreter_free_me_receiver_writeback_spec.spl`,
  `test/01_unit/compiler/95.interp/interpreter/jit_free_me_receiver_writeback_spec.spl`
  (`me f(w: T)` under a JIT `main`: `w=0` -> `w=3`).

The self-hosted side (`interpreter_calls.spl`, `function_lowering.spl:1158`) still keys on
the name and remains open under this ruling.

## `@tag:in-development` on the direct spec (red transcript, 2026-12-15)

`test/01_unit/compiler/backend/interpreter_free_me_receiver_positional_direct_spec.spl` is red on
the binary that runs it today, the deployed seed (`bin/local/simple`, its Ruling A fix not yet
redeployed):

```
✗ writes back a receiver named w
    expected 0 to equal 3
✗ writes back through an indexed place once
    expected 0 to equal 5
SPEC FILE VERDICT: ...positional_direct_spec.spl outcome=ERROR declared>=3 executed=3 passed=1 failed=2
```

It goes green once the seed is redeployed; under a Stage 2 `SIMPLE_BIN` it tests the self-hosted engine.
Positional HIR spec `test/01_unit/compiler/backend/interpreter_free_me_receiver_positional_hir_spec.spl` covers the self-hosted interpreter path directly.


## Verification & Closure (2026-12-17, `carbon-bugclose-20261217`, `linux_aarch64`)

- **Status:** `closed` (`fixed` for self-hosted backend interpreter; MIR lowering half tracked separately in `doc/08_tracking/bug/db/native_lowering_free_me_receiver_not_named_self_2026-12-16.sdn`)
- **`SEED` (`7822808a`, `--mode=interpreter`):**
  - `test/01_unit/compiler/backend/interpreter_free_me_receiver_positional_hir_spec.spl`: `3/3 PASS`
  - `test/01_unit/compiler/backend/interpreter_free_me_receiver_copyback_hir_spec.spl`: `4/4 PASS`
  - `test/01_unit/compiler/50.mir/free_me_receiver_position_spec.spl`: `3/3 PASS`
  - `test/01_unit/compiler/backend/interpreter_free_me_receiver_positional_direct_spec.spl`: `1/4 passed, 3/4 failed` on stale Rust `SEED` (expected per `@tag:in-development` note above)
- **`STAGE2-8056804` (`519d0a72`) direct `run`:**
  - `test/01_unit/compiler/backend/interpreter_free_me_receiver_positional_direct_spec.spl`: `4/4 PASS` (`0 failures`, `rc=0`)
