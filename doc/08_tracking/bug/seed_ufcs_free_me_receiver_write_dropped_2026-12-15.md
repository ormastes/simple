# Seed: UFCS call of a free `me` function drops the receiver write

- **Severity:** P3
- **Found:** 2026-12-15, review of `work/seed-toplevel-me-20261215`
- **Component:** Rust seed interpreter method dispatch (`src/compiler_rust/compiler/src/interpreter_method/`)
- **Status:** CLOSED (fixed; verified on deployed canonical seed `380c1296513` — `seed_me_writeback_followups_spec` 39/39, `jit_me_writeback_followups_spec` 39/39)

## Reproduction (under `use std.spec`)

```simple
struct PBox:
    n: i64

me free_bump(w: PBox, v: i64) -> i64:
    w.n = w.n + v
    w.n

var a = PBox(n: 0)
a.free_bump(4)   # a.n stays 0, expected 4
```

The direct call `free_bump(a, 4)` writes back (fixed with
`seed_toplevel_me_no_writeback_under_interpreter_2026-12-15`); the UFCS form resolves
through method dispatch, which does not apply `me` receiver write-back to a free function.

## Root cause

- Interpreter: the UFCS fallback `try_exec_ufcs_method`
  (`src/compiler_rust/compiler/src/interpreter_method/mod.rs:536` before the fix) ran the free
  function through `exec_function_with_values`, which has no write-back, and the place-aware
  caller `evaluate_method_call_with_self_update` returned `(result, None)` ("UFCS calls don't
  mutate self", `mod.rs:2533`), so the receiver's place was never updated.
- JIT: HIR lowering had no UFCS step. `recv.f(args)` with no method `f` on the receiver's type
  fell through to a dynamic `MethodCall` (`hir/lower/expr/mod.rs:2201`) that resolves `T.f` at
  run time and fails (`Function 'PBox.free_bump' not found`) for every free function, `me` or not.
  The whole JIT spec file died with `reason=unresolved-symbol`.

## Fix (work/seed-me-followups-20261215)

- `exec_ufcs_function_with_values` (`interpreter_call/core/function_exec.rs`) returns the callee's
  final parameter-0 value when that parameter writes back (`param_writes_back`: free `me` receiver
  or `mut` first parameter); `evaluate_method_call_with_self_update` publishes it as the updated
  receiver, so identifier, field and index receivers are written back like `f(recv, args)`.
  A plain `fn` first parameter still returns `None` (no write-back, same as its direct call).
- HIR `ufcs_local_free_fn_callee` (`hir/lower/expr/mod.rs`) lowers `recv.f(args)` as the direct
  call `f(recv, args)` when the receiver is a local or module-variable place of a user struct type
  that has no method, trait method or field `f` (a callable field `s.cb(v)` stays a field call) and
  `f`'s first parameter/arity accept the call. A local binding of the same name (`fn g(b: Bag, count: fn(Bag) -> i64): b.count()`)
  is hidden while the callee is lowered, so the JIT calls the module function like the interpreter
  (which resolves UFCS from the function table); the rewrite is refused if an argument reads that
  local. Review fix after Fable NO-GO at baa40c2969e (JIT gave 100, interpreter 2).
- A plain (non-write-back) receiver: `exec_ufcs_function_with_values` publishes the caller's value
  with the callee's container handles merged (value struct / enum) or the final reference container,
  exactly like the direct call's identifier write-back. `fn add(b: B, v): b.items.push(v)` called as
  `a.add(2)` now carries the push in the interpreter as `add(a, 2)` and the JIT already did. An imported struct's own method `m` still wins over a
  local free `fn m` (probed: 3 on both seeds).

Specs (same cases, engine differential): `test/01_unit/compiler/backend/seed_me_writeback_followups_spec.spl` (interpreter) and `test/01_unit/compiler/95.interp/interpreter/jit_me_writeback_followups_spec.spl` (`@jit_spec_entry`, cranelift JIT).
Red on the base seed (`831dc339f94`, sha256 `4dd1e9dbb9577fc5`): interpreter `a.fu_bump(4)` leaves
`a.n == 0` (interpreter file 16/29); JIT file `executed=0 reason=unresolved-symbol`. Green on the
fixed seed: both 29/29.

Limit: the JIT rewrite covers free functions declared in the same module (`local_free_fn_ufcs_sigs`,
which also needs a declared parameter type). UFCS to an imported free function still reaches the
runtime `T.f` lookup on the JIT, as before.
