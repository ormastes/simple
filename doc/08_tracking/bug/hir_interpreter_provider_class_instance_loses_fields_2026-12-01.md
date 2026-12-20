# HIR interpreter: a class instance returned from a provider module loses its fields

- **Date:** 2026-12-01
- **Status:** OPEN
- **Area:** HIR interpreter, cross-module class instances
  (`src/compiler/70.backend/backend/interpreter_places.spl` `try_construct_struct`,
  `interpreter_calls.spl` `module_context`)
- **Evidence:** the Rust seed interpreter hosting the pure-Simple HIR interpreter
  (diagnostic only; seed sha256 `eece4cb598572b8f…`). Not checked on a native
  P4 binary.

## Symptom

```
error: no such field: handle
```

The provider module `pd` declares `class Box: handle: i64` and
`pub fn box_new(v) -> Box: Box(handle: v)`. The entry module does
`val b = box_new(4); b.handle`.

| Case | Result |
|---|---|
| class declared in the entry module, built and read there | `int:4` |
| provider builds and reads the instance in one function | `int:4` |
| provider returns the instance and the entry module reads it | `no such field: handle` |
| provider returns the instance and a provider function reads it | `no such field: handle` |

As a result, `use std.nogc_sync_mut.concurrent.mutex.{Mutex, mutex_new, mutex_with_lock}`
fails with `no such field: _handle` when interpreted. The same code run as a
single module works. See
`test/01_unit/compiler/backend/interpreter_option_methods_tls_spec.spl`.

## Suspected mechanism (source reading, not confirmed)

A provider function runs in `module_context(owner, ctx)`, which builds a new
`EvalContext` with `env: ctx.env`. `Environment` is a struct and holds
`store: ObjectStore`. If that copy has value semantics, then
`ctx.env.store.alloc(...)` inside the provider grows only the copy's
`records`. The returned `Value.Object` handle then points into a store that the
caller never sees.

Related: `hir_interpreter_extern_rt_atomic_int_new_unbound_le_on_nil_2026-12-01.md`.
