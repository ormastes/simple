# interpreter_bare_module_const_assign_resolves_foreign_const_2026-11-30

**Status:** Open (P3) · **Filed:** 2026-11-30 by lane p3-x5 · **Binary:**
`C:/dev/keep/seeds/simple-local-20261127l.exe` (Rust seed, interpreter lane)

## Symptom

`src/lib/common/compress/typed/zstd_typed.spl` declared its module constants in
the bare form `ZSTD_BLOCK_RAW  = 0`, with no `val`. The module did not import
any such name. Even so, once a spec had also loaded `std.common.compress.zstd`,
which transitively loads `nogc_sync_mut/compression/zstd/frame.spl` with
`val ZSTD_BLOCK_RAW = 0`, loading `zstd_typed` failed:

```
error: semantic: <spec>:28:17: cannot assign to const 'ZSTD_BLOCK_RAW'
```

The reported location is the line and column in `zstd_typed.spl`, but the error
is attributed to the spec path. The mechanism is **inferred, not isolated**: the
bare top-level form appears to resolve against a const from an unrelated module,
through the flat module-global namespace. It should have declared a
module-local binding.

The exact trigger no longer exists at tip. Commit `80ddfc6707b` removed the
`nogc_sync_mut` decoder import from `zstd.spl` and switched `zstd_typed.spl` to
`val`. To reproduce, restore the bare form in one module and import a
same-named `val` from another module that is loaded first.

## Workaround in tree

`zstd_typed.spl` now uses `val NAME = value`. The bare form is still accepted
elsewhere, so any module using it can collide the same way.

## Fix direction

At module top level, a bare `NAME = value` should either declare a module-local
binding or be rejected outright. It must never resolve to another module's
const. The diagnostic should also name the defining file, not the importing
spec.
