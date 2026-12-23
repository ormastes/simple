# A compiled compiler stores garbage in omitted struct fields that have a default

- **Status:** VERIFICATION PENDING (fixed in source at `switch_operators_calls.spl:8373-8376`; awaiting rebuilt Stage-2 run of `check-simple-core-runtime-smoke.shs`)
- **Severity:** P1 (silent wrong code)
- **Component:** `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`

## Symptom

`Lease(ticket: n)` with `token: i64 = 7`, `ratio: f64 = 2.5`, `label: text = "d"`
builds without an error and reads back 1, about 5e-324 and an empty text. In the
same function `return Err(..)` through `?` can return an unrelated value, so an
error arrives as `Ok`. In `std.nogc_sync_mut.io.process_ops` one of those
returns was invalid IR and stopped the build:

```
Instruction does not dominate all uses!
  %l13 = add i64 7, 0
  ret i64 %l13
```

## Cause

`lower_struct_construct_core` kept a lowered default in `def_v: LocalId?` and
passed it unwrapped where a `LocalId` is expected. In a compiled compiler that
value is a box once `lower_struct_array_initializer_v1` returns `Some(..)`, so
the first word of the box was read as the local id. The bad id was
`(24 << 32) + 7`; the stack-slot pass numbers new locals after the largest id,
so every later local got such an id, and returns decoded them wrongly.

8ea5aa8317e (PR #19888) made that function return `Some(..)` for ordinary
fields. Before it, the misuse had no effect. The interpreted compiler does not
show the bug, so a unit spec passes with and without the fix.

## Fix

Unwrap the default once, as the explicit-field path already does.

## Check

`scripts/check/check-simple-core-runtime-smoke.shs` builds and runs
`test/02_integration/compiler/hosted_simple_core_struct_defaults/main.spl` with
the compiled Stage 2.

## Evidence (2026-12-23, macOS arm64, LLVM backend, core-C runtime)

| compiler | `hosted_simple_core_struct_defaults` | `process_ops` module |
|---|---|---|
| 67a0e56aaf4 (before #19888) | exit 0 | builds |
| 531c7373feb (with #19888) | exit 3, wrong `token` | invalid IR |
| 99b482682fd + this fix | exit 0 | builds, no bad ids |

Search: only the `50.mir` changes of #19888 on top of 67a0e56aaf4 reproduce the
bad ids; the merge before it does not. The smoke script itself, with its
simple-core runtime, was not run here, and nothing was run on Linux, Windows or
BSD. The change has no platform-specific code.
