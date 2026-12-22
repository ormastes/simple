# Compiled code gives a wrong value for `len(x)`

**Status:** VERIFICATION PENDING (P1): fixed in source, not yet run on a self-hosted compiler built from the fix
**Date:** 2026-12-22

`test/fixtures/repro/free_len/main.spl` and `test/fixtures/repro/verify_sweep/hir_free_len_call.spl` call `len(x)` as a free function. There was no diagnostic at build time.

| lane | `len("abc")` | `len([1, 2, 3, 4])` |
|---|---|---|
| seed interpreter | 3 | 4 |
| seed JIT, before | nil | `<value:0x4>` |
| rc.78 native build | wrong (`FAIL free_len`) | not separated |
| rc.78 `run` | error: function 'len' not found | same |

## Cause

- **Seed:** `lower_call` had no rule for `len`. The call reached the runtime with an untyped result, and the raw count was read as a tagged value.
- **Self-hosted:** the name was accepted in HIR without a type. MIR has a redirect to the method form, but the rc.78 build still gave the wrong result; the exact step was not traced.

## Fix

Both compilers lower `len(x)` as `x.len()` in HIR, unless a function, import or local named `len` is in scope.

Specs: `test/01_unit/compiler/jit/free_len_call_spec.spl` (seed) and `test/01_unit/compiler/hir/free_math_builtin_lowering_spec.spl` (self-hosted lowering).

The self-hosted MIR redirect for `len` also took over calls to a program's own `len`. It now applies only when the name did not resolve.

## Still different, not fixed here

- A value with no `len` (`len(7)`, a struct) is an error in the seed interpreter, but the seed JIT prints `<value:0xffffffffffffffff>`.
- A user type with its own `len()`: the interpreter rejects `len(x)`, the JIT calls the method.
- `len(tuple)` is `unresolved method call` on the self-hosted compiler; the seed gives the count.
- An optional list: see `compiled_optional_len_wrong_value_2026-12-22`.

`hir_tui_builtin_len_resolution_2026_10_10` is closed for the TUI owners, which were changed to call `.len()`; it did not cover the free call itself.

## Which lengths, lanes and callers (2026-12-22, linux-aarch64, seed of 2026-12-20)

The seed's Cranelift and LLVM native binaries were wrong in the same way as its JIT. In the
JIT, an untyped `val n = len(xs)` was wrong for every length from 1 to 59, the longest tried.
Stored as `i64`, of the lengths 0 to 33 only these were wrong:

| Length | Result |
|---|---|
| 8, 16, 24, 32 | length / 8 (a 40-item list has length 5) |
| 3 | nil |
| 11 | 1 |
| 19 | 0 |

`[i64]`, `[text]`, `[f64]`, `[u8]`, a generic `[T]` and text were all hit. With a typed result,
small test data often passes. `in: len(xs) > 0` on a two-item list failed and stopped the program.

Free `len(..)` calls by text search, comments, strings and files with their own `len` left out:
none in `src/compiler`, `src/app` or `src/os`; 396 in 32 files of `src/lib`, of which 55 in four
TLS files import a declared `len` and were right; 63 in the seed's own std, where
`infra/parallel.spl` cut its chunks wrongly.

`test/02_integration/compiler/free_len_lanes_spec.spl` covers interpreter, JIT, Cranelift
and LLVM binaries, and lengths 0 to 299: 1/4 with the old seed, 4/4 with the fix.
