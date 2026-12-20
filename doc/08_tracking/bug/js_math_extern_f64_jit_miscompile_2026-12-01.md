# JIT miscompiles arithmetic on an extern f64 call result (interim seed)

- **Date:** 2026-12-01
- **Seed:** interim Rust seed `f43f68c218e` (`~/.cache/simple-interim-seed/f43f68c218e/simple`), JIT active
- **Found by:** review of PR #13317 (item 12)

## Symptom

In `src/lib/nogc_sync_mut/js/engine/interpreter_native.spl`, arithmetic applied
directly to the result of an f64 math call returned the operand's raw bit
pattern as an integer:

| JS | got | expected |
|---|---|---|
| `Math.expm1(0)` (`math_exp(x) - 1.0`) | 4607182418800017400 (bits of 1.0) | 0 |
| `Math.atanh(1)` (`0.5 * math_log(...)`) | 4609434218613702700 | Infinity |
| `Math.cbrt(-8)` (`0.0 - math_cbrt(0.0 - x)`) | -4611686018427388000 | -2 |

The same module is correct when run in the seed interpreter, and calls whose
result is returned without arithmetic (`math_log(1.0 + x)`) are correct, so
the f64 result is treated as an i64 when it feeds a binary operator directly.

## Workaround (applied)

Bind the call result to a typed `val r: f64 = math_x(...)` first, then do the
arithmetic on `r`. Verified on the same seed: `0,Infinity,-2,3,1.718282,0.549306`
(node 22 identical).

## Fix needed

Compiler/JIT: the type of an extern (or cross-module) f64 call used as a binary
operand must be propagated as f64 in HIR/MIR lowering. Not yet checked on the
self-hosted binary.
