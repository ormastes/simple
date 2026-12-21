# Seed `run` (JIT) floors f64 `%`; every `test` mode truncates (2026-11-30)

Status: CLOSED (P3) (2026-12-21: verified on rebuilt tip seed; previously wait-verify 2026-12-08 after `src/compiler_rust` fix). Found while reviewing PR #13036 (JS engine `%`).

## Symptom

On seed `f43f68c218e`, the same function gives different answers depending on
how it runs:

```
fn rem_of(a: f64, b: f64) -> f64:
    a % b
# rem_of(-17.0, 5.0)
```

Each `test` mode was measured with a two-sided spec, one `it` expecting
`-2.0` and one expecting `3.0`. Exactly one must pass, so a vacuous run cannot
look green.

| path | result |
|---|---|
| `simple run` (JIT) | `3.0` (floored) |
| `simple test` (interpreter) | `-2.0` (truncated) |
| `simple test --mode smf` | `-2.0` |
| `simple test --mode native` | `-2.0` |
| `simple test --mode native --native-backend cranelift\|llvm` | not runnable: `test daemon does not support pinned native execution` |

This made the web JS engine print `-17 % 5` as `3` (JS says `-2`) only under
`simple run`. The engine now spells out the truncated remainder itself
(`js_remainder`, `src/lib/nogc_sync_mut/js/engine/interpreter_types.spl`), so
it no longer depends on how a backend lowers f64 `%`.

Measured with the engine from before PR #13036 (`785f705113e`), under
`simple run`: `String(-17 % 5)` = `3`, `String(7 % -3)` = `-2`. With the
current engine under `simple run`: `-2` and `1`.

## Why no spec guards it

No spec-runnable path reproduces the floored result: the interpreter, smf and
native test modes all truncate. So
`test/01_unit/lib/nogc_sync_mut/js/engine/js_arith_sort_spec.spl` checks the JS
semantics, but it passes on the pre-#13036 engine too and is not proof of the
JIT fix. A spec that spawns `simple run` on a fixture would discriminate, but
it would have to pin the child binary and fail closed when the child is
demoted to the interpreter. That has not been built.

## Related

`doc/08_tracking/bug/seed_llvm_float_mod_unsupported_blocks_simple_core_archive_2026-11-22.md`,
"Open" item 1: the seed Cranelift backend lowers float `%` as floored
(`a - floor(a/b)*b`), while the interpreter, both `rt_any_mod` twins and LLVM
truncate. That record leaves the canonical sign rule to the owner. This record
adds the user-visible consequence and the per-mode measurements.

## Fix direction

Lower f64 `%` in the seed Cranelift/JIT path as truncated (`fmod`), matching
the interpreter and LLVM, once the owner settles the sign rule. Then add a
spec that runs the JIT tier and asserts `rem_of(-17.0, 5.0) == -2.0`.


## 2026-12-08 — ARM64 Linux P3 audit (a3-6)

- Live-reproduced on ARM64 Linux (`bin/local/simple run`): `rem_of(-17.0, 5.0)` prints `REM=3.0` (floored). `test/01_unit/lib/nogc_sync_mut/js/engine/js_arith_sort_spec.spl` timed out at 50s (`rc=124`) under `--mode=interpreter`. Seed JIT `f64 %` lowering remains unfixed; stays `open`.

## 2026-12-08 — FIX-P3-SEED-QUICK (`wait-verify`)

- Switched float `BinOp::Mod` lowering in `src/compiler_rust/compiler/src/codegen/instr/core.rs` from `floor(a/b)` to `trunc(a/b)` so the seed Cranelift/JIT backend computes `a - trunc(a/b)*b` (truncated remainder matching C `fmod`, LLVM `frem`, and the interpreter; pure-Simple `cranelift_codegen_adapter.spl` already calls `fmod`).
- Added `f64_mod_is_truncated_in_jit` in `src/compiler_rust/compiler/src/codegen/jit_tests.rs` checking `rem_of(-17.0, 5.0) == -2.0` and all operand-sign combinations.
- Verified: `cargo test -p simple-compiler --lib f64_mod_is_truncated_in_jit` (1 passed, 0 failed) and `codegen::jit::tests` (38 passed, 0 failed). Awaiting seed rebuild/redeploy of `bin/local/simple`.

## Update 2026-12-21 (Wave H2, `linux_aarch64`)

- Verified on `<tip-seed>` (SHA-256 `a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`) at `0c85b401ff89d60236981a5f0caab5b2d4fdec65`:
  - Direct strict Cranelift JIT (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`) and `interpret` probes agree: `r1=-2.0`, `r2=1.0`, `r3=-2.0`, `r4=2.0` (`RC=0`, no demotion).
  - Added CU-015 probe spec `test/01_unit/compiler/jit/jit_f64_remainder_trunc_spec.spl` -> `2 total, 2 passed, 0 failed` (`RC=0`).
  - `test/01_unit/lib/nogc_sync_mut/js/engine/js_arith_sort_spec.spl --mode=interpreter` -> `14 total, 14 passed, 0 failed` (`RC=0`).
- Status: CLOSED (P3). Evidence: `doc/08_tracking/evidence/wave_h2_p3_seed_jit_vp_2026-12-21.md`.
