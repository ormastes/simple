# Captured f64 in a lambda: `.to_int()` / `as i64` wrong on Cranelift JIT and native

**Status:** CLOSED (2026-12-22; verified on linux_x86_64, see the last section)
Found 2026-12-09 in the review of the LLVM float -> int fix
(`llvm_f64_to_int_returns_ieee_bits_2026-12-09.md`), lane
`work/llvm-f64-to-int-20261209`.

## Repro

```simple
fn main():
    val cap = -8.7
    val cl = \z: cap.to_int() + z
    print "capture {cl(1)}"
    val cl2 = \z: (cap as i64) + z
    print "capture_cast {cl2(1)}"
```

| lane (seed `--features llvm`, aarch64) | output |
|---|---|
| interpreter (`SIMPLE_EXECUTION_MODE=interpret`) | `capture -7`, `capture_cast -7` |
| Cranelift JIT (default `run` lane) | `capture -4602284754205251993` (twice) |
| Cranelift native + C bundle | `capture <value:0x37674359>`, `capture_cast <value:0x37677cd9>` |
| LLVM native + C bundle | `capture -7`, `capture_cast -7` |

-4602284754205251993 is the bit pattern of -8.7 plus 1: the JIT reads the
captured f64 as its raw bits and converts nothing. Cranelift native yields a
runtime value word that prints as `<value:...>`. The uncaptured forms (local,
param, field, element) are correct on every lane; see the native matrix
`test/fixtures/native/f64_to_int_matrix/`.

## Not yet diagnosed

Start with how the closure body types its captured slot: the capture load
probably reaches the numeric cast untyped (or typed as the boxed capture
word), so the Cranelift cast never takes the float path.

## Root cause and fix (2026-12-11, `kimi-win-rel100-sub1-716bd966`)

Reproduced on Windows x86-64 (`x86_64-pc-windows-gnu`):
`capture -4602284754205251993`, `capture_cast -4602284754205251993`.
`rt_closure_get_capture` returns the verbatim `I64` word seated by
`rt_closure_set_capture`, and `codegen/instr/body.rs` defines the outlined
`$lambda_capture_*` Cranelift `Variable` as `I64` (promoted `f64` bits, the
same transport as cross-block floats). Cranelift `compile_load`
(`codegen/instr/memory.rs`) ignored the MIR `Load.ty`, so the captured `f64`
reached `f64.to_int` and `Cast(F64 -> I64)` as a Cranelift `I64` value and was
passed through as raw IEEE-754 bits (`-8.7` bits + 1). `compile_load` now
recovers float-typed loads from `I64` variables (`bitcast` to `F64`, plus
`fdemote` for `F32`), the inverse of `body::coerce_to_i64_typed`. Regression
tests: `compiler/tests/captured_float_cast_jit.rs` and
`test/01_unit/compiler/95.interp/interpreter/float_backend_parity_spec.spl`.

## 2026-12-18 Windows Verification (Lane 4, `Simple v1.0.0-rc.1`)

- **Host / Binary:** `windows_x86_64`, `source_sha=9767541118618aa891bf2b684ce41f355148a056`, `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run --mode=jit` (`SIMPLE_LIB=src`, `SIMPLE_EXECUTION_MODE` unset)
- **Measured results:**
  - `test/01_unit/compiler/95.interp/interpreter/jit_captured_f64_lambda_to_int_spec.spl --mode=jit`: FAIL (`rc=1`, `134.04s`, `Interpret error: unresolved method call: to_int (receiver kind f64)`)
  - `test/01_unit/compiler/95.interp/interpreter/jit_captured_f64_lambda_cast_family_spec.spl --mode=jit`: FAIL (`rc=1`, `135.31s`, `Interpret error: unresolved method call: to_int (receiver kind f64)`)
- **Disposition:** Kept `verification_pending`. `simple.exe run --mode=jit` executed in the interpreter (not Cranelift JIT) and failed on `f64.to_int`; Cranelift JIT and Cranelift native remain unverified.

## 2026-12-22 Linux aarch64 Verification (Wave R1, `source_sha=50bc884df905bd30378e4cabef5ab31179ab9080`)

- **Host / Binary:** `linux_aarch64`, frozen Rust seed `<tip-seed>` (SHA-256 `b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`)
- **Strict Cranelift JIT** (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_JIT_STRICT_ALL=1 <tip-seed> run`):
  - `test/01_unit/compiler/95.interp/interpreter/jit_captured_f64_lambda_to_int_spec.spl`: **2/2 PASS** (`rc=0`, `executed on cranelift-jit: 2 passed, 0 failed, 0 skipped`)
  - `test/01_unit/compiler/95.interp/interpreter/jit_captured_f64_lambda_cast_family_spec.spl`: **7/7 PASS** (`rc=0`, `executed on cranelift-jit: 7 passed, 0 failed, 0 skipped`)
- **Runner `--mode=interpreter`** (auto-routes `# @jit_spec_entry` to `cranelift-jit`): **2/2 PASS**, **7/7 PASS** (`rc=0`)
- **True interpreter** (`SIMPLE_EXECUTION_MODE=interpreter SIMPLE_JIT_SPEC_ENTRY=0 <tip-seed> run`): **2/2 PASS**, **7/7 PASS** (`rc=0`)
- **Runner `--mode=jit` harness note:** Fails before spec body due to `dispatch_frozen_worker` JIT fallback in `src/app/test_runner_new/main.spl` (`test-db lane error: cannot start a test run without a run table`, `rc=1`).
- **Disposition:** Kept `verification_pending`. Cranelift JIT criterion verified; Cranelift native AOT (`native_cranelift` / `native_aot`) remains unverified on this wave.

## 2026-12-22 verification (linux_x86_64)

Closed. capture -7, capture_cast -7; jit_captured_f64_lambda_to_int_spec.spl 2/2 and jit_captured_f64_lambda_cast_family_spec.spl 7/7 PASS executed on cranelift-jit. Cranelift AOT (SIMPLE_NATIVE_BUILD_RUST=1 seed native-build --backend cranelift; object has the per-function .text.subsection layout the LLVM build of the same source lacks): capture -7, capture_cast -7.

Compiler source `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`; details in `doc/08_tracking/evidence/rel100_bug_verify_2026-12-22.md`.
