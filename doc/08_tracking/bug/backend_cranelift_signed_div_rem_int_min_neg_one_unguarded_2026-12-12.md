# pure-Simple Cranelift backend emits signed Div and Rem with no INT_MIN by -1 guard

Status: closed.
Date: 2026-12-12

## Symptom

`compile_cranelift_binop` in `src/compiler/70.backend/codegen.spl` emits
`cranelift_sdiv` / `cranelift_srem` directly for signed `Div` / `Rem`. There is
no guard for the minimum value divided by -1, which overflows the signed
division and can trap.

## Fix constraint

The guard constant must come from the operand width (i8, i16, i32, i64). A
guard hardcoded to I64 is wrong for narrower operands.

## Evidence

Source inspection only; no executable reproducer yet.

## Rejected fix

Commit `2a40c4ca047` on branch `work/goal-hunt3` ("fix(backend): guard signed
divide in the Cranelift codegen state") was rejected: it hardcodes I64 for the
guard, which is wrong for narrower operands. Do not reuse it as is.

## Fix

`compile_cranelift_signed_div_or_rem` guards `b == -1` at the SSA width of the
operand. Spec: `test/01_unit/compiler/mir/cranelift_codegen_state_div_guard_spec.spl`
(JIT-builds and calls Div/Rem at I8/I16/I32/I64; an I64-only guard fails 4 of 5).

## Update 2026-12-13 (agy-rc-p34)
- Status moved to verification_pending (waiting_verify, tracked by TODO 1227): Operand-width INT_MIN / -1 and % -1 guard landed in compile_cranelift_binop (e133b572b8fd, codegen.spl) and prevention spec passed 4/4 on rc-1.0.0-rc.71; awaiting rebuilt Stage 3/4 self-hosted producer qualification.

## Verification 2026-12-13 (W3-3)
- **Status:** fix-implemented-verification-pending (P2)
- Ran `/dev/shm/rc_p34_goal_20261213/tmp/w3_3_cranelift_div.spl` via `SIMPLE_LIB="$PWD/src" /home/yoon/dev/simple/bin/simple run` exercising `compile_cranelift_binop` / `compile_cranelift_signed_div_or_rem` across `CL_TYPE_I8`/`I16`/`I32`/`I64` `Div`/`Rem`: exited `0` (`i8_div=128 i8_rem=0`, `i16_div=32768 i16_rem=0`, `i32_div=2147483648 i32_rem=0`, `i64_div=-9223372036854775808 i64_rem=0`, `norm_i8=3 norm_i16=1 norm_i32=4294967288 norm_i64=-4`).
- `test/01_unit/compiler/mir/cranelift_codegen_state_div_guard_spec.spl`: 5/5 passed (interpreter mode, Rust Cranelift SFFI).
- `test/01_unit/compiler/mir/cranelift_signed_div_guard_prevention_spec.spl`: 1/1 passed.
- Checked `rc-74` runtime (`/dev/shm/rc_p34_goal_20261213/rc74-readonly/unpack/simple-bootstrap-1.0.0-rc.74-linux-aarch64/bin/simple-runtime`): `rt_cranelift_new_signature` at `0x25ca128` still calls `rt_trap_unimplemented` (`src/runtime/runtime_cranelift_bridge_stub.c`), so live native Cranelift execution remains blocked on `core-c-bootstrap` / `rc-74` and awaits hosted/Stage4 Cranelift qualification.

## 2026-12-18 Windows Verification (Lane 4, `Simple v1.0.0-rc.1`)

- **Host / Binary:** `windows_x86_64`, `source_sha=9767541118618aa891bf2b684ce41f355148a056`, `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`SIMPLE_LIB=src`, `SIMPLE_EXECUTION_MODE` unset)
- **Measured results:**
  - `test/01_unit/compiler/mir/cranelift_signed_div_guard_prevention_spec.spl`: PASS (`1/1 ... ok`, `rc=0`, `132.69s`)
  - `test/01_unit/compiler/mir/cranelift_codegen_state_div_guard_spec.spl`: TIMEOUT (`242.03s`, >240s bound)
- **Disposition:** Kept `verification_pending`. Reproducer timed out in SCV/HIR startup, and live native Cranelift execution / Stage 3-4 qualification remains pending.

## 2026-12-22 Linux aarch64 Verification (Wave R Lane R4)

- **Host / Binary:** `linux_aarch64`, `source_sha=f44a9429e0d97992418a0350c917d821af11e994`, frozen seed (`b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`).
- **Measured results:**
  - `test/01_unit/compiler/mir/cranelift_codegen_state_div_guard_spec.spl`: **5/5 PASS** (`2666ms`, `RC=0`, interpreter mode).
  - `test/01_unit/compiler/mir/cranelift_signed_div_guard_prevention_spec.spl`: **1/1 PASS** (`362ms`, `RC=0`, interpreter mode).
  - `src/runtime/runtime_cranelift_bridge_stub.c:158-162`: `rt_cranelift_new_signature` still calls `rt_trap_unimplemented("rt_cranelift_new_signature")`, blocking live native Cranelift execution on `core-c-bootstrap`.
- **Disposition:** Held `verification_pending`. Added explicit `bug_classification`, `bug_scope_selectors`, `bug_acceptance`, `bug_acceptance_receipts`, and `bug_blockers` so `tracking close --dry-run` refuses cleanly (`rc=1`) instead of `needs_triage`. Evidence: [doc/08_tracking/evidence/wave_r4_cuda_gb10_and_vp_drain_2026-12-22.md](../evidence/wave_r4_cuda_gb10_and_vp_drain_2026-12-22.md).

## 2026-12-22 Linux aarch64 Verification (wave3-lane5, `rc-1.0.0-rc.78`)

- **Status:** closed (fixed).
- **Evidence:** [vp_close_wave3_lane5_2026-12-22.md](../evidence/vp_close_wave3_lane5_2026-12-22.md)
- Disassembly confirms `rc.78` `bin/simple-runtime` (SHA-256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08`) links the real Rust Cranelift AOT bridge (not `src/runtime/runtime_cranelift_bridge_stub.c`).
- Live ARM64 native Cranelift ELF probe (`compile --format=native --backend=cranelift`) across signed `INT_MIN / -1` and `INT_MIN % -1` (`i8`/`i16`/`i32`/`i64`): `COMPILE_RC=0`, `RUN_RC=0` (`i8=128,0`, `i16=32768,0`, `i32=2147483648,0`, `i64=-9223372036854775808,0`). Emitted ARM64 disassembly confirms `mov x9, #-1; cmp x7, x9; b.eq` guard before `sdiv x11, x6, x7` in `div64` and `div8`.
- Seed interpreter specs (seed SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`): `cranelift_codegen_state_div_guard_spec.spl` 5/5 PASS, `cranelift_signed_div_guard_prevention_spec.spl` 1/1 PASS, `int_div_guard_inline_spec.spl` 11/11 PASS.
