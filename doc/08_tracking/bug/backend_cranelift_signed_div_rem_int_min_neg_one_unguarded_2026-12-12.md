# pure-Simple Cranelift backend emits signed Div and Rem with no INT_MIN by -1 guard

Status: VERIFICATION_PENDING (P2)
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
- Status moved to erification_pending (waiting_verify, tracked by TODO 1227): Operand-width INT_MIN / -1 and % -1 guard landed in compile_cranelift_binop (e133b572b8fd, codegen.spl) and prevention spec passed 4/4 on rc-1.0.0-rc.71; awaiting rebuilt Stage 3/4 self-hosted producer qualification.
