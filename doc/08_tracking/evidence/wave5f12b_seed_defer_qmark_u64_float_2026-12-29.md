# Wave 5F-12b Evidence: Rust Seed Defer `?` Stack Overflow & JIT `u64` Beside Float

**Date:** 2026-12-29
**Base SHA:** `058f3dea76e1a0eb1013533ace953b5057efa040` (`origin/release/1.0.0`)
**Platform:** `linux_x86_64`
**Rebuilt Seed Artifact Digest (SHA-256):** `348c4bc65f6947ebcdfdf653f09d2efe3314cee0e48cc327b620cc66e66fbec1` (`src/compiler_rust/target/release/simple`)
**Bugs Closed:**
1. `seed_question_mark_in_defer_block_overflows_stack_2026-12-24` (P2)
2. `seed_jit_u64_beside_float_converts_signed_2026-12-26` (P2)

---

## Bug 1: `seed_question_mark_in_defer_block_overflows_stack_2026-12-24`

### Root Cause
1. **Rust seed MIR lowerer (`src/compiler_rust/compiler/src/mir/lower/lowering_core.rs`, `emit_deferred_blocks_from`):**
   `emit_deferred_blocks_from` cloned `defer_stack[depth..]` and lowered each deferred body in LIFO order while leaving `self.state.defer_stack` intact. When a deferred block contained `?` (lowered to conditional `HirStmt::Return`) or `return`, `HirStmt::Return` called `emit_deferred_blocks(contract)`, which re-lowered the currently-running defer in infinite recursion until the process aborted with `SIGABRT` (exit 134, stack overflow).
2. **Rust seed interpreter (`src/compiler_rust/compiler/src/interpreter/block_exec.rs`, `run_tail_injections`):**
   `run_tail_injections` executed `exec_block(&tail_block, ...)?;` so a `?` (`CompileError::TryError`) or `return` inside a later defer short-circuited the loop and skipped all earlier defers in `tail_blocks`, diverging from the pure-Simple oracle (`test/01_unit/compiler/mir/defer_question_mark_exit_spec.spl`, `in_defer`).

### Fix
1. In `lowering_core.rs:emit_deferred_blocks_from`:
   - Snapshot `orig_tail = defer_stack[depth..].to_vec()`.
   - Iterate `idx` from `orig_tail.len()` down to `1` (LIFO), truncating `self.state.defer_stack` to `depth + idx - 1` before lowering `orig_tail[idx - 1]` so `?` / `return` inside that defer emits only earlier defers `[0..depth+idx-1]` once and never re-enters itself.
   - If the defer body unconditionally diverges (checked via CFG reachability from the block where the defer started), stop iterating so earlier defers already emitted on the exit edge are not duplicated into unreachable blocks.
   - If the defer body registers nested defers, close them via `close_defer_scope(depth + idx - 1, contract)`.
   - Always restore `self.state.defer_stack` to `[0..depth] + orig_tail` (on both `Ok` and `Err` paths) and restore `self.last_expr_value` so conditional early exits preserve outer defers for fallthrough code.
2. In `block_exec.rs:run_tail_injections`:
   - Execute every block in `tail_blocks` (LIFO), recording `CompileError::TryError(_)`, `CompileError::ArmReturn(_)`, or `Ok(Control::Return(val))` as `pending_exit` (latest defer's exit wins) while still running all earlier defers once and immediately propagating hard runtime/type errors.

### Verification (RED -> GREEN)
- **Rust unit tests (`cargo test -p simple-compiler --lib -- defer_scope_tests defer_exit_tests`):**
  - 9 MIR defer scope tests + 1 interpreter defer exit test: `10 passed; 0 failed`.
- **Old seed (RED):**
  - JIT `seed_defer_question_mark_repro_spec.spl`: `thread 'main' has overflowed its stack`, SIGABRT (`RC=134`).
  - JIT `seed_defer_question_mark_prevention_spec.spl`: `thread 'main' has overflowed its stack`, SIGABRT (`RC=134`).
  - Interpreter `seed_defer_question_mark_prevention_spec.spl`: 3 of 4 failed (`expected bg to equal bga`, `expected gbg to equal gbga`, `expected bgn to equal bgna`, `RC=1`).
- **Rebuilt seed (GREEN):**
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_defer_question_mark_repro_spec.spl`: `2 passed, 0 failed` (`RC=0`).
  - Interpreter `seed_defer_question_mark_repro_spec.spl`: `2 passed, 0 failed` (`RC=0`).
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_defer_question_mark_prevention_spec.spl`: `4 passed, 0 failed` (`RC=0`).
  - Interpreter `seed_defer_question_mark_prevention_spec.spl`: `4 passed, 0 failed` (`RC=0`).
  - Live probe (`probe_defer.spl`): JIT and Interpreter both print `r0 ok=true log=bgca` and `r1 ok=false log=bga` (`RC=0`).

### Specs
- Reproducer: `test/01_unit/compiler/mir/seed_defer_question_mark_repro_spec.spl`
- Prevention: `test/01_unit/compiler/mir/seed_defer_question_mark_prevention_spec.spl`

---

## Bug 2: `seed_jit_u64_beside_float_converts_signed_2026-12-26`

### Root Cause
In `src/compiler_rust/compiler/src/codegen/instr/core.rs`, `coerce_binop_operands` unconditionally widened integer operands with `ensure_i64` (`uextend`) and converted them to floating-point with `fcvt_from_sint`, ignoring VReg signedness. For `u: u64 = 16000000000000000000` (> 2^63), `fcvt_from_sint` interpreted the bit pattern as negative (`-2446744073709551616.0`), causing `1.0 + u` and `1.0 / u` (and all other mixed float/u64 binary ops) to produce negative results under Cranelift JIT. Related `fcvt_from_sint` sites in `BinOp::Pow`, `calls.rs`, `methods.rs`, `closures_structs.rs`, and `body.rs` shared the same signed-only conversion pattern.

### Fix
1. Added `pub(crate) fn int_to_float(builder, val, target_float, signed: Option<bool>)` in `src/compiler_rust/compiler/src/codegen/instr/core.rs` that widens via `ensure_i64_typed(builder, val, signed)` (`sextend` for signed narrow ints, `uextend` for unsigned/unknown) and emits `fcvt_from_uint` when `signed == Some(false)` else `fcvt_from_sint`.
2. Extended `coerce_binop_operands` to accept `(lhs_signed, rhs_signed)` and use `int_to_float`, updated its caller in `compile_binop` to pass `(lhs_signed, rhs_signed)`, and updated `BinOp::Pow` to use `int_to_float`.
3. Updated `calls.rs`, `methods.rs`, `closures_structs.rs`, and `body.rs` int-to-float conversion paths where VReg signedness is known to dispatch through `int_to_float`.
4. Seed interpreter was untouched (already conformed to the 2026-12-26 unsigned rule).

### Verification (RED -> GREEN)
- **Rust unit tests (`cargo test -p simple-compiler --lib -- ordering_dispatch_tests`):**
  - 4 tests verifying `fcvt_from_uint` emission for `u64` beside `f64`/`f32`, `sextend` + `fcvt_from_sint` for narrow signed `i32` beside `f64`, and `int_to_float` dispatch: `4 passed; 0 failed`.
- **Old seed (RED):**
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_jit_u64_float_arith_repro_spec.spl`: `0 passed, 1 failed` (`Expected false to equal true`, `RC=1`).
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_jit_u64_float_arith_prevention_spec.spl`: `2 passed, 1 failed` (all 10 mixed u64/float assertions failed, `RC=1`).
  - Live probe (`probe_u64.spl`): JIT printed `false` for all 6 ops (`1.0+u`, `1.0/u`, `u+1.0`, `u-1.0`, `u*1.0`, `u/1.0`); interpreter printed `true` for all 6.
- **Rebuilt seed (GREEN):**
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_jit_u64_float_arith_repro_spec.spl`: `1 passed, 0 failed` (`RC=0`).
  - Interpreter `seed_jit_u64_float_arith_repro_spec.spl`: `1 passed, 0 failed` (`RC=0`).
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_jit_u64_float_arith_prevention_spec.spl`: `3 passed, 0 failed` (`RC=0`).
  - Interpreter `seed_jit_u64_float_arith_prevention_spec.spl`: `3 passed, 0 failed` (`RC=0`).
  - Live probe (`probe_u64.spl`): JIT and Interpreter both printed `true` for all 6 ops (`RC=0`).

### Specs
- Reproducer: `test/01_unit/compiler/mir/seed_jit_u64_float_arith_repro_spec.spl`
- Prevention: `test/01_unit/compiler/mir/seed_jit_u64_float_arith_prevention_spec.spl`
