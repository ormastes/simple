# seed_jit_call_through_non_callable_scalar_segfaults_2026-11-28

- Bug ID: `seed_jit_call_through_non_callable_scalar_segfaults_2026-11-28`
- Status: CLOSED
- Priority: P2
- Canonical record: [doc/08_tracking/bug/db/seed_jit_call_through_non_callable_scalar_segfaults_2026-11-28.sdn](db/seed_jit_call_through_non_callable_scalar_segfaults_2026-11-28.sdn)
- Source: [src/compiler_rust/compiler/src/mir/lower/lowering_expr_call.rs](../../../src/compiler_rust/compiler/src/mir/lower/lowering_expr_call.rs).

## Summary

Under the Rust seed strict JIT (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`), calling through a non-callable scalar or `text` local (`val n = 5; print(n(4))` or `val s = "x"; print(s(4))`) previously emitted an `IndirectCall` and segfaulted (`rc=139`). `non_callable_callee_reason` in `src/compiler_rust/compiler/src/mir/lower/lowering_expr_call.rs` rejects non-callable typed scalar/text/bool/float/tuple/collection/nil callees at MIR lowering with `rc=1` (`value is not callable`), while type-erased `any` callees hit the Cranelift/runtime backstop `rt_value_not_callable` (`rc=70`).

## Verification 2026-12-19 (`L2-rust-seed-verify`)

- **Status:** `CLOSED` (`fixed` on `release/1.0.0` HEAD `5e148303bae56e4b7d2a67a10274367f72cb6ee9`, host `linux_aarch64_thor`).
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --test non_callable_callee`: `47 passed; 0 failed` (`sha256:b85907504e90fed3bb6874d5b681c9f6b579421d334c90ef1f163fdde841deb8`).
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib mir::lower`: `1086 passed; 0 failed; 2 ignored` (`sha256:8e894cbbee3378e78640fd202cacbce8c2ad6f4b4cbc72f63c5b64a9bd80e58c`).
- `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test test/01_unit/compiler/non_callable_scalar_callee_repro_spec.spl --mode=interpreter`: `1/1 PASS` (`sha256:7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`).
- `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test test/01_unit/compiler/non_callable_scalar_callee_prevention_spec.spl --mode=interpreter`: `2/2 PASS`.
- `SIMPLE_LIB=src SIMPLE_BIN=/tmp/rel100-noboot-L2-target/debug/simple /home/yoon/dev/simple/bin/local/simple test test/01_unit/compiler/codegen/jit_not_callable_callee_refusal_spec.spl --mode=interpreter`: `7/7 PASS` (`sha256:6f266f64d0f08b2b7c702622484cc97f3737eff029c9a8fb28482e4a5a84b3e9`).
- Evidence report: [doc/08_tracking/evidence/rel100_noboot_2026-12-19_L2.md](../evidence/rel100_noboot_2026-12-19_L2.md).
