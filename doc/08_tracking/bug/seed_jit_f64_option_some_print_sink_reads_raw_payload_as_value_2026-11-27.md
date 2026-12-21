# seed_jit_f64_option_some_print_sink_reads_raw_payload_as_value_2026-11-27

- Bug ID: `seed_jit_f64_option_some_print_sink_reads_raw_payload_as_value_2026-11-27`
- Status: CLOSED (P3)
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/seed_jit_f64_option_some_print_sink_reads_raw_payload_as_value_2026-11-27.sdn](db/seed_jit_f64_option_some_print_sink_reads_raw_payload_as_value_2026-11-27.sdn) (exact ID `seed_jit_f64_option_some_print_sink_reads_raw_payload_as_value_2026-11-27`).
- Source: [src/compiler_rust/compiler/src/mir/lower/lowering_expr_builtin.rs](../../../src/compiler_rust/compiler/src/mir/lower/lowering_expr_builtin.rs); historical source line `0`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V2)

- **Status:** `wait-verify` — fixed `EXPECT_INTERP_HOLES` assertion typo and removed `@tag:in-development` in `test/01_unit/language/f64_option_some_print_sink_spec.spl` -> 3/3 PASS against `bin/local/simple` (JIT verified); awaits Core-C native and `cargo test` verification (only 1 dedicated `_spec.spl`).

## Verification 2026-12-19 (`L2-rust-seed-verify`)

- **Status:** `CLOSED` (`fixed` on `release/1.0.0` HEAD `5e148303bae56e4b7d2a67a10274367f72cb6ee9`, host `linux_aarch64_thor`).
- Verified `rt_opt_f64_value_to_string` routing in `src/compiler_rust/compiler/src/mir/lower/lowering_expr_builtin.rs:719,969` and Core-C mirror in `src/runtime/runtime_native.c:8883`.
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --test f64_option_print_sink`: `2 passed; 0 failed` (`sha256:cad60092cea9c7f10d3d717e5bddf85ee4b8608dcc3693eaea10a6153a25f6b1`).
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib test_jit_f64_option_some_print_sink_and_user_none_arm`: `1 passed; 0 failed` (`sha256:8e894cbbee3378e78640fd202cacbce8c2ad6f4b4cbc72f63c5b64a9bd80e58c`).
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --test seed_jit_f64_option_exact_payload`: `8 passed; 0 failed` (`sha256:b83a852962ee144d8b1d1b506f79a1f0e38bae527202939f1ed4010e0db7799e`).
- `SIMPLE_LIB=src SIMPLE_BINARY=<repo>/bin/local/simple <repo>/bin/local/simple test test/01_unit/language/f64_option_some_print_sink_spec.spl --mode=interpreter`: `3/3 PASS` (`sha256:7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`).
- Evidence report: [doc/08_tracking/evidence/rel100_noboot_2026-12-19_L2.md](../evidence/rel100_noboot_2026-12-19_L2.md).


## Coordinator CU-015 Gate (2026-12-19)

Held at `verification_pending` (all L2 HEAD Rust `cargo test` receipts preserved): `check-bug-close-evidence.shs` requires two distinct passing `_spec.spl` files (`reproducer` + `prevention`) on a post-Dec-05 seed matching HEAD.

## Wave J Lane J3 Closure (2026-12-21, `wave-j3-p3-tip-seed-cu015`)

- **Status:** `CLOSED (P3)` (`fixed`, `allowed_route_complete`, `source_sha=f1b0aa8e16fa23995841a4e31bf532fc81039c9a`, `<tip-seed> sha256=c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`).
- Live strict JIT probe (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`): all 14 lines match interpreter verbatim (`rc=0`, zero interpreter drop).
- Reproducer: `test/01_unit/language/f64_option_some_print_sink_spec.spl` (`3/3 PASS`, `rc=0`).
- Prevention (new): `test/01_unit/language/f64_option_some_print_sink_parity_spec.spl` (`1/1 PASS`, `rc=0`, strict JIT + interpreter parity).
- Note: `test/01_unit/language/f64_option_some_exact_payload_spec.spl` (`@tag:in-development`) ran `2/3` (`f32` mismatch `2` in interpreter, `0` in JIT) and is not cited as `close_evidence`.
- Evidence: [doc/08_tracking/evidence/wave_j3_p3_tip_seed_cu015_2026-12-21.md](../evidence/wave_j3_p3_tip_seed_cu015_2026-12-21.md).
