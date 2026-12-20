# seed_jit_f64_option_some_print_sink_reads_raw_payload_as_value_2026-11-27

- Bug ID: `seed_jit_f64_option_some_print_sink_reads_raw_payload_as_value_2026-11-27`
- Status: wait-verify
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/seed_jit_f64_option_some_print_sink_reads_raw_payload_as_value_2026-11-27.sdn](db/seed_jit_f64_option_some_print_sink_reads_raw_payload_as_value_2026-11-27.sdn) (exact ID `seed_jit_f64_option_some_print_sink_reads_raw_payload_as_value_2026-11-27`).
- Source: [src/compiler_rust/compiler/src/mir/lower/lowering_expr_builtin.rs](../../../src/compiler_rust/compiler/src/mir/lower/lowering_expr_builtin.rs); historical source line `0`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V2)

- **Status:** `wait-verify` — fixed `EXPECT_INTERP_HOLES` assertion typo and removed `@tag:in-development` in `test/01_unit/language/f64_option_some_print_sink_spec.spl` -> 3/3 PASS against `bin/local/simple` (JIT verified); awaits Core-C native and `cargo test` verification (only 1 dedicated `_spec.spl`).
