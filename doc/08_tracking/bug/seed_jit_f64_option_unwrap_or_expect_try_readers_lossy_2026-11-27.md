# seed_jit_f64_option_unwrap_or_expect_try_readers_lossy_2026-11-27

- Bug ID: `seed_jit_f64_option_unwrap_or_expect_try_readers_lossy_2026-11-27`
- Status: wait-verify (2026-12-08 ARM64: f64_option_inline_layout_spec.spl 7/7 PASS with SIMPLE_BINARY=bin/local/simple; single spec with @tag:in-development, non-local unwrap_or residual and Stage-2/3 native verification pending; 2026-12-21 wave-j2-p2-seed-jit-opt-b HELD on tip seed c72b931e...: local readers pass and f64_option_inline_layout_spec.spl 7/7 + f64_option_some_print_sink_spec.spl 3/3 PASS, but mk(0.1).unwrap_or(9.0), h.a.unwrap_or(9.0), and c.unwrap_or(def_fn()) still return lossy 4591870180066957720 / 0.09999999999999998 vs 4591870180066957722 / 0.1; see doc/08_tracking/evidence/wave_j2_p2_seed_jit_opt_b_2026-12-21.md)
- Priority: P2
- Canonical record: [doc/08_tracking/bug/db/seed_jit_f64_option_unwrap_or_expect_try_readers_lossy_2026-11-27.sdn](db/seed_jit_f64_option_unwrap_or_expect_try_readers_lossy_2026-11-27.sdn) (exact ID `seed_jit_f64_option_unwrap_or_expect_try_readers_lossy_2026-11-27`).
- Source: [src/compiler_rust/compiler/src/mir/lower/lowering_expr_builtin.rs](../../../src/compiler_rust/compiler/src/mir/lower/lowering_expr_builtin.rs); historical source line `0`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.
