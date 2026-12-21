# seed_jit_explicit_f64_option_some_typed_readers_lose_low_mantissa_bits_2026-11-27

- Bug ID: `seed_jit_explicit_f64_option_some_typed_readers_lose_low_mantissa_bits_2026-11-27`
- Status: CLOSED (P2) (2026-12-21 linux_aarch64, wave-j1-p2-seed-jit-opt-a, base `f1b0aa8e16fa23995841a4e31bf532fc81039c9a`, `<tip-seed>` sha256 `c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`: `seed_jit_explicit_f64_option_some_readers_spec.spl` 2/2 PASS + `f64_option_inline_layout_spec.spl` 7/7 PASS; historical 2026-12-08 wait-verify: f64_option_some_exact_payload_spec.spl 3/3 PASS and f64_option_inline_layout_spec.spl 7/7 PASS with SIMPLE_BINARY=bin/local/simple — note on tip seed `f64_option_some_exact_payload_spec.spl` is 2/3 PASS with only the interpreter `f32?` case failing; evidence: [wave_j1_p2_seed_jit_opt_a_2026-12-21.md](../evidence/wave_j1_p2_seed_jit_opt_a_2026-12-21.md))
- Priority: P2
- Canonical record: [doc/08_tracking/bug/db/seed_jit_explicit_f64_option_some_typed_readers_lose_low_mantissa_bits_2026-11-27.sdn](db/seed_jit_explicit_f64_option_some_typed_readers_lose_low_mantissa_bits_2026-11-27.sdn) (exact ID `seed_jit_explicit_f64_option_some_typed_readers_lose_low_mantissa_bits_2026-11-27`).
- Source: [src/compiler_rust/compiler/src/mir/lower/lowering_expr_builtin.rs](../../../src/compiler_rust/compiler/src/mir/lower/lowering_expr_builtin.rs); historical source line `0`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.
