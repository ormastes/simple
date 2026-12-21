# seed_jit_any_typed_tuple_len_returns_minus_one_2026-11-27

- Bug ID: `seed_jit_any_typed_tuple_len_returns_minus_one_2026-11-27`
- Status: CLOSED (P2) — 2026-12-21 wave-j2-p2-seed-jit-opt-b verified on tip seed (sha256 c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e): strict JIT matches interpreter for any/untyped tuple, array, text, and dict .len(), tag-4 enums return -1; seed_jit_any_typed_tuple_len_spec.spl 2/2, rt_tuple_len_env_vars_spec.spl 2/2, rt_tuple_len_env_vars_prevention_spec.spl 6/6, jit_cross_module_tuple_field_read_spec.spl 8/8 PASS (prior note: 2026-12-08 ARM64: seed JIT + interpreter probe pass a=3 count=3; pending Stage-2/3 native verification and 2 distinct passing .spl specs). Evidence: [doc/08_tracking/evidence/wave_j2_p2_seed_jit_opt_b_2026-12-21.md](../evidence/wave_j2_p2_seed_jit_opt_b_2026-12-21.md).
- Priority: P2
- Canonical record: [doc/08_tracking/bug/db/seed_jit_any_typed_tuple_len_returns_minus_one_2026-11-27.sdn](db/seed_jit_any_typed_tuple_len_returns_minus_one_2026-11-27.sdn) (exact ID `seed_jit_any_typed_tuple_len_returns_minus_one_2026-11-27`).
- Source: [src/compiler_rust/compiler/src/codegen/instr/helpers.rs](../../../src/compiler_rust/compiler/src/codegen/instr/helpers.rs); historical source line `53`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.
