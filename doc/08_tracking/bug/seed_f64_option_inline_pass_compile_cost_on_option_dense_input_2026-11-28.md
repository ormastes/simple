# seed_f64_option_inline_pass_compile_cost_on_option_dense_input_2026-11-28

- Bug ID: `seed_f64_option_inline_pass_compile_cost_on_option_dense_input_2026-11-28`
- Status: open
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/seed_f64_option_inline_pass_compile_cost_on_option_dense_input_2026-11-28.sdn](db/seed_f64_option_inline_pass_compile_cost_on_option_dense_input_2026-11-28.sdn) (exact ID `seed_f64_option_inline_pass_compile_cost_on_option_dense_input_2026-11-28`).
- Source: [src/compiler_rust/compiler/src/mir/float_option_inline.rs](../../../src/compiler_rust/compiler/src/mir/float_option_inline.rs); historical source line `0`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.


## 2026-12-08 — ARM64 Linux P3 audit (a3-6)

- Source-verified `src/compiler_rust/compiler/src/mir/float_option_inline.rs:634` still allocates a second `Vec<MirInst>` per rewritten block and expands MIR instructions (cause (b) unfixed). Stays `open`.
