# seed_f64_option_inline_pass_compile_cost_on_option_dense_input_2026-11-28

- Bug ID: `seed_f64_option_inline_pass_compile_cost_on_option_dense_input_2026-11-28`
- Status: fixed (2026-12-13: verified on rebuilt Windows x86_64 `--release` seed; 3000-fn `f64?` benchmark ON vs `SIMPLE_NO_F64_OPTION_INLINE=1` +0.17% RSS within 2% budget; CU-015 specs PASS interpret & strict JIT)
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/seed_f64_option_inline_pass_compile_cost_on_option_dense_input_2026-11-28.sdn](db/seed_f64_option_inline_pass_compile_cost_on_option_dense_input_2026-11-28.sdn) (exact ID `seed_f64_option_inline_pass_compile_cost_on_option_dense_input_2026-11-28`).
- Source: [src/compiler_rust/compiler/src/mir/float_option_inline.rs](../../../src/compiler_rust/compiler/src/mir/float_option_inline.rs); historical source line `0`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.


## 2026-12-08 — ARM64 Linux P3 audit (a3-6)

- Source-verified `src/compiler_rust/compiler/src/mir/float_option_inline.rs:634` still allocates a second `Vec<MirInst>` per rewritten block and expands MIR instructions (cause (b) unfixed). Stays `open`.

## 2026-12-08 — FIX-P3-SEED-QUICK (`wait-verify`)

- Updated `src/compiler_rust/compiler/src/mir/float_option_inline.rs` to rewrite touched blocks in place into `block.instructions` using a single shared `scratch` + `addrs` buffer across blocks and functions (eliminating the per-block second `Vec<MirInst>`, `addrs` `Vec`, and `shrink_to_fit()` reallocation) and to hoist per-block `0`/`3` presence constants.
- Added `rewrites_blocks_in_place_and_hoists_presence_constants` in `float_option_inline::tests`.
- Verified: `cargo test -p simple-compiler --lib float_option_inline::tests` (8 passed, 0 failed). Awaiting seed rebuild/redeploy of `bin/local/simple` for 3000-fn RSS remeasurement.
