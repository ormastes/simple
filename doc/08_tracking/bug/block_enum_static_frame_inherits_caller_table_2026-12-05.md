# block_enum_static_frame_inherits_caller_table_2026-12-05

- Bug ID: `block_enum_static_frame_inherits_caller_table_2026-12-05`
- Status: CLOSED (verified on Linux ARM64 2026-12-13)
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/block_enum_static_frame_inherits_caller_table_2026-12-05.sdn](db/block_enum_static_frame_inherits_caller_table_2026-12-05.sdn) (exact ID `block_enum_static_frame_inherits_caller_table_2026-12-05`).
- Source: [src/compiler_rust/compiler/src/interpreter/node_exec.rs](../../../src/compiler_rust/compiler/src/interpreter/node_exec.rs); historical source line `553`.
- Existing cited test: [src/compiler_rust/compiler/tests/interpreter_enum_static_block_scope.rs](../../../src/compiler_rust/compiler/tests/interpreter_enum_static_block_scope.rs).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row.

## Update 2026-12-09 (Rust seed fix, wait-verify)

- Fixed in `src/compiler_rust/compiler/src/interpreter/node_exec.rs`, `src/compiler_rust/compiler/src/value.rs`, `src/compiler_rust/compiler/src/interpreter/mod.rs`, `src/compiler_rust/compiler/src/interpreter_call/mod.rs`, and `src/compiler_rust/compiler/src/interpreter_method/mod.rs`: `bind_block_enum_statics` captures the declaring lexical outer block-enum table and `block_enum_defs` snapshot into each static's `captured_env`, and `block_enum_static_frame` / `block_enum_static_frame_named` seed the callee frame from that declaring lexical scope instead of the caller's table.
- Verified `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --test interpreter_enum_static_block_scope` (`47 passed; 0 failed`, including `outer_helper_static_resolves_outer_opt_not_call_site_inner_opt`, `outer_helper_static_resolves_outer_variants_not_inner_variants`, `static_resolves_other_block_enums_lexically`, and `it_block_helper_static_resolves_other_block_enums_lexically`).
- Status set to `wait-verify` awaiting Rust seed rebuild.

## Update 2026-12-13 (Linux ARM64 verification, CLOSED)

- Verified on Linux ARM64 (`/home/yoon/dev/simple/bin/local/simple`, `--mode=interpreter`):
  - `test/01_unit/compiler/interpreter/block_enum_lexical_static_scope_repro_spec.spl`: 2/2 PASS
  - `test/01_unit/compiler/interpreter/block_enum_lexical_static_scope_prevention_spec.spl`: 2/2 PASS
- Status set to `CLOSED`.
