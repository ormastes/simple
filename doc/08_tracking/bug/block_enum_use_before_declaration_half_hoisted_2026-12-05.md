# block_enum_use_before_declaration_half_hoisted_2026-12-05

- Bug ID: `block_enum_use_before_declaration_half_hoisted_2026-12-05`
- Status: CLOSED (verified on Linux ARM64 2026-12-13)
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/block_enum_use_before_declaration_half_hoisted_2026-12-05.sdn](db/block_enum_use_before_declaration_half_hoisted_2026-12-05.sdn) (exact ID `block_enum_use_before_declaration_half_hoisted_2026-12-05`).
- Source: [src/compiler_rust/compiler/src/interpreter/block_exec.rs](../../../src/compiler_rust/compiler/src/interpreter/block_exec.rs); historical source line `141`.
- Existing cited test: [src/compiler_rust/compiler/tests/interpreter_enum_static_block_scope.rs](../../../src/compiler_rust/compiler/tests/interpreter_enum_static_block_scope.rs).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row.

## Update 2026-12-09 (Rust seed fix, wait-verify)

- Fixed in `src/compiler_rust/compiler/src/interpreter/block_exec.rs`, `src/compiler_rust/compiler/src/interpreter/node_exec.rs`, `src/compiler_rust/compiler/src/value.rs`, `src/compiler_rust/compiler/src/interpreter/mod.rs`, `src/compiler_rust/compiler/src/interpreter/expr/{calls,control,literals}.rs`, `src/compiler_rust/compiler/src/interpreter_call/{block_execution,mod}.rs`, `src/compiler_rust/compiler/src/interpreter_control.rs`, and `src/compiler_rust/compiler/src/interpreter_method/mod.rs`: `capture_block_enum_shadows` no longer hoists statics at block entry; instead a per-block `BlockEnumCell` temporal dead zone rejects variant, static, and mangled `Enum__m` uses before the `enum` declaration statement executes, while making both statics and variants available once the declaration runs.
- Verified `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --test interpreter_enum_static_block_scope` (`47 passed; 0 failed`, including `block_enum_used_before_declaration_errors_on_variant_static_and_mangled`, `inner_block_enum_used_before_declaration_does_not_reach_outer_block_enum`, `nested_fn_called_before_enum_declaration_errors_and_after_succeeds`, `it_block_enum_used_before_declaration_errors`, and `match_pattern_enum_used_before_declaration_errors`).
- Status set to `wait-verify` awaiting Rust seed rebuild.

## Update 2026-12-13 (Linux ARM64 verification, CLOSED)

- Verified on Linux ARM64 (`/home/yoon/dev/simple/bin/local/simple`, `--mode=interpreter`):
  - `test/01_unit/compiler/interpreter/block_enum_tdz_use_before_decl_repro_spec.spl`: 2/2 PASS
  - `test/01_unit/compiler/interpreter/block_enum_tdz_use_before_decl_prevention_spec.spl`: 2/2 PASS
- Status set to `CLOSED`.
