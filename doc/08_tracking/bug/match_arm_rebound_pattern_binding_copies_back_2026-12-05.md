# match_arm_rebound_pattern_binding_copies_back_2026-12-05

- Bug ID: `match_arm_rebound_pattern_binding_copies_back_2026-12-05`
- Status: CLOSED (P3)
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/match_arm_rebound_pattern_binding_copies_back_2026-12-05.sdn](db/match_arm_rebound_pattern_binding_copies_back_2026-12-05.sdn) (exact ID `match_arm_rebound_pattern_binding_copies_back_2026-12-05`).
- Source: [src/compiler_rust/compiler/src/interpreter/expr/control.rs](../../../src/compiler_rust/compiler/src/interpreter/expr/control.rs); historical source line `357`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## Update 2026-12-08 (ARM64 Linux verification)

- Verified live reproduction on `SIMPLE_EXECUTION_MODE=interpreter bin/local/simple run`: `var v = 0; val r = match MyOpt.Some(5): case MyOpt.Some(v): val v = v + 1; v` overwrites outer `v` to `6` (`r=6 outer_v=6`). `copy_back_block_writes` in `src/compiler_rust/compiler/src/interpreter/expr/control.rs:353,456` still writes back the dirty rebound pattern binding. Status remains `open`.

## Update 2026-12-08 (Rust seed fix, wait-verify)

- Fixed in `src/compiler_rust/compiler/src/value.rs` (`CowEnv::clear_dirty_name`) and `src/compiler_rust/compiler/src/interpreter/expr/control.rs`: clear dirty tracking on pattern-bound / block-shadowed names before `copy_back_block_writes` so redeclaring or mutating a pattern binding never writes back to an outer variable.
- Verified `cargo test -p simple-compiler --test interpreter_match_arm_pattern_rebind` (`4 passed; 0 failed`) and `--lib interpreter::expr` (`27 passed; 0 failed`).
- Status set to `wait-verify` awaiting Rust seed rebuild.

## Update 2026-12-21 (Wave H3 verification, CLOSED (P3))

- Verified on `linux_aarch64` (`<tip-seed>`, SHA-256 `a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`, base `0c85b401ff89d60236981a5f0caab5b2d4fdec65`, `SIMPLE_EXECUTION_MODE=interpreter`):
  - Live probe: `r1=6 v1=0 r2=7 v2=10 r3=6 out3=16 v3=10 r4=6 v4=10` (`RC=0`).
  - `test/01_unit/compiler/interpreter/match_arm_pattern_rebind_no_copy_back_spec.spl`: `2 total, 2 passed, 0 failed` (`337ms`, `RC=0`).
  - `test/01_unit/compiler/interpreter/match_expr_binding_scope_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/interpreter/match_binding_dirty_baseline_spec.spl`: `1 total, 1 passed, 0 failed` (`RC=0`).
- Evidence: [wave_h3_p3_seed_interp_vp_2026-12-21.md](../evidence/wave_h3_p3_seed_interp_vp_2026-12-21.md).
- Closed (`Status: CLOSED (P3)`).
