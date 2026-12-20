# match_arm_rebound_pattern_binding_copies_back_2026-12-05

- Bug ID: `match_arm_rebound_pattern_binding_copies_back_2026-12-05`
- Status: wait-verify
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
