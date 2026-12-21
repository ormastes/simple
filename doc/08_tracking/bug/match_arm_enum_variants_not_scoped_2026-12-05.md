# match_arm_enum_variants_not_scoped_2026-12-05

- Bug ID: `match_arm_enum_variants_not_scoped_2026-12-05`
- Status: CLOSED (P3)
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/match_arm_enum_variants_not_scoped_2026-12-05.sdn](db/match_arm_enum_variants_not_scoped_2026-12-05.sdn) (exact ID `match_arm_enum_variants_not_scoped_2026-12-05`).
- Source: [src/compiler_rust/compiler/src/interpreter/node_exec.rs](../../../src/compiler_rust/compiler/src/interpreter/node_exec.rs); historical source line `1165`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## Update 2026-12-08 (ARM64 Linux verification)

- Verified live reproduction on `bin/local/simple run --mode=interpreter`: declaring `enum Arm: P; Q` inside a `match 1` arm leaves `Arm.P` resolving after the match (`x=0 leaked=Arm::P`). `BLOCK_SCOPED_ENUMS` in `src/compiler_rust/compiler/src/interpreter/node_exec.rs:1187` is still not scoped/restored. Status remains `open`.

## Update 2026-12-08 (Rust seed fix, wait-verify)

- Fixed in `src/compiler_rust/compiler/src/interpreter_state.rs`, `src/compiler_rust/compiler/src/interpreter/block_exec.rs`, `src/compiler_rust/compiler/src/interpreter/expr/control.rs`, `src/compiler_rust/compiler/src/interpreter/node_exec.rs`, `src/compiler_rust/compiler/src/interpreter/mod.rs`, and `src/compiler_rust/compiler/src/interpreter_call/block_execution.rs`: added RAII `enter_block_enum_scope` + undo log restoring `BLOCK_SCOPED_ENUMS`, `GLOBAL_ENUMS`, and `BLOCK_ENUMS` on block/match-arm exit.
- Verified `cargo test -p simple-compiler --test interpreter_enum_static_block_scope` (`39 passed; 0 failed`), `--lib block_exec` (`10 passed; 0 failed`), `--lib node_exec` (`29 passed; 0 failed`), `--lib block_execution` (`10 passed; 0 failed`), and `--lib interpreter_state --test-threads=1` (`9 passed; 0 failed`).
- Status set to `wait-verify` awaiting Rust seed rebuild.

## Verification 2026-12-19 (`L2-rust-seed-verify`)

- **Status:** `CLOSED` (`fixed` on `release/1.0.0` HEAD `5e148303bae56e4b7d2a67a10274367f72cb6ee9`, host `linux_aarch64_thor`).
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --test interpreter_enum_static_block_scope`: `47 passed; 0 failed` (`sha256:d857c95d1b22079a4b8639fb51c54012b14662c3089b109bc284f87513e4aa80`).
- Live match-arm block-enum reproducer on HEAD seed binary (`sha256:6f266f64d0f08b2b7c702622484cc97f3737eff029c9a8fb28482e4a5a84b3e9`): exits `rc=1` with `error: semantic: variable 'Arm' not found`.
- Evidence report: [doc/08_tracking/evidence/rel100_noboot_2026-12-19_L2.md](../evidence/rel100_noboot_2026-12-19_L2.md).


## Coordinator CU-015 Gate (2026-12-19)

Held at `verification_pending` (all L2 HEAD Rust `cargo test` receipts preserved): `check-bug-close-evidence.shs` requires two distinct passing `_spec.spl` files (`reproducer` + `prevention`) on a post-Dec-05 seed matching HEAD.

## Wave J Lane J3 Closure (2026-12-21, `wave-j3-p3-tip-seed-cu015`)

- **Status:** `CLOSED (P3)` (`fixed`, `allowed_route_complete`, `source_sha=f1b0aa8e16fa23995841a4e31bf532fc81039c9a`, `<tip-seed> sha256=c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`).
- Live interpreter probe (`enum Arm: P; Q` inside `match 1: case 1:`, reading `Arm.P` after the match): exits `rc=1` with ``error: semantic: <tmp>/p2.spl:10:5: variable `Arm` not found``.
- Reproducer (new): `test/01_unit/compiler/interpreter/match_arm_enum_variant_scope_repro_spec.spl` (`2/2 PASS`, `rc=0`).
- Prevention (new): `test/01_unit/compiler/interpreter/match_arm_enum_variant_scope_prevention_spec.spl` (`3/3 PASS`, `rc=0`).
- Evidence: [doc/08_tracking/evidence/wave_j3_p3_tip_seed_cu015_2026-12-21.md](../evidence/wave_j3_p3_tip_seed_cu015_2026-12-21.md).
