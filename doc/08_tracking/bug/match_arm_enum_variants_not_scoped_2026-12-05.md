# match_arm_enum_variants_not_scoped_2026-12-05

- Bug ID: `match_arm_enum_variants_not_scoped_2026-12-05`
- Status: open
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/match_arm_enum_variants_not_scoped_2026-12-05.sdn](db/match_arm_enum_variants_not_scoped_2026-12-05.sdn) (exact ID `match_arm_enum_variants_not_scoped_2026-12-05`).
- Source: [src/compiler_rust/compiler/src/interpreter/node_exec.rs](../../../src/compiler_rust/compiler/src/interpreter/node_exec.rs); historical source line `1165`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## Update 2026-12-08 (ARM64 Linux verification)

- Verified live reproduction on `bin/local/simple run --mode=interpreter`: declaring `enum Arm: P; Q` inside a `match 1` arm leaves `Arm.P` resolving after the match (`x=0 leaked=Arm::P`). `BLOCK_SCOPED_ENUMS` in `src/compiler_rust/compiler/src/interpreter/node_exec.rs:1187` is still not scoped/restored. Status remains `open`.
