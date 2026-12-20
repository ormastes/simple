# test_runner_drops_example_names_after_21_2026_11_10

- Bug ID: `test_runner_drops_example_names_after_21_2026_11_10`
- Status: wait-verify
- Priority: P2
- Canonical record: [doc/08_tracking/bug/db/test_runner_drops_example_names_after_21_2026_11_10.sdn](db/test_runner_drops_example_names_after_21_2026_11_10.sdn) (exact ID `test_runner_drops_example_names_after_21_2026_11_10`).
- Source: [src/compiler_rust/compiler/src/interpreter_call/bdd.rs](../../../src/compiler_rust/compiler/src/interpreter_call/bdd.rs); historical source line `56`.
- Existing cited test: [test/01_unit/compiler/mir/mir_lowering_new_spec.spl](../../../test/01_unit/compiler/mir/mir_lowering_new_spec.spl).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux Audit (`goal-a2-v11`)

- **Disposition:** `wait-verify` (`MAX_BDD_FAILURE_MSG_BYTES=2000` commit `50e6a8598aa` is in deployed `bin/local/simple` `f900ca27a82` and live 36-example 300 KB failure repro truncated `298024 bytes` and printed all 36 example names, and `test/01_unit/compiler/mir/mir_lowering_new_spec.spl` passed `32 passed, 0 failed`; lacks a 2nd distinct existing `_spec.spl` file because truncation prevention test is Rust unit test `huge_failure_message_is_bounded`).
