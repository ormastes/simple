# test_runner_drops_example_names_after_21_2026_11_10

- Bug ID: `test_runner_drops_example_names_after_21_2026_11_10`
- Status: CLOSED (P2)
- Priority: P2
- Canonical record: [doc/08_tracking/bug/db/test_runner_drops_example_names_after_21_2026_11_10.sdn](db/test_runner_drops_example_names_after_21_2026_11_10.sdn) (exact ID `test_runner_drops_example_names_after_21_2026_11_10`).
- Source: [src/compiler_rust/compiler/src/interpreter_call/bdd.rs](../../../src/compiler_rust/compiler/src/interpreter_call/bdd.rs); historical source line `56`.
- Existing cited test: [test/01_unit/compiler/mir/mir_lowering_new_spec.spl](../../../test/01_unit/compiler/mir/mir_lowering_new_spec.spl).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux Audit (`goal-a2-v11`)

- **Disposition:** `wait-verify` (`MAX_BDD_FAILURE_MSG_BYTES=2000` commit `50e6a8598aa` is in deployed `bin/local/simple` `f900ca27a82` and live 36-example 300 KB failure repro truncated `298024 bytes` and printed all 36 example names, and `test/01_unit/compiler/mir/mir_lowering_new_spec.spl` passed `32 passed, 0 failed`; lacks a 2nd distinct existing `_spec.spl` file because truncation prevention test is Rust unit test `huge_failure_message_is_bounded`).

## Verification 2026-12-19 (`L2-rust-seed-verify`)

- **Status:** `CLOSED` (`fixed` on `release/1.0.0` HEAD `5e148303bae56e4b7d2a67a10274367f72cb6ee9`, host `linux_aarch64_thor`).
- Inspected `MAX_BDD_FAILURE_MSG_BYTES: usize = 2000` and UTF-8 boundary-safe `bound_bdd_failure` in `src/compiler_rust/compiler/src/interpreter_call/bdd.rs:60-78`.
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib huge_failure_message_is_bounded`: `1 passed; 0 failed` (`sha256:8e894cbbee3378e78640fd202cacbce8c2ad6f4b4cbc72f63c5b64a9bd80e58c`).
- `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test test/01_unit/compiler/mir/mir_lowering_new_spec.spl --mode=interpreter`: `32/32 PASS` (`sha256:7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`).
- Evidence report: [doc/08_tracking/evidence/rel100_noboot_2026-12-19_L2.md](../evidence/rel100_noboot_2026-12-19_L2.md).


## Coordinator CU-015 Gate (2026-12-19)

Held at `verification_pending` (all L2 HEAD Rust `cargo test` receipts preserved): `check-bug-close-evidence.shs` requires two distinct passing `_spec.spl` files (`reproducer` + `prevention`) on a post-Dec-05 seed matching HEAD.

## Verification 2026-12-21 (`wave-g2-seed-runner-vp`)

- **Status:** `CLOSED (P2)` (`fixed` at `c23de26135515b4a9963467718abc1f849deb40d`, host `linux_aarch64_gb10`).
- Phase 0 `cargo test -p simple-compiler --lib interpreter_call::bdd`: `14/14 PASS` (`0.00s`, `RC=0`), including `two_failing_expects_in_one_example_both_reported`, `huge_failure_message_is_bounded`, `failures_are_bounded_with_more_note`, `totals_accumulate_and_survive_count_reset`, `bdd_dsl_names_cover_builtin_arms`, and `serializes_authoritative_snapshot`.
- Reproducer on `<tip-seed>` (`sha256:a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`): `test/01_unit/compiler/mir/mir_lowering_new_spec.spl` `32/32 PASS` (`RC=0`, `277ms`).
- Prevention spec added & verified on `<tip-seed>`: `test/01_unit/lib/test_runner/test_runner_bounded_failure_preserves_names_spec.spl` `2/2 PASS` (`RC=0`, `931ms`), verifying 36-example ASCII ~320 KB and multibyte UTF-8 ~491 KB failures truncate cleanly with `failure message truncated: ... bytes omitted]` while preserving all 36 example names.
- Evidence report: [doc/08_tracking/evidence/wave_g2_seed_runner_vp_2026-12-21.md](../evidence/wave_g2_seed_runner_vp_2026-12-21.md).
