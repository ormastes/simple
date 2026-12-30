# Closure Evidence: `declared_return_type_not_enforced_2026-08-09` (2026-12-29)

- **Bug:** `declared_return_type_not_enforced_2026-08-09`
- **Status:** `closed`
- **Source SHA (Stage-2 bootstrap & matrix Run 1):** `f0fb3fd587a7395fe95957529d625f05a9e801a5`
- **Stage-2 Binary:** `/home/yoon/.cache/rel100-close-s2/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple` (`sha256=78be8750d44b917635d9920ec934350bc67959b6a22c00011dc2bdc6e2a508ee`, LLVM backend, `linux_aarch64`)
- **Seed Binary:** `/home/yoon/.cache/carbon-lp1-bin/simple-seed` (`sha256=92f8902f26b63f1029818629219b863477dd2adcf08c75e0514db4b0b0b310b5`)

## 1. Fallback Removal Verified

`_is_bootstrap_selfhost_env_v1` is absent from `src/compiler/80.driver/hir_typecheck_consumer_v1.spl` (removed in `d514c3fa9384`).

## 2. Zero `[E-RETURN-TYPE]` / `[W-RETURN-TYPE]` Hits in Fresh Stage-2 Bootstrap & Matrix Logs

- Fresh Stage-2 bootstrap (`bootstrap-from-scratch.sh --full-bootstrap --backend=llvm --stop-after-stage2 --defer-stage2-compiler-tests`):
  - Exit `0` (`21m48s`), `1996` modules rebuilt, `stage2-native-build.log` + `s2_bootstrap.log`: **0 hits** for `\[E-RETURN-TYPE\]|\[W-RETURN-TYPE\]`.
- Stage-2 compiler-tests matrix Run 1 (`compiler_cli_build` + `test_runner_build`, `stage2-compiler-tests.log` + `verification/logs/*.log`): **0 hits** for `\[E-RETURN-TYPE\]|\[W-RETURN-TYPE\]`.

## 3. Fresh Stage-2 `check` Repro Fixtures

- `SIMPLE_LIB=src "$S2" check test/fixtures/repro/rel100_c21f/return_early_of_another_type.spl`:
  - `S2_CHECK_EARLY_RC=1`
  - `[typecheck] test.fixtures.repro.rel100_c21f.return_early_of_another_type: 4:22: error[E1003] [E-RETURN-TYPE] (plain) a value of type \`text\` leaves function \`g\` where \`i64\` is declared: the caller reads it as the declared type; return a value of the declared type`
- `SIMPLE_LIB=src "$S2" check test/fixtures/repro/rel100_c21f/return_question_mark_of_another_error_type.spl`:
  - `S2_CHECK_TRY_RC=1`
  - `[typecheck] test.fixtures.repro.rel100_c21f.return_question_mark_of_another_error_type: 7:13: error[E1003] [E-RETURN-TYPE] (?) a value of type \`i64\` leaves function \`f\` where \`text\` is declared: the caller reads it as the declared type; the error value is passed on unchanged; convert it (\`match .. case Err(e): return Err(..)\`)`

## 4. Unit & Prevention Specs (Rust Seed Interpreter, `linux_aarch64`)

- `SIMPLE_LIB=src "$SEED" test test/01_unit/compiler/type_infer/return_type_mismatch_spec.spl`: `SEED_REPRO_RC=0` (`14 total, 14 passed, 0 failed`, `29312ms`).
- `SIMPLE_LIB=src "$SEED" test test/01_unit/compiler/type_infer/declared_return_type_prevention_spec.spl`: `SEED_PREV_RC=0` (`7 total, 7 passed, 0 failed`, `72365ms`).
