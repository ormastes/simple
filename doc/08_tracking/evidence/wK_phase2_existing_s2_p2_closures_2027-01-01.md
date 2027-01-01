# Wave K Phase 2 — Live Stage-2 LLVM Closures (4 P2 Bugs, 2027-01-01)

- **Host:** `linux_x86_64`
- **Admitted Pure-Simple Stage-2 LLVM Binary:**
  - Path: `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wI_all_out/stage2/x86_64-unknown-linux-gnu/simple`
  - `source_sha`: `6082bb045e6572be1eb6aca7aac008ec0be2198d`
  - `sha256`: `8174f449ba826051e0bb3e93dda59d7d8cf8f772115fd817c0d2053f2c7c4bda`
- **Branch base:** `release/1.0.0` (`561b86a5b0`)

## 1. CLOSED — `lambda_made_in_loop_not_freed_natively_2026-12-25` (P2, `allowed_common_global`)

- **Specs:**
  - Reproducer: `test/01_unit/compiler/mir/native_loop_lambda_m6_release_repro_spec.spl` (3/3 PASS)
  - Prevention: `test/01_unit/compiler/mir/native_loop_lambda_m6_release_prevention_spec.spl` (1/1 PASS)
- **Live Admitted Stage-2 LLVM Native Verification (`$S2 compile --format=native --backend=llvm`):**
  - Built `loop_lambda.spl` (2,000,000-round `lc(kb)` + 500,000-round direct/transitive borrowing + 500,000-round nested/branch capturing lambdas): `B_LAM=0`.
  - Ran under `SIMPLE_MEM_HARDEN=1 SIMPLE_ARRAY_FREE_QUARANTINE=1 MALLOC_PERTURB_=165`:
    `LAMBDA_DONE sum1=2000000 sum2=7499994 sum3=1250000`, `LAM_ELAPSED=0:00.18`, `MAXRSS=16956kB`, `R_LAM=0` (flat ~16.5 MiB vs 130+ MB leak pre-fix).

## 2. CLOSED — `native_enum_and_result_with_a_value_never_freed_2026-12-26` (P2, `allowed_common_global`)

- **Specs:**
  - Reproducer: `test/01_unit/compiler/mir/native_enum_result_m6_release_repro_spec.spl` (3/3 PASS) + `native_enum_and_result_with_a_value_never_freed_repro_spec.spl` (2/2 PASS)
  - Prevention: `test/01_unit/compiler/mir/native_enum_result_m6_release_prevention_spec.spl` (1/1 PASS) + `native_enum_and_result_with_a_value_never_freed_prevention_spec.spl` (4/4 PASS)
- **Live Admitted Stage-2 LLVM Native Verification (`$S2 compile test/fixtures/repro/native_kept_memory/forms.spl --format=native --backend=llvm`):**
  - Default mode (`B_FORMS_DEF=0`, 1,000,000 calls x 2 steps via `KEPT_FORM`):
    - `Result of a record: 0 and 0 bytes per call` (`0:00.21`, `MAXRSS=1420kB`, `RC=0`)
    - `enum with a value: 0 and 0 bytes per call` (`0:00.10`, `MAXRSS=2160kB`, `RC=0`)
  - `SIMPLE_NATIVE_TEXT_RC=3` mode (`B_FORMS_RC3=0`, 1,000,000 calls x 2 steps via `KEPT_FORM`):
    - `Result of a record: 0 and 0 bytes per call` (`0:00.32`, `MAXRSS=1664kB`, `RC=0`)
    - `enum with a value: 0 and 0 bytes per call` (`0:00.28`, `MAXRSS=2176kB`, `RC=0`)

## 3. CLOSED — `question_dot_drops_result_err_2026-12-23` (P2, `allowed_common_global`)

- **Specs:**
  - Reproducer: `test/01_unit/compiler/type_infer/question_dot_result_repro_spec.spl` (all self-hosted HIR/typecheck/semantic assertions PASS)
  - Prevention: `test/01_unit/compiler/type_infer/question_dot_result_prevention_spec.spl` (all self-hosted HIR/typecheck/OptionalChain assertions PASS) + `test/01_unit/language/result_member_chain_spec.spl`
- **Live Admitted Stage-2 LLVM Native Verification (`$S2 compile --format=native --backend=llvm`):**
  - `test/fixtures/compiler/question_dot_result/main.spl` (`B_QDOT1=0`, `R_QDOT1=0`):
    `bound ok: Ok(a)`, `bound err: Err(empty word)`, `after the chain: [a]`, `chained ok: Ok(reached)`, `chained err: Err(empty word)`.
  - `test/fixtures/language/result_member_chain/main.spl` (`B_QDOT2=0`, `R_QDOT2=0`): all 42 non-empty lines identical to `test/fixtures/language/result_member_chain/main.expected`.
  - Combined propagation + defer-order probe (`qdot_full.spl`, `B_QFULL=0`, `R_QFULL=0`):
    `rf_t=Ok( a )`, `rf_f=Err(lost)`, `cm_t=Ok(a)`, `cm_f=Err(lost)`, `loc=Err(lost)`, `gen=Err(lost)`, `dc_tt=Ok(5)`, `T_tt=21`, `dc_tf=Err(p)`, `T_tf=1`, `dc_ft=Err(q)`, `T_ft=1`.

## 4. CLOSED — `native_build_link_input_digest_trusts_size_and_mtime_seconds_2026-12-25` (P2, `allowed_common_global`)

- **Specs:**
  - Reproducer: `test/01_unit/app/native_build_warm_receipt_spec.spl` (**11/11 PASS, 0 failed**).
  - Prevention: `test/01_unit/app/native_build_link_input_digest_prevention_spec.spl` (**3/3 PASS, 0 failed** — 70 KiB overwrite with preserved mtime, 128 KiB atomic rename with preserved mtime, and 70 KiB `SIMPLE_CARBON_LIBS_DIR` pack replacement with preserved mtime).
- **Live Admitted Stage-2 LLVM Native Verification (`$S2 native-build --backend llvm` with `SIMPLE_LINK_LIBRARY_PATHS` holding a 70,000-byte archive):**
  - Build 1 (cold): compiled, linked, and published `app.bin`.
  - Build 2 (unchanged 70,000-byte `libdummy.a`): `[native-build-warm] exact final artifact restored; direct compile skipped` (warm hit).
  - Build 3 (replaced `libdummy.a` with identical 70,000-byte size and identical preserved mtime `2026-01-01 00:00`): warm receipt missed, relinked, and republished `app.bin`.
