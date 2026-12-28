# Release 1.0.0 Wave 1b Functional P1 Closure Evidence (2026-12-29)

- **Host:** `linux_aarch64` (`spark-f0ce`, 121 GiB RAM, 138 GiB disk free)
- **Source HEAD (base):** `3229f06f4408857cc5f400de6f6cb67ba03bcf32` (`origin/release/1.0.0`)
- **Admitted Stage-2 Binary (read-only):** `/home/yoon/.cache/carbon-lp1-bin/stage2/simple`
  - **SHA-256:** `7c03b4d0a508bd4f0eea9727c6c4ddb661ff94f64b31d97d785cb2003c3ec2f6`
  - **Admission source snapshot:** `3e9542609a875241ed802010fea78cef91deebd7`

## Closed Bugs

### 1. `check_exits_2_without_message_under_selfhosted_run_2026-12-24`
- `SIMPLE_LIB=src $STAGE2 run test/01_unit/app/check/check_without_scope_support_spec.spl`:
  - `CHECK_SPEC_EXIT=0`
  - `SPEC FILE VERDICT: test/01_unit/app/check/check_without_scope_support_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 in_development=0 blocked=0 dropped=0`
  - `Results: 2 total, 2 passed, 0 failed`
- `SIMPLE_LIB=src $STAGE2 run src/app/check/main.spl test/fixtures/app/check/check_transient_valid.spl`:
  - `CHECK_VALID_EXIT=0`
  - `Semantic check passed with complete syntax and semantic coverage (1 file(s))`
