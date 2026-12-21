# Wave F2 Verification & Closure Evidence (`wave_f2_core_seed_vp`)

- **Date:** `2026-12-21`
- **Lane:** `Wave F2` (`work/rel100-carbon-wave-f2-core-seed-vp-20261221`)
- **Host / Environment:** `linux_aarch64_gb10` (Linux aarch64, NVIDIA GB10 GPU)
- **Base Commit (`source_sha` / `F_BASE`):** `5d24f4bb5adc0b2b5603f99ced9dfc4e1a86f7d1`
- **Tip Rust Seed Binary (`<tip-seed>`):** `sha256:a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`
- **Shell Gate Script (`scripts/check/check-private-import-baseline.shs`):** `sha256:94ea77fcb5ef402117978d56e8834f934d8bf24eaa22cccd60c365f1c8fe1737`
- **Phase 0 Cargo Test Result (run serially at `F_BASE`, not re-run in F2):**
  - `cargo test -p simple-compiler --lib stage2_array_sort_callback_uses_both_declared_element_types`: **1/1 PASS** (`0.01s`).
  - Scope note: tests HIR lowering of two-parameter `array_sort_by` callback element types (`src/compiler_rust/compiler/src/hir/lower/tests/seed_regression_tests.rs:83`), NOT runtime `collections.rs`.

---

## Summary Totals

- **Assigned Bugs:** `5`
- **Closed (`fixed`):** `3` (`1` `allowed_common_global`, `2` `allowed_route_complete`)
- **Held (`verification_pending`):** `2`

| # | Bug ID | Severity | Applicability | Disposition | Policy Verdict | Live Verification Summary |
|---|---|---|---|---|---|---|
| 1 | `bug_database_roundtrip_drops_overwide_legacy_rows_2026_10_27` | P1 | `common/reviewed` | **CLOSED** (`fixed`) | `allowed_common_global` | `sdn_overwide_row_roundtrip_spec.spl`: `4/4 PASS` (`378ms`, `rc=0`); `wa_src_lane7_bug_roundtrip_spec.spl`: `5/5 PASS` (`1003ms`, `rc=0`) on `<tip-seed>`. |
| 2 | `private_import_baseline_stale_rows_block_all_prs_2026_11_10` | P2 | `common/reviewed` | **HELD** (`verification_pending`) | `verification_pending` | `check-private-import-baseline.shs --selftest`: `PASS` (`4` suites, `0` failures, `rc=0`); `--range F_BASE~1..F_BASE`: `PASS` (`2` files, `0` of `9431` affected, `0` added, `rc=0`); `--base F_BASE`: `PASS` (`9431` entries, `0` stale, `0` added, `rc=0`). Held because `check-bug-close-evidence.shs` has no shell-test exemption and requires two distinct `_spec.spl` files. |
| 3 | `seed_interpreter_array_sort_by_missing_2026-11-04` | P2 | `configuration_specific/reviewed` | **CLOSED** (`fixed`) | `allowed_route_complete` | `array_sort_by_spec.spl`: `5/5 PASS` (`11ms`, `rc=0`); new `array_sort_by_prevention_spec.spl`: `6/6 PASS` (`305ms`, `rc=0`) on `<tip-seed>`; Phase 0 Cargo test `stage2_array_sort_callback_uses_both_declared_element_types`: `1/1 PASS` (`0.01s`, HIR lowering only). |
| 4 | `seed_nested_call_rfind_missing_2026-11-15` | P2 | `configuration_specific/reviewed` | **HELD** (`verification_pending`) | `verification_pending` | `star_import_fix_edit_spec.spl`: `8/8 PASS` (`449ms`, `rc=0`); `wa_src_lane3_workarounds_spec.spl`: `7/7 PASS` (`rc=0`); direct chained `replace().rfind()` / `.last_index_of()` probe: `2/2 PASS` (`rc=0`) on `<tip-seed>`. Held because `# @workaround bug=seed_nested_call_rfind_missing_2026-11-15` remains active in `src/compiler/90.tools/fix/rules/impl_/lint_star_import.spl:481-483` pending supersession of pre-fix frozen Stage-1 seed binaries. |
| 5 | `seed_interp_try_inside_ok_arg_no_early_return_2026-11-06` | P2 | `configuration_specific/reviewed` | **CLOSED** (`fixed`) | `allowed_route_complete` | New `try_inside_ok_arg_spec.spl`: `4/4 PASS` (`rc=0`); `try_operator_spec.spl`: `12/12 PASS` (`rc=0`) on `<tip-seed>`. |

---

## Detailed Notes

### 1. `bug_database_roundtrip_drops_overwide_legacy_rows_2026_10_27`
- Executed with `SIMPLE_LIB=<worktree>/src <tip-seed> test <spec> --mode=interpreter`.
- `test/01_unit/lib/database/sdn_overwide_row_roundtrip_spec.spl`: `outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0` (`378ms`, `rc=0`).
- `test/01_unit/lib/database/wa_src_lane7_bug_roundtrip_spec.spl`: `outcome=OK declared>=5 executed=5 passed=5 failed=0 skipped=0 blocked=0 dropped=0` (`1003ms`, `rc=0`).
- Prior `2026-12-18 lane-3-win-verify` investigation log preserved verbatim: Stage-4 Windows `simple.exe` failures (`array.map` unresolved at `core.spl:271:27` and `panic: invalid rt_simd_detect_profile discriminant`) are unrelated Stage-4 runtime/interpreter issues, not overwide-row roundtrip drops. Per §9, `reviewed` `common` closes globally on one eligible passing lane (`allowed_common_global`), keeping Windows release qualification independent (`release_qualification_independent=true`).
- No active `@workaround` tag remains in `src/`.
- CU-015 `close_evidence`: `reproducer=test/01_unit/lib/database/sdn_overwide_row_roundtrip_spec.spl prevention=test/01_unit/lib/database/wa_src_lane7_bug_roundtrip_spec.spl`.

### 2. `private_import_baseline_stale_rows_block_all_prs_2026_11_10`
- `sh scripts/check/check-private-import-baseline.shs --selftest`: `PASS — 4 private-import selftest suite(s) checked, 0 failures` (`rc=0`).
- `sh scripts/check/check-private-import-baseline.shs --range 5d24f4bb5adc0b2b5603f99ced9dfc4e1a86f7d1~1..5d24f4bb5adc0b2b5603f99ced9dfc4e1a86f7d1`: `PASS — 2 changed file(s) checked, 0 of 9431 baseline entries affected, 0 added vs 3f33955ae8de62498605ed8e9b7fcef41e186672` (`rc=0`).
- `sh scripts/check/check-private-import-baseline.shs --base 5d24f4bb5adc0b2b5603f99ced9dfc4e1a86f7d1`: `PASS — 9431 baseline entries checked, 0 stale, 0 added vs 5d24f4bb5adc0b2b5603f99ced9dfc4e1a86f7d1` (`rc=0`).
- Audited `scripts/check/check-bug-close-evidence.shs`: no shell-test exemption exists; only verified split-repo `superseded` transfers (40-hex GitHub blob URL with `status=closed`) bypass the requirement for two distinct existing `_spec.spl` files.
- Held at `verification_pending` with refreshed v2 acceptance criteria, receipts, and blocker `blk_cu015_two_spl_specs_shell_gate`.

### 3. `seed_interpreter_array_sort_by_missing_2026-11-04`
- `test/01_unit/language/array_sort_by_spec.spl`: `outcome=OK declared>=5 executed=5 passed=5 failed=0 skipped=0 blocked=0 dropped=0` (`11ms`, `rc=0`).
- Added `test/01_unit/language/array_sort_by_prevention_spec.spl`: `outcome=OK declared>=6 executed=6 passed=6 failed=0 skipped=0 blocked=0 dropped=0` (`305ms`, `rc=0`).
  - Covers duplicate-typed-arg candidate struct sorting by nested `span.start`, empty/single-element arrays, int tie stability, bool `<=` tie stability, bool `<` distinct ordering, and negative/mixed signed keys.
  - Note on initial run: strict `<` with tied keys initially failed (`(2, third), (2, second), (2, first)`) because `src/compiler_rust/compiler/src/interpreter_method/collections.rs:821/846` implements `Value::Bool(b) => !b` (contract: `true = a before b`, so `<=` is the stable bool comparator and `false` places right first). Spec updated to pin the exact documented contract and re-run (`6/6 PASS`).
- Phase 0 Cargo test: `cargo test -p simple-compiler --lib stage2_array_sort_callback_uses_both_declared_element_types` (`1/1 PASS`, `0.01s`) recorded under explicit `rust_cargo_test` selector group (`stage=seed, execution=rust_cargo_test`, `artifact_digest` left empty since Phase 0 ran the `simple_compiler-*` unit-test binary rather than `<tip-seed>`). Note: verifies HIR lowering of two-parameter `array_sort_by` callback element types (`src/compiler_rust/compiler/src/hir/lower/tests/seed_regression_tests.rs:83`), NOT runtime `collections.rs`.
- Prior `L2-rust-seed-verify` `collections` receipt (`10/10 PASS`) and blocker row `blk_cu015_two_spl_specs_post_dec05_seed` preserved verbatim as history; blocker satisfied and resolved by this closure.
- CU-015 `close_evidence`: `reproducer=test/01_unit/language/array_sort_by_spec.spl prevention=test/01_unit/language/array_sort_by_prevention_spec.spl`.

### 4. `seed_nested_call_rfind_missing_2026-11-15`
- `test/01_unit/compiler/lint/star_import_fix_edit_spec.spl`: `outcome=OK declared>=8 executed=8 passed=8 failed=0 skipped=0 blocked=0 dropped=0` (`449ms`, `rc=0`).
- `test/01_unit/compiler/wa_src_lane3_workarounds_spec.spl`: `outcome=OK declared>=7 executed=7 passed=7 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`).
- Direct temporary probe (`entry.replace("\\", "/").rfind("/")` and `.last_index_of("/")`): `outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`) on `<tip-seed>` (`--mode=interpreter`).
- Confirmed fix exists in `src/compiler_rust/compiler/src/interpreter_helpers/method_dispatch.rs:313-322`.
- **Why held at `verification_pending`:** active `# @workaround bug=seed_nested_call_rfind_missing_2026-11-15 recover=8e96296d9e6 reason=ROOT-FIXED+SEED-GATED` remains in `src/compiler/90.tools/fix/rules/impl_/lint_star_import.spl:481-483` (outside F2 owned files) pending supersession of pre-fix frozen Stage-1 seed binaries; `wa_src_lane3_workarounds_spec.spl` item 5 names the hoisted `norm` binding in its title/comment and tests `check_star_import_text_with_lines` functionally (rather than asserting AST source text directly).

### 5. `seed_interp_try_inside_ok_arg_no_early_return_2026-11-06`
- Added `test/01_unit/language/try_inside_ok_arg_spec.spl`: `outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`).
  - Pins all 4 cases from `src/compiler_rust/compiler/tests/try_operator_in_ok_arg_interpreter.rs`: free-function `Ok(plain(x)? + 1)`, method `Ok(self.row(n)?)` and `Ok((self.row(n)?).op)` propagation, field access on `Ok((self.row(3)?).op)`, and documented `?.` safe-navigation semantics (`Ok(self.row(9)?.op).is_ok() == true`).
- `test/shared/types/try_operator_spec.spl`: `outcome=OK declared>=12 executed=12 passed=12 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`).
- Note: `src/compiler/10.frontend/node_pool_pilot.spl:50-63` uses clean explicit `match` (no `@workaround` tag).
- CU-015 `close_evidence`: `reproducer=test/01_unit/language/try_inside_ok_arg_spec.spl prevention=test/shared/types/try_operator_spec.spl`.
