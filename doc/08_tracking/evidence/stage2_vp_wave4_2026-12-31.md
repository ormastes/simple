# Stage-2 Verification Wave 4 Closure & Receipt Evidence (2026-12-31)

- **Host:** `linux_x86_64`
- **Admitted Stage-2 Pure-Simple Binary (`$S2_FINAL`):**
  - `source_sha`: `8fedc9378100316bc389ae544514c72dafd50875` (`Merge pull request #22682`)
  - `candidate_sha256`: `8aa384eb06de5d4a21a428015950962264462dd8ffa757ca40a9542c34fbc795`
  - `stage2-provenance`: `pure-simple` (`authority=explicit-full-bootstrap-stage2-trust-root`, `admission_receipt_sha256=166ca464801546ae228f0df1bc4102a8c59cca84092ec21d9ce3ae75d485f748`)
  - `stage2-sanity`: `PASS` (`2055 modules rebuilt`, `0 tombstone reference(s)`, `7 of 7 form(s) compared, no name of a finished call is visible`, struct receiver/runtime capability `PASS`, `exit=0`)
- **Bootstrap Seed (`linux_x86_64`, `--mode=interpreter`):** `sha256=7e38d90245000a1c696101b0dee30f53216df553b1f16e08f6452f4f5851cae2`

## Closed Bugs (2)

### 1. `constant_division_by_zero_not_a_compile_error_2026-12-23` (P3) — **CLOSED**
- **Admitted Stage-2 CLI verification (`$S2_FINAL`):**
  - `simple check div0_bad.spl` (`val q = 1 / 0`): `error[E2001]: division by zero in constant expression at build/s2_w4/div0_bad.spl line 2, col 13`, `RC=1`.
  - `simple run div0_bad.spl`: `error[E2001]: division by zero in constant expression at build/s2_w4/div0_bad.spl line 2, col 13`, `RC=1`.
  - `simple native-build --backend llvm --entry-closure --entry div0_bad.spl`: `error[E2001]: division by zero in constant expression ... line 2, col 13`, `RC=1`.
  - `simple check mod0_bad.spl` (`val r = 5 % 0`): `error[E2001]: modulo by zero in constant expression at build/s2_w4/mod0_bad.spl line 2, col 13`, `RC=1`.
  - Negative controls (`div_ok.spl`: IEEE float `1.0 / 0.0` + runtime variable `10 / x`): `check` `RC=0`, `run` stdout `ok=5 inf=true` (`RC=0`), `native-build --backend llvm` stdout `ok=5 inf=true` (`RC=0`).
- **Unit specs:** `test/01_unit/compiler/semantics/constant_division_by_zero_compile_error_spec.spl` (3/3 PASS) and `test/01_unit/compiler/semantics/constant_division_by_zero_prevention_spec.spl` (3/3 PASS).

### 2. `native_zip_enumerate_struct_shared_2026-12-31` (P2) — **CLOSED**
- **Admitted Stage-2 native LLVM & run verification (`$S2_FINAL`):**
  - Reproducer program (`test/01_unit/compiler/mir/tuple_slot_struct_copy_repro_spec.spl` body):
    - `$S2_FINAL native-build --backend llvm`: `1 4 1 50 60|2 7 2 7 3 70|9 9|323|1|1.5/200 2.5/7 heap-text-1/50 heap-text-2/2` (**EXACT MATCH PASS**).
    - `$S2_FINAL run`: `1 4 1 50 60|2 7 2 7 3 70|9 9|323|1|1.5/200 2.5/7 heap-text-1/50 heap-text-2/2` (**EXACT MATCH PASS**).
  - Prevention program (`test/01_unit/compiler/mir/tuple_slot_struct_copy_prevention_spec.spl` body):
    - `$S2_FINAL native-build --backend llvm`: `01 12 13 204 1|77 30 78 31 a1 b2 1 60|88` (**EXACT MATCH PASS**).
    - `$S2_FINAL run`: `01 12 13 204 1|77 30 78 31 a1 b2 1 60|88` (**EXACT MATCH PASS**).

## Honest Stage-2 Receipt Refresh (Kept `verification_pending`)

### 3. `file_worker_sweep_deletes_folder_claimed_after_recheck_2026-12-31` (P3) — **HELD `verification_pending`**
- Re-verified `test/01_unit/compiler/driver/native_file_worker_inc_sweep_claim_spec.spl` **7/7 PASS** (`RC=0`, 19.8s) on fresh `8fedc93781` seed (`7e38d902...`), and confirmed `_sweep_stale_inc_dirs_at_v1`, `_inc_remove_output_dir_v1`, and `_inc_give_back_v1` are linked in admitted Stage-2 (`8aa384eb...`). Held `verification_pending` until a released compiler exercises the live multi-worker incremental sweep path.
