# Wave 5F-5 Verification Evidence: Memory Budget & Seed Closure Specs (2026-12-29)

- **Worktree / Branch:** `work/close-3-vp-memory-and-seed-specs-wave5f5-20261229` (base `982673a352`)
- **Host:** `linux_x86_64` (every Simple invocation wrapped sequentially in `systemd-run --user --scope -p MemoryMax=6G` or `MemoryMax=5G`; zero `cargo build`, zero edits under `src/`)
- **Binaries verified by `sha256sum`:**
  - Admitted Stage-2 `rc.86` (`simple-bootstrap-1.0.0-rc.86-linux-x86_64/bin/simple-runtime`):
    - `source_sha`: `4c7b648b53d18a2c19e631a76b28204191ebf08c`
    - `sha256`: `0314897dd5bc847f11696cc7af0ca54b3c6daad219ca74337dae3b35b9f06930`
  - Fresh local Rust seed (`fresh-seed-bin/simple`):
    - `source_sha`: `7ceca7d5543f57c0c3ddada936494fdb983cd3fe`
    - `sha256`: `bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`

## Summary Verdict

All **3** `verification_pending` bugs passed live verification with distinct, discriminating reproducer and prevention `*_spec.spl` files and were **CLOSED (`fixed`)** under `tracking_policy_v2`:

| Bug ID | Severity | Prior Status | New Status | Reproducer Spec | Prevention Spec |
|---|---|---|---|---|---|
| `interpreter_copyout_specs_near_6gb_2026-12-15` | P2 | `verification_pending` | `closed` | `test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl` | `test/01_unit/compiler/backend/interpreter_copyout_rss_budget_prevention_spec.spl` |
| `seed_extern_drift_test_five_unregistered_2026-12-23` | P3 | `verification_pending` | `closed` | `test/01_unit/compiler/seed/seed_extern_unwrap_or_self_repro_spec.spl` | `test/01_unit/compiler/seed/seed_extern_drift_registry_prevention_spec.spl` |
| `seed_dict_scope_read_tests_fail_under_parallel_test_threads_2026-12-23` | P3 | `verification_pending` | `closed` | `test/01_unit/compiler/seed/seed_dict_scope_read_contract_repro_spec.spl` | `test/01_unit/compiler/seed/seed_dict_scope_read_isolation_prevention_spec.spl` |

---

## 1. `interpreter_copyout_specs_near_6gb_2026-12-15` (P2) — CLOSED

### Direct Stage-2 `rc.86` Measurements (`MemoryMax=6G`, `/usr/bin/time -v`)

1. **`test/01_unit/compiler/backend/interpreter_transfer_err_exit_spec.spl`** (`crit_transfer_err_exit_s2`):
   - Command: `systemd-run --user --scope -p MemoryMax=6G -- env SIMPLE_LIB=src SIMPLE_BIN=$RC86 /usr/bin/time -v $RC86 run test/01_unit/compiler/backend/interpreter_transfer_err_exit_spec.spl`
   - Result: **2/2 PASS**, `exit=0`, wall `1:14.33` (`74.33s`), max RSS **`2254440 KiB`** (~2.15 GiB; budget `6291456 KiB` = 6 GiB; down from `5752872 KiB` and Dec-19 `8034536 KiB`), zero `E-SFFI-TIME-003`.
   - Verdict line: `SPEC FILE VERDICT: test/01_unit/compiler/backend/interpreter_transfer_err_exit_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 in_development=0 blocked=0 dropped=0`
2. **`test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl`** (`crit_mut_param_copyout_s2`):
   - Command: `systemd-run --user --scope -p MemoryMax=6G -- env SIMPLE_LIB=src SIMPLE_BIN=$RC86 /usr/bin/time -v $RC86 run test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl`
   - Result: **62/62 PASS**, `exit=0`, wall `0:59.55` (`59.55s`), max RSS **`1866400 KiB`** (~1.78 GiB; budget `6291456 KiB` = 6 GiB; down from `5836656 KiB` and Dec-19 `8034764 KiB`), zero `E-SFFI-TIME-003`.
   - Verdict line: `SPEC FILE VERDICT: test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl outcome=OK declared>=62 executed=62 passed=62 failed=0 in_development=0 blocked=0 dropped=0`
3. **`test/01_unit/compiler/backend/interpreter_copyout_rss_budget_prevention_spec.spl`** (`crit_rss_budget_prev`, satisfies `blk_r3c_memory_check_20261225`):
   - Command (Stage-2 `rc.86` with `SIMPLE_STAGE2_BIN=$RC86`): `systemd-run --user --scope -p MemoryMax=6G -- env SIMPLE_LIB=src SIMPLE_STAGE2_BIN=$RC86 SIMPLE_BIN=$RC86 /usr/bin/time -v $RC86 run test/01_unit/compiler/backend/interpreter_copyout_rss_budget_prevention_spec.spl`
   - Result: **3/3 PASS**, `exit=0`, wall `1:55.50` (`115.50s`), outer max RSS **`1587588 KiB`** (~1.51 GiB). Spawns `/usr/bin/env SIMPLE_LIB=src SIMPLE_BIN=$RC86 /usr/bin/time -v $RC86 run test/01_unit/compiler/backend/interpreter_transfer_err_exit_spec.spl`, parses `Maximum resident set size (kbytes): N`, asserts `rc == 0`, zero `E-SFFI-TIME-003`, `outcome=OK`, `passed=2 failed=0`, `N > 0`, and `N <= 6291456`, plus discriminating unit tests asserting `6291457 > 6291456` and `8034536 > 6291456` fail the budget and neither copy-out spec imports `compiler.` in-process.
   - Also verified on fresh Rust seed (`test --no-db --mode=interpreter`, `MemoryMax=5G`) in three explicit modes: (a) with `SIMPLE_STAGE2_BIN=$RC86`: **3/3 PASS** (live Stage-2 RSS measured); (b) with compiler env unset and no local `bin/` binary: **2/2 PASS, 1 SKIPPED** (honest `skip(...)`, zero vacuous fallback); (c) with `SIMPLE_STAGE2_BIN=/nonexistent/stage2`: **2 passed, 1 FAILED** (explicit fail-closed on missing path).
   - Historical Dec-19 receipt `c1_20261219_s2_direct_run_fail` retained in `bug_acceptance_receipts` and transitioned `fail` -> `stale` (superseded by `w5f5_20261229_s2_rc86_copyout_62`); blocker `blk_r3c_memory_check_20261225` cleared.

---

## 2. `seed_extern_drift_test_five_unregistered_2026-12-23` (P3) — CLOSED

### Live Verification (`MemoryMax=5G`, fresh local seed `bb5668539aaa...`)

1. **`test/01_unit/compiler/seed/seed_extern_unwrap_or_self_repro_spec.spl`** (`crit_seed_unwrap_or_self_repro`):
   - Directly declares `extern fn rt_unwrap_or_self(value: any) -> any` and exercises builtin `Some(42)`, `Some("hi")`, `None` (`nil`), plain scalars (`99`, `"raw"`), and user-defined enum `LocalMaybe.Some(7)` (returned unchanged) in the seed interpreter.
   - Result: **3/3 PASS** (`SPEC FILE VERDICT: ... outcome=OK declared>=3 executed=3 passed=3 failed=0`).
2. **`test/01_unit/compiler/seed/seed_extern_drift_registry_prevention_spec.spl`** (`crit_seed_extern_drift_prev`):
   - Verifies `rt_unwrap_or_self` is registered in `src/compiler_rust/compiler/src/interpreter_extern/mod.rs` (`enum_sffi::rt_unwrap_or_self_fn`) and absent from `ALLOWED_KNOWN_GAPS`, all four native-only BDD runner externs (`rt_bdd_describe_start_rv`, `rt_bdd_describe_end`, `rt_bdd_it_start_rv`, `rt_bdd_it_end`) remain explicitly documented in `ALLOWED_KNOWN_GAPS` with rationale in `extern_drift_tests.rs`, and the drift-guard test remains active.
   - Result: **3/3 PASS** (`SPEC FILE VERDICT: ... outcome=OK declared>=3 executed=3 passed=3 failed=0`).
3. **Corroborating Rust unit test receipt** (`crit_rust_extern_drift_4`):
   - W20-B (`linux_aarch64`, `source_sha=8dd3226e444d1a893b0db4dc0807d52f15182874`): `extern_drift_tests` **4/4 PASS** in `0.93s`.

---

## 3. `seed_dict_scope_read_tests_fail_under_parallel_test_threads_2026-12-23` (P3) — CLOSED

### Live Verification (`MemoryMax=5G`, fresh local seed `bb5668539aaa...`)

1. **`test/01_unit/compiler/seed/seed_dict_scope_read_contract_repro_spec.spl`** (`crit_seed_dict_scope_read_repro`):
   - Exercises `rt_dict_new` + `rt_dict_scope_read_{bound,owner,epoch,meta,slot}_v1` live on the seed interpreter (valid admission, version=3, len=0, positive capacity/backing, empty slot 0), verifies `-1` fail-closed refusal on forged handle (`0x1005`), under-fuel (`0`, `fuel - 1`), wrong owner, stale epoch, and out-of-bounds slot, and verifies `DictScopeReadV1.create` returns `Err(DictScopeReadErrorV1.Unavailable)` on rich interpreter `Dict<text, i64>` and maps `-2`/`-1` to `Busy`/`Stale`.
   - Result: **3/3 PASS** (`SPEC FILE VERDICT: ... outcome=OK declared>=3 executed=3 passed=3 failed=0`).
2. **`test/01_unit/compiler/seed/seed_dict_scope_read_isolation_prevention_spec.spl`** (`crit_seed_dict_scope_read_prev`):
   - Verifies all 3 `#[test]` functions in `src/compiler_rust/compiler/src/interpreter_extern/sffi_dict_scope_read_tests.rs` execute inside `crate::test_helpers::in_isolated_test_process` with 1-to-1 parity (`3 == 3`) and `sffi_dict.rs` keeps fail-closed scalar/rich-dict guards returning `-1`.
   - Result: **3/3 PASS** (`SPEC FILE VERDICT: ... outcome=OK declared>=3 executed=3 passed=3 failed=0`).
3. **Corroborating Rust parallel-thread receipt** (`crit_rust_scope_read_parallel_5`):
   - W20-B (`linux_aarch64`, `source_sha=8dd3226e444d1a893b0db4dc0807d52f15182874`): `scope_read_tests` **3/3 PASS** serially (`0.04s`) and **5/5** parallel `RUST_TEST_THREADS=16` runs of `interpreter_extern` with 0 `scope_read` failures.
