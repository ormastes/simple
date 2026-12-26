# Full Bootstrap Phase 1 Evidence (`release/1.0.0`, `linux_aarch64`)

**Date:** 2026-12-26
**Host:** `spark-f0ce` (`aarch64-unknown-linux-gnu`, 20 cores, 121 GiB RAM, LLVM 23.1.0)
**Build Mode:** Strict `file -> obj` (`SIMPLE_FILE_WORKERS=1`, stripped `SIMPLE_ALLOW_PHASED_DEBUG_BUILD`, `SIMPLE_HIR_SHARDING`, `SIMPLE_MIR_SHARDING`)
**Source SHA:** `2da81aa61e2ef3f9caf95efcdcc0b92c3433eda5` (includes PR #21164, PR #21176, PR #21180, PR #21228)
**Producer Path:** `/home/yoon/dev/simple-rel100-boot/build/bootstrap/pinned-src/pinned-2da81aa61e2e/src/compiler_rust/target/bootstrap.generations/40947487a917f8b35102fb47c98d83ca6b6bd9dcea8124d5257551a1aeeac712-fb6cbcb090802cf4c53b55cb513ed50e4209c57f33a9ca5637cf67c82130405d/simple`
**Producer SHA-256:** `1e9877df729045c58a7b254d57ae83d6c665418701ef2402b9d2613d31eba72d`

---

## 1. Phase-1 Seed Build & Hello World Native Smoke

- `sh scripts/bootstrap/phase1.shs --backend=llvm --cargo-features=llvm --jobs=16 --output=$PRIV/out`:
  - `VERDICT — PREPARED: stage=seed exit=0 signal=none reason=stop-after-seed; tests-and-pure-stages-pending` (5m46s: `cargo-build-or-skip` 279s, `bootstrap-preflight` 41s)
- Real in-checkout Hello World native-build (`examples/01_getting_started/hello_native.spl` -> `$PRIV/tmp/p1_hello`, strict `file -> obj`, `--runtime-bundle core-c-bootstrap`):
  - `Build complete: 1 compiled, 0 cached, 0 failed` (6.8s link, 54 KB)
  - Executed `$PRIV/tmp/p1_hello`: stdout `Hello World`, `HELLO_RC=0`.

---

## 2. Bucket-A Spec Verifications (All Run Sequentially with `--no-session-daemon`, `SIMPLE_LIB=src`)

| Spec | Result | Notes |
|------|--------|-------|
| `test/01_unit/compiler/seed_wave1/optional_bool_condition_reproducer_spec.spl` | **1/1 PASS** | `optional_bool_condition_is_presence_when_compiled_2026-12-23` |
| `test/01_unit/compiler/seed_wave1/optional_bool_condition_prevention_spec.spl` | **2/2 PASS** | `optional_bool_condition_is_presence_when_compiled_2026-12-23` |
| `test/01_unit/compiler/seed_wave1/imported_builtin_name_reproducer_spec.spl` | **1/1 PASS** | Fixed unescaped `\{...\}` interpolation in spec |
| `test/01_unit/compiler/seed_wave1/imported_builtin_name_prevention_spec.spl` | **1/1 PASS** | Fixed unescaped `\{...\}` interpolation in spec |
| `test/01_unit/compiler/seed_wave1/native_module_init_once_reproducer_spec.spl` | **1/1 PASS** | Fixed unescaped `use mod_a.\{A\}` / `\{A\}` interpolation in spec |
| `test/01_unit/compiler/seed_wave1/native_module_init_once_prevention_spec.spl` | **1/1 PASS** | Fixed unescaped `use ...\{...\}` interpolation in spec |
| `test/01_unit/compiler/seed_wave1/imported_untyped_val_reproducer_spec.spl` | **1/1 PASS** | Fixed unescaped `use vals.\{WORD\}` / `\{WORD\}` interpolation in spec |
| `test/01_unit/compiler/seed_wave1/imported_untyped_val_prevention_spec.spl` | **1/1 PASS** | Fixed unescaped `\{...\}` interpolation in spec |
| `test/01_unit/compiler/seed_wave1/seed_extern_exit_reproducer_spec.spl` | **1/1 PASS** | Already closed upstream |
| `test/01_unit/compiler/seed_wave1/seed_extern_exit_prevention_spec.spl` | **1/1 PASS** | Already closed upstream |
| `test/01_unit/compiler/driver_wave1/native_file_worker_mcdc_streaming_repro_spec.spl` | **2/2 PASS** | Stage-2 native `time.spl` still required before closing |
| `test/01_unit/compiler/driver_wave1/native_file_worker_mcdc_streaming_prevention_spec.spl` | **4/4 PASS** | Stage-2 native `time.spl` still required before closing |
| `test/01_unit/scripts/boot_wave1/rss_static_ceiling_52gib_repro_spec.spl` | **1/1 PASS** | `rss_static_ceiling_52gib_request_2026-11-14` |
| `test/01_unit/scripts/boot_wave1/rss_static_ceiling_52gib_prevention_spec.spl` | **1/1 PASS** | `rss_static_ceiling_52gib_request_2026-11-14` |
| `sh scripts/bootstrap/lib/tree-rss-policy.shs --selftest` | **134/134 PASS** | `BOOTSTRAP_TREE_RSS_STATIC_CEILING_KIB=58720256` (56 GiB >= 52 GiB) |
| `test/02_integration/compiler/bootstrap_intensive_spec.spl` | **36/36 PASS** | `bootstrap_intensive_acceptance_harness_fabricated_evidence_2026-12-01` |
| `test/01_unit/scripts/boot_wave1/bootstrap_intensive_no_fabricated_prevention_spec.spl` | **1/1 PASS** | Verifies 36 `it "` blocks and 0 placeholder/stub lines |
| `test/01_unit/compiler/backend/selfhost_plain_fn_receiver_reproducer_spec.spl` | **1/1 PASS** | `todo:1501` |
| `test/01_unit/compiler/backend/selfhost_plain_fn_receiver_prevention_spec.spl` | **6/6 PASS** | `todo:1501` |
| `test/01_unit/compiler/driver/hir_unit_fallback_import_reuse_spec.spl` | **16/16 PASS** | `todo:1521` (closure deferred to Phase 2) |
| `test/01_unit/lib/common/dict_struct_key_structural_identity_spec.spl` | **6/6 PASS** | `todo:1221` (closure deferred to Phase 2) |

---

## 3. Direct Seed Native Probes (`SIMPLE_NATIVE_BUILD_RUST=1`, `2da81aa61e2`)

- `native_module_init_once`: compiled 2 modules (3.1s link), ran -> `INIT_A` / `A=7`.
- `native_module_init_once` topological order (`zzz` before `aaa`): compiled 3 modules (3.4s link), ran -> `INIT_Z` / `INIT_A_10` / `A=11`.
- `imported_untyped_val`: compiled 2 modules (3.5s link), ran -> `WORD=42`.
- `entry_file_reexported_name`: compiled 2 modules (3.6s link), ran -> `REEXP=99`.
- `imported_builtin_name`: compiled 2 modules (3.7s link), ran -> `40` / `40`.

---

## 4. Closure & Deferral Summary

### Closed in Tracking PR #1 (6 bugs)
1. `optional_bool_condition_is_presence_when_compiled_2026-12-23`
2. `imported_function_loses_to_seed_name_list_2026-12-25`
3. `seed_native_module_initializers_run_twice_2026-12-25`
4. `seed_native_imported_untyped_val_read_as_any_2026-12-25`
5. `bootstrap_intensive_acceptance_harness_fabricated_evidence_2026-12-01`
6. `rss_static_ceiling_52gib_request_2026-11-14`

### Already Closed Upstream (2 bugs)
- `entry_file_reexported_name_not_visible_to_own_calls_2026-12-24`
- `seed_built_simple_core_rt_exit_calls_itself_2026-12-25`

### Deferred to Phase 2 / Stage 2 Verification
- `native_file_worker_refuses_mcdc_streaming_2026-12-24` (Phase-1 unit specs 2/2, 4/4 PASS receipt recorded; stays `verification_pending` pending `crit_fw_mcdc_stage2_native` on `time.spl`)
- `seed_coalesce_local_optional_type_context_2026-12-23`
- `native_build_one_worker_pool_oom_14_modules_6gb_2026-12-16` / `todo:1484`
- `seed_efa9a1b_native_build_threads2_oom_6gb_2026-12-15`
- `todo:1468`, `todo:1521`, `todo:1221`, `todo:1501` (tracking DB row closure batched cleanly in Tracking PR #2)
