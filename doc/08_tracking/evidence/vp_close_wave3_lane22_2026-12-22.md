# Wave 3 Lane 22 — Rebuilt-Seed Verification & Phase 1 Monitor Closure (2026-12-22)

- **Host:** `linux_aarch64`
- **Base SHA:** `13546b768bf7cd17192512c0e11821cae1457d07`
- **Rebuilt Rust seed (`--release --features llvm`, LLVM 23.1.0):** `sha256:0d70d49f5c74c703ebbae4876e27c2fdb6677a657c31554021d049de8d7cd91f`

## Closed (1 bug — P1)

### `phase1_test_monitor_session_escape_2026_10_05` (P1, `configuration_specific` / `toolchain.bootstrap_seed` / `reviewed`)
- **Disposition:** `fixed` -> `closed` (`tracking close --dry-run`: `verdict: allowed_route_complete`, `DRY_RC=0`).
- **Evidence:**
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml --release -p simple-driver --bin simple bootstrap_session -j 2 -- --test-threads=1`: **3 passed, 0 failed** (`0.01s`).
  - `scripts/bootstrap/tests/phase1-test-managed-session-test.shs`: **PASS** (`admitted managed session retained positive seed test enumeration`).
  - Guarded bootstrap run of `test/01_unit/compiler/bootstrap/phase1_test_monitor_session_escape_source_contract_spec.spl` (`SIMPLE_BOOTSTRAP=1 SIMPLE_TEST_RUNNER_RUST=1`, `scripts/resource/process-tree-rss-watchdog.pl`): **2 passed, 0 failed**, `status=complete`, `exit_status=0`, `peak_rss_kib=140340`, `session_checks=10`, `session_helper_integrity=verified`, `unexpected_session_pids=` empty.
  - Guarded bootstrap run of `test/01_unit/compiler/bootstrap/bootstrap_managed_session_admission_prevention_spec.spl`: **4 passed, 0 failed**, `status=complete`, `exit_status=0`, `peak_rss_kib=140236`, `session_checks=7`, `session_helper_integrity=verified`, `unexpected_session_pids=` empty.
  - Guarded whole-tree Phase 1 discovery (`test/01_unit --list --format json --no-db --no-cache`): `status=complete`, `exit_status=0`, `total_listed=186551`, `peak_rss_kib=221736`, `session_checks=73`, `session_helper_integrity=verified`, `unexpected_session_pids=` empty.
  - Guarded sequential multi-spec exec (`test/01_unit/compiler/seed --sequential --no-db --no-cache`): **5 files, 12 passed, 0 failed**, `status=complete`, `exit_status=0`, `peak_rss_kib=205264`, `session_checks=36`, `session_helper_integrity=verified`, `unexpected_session_pids=` empty.
  - Unconstrained 20-thread parallel burst over `test/01_unit/compiler/bootstrap` hit `rss-measurement-failed` (`exit_status=89`, `peak_rss_kib=5249596`) and `rss-cap-exceeded` (`exit_status=88`, `peak_rss_kib=5957412`) under the 5.8 GiB cap, while still reporting `session_checks=574` / `712`, `session_helper_integrity=verified`, and `unexpected_session_pids=` empty (zero monitor escape).
- **Close evidence:** `reproducer=test/01_unit/compiler/bootstrap/phase1_test_monitor_session_escape_source_contract_spec.spl`, `prevention=test/01_unit/compiler/bootstrap/bootstrap_managed_session_admission_prevention_spec.spl`.

## Held Honestly at `verification_pending`

| Bug | Severity | Reason Held / Lane 22 Finding |
|---|---|---|
| `simple_compiler_lib_test_build_memory_2026-12-11` | P3 | Specs pass on rebuilt seed (`1/1`, `2/2`), `Cargo.toml` retains `debug = "line-tables-only"` and `incremental = false`, but cold `cargo --locked test -j1 -p simple-compiler --lib --no-run` with `CARGO_INCREMENTAL=0 CC=clang-23` under `MemoryMax=6G MemorySwapMax=0` timed out at `600s` (`RC=124`, `cgroup memory.peak=6442450944`, `max=996`, `oom=0`, `oom_kill=0`). Needs a longer cold measurement (`timeout >= 1200`) or further memory/profile reduction. |
| `isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12` | P0 | `check-rt-thread-owner-contract.shs` PASS (`45` core-C objects), `cargo test --release -p simple-runtime --lib isolated_thread` **25/25 PASS**, `thread_spawn_tagged_lambda_closure_abi_spec.spl` 4/4 PASS, but `blk_stage2_rt_thread_join_optional_decode` requires Stage-2/3 native rebuild; `test/01_unit/lib/nogc_async_mut/thread_spawn_with_args_native.spl` also fails seed HIR compile with `error[E1003]` comparing `i64?` with `i64`. |
| `compiled_free_len_call_wrong_value_2026-12-22` | P1 | `free_len_call_spec.spl` **6/6 PASS** on rebuilt seed; `hir_free_len_call.spl` passes interpreter/JIT (`simple compile` emits `.smf` data, not an executable); awaiting `stage=stage2` native verification. |
| `selfhosted_bare_sqrt_call_unresolved_2026-12-22` | P2 | `free_math_builtin_lowering_spec.spl` **7/7 PASS** on rebuilt seed; awaiting `stage=stage2` native verification. |
| `selfhosted_llvm_float_truncated_across_blocks_2026-12-22` | P1 | `llvm_float_slot_across_blocks_spec.spl` **8/8 PASS** on rebuilt seed; awaiting `stage=stage2` native verification. |
| `seed_array_option_local_memory_growth_2026-12-11` | P2 | `simple_core_option_release_local_spec.spl` **7/8 FAIL** on rebuilt seed (`semantic: unknown extern function: core_runtime_allocation_generation_ready_v1`); blocked on `blk_o1_b7_simple_core_and_platforms`. |
| `release_linux_seed_link_undefined_process_bridge_symbols_2026_11_08` | P1 | `bootstrap_process_bridge_build_rs_prevention_spec.spl` 3/3 and `bootstrap_process_bridge_unavailable_repro_spec.spl` 2/2 PASS; `Rust Bootstrap Multiplatform` CI run `51084997299` cancelled and `51085769431` still queued/in progress. |
| `process_session_enumeration_errors_report_empty_2026_11_15` | P1 | `process_owned_child_selfcheck.c` 0 failures and `process_session_enumeration_error_source_contract_spec.spl` 2/2 PASS; multi-platform macOS/FreeBSD/Windows blockers remain. |
| `compiler_driver_v1_bootstrap_activation_blocked_on_callable_loader_2026-08-14` | P2 | `stage=bootstrap` selector requires bootstrap-stage receipts (previously held in Wave 3 Lane 8). |
| `native_build_cold_init_admission_wall_386s_2026-11-07` | P2 | `execution=native`, `stage=stage2` selector requires Stage-2 cold-init `< 30 s` wall-time receipt. |
| `vhdl_manifest_selfhosted_test_runtime_misrouted_2026-08-12` | P3 | `tools-full-stage3-test` route requires tools-full Stage 3/4 `bin/simple test` binary. |

## Additional Rebuilt-Seed Checks
- `CC=clang-23 sh scripts/check/check-rt-thread-owner-contract.shs`: PASS (`closure slot: checked=52 failed=0`, `raw_worker_arg: ok seeds=1..4 checked=4983 failed=0`, `45` core-C objects).
- `cc -Wall -Wextra -Isrc/runtime src/runtime/test/process_owned_child_selfcheck.c src/runtime/runtime_process_tree.c`: PASS (`owned-child physical API: 0 failures`).
- `test/01_unit/compiler/bootstrap/seed_compiler_lib_test_build_memory_spec.spl`: 1/1 PASS.
- `test/01_unit/compiler/bootstrap/seed_compiler_lib_test_build_memory_prevention_spec.spl`: 2/2 PASS.
- `test/01_unit/compiler/jit/free_len_call_spec.spl`: 6/6 PASS.
- `test/01_unit/compiler/hir/free_math_builtin_lowering_spec.spl`: 7/7 PASS.
- `test/01_unit/compiler/backend/llvm_float_slot_across_blocks_spec.spl`: 8/8 PASS.
