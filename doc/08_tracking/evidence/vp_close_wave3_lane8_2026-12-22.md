# Wave 3 Lane 8 — `verification_pending` Bug Closure & Verification Evidence (2026-12-22)

- **Base SHA (`origin/release/1.0.0`):** `1b89840ab2e5d2e373de1e1e45f83f45f0aa0df8` (post-`#19642`)
- **Host:** Linux `aarch64` (`MemoryMax=4G -p MemorySwapMax=0` per `simple` invocation)
- **Stage 2 (`rc-1.0.0-rc.78` `linux-aarch64` `PHASE=1`):** `bin/simple-runtime` SHA-256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08` (`compile <src> --format=native --backend=cranelift -o <out>`)
- **Local Rust seed (`bin/simple`):** SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`

## Summary

| Bug ID | Sev | Outcome | Key Evidence |
|---|---|---|---|
| `compiler_driver_v1_bootstrap_activation_blocked_on_callable_loader_2026-08-14` | P2 | held (`verification_pending`) | Zero `bug_blockers`, zero `fail` receipts. Both `all_required_routes` criteria PASS on both `windows_x86_64` (2026-12-18) and `linux_aarch64` (2026-12-22): `test/01_unit/app/cli/bootstrap_driver_provider_client_v1_spec.spl` 9/9 PASS, `test/01_unit/app/cli/cli_compile_driver_provider_wiring_spec.spl` 3/3 PASS. Additional verification: `test/01_unit/app/cli/native_build_bootstrap_lane_contract_spec.spl` 8/8 PASS, `test/01_unit/compiler/driver_provider_v1_spec.spl` 4/4 PASS (prior Dec 8 3/4 visibility failure resolved). Held because `tracking close --dry-run` returned `refused_wrong_route` (`expected stage 'bootstrap', got 'seed'`); awaiting bootstrap-stage receipts. |
| `native_optional_array_pattern_binder_i64_2026_10_21` | P2 | **closed** | Zero `@workaround` tags in `src/`. `rc.78` Cranelift ARM64 ELF `test/fixtures/compiler/n88b_native_producer_idioms_native.spl` PASS (`COMPILE_RC=0`, `UNIT_OK`, `SOME_7_-1`, `WRITEBACK_5_1`, `BINDER_6_0`, `NARROW_3_-1`, `RUN_RC=0`, `3.18s`); unannotated `if val items = m: for x in items:` probe PASS (`N88B_UNANN_PASS sum=60`, `N88B_UNANN_RC=0`, `0.54s`). Specs: `test/01_unit/compiler/80.driver/n88b_native_workaround_shapes_spec.spl` 8/8 PASS, `test/01_unit/compiler/50.mir/for_in_optional_array_payload_binder_spec.spl` 1/1 PASS. |
| `native_generic_future_await_refused_2026-11-29` | P2 | held (`verification_pending`) | `native_generic_future_await_prevention_spec.spl` 3/3 PASS, `driver_stage_async_v1_spec.spl` 5/5 PASS. Held for `crit_native_stage2_ab_parity` (pure-Simple compiler A/B parity across the 3 seams). |
| `unresolved_type_declared_nowhere_family_2026-08-01` | P2 | held (`verification_pending`) | Held pending post-fix `list<i64>` native verification, `take_unit` Unit-arg LLVM ABI question, and `usize`/`isize` owner decision. |
| `os_crypto_native_failures_2026_10_31` | P1 | held (`verification_pending`) | `rc.78` Cranelift compile of `test/fixtures/devhub/native_os_crypto_kat/main.spl` timed out at 90s (`COMPILE_RC=124`, 8 uncached modules). Still held on `windows_native_run`. |
| `native_xxh3_40x_slower_than_runtime_perf_2026-10-27` | P2 | held (`verification_pending`) | Held pending native XXH3 benchmark parity confirmation against runtime. |

## Exact Commands Run

- `rc.78` Cranelift probes (`SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 90 $RC78 compile <src> --format=native --backend=cranelift -o <out> && <out>`):
  - `test/fixtures/compiler/n88b_native_producer_idioms_native.spl`: `COMPILE_RC=0`, `RUN_RC=0` (`3.18s`), stdout `UNIT_OK\nSOME_7_-1\nWRITEBACK_5_1\nBINDER_6_0\nNARROW_3_-1`
  - `n88b_unannotated.spl`: `COMPILE_RC=0`, `N88B_UNANN_RC=0` (`0.54s`), stdout `N88B_UNANN_PASS sum=60`
  - `test/fixtures/devhub/native_os_crypto_kat/main.spl`: `COMPILE_RC=124` (90s timeout in Cranelift codegen, 8 uncached modules)
- Seed interpreter specs (`SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 90 bin/simple test <spec> --mode=interpreter`):
  - `test/01_unit/app/cli/bootstrap_driver_provider_client_v1_spec.spl`: 9/9 PASS
  - `test/01_unit/app/cli/cli_compile_driver_provider_wiring_spec.spl`: 3/3 PASS
  - `test/01_unit/app/cli/native_build_bootstrap_lane_contract_spec.spl`: 8/8 PASS
  - `test/01_unit/compiler/driver_provider_v1_spec.spl`: 4/4 PASS
  - `test/01_unit/compiler/80.driver/n88b_native_workaround_shapes_spec.spl`: 8/8 PASS
  - `test/01_unit/compiler/50.mir/for_in_optional_array_payload_binder_spec.spl`: 1/1 PASS
  - `test/01_unit/compiler/driver/native_generic_future_await_prevention_spec.spl`: 3/3 PASS
  - `test/01_unit/compiler/driver/driver_stage_async_v1_spec.spl`: 5/5 PASS
