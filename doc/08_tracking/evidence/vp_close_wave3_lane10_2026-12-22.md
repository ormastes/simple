# Wave 3 Lane 10 — `verification_pending` Bug Closure & Verification Evidence (2026-12-22)

- **Base SHA (`origin/release/1.0.0`):** `dfbc125a68bad49a25aba982fc9b8ca63d49ef7e` (post-`#19647`)
- **Host:** Linux `aarch64` (`MemoryMax=4G -p MemorySwapMax=0` per `simple` invocation)
- **Stage 2 (`rc-1.0.0-rc.78` `linux-aarch64` `PHASE=1`):** `bin/simple-runtime` SHA-256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08` (`compile <src> --format=native --backend=cranelift -o <out>`)
- **Local Rust seed (`bin/simple`):** SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`

## Summary

| Bug ID | Sev | Outcome | Key Evidence |
|---|---|---|---|
| `pool_submit_integer_callable_crash_2026-12-22` | P3 | **closed** | Landed fix `615aede38cb` guards both C pool owners (`src/runtime/runtime_pool.c`, `src/runtime/runtime_thread.c`; the Rust runtime links `runtime_pool.c`) via `spl_native_callable_shape` in `src/runtime/rt_native_code_probe_private.h`. Verified `sh scripts/check/check-rt-pool-characterization.shs` PASS (Lane A 6325/0, Lane B 6316/0; 12641 checks total, `POOL_CHAR_RC=0`), `test/01_unit/lib/nogc_sync_mut/concurrent/rejected_spawn_reporting_spec.spl` 3/3 PASS (`REJ_SPAWN_RC=0`), and new `test/01_unit/runtime/pool_callable_shape_prevention_spec.spl` 2/2 PASS (`PCSP_RC=0`, `direct-env-runtime-guard` PASS). |
| `bootstrap_phase_c_cranelift_argv_missing_runtime_bundle_2026_12_11` | P2 | held (`verification_pending`) | `scripts/bootstrap/phase-c-backend-commands.shs:359,630` pass `--runtime-bundle core-c-bootstrap` on argv. `test/01_unit/compiler/driver/build_mode_resolver_spec.spl` 6/6 PASS and `test/03_system/app/compiler/feature/simple_native_build_modes_spec.spl` 4/4 PASS on seed. Held because `stage=bootstrap` full phase 1–5 rerun remains pending. |
| `no_direct_rt_frozen_baseline_exceeded_2026-11-30` | P3 | held (`verification_pending`) | `NO_DIRECT_RT_SELFTEST_CHILD=1 sh scripts/check/check-no-direct-rt.shs --roots src --rev HEAD` FAIL (`NDR_RC=1`): `forbidden_product=6535` exceeds frozen `6290` baseline (`scanned_files=21737`, `direct_total=14098`, `allowed_provider=7563`, `extern_decls=6895`). |
| `stage2_nvfs_posix_driver_dbfs_namespace_and_lambda_slot_mir_2026-12-17` | P1 | held (`verification_pending`) | Seed `test/01_unit/lib/nogc_sync_mut/fs_driver/nvfs_posix_driver_mir_repro_spec.spl` 2/2 PASS and `nvfs_posix_driver_mir_prevention_spec.spl` 2/2 PASS. `rc.78` Cranelift `nvfs_probe.spl` lowered HIR 112/112 (0 errors, `stores=106, refused=0`) in 60s then timed out at 90s (`COMPILE_RC=124`). Retains `blk_stage2_nvfs_112mod_timeout`. |

## Exact Commands Run

- `timeout 120 sh scripts/check/check-rt-pool-characterization.shs`: `POOL_CHAR_RC=0` (lane A `PASS: 6325 checks, 0 failures`; lane B `PASS: 6316 checks, 0 failures`)
- Seed interpreter specs (`SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 90 bin/simple test <spec> --mode=interpreter`):
  - `test/01_unit/lib/nogc_sync_mut/concurrent/rejected_spawn_reporting_spec.spl`: 3/3 PASS (`RC=0`)
  - `test/01_unit/runtime/pool_callable_shape_prevention_spec.spl`: 2/2 PASS (`RC=0`)
  - `test/01_unit/compiler/driver/build_mode_resolver_spec.spl`: 6/6 PASS (`RC=0`)
  - `test/03_system/app/compiler/feature/simple_native_build_modes_spec.spl`: 4/4 PASS (`RC=0`)
  - `test/01_unit/lib/nogc_sync_mut/fs_driver/nvfs_posix_driver_mir_repro_spec.spl`: 2/2 PASS (`RC=0`)
  - `test/01_unit/lib/nogc_sync_mut/fs_driver/nvfs_posix_driver_mir_prevention_spec.spl`: 2/2 PASS (`RC=0`)
- `rc.78` Cranelift probe: `nvfs_probe.spl` -> HIR 112/112 (0 errors, `stores=106, refused=0`, 60s), then `NVFS_RC78_COMPILE_RC=124` (90s timeout)
- Shell gates & audits:
  - `timeout 60 env NO_DIRECT_RT_SELFTEST_CHILD=1 sh scripts/check/check-no-direct-rt.shs --roots src --rev HEAD`: `NDR_RC=1` (`forbidden_product=6535 > 6290`)
  - `sh scripts/audit/direct-env-runtime-guard.shs --working`: `STATUS: PASS`
