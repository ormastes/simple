# MIR shard worker budget 16000000 kB serializes MIR below 26.7 GB tree budget

- **Date:** 2026-10-19
- **Severity:** P3
- **Status:** closed
- **Component:** `src/app/cli/native_build_main.spl`, `src/app/cli/file_worker_pool_refusal.spl`, `src/app/cli/shard_mem_clamp.spl`

## Symptom

An unmeasured flat `16000000` kB (`16 GB`) MIR shard worker budget admitted only a single MIR shard worker below a 26.7 GB tree budget when `SIMPLE_MIR_SHARDING=1`.

## Fix

Replaced the unmeasured flat 16 GB budget with closure-scaled MIR pricing (`file_worker_pool_mir_price_kb_v1`: `SHARD_MIR_WORKER_FLOOR_KB_V1 = 9000000` up to measured `SHARD_MIR_WORKER_KB_V1 = 26424115`, plus `file_worker_pool_mir_host_scaled_price_kb_v1` and `FILE_WORKER_UNIT_WORKER_KB_V1 = 6291456` for module-scoped unit workers). Regression coverage landed in commit `df83833a337` (`test/01_unit/app/cli/mir_shard_budget_admission_spec.spl`).

## Update 2026-11-29

Verified on Linux (`SIMPLE_LIB=src bin/simple test ... --mode=interpreter`):
- `test/01_unit/app/cli/mir_shard_budget_admission_spec.spl`: `2/2` passed (`outcome=OK`)
- `test/01_unit/app/cli/file_worker_pool_per_file_price_spec.spl`: `4/4` passed (`outcome=OK`)
- `test/01_unit/app/cli/file_worker_pool_host_key_price_spec.spl`: `4/4` passed (`outcome=OK`)
- `test/01_unit/app/cli/shard_mem_clamp_spec.spl`: `40/40` passed (`outcome=OK`)

Status updated to `closed` in `doc/08_tracking/bug/db/mir_shard_worker_budget_16gb_serializes_mir_2026-10-19.sdn`.
