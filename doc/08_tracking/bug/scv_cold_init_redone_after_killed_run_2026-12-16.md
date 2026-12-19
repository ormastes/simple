# SCV cold init (>300 s) redone from scratch when prior run was killed before publishing

- **ID:** `scv_cold_init_redone_after_killed_run_2026-12-16`
- **Severity:** P2
- **Status:** CLOSED
- **Owner:** `src/app/compiler_entrypoint/inventory_cold_checkpoint.spl`, `src/app/compiler_entrypoint/inventory_events.spl`, `src/app/compiler_entrypoint/inventory_scratch.spl`

## Root Cause & Fix Summary

SCV cold source-inventory initialization canonicalizes and hashes ~60k tracked/untracked source paths (>300 s on a full checkout), and previously persisted nothing until final `CURRENT` publication. When a startup run was killed mid-scan (client timeout or reaper), the next run repeated the entire scan from zero. PR #17789 (`c60d4b8e371`, `b8b035f5887`) and PR #17808 (`322a7d4b62f`) stream bounded sealed chunks (`simple-scv-cold-checkpoint-v1`) bound to the producing compiler executable SHA-256 (`cold_checkpoint_producer_v1()`), reusing events only on exact `identity + byte_count + content_digest` match, failing closed to recomputation on corruption/mismatch, and clearing chunks upon cold-init publication.

## 2026-12-19 Verification & Closure (L1-ci-scripts, `linux_aarch64_thor`)

- **Status:** `CLOSED` (`disposition=fixed` at `5e148303bae56e4b7d2a67a10274367f72cb6ee9`, host Git `2.43.0`).
- `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test test/01_unit/app/compiler_entrypoint/inventory_cold_checkpoint_spec.spl --mode=interpreter`: `4 total, 4 passed, 0 failed` (`rc=0`).
- `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test test/01_unit/app/compiler_entrypoint/inventory_cold_checkpoint_refresh_spec.spl --mode=interpreter`: `3 total, 3 passed, 0 failed` (`rc=0`, proving end-to-end `compiler_inventory_file_event_cost_v1` + `compiler_inventory_refresh_traced_v1(..., cold_init=true)` killed-run checkpoint reuse, byte-identical published inventory digest/generation, fail-closed recomputation on post-kill source edit, and automatic `cold-checkpoint/` cleanup without Git >= 2.44 or native binary dependency).
