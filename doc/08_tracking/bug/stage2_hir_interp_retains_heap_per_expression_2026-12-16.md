# Stage 2 HIR Interpreter Retains Heap Per Evaluated Expression

- **Date:** 2026-12-16
- **Status:** OPEN (P2)
- **Shard:** `doc/08_tracking/bug/db/stage2_hir_interp_retains_heap_per_expression_2026-12-16.sdn`
- **Owner / Location:** `src/compiler/70.backend/backend/env.spl:78`

## Summary

Self-hosted Stage 2 `run` (HIR interpreter) retains heap per non-scalar evaluated expression/statement and never frees it in no-GC native mode. Differential measurements remain constant per iteration regardless of array length or class allocations.

## Empirical ARM64 Verification (2026-12-18, `carbon-p2w6`)

Re-confirmed on `linux_aarch64` with Stage-2 `9320c88e` (`9320c88e3cd669a122f60fbd997181413d225cc8eec8faaf191cf55b0a6729ce`):

- `test/fixtures/stage2_interp_retention/scalar_loop_32000.spl`: `414,424 KiB` Max RSS (`2.71s`)
- `test/fixtures/stage2_interp_retention/index_store_32000.spl`: `981,968 KiB` Max RSS (`5.47s`)
- `test/fixtures/stage2_interp_retention/call_32000.spl`: `1,816,544 KiB` Max RSS (`7.80s`)

Remains **OPEN** (`confidence=candidate` until heap profiler attribution isolates retained chunks and interpreter arena/by-reference lowering eliminates per-step retention).
