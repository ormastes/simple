# Full-CLI Phase 3 root process exceeds 50G during HIR re-adoption

- **Date:** 2026-11-22
- **Status:** fix-implemented-verification-pending — `mir_shard_link_only_v1` (`900e31d960a`) skips Phase 2/3 HIR readoption in coordinator link workers and `722ac1e0c53`/`51d4f0bf563` cut retained IR/HIR residency; full 7005-module `compiler_cli_build` RSS verification pending.
- **Severity:** P1

## Symptom

The Phase 3 full-CLI build root process grows past 50G while adopting HIR from workers and is OOM-killed (rc=137).

## Evidence

Build f28 (Stage 2 integ27, release 263f49ab6c5, MemoryMax=50G, 10 cores) was killed at HIR adopt 3667/4139 modules. The root process alone passed 50G; peak for the unit was 50.0G. Two concurrent full-CLI builds therefore cannot share a 121G host.

## Repro

Full-CLI Phase 3 native-build under `MemoryMax=50G`; watch root RSS during HIR adoption.

## Workaround

Run one full-CLI build at a time with a MemoryMax above 50G.

## Fix direction

Stream or drop adopted HIR once consumed, and measure root RSS per adopted module to find the growth source.

## Related

f28's separate failure (`runtime_c_compile_pool_v1.spl` importing `cpu_count_checked` from `std.io_runtime`, introduced by e0aea49c8e9) is already fixed by #10777 (5d5c17bf4e0); no separate row.

## Update (2026-12-07, Batch A1-7)

- Verified in-tree architectural fixes already landed:
  - `900e31d960a` (`mir_shard_link_only_v1` in `src/compiler/80.driver/driver_orchestration.spl` / `driver_aot_pipeline.spl`): coordinator final link worker under `SIMPLE_MIR_SHARD_LINK` skips Phase 2 parse and Phase 3 HIR readoption completely.
  - `722ac1e0c53`: releases retained IR caches and lowering tables across driver/lowering phases.
  - `51d4f0bf563` / `592bdfeb4b7`: MIR shard interface-only HIR default on.
- Pending verification: full 7005-module `compiler_cli_build` Phase 3/4 matrix run under `MemoryMax=50G`.
