# Tracking index: item5_native_object_resource_growth_2026_10_14

- Bug ID: item5_native_object_resource_growth_2026_10_14
- Status: fix-implemented-verification-pending
- Severity: P1

Distinct canonical tracker identity at pinned release `dcf9d3a9d97fbc75281a1d6675655ef060329b2c`: `doc/08_tracking/bug/bug_db.sdn` line 3162. The recorded source is [doc/08_tracking/bug/item5_phase3_open_failures_2026_10_14.md](item5_phase3_open_failures_2026_10_14.md).

The existing shared report [item5_phase3_open_failures_2026_10_14.md](item5_phase3_open_failures_2026_10_14.md) explicitly references this identity at line(s) 31, 174. This note links the separate record to that report; it is not an alias, a new reproducer, or a fresh verification receipt.

The recorded lifecycle remains pending. Obtain a source-matched admitted focused receipt before any lifecycle change.

## Verification Update (2026-12-07, Batch A1-V2, Linux ARM64)

- Seed SSpec (`--mode=interpreter`):
  - `test/01_unit/compiler/driver/smf_object_spool_spec.spl`: 9/9 PASS
  - `test/01_unit/compiler/driver/phase_rss_instrumentation_spec.spl`: 5/5 PASS
  - `test/01_unit/compiler/driver/smf_staged_parts_spec.spl`: 6/6 PASS
  - `test/01_unit/compiler/driver/native_staged_codegen_spec.spl`: 15/15 PASS
  - `test/01_unit/compiler/driver/native_mir_shard_spec.spl`: 12/12 PASS
- Stage-3 `/home/yoon/dev/simple/bin/simple native-build --backend llvm` under `SIMPLE_PHASE_RSS=1`: emitted `[BOOTSTRAP-PHASE] ... rss_kib=... peak_kib=... retained_objs=0` and `[file-worker] measured worker peak commit=237530 kB` (Run 1) / `2179528 kB` (Run 2).
- Pending (`waiting_verify`): full sharded SymbolTable87 / Phase-3 cohort run under `SIMPLE_PHASE_RSS=1` on redeployed Stage-3 compiler to qualify per-worker `peak_kib`.
