# Non-Functional Requirements: Cross-Process IR Cache Sharing & Memory Qualification

**Date:** 2026-12-08 (reconciled post-rebase onto `origin/release/1.0.0` `614996471ee`)
**Feature Slug:** `carbon_cross_process_ir_cache_sharing`
**Approved Option:** Option 2 — Enforced Stage-3 Cgroup (`<= 6144 MiB`), 8-Worker PSS (`>= 70%` Reduction), Latency & Fail-Closed Corruption Gates
**Architecture:** [carbon_cross_process_ir_cache_sharing.md](../../04_architecture/compiler/carbon_cross_process_ir_cache_sharing.md)
**Detail Design:** [carbon_cross_process_ir_cache_sharing_design_v1.md](../../05_design/compiler/memory/carbon_cross_process_ir_cache_sharing_design_v1.md)
**System Test Plan:** [carbon_cross_process_ir_cache_sharing.md](../../03_plan/sys_test/carbon_cross_process_ir_cache_sharing.md)

---

## Baseline Reference

- **260-Module `test_runner_new` Stage 2 Baseline (`bootstrap_build_memory_profile_report_2026-12-07.md`):**
  - Cgroup peak: `9,922.7 MiB` (`10,404,737,024` bytes); same-time `sum_pss`: `9,649.7 MiB`; `Private_Dirty`: `9,636.2 MiB`; `mapped_cache`: `0 KiB`.
  - Controlled 4-worker HIR corpus probe (`hir_share_exp`): `1,608,054 KiB` (`replica`) -> `1,015 KiB` (`mmap_ro`, `-99.9%` `sum_pss`, `140 KiB` `Private_Dirty`).
- **PR #15374 Qualification Baseline:** `memory_qualification_receipt_v1.spl` (`max_closure_peak_mib = 6144`, `max_latency_regression_bps = 500`, `max_warm_lib_build_ms = 500`), `carbon_memory_qualification_gate.shs`, and `check_carbon_memory_improvement.shs` (`red4 >= 50%`, `red8 >= 70%` on synthetic 16 MiB `FPT1`).

---

## Non-Functional Requirements

- **NFR-SHM-CGROUP (Stage-3 Cgroup Peak Memory Cap):**
  A full Stage-3 260-module `test_runner_new` build executed with `SIMPLE_IR_SHM=1` and `SIMPLE_BATCH_MIR_RECLAIM=1` under `systemd-run --user --scope -p MemoryAccounting=yes` MUST record cgroup v2 `memory.peak <= 6144 MiB` (`6,442,450,944` bytes; `>= 38%` reduction vs the `9,922.7 MiB` baseline), extending `memory_qualification_receipt_v1.spl` (`max_closure_peak_mib = 6144`) and `carbon_memory_qualification_gate.shs` (`closure_peak_mib <= 6144`).
  - **Verification:** `test/05_perf/compiler/memory/carbon_memory_qualification_gate.shs` & `check_carbon_memory_improvement.shs` (`SCN-SHM-06`).

- **NFR-SHM-PSS (8-Worker `sum_pss` Reduction Target):**
  Across `8` concurrent compiler workers mapping identical `FPT2`, `TLDRP1`, and `.spab` slabs on Linux (in live compiler builds, extending the synthetic C probe in `check_carbon_memory_improvement.shs:306`), summed `/proc/<pid>/smaps_rollup` `Pss` for IR cache state MUST achieve `>= 70%` reduction (`pss_reduction_pct > 69` via built-in integer matchers) compared to the per-worker decoded replica baseline.
  - **Verification:** `test/05_perf/compiler/memory/check_carbon_memory_improvement.shs` and `SCN-SHM-03`.

- **NFR-SHM-PD (Near-Zero `Private_Dirty` & Positive `mapped_cache` on Shared Mapped IR Slabs):**
  For every `.fpt2`, `.tldrp1`, and `.spab` VMA mapped via `PersistentMappedFileViewV1` across concurrent workers, `/proc/<pid>/smaps` `Private_Dirty` MUST stay `<= 1024 KiB` (`mapped_private_dirty_kib < 1025`), and `mapped_cache_kib` MUST be `> 0 KiB` (`Shared_Clean` dominant), replacing the `0 KiB` `mapped_cache` baseline.
  - **Verification:** `/proc/<pid>/smaps` VMA filter extended into `carbon_memory_qualification_gate.shs` & `check_carbon_memory_improvement.shs` (`SCN-SHM-03`).

- **NFR-SHM-LAT (Warm Attach, Lookup Latency & End-to-End Build Regression Margin):**
  - Attaching `TLDRP1` + `FPT2` + `.spab` pack slabs for a 260-module closure via `PersistentMappedFileViewV1` MUST complete in `<= 150 ms` warm (`attach_ms < 150`).
  - Hot declaration / TLDR summary lookup over mapped `FPT2` / `TLDRP1` slabs MUST achieve `< 50 µs` p95 (`lookup_us < 50`).
  - Paired end-to-end build wall-time delta (`peer-qualification-v2` in `memory_qualification_receipt_v1.spl`) MUST stay within `<= +5%` regression (`p50_delta_bps <= 500`, `p95_delta_bps <= 500`, target faster).
  - **Verification:** Native microbench + `peer-qualification-v2` SDN receipts (`SCN-SHM-01`).

- **NFR-SHM-FD (Zero Leaked File Descriptors or Mapping Handles):**
  Across 100 repeated `read_only_file_view_map_ro_open_v1` / read / `read_only_file_view_map_ro_close_v1` cycles and error/cancellation paths, open `/proc/self/fd` count and `PersistentMappedFileViewV1` active handle slots MUST return to exact baseline (`after_fds == before_fds`, `leaked_pins == 0`, `leaked_map_handles == 0`).
  - **Verification:** `SCN-SHM-07` FD-leak stress test.

- **NFR-SHM-WIN (Windows Cross-Process Working-Set Sharing Parity):**
  On Windows (`_WIN32`), concurrent workers in `win_mapped_worker_pool_v1.spl` MUST share physical pages for `FPT2`/`TLDRP1`/`.spab` mappings via `CreateFileMappingW(PAGE_READONLY)` + `MapViewOfFile(FILE_MAP_READ)` and reclaim per-batch private working set between tasks (`GetProcessMemoryInfo` / `PrivateUsage` delta bounded).
  - **Verification:** Windows persistent pool integration spec (`SCN-SHM-05`).

- **NFR-SHM-SDN (SDN Telemetry & `I7` Runtime Parity Compliance):**
  All new policy files (`config/build/ir_shm_policy.sdn`), slab manifests (`pack_manifest.sdn`), and qualification receipts (`peer-qualification-v2` in `memory_qualification_receipt_v1.spl`) MUST use SDN by default (JSON only for explicit external interop), preserve `null` + `unavailable_reason` on absent counters, and all new `rt_file_view_map_ro_*_v1` runtime primitives MUST preserve strict `I7` C/Rust parity (`runtime_file_view.c` + `file_view.rs`).
  - **Verification:** `sh scripts/audit/direct-env-runtime-guard.shs --working`, `I7` parity check, and `find doc/06_spec -name '*_spec.spl' | wc -l` == `0`.
