# NFR Requirements — Carbon Large-App Offload Codegen (`1,000+` Modules)

**Feature Slug:** `carbon_large_app_offload_codegen`  
**Date:** 2026-12-08  
**Status:** Selected — **Option NFR-2: Carbon Strict Bounded-Resource & Zero-Regression Qualification**  
**Architecture:** [carbon_large_app_offload_codegen.md](../../04_architecture/compiler/carbon_large_app_offload_codegen.md)  
**Detail Design:** [carbon_large_app_offload_codegen_design_v1.md](../../05_design/compiler/perf/carbon_large_app_offload_codegen_design_v1.md)  
**System Test Plan:** [carbon_large_app_offload_codegen.md](../../03_plan/sys_test/carbon_large_app_offload_codegen.md)

---

## Non-Functional Requirements

- **NFR-OFFLOAD-001 (Warm Startup & `1`-Dirty Incremental Cutoff Latency):**  
  - Exact-hit warm restore (`0` dirty modules on `1,000+`-module workspace): **`<= 25 ms`** (`warm_startup_ms <= 25`, `0` worker spawns, `0` Git execs in native SCV mode).  
  - Single-dirty-file inline cutoff via `direct_fast_path_decide_v1`: **`<= 250 ms`** (`one_dirty_inline_ms <= 250`, `0` worker spawns).  
  *Verification:* `PhaseSpanTrackerV1`, `FileWorkerIncReadCountersV1`, `unit_offload_receipt.sdn`, `SCN-OFFLOAD-005`.

- **NFR-OFFLOAD-002 (Phase Attribution Accuracy):**  
  Correlated `PhaseSpanTrackerV1` span instrumentation across startup, SCV admission, classification, parse/HIR/MIR/codegen, remote/CAS handoff, and link shall leave **`<= 5%` (`unattributed_phase_bps <= 500`)** unattributed wall time.  
  *Verification:* `PhaseSpanTrackerV1.finish(-1, 500)`, `unit_offload_receipt.sdn`, `SCN-OFFLOAD-005`.

- **NFR-OFFLOAD-003 (Bounded Coordinator & Worker RSS / PSS):**  
  - Coordinator peak RSS during `1,000+`-module dispatch: **`<= 256 MiB`** (`coord_peak_rss_kib <= 262144`).  
  - Per-worker peak RSS for `PURE_ORDINARY_OFFLOAD` units (with `SIMPLE_BATCH_MIR_RECLAIM=1` + frozen `FPT1` / pre-indexed TLDR views): **`<= 1.2 GiB`** (`worker_max_rss_kib <= 1258291`, down from `3,300 MiB` legacy `host_slots_v1.spl` default).  
  - Total concurrent cgroup/host PSS remains below `host_limit_mem_reserve_free_kib` via `host_slots_v1` / `native_codegen_pool_workers_v1`.  
  *Verification:* `process_peak_rss_kb()`, `BatchMemoryCountersV1`, `memory_qualification_receipt_v1.spl` (`adjudicate_carbon_memory_qual_v1`), `unit_offload_receipt.sdn`, `SCN-OFFLOAD-005`.

- **NFR-OFFLOAD-004 (Pure Offload Purity Ratio & Zero-Codegen Prebuilt Packs):**  
  - **`>= 90%`** of non-prebuilt modules in a `1,000+`-module app shall classify as `PURE_ORDINARY_OFFLOAD` (`import_hir_lowered == 0`, `fallbacks == 0`).  
  - **`16/16`** prebuilt Carbon packs admitted via `prebuilt_admit_archive_v1` shall link with `prebuilt_parsed == 0`, `prebuilt_typed == 0`, `prebuilt_lowered == 0`, `prebuilt_emitted == 0`.  
  *Verification:* `unit_offload_receipt.sdn`, `[unit-tldr]`, `SCN-OFFLOAD-002`, `SCN-OFFLOAD-004`, `SCN-OFFLOAD-005`.

- **NFR-OFFLOAD-005 (Zero-Copy CAS, Byte-Identical Parity & Cryptographic Integrity):**  
  - Exact CAS / prebuilt object hits perform zero extra payload writes (`payload_writes_on_hit == 0` in `ObjectHandoffQueueV1`).  
  - Output executables/objects are **`100%` byte-identical (`sha256`)** across `in-process`, `local-pool`, and `remote-offload` routes.  
  - **`100%`** fail-closed rejection and local fallback on any invalid Ed25519 signature (`RemoteCompletionEnvelopeV1`), controller epoch mismatch, revoked authority key, `tree_reaped == false`, or CAS `sha256` mismatch.  
  *Verification:* `object_handoff_stats_sdn_v1`, `SCN-OFFLOAD-003`, `SCN-OFFLOAD-006`.

- **NFR-OFFLOAD-006 (Multi-Host Offload Throughput Scaling):**  
  On a `1,000+`-module cold build across `4x` enrolled BuildRunner remote hosts vs single-host local pool, offloaded execution shall achieve **`>= 2.8x`** wall-time speedup with identical output SHA-256.  
  *Verification:* Paired factorial harness (`scripts/check/profile-cross-language-full-matrix.shs`, `test/05_perf/build_go_bun/`).

- **NFR-OFFLOAD-007 (Slim-Core Closure, Pack Versioning, Env Guard & Cross-Platform Parity):**  
  - `CLI_MAIN_CLOSURE_CEILING <= 1669` (`src/app/cli/main.spl`) and `DEFAULT_COMPOSITION_CLOSURE_CEILING <= 26` (`src/compiler/15.blocks/blocks/default_composition.spl`).  
  - `sh scripts/build/build-carbon-libs.shs --check-versions` PASS (`16/16` packs, `0` cycles).  
  - `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged` PASS; `find doc/06_spec -name '*_spec.spl' | wc -l` = `0`.  
  - Full Windows (PE/COFF, `windows_worker_spawn_v1` worker-owned JobObjects, exit-receipt fallback) and POSIX (ELF/Mach-O, `lld`/`mold`, session process trees) parity.
