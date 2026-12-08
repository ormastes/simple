# Agent Task Breakdown: Cross-Process Physical-Memory Sharing for Carbon IR Caches

**Date:** 2026-12-08 (reconciled post-rebase onto `origin/release/1.0.0` `614996471ee`, merged PR #15374)
**Feature Slug:** `carbon_cross_process_ir_cache_sharing`
**Requirements:** [Feature](../../02_requirements/feature/carbon_cross_process_ir_cache_sharing.md) · [NFR](../../02_requirements/nfr/carbon_cross_process_ir_cache_sharing.md)
**Architecture:** [carbon_cross_process_ir_cache_sharing.md](../../04_architecture/compiler/carbon_cross_process_ir_cache_sharing.md)
**Detail Design:** [carbon_cross_process_ir_cache_sharing_design_v1.md](../../05_design/compiler/memory/carbon_cross_process_ir_cache_sharing_design_v1.md)
**System Test Plan:** [carbon_cross_process_ir_cache_sharing.md](../sys_test/carbon_cross_process_ir_cache_sharing.md)

---

## 1. Governance: Merge Owner, Final Reviewer & Sidecar Policy

- **Merge Owner:** Carbon Lead Coordinator (branch `work/carbon-ir-shm-plan-20261208` -> PR to `release/1.0.0` / `main`).
- **Final Reviewer:** Principal Reviewer (`gh pr diff` + `gh pr review --comment` + `direct-env-runtime-guard.shs` + `doc/06_spec` check before `--admin --merge`).
- **Lower-Model Sidecar Policy:**
  - **Allowed for scaffolding / boilerplate:** `Lane B` (repetitive binary field encode/decode tests) and `Lane E` (SPipe test scaffolding & shell script selftest fixtures) may use lower-model sidecars (Codex Spark / Claude Haiku / Sonnet) ONLY after the lead architect locks the exact `step("...")` names, setup/checker helpers, and `assert(false)` placeholders in `doc/03_plan/sys_test/carbon_cross_process_ir_cache_sharing.md`.
  - **Normal/Highest-Capability Required (NO unreviewed sidecar merges):** `Lane A` (C/Rust `I7` `mmap`/`CreateFileMappingW` safety), `Lane C` (`CompilerDriver` / `50.mir` / bootstrap capability gating), and `Lane D` (`rt_fork_shared_heap_v1` COW + Windows persistent pool) MUST be authored and reviewed at full capability; all sidecar outputs in `Lane B`/`Lane E` require full-capability review before acceptance.

---

## 2. Disjoint Parallel Lanes (Zero File Overlap)

| Lane | Scope | Exclusive Owned Files (No Cross-Lane Edits) | Dependencies | Acceptance Gate |
|---|---|---|---|---|
| **Lane A: Runtime C/Rust & SFFI** | Raise `FILE_VIEW_MAP_CAPACITY=1024`, shared-reader (`pthread_rwlock_rdlock`/`AcquireSRWLockShared`) mapped slot reads, `rt_file_view_map_ro_read_utf8_v1` & `_read_u64_le_v1` (`I7` C/Rust twins), `PersistentMappedFileViewV1` wrappers | `src/runtime/runtime_file_view.c`, `src/compiler_rust/runtime/src/file_view.rs`, `src/lib/nogc_sync_mut/io/read_only_file_view.spl`, `config/build/ir_shm_policy.sdn` | None (starts first) | C/Rust `I7` parity pass; 100-cycle fd-leak check == `0`; Win32 `CreateFileMappingW` compile clean |
| **Lane B: Extend PR #15374 Mmap & Slab Codecs** | Extend `frozen_provider_mmap_v1` / `live_port_v1` / `table_v1` from `FPT1` to `FPT2` interface-HIR slabs, add `TLDRP1` pack summary codec (aligned with `TldrTableV1`), add `.spab` pack slab reader coordinated with Lane 4 (`REV-02` `canonical_cache_codec_v1.spl`, read-only coord) | `src/compiler/20.hir/frozen_provider_table_v1.spl`, `src/compiler/20.hir/frozen_provider_mmap_v1.spl`, `src/compiler/20.hir/frozen_provider_mmap_live_port_v1.spl`, `src/compiler/80.driver/cache/tldr_summary_v1.spl`, `src/compiler/10.frontend/core/flat_pool_packed_v1.spl`, `src/compiler/10.frontend/frontend_spab_cache_v1.spl`, `src/compiler/10.frontend/frontend_shared_parse_cas_v1.spl` | Lane A APIs | `FPT1` + `FPT2` + `TLDRP1` roundtrip & corrupt/truncated/SHA-256 fail-closed specs pass; zero `simple_nogc_async_mut` imports in `10.frontend` |
| **Lane C: Driver, MIR Port & Parse-Session Wiring** | Wire `CompilerDriver`, `driver_frozen_provider_bridge_v1`, `driver_unit_tldr_imports_v1`, `driver_hir_cache`, `parse_session_owner_v1`, and `50.mir` read-only `FPT2` query port (`mir_frozen_provider_port_v1.spl`) onto `frozen_provider_mmap_port_live_v1()` with bootstrap capability fallback | `src/compiler/80.driver/driver_compiler_type.spl`, `src/compiler/80.driver/driver_frozen_provider_bridge_v1.spl`, `src/compiler/80.driver/driver_unit_tldr_imports_v1.spl`, `src/compiler/80.driver/driver_hir_cache.spl`, `src/compiler/80.driver/driver_hir_pipeline_lowering.spl`, `src/compiler/50.mir/mir_frozen_provider_port_v1.spl`, `src/compiler/50.mir/mir_lowering_types.spl`, `src/compiler/10.frontend/parse_session_owner_v1.spl` | Lane A + Lane B | `SIMPLE_IR_SHM=1` vs `0` semantic parity; `inline_body_loads == 0`; `blocked_foreign_resets == 0`; pre-Stage-2 fallback clean |
| **Lane D: POSIX Fork COW & Windows Persistent Pool** | Calibrate & qualify `SIMPLE_MIR_FORK_WORKERS=N` + `SIMPLE_BATCH_MIR_RECLAIM=1` on Linux (unifying with `driver_mir_shard_hir_residency_v1.spl`); implement Windows persistent mapped worker pool & `--persistent-shm` worker entry dispatch | `src/compiler/80.driver/driver_build/native_mir_fork_v1.spl`, `src/compiler/80.driver/driver_mir_shard_hir_residency_v1.spl`, `src/compiler/80.driver/driver_pipeline_lowering.spl`, `src/compiler/80.driver/driver_build/win_mapped_worker_pool_v1.spl`, `src/app/cli/native_build_main.spl`, `src/app/cli/native_build_worker.spl`, `src/app/cli/native_build_worker_entry.spl` | Lane C | POSIX 8-worker fork COW 260-mod build passes; Windows pool unit/integration simulation passes (`rt_fork_shared_heap_v1 == -3`) |
| **Lane E: Extend PR #15374 Perf Gates & SPipe Acceptance Suite** | Extend `memory_qualification_receipt_v1.spl`, `carbon_memory_qualification_gate.shs`, and `check_carbon_memory_improvement.shs` with live 260-mod Stage-3 `mapped_cache_kib > 0` & `<= 6144 MiB` checks; author `carbon_cross_process_ir_cache_sharing_spec.spl` (`I5-P02-AC01..08` aligned) & manual | `src/compiler/80.driver/driver_build/memory_qualification_receipt_v1.spl`, `test/05_perf/compiler/memory/carbon_memory_qualification_gate.shs`, `test/05_perf/compiler/memory/check_carbon_memory_improvement.shs`, `test/03_system/app/compiler/feature/carbon_cross_process_ir_cache_sharing_spec.spl`, `doc/06_spec/03_system/app/compiler/feature/carbon_cross_process_ir_cache_sharing_spec.md` | Lane C + Lane D | `--selftest` & `--run --stage2` PASS; Stage-3 cgroup peak `<= 6144 MiB`; 8-worker `sum_pss` reduction `>= 70%`; `mapped_cache_kib > 0`; `find doc/06_spec -name '*_spec.spl' | wc -l` == `0` |

---

## 3. Integration Sequence & Handoff Protocol

1. **Wave 1 (Parallel):** `Lane A` and `Lane B` start immediately against the locked binary layout contracts in `carbon_cross_process_ir_cache_sharing_design_v1.md` §1; `Lane E` adds fail-fast SPipe spec skeletons (`assert(false)` placeholders) and extends the `.shs` selftest harnesses.
2. **Wave 2:** Once `Lane A` and `Lane B` pass their unit gates, `Lane C` wires `CompilerDriver`, `driver_unit_tldr_imports_v1`, `driver_hir_cache`, and `50.mir` onto `frozen_provider_mmap_port_live_v1()` and runs `test/01_unit/compiler/driver/driver_frozen_provider_bridge_spec.spl` + `carbon_memory_acceptance_spec.spl`.
3. **Wave 3:** `Lane D` integrates POSIX fork COW + `SIMPLE_BATCH_MIR_RECLAIM=1` + Windows persistent pool (with `lto_bitcode_handoff_v1` retirement gate preserved).
4. **Wave 4 (Final Gate):** `Lane E` executes the full SPipe suite + Stage-3 `check_carbon_memory_improvement.shs --run --stage2 <bin>` (`systemd-run` cgroup v2 `<= 6144 MiB`, 8-worker `smaps_rollup` `>= 70%` PSS reduction, `mapped_cache_kib > 0`) + `carbon_memory_qualification_gate.shs --receipt`, generates `doc/06_spec/.../carbon_cross_process_ir_cache_sharing_spec.md`, and hands off to the **Final Reviewer** for `direct-env-runtime-guard.shs` (`--working` and `--staged`), `doc/06_spec` clean check, and PR review.
