# Roadmap: Unified Apple Metal 2D, Web & GUI GPU Offload

**Date:** 2026-12-01  
**Status:** Active (P0/P1 Follow-up Hardening)  
**Baseline:** `origin/release/1.0.0`  
**Requirements:** `doc/02_requirements/feature/metal_2d_web_gui_gpu_offload.md`  
**Carbon Plan:** `doc/03_plan/agent_tasks/metal_2d_web_gui_gpu_offload_carbon.md`

## 1. Objective

Deliver a unified, production-hardened Apple Metal GPU offload stack across **Engine2D**, **GPU WebScene**, and **GUI Column Arena V2** that shares the exact SOSIX processing binding, artifact validation, quarantine discipline, epoch receipt model, and L0–L5 fallback hierarchy established in `release/1.0.0`.

## 2. Milestones & Acceptance Gates

| Phase | Deliverable | Gate Target & Current Verification State |
|---|---|---|
| M0: Shared Contract (`MTL-W0`) | `src/lib/common/gpu/metal_2d_web_gui_offload_contract.spl` | `ProcessingBinding`, `ProcessingTicket`, `ProcessingBackendTarget.MetalMsl` (`"metal-msl"`), `CpuReference`/`MetalHybrid`/`MetalStrict`, strict pre-slot rejection, semantic-key artifact gate, `PX-07` mismatch & quarantine safety |
| M1: Engine2D Resident-2D (`MTL-L1`) | `src/lib/gc_async_mut/gpu/engine2d/metal_resident_2d.spl` | Mirrors `vulkan_resident_2d.spl` via `DrawIrPackedGenerationStoreV3`; unchanged frames yield `semantic_rebuilds == 0`, `upload_bytes == 0`; zero framebuffer readback; 4-byte MSL checksum proof word |
| M2: Web GPU Layout & Line Break (`MTL-L2`) | `metal_execution_port.spl`, `metal_line_break.spl`, `manager.spl` | Exact 52B input / 20B box / 28B overflow ABI parity with `cuda_execution_port.spl`; `island.node_ids`-ordered packing; `web_layout_boxes`, `web_layout_absolute`, `web_layout_overflow`, `web_line_break_latin` MSL kernels; wired in `WebLayoutManager` |
| M3: GUI Column Arena V2 (`MTL-L3`) | `src/lib/gc_async_mut/gpu/engine2d/gui_metal_scene_offload.spl` | Consumes `UiSceneColumnArenaV2` unmodified (`commit_copy_bytes == 0`); dirty-span-only upload + scratch/swap commit barrier; `upload_bytes == 0` when `dirty_len == 0`; 4-byte checksum proof |
| M4: Verification & M4 Hardware Probe (`MTL-L4`) | Unit + System SSpecs, manual, live M4 Metal probe | PR-diff static gates (`check-primitive-api-added.shs --changed`, `direct-env-runtime-guard.shs`, `check-private-import-baseline.shs`, `check-vacuous-specs.shs`, `sffi-contract-inventory.shs`) pass without regression (pre-existing repo-wide debt tracked separately); live M4 Metal probe ran on prior commit `59d395ad089` (`PROBE_TOTAL_FAILURES=0`); current `--mode=interpreter` SSpec & updated build re-verification pending current-compiler runtime availability; Carbon P0/P1 re-review pending |

## 3. Non-Goals & Scope Boundaries

- Do NOT modify frozen C0/SOSIX/UiSceneV2 contracts (`processing_execution_v1.spl`, `backend_contract.spl`, `gpu_web_ports.spl`, `gpu_web_receipt_contract.spl`, `ui_scene_column_arena_v2.spl`, `vulkan_resident_2d.spl`).
- Do NOT introduce per-frame pixel/framebuffer readbacks in Engine2D resident or GUI scene offload.
- Do NOT bypass `ProcessingBackendArtifact` validation or substitute shaders behind the boundary.
