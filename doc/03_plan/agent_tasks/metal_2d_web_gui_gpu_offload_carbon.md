<!-- codex-design -->
# Agent Tasks: Unified Apple Metal 2D, Web & GUI GPU Offload (Carbon Lanes)

**Status:** Active / 2026-11-30  
**Base Branch:** `origin/release/1.0.0`  
**Roadmap:** `doc/03_plan/ui/metal_2d_web_gui_gpu_offload_roadmap.md`  
**Architecture:** `doc/04_architecture/ui/metal_2d_web_gui_gpu_offload_architecture.md`  
**Design:** `doc/05_design/ui/metal_2d_web_gui_gpu_offload_design.md`  

## 1. Coordination Rules

- **Isolated worktrees:** Every implementation lane works in an isolated worktree branched from `origin/release/1.0.0` and lands via `work/<topic>` PRs (`--base release/1.0.0`); never commit or push directly to `main` or `release/*`.
- **Merge owner:** Carbon 2D, Web & GUI Metal GPU Offload Lead owns integration, verification, and PR merge ordering.
- **Final independent reviewer:** Independent Carbon (`TypeName: "research", Model: "pro"`) reviewer inspects `git diff origin/release/1.0.0...HEAD`, verifies consistency with `dataframe_tile_processing_contract.md`, `gpu_web_scene_ports.md`, `vulkan_resident_2d.spl`, and `ui_scene_column_arena_v2.spl`, and checks `check-primitive-api-added.shs`, `direct-env-runtime-guard.shs`, and `find doc/06_spec -name '*_spec.spl' | wc -l == 0`.
- **Layering enforcement (mandatory):**
  - `src/lib/common/gpu/metal_2d_web_gui_offload_contract.spl` MUST have ZERO I/O, ZERO SFFI/`extern fn`, ZERO `use std.gc_async_mut.`, ZERO `use compiler.`, ZERO `use os.`.
  - `src/lib/gc_async_mut/gpu/**` MUST have ZERO `use compiler.` imports and MUST spell `use std.gc_async_mut.gpu.engine2d.metal_session.{MetalSession}` explicitly.
  - No edits to frozen contracts (`processing_execution_v1.spl`, `backend_contract.spl`, `gpu_web_ports.spl`, `gpu_web_receipt_contract.spl`, `ui_scene_column_arena_v2.spl`, `contracts.spl`, `vulkan_resident_2d.spl`).
- **Lower-model sidecar policy:** **N/A** for `MTL-W0` (SOSIX/artifact contracts), `MTL-L1` (Engine2D resident arena + quarantine), `MTL-L2` (Web MSL ABI-pinned layout + line break), and `MTL-L3` (GUI Column Arena V2 dirty-span Metal offload).
- **Stop guard:** Verify each acceptance criterion once after final edit; at most 6 verify/fix cycles total.

## 2. Frozen Shared Interfaces & Helpers (Wave 0 Freeze)

`MTL-W0` freezes these exact symbols in `src/lib/common/gpu/metal_2d_web_gui_offload_contract.spl`:

1. **Constants:**
   - `METAL_OFFLOAD_BACKEND_TARGET_NAME: text = "metal-msl"`
   - `METAL_OFFLOAD_ARTIFACT_FORMAT: text = "msl"`
   - `METAL_OFFLOAD_PORTS_SCHEMA_VERSION: text = "simple-gpu-web-ports-v1"`
   - `METAL_OFFLOAD_RECEIPT_SCHEMA_VERSION: text = "simple-gpu-web-receipt-v1"`
   - `METAL_OFFLOAD_TICKET_MISMATCH_REASON: text = "processing-ticket-mismatch"`
   - `METAL_OFFLOAD_PROOF_READBACK_BYTES: i64 = 4`
2. **Enums & Records:**
   - `MetalOffloadProfile`: `CpuReference`, `MetalHybrid`, `MetalStrict`
   - `MetalOffloadDomain`: `Engine2dResident`, `WebLayout`, `WebLineBreak`, `GuiColumnArena`
   - `MetalPlacementOrigin`: `Device`, `Host`, `NoDevice`
   - `MetalOffloadAdmission`, `MetalOffloadProviderState`, `MetalOffloadReceipt`
3. **Pure Functions & Validators:**
   - `metal_offload_admit(binding: ProcessingBinding, profile: MetalOffloadProfile, domain: MetalOffloadDomain, device_available: bool, work_supported: bool, host_fallback_requested: bool, fallback_level_hint: u16, reason_hint: text) -> MetalOffloadAdmission`
   - `metal_offload_validate_ir_artifact(ir: ProcessingIr, artifact: ProcessingBackendArtifact) -> text`
   - `metal_offload_validate_kernel_artifact(artifact: ProcessingBackendArtifact, expected_entry_point: text, expected_semantic_key: text) -> text`
   - `metal_offload_observe_ticket(ticket: ProcessingTicket, active_binding: ProcessingBinding, slot_index: u32, slot: SosixOperationSlot, acceptance_known: bool) -> Result<ProcessingObservation, text>`
   - `metal_offload_quarantine_release_safe(wait_succeeded: bool, existing_command_released_after_wait: bool) -> bool`
   - `metal_offload_receipt_new(...) -> MetalOffloadReceipt`
4. **SSpec Frozen `step("...")` Helpers:**
   - `"Validate SOSIX binding, MetalMsl artifact, and PX-07 profile admission"`
   - `"Run Engine2D resident Metal arena with zero rebuild and zero framebuffer readback"`
   - `"Run Web Metal layout and Latin line break with oracle verification"`
   - `"Run GUI Column Arena V2 dirty-span and clean-frame Metal offload"`
   - `"Verify negative controls for stale generations, invalid artifacts, and quarantine"`

## 3. Carbon Lanes & Strict Disjoint File Ownership

| Lane ID | Scope | Exclusive Owned Files | Lower-Model Sidecars | Gate |
|---|---|---|---|---|
| `MTL-W0` | Carbon Docs & Pure Contract | `doc/03_plan/agent_tasks/metal_2d_web_gui_gpu_offload_carbon.md`, `doc/03_plan/ui/metal_2d_web_gui_gpu_offload_roadmap.md`, `doc/04_architecture/ui/metal_2d_web_gui_gpu_offload_architecture.md`, `doc/05_design/ui/metal_2d_web_gui_gpu_offload_design.md`, `src/lib/common/gpu/metal_2d_web_gui_offload_contract.spl`, `test/01_unit/lib/common/gpu/metal_2d_web_gui_offload_contract_spec.spl` | `N/A` | Pure contract passes; zero I/O/SFFI/`gc_async_mut`; `check-primitive-api-added.shs` PASS |
| `MTL-L1` | Engine2D Resident-2D on Metal | `src/lib/gc_async_mut/gpu/engine2d/metal_resident_2d.spl` | `N/A` | `DrawIrPackedGenerationStoreV3`, `semantic_rebuilds == 0`, `upload_bytes == 0` on steady frame, 4-byte checksum proof, zero framebuffer readback, quarantine gate |
| `MTL-L2` | Web GPU Layout & Line Break on Metal | `src/lib/gc_async_mut/gpu/browser_engine/gpu_web/layout/metal_execution_port.spl`, `src/lib/gc_async_mut/gpu/browser_engine/gpu_web/text/metal_line_break.spl`, `src/lib/gc_async_mut/gpu/browser_engine/gpu_web/layout/manager.spl` | `N/A` | 52B/20B/28B ABI parity with CUDA, `web_layout_boxes` + `web_layout_overflow` + `web_line_break_latin` MSL kernels, `oracle_verified == true` on M4 Metal |
| `MTL-L3` | GUI Column Arena V2 Dirty-Span Metal Offload | `src/lib/gc_async_mut/gpu/engine2d/gui_metal_scene_offload.spl` | `N/A` | Consumes `UiSceneColumnArenaV2` unmodified (`commit_copy_bytes == 0`), dirty-span-only upload, `upload_bytes == 0` when `dirty_len == 0`, 4-byte checksum proof |
| `MTL-L4` | System SSpec, Manual & Verification Target | `test/03_system/app/ui/feature/metal_2d_web_gui_gpu_offload_spec.spl`, `test/01_unit/lib/gpu_web/layout/metal_execution_port_packing_spec.spl`, `doc/06_spec/03_system/app/ui/feature/metal_2d_web_gui_gpu_offload_spec.md` | `N/A` | Target: zero `.spl` under `doc/06_spec`, zero-build guards green, updated hardware/interpreter re-run after compiler slot opens, Carbon review (`P0=0, P1=0`) before merge |

## 4. Merge & Verification Order

1. `MTL-W0` defines frozen contracts and unit specs.
2. `MTL-L1`, `MTL-L2`, `MTL-L3` implement the three Metal offload lanes against `MTL-W0`.
3. `MTL-L4` verifies unit + system SSpecs, compiles and runs the live Apple M4 Metal native probe, checks repo guards, runs independent Carbon review, and merges the PR to `release/1.0.0`.
