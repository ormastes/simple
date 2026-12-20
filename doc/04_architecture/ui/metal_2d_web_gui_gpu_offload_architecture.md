# Architecture: Unified Apple Metal 2D, Web & GUI GPU Offload

**Date:** 2026-12-01  
**Status:** Active  
**Requirements:** `doc/02_requirements/feature/metal_2d_web_gui_gpu_offload.md` (`REQ-MTL-OFFLOAD-001..005`, `REQ-MTL-2D-001`, `REQ-MTL-GUI-001`, `REQ-MTL-WEB-001`)  
**References:**
- `doc/04_architecture/compiler/dataframe_tile_processing_contract.md`
- `doc/04_architecture/ui/gpu_web_scene_ports.md`
- `src/lib/gc_async_mut/gpu/engine2d/vulkan_resident_2d.spl`
- `src/lib/nogc_sync_mut/ui/ui_scene_column_arena_v2.spl`

## 1. Layering & Capsule Boundaries

```
+-------------------------------------------------------------------+
| std.common.gpu.metal_2d_web_gui_offload_contract (Pure / No I/O)  |
|  - ProcessingBinding / ProcessingTicket / PX-07 observation       |
|  - Profile admission: CpuReference / MetalHybrid / MetalStrict    |
|  - ProcessingBackendArtifact (MetalMsl / "msl" / semantic_key)    |
|  - L0-L5 fallback hierarchy + MetalOffloadReceipt                 |
+-------------------------------------------------------------------+
         ^                        ^                        ^
         |                        |                        |
+-------------------+   +--------------------+   +------------------+
| Engine2D Resident |   | GPU WebScene       |   | GUI Column Arena |
| metal_resident_2d |   | metal_execution_   |   | gui_metal_scene_ |
| - DrawIrPackedV3  |   |   port.spl         |   |   offload.spl    |
| - 0B steady upload|   | metal_line_break   |   | - Dirty spans    |
| - 4B proof word   |   | manager.spl        |   | - Scratch + swap |
+-------------------+   +--------------------+   +------------------+
         \                        |                        /
          v                       v                       v
+-------------------------------------------------------------------+
| std.gc_async_mut.gpu.engine2d.metal_session.MetalSession          |
| std.nogc_sync_mut.gpu.engine2d.sffi_metal (portable GPU sublane)  |
| std.nogc_sync_mut.io.metal_sffi (dlopen/provider/quarantine)      |
|  - Quarantine & terminal release proof before buffer retirement   |
+-------------------------------------------------------------------+
```

## 2. Core Architectural Invariants

1. **SOSIX Authority & `PX-07` Lifecycle:**
   - Every submission binds `ProcessingBinding(session: SosixCapabilityRef, provider_generation: u64)` and `ProcessingTicket`.
   - Profile switches bump `provider_generation`; stale tickets fail with `"processing-ticket-mismatch"` via `processing_observe_owned_slot`.
   - Buffer retirement is never inferred from wait failure or terminal status alone; `metal_sffi_quarantine_release_proven` / `metal_sffi_reap_submission_quarantine` must prove command completion or post-wait registry removal first.
2. **Profile Admission Policy:**
   - `CpuReference`: Host execution, `NoDevice`/`Host`, `device_readback_bytes == 0`.
   - `MetalHybrid`: Device execution for eligible work; explicit prepared host fallback (`Host`/`NoDevice`, `device_readback_bytes == 0`, L1–L4 fallback levels) with explicit reason receipt while keeping arena/ring leases intact for device-eligible work.
   - `MetalStrict`: Rejects host-only, absent-device, or unsupported work at prepare time **before** acquiring an arena or operation slot (`slot_acquired == false`), and `manager.spl` rejects CPU fallback when `snapshot.execution.mode == "metal"`.
3. **Fail-Closed Artifact Gate:**
   - `ProcessingBackendArtifact` must satisfy `target == ProcessingBackendTarget.MetalMsl`, `format == "msl"`, non-empty `entry_point` and `source`, `valid == true`, `reason == "ok"`, and exact `semantic_key` BEFORE `metal_sffi_compile_shader`. No silent shader substitution or fallback regeneration is permitted.
4. **Zero Pixel Readback & Zero Copy on Steady/Clean Frames:**
   - Engine2D Resident-2D tracks zero framebuffer readback counters and uploads `0` bytes with `0` semantic rebuilds when scene rows are unchanged, returning only an explicit 4-byte FNV-1a checksum proof word.
   - GUI Column Arena V2 consumes `UiSceneColumnArenaV2` unmodified (`commit_copy_bytes == 0`), uploading only `dirty_table`/`dirty_start`/`dirty_count` row spans into the resident `MTLBuffer`, uploading `0` bytes when `dirty_len == 0`, and returning a 4-byte checksum proof word.
5. **WebScene ABI Parity:**
   - `MetalLayoutExecutionPort` matches the exact 52-byte input / 20-byte box / 28-byte overflow ABI of `CudaLayoutExecutionPort` and returns `executed_backend == "hybrid_vector_gpu"` to satisfy `engine.spl` while emitting Metal SOSIX/L0–L5 receipts.
   - `web_metal_line_break` matches `web_cuda_line_break` bit-for-bit on Latin fixed-width runs and rejects non-Latin/invalid batches cleanly.
