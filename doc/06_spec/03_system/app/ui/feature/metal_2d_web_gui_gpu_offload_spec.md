# Unified Apple Metal 2D, Web & GUI GPU Offload

Executable sources:
- `test/01_unit/lib/common/gpu/metal_2d_web_gui_offload_contract_spec.spl`
- `test/03_system/app/ui/feature/metal_2d_web_gui_gpu_offload_spec.spl`

Trace: `REQ-MTL-OFFLOAD-001`..`005`, `REQ-MTL-2D-001`, `REQ-MTL-GUI-001`, `REQ-MTL-WEB-001`

## 1. SOSIX Binding, Artifact Gate & `PX-07` Lifecycle

1. Bind every submission with `ProcessingBinding(session: SosixCapabilityRef, provider_generation: u64)` and `ProcessingTicket`.
2. Evaluate profile policy via `metal_offload_admit`:
   - `CpuReference`: runs on host with `device_readback_bytes == 0` and no device slot acquired.
   - `MetalHybrid`: runs eligible work on `Device` (`slot_acquired = true`) and admits explicit prepared host fallback (`Host` / `NoDevice`, `device_readback_bytes == 0`, L1–L4) with an explicit reason receipt.
   - `MetalStrict`: rejects host-only, unsupported, or device-absent work at prepare time BEFORE acquiring an arena or operation slot (`slot_acquired = false`).
3. Validate `ProcessingBackendArtifact` (`target == MetalMsl`, `format == "msl"`, non-empty `entry_point`/`source`, exact `semantic_key`) BEFORE `metal_sffi_compile_shader`; mismatches fail closed with zero silent shader substitution.
4. Reject mismatched/stale `provider_generation` with `"processing-ticket-mismatch"` (`PX-07`) and require `metal_sffi_quarantine_release_proven` / `metal_sffi_reap_submission_quarantine` before retiring device buffers.

## 2. Engine2D Resident-2D Slice (`metal_resident_2d.spl`)

1. Drive fixed preallocated slots in `DrawIrPackedGenerationStoreV3` through `admit -> write -> seal -> publish -> take -> complete` with `RingToken` + `RingPayloadLease`.
2. Unchanged scene snapshots produce `semantic_rebuilds == 0` and `device_scene_upload_bytes == 0` (no per-frame upload; `device_scene_reuses` increments).
3. Zero per-frame framebuffer readbacks occur (no framebuffer readback counter exists); only an explicit 4-byte FNV-1a MSL checksum proof word is read back from `resident_scene_checksum`.

## 3. GPU WebScene Layout & Line Break (`metal_execution_port.spl`, `metal_line_break.spl`, `manager.spl`)

1. Preserve sealed `simple-gpu-web-ports-v1` and `simple-gpu-web-receipt-v1` contracts and L0–L5 fallback hierarchy.
2. Reject stale DOM generations (`"stale-dom-generation"`), invalid batches, and non-Latin / non-fixed-width runs cleanly before dispatch.
3. Run `web_layout_boxes` + `web_layout_absolute` + `web_layout_overflow` (52-byte input / 20-byte box / 28-byte overflow ABI) and `web_line_break_latin` MSL kernels on Metal, wired through `WebLayoutManager` (`web_layout_run_full_metal`, `web_layout_run_incremental_metal`, and automatic `hybrid_vector_gpu` selection on Apple Metal when CUDA is absent).

## 4. GUI Column Arena V2 Zero-Copy Dirty-Span Offload (`gui_metal_scene_offload.spl`)

1. Consume `UiSceneColumnArenaV2` unmodified (`commit_copy_bytes == 0`).
2. Extract ONLY canonical dirty row spans (`dirty_table`, `dirty_start`, `dirty_count`) before `try_swap()`, upload only dirty span bytes, and scatter via `gui_column_patch_dirty_spans`.
3. Clean frames (`dirty_len == 0`) perform `upload_bytes == 0`, skip the patch pass, reduce columns with `gui_column_scene_checksum`, and verify the 4-byte proof word against the CPU oracle with zero pixel readback.
