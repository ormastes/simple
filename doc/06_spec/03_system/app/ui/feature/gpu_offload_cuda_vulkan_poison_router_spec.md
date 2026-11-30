# CUDA/Vulkan Engine2D Poison Guard and Router

Executable source: `test/03_system/app/ui/feature/gpu_offload_cuda_vulkan_poison_router_spec.spl`

Source SHA-256: `f71be535ed6b4c3aaae7c86a1704117a7f4b534158a9b65d1d1a40c30c16cd50`

Trace: REQ-2D-OFFLOAD-004, REQ-2D-OFFLOAD-005, REQ-2D-OFFLOAD-006.

Every scenario runs host-side without requiring live GPU hardware by attaching an uninitialized `CudaVulkanBackend` or injecting fault states directly through `_note_submit_status`, `_note_fence_wait`, `_classify_handoff_submit_failure`, and `_contract_readback`.

## Scenario 1: Hybrid lane availability reporting

1. Call `probe_cuda_vulkan_2d()` and report whether a real CUDA/Vulkan interop GPU lane is available or host-side injected lanes only.
2. Verify `probe.reason` is non-empty.

## Scenario 2: Uninitialized hybrid primitive router fallback

1. Attach an uninitialized `CudaVulkanBackend` onto a software `Engine2D` (`4x4`).
2. Confirm `_cuda_vulkan_primitive_target()` is `None`, draw primitives (`clear`, `draw_rounded_rect_outline`, `draw_rect_filled`), and verify `read_pixels()` returns the painted fallback surface while `read_pixels_with_source().source != "device_readback"`.

## Scenario 3: Submit-status poisoning on backend and engine

1. Call `CudaVulkanBackend._note_submit_status` with status `1` (clean), `0` (failed), `-1` (fence unknown), and `2` (completed-ineligible).
2. Confirm any non-`1` status sets `frame_poisoned == true` and `vk.completion_unknown == true`, causes `read_pixels_with_source()` to return `source == "completion_unknown"` with `0` pixels and `backend_handle == 0`, and keeps `submit_batch()` returning `false`.
3. Inject a failed submit status on an engine-attached hybrid backend and verify `engine.cuda_vulkan_frame_poisoned() == true`, `_cuda_vulkan_primitive_target().is_none() == true`, `read_pixels_with_source().source == "completion_unknown"`, `read_pixels_region(0, 0, 2, 2).source == "completion_unknown"`, `read_pixels().len() == 0`, and `submit_batch() == false`.

## Scenario 4: Destructive font evidence classification and CPU demotion

1. Verify `engine2d_vulkan_font_evidence_destructive` classifies `"fence-completion-unknown"`, `"device-lost"`, and `"cleanup-failed"` as destructive (`true`), while `"font-pipeline-unavailable"` is non-destructive (`false`).
2. Call `engine._poison_vulkan_font_surface(fallback_pixels)` on a hybrid-attached `Engine2D` (`8x8`) and confirm `selected_backend_name == "vulkan-poisoned-software"`, `vulkan_font_poisoned() == true`, `cuda_vulkan_frame_poisoned() == true`, glyph replay renders onto `"cpu_fallback"` preserving prior content, and `shutdown()` clears `cuda_vulkan_backend`.

## Scenario 5: Fence-timeout and host-fallback Vulkan view poisoning

1. Verify `_note_fence_wait(true, ...)` leaves the frame clean whereas `_note_fence_wait(false, ...)` sets `frame_poisoned == true` with `"fence-timeout"` and returns `completion_unknown` on readback.
2. Mark `cv_host.vk.mark_cpu_fallback(...)` and verify `_contract_readback` rejects `"cpu_fallback"` pixels, poisons the frame, and returns `completion_unknown` with `0` pixels (and `cv_host.read_pixels().len() == 0`).

## Scenario 6: Present-downloaded host-cache attestation latch

1. Verify `_contract_readback` on a `"host_cache_after_device_copy"` result carries `backend_handle == 0` when `present_device_copy == false`, carries `(vk_ext_fb, vk.session.device)` when `present_device_copy == true` and handles match, and zeroes handles on a mismatched `backend_handle`.
2. Call `_poison_frame(...)` and verify `present_device_copy` resets to `false` and subsequent `_contract_readback` returns `"completion_unknown"` with `backend_handle == 0`.

## Scenario 7: Unattested clean-mirror re-download and acquire latch clearing

1. Verify `_force_device_download_if_unattested()` marks `vk.dirty = true` and invalidates `vk.host_mirror_valid`, `vk.host_mirror_frame_fresh`, and `vk.present_damage_valid` only when `present_device_copy == false` and `frame_poisoned == false` (leaving both latched and poisoned frames untouched).
2. Verify both `_acquire_for_vk()` and `_acquire_for_cuda()` on an initialized backend clear `present_device_copy` to `false`.

## Scenario 8: Per-frame Vulkan/CUDA ownership handoff counters

1. Verify `get_frame_handoffs()` and `end_frame_handoffs()` latch `last_frame_handoffs` and reset `frame_handoffs` to `0`, and `engine.cuda_vulkan_frame_handoffs()` reads `0` on an idle engine.

## Scenario 9: Negative handoff submit, negative FD handles, and CUDA fallback/completion guards

1. Verify `_classify_handoff_submit_failure(-1, 0, true)` returns `false`, sets `frame_poisoned == true`, and records `"submit-completion-unknown"`.
2. Verify negative external FD imports (`cuda_sffi_import_external_memory_fd(-1, 64)`, `cuda_sffi_import_external_semaphore_fd(-1)`) fail `<= 0` and `_release_interop_handles()` resets negative FD handle fields to `0`.
3. Verify `cuda.cpu_fallback_used == true` and `cuda.completion_unknown == true` cause `_acquire_for_cuda()` / `_acquire_for_vk()` to fail, poison the frame, and cause `_contract_readback` on `"device_readback"` to return `"completion_unknown"` with `0` pixels.
