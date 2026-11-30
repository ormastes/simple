# Simple 2D Vulkan & Zero-Copy CUDA/Vulkan GPU Offload

Executable source: `test/03_system/app/ui/feature/gpu_offload_2d_vulkan_cuda_spec.spl`

Source SHA-256: `5b9a9386634fdd23fddd1b3c5409fface34f093cbd5eaf35e44fa12005e488ac`

Trace: REQ-2D-OFFLOAD-001, REQ-2D-OFFLOAD-002, REQ-2D-OFFLOAD-003.

## Scenario 1: Hybrid `cuda_vulkan` backend alias resolution

1. Call `backend_canonical_name` for `"cuda_vulkan"`, `"cuda-vulkan"`, `"cuda+vulkan"`, `"cuda/vulkan"`, and `"hybrid"`.
2. Confirm every alias maps to `"cuda_vulkan"` and `backend_display_name("cuda_vulkan")` identifies the zero-copy CUDA + Vulkan interop backend.

## Scenario 2: Bit-exact 2D parity across Vulkan, CUDA, and CUDA/Vulkan

1. Render a reference 256×256 scene onto `SoftwareBackend` covering opaque/translucent fills, anti-aliased rounded rectangles, scissor clips, filled and outline circles, filled triangles, linear gradients, opaque image blits, and alpha-blended image blits.
2. For each hardware backend (`"vulkan"`, `"cuda"`, `"cuda_vulkan"`) that passes `Engine2D.probe_backend_viable`:
   - Instantiate strictly with `Engine2D.create_requested_backend(256, 256, backend)` without silent CPU fallback.
   - Render the identical 2D scene and assert 0 channel/pixel mismatches (`count_pixel_mismatches == 0`) against the software oracle.

## Scenario 3: Device provenance & bit-exact parity after `present()` on `cuda_vulkan`

1. When `probe_cuda_vulkan_2d()` succeeds on the host GPU:
   - Verify `Engine2D.probe_backend_viable("cuda_vulkan")` reports viable.
   - On a live `CudaVulkanBackend`, run `clear`, `draw_rect_filled`, `submit_batch()`, and `present()`, then verify `read_pixels_with_source()` reports `source == "host_cache_after_device_copy"`, `backend_handle == cv.vk_ext_fb`, and positive `device_identity`.
   - Perform an immediate second `read_pixels_with_source()` with nothing drawn since `present()` and verify provenance stays attested (`source == "host_cache_after_device_copy"`, `backend_handle == cv.vk_ext_fb`) with 0 pixel mismatches against the first readback.
2. Create an `Engine2D.create_requested_backend(256, 256, "cuda_vulkan")`, render the 256×256 parity scene, read back via `read_pixels_with_source()`, and verify `source == "host_cache_after_device_copy"`, positive `backend_handle` and `device_identity`, and `count_pixel_mismatches == 0` against the software oracle.

## Scenario 4: Zero-copy external FD interop handoffs & shared session reuse

1. When `probe_cuda_vulkan_2d()` succeeds on the host GPU:
   - Execute alternating CUDA (`clear`, `draw_rect_filled`, `draw_rounded_rect`) and Vulkan (`draw_image`, `draw_image_blend`) operations on one `CudaVulkanBackend` surface.
   - Verify semaphore handoffs occur in both directions (`handoff_count >= 3`, `vk_to_cuda_handoffs >= 1`, `cuda_to_vk_handoffs >= 2`) with `cuda.mirror_initialized == false` and a positive `device_uuid_identity()`.
   - Verify `read_pixels_with_source()` returns `source == "device_readback"` with a positive `backend_handle` and `65536` pixels.
2. Shut down `CudaVulkanBackend` and verify a subsequent `VulkanBackend.init_shared(128, 128)` surface initializes cleanly, clears to `0xFF112233`, and reads back exact pixels (`16384` pixels, pixel `[0] == 0xFF112233`) without device-reselection conflict or borrowed-framebuffer double-free.
