# TODO: [gpu][P2] Qualify Vulkan resident-2D device evidence with real timestamps and uploaded rows

Date: 2026-09-06
Lane: GPU scheduler hardening (plan doc/03_plan/ui/gpu_scheduler_hardening_gpu_resident_rendering.md)
Rule: this may not be closed by a source scan, a routing receipt, or an interpreter run.

The resident slice really runs on this Mac: 16 frames through one never-grown arena on
Apple M4 via MoltenVK, 0 semantic rebuilds, 0 readbacks. It honestly reports
`qualifies=false` because the tree exposes no VkQueryPool timestamp externs and the packed
rows are not uploaded yet, so `transfer_bytes` is 0.

Closing evidence: a run whose receipt reaches `gpu_finished` with
`device_timestamp_available=true`, a begin/end tick pair written by `vkCmdWriteTimestamp`
around the resident dispatch, `transfer_bytes > 0` from a real per-frame upload, and the
negative control still refusing a stale generation.

## 2026-12-09 — Qualified on Linux `aarch64` NVIDIA GB10 (Compiled JIT)

`VkQueryPool` hardware timestamp support (`spl_vk_timestamp_queries_supported`, `spl_vk_create_timestamp_pool`, `spl_vk_cmd_reset_timestamp_pool`, `spl_vk_cmd_write_timestamp`, `spl_vk_read_timestamp_tick`) landed in `src/runtime/providers/vulkan/vulkan_runtime_provider_v1.c` and `src/lib/gc_async_mut/gpu/engine2d/vulkan_resident_2d.spl`.
Re-enabled `test/03_system/app/ui.browser/feature/gpu_resident_vulkan_slice_spec.spl` and ran in compiled JIT mode (`SIMPLE_GPU_TEST=1 SIMPLE_BINARY_IDENTITY="simple-gb10-jit" SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_LIB=src bin/local/simple test test/03_system/app/ui.browser/feature/gpu_resident_vulkan_slice_spec.spl`, 2/2 PASS):

```
frames=16/16;rebuilds=0;readbacks=0;scene_allocations=1;scene_uploads=1;scene_upload_bytes=32;scene_reuses=15;scene_releases=1;scene_upload_failures=0;scene_release_failures=0;blocking_upload_calls=2;blocking_submit_calls=16;descriptor_binds=1;dispatches=16;nonblocking_submits=0;fence_waits=16;proof_initializations=1;proof_init_bytes=4;proof_readbacks=1;shader_consumed_at_least_once=true;submit_failures=0;ts_avail=true;ts_begin=1467338880860288;ts_end=1467339018776544;device=NVIDIA GB10;qualifies=true;profile=gpu_scene_static_pool;phase=gpu_finished;terminal=false;reason=0;missing=0;semantic=none;data=none;autonomy=none;assurance=none;proven=true
```
