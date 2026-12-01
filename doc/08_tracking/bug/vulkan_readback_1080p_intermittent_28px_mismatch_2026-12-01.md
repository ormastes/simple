# Vulkan readback at 1920x1080 once differed from software by 28 px under the JIT (2026-12-01)

**Status:** open, not reproduced. **Severity:** P3 (one occurrence).

## Symptom

`SIMPLE_JIT_SPEC_ENTRY=1 simple run test/05_perf/graphics_2d/vulkan_readback_large_frame_perf_spec.spl`,
NVIDIA ICD, under the shared GPU perf lock, another GPU spec sweep queued on
the same lock:

```
[perf] vulkan readback 1920x1080: engine=jit order=software_first frames=released ... mismatches=28 not_device=0
```

`cuda_vulkan` at 1920x1080 and both lanes at 3840x2160 had 0 in the same run.
The spec failed its third example (`Expected 28 to equal 0`).

## Occurrence

One of 4 runs on seed `8ef66ef9979587d6` (array-release slice S3). 0 of 4 runs
on the base seed `00dcf451f1d4cf9e` (tree `26ef06d9e0c`).

## What was ruled out

The seed change of that run. A probe of the same scene (60 frames, `vulkan`,
1920x1080, each frame released by the caller, 3 runs per seed) had 0
mismatches on both seeds, and the per-frame heap counters were identical on
both: 3 frees and 359-362 allocations per frame. The S3 release sites
compiled into the spec are in text, font and hash helpers and in the masked
gradient path; none of them runs in this frame loop.

## Not known

Which frame and which pixels. The spec prints only the total. Whether the
base seed can show it: 4 spec runs and 3 probe runs are too few to say.
