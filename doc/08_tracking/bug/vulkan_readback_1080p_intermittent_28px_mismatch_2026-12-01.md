# Vulkan readback intermittently served the previous download's pixels (2026-12-01)

**Status:** fixed and verified on the deployed seed `a02ac5abb6f2b5db` (2026-12-03): 0 wrong pixels in 50 runs, see "Verification on the deployed seed".
**Severity:** P1. A wrong frame was labelled `device_readback`.

## Symptom

`SIMPLE_JIT_SPEC_ENTRY=1 simple run test/05_perf/graphics_2d/vulkan_readback_large_frame_perf_spec.spl`
on the NVIDIA GB10 (aarch64, unified memory) intermittently printed
`vulkan readback 1920x1080 ... mismatches=28` (also 32 and 224). `cuda_vulkan`
and 4K stayed at 0.

Adjudication across 10 spec runs per seed:

| seed | failing runs |
|---|---|
| base `00dcf451f1d4cf9e` | 2/10 |
| S3 `8ef66ef9979587d6` | 1/4, then 0/10 |

The bug did not depend on the seed: the same defect is present in every seed
before the fix.

## Localisation

The spec now prints the index, bounding box and first pixels of each frame
that differs.

- A repro hit (base seed, 1 of 10 runs of a 60-frame copy):
  `frame=0 px=192 bbox=(0,0)-(479,0) got=0xFF102030 want=0xFF101824`.
  - Only the first frame of the fresh 1080p engine was wrong.
  - Every wrong pixel held the colour that the spec's previous 200x120
    backend had last downloaded.
- Re-downloading that frame without redrawing it returned 0 wrong pixels.
  The device framebuffer was correct, so the download, not the draw, served
  stale bytes.
- A retained engine whose colour changes every frame shows the same fault.
  Base seed: frames 8, 12, 30 and 49 of 50 each returned the previous frame's
  colour, 32 to 6829 px per frame and 8173 px in total.
  - In the original spec every frame is identical, so a stale readback looks
    correct. That is why only the first frame after a different-colour
    backend ever failed, and why `cuda_vulkan` and 4K looked clean: the lane
    that ran before each of them left the same background colour.
- The fence wait itself was complete: `SIMPLE_VK_DL_TRACE=1` showed normal
  `submit_fence_us` (about 80 us for 8 MB) on bad cycles.

## Root cause

`vulkan/buffer.rs` `copy_to_staging`, `copy_rows_to_staging` and
`copy_regions_to_staging` copy into the host-mapped staging buffer and wait on
the fence. A fence's memory dependency covers device accesses only. Without a
`TRANSFER_WRITE -> HOST_READ` dependency (destination stage `HOST`), the host is
not guaranteed to see the copy's writes, and the GB10 sometimes returned what
that memory held before. Every staging memory type on this device is
`HOST_COHERENT`, so no `vkInvalidateMappedMemoryRanges` is involved.

## Fix

A buffer barrier on the staging buffer after every download copy
(`download_host_barrier_masks`, `record_staging_host_read_barrier`). It has a
unit test that pins the masks.

## Evidence (seed sha256 prefixes)

| seed | spec runs failing on freshness or parity | stale readbacks in the loaded probe |
|---|---|---|
| fixed `0827fb094475e83a` | 0/9 | 0/2400 |
| deployed `db800f2d82523104` | 3/9 (32 px fresh; 49 px alternating; original parity gate frame 0, 32 px at (0..31,0)) | 41/2400 |
| base `00dcf451f1d4cf9e` | 0/5 here; 8173 px in an earlier run | 0/2400 here; 4 to 9 of 40 first frames in earlier cycle runs |

- Spec runs: 9 per seed, in alternating order under the GPU perf lock.
  The freshness gate covers both lanes at 1080p and 4K, with 12
  fresh-engine first frames and 50 alternating frames each.
- Timing under the lock (load average about 55, 4 alternating runs per seed):
  - `vulkan` median at 1080p: fixed 6055, 6324, 9397 and 12837 us; deployed
    6411, 7362, 10826 and 13209 us.
  - At 4K: fixed 22.1 to 32.9 ms; deployed 22.5 to 46.9 ms.
  - The runs overlap, so no regression is visible above the noise.
- Probe: 4 processes x 60 cycles x 10 frames, run under 10 busy CPU loops.

The rate changes with host load. Seen per process, the bug appears in 0-25 % of
runs, so a pass on an unfixed seed is common.

## Related

`vulkan_first_frame_96px_parity_flake_2026-12-01.md` also failed on the first
frame of a fresh Vulkan engine on this host. That frame goes through the same
download path, so this fix is the likely cause, but that has not been
re-measured.

## Verification on the deployed seed (2026-12-03)

Seed `a02ac5abb6f2b5db` (built from `04c67a0a3cd`, which contains
`f9b35498843`), 50 fresh processes of the spec under the JIT, load 6-24, other
sessions using the device. Vulkan at 1920x1080: 600 fresh first frames after a
different-colour download, 2,500 frames whose colour changes every frame and
600 steady frames, 0 wrong pixels. The same counts at 3840x2160 and on
`cuda_vulkan` (43 runs exercised): 0 wrong pixels. Todo row 514 closed.
Table: `doc/10_metrics/ui/gpu_offload/rebaseline_seed_a02ac5ab_2026-12-03.md`.
