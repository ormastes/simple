# Vulkan full-frame readback spends its time copying into the host mirror (2026-12-01)

**Status:** OPEN (P2) — perf. Found by the JIT size sweep
(`doc/10_metrics/ui/gpu_offload/jit_size_sweep_2026-12-01.md`).

## Symptom

Under the JIT, a Vulkan 2D frame of 3840x2160 takes ~300 ms against 54 ms on
software, although drawing takes under 1 ms and the native download 3 ms.

## Cause

`VulkanBackend.read_pixels_with_source` (`src/lib/gc_async_mut/gpu/engine2d/backend_vulkan.spl`),
full-frame path under the JIT:

```
pixels = [0u32; self.w * self.h]                   # 1.6-20.7 ms at 4K
checksum = vulkan_sffi_readback_u32_into(pixels, ...)   # 3 ms at 4K
...
self.host_buf = pixels                              # 28-278 ms at 4K, 2-4.5 ms at 1080p
```

Storing the local array into the `host_buf` field is a PLACE bind, lowered by
the seed JIT to a full `rt_array_copy`; the previous mirror is never freed
(seed array reclamation S2,
`doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md`). The
`vulkan_sffi_readback_u32_alloc` fast path is gated to the interpreter ABI and
returns `[]` under the JIT, so every JIT frame takes this route.

## Not done, and why

Filling `host_buf` in place and returning it would remove the copy, but the
returned `Engine2DReadback.pixels` would then alias a buffer the next readback
(and `_refresh_host_frame_damage`, which writes `host_buf` element-wise)
mutates; callers such as GUI content frames keep the pixels across frames.
The fix needs either seed S2 (move instead of copy for a dead local) or a
readback API whose ownership is explicit. Measure RSS as well as time: the
unfreed mirror copy is likely also a per-frame leak at 4K.

## Acceptance

4K Vulkan 2D frame with readback within 2x of the native download plus draw
(~10 ms), 0 px vs software, RSS flat over 30 frames.
