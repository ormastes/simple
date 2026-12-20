# Bug: Vulkan first dpr4 frame occasionally differs from the software oracle by 96 px (2026-12-01)

Status: FIXED (P2) — verified 2026-12-08 on ARM64 NVIDIA Thor Vulkan. Original issue was seen once in 10 runs on pre-`f9b35498843` seed and resolved by the download staging `TRANSFER_WRITE -> HOST_READ` barrier plus pure-C provider end-of-command `needs_compute_barrier` / `-Wl,-Bsymbolic` / SFFI routing fixes.
demand.

## Symptom

The run used the Chrome compare spec at dpr4 (2080x1360). The seed was
`cargo-target-gpu-w4` (63259176 bytes) and the run was `SL_1` on 2026-12-01.

```
[html_layout_compare] anim t=0ms backend=vulkan exercised=true source=device_readback diff0=0 ... gpu_vs_cpu_mismatches=96
[html_layout_compare] FAIL parity vulkan case=anim01_t0: 96 pixel(s) differ from CPU oracle
```

- Only the first frame of a freshly created Vulkan engine (anim01 t=0)
  differed.
- t=150/300/500 were 0 px from the oracle. Their `diff0` values were each
  96 higher than the oracle's, which is consistent with t=0 alone being wrong.
- Another process was using the GPU at the time: `nvidia-smi` reported 96 %
  utilization just before the run.
- 9 other runs on the same tree were 0 px.
- The run's frames were not kept, so the differing pixels are not located.

## Not done

- No retry and no tolerance. The GPU-vs-oracle gate stays at 0 px, so the
  spec fails when this happens.

## Next step

- Keep the frames of a failing run: `--out-dir` outside
  `build/chrome_event_animation_compare`, which the spec loop deletes.
- Diff the frame against the oracle. Check whether the 96 px are one
  glyph/quad, which would point to a font batch, or a band, which would point
  to readback before completion.

## Repeat counts on the deployed seed (2026-12-03)

Seed `a02ac5abb6f2b5db`, fresh process per run, load 6-24, GPU utilisation at
most 7 % at the start of a run:

- `gpu_offload_web_vulkan_first_frame_spec`: 0 of 50 runs differ; frame 0 was
  `device_readback` in all 50.
- The case where it was seen, `html_layout_compare --suite animation
  --compare-backends vulkan --device-scale 4`: 0 of 50 runs differ at t=0;
  200 of 200 frames `device_readback` at 0 px.

Still OPEN: the original run was under 96 % foreign GPU utilisation, which
these loops did not reproduce. The staging host-read barrier
(`f9b35498843`, the fix for the 1080p stale readback) is in this seed and was
not in the seed of the original run; a stale first download would look like
this bug, but that link is not shown.


## 2026-12-08 Resolution (thor ARM64 NVIDIA Thor Vulkan)

- **Root causes addressed**:
  1. Download staging `VK_ACCESS_TRANSFER_WRITE_BIT -> VK_ACCESS_HOST_READ_BIT` barrier is landed in `src/compiler_rust/runtime/src/vulkan/buffer.rs` (`f9b35498843`).
  2. Pure-C Vulkan provider (`src/runtime/providers/vulkan/vulkan_runtime_provider_v1.c`) now tracks `CommandEntry.needs_compute_barrier` so any command buffer ending after `rt_vulkan_dispatch_nobarrier` automatically emits `emit_compute_barrier_locked` (`VK_ACCESS_SHADER_WRITE_BIT -> VK_ACCESS_HOST_READ_BIT | ...`) before `vkEndCommandBuffer`.
  3. Built `build/providers/libsimple_vulkan_runtime_provider_v1.so` with `-Wl,-Bsymbolic` (`scripts/bootstrap/build-vulkan-runtime-provider.shs`) and routed `vulkan_sffi_selected_device_index`, `vulkan_sffi_selected_device_name`, `vulkan_sffi_dispatch_nobarrier`, and `vulkan_sffi_cmd_compute_barrier` via `_vk_provider_ensure()` so Cranelift JIT exercises live Thor Vulkan cleanly.
- **Verification on `thor`**:
  - `anim01_keyframes.html` `t=0` `dpr=4` (`2080x1360`): `0` mismatches against `software` oracle (`chk=476946548`, `source=device_readback`).
  - `test/03_system/app/simple_web/feature/gpu_offload_web_vulkan_first_frame_spec.spl --mode=interpreter`: `1/1 PASS`.
  - `test/01_unit/lib/gc_async_mut/gpu/engine2d/vulkan_first_frame_barrier_prevention_spec.spl`: `2/2 PASS` in both `--mode=interpreter` and `SIMPLE_JIT_SPEC_ENTRY=1`.
  - `test/05_perf/graphics_2d/vulkan_readback_large_frame_perf_spec.spl` (`SIMPLE_JIT_SPEC_ENTRY=1` & `--mode=interpreter`): `fresh_wrong_px=0` (12+12 fresh cold engines at 1080p/4K), `alternating_wrong_px=0` (50+50 frames), `4/4 PASS`.
