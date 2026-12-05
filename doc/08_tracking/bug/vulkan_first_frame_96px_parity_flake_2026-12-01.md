# Bug: Vulkan first dpr4 frame occasionally differs from the software oracle by 96 px (2026-12-01)

Status: OPEN (P2). It was seen once in 10 runs and has not been reproduced on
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
