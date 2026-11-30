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
