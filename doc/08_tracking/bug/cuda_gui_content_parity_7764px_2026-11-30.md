# CUDA GUI content renders 7764 px off the software oracle while reporting success (2026-11-30)

**Status:** open. Pre-existing on `origin/release/1.0.0` (`ab7ac9103ea`). Found by lane
`work/gpu-w5-guiperf-20261130` while it added the GUI perf ratchet. Not caused by the
retained per-window engine: the one-shot producer shows the same count.

## Symptom

The GUI content producer (`src/lib/gc_async_mut/ui/gui_content_renderer.spl`) renders the
152x84 settings-form scene (label, two buttons, checkbox; default host WM theme) on the
`cuda` backend. Each frame comes back with `readback.source == "device_readback"` and an
empty `fallback_reason` / `gpu_fallback_reason`. But 7764 of 12768 pixels differ from the
`software` oracle. The count is the same on every frame and on both paths:

```
oneshot cuda src=device_readback fb= mism=7764
retained cuda frame=0 src=device_readback fb= mism=7764 created=1
retained cuda frame=2 src=device_readback fb= mism=7764 created=1
oneshot vulkan src=device_readback fb= mism=0
retained vulkan frame=2 src=device_readback fb= mism=0 created=1
```

Seed `/home/yoon/.cache/cargo-target-gpu-w4/release/simple` (sha256 prefix
`8bbad247f3b46666`, 63259176 B, `--features vulkan,cuda`), nvidia host.

## Impact

`SIMPLE_GUI_BACKEND=cuda` makes the hosted compositor show wrong GUI-window pixels, and the
receipt (`gui_content_receipts`) reports a clean device frame. The strict GPU check
(`_gui_gpu_lane_failure_reason`) checks provenance, not pixels, so it cannot catch this.
The 2D parity scene on the CUDA lane is 0 px (`gpu_offload_2d_perf_spec.spl`), so the
divergence is in a Draw IR composition feature the GUI scene uses. The likely candidates
are text, glass, or rounded widget chrome. It has not been bisected.

## Reproduce

```
VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/nvidia_icd.json \
  bin/simple test test/05_perf/gui/gpu_offload_gui_cuda_parity_spec.spl   # in-development, RED
```

## Acceptance

`gpu_offload_gui_cuda_parity_spec.spl` is green (0 px on the one-shot and retained paths).
Then drop its `@tag:in-development`, add `cuda` to `gpu_offload_gui_perf_spec.spl`, and add
a measured `gui_cuda_permille` row to `test/05_perf/gui/gpu_offload_perf_budgets.sdn`.
