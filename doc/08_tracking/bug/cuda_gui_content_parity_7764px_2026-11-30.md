# CUDA GUI content (cuda, cuda_vulkan) renders 7764 px off the software oracle while reporting success (2026-11-30)

**Status:** FIXED 2026-12-01 (see Root cause). Was P1. Pre-existing on `origin/release/1.0.0` (`ab7ac9103ea`). Found by lane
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

## Update after rebase onto `a6264450956` (#13131, #13132 CUDA LCD kernel, #13136)

The count is unchanged. The `cuda_vulkan` lane shows the same 7764 px on both paths:

```
oneshot cuda src=device_readback fb= mism=7764
oneshot cuda_vulkan src=device_readback fb= mism=7764
retained cuda_vulkan frame=2 src=device_readback fb= mism=7764 created=1
```

The same `cuda` and `cuda_vulkan` lanes render the Simple Web perf page (320x200: h1, text,
a rounded box, a list, a button) with `device_readback` and 0 px on both web entries
(`simple_web_render_html_to_readback_with_engine2d_backend` and the compare app's
`simple_web_layout_render_html_readback_engine2d_result_with_images`). So the divergence is
specific to the GUI widget Draw IR, for example the window-surface glass or widget chrome,
and not to general text or rect rendering.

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

## Root cause (2026-12-01)

Bisected by rendering the empty GUI scene command by command on software and
cuda: command #0 (`root-surface-initializer`) matched, and command #1, the root
window surface with `wm-material-request=window-surface-glass`, produced all
11680 differing pixels. The cuda frame held the rect's flat colour
`0xFF1E1E23` where software held the blurred, saturated glass.

The theme producer (`src/lib/common/ui/theme_draw_ir_material.spl`,
`_theme_draw_ir_cpu_glass`) grants the glass capability per backend target and
listed `cpu`, `software`, `cpu_simd` and `vulkan`, not `cuda` or `cuda_vulkan`.
Those targets got `backdrop-filter-capability=unavailable`, so
`_engine2d_draw_ir_render_glass_material` refused the material and the box drew
its solid fallback fill. The engine itself was fine: with the capability
granted, cuda (no device glass kernel: `device-glass-dispatch-not-supported`)
takes the CPU twin over `read_pixels` + `draw_image`, and cuda_vulkan tries the
Vulkan device glass first.

Fix: add `cuda` and `cuda_vulkan` to `_theme_draw_ir_cpu_glass`. Red before:
`oneshot cuda ... mism=7764`. Green after: `[lane] gui cuda: exercised
oneshot_mismatches=0 retained_mismatches=0` and the same for cuda_vulkan (seed
with #13160). The parity spec dropped `@tag:in-development`; both lanes joined
`gpu_offload_gui_perf_spec.spl` with budget rows.
