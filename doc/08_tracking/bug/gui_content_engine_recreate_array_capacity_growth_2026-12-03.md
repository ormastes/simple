# GUI content engine re-creation grows array capacity by ~59 MB each (seed JIT)

- **Found:** 2026-12-03, lane `ondevice-present` (replan item R8), while
  measuring the on-device present hop.
- **Status:** open. Pre-existing; not introduced by the hop (the pixel path
  shows the same growth, slightly more).
- **Binary:** `bin/local/simple`, seed rev `0ddecf0d828a`, features
  `vulkan,cuda`, sha256 `ea197a5440096eb5...`, cranelift JIT
  (`SIMPLE_JIT_SPEC_ENTRY=1`), NVIDIA ICD.

## What happens

`GuiContentEngineCache` releases a window's retained engine when its size or
backend changes (`_drop_at` -> `Engine2D.shutdown()`) and creates a new one.
Under the seed JIT each such re-creation leaves about 59 MB of array capacity
(`heap_array_capacity_bytes`) and the same amount of RSS allocated for the
life of the process. A window that is resized interactively re-creates its
engine on every size step.

## Measurement

1280x800 Vulkan GUI content window (label, two buttons, checkbox), 12 warm
frames, then N frames; every tenth frame the window is 16 px narrower for one
frame (two re-creations per ten frames).

| hop | resize | frames | capacity KB/frame | RSS KB/frame | engines created / released |
|---|---|---|---|---|---|
| device (`render_device_resident`) | no | 40 | 316 | 404 | 1 / 0 |
| pixel (`render_selected`) | no | 40 | 316 | 528 | 1 / 0 |
| pixel (`render_selected`) | yes | 40 | 13,719 | 12,436 | 11 / 10 |
| device (`render_device_resident`) | yes | 40 | 12,128 | 10,551 | 11 / 10 |
| device | yes | 200 | 12,128 | 12,307 | 43 / 42 |

12,128 KB x 200 frames / 40 re-creations inside the window = about 59 MB per
re-creation. The first frame of a new engine allocates 69.8 MB of array
capacity (first process frame included); a steady frame allocates 0.3 MB.

Device memory is not affected: `nvidia-smi --query-compute-apps` for the
process read 342 MiB at every sample across the 200-frame run.

## Not yet known

Which arrays stay allocated (host mirror, font atlas copies, the per-engine
font renderer), and whether `Engine2D.shutdown()` should release them or the
JIT fails to free arrays whose last holder was the engine.

## Reproduce

`test/03_system/gui/gui_content_retained_engine_spec.spl` re-creates an engine on resize; the 2026-12-03 probe that printed
`recreate_capacity_kb_per_engine=59378` drove `GuiContentEngineCache` directly with a 16 px narrower window every tenth frame.
