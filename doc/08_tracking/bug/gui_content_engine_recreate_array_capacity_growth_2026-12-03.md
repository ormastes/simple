# GUI content engine re-creation grows array capacity by ~59 MB each (seed JIT)

- **Found:** 2026-12-03, lane `ondevice-present` (replan item R8), while
  measuring the on-device present hop.
- **Status:** CLOSED 2026-12-03 (lane `gui-host-mem-growth`, branch
  `work/gui-host-mem-growth-20261203155640`). Pre-existing; not introduced by
  the hop. 57,395 KB -> 20 KB per re-creation.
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

## Root cause (found 2026-12-03)

Three retained copies, all on the first text run of a fresh engine:

1. **Atlas park copy.** `self.font_atlas_deferred_pixels = batch.atlas_pixels`
   (`backend_vulkan_font.spl`) copied the 1024x1024 glyph atlas (8,192 KB)
   under the seed JIT, and the replaced field value was never freed.
2. **Atlas drain copy.** The drain (`backend_vulkan_helpers.spl`) bound the
   parked field to a local and reset the field: one more 8,192 KB copy.
   Both are the JIT field-store copy filed as
   `seed_jit_array_field_store_copies_whole_array_2026-12-03.md`.
3. **Font renderer rebuild.** Each new engine built a new font owner, and
   the managed (registry-pinned) GUI face was re-read and re-hashed (1.7 MB
   file, kept per load).

## Fix

- `VulkanFontAtlasUploadPixels` holder class: the park and the drain move a
  holder, which the JIT does not copy (`backend_vulkan.spl`,
  `backend_vulkan_font.spl`, `backend_vulkan_helpers.spl`).
- `GuiContentEngineCache._replace_at` takes the dying engine's font owner
  (`Engine2D.take_font_owner`) before `shutdown()`, and the next engine for
  that cache adopts it (`_with_spare_fonts` -> `adopt_font_owner`). A failed
  engine still goes through `_drop_at`; `release_all` clears the spare.
- `_managed_face_load` (`font_renderer.spl`): per-path memo of the validated
  managed face bytes, keyed by path, registry identity, asset root and
  runtime mode, bounded like the unmanaged memo.

## After

`test/05_perf/memory/gui_content_host_churn_memory_spec.spl`, same binary,
device hop, 40 frames, growth per re-creation over the same churn without
resize: **57,395 KB before, 20 KB after**, 0 refused, 0 mismatched px
against a fresh host given the same resize request.

## Reproduce

`test/03_system/gui/gui_content_retained_engine_spec.spl` re-creates an engine on resize; the 2026-12-03 probe that printed
`recreate_capacity_kb_per_engine=59378` drove `GuiContentEngineCache` directly with a 16 px narrower window every tenth frame.
