# DirectX Engine2D has no GPU text path, so the Vulkan/Metal font batching has nothing to port into

- **Filed:** 2026-09-05
- **Status:** FIXED (2026-12-09) — superseded by `src/lib/gc_async_mut/gpu/engine2d/backend_directx_font.spl` (`DX_SLOT_FONT_PACKED = 21` GPU packed font-atlas composite path) and live-qualified DXVK provider probe.
- **Owner surface:** `src/lib/gc_async_mut/gpu/engine2d/backend_directx.spl`,
  `src/runtime/runtime_directx_core.c`
- **Platform:** Windows (native D3D11) and Linux (DXVK). Neither is available
  on the host where this was found (aarch64-apple-darwin), so nothing below
  was executed.

## What was being ported

Vulkan received a five-commit 2D font optimization in August 2026:
`b4237c5f815` (bound frame resources), `a2eaba3a49a` (one command buffer, one
submission, one fence per frame), `ef933994d6e` (warm glyph resources),
`63687490087` (packed atlas dispatches) and `75874ef4676` (retained frames on
the same device). Metal received the equivalent on 2026-09-05.

## Why DirectX gets nothing from it

The two properties the port delivers are already true or already impossible
on this backend, for reasons that have nothing to do with the optimization:

- **One submission per frame is structural, not an optimization.** The
  DirectX backend does not submit per operation at all. It encodes a bounded
  CLEAR / FILL_RECT / opaque-IMAGE subset into a packed u32 frame-record
  stream (`DIRECTX_FRAME_MAGIC`, `DIRECTX_FRAME_RECORD_WORDS`) and executes
  the whole stream through exactly one `directx_execute_readback_checked`
  call. There is no per-quad submission to collapse.
- **There is no GPU text to batch.** Both text entrypoints delegate straight
  to the software mirror (`backend_directx.spl:221` `draw_text_bg` and `:382`
  `draw_text`, each calling `self.sw.<same>`). Text therefore never enters the
  record stream, and per this backend's own receipt rule any operation outside
  the eligible subset poisons native receipt eligibility for that frame.

## What a real DirectX font path needs

None of this exists today and none of it is a rename of existing code:

1. An HLSL compute twin of `font_atlas_composite_vulkan_glsl_source` /
   `font_atlas_composite_metal_packed_source`, added to
   `src/lib/common/gpu/font_atlas_composite.spl`, keeping the frozen word
   layout (8 header words, then 7 per glyph).
2. A new frame-record opcode for the atlas composite, plus the atlas upload
   and params buffer lifetime, alongside the existing three opcodes.
3. New `rt_directx_*` runtime entries. The current C surface has no compute
   dispatch, no fence, and no present entry at all — the whole exported set is
   open/close device, adapter identity, one execute-readback, and small pure
   helpers.
4. A Windows or DXVK host to run any of it. `-fsyntax-only` style checking
   cannot substitute: the existing C-runtime gate compiles source, it does not
   execute a device.

## Why this is a record and not a change

Writing an unverifiable D3D compute path on a machine that cannot compile,
link, or execute it would produce exactly the kind of green-looking, never-run
code the stage-binary and unbacked-extern guards exist to catch. The scope is
recorded here instead so the work is visible and can be picked up on a host
that can prove it.

---

## Addendum 2026-11-11 (lane ne6, batch p3-ne6)

**Verdict: LIVE (deferred), source-verified unchanged, host-limited.** No
codegen change was attempted: per this doc's own reasoning, writing an
unverifiable D3D compute path from a lane that cannot prove it would produce
exactly the false-evidence class the guards exist to catch.

Source state at tip (read 2026-11-11, worktree branch
work/p3-ne6-20261111):

- `src/lib/gc_async_mut/gpu/engine2d/backend_directx.spl:49-54` still carries
  the TODO citing this doc; `draw_text_bg` (:229-231) and `draw_text` (:390-392)
  still delegate to `self.sw.*` and then `_poison_native_receipt()`.
- `src/lib/common/gpu/font_atlas_composite.spl` has no HLSL/DirectX twin
  (Vulkan GLSL + Metal packed sources only).
- `src/runtime/runtime_directx_core.c` `rt_directx_*` entries remain
  submission/readback infrastructure — no compute dispatch, no fence, no
  present entry for a text path.
- Last functional touch of `backend_directx.spl` predates the filing (only the
  2026-11-07 merge shows in `git log --since=2026-09-01`).

Host-limit note: the triage host IS Windows, but closing evidence per this doc
requires the GPU text path to be IMPLEMENTED first (HLSL twin, frame opcode,
`rt_directx_*` dispatch) and then proven with a device-produced text frame on
Windows or DXVK. None of the implementation exists, so the row stays OPEN.


---

## 2026-11-13 triage — lane live-p3-l2 (work/live-p3-l2-20261113, worktree lp2-wt, base origin/release/1.0.0 tip)

**Verdict: LIVE (deferred).** Source re-check at this base: `backend_directx.spl` text entrypoints still delegate to the software mirror and poison native receipt; `font_atlas_composite.spl` still has no HLSL/DirectX twin; `runtime_directx_core.c` still exports no compute dispatch/fence/present. The lane host IS Windows, but the missing work is a device-verifiable feature (HLSL twin + frame opcode + rt_directx_* dispatch + proven text frame), not a bounded P3 defect fix; per this record's own reasoning, landing unverifiable D3D compute code from a lane that cannot prove it would be the false-evidence class the guards exist to catch. Remains with the owner who can prove it on a device host.
