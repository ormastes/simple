# Hosted compositor Draw IR lanes still grow per frame after the frames are released (2026-12-03)

Status: OPEN (reopened 2026-12-23): the memory spec fails its 536 KB per frame bound on linux_aarch64 with the seed JIT, direct lane 10915 KB, software lane 43201 KB. The Vulkan lane was not exercised.
(`vulkan_readback_host_mirror_copy_dominates_4k_2026-12-01.md`, consumer part).

## What R5 changed

`HostCompositor` kept two frame-sized arrays per frame and now releases both
(`src/os/compositor/host_compositor_core.spl`):

- the GUI-session content frame of every GUI window (`render_selected`), given
  back when the next render input is built;
- the executor's result frame, given back after it is copied into the pixel
  backend and presented.

## What is left

`test/05_perf/memory/host_compositor_gui_frame_memory_spec.spl`, seed sha256
`a02ac5abb6f2b5db`, `SIMPLE_JIT_SPEC_ENTRY=1 simple run`, 1280x800 desktop,
one 592x464 GUI window (content frame 2,146 KB, desktop frame 8,000 KB),
50 frames with full-screen damage, array capacity KB per frame over the
render calls only, 0 px on every frame:

| lane | before | after | left |
|---|---|---|---|
| direct `render_frame` | 2,362 | 216 | retained GUI engine (todo 611) |
| `render_frame_engine2d`, software executor | 20,345 | 10,199 | 1 and 2 below |
| `render_frame_engine2d`, Vulkan executor | 12,422 | 2,277-2,606 (5 runs) | 2 below |

Only the direct lane is flat. The spec bounds the other two at what is left
plus under one content frame, so a frame kept again fails it.

### 1. Software executor: one desktop frame per full frame at the mirror seed

Measured: `executor.seed_cpu_damage_mirror()` grows array capacity by 8,000 KB
(one desktop frame) on every full frame of the software lane and by 0 on
Vulkan.

Observed: a print placed at the top of `SoftwareBackend.read_pixels_damaged`
(`src/lib/gc_async_mut/gpu/engine2d/backend_software.spl`) never fired in 108
frames, although `seed_cpu_damage_mirror` calls
`self.engine.read_pixels_damaged(256)` on each of them. Keeping the mirror
across `invalidate_mirror` and reseeding it in place changed nothing either.

Likely cause, not proven: `read_pixels_damaged` and `invalidate_damage_mirror`
are defined in the inherent `impl SoftwareBackend:` block, not in
`impl RenderBackend for SoftwareBackend:`, so the call through
`Engine2D.backend` resolves to the `RenderBackend` default, which is a full
`read_pixels()`. Which code runs instead was not traced.

Added 2026-12-03 (engine shutdown release lane): the same happens without
`Engine2D`. After `sw.read_pixels_damaged(16)` on a `SoftwareBackend` local
(JIT, 640x480), `sw.mirror.len()` is 0 and `sw.mirror_valid` is false, every
call grows array capacity by 2,400 KB, and a second read does not update the
array the first returned. So the retained mirror is never used on this seed.

Not measured: whether the retained-damage arm (`cpu_damage_pixels()`, the same
call) ever uses a retained mirror on this lane. The spec damages the full
screen every frame and never takes that arm.

Not released by the caller: the contract of `read_pixels_damaged` is a
borrowed mirror ("valid only until the next read"), so a caller cannot prove
it is the only holder.

### 2. Both executors: per-frame growth inside the render call

Measured: 1,983-2,061 KB per frame inside the executor's render call on both
lanes, after the result frame is accounted for.

**Corrected 2026-12-03 (lane `gui-host-mem-growth`).** The earlier
attribution here, a clipped copy of the content image in
`_engine2d_draw_ir_materialize_image_damage`, was wrong: instrumented, the
`wm.content` image command cost 0-1 KB per frame. About 1.7 MB of the growth
was the WM title batch switching back to the bundled (registry-managed) GUI
face every frame, which re-read and re-hashed the 1.7 MB face file and kept
the copy. Fixed by the managed-face memo `_managed_face_load`
(`src/lib/nogc_sync_mut/text_layout/font_renderer.spl`,
`test/01_unit/lib/nogc_sync_mut/text_layout/managed_face_memo_spec.spl`).

Same binary (sha256 `ea197a5440096eb5`), 50 frames, KB per frame over the
render calls: Vulkan 2,277 -> 612, software 10,199 -> 8,523, direct 216. The
spec bounds are tightened to Vulkan 1,200 and software 9,000.

**Left: about 612 KB per frame of per-draw scratch, no single owner.**
Attributed by instrumentation, per frame: box shadows
(`engine2d_draw_ir_render_typed_outer_shadows` -> `draw_shadow_rect_outside`)
about 97-122 KB per material rect; glass
(`_engine2d_draw_ir_render_glass_material`) 20-61 KB; each text run about
17 KB; the root rect 150 KB and body rect 185 KB; the content engine's widget
tree render about 222 KB (todo 611). Likely fresh `[u8]`/`[u32]` arrays built
for each Vulkan dispatch (for example the `_pixels_to_bytes` calls in
`backend_vulkan.spl`) that the seed JIT never frees. Not fixed.

## Callers audited and not changed

- **`DesktopShell.runtime_content_frames`**
  (`src/os/desktop/_DesktopShell/shell_runtime_methods.spl:455`) keeps one GUI
  frame per window per call. One of its two consumers returns the frames to an
  outside caller (`rv64_wm_render_inputs_for_snapshot`), and it is the
  in-guest SimpleOS path, which this host lane cannot run. SimpleOS is deferred
  by the owner decision of 2026-12-01.
- **Office native host** (`src/app/office/gui_native_host.spl`): the replaced
  frame is now released, but `_office_render_state` creates and shuts down one
  engine per frame and the seed JIT does not free a dead engine's buffers
  (todo 611 (a)). 4,585 KB per frame is left at 960x600 (frame 4,500 KB). A
  retained engine, as `IdeGuiFrameEngine` has, would remove it.
- **Caret Suite native host** (`src/app/llm_caret/cs_gui_native_host.spl:125`):
  same replace-the-last-frame shape as IDE and Office. Not changed, because
  its closure does not compile under the JIT on this tree, so no red or green
  run exists: `src/app/llm_caret/workbench/roster_order.spl:19:9: ambiguous
  call to _contains: argument of class SessionId selects none of the
  overloads`. Seen once, not investigated.
- **Browser shell** (`src/app/browser/interactive_shell.spl:430-439`):
  `last_page_pixels` is assigned on every page render and read nowhere, which
  is one full copy of the page frame per render, and `content_frame` is not
  released. Its ownership is mixed (the `cpu-session` arm of
  `browser_render_html_with_backend` returns session pixels). Not changed: the
  browser closure fails HIR lowering under the JIT (`SIMPLE_JIT_STRICT: no
  method trim on Result<..>`), so the path could not be driven. Seen once, not
  investigated.
- **`simpleos_gpu_host/daemon_runner.spl:452`**: one engine and one readback
  per guest request, written to shared memory and dropped. Needs the guest
  transport to drive.
- **`_ide_present` / `_office_present`**: `argb_u32_to_xrgb_i64` allocates one
  `[i64]` frame per present. Needs an OS window to drive, and `host_heap` has
  no `[i64]` release.
- **Render-once tools** (`wm_compare` producers, `ui_showcase`,
  `chrome_showcase`, `ide/main.spl:139`, `model3d`, `game.rollball`): one frame
  per process or per capture, not per-frame hosts.
- **`Compositor.render_all`** (`src/os/compositor/compositor.spl:2768`) already
  releases its GUI frame.

## Acceptance

Both Draw IR lanes of the spec within a quarter content frame per frame, at
0 px, with `SIMPLE_MEM_HARDEN=1` and `SIMPLE_ARRAY_FREE_QUARANTINE=1` clean.

## 2026-12-08 ARM64 Part 1 fix & verification

- **Status:** `open` (Part 1 trait-dispatch defect fixed; Part 2 ~612 KB/frame per-draw scratch + seed JIT/Vulkan verification remain open).
- **Part 1 fix (`src/lib/gc_async_mut/gpu/engine2d/backend_software.spl`):** Moved `read_pixels_damaged` and `invalidate_damage_mirror` into `impl RenderBackend for SoftwareBackend:` (removing duplicates from inherent `impl SoftwareBackend:`, with `invalidate_mirror` delegating to `invalidate_damage_mirror`) so `Engine2D.backend` trait dispatch invokes `SoftwareBackend`'s retained mirror instead of `RenderBackend`'s full-frame `read_pixels()` default.
- Added regression test in `test/01_unit/gpu/engine2d_invalidate_damage_mirror_spec.spl` proving `Engine2D` (`"software"`) retains the mirror across `present()` and reseeds after `invalidate_damage_mirror()`.
- Live ARM64 Linux runs:
  - `test/01_unit/gpu/engine2d_invalidate_damage_mirror_spec.spl` (`--mode=interpreter`): **2/2 PASS** (`outcome=OK`).
  - `test/01_unit/lib/gc_async_mut/gpu/engine2d/backend_software_outline_damage_spec.spl` (`--mode=interpreter`): **5/5 PASS** (`outcome=OK`).
  - `test/01_unit/lib/gpu/engine2d/backend_software_damage_spec.spl` (`--mode=interpreter`): **22/22 PASS** (`outcome=OK`).
  - `test/01_unit/lib/gpu/engine2d/engine_retained_cpu_readback_spec.spl` (`--mode=interpreter`): **1/1 PASS** (`outcome=OK`).
  - `test/01_unit/lib/nogc_sync_mut/text_layout/managed_face_memo_spec.spl` (`--mode=interpreter`): **0/1 FAIL** (`undefined field '_handle': cannot access field on value of type 'i64'` due to `mutex_new` collision on Dec 5 seed).
  - `test/05_perf/memory/host_compositor_gui_frame_memory_spec.spl`: `0/3` FAIL under `SIMPLE_JIT_SPEC_ENTRY=1 simple run` (`undefined field '_handle': cannot access field on value of type 'i64'`); `executed=0` (`0/0`) under `--mode=interpreter` (`HIR lowering error: ambiguous call to env_get`).

### Update (2026-12-08 FIX-P2-COMP-DRAWIR)

- **Code changes:**
  - `src/lib/gc_async_mut/gpu/engine2d/backend_software.spl`: preserved `self.mirror` allocation in `SoftwareBackend.invalidate_damage_mirror` (setting `self.mirror_valid = false` instead of dropping the buffer) and reseeded matching-size buffers in-place via `write_span` in `SoftwareBackend.read_pixels_damaged` using local take+put-back so host mirror capacity stays bounded across invalidate/reseed cycles.
  - `src/lib/gc_async_mut/gpu/engine2d/draw_ir_adv.spl`: released sole-owner `knockout_pre` and `knockout_out` `[u32]` scratch buffers on host-memory backends (`cpu`, `cpu_simd`, `software`, `cuda`, `baremetal`) in the box shadow-knockout path.
- **Verification (`SIMPLE_LIB=.../src` against Dec 5 `/home/yoon/dev/simple/bin/local/simple`, `--mode=interpreter`):**
  - `test/01_unit/gpu/engine2d_invalidate_damage_mirror_spec.spl` (includes added prevention spec `"reuses the sized mirror across repeated invalidate_damage_mirror full reseeds"`): **3 total, 3 passed, 0 failed** (`outcome=OK`).
  - `test/01_unit/lib/gc_async_mut/ui/gui_content_renderer_spec.spl`: **7 total, 7 passed, 0 failed** (`outcome=OK`).
  - `test/05_perf/memory/host_compositor_gui_frame_memory_spec.spl`: `--mode=interpreter` -> `outcome=ERROR declared>=3 executed=0 passed=0 failed=0`; `SIMPLE_JIT_SPEC_ENTRY=1 simple run` -> timed out at 50s (`exit 124`).
- **Status:** Remains `open` because Part 2 (~612 KB/frame per-draw scratch across shadow/glass/text/root/content) and live 50-frame JIT/Vulkan verification in `host_compositor_gui_frame_memory_spec.spl` cannot pass on the Dec 5 seed here.

## 2026-12-09 GB10 Linux Wave 1 Update
- Fixed `mutex.spl` cross-module visibility/exports and `interpreter_native.spl` `_native_js_err_msg` HIR JIT de-opt so `host_compositor_gui_frame_memory_spec.spl` starts under `SIMPLE_JIT_SPEC_ENTRY=1` without failing at module load.
- Still open: `host_compositor_gui_frame_memory_spec.spl` timed out at 90s on the shared host (web showcase transitive `Pair.key` HIR JIT fallback + Part 2 per-draw scratch remains open).

## 2026-12-17 Update (plan2-wave2 A3 — blocked)

- **Status:** `blocked (2026-12-17, vulkan_scratch_fix_outstanding)` (matches `doc/08_tracking/bug/db/host_compositor_draw_ir_frame_residue_2026-12-03.sdn`).
- **Software lane unblocked & measured (2026-12-16):** Commit `33e8300d346` (`src/lib/nogc_async_mut/fs/path.spl` and `src/lib/nogc_sync_mut/fs/path.spl` explicitly select `env_get`) resolved the HIR `env_get` ambiguity that dropped the reproducer to the interpreter (`outcome=ERROR`, `executed=0`). Under `SIMPLE_JIT_SPEC_ENTRY=1` on `windows_x86_64` (seed sha256 `6a41f4bbd2b6`), `test/05_perf/memory/host_compositor_gui_frame_memory_spec.spl` now passes **3/3** (direct `158 KB/frame`, `engine2d-software` `404 KB/frame`, within the `536 KB` quarter content frame budget); prevention spec `test/01_unit/gpu/engine2d_invalidate_damage_mirror_spec.spl` passes **3/3**.
- **Blocker (`vulkan_scratch_fix_outstanding`, kind `vulkan_enabled_binary`):** Only the software lane is fixed; the Part 2 ~612 KB/frame per-draw Vulkan scratch (`_pixels_to_bytes` arrays in `src/lib/gc_async_mut/gpu/engine2d/backend_vulkan.spl:1342,2334` and `src/lib/gc_async_mut/gpu/engine2d/draw_ir_adv.spl`) is still outstanding remaining work, not only missing proof. The bootstrap seed is built without the `vulkan` feature (probe not initialized; `execution=native` route gate refused from the seed).
- **Resume condition:** Implement the 612 KB/frame per-draw Vulkan scratch release in `backend_vulkan.spl` and `draw_ir_adv.spl` on a Vulkan-enabled native binary and verify both Draw IR lanes within a quarter content frame per frame at 0 px with `SIMPLE_MEM_HARDEN=1 SIMPLE_ARRAY_FREE_QUARANTINE=1` clean.

## 2026-12-18 Update (unmerged-audit cherry-pick from `work/subsystem5-compositor-drawir-20261211` — blocked on Vulkan verification)

- **Code landed:** Cherry-picked the sole-owner Draw IR scratch release repair (`aa65c2f7f5c`) onto `release/1.0.0`: added `@representation_boundary` generic `heap_release_sole_array<T>` in `src/lib/nogc_sync_mut/sffi/host_heap.spl` and released per-draw sole-owner scratch across `helpers/blur_kernel.spl`, `draw_ir_glass_material.spl`, `draw_ir_box_effects.spl`, `draw_ir_adv.spl`, `engine.spl`, `backend_vulkan.spl`, `backend_vulkan_font.spl`, and `backend_vulkan_helpers.spl`. Tightened `MAX_DRAW_IR_VULKAN_KB_PER_FRAME` and `MAX_DRAW_IR_SOFTWARE_KB_PER_FRAME` in `test/05_perf/memory/host_compositor_gui_frame_memory_spec.spl` to `536` KB/frame (quarter content frame).
- **Verification on `release/1.0.0`:**
  - `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe test ... --mode=interpreter` passed: `draw_ir_box_effects_spec.spl` (10/10), `draw_ir_glass_material_spec.spl` (6/6), `draw_ir_adv_spec.spl` (71/71), `backend_vulkan_demotion_recovery_spec.spl` (7/7), `engine2d_invalidate_damage_mirror_spec.spl` (3/3), `engine2d_shadow_rect_twin_formula_spec.spl` (3/3), `rrect_fill_aa_1x_chrome159_spec.spl` (4/4), `rrect_fill_aaa_corners_1x_chrome159_spec.spl` (3/3), `rrect_stroke_border_4x_chrome159_spec.spl` (3/3).
  - `bootstrap-rc-1.0.0-rc.76/simple.exe native-build --backend llvm --emit-object --threads 1 test/05_perf/memory/host_compositor_gui_frame_memory_spec.spl`: 695/695 modules passed Parse and HIR lowering with 0 failures (`host_heap`, `blur_kernel`, `draw_ir_*`, `backend_vulkan*`, `engine`, spec).
- **Remaining blocker (`vulkan_enabled_binary`):** Vulkan-enabled native execution of `host_compositor_gui_frame_memory_spec.spl` (`SIMPLE_MEM_HARDEN=1 SIMPLE_ARRAY_FREE_QUARANTINE=1`) was not exercised on this Windows host (Dec 10 seed panicked in `cranelift-jit-0.116.1/src/backend.rs:307:82`; no Vulkan-enabled native binary present). Status remains `blocked` until a Vulkan-enabled binary verifies both Draw IR lanes at `<= 536` KB/frame and 0 px mismatch.
