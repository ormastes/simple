# Host WM Performance Audit, Root-Cause Analysis & Pure-Simple Fixes (2026-12-27)

## 1. Executive Summary & Design Goals

This document records the full root-cause audit and pure-Simple architectural fixes for interactive latency, memory churn, and visual polish in the SimpleOS Live Host Window Manager (`src/app/liquid_showcase/wm_desktop_live.spl`) and its shared Studio UI rendering owners (`studio_icon_renderer.spl`, `studio_font_kit.spl`, `studio_text_field.spl`).

All changes adhere strictly to:
- **GUI & Icon Standards** (`doc/07_guide/ui/gui_guide.md` §1–§5, `doc/07_guide/ui/icon_guide.md` §1–§7):
  - Default desktop theme kept at `liquid_light` (*Crystal Daylight*, matching `config/themes/theme.sdn` `default_theme: liquid_light`), with all four Studio themes (`liquid_dark`, `liquid_light`, `aqua_light`, `aqua_dark`) switchable live via pills, keys `1–4` / `T`, and `--theme=...`.
  - Patent-clean right-aligned Geometric Capsule window controls (`─`, `□`, `×`, `8px` gap) and Q8 SDF `iceman` / 10-Dock Studio app icons (`82%` keyline, zero proprietary symbols).
  - Frame-delay budgets (`gui_guide.md` §4): `< 4.0 ms` incremental chrome update, `< 16.0 ms` full desktop composite (`>= 60 FPS`), `0 ms` direct `1:1` pointer drag/resize tracking, zero blocking sleeps in active input/paint frames.
- **Canonical Layering & Build Discipline**:
  - Preserves `Simple Web -> Simple 2D ONLY -> {vulkan, metal, cpu, simd}` layering (`scripts/audit/simple-web-2d-layer-guard.shs`).
  - Zero phased build flags (`scripts/audit/phased-build-guard.shs`) and zero direct `rt_env_get` / `rt_process_run` calls outside owner facades (`scripts/audit/direct-env-runtime-guard.shs`).

---

## 2. Root-Cause Audit (Original `file:line` & Allocation Math)

| # | Symptom / Bottleneck | Root Cause (`file:line` before fix) | Per-Event Cost Before Fix |
|---|----------------------|-------------------------------------|---------------------------|
| **RC-1** | Hovering a Dock icon, top theme pill, or outer CSD `─ □ ×` button caused visible frame stutter | `wm_desktop_live.spl:1012-1081`, `1733-1806`, `2708-2726`: Any hover transition set `base_dirty = true` + `full_composite = true`. `_render_desktop_base` allocated a fresh `1280x800` `Engine2D` (`4.1 MB`), rasterized `800` scanlines of vertical gradient wallpaper, redrew the menubar and all 10 Dock icons + tooltip, snapshotted `read_pixels()` (`4.1 MB`), copied `4.1 MB` via `rt_write_u32s_to_raw`, and cleared/re-composited the entire `1280x800` window. | `~12.3 MB` heap/raw traffic + `800` full-width gradient scanlines per hover pixel crossing |
| **RC-2** | Cached app icon draws still allocated and scanned the 60-icon catalog on every hit | `studio_icon_renderer.spl:2011-2023` + `studio_icon_catalog_v2.spl:72-97`: `_sir_build_app_sprite` called `studio_icon_spec_by_id_v2(app_id)` *before* checking `_sir_app_cache`, constructing and linearly scanning a 60-element `[AppIconSpec]` array on every icon draw call. `_sir_app_cache` cap (`128`) was also tight across 4 themes × multiple sizes (`20px`, `24px`, `44px`, `48px`). | `60` struct constructions per icon draw (`>= 14` draws per desktop/window pass) |
| **RC-3** | Hovering inner window `─ □ ×` capsules re-rendered the entire `620x380` window body | `wm_desktop_live.spl:1800-1806`, `2716-2730`: `_wm_update_hover` marked `win_dirty[wid] = true` + `full_composite = true`, re-running the full app renderer (cards, sidebars, icons, SFNT text runs, text fields/areas) just to highlight one `28x20` titlebar capsule. | Full `235,600 px` (`942 KB`) window rasterization + full-screen `4.1 MB` clear/present |
| **RC-4** | Drag-start freeze when clicking an unfocused window's titlebar | `wm_desktop_live.spl:1887`, `2708-2740`: Clicking an unfocused titlebar changed `_focused_wid(st)`, triggering **3 full CPU renders** (`_render_desktop_base` `1280x800` for the Dock focus dot + full body re-render of `last_focus` + full body re-render of `cur_focus`) plus a full-screen composite before the first drag movement could present. | `> 1.5M` pixels rasterized synchronously on mouse-down |
| **RC-5** | Sluggish inner 8-edge window resize | `wm_desktop_live.spl:2656-2687`: Every raw `GUI_EVT_MOUSE_MOVED` during `resize_wid >= 0` allocated a brand-new `nw x nh` `Engine2D`, ran a full CPU app render, reallocated raw FFI buffers, and executed a full-screen composite with zero throttling. | `60–240 Hz` full `Engine2D` heap allocations + full app text/icon rasterization |
| **RC-6** | Per-frame `Engine2D` churn & `stage_clear` defeating OS dirty-rect damage presentation | `wm_desktop_live.spl:576..993`, `1992-2009`, `2732-2749` + `src/runtime/spl_winit/src/lib.rs:1417, 1739-1752`: Every `_render_*_window` created and shut down a fresh `"software"` `Engine2D`. Worse, every single-window update (typing in Terminal/Browser/Notes, Calculator click, hover) called `_present_full_staged`, which began with `g.stage_clear(w, h, pal.wallpaper_top)` — forcing `slot.dirty_rect = Some((0, 0, w, h))` in `spl_winit` and defeating `softbuffer::Buffer::present_with_damage(&[dmg])`. | Full `1280x800` (`4.1 MB`) OS surface upload on every keystroke or button click |
| **RC-7** | Per-event FFI round-trips for `scale_pointer_to_surface` inside `poll_event` loop | `wm_desktop_live.spl:2548-2552` + `gui_renderer.spl:1613-1630`: Every `GUI_EVT_MOUSE_MOVED` polled in `while polled < 4096` immediately called `g.scale_pointer_to_surface`, performing 3 dynamic `spl_wffi_call_i64` calls (`loop_window_count`, `inner_width`, `inner_height`) on intermediate motion events that were discarded before rendering. | `3 × N` FFI calls per burst of `N` queued mouse-move events |
| **RC-8** | Redundant SFNT `cmap`+`hmtx` scans in `_fit_text_ellipsis` & uncached ephemeral glyph run allocations | `wm_desktop_live.spl:238-260`, `studio_font_kit.spl:221-240, 366-368`, `engine.spl:7401-7407`: `studio_text_width_px` called `engine2d_sfnt_text_advance_px` on every unique binary-search substring probe instead of summing already-cached ASCII Q16 codepoint advances; `draw_text_sfnt_baseline_aa_ephemeral` bypassed `_e2d_sfnt_run_cache`, re-allocating and compositing `[u32]` glyph run buffers on every cursor move, scroll, or redraw. `_studio_adv_cache` also froze permanently once reaching `4096` entries. | `O(log K × K)` SFNT table parses on uncached widths + per-keystroke `[u32]` run allocations |
| **RC-9** | Visual & metadata defects (`uname` arch, Browser card button margin, default theme) | `wm_desktop_live.spl:726`, `1456`, `2503`: `uname` hardcoded `"x86_64"` even on `aarch64` hosts; Browser `"Active Layer"` button (`h=34` at `cy + card_h - 52`) had cramped vertical spacing; CLI `theme_idx` defaulted to `0` (`liquid_dark`) with no `--theme=liquid_dark` flag instead of `1` (`liquid_light`). | Incorrect host arch reporting, cramped card bottom edge, wrong default theme |

---

## 3. Pure-Simple Architectural Fixes Implemented

### 3.1 Split & Cached Static Wallpaper, `30px` Menubar Strip, `116px` Dock Strip & Pre-Warmed Sprites
- **File**: `src/app/liquid_showcase/wm_desktop_live.spl`
- **Design**:
  - `_wm_get_wallpaper(w, h, theme_idx, pal)` caches the full `w x h` vertical gradient wallpaper per `(w, h, theme_idx)` across all 4 Studio themes (`_WM_WALL_PX[0..3]`) and calls `_wm_warm_theme_sprites` once per theme to pre-render and cache the `20px` `iceman` logo sprite plus all 10 Dock (`44px`) and titlebar (`24px`) Q8 SDF app icon sprites.
  - Desktop chrome is split into `_render_menubar_strip` (`w x 30`, `38,400 px` at `1280x800` — **3.75%** of screen) and `_render_dock_strip` (`w x 116`, `148,480 px` covering the floating Dock + `4px` hover lift + frosted tooltip pill — **14.5%** of screen).
  - `_patch_menubar_into_base` and `_patch_dock_into_base` copy only the changed strip into `base_px` (`Array.write_span`) and offset-write only that slice into `base_ptr` (`rt_write_u32s_to_raw(base_ptr + sy * w * 4, dk_px)`), followed by `_stage_dirty_rect_no_present` on `[0, 0, w, 30]` or `[0, dsy, w, dsy + dsh]`.
  - Hovering Dock icons, theme pills, or outer CSD controls **never** re-renders the `1280x800` wallpaper or re-runs Q8 SDF icon shaders.

### 3.2 Surgical `41px` Titlebar + `1px` Focus Border Patching
- **File**: `src/app/liquid_showcase/wm_desktop_live.spl`
- **Design**:
  - Added `win_title_dirty[0..9]` alongside `win_dirty[0..9]` and `win_rendered_focused[0..9]`.
  - `_patch_window_titlebar_and_frame(..., patch_frame_border, ...)` renders only a `ww x 41` titlebar strip in a pooled scratch `Engine2D` (`tb_engs`), writes those `41` rows into `win_pxs[wid]` via `write_span`, and:
    - When `patch_frame_border == false` (capsule hover `─ □ ×`): copies **only** `ww * 41` pixels (`~99 KB` vs `942 KB`) to `win_ptrs[wid]` and dirty-stages `[wx, wy, wx + ww, wy + 41]`.
    - When `patch_frame_border == true` (window focus change): updates the `1px` left/right/bottom focus border pixels in `win_pxs[wid]` without touching any interior client widget pixels, syncs `win_ptrs[wid]`, and dirty-stages the raised/unfocused rect.

### 3.3 Zero-Freeze Drag Start & Coalesced/Throttled Inner Resize
- **File**: `src/app/liquid_showcase/wm_desktop_live.spl`
- **Design**:
  - Clicking an unfocused window's titlebar to drag now performs only two `41px` titlebar patches (`last_focus` + `cur_focus`) and one `116px` Dock dot patch — **zero** full window body renders and **zero** full wallpaper renders.
  - During active inner 8-edge resize (`st.resize_wid >= 0`), raw motion events are coalesced to one geometry update per tick. Full `Engine2D` window content re-renders are throttled to `>= 24 ms` (`~41 FPS` content reflow), while intermediate frames present an instant `0 ms` hardware-paced `_stage_resize_preview` using `stage_fill_rect` + clipped `stage_blit_rect` from the cached window buffer. Releasing the mouse button triggers an immediate final settle render at the exact target dimensions.

### 3.4 Pooled Scratch `Engine2D` (`cpu_simd` / `software`) & True Dirty-Rect Damage Present
- **File**: `src/app/liquid_showcase/wm_desktop_live.spl`
- **Design**:
  - `_WmScratchPool` maintains lazily initialized, reusable per-window `Engine2D` instances (`engs[0..9]`), a reusable strip `Engine2D` (`strip_engs`), and a reusable `41px` titlebar `Engine2D` (`tb_engs`), recreating a slot only when its `(w, h)` changes (since `SoftwareBackend.resize` inherits the no-op trait default).
  - `_wm_cpu_backend_name()` selects `"cpu_simd"` when `native_pixel_rows_enabled()` is available and falls back cleanly to `"software"`.
  - `_present_full_staged` overwrites `[0, 0, w, h]` directly via `g.stage_blit_rect(0, 0, w, h, 0, 0, w, h, base_ptr)` (no redundant `stage_clear` pass), while all single-window edits, clicks, hovers, focus changes, and drags route through `_stage_dirty_rect_no_present` / `_present_dirty_rect`, preserving tight damage bounds in `spl_winit`.

### 3.5 Event-Loop Pointer Motion Coalescing
- **File**: `src/app/liquid_showcase/wm_desktop_live.spl`
- **Design**:
  - Inside `while polled < 4096`, `GUI_EVT_MOUSE_MOVED` records only `(latest_move_x, latest_move_y)` and `pointer_moved = true` (resetting `pointer_moved = false` if a subsequent `GUI_EVT_MOUSE_BUTTON` arrives at newer coordinates).
  - `g.scale_pointer_to_surface(latest_move_x, latest_move_y, st.desk_w, st.desk_h)` is invoked **at most once per frame** after draining the event queue.

### 3.6 Bounded Fast-Path Caching in `studio_icon_renderer`, `studio_font_kit`, and `studio_text_field`
- **`src/lib/nogc_sync_mut/ui/studio_icon_renderer.spl`**:
  - Added fast raw-key lookup `"{app_id}|{theme_id}|{size}"` at the top of `_sir_build_app_sprite` *before* calling `studio_icon_spec_by_id_v2(app_id)` or `app_icon_theme_style(theme_id)`, turning every cached icon draw into an `O(1)` map lookup with zero catalog allocations.
  - Raised bounded cache caps (`_sir_app_cache`: `128 -> 384`, `_sir_act_cache`: `256 -> 384`, `_sir_sdf_cache`: `16 -> 32`) with deterministic full-clear reset on cap, preventing thrashing across 4 themes × multiple icon sizes while guaranteeing bounded RSS.
- **`src/lib/nogc_sync_mut/ui/studio_font_kit.spl`**:
  - Added a zero-allocation ASCII fast path in `studio_text_width_px` using `_studio_ascii_slot_base` + `_studio_ascii_adv_lookup` Q16 advance summation, accelerating `_fit_text_ellipsis` binary searches from `O(log K)` full SFNT table parses to `O(K)` array reads.
  - Reset `_studio_adv_cache` and `_studio_nonascii_adv_q16` to `{}` upon reaching `4096` entries so long sessions never freeze into permanent cache misses.
  - Updated `_studio_draw_multiscript_text_impl(..., ephemeral: true)` to rasterize through `engine2d_sfnt_rasterize_run` + `eng.draw_image_blend`, reusing `Engine2D`'s bounded 256-slot `_e2d_sfnt_run_cache` (which releases evicted `[u32]` buffers via `rt_array_release_u32_if_sole` and translates cached runs in `O(1)` via `dx/dy` offsets) without calling `hint_image_key` on GPU texture caches.
- **`src/lib/nogc_sync_mut/ui/studio_text_field.spl`**:
  - Eliminated temporary `StudioTextBuffer.create(s)` allocation on single-byte ASCII character insertion (`s.byte_len() == 1`).
  - Routed static placeholder rendering through `studio_draw_multiscript_text`.

### 3.7 Visual, Host Metadata, Default Theme & Benchmark Additions
- **Host Architecture in Terminal `uname`**: Replaced hardcoded `"x86_64"` with `compiled_host_arch_v1()` (`std.nogc_sync_mut.sffi.host_target_code`), reporting real `"aarch64"` / `"x86_64"` / host ISA with zero direct env/process FFI calls.
- **Browser `"Active Layer"` Card Breathing Room**: Adjusted Browser card geometry (`cy = 160`, `card_h = max(158, wh - 178)`, `btn_y = max(cy + 102, cy + card_h - 48)`, button height `30px`), providing `18px` clean bottom breathing room inside the card and `27px` clearance below card body copy.
- **Default Theme `liquid_light`**: Updated `wm_desktop_live.spl` default `theme_idx` from `0` to `1` (`liquid_light`) and added explicit `--theme=liquid_dark` CLI parsing alongside `--theme=liquid_light`, `--theme=aqua_light`, and `--theme=aqua_dark`.
- **Extended `--self-test-events` Telemetry**: Added real microsecond/millisecond latency measurements for all 7 key interactions:
  - `dock_hover_us`
  - `capsule_hover_us`
  - `focus_switch_us`
  - `drag_avg_us`
  - `resize_step_us`
  - `field_edit_us`
  - `theme_switch_ms`

---

## 4. Assessment of `libspl_winit`, `GuiRenderer`, `Engine2D`, and `src/os/compositor/`

1. **`libspl_winit` (`src/runtime/spl_winit/src/lib.rs`) — No Native Changes Required**:
   - `stage_blit_rect_impl` (`lib.rs:1532`) and `rt_winit_window_stage_fill_rect` already call `slot.mark_dirty(dx, dy, bw, bh)`, maintaining a tight union `dirty_rect`, and `present_staged` (`lib.rs:1739-1752`) already passes `BufferDamageRect` to `softbuffer::Buffer::present_with_damage(&[dmg])`.
   - Partial damage presentation was previously bypassed solely because `wm_desktop_live.spl` called `g.stage_clear(w, h, ...)` (`lib.rs:1417`) on incremental frames. Removing `stage_clear` from incremental updates activates native `present_with_damage` immediately with zero Rust ABI changes.
2. **`GuiRenderer` (`src/lib/nogc_sync_mut/ui/gui_renderer.spl`) — No ABI Changes Required**:
   - Coalescing `GUI_EVT_MOUSE_MOVED` in the event loop reduces `scale_pointer_to_surface` to at most one call per active motion frame (`<= 3` integer FFI reads per 60/120 Hz tick), keeping `simple_nogc_sync_mut` public exports completely unchanged.
3. **`Engine2D` (`src/lib/gc_async_mut/gpu/engine2d/`) — No Changes Required**:
   - `SoftwareBackend` already uses memoized SIMD/constant span fills (`_fill_memo_span`), `"cpu_simd"` is gated cleanly by `native_pixel_rows_enabled()`, and `engine2d_sfnt_rasterize_run` already provides a bounded 256-slot run cache with sole-owner `[u32]` buffer release on eviction.
4. **Follow-Up Note on `src/os/compositor/hosted_backend_winit.spl`**:
   - During the `src/os/compositor/` check, we noted that `hosted_backend_winit.spl:49-54` and `121-125` copy full frames via a per-pixel `rt_ptr_write_i32` loop rather than bulk `rt_write_u32s_to_raw`. However, `scripts/audit/winit-staging-bmp-contract.shs:25` currently asserts `grep -c 'rt_ptr_write_i32(' "$backend" -eq 3`. Keeping scope clean, `hosted_backend_winit.spl` was left untouched; updating both `hosted_backend_winit.spl` and `winit-staging-bmp-contract.shs` together to use bulk `rt_write_u32s_to_raw` (matching `window_winit.spl:203`) is recommended as a separate audited change.
