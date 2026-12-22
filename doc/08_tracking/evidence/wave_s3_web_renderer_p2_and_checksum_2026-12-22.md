# Wave S3 Evidence: Web Renderer P2 Cleanups & Checksum Mismatch Root Cause (2026-12-22)

- **Branch:** `work/rel100-carbon-wave-s3-web-renderer-p2-and-checksum-20261222`
- **Base commit (`S_BASE`):** `f9cad8f87e6452e170d8f3ae1db2c0830dd396a1`
- **Code cleanup commit (`FIX_SHA`):** `f66b88c96e0f75d8047ca8760536f405e264a0c9`
- **Host / runtime:** `linux_aarch64`, frozen bootstrap seed `<wave-s-base-seed>` (SHA-256 `b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`), `systemd-run --user --scope -q -p MemoryMax=4G env SIMPLE_LIB=src`
- **Boundary check:** Zero edits to `src/os/`, `src/compiler_rust/`, `src/lib/nogc_sync_mut/text_layout/`, `src/lib/gc_async_mut/gpu/engine2d/`, `browser_session*`, or `todo_db.sdn`. Zero Cargo commands. Zero weakened assertions.

## 1. Wave R3 P2 Cleanups Landed (`f66b88c96e0f75d8047ca8760536f405e264a0c9`)

1. `src/lib/common/ui/theme_package_wire.spl`:
   - Removed unused helper `_theme_wire_hex_nibble_byte`. (All imports remain used: `bytes_to_text` is called at lines 98 and 130 with explicit `byte_len()` guards.)
   - Added O(1) guard in `_theme_wire_hex_encode`: `if encoded.byte_len() != n * 2: return Err("theme wire: hex encoding produced unexpected byte length")`.
2. `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core_types.spl`:
   - Removed write-only dead fields `memo_names`, `memo_values`, `memo_count` from `CssVarResolutionState` and its constructor.
3. `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core_css_rules.spl`:
   - Removed the dead writes to `state.memo_names`, `state.memo_values`, `state.memo_count` (superseded by `state.memo_dict`).
   - Replaced `state.prop_index[prop_name] ?? -1` with explicit `if state.prop_index.has(prop_name): state.prop_index[prop_name] else: -1`.

## 2. Verification Results at `FIX_SHA` (`f66b88c96e0f75d8047ca8760536f405e264a0c9`)

| Spec | Mode | Result | Wall / MaxRSS |
|---|---|---|---|
| `test/01_unit/os/compositor/simple_web_window_renderer_spec.spl` | `test --mode=interpreter` | `28 executed, 27 passed, 1 failed (rc=1)` | `69.39s` (`Duration: 67655ms`) / `129,920 KB` |
| `test/01_unit/lib/common/ui/theme_package_wire_spec.spl` | `run` | `17/17 PASS (rc=0)` | `55.71s` / `352,960 KB` |
| `test/01_unit/lib/common/ui/theme_wire_number_codepoint_bound_spec.spl` | `run` | `6/6 PASS (rc=0)` | `0.95s` / `191,920 KB` |
| `test/01_unit/lib/common/ui/theme_package_wire_native_abi_probe_spec.spl` | `run` | `2/2 PASS (rc=0)` | `3.58s` / `199,116 KB` |
| `test/01_unit/lib/gc_async_mut/gpu/browser_engine/css_var_aetheric_theme_sheet_host_spec.spl` | `test --mode=interpreter` | `2/2 PASS (rc=0)` | `4.28s` / `128,628 KB` |
| `test/01_unit/lib/gc_async_mut/gpu/browser_engine/css_var_unresolved_fail_closed_spec.spl` | `test --mode=interpreter` | `8/8 PASS (rc=0)` | `4.42s` / `648,104 KB` |
| `test/01_unit/lib/gc_async_mut/gpu/browser_engine/css_box_shadow_and_supports_spec.spl` | `test --mode=interpreter` | `22/22 PASS (rc=0)` | `1.94s` / `343,204 KB` |

## 3. Root Cause of `first.checksum != second.checksum` (Exact `file:line`)

Failure in `test/01_unit/os/compositor/simple_web_window_renderer_spec.spl:766`:
- `keeps unchanged content identity stable and changes it on mutation`
- `expected 2172276232888889231 to equal 2172276232893633702` (`0x1e2579b97f5daf8f ^ 0x1e2579b97fa614a6 = 0xfbbb29`).

**Not in frozen `src/os/` and not in `src/lib/gc_async_mut/gpu/browser_engine/`.**
Reproduced standalone without `src/os/` via two consecutive calls to `simple_web_layout_render_html_readback_engine2d_result("<html><body><b>same pixels</b></body></html>", 96, 48, "software")`:
- Render 1 emits:
  - `[e2d-batch] advances-draw-failed text='same pixels' advances=11 batch_valid=true quads=10`
  - `[e2d-ir] draw-false shaped=0 payload_valid=1 advances=11 text_len=11 glyphs=0 size=16 text='same pixels'`
- Render 2 succeeds without fallback.
- Result: `len1=4608 len2=4608 diffs=591` (591 differing pixels between bitmap fallback and `FontRenderer` glyphs).
- The same failure also fires earlier in `simple_web_window_renderer_spec.spl` on `text='x'` in `hashes resolved fallback colors rather than CSS spelling`.

**Exact defective site (outside S3 owned files; do not edit in this lane):**
- **`src/lib/nogc_sync_mut/text_layout/font_renderer.spl:2626-2639`** (`FontRenderer._lcd_publish_cells`):
  1. On a cold module-level `_glyph_raster_values` cache with a fresh `FontRenderer` (empty `atlas_live.pixels`), `stage_text_with_advances_configured` (`font_renderer.spl:4726`) sets `self.lcd_defer_cells = true`.
  2. During `_stage_text_with_advances_active`, every glyph returns `lcd_frame_only: true` with empty pixels (`atlas_x = -1`), so 0 cells are inserted into `self.atlas_live`.
  3. `_stage_batch` (`font_renderer.spl:2719`) sets `self.staged_atlas_empty = font_atlas_pixel_count(batch.atlas) == 0` -> `true`.
  4. Immediately afterward, `_lcd_apply_pen_phases` and/or `_lcd_resolve_deferred_cells` (`font_renderer.spl:2648-2685`) rasterize and insert the actual glyph cells into `self.atlas_live` (via `_insert_font_atlas_glyph`, line 4329) and call `_lcd_publish_cells(inserted)` (`font_renderer.spl:2626`).
  5. **`_lcd_publish_cells` never clears `self.staged_atlas_empty = false`!**
  6. `Engine2D._draw_font_batch_staged` (`src/lib/gc_async_mut/gpu/engine2d/engine.spl:4251`) skips copying `atlas_live` when `staged_atlas_empty == true`, hands an empty `FontAtlasPixels(pixels: [])` to `_draw_font_batch_plan`, which rejects on `ink_pixels == 0` (`transparent-atlas`, line 4355) and returns `false`.
  7. `draw_ir_adv.spl:3388` falls back to `_engine2d_draw_ir_text_bitmap_fallback`.
  8. On the second render (even on a fresh `WebRenderPixelArtifactCache` / `Engine2D` / `FontRenderer`), the module-level `_glyph_raster_values` cache (`font_renderer.spl:690`, read at line 3161) now holds the full rasterized glyphs from Render 1, so cells are inserted before `_stage_batch`, `staged_atlas_empty` is `false`, and real `FontRenderer` glyphs are drawn.

**Recommended 1-line fix for the `text_layout` owner lane:**
Inside `if inserted.len() > 0:` in `FontRenderer._lcd_publish_cells` (`src/lib/nogc_sync_mut/text_layout/font_renderer.spl:2626-2639`), clear `self.staged_atlas_empty = font_atlas_pixel_count(self.atlas_live) == 0` (or `self.staged_atlas_empty = false`).

## 4. Tracker Disposition

- `unit_spec_hangs_42_excluded_2026-08-27` stays **`open` (P3)** honestly (`18/40` real specs remain non-passing `<60s` solo: 12 frozen `src/os` specs in `simple-os` + 6 non-frozen specs).
- `simple_web_window_renderer_spec.spl` ran `27/28 (rc=1)` in `69.39s` (`Duration: 67655ms`).
