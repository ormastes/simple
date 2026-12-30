# Local Codebase Research: TextField, TextArea, Focus, Performance, Selection, Clipboard & Multilingual IME

**Date:** 2026-12-27  
**Branch / Base Commit:** `origin/release/1.0.0` (`f698b8ce8c`)  
**Worktree:** `/Users/yoon/.simple/worktrees/rel100-neon/textfield-ime`  
**Standards Audited:** [gui_guide.md](../../07_guide/ui/gui_guide.md), [icon_guide.md](../../07_guide/ui/icon_guide.md), [frozen_migrated_sources.sdn](../../../config/check/frozen_migrated_sources.sdn), [repository_ownership.md](../../03_plan/infra/ecosystem_presentation/repository_ownership.md)

---

## 1. Executive Audit Summary

A line-by-line audit of Simple's Pure-Simple GUI widget stack (`Engine2D`, `GuiRenderer`, `spl_winit`, `studio_text_field.spl`, `studio_font_kit.spl`, `widget_draw_ir.spl`, `widget_hit.spl`, `liquid_showcase`, `wm_desktop_live`, and downstream frozen product copies in `browser`, `llm_caret`, `ide`, `office`, and `os`) identified **18 concrete root-cause defects** across six categories:

1. **P0 Build & Manifest Failures ("text build")**:
   - `src/app/liquid_showcase/main.spl:2272` passes **25 arguments** (`..., dband, st.search_field, st.search_field`) to the **24-parameter** `_render_showcase_scene` function (`main.spl:942-969`), breaking strict `file -> obj` native compilation of `liquid_showcase`.
   - `src/lib/nogc_sync_mut/ui/studio_text_field.spl` is missing from both `src/lib/unit_manifests/render2d/simple.sdn:252-254` and `src/lib/source_inventory.lock:9176-9177` (and `studio_chrome_primitives.spl` is missing from `source_inventory.lock`), leaving `StudioTextFieldState` outside Carbon library pack sealing.
2. **P0 Focus Lifecycle & Multi-Field Handoff Bugs**:
   - Duplicate focus and text fields (`st.search_focused` vs `st.search_field.focused`, `st.search_text` vs `st.search_field.text`) in `liquid_showcase/main.spl:1049-1052, 1510-1575` desynchronize and clobber `cursor_cp` / `sel_anchor_cp`.
   - `wm_desktop_live.spl:989-999` unconditionally wipes focus on every client click before hit-testing.
   - `showcase_core.spl:599-605` only assigns focus on `pointer_up` when `released == armed`, breaking focus acquisition whenever a drag selection exits the input box.
   - `spl_winit/src/lib.rs:703` enables OS IME (`window.set_ime_allowed(true)`) permanently at window creation and never toggles it off when text fields blur, causing OS CJK/Korean IMEs to swallow single-key app shortcuts (`1..4`, `T`, `R`, `Space`).
3. **P0/P1 Performance Bottlenecks**:
   - Typing a single character in `liquid_showcase/main.spl:1645-1651, 2258-2287` triggers a **full `1180x760` window re-render**, **two full-window `eng.read_pixels()` allocations (`3.58 MB` each)**, and a **full-window `present_argb_u32` upload (`> 14 MB` memory traffic per keystroke)** instead of blitting the `200x34` dirty rectangle via `stage_blit_rect`.
   - `studio_draw_text_field_fast` (`studio_text_field.spl:405`) calls `draw_text_sfnt_baseline_aa_ephemeral` (`engine.spl:7383-7391`), running `_engine2d_sfnt_rasterize_run_uncached` over the **entire unclipped string** on every cursor move and recomputing `studio_prefix_advances_px` 2–3 times per keystroke.
   - `gui_renderer.spl:1150-1159` reads `GUI_EVT_TEXT_INPUT` and `GUI_EVT_IME_PREEDIT` payloads via **one dynamic FFI call (`fp_text_byte`) per UTF-8 byte** (up to 4,099 FFI calls per event).
4. **P0 Missing Mouse Drag Selection, Double/Triple-Click & Clipboard Write**:
   - **Zero Pure-Simple GUI apps implement mouse-down + mouse-move drag selection** (`GUI_EVT_MOUSE_MOVED` only updates hover coordinates in `liquid_showcase/main.spl:1493`, `wm_desktop_live.spl`, `browser/interactive_shell.spl:1765`, and `widget_hit.spl:865`).
   - **Zero `Cmd/Ctrl+C` (Copy), `Cmd/Ctrl+X` (Cut), or `Cmd/Ctrl+V` (Paste) shortcuts** exist in `StudioTextFieldState` or its callers, and macOS `Cmd` (`MOD_META = 8`) is ignored by `ctrl_down` checks (`(ev.mods & 2) != 0` at `liquid_showcase/main.spl:1661`).
   - **OS Clipboard Write does not exist anywhere in `spl_winit` or `GuiRenderer`**: `src/runtime/spl_winit/src/lib.rs:3628` compiles `mod clipboard;` **only on Linux (`#[cfg(target_os = "linux")]`)**, only for X11 (`SURFACE_KIND_XLIB`), and **only for reading** (`4096`-byte cap). macOS (`NSPasteboard`) and Windows (`Win32 Clipboard`) have neither read nor write in `spl_winit`.
5. **P0 Missing Multi-Line `StudioTextAreaState` & UTF-8 Backspace Corruption**:
   - No `StudioTextAreaState` exists in `src/lib/nogc_sync_mut/ui/`.
   - `widget_draw_ir.spl:510, 532, 678` omits `"textarea"`, rendering `WidgetKind.Textarea` as a blank panel with no text, border, or caret.
   - `wm_desktop_live.spl:1378-1381` implements Quick Notes multi-line backspace via `st.notes_bodies[ni].slice(0, n - 1)` on `byte_len()`, **corrupting multi-byte UTF-8 characters (Korean/Japanese/Chinese/Arabic) into invalid trailing bytes**.
6. **P0 Multilingual Font, IME Preedit, Korean Right-Edge Commit & Arabic BiDi/Shaping Gaps**:
   - **macOS & Linux Blank CJK/Korean Font Bug**: `studio_font_kit.spl:267-273` and `engine.spl:972-978` prioritize `/System/Library/Fonts/AppleSDGothicNeo.ttc` and `/usr/share/fonts/opentype/noto/NotoSansCJK-Regular.ttc` ahead of bundled TrueType fonts. Both `.ttc` files use **`OTTO` (OpenType CFF, `glyf=False`)** outlines, whereas `Engine2D` (`engine.spl:1165` `sfnt_glyf_parse_outline`) only rasterizes TrueType `glyf` tables — causing **Korean, Japanese, and Chinese text to render completely invisible (0 pixels)** on macOS and Linux!
   - **Missing Bundled Korean Hangul Font**: Bundled `assets/fonts/google-fonts/ofl/notosanssc/NotoSansSC[wght].ttf` (`glyf=True`) maps Hiragana, Katakana, CJK Unified Ideographs, and Hangul Compatibility Jamo (`U+3131..U+3163`), but maps **0 Hangul Syllables (`U+AC00..U+D7A3` -> `gid=0`)** and **0 Conjoining Jamo (`U+1100..U+11FF` -> `gid=0`)**. No `NotoSansKR` TTF is bundled in `assets/fonts/`.
   - **Unhandled `GUI_EVT_IME_PREEDIT` & Missing `set_ime_cursor_area`**: `GUI_EVT_IME_PREEDIT` is defined in `gui_renderer.spl:153` but **zero callers in `src/` handle it**, `spl_winit` lacks `set_ime_cursor_area` / `set_ime_allowed` / `set_ime_purpose` exports, and active Hangul preedit is lost or mis-ordered on click/blur/arrow-key transitions ("korean right composite").
   - **Disconnected Arabic BiDi & Contextual Shaping**: `text_bidi.spl` (UAX #9) and `ot_layout_shaper.spl` (`_arabic_joining_type` / `_joining_form`) already exist in `src/lib/`, but `studio_font_kit.spl` and `studio_text_field.spl` never invoke them, rendering Arabic codepoints disconnected and left-to-right.

---

## 2. Inventory of TextField & TextArea Implementations and Callers

| Module / File | Lines | Widget / Type | Repo Ownership | Current Capabilities & Gaps |
|---------------|-------|---------------|----------------|-----------------------------|
| `src/lib/nogc_sync_mut/ui/studio_text_field.spl` | `1-417` | `StudioTextFieldState`, `studio_draw_text_field_fast` | **Simple SDK (Editable)** | Single-line UTF-8 codepoint cursor/anchor, `insert_text` replaces selection, `backspace`/`delete_forward`/`delete_word_back`, `move_left`/`right`/`home`/`end`, `select_all`, `click_at_x_extend`. **Missing:** mouse drag state, auto-scroll on drag, double/triple-click, clipboard copy/cut/paste, undo/redo, IME preedit & clause underline, BiDi/RTL, cached prefix advances. |
| `src/lib/nogc_sync_mut/ui/studio_font_kit.spl` | `1-422` | `StudioMultiScriptFonts`, `studio_prefix_advances_px`, `studio_draw_multiscript_text*` | **Simple SDK (Editable)** | Resolves `Nunito-Medium.ttf`, `NotoSansMono-Regular.ttf`, `NotoSansSC[wght].ttf`, `NotoSansArabic[wdth,wght].ttf`, `NotoSansDevanagari[wdth,wght].ttf`. **Defects:** picks `OTTO`/CFF system `.ttc` first (`267-274`); collapses KR/JP/SC/TC into one `cjk_hangul` slot; no bundled Korean Hangul TTF; no BiDi reordering or Arabic joining. |
| `src/app/liquid_showcase/main.spl` | `834, 968, 1046-1058, 1264, 1559-1708, 2272` | `ShowcaseState.search_field` (`StudioTextFieldState`) | **Simple App (Editable)** | Live token filter input. **Defects:** **25-arg build error at line `2272`**; duplicate `search_focused`/`search_text` state; no mouse drag selection; ignores macOS `MOD_META`; full-window `read_pixels()` x2 per keystroke; ignores `GUI_EVT_IME_PREEDIT`. |
| `src/app/liquid_showcase/wm_desktop_live.spl` | `76-114, 355-360, 605, 666, 986-1130, 1296-1388` | `browser_field`, `term_field` (`StudioTextFieldState`); `notes_bodies: [text]` | **Simple App (Editable)** | Multi-window Host WM desktop. **Defects:** `browser_field` (`96`-byte cap) & `term_field` (`64`-byte cap) lack drag selection, clipboard, macOS `Cmd`, and IME preedit; Quick Notes (`notes_bodies`, `80`-byte cap) uses raw `.slice(0, n - 1)` byte backspace (`1380`), corrupting UTF-8, with no multi-line cursor/wrap/selection. |
| `src/lib/common/ui/widget_kind.spl` & `builder.spl` | `widget_kind.spl:8,14,22`; `builder.spl:84,137,488` | `WidgetKind.{Input, Textfield, Textarea}` | **Simple SDK (Editable)** | Defines `text_input`, `text_field`, and `textarea(id, value, placeholder, rows)` builders. |
| `src/lib/common/ui/widget_draw_ir.spl` | `510, 532-555, 678-687` | `_emit_widget` | **Simple SDK (Editable)** | Emits Draw-IR for `"input"` and `"textfield"` (no selection highlight, no horizontal scroll, no preedit render). **`"textarea"` is completely omitted**, falling through to generic panel rect (`678`). |
| `src/lib/common/ui/widget_hit.spl` | `59-60, 516-615, 865-918` | `widget_dispatch_key`, `widget_dispatch_composition_*`, `widget_dispatch_pointer_*` | **Simple SDK (Editable)** | Has `preedit` prop storage (`573`) and `widget_replace_selection` (`610`), **but** `widget_dispatch_key` (`516`) ignores selection on typing/backspace/delete, and `widget_dispatch_pointer_move` (`865`) has zero text drag-selection logic. |
| `src/app/ui_showcase/showcase_core.spl` & `hosts/host_gui.spl` | `showcase_core.spl:160, 580-627`; `host_gui.spl:130-169, 279` | `SC_PROBE_INPUT`, `ScreenGuiHost` | **Simple App (Editable)** | Focuses input only on `pointer_up` (`605`); `host_gui.spl:130` drops `GUI_EVT_IME_PREEDIT` (`nil`). |
| `src/lib/nogc_sync_mut/ui/studio_chrome_primitives.spl` | `272-366` | `studio_draw_address_field`, `studio_draw_find_bar` | **Simple SDK (Editable)** | Shared chrome renderer used by Browser. **Defects:** always draws caret at the **right end** of elided text (`307`, `362`), ignoring actual cursor offset, selection highlight, and preedit. |
| `src/app/browser/interactive_shell.spl`, `navigation_controller.spl`, `gui_window.spl` | `interactive_shell.spl:1414,1601,1794`; `navigation_controller.spl:350-445`; `gui_window.spl:317` | Omnibox, Find Bar, DOM `<input>`/`<textarea>` bridge | **Frozen (`simple-browser`)** | Clicking Omnibox resets cursor to end (`360`); no drag selection in Omnibox/Find; `gui_window.spl` drops `GUI_EVT_IME_PREEDIT` and ignores `MouseUp` drag state. |
| `src/app/llm_caret/cs_gui_native_host.spl` & `cs_gui.spl` | `cs_gui_native_host.spl:450-516, 616-705`; `cs_gui.spl:404-416` | Caret Suite bottom composer box | **Frozen (`simple-caret-suite`)** | Raw `d.input` string truncated to 56 chars (`cs_gui.spl:413`); `_cs_drop_last` (`468`) drops tail only; no focus boolean, no caret, no click positioning, no drag selection, no clipboard, no multi-line `Shift+Enter`, no IME preedit. |
| `src/app/ide/gui_native_host.spl` & `src/app/office/gui_native_host.spl` | `ide:433-453`; `office:745-765` | Native IDE & Office hosts | **Frozen (`simple-ide`)** | Poll `GUI_EVT_MOUSE_BUTTON` (press only, no `GUI_EVT_MOUSE_MOVED` drag), `GUI_EVT_TEXT_INPUT`, `GUI_EVT_KEYBOARD`; ignore `GUI_EVT_IME_PREEDIT`. |
| `src/os/compositor/fb_backend.spl` | `216-217, 412-423` | `_render_textarea` | **Frozen (`simple-os`)** | Draws border + single unclipped `backend.draw_text(r.x + 4, r.y + 2, value, ...)` with no line splitting, word wrap, scroll offset, selection highlight, or caret. |

---

## 3. Detailed Audit of Build & Focus Bugs

### 3.1 Build & Unit-Manifest Bugs ("text build")

1. **25-Argument Arity Mismatch in `src/app/liquid_showcase/main.spl:2272`**:
   - `_render_showcase_scene` is declared at `src/app/liquid_showcase/main.spl:942-969` with **24 parameters** (`eng` through `dock_band: [u32], search_field: StudioTextFieldState`).
   - Line `2501` (the non-fast-initial path) passes 24 arguments correctly: `..., dband, st.search_field`.
   - Line `2272` (inside the default `use_fast_initial` live window loop) passes **25 arguments**:
     ```spl
     st.nav_idx, st.compact_win, st.shaded_win, st.search_focused, st.search_text, st.status_msg, st.selected_app, dband, st.search_field, st.search_field
     ```
   - Strict `file -> obj` native compilation rejects `main.spl` due to the duplicate trailing `st.search_field` argument.
2. **Missing Pack & Inventory Entries (`src/lib/unit_manifests/render2d/simple.sdn:252-254`, `src/lib/source_inventory.lock:9176-9177`)**:
   - `render2d/simple.sdn` lists `studio_chrome_primitives.spl`, `studio_font_kit.spl`, and `studio_icon_renderer.spl`, but **omits `studio_text_field.spl`**.
   - `source_inventory.lock` lists `studio_font_kit.spl` and `studio_icon_renderer.spl`, omitting both `studio_chrome_primitives.spl` and `studio_text_field.spl`.

### 3.2 Focus Acquisition, Blur, Handoff & IME Lifecycle Bugs

1. **Dual-State Desynchronization & Cursor Clobbering (`liquid_showcase/main.spl`)**:
   - `ShowcaseState` (`main.spl:1262-1264`) stores both `search_focused: bool` and `search_field: StudioTextFieldState` (which has its own `.focused: bool`), plus both `search_text: text` and `search_field.text: text`.
   - Clicking window capsules (`1510`, `1517`), theme switcher pills (`1527`), or sidebar items (`1541`) sets `out.search_focused = false` without clearing `out.search_field.focused` or committing active IME preedit.
   - Top menubar CSD clicks (`_showcase_handle_csd_press`, `1438-1479`) return `(out, true)` before `_showcase_apply_event` runs, never blurring `search_field`.
   - During rendering (`main.spl:1051-1052`), `if sf_draw.text != search_text: sf_draw.set_text(search_text)` resets `cursor_cp` and `sel_anchor_cp` to `n` (`studio_text_field.spl:122-127`) whenever the two strings differ.
2. **Premature Focus Wipe in Host WM (`wm_desktop_live.spl:989-999`)**:
   - `_wm_handle_client_click` immediately clears `browser_addr_focused`, `browser_field.focused`, `term_focused`, `term_field.focused`, and `notes_focused` on **any** click inside a window before testing whether the click hit a non-interactive margin or another control, and switching focused windows via titlebar drag or Dock icons leaves stale field focus flags untouched on background windows.
3. **Release-Gated Focus Blocks Drag-Out Selection (`showcase_core.spl:580-610`)**:
   - `showcase_apply` delays `out = _focus(out, hit)` until `pointer_up` and requires `released == armed` (`600`). Pressing inside `SC_PROBE_INPUT`, dragging past its right border to select to the end of the line, and releasing outside fails `released == armed` — leaving the field **unfocused**!
4. **Always-On OS IME Steals App Hotkeys & Misplaces Candidate Windows (`spl_winit/src/lib.rs:703`)**:
   - `drain_create` calls `window.set_ime_allowed(true)` unconditionally for every window and never exposes `rt_winit_window_set_ime_allowed`, `rt_winit_window_set_ime_cursor_area`, or `rt_winit_window_set_ime_purpose`.
   - When `search_field` is **not** focused and the user's macOS/Windows input source is Korean 2-Bulsik, Japanese Romaji, or Chinese Pinyin, pressing `T` (theme cycle) or `R` (reduced motion) starts an OS IME preedit session (`GUI_EVT_IME_PREEDIT`, which the app drops!) instead of triggering `GUI_EVT_KEYBOARD` + shortcut action.
   - When a text field **is** focused, the OS has no cursor rectangle (`set_ime_cursor_area`), so macOS/Windows/Linux pop up the candidate window at screen `(0, 0)` or bottom-left instead of below the active caret.

---

## 4. Detailed Audit of Performance Bottlenecks ("perf have problem")

| Bottleneck | Exact Location | Measured / Algorithmic Cost | Root Cause & Fix Target |
|------------|----------------|-----------------------------|-------------------------|
| **B1. Full-Window Re-Render + Dual `read_pixels()` + Full Present on Every Keystroke** | `src/app/liquid_showcase/main.spl:1645-1651, 2258-2287` | `896,800 px` (`1180x760`) copied **4x per keystroke** (`> 14.3 MB` traffic/char; `15–45 ms` CPU/readback stall) | `GUI_EVT_TEXT_INPUT` and arrow/backspace keys set `scene_dirty = true`, repainting the entire window, calling `eng.read_pixels()` twice (`2274`, `2286`), and calling `present_argb_u32` (which marks the full window dirty in `spl_winit/src/lib.rs:1399`). Only the `224x34` field rect (`7,616 px`, `0.8%` of window) + token card (when query text actually changes) need dirty-rect restore + `stage_blit_rect`. |
| **B2. Uncached Full-String Ephemeral SFNT Rasterization on Caret Move** | `src/lib/nogc_sync_mut/ui/studio_text_field.spl:405` -> `studio_font_kit.spl:367` -> `engine.spl:7383-7391` | `O(total_chars * glyph_area)` per frame even when text is unchanged | `draw_text_sfnt_baseline_aa_ephemeral` bypasses `_e2d_sfnt_run_cache` (`engine.spl:1291`) and composites every glyph in `display_txt` into a fresh `apixels: [u32]` buffer on every caret blink/move, including glyphs scrolled completely outside `inner_w`. Caching the shaped/rasterized line bitmap keyed by `(text_revision, font_size, fg_color)` makes caret movement & drag selection **zero-rasterization (`< 0.2 ms`)**. |
| **B3. Triple `O(N)` Prefix-Advance & UTF-8 Rescans Per Edit** | `studio_text_field.spl:33-59, 297, 323, 380`; `studio_font_kit.spl:130-162, 305-336` | `3x O(N)` UTF-8 decode + per-codepoint string allocations (`char_from_codepoint`) per keystroke | `ensure_cursor_visible` computes `studio_prefix_advances_px`, `studio_draw_text_field_fast` immediately recomputes `studio_prefix_advances_px`, and `studio_draw_multiscript_text_ephemeral` splits runs and allocates `char_from_codepoint(cp)` per scalar again. `_stf_cp_len` and `_stf_cp_to_byte` also rescan from byte `0` on every call. |
| **B4. Byte-by-Byte Dynamic FFI Loop for Text & Preedit Events** | `src/lib/nogc_sync_mut/ui/gui_renderer.spl:1150-1159`; `spl_winit/src/lib.rs:2022-2031` | Up to `4,099` `spl_wffi_call_i64` FFI calls for one paste/commit event | `poll_event` loops `ti = 0 .. read_limit` calling `rt_winit_event_text_byte(ev, ti)` one byte at a time. Replace with one bulk `rt_winit_event_text_copy(ev, dst_ptr, cap)` call (1 FFI call total). |
| **B5. Full-Frame `[u32] -> [i64]` Allocation in Caret / Legacy Hosts** | `src/app/llm_caret/cs_gui_native_host.spl:535-537` | `576,000` `i64` elements (`4.6 MB`) allocated & copied per keystroke | `_cs_present` converts `frame.pixels: [u32]` via `argb_u32_to_xrgb_i64` to call `present_rgba` instead of `renderer.present_argb_u32` + dirty-rect `stage_blit_rect`. |
| **B6. No Line-Offset / Wrap Cache for Multi-Line `TextArea`** | Missing `studio_text_area.spl` | `O(total_doc_bytes)` rescan on every multi-line edit/scroll without line table | Multi-line editing requires an incremental line-start byte/codepoint table + per-visual-line layout cache so editing line `k` only re-measures line `k` (`O(line_len)`). |

---

## 5. Selection, Mouse Drag, Type-to-Replace, Delete & Clipboard Audit

### 5.1 Mouse Drag Selection ("drag to make a region")

- **`StudioTextFieldState` (`studio_text_field.spl:77-84, 289-319`)**:
  - Has `cursor_cp`, `sel_anchor_cp`, and `click_at_x_extend(rel_x_px, extend_sel, fonts, size_px)` using binary search over `advs`.
  - **Missing fields**: `is_dragging: bool`, `last_click_ms: i64`, `last_click_x: i64`, `click_chain: i32` (for double-click word select and triple-click select-all/line).
  - **Missing methods**: `pointer_down(rel_x_px, shift, now_ms, ...)`, `pointer_drag(rel_x_px, viewport_w, ...)` (which must extend `cursor_cp` while keeping `sel_anchor_cp` pinned **and** auto-scroll `scroll_x_px` when `rel_x_px < 0` or `rel_x_px > viewport_w`), and `pointer_up()`.
  - **Caller hit-offset bug (`liquid_showcase/main.spl:1562` vs `1054`)**:
    - In `_render_showcase_scene` (`1054`), `studio_draw_text_field_fast` is drawn at `x = srch_x + 22 = (cx + cw - 224) + 22`, with internal `pad_x = 10` (`studio_text_field.spl:358`), so `inner_x = cx + cw - 224 + 32`.
    - In `_showcase_apply_event` (`1562`), `rel_x` is computed as `mx - (cx + cw - 224 + 24 + 10)` (`+34` instead of `+32`, a `2px` hit-test offset drift), and **no `GUI_EVT_MOUSE_MOVED` drag branch exists** (`1493-1496`).

### 5.2 Type-to-Replace & Delete on Active Selection

- **Where it already works**: `StudioTextFieldState.insert_text` (`144-171`), `backspace` (`173-188`), `delete_forward` (`190-205`), and `delete_word_back` (`207-244`) properly delete `[min(sel_anchor_cp, cursor_cp) .. max(sel_anchor_cp, cursor_cp))` and place `cursor_cp` at `s0 + ins_cp` (or `s0` on delete).
- **Where it is broken**:
  1. Because mouse drag selection is unimplemented, users cannot create a drag selection to replace or delete!
  2. `widget_hit.spl:516-560` (`widget_dispatch_key`) ignores `selection_start`/`selection_end` on `backspace`, `delete`, and character typing — inserting after the old caret instead of deleting the selected range first!
  3. Browser Omnibox (`navigation_controller.spl:370-445`) only supports boolean `address_select_all` (`Cmd/Ctrl+L`), not arbitrary `[sel_anchor, cursor)` ranges.
  4. Caret Composer (`cs_gui_native_host.spl:473-516`) and Quick Notes (`wm_desktop_live.spl:1321, 1375`) have no cursor or selection range at all.

### 5.3 Copy / Cut / Paste & OS Clipboard Write Audit

- **Shortcut Modifier Bug on macOS (`MOD_META = 8`)**:
  - `spl_winit/src/lib.rs:76-79` encodes modifiers as `MOD_SHIFT = 1`, `MOD_CTRL = 2`, `MOD_ALT = 4`, `MOD_META = 8`.
  - `liquid_showcase/main.spl:1661` checks `val ctrl_down = out.ctrl_held or ((ev.mods & 2) != 0)` and `wm_desktop_live.spl:1299` checks `(((ev.mods / 2) % 2) != 0)` — **both ignore `MOD_META` (`8`)**! On macOS, `Cmd+A`, `Cmd+C`, `Cmd+X`, `Cmd+V`, and `Cmd+Z` never trigger.
- **`spl_winit` & `GuiRenderer` OS Clipboard Gap**:
  - `src/runtime/spl_winit/src/lib.rs:3628-3629` gates `mod clipboard;` behind `#[cfg(target_os = "linux")]`.
  - `src/runtime/spl_winit/src/clipboard.rs:183-239` implements **only X11 asynchronous `CLIPBOARD` read** (`rt_winit_clipboard_v1`, `rt_winit_clipboard_take_v1`, `LIMIT = 4096` bytes).
  - **Missing in `spl_winit` & `GuiRenderer`**:
    - **macOS `NSPasteboard` read & write** (`objc2-app-kit` is already in `spl_winit/Cargo.toml:34-36`!).
    - **Windows Win32 `CF_UNICODETEXT` HWND-owned read & write** inside `spl_winit` (`windows_clipboard_owner.spl:52` calls `GetConsoleWindow()`, which returns `0` in GUI subsystems without a console!).
    - **Linux X11 `CLIPBOARD` write** (`SetSelectionOwner` + background `SelectionRequest` responder for `UTF8_STRING` / `STRING` / `TARGETS`) and larger paste buffer (`>= 64 KiB` for multi-line `StudioTextAreaState`).
    - `GuiRenderer.clipboard_set_text(text) -> bool` and synchronous/unified `GuiRenderer.clipboard_get_text() -> text` with `ClipboardService` (`src/lib/common/ui/clipboard_service.spl`) fallback for headless/SimpleOS.

---

## 6. Multilingual Fonts, IME, BiDi & Shaping Audit

### 6.1 Bundled & System Font Audit (`assets/fonts/` & `studio_font_kit.spl`)

Direct inspection of SFNT headers (`glyf` vs `CFF `) and Format-12 `cmap` tables across `assets/fonts/` and macOS/Linux system font paths revealed two critical findings:

| Font Path | Format / Outline Table | ASCII | Korean Hangul (`U+AC00..U+D7A3`, `U+1100..U+11FF`) | Compat Jamo (`U+3131..U+3163`) | Japanese Kana (`U+3040..U+30FF`) | CJK Hanzi / Kanji (`U+4E00..U+9FFF`) | Arabic + Pres. Forms-B (`U+0600..U+06FF`, `U+FE70..U+FEFC`) |
|-----------|------------------------|-------|---------------------------------------------------|--------------------------------|----------------------------------|--------------------------------------|-------------------------------------------------------------|
| `assets/fonts/google-fonts/ofl/nunito/Nunito-Medium.ttf` (`35 KB`) | TrueType (`glyf=True`) | Yes | **No (`0`)** | **No (`0`)** | **No (`0`)** | **No (`0`)** | **No (`0`)** |
| `assets/fonts/google-fonts/ofl/notosansmono/NotoSansMono-Regular.ttf` (`38 KB`) | TrueType (`glyf=True`) | Yes | **No (`0`)** | **No (`0`)** | **No (`0`)** | **No (`0`)** | **No (`0`)** |
| `assets/fonts/google-fonts/ofl/notosanssc/NotoSansSC[wght].ttf` (`17.3 MB`) | TrueType (`glyf=True`) | Yes | **No (`0` syllables, `0` conjoining jamo!)** | Yes (`ㄱ..ㅣ` mapped) | Yes (Hiragana + Katakana mapped) | Yes (SC + TC + JP Kanji mapped) | **No (`0`)** |
| `assets/fonts/google-fonts/ofl/notosansarabic/NotoSansArabic[wdth,wght].ttf` (`824 KB`) | TrueType (`glyf=True`) | Yes | No | No | No | No | **Yes (`140/141` `FE70..FEFC` + `21/21` Harakat)** |
| `assets/fonts/google-fonts/ofl/notonaskharabic/NotoNaskhArabic[wght].ttf` (`300 KB`) | TrueType (`glyf=True`) | Yes | No | No | No | No | **Yes (`140/141` `FE70..FEFC` + `21/21` Harakat)** |
| `/System/Library/Fonts/AppleSDGothicNeo.ttc` *(macOS system)* | **OpenType CFF (`OTTO`, `glyf=False`)** | — | **INVISIBLE in `Engine2D` (`glyf` missing!)** | **INVISIBLE** | **INVISIBLE** | **INVISIBLE** | — |
| `/usr/share/fonts/opentype/noto/NotoSansCJK-Regular.ttc` *(Linux system)* | **OpenType CFF (`OTTO`, `glyf=False`)** | — | **INVISIBLE in `Engine2D` (`glyf` missing!)** | **INVISIBLE** | **INVISIBLE** | **INVISIBLE** | — |
| `/System/Library/Fonts/Supplemental/AppleGothic.ttf` *(macOS system)* | TrueType (`glyf=True`) | Yes | **Yes (renders in `Engine2D`)** | Yes | Yes | Partial (KS X 1001 Hanja) | No |

**Critical Root Causes:**
1. `studio_font_kit.spl:267-274` checks `sys_cjk` (`/usr/share/fonts/opentype/noto/NotoSansCJK-Regular.ttc`, `/System/Library/Fonts/AppleSDGothicNeo.ttc`, `malgun.ttf`, `meiryo.ttc`) **before** `bundled_sc`, without checking whether the font has a TrueType `glyf` table! Because `Engine2D` (`engine.spl:1165` `sfnt_glyf_parse_outline`) only parses TrueType `glyf` outlines, picking `AppleSDGothicNeo.ttc` on macOS or `opentype/noto/NotoSansCJK-Regular.ttc` on Linux renders **zero pixels** for all Korean, Japanese, and Chinese characters.
2. Even when `NotoSansSC[wght].ttf` is used, **Korean Hangul Syllables (`가..힣`) are completely absent (`gid=0`)** because `assets/fonts/` does not bundle `NotoSansKR`!
3. `studio_select_font_for_codepoint` (`studio_font_kit.spl:288-303`) also misses **Hangul Jamo Extended-A (`U+A960..U+A97F`)**, **Hangul Jamo Extended-B (`U+D7B0..U+D7FF`)**, **CJK Extension A (`U+3400..U+4DBF`, covered by `0x3000..0x9FFF`)**, **Halfwidth and Fullwidth Forms (`U+FF00..U+FFEF`, e.g., `，。！？` full-width punctuation!)**, and **Arabic Presentation Forms-A/B (`U+FB50..U+FDFF`, `U+FE70..U+FEFF`)**! Notice `studio_font_kit.spl:296` only routes `0x0600..0x06FF` and `0x0750..0x08FF` to `fonts.arabic` — if Arabic text is shaped into Presentation Forms-B (`U+FE70..U+FEFC`), `studio_select_font_for_codepoint` routes `U+FE70..U+FEFC` to `fonts.ui_sans` (`Nunito-Medium.ttf`), which lacks them!

### 6.2 IME Plumbing Audit (`spl_winit`, `gui_renderer.spl`, `ime.spl`)

- **`spl_winit/src/lib.rs:820-844`**:
  - Converts `WindowEvent::Ime(Ime::Preedit(text, cursor))` into `StoredEvent::ImePreedit { window_id, text, cursor_start, cursor_end }` where `cursor_start` / `cursor_end` are **UTF-8 byte indices** from `winit` (or `-1, -1` when `None`).
  - Converts `WindowEvent::Ime(Ime::Disabled)` into `StoredEvent::ImePreedit` with `text: ""`, `cursor_start: -1, cursor_end: -1`.
  - Converts `WindowEvent::Ime(Ime::Commit(text))` into `StoredEvent::Text` with `origin_keycode: 0`.
  - Drops `WindowEvent::Ime(Ime::Enabled)`.
  - **Missing exports**: `rt_winit_window_set_ime_allowed(win, allowed)`, `rt_winit_window_set_ime_cursor_area(win, x, y, w, h)`, `rt_winit_window_set_ime_purpose(win, purpose)`.
- **`src/lib/nogc_sync_mut/ui/gui_renderer.spl:153, 1136-1184`**:
  - Decodes `GUI_EVT_IME_PREEDIT` (`12`) into `GuiWindowEvent` with `text_ch`, `ime_cursor_start`, `ime_cursor_end`.
  - **Zero callers** anywhere in `src/app/**` or `src/lib/**` match on `GUI_EVT_IME_PREEDIT`!
- **`src/lib/gui/entity/ime.spl:1-30`**:
  - Minimal 30-line skeleton (`CompositionState.{Idle, Composing, Committing}`, `text_buffer`, `cursor_pos: i32`) unused by `StudioTextFieldState` or `GuiRenderer`.

### 6.3 BiDi, Line-Break & Arabic Shaper Audit (`text_layout/` & `skia/feature/shaper/`)

- **`src/lib/nogc_sync_mut/text_layout/text_bidi.spl:1-425`**:
  - Clean-room Pure-Simple UAX #9 resolver implementing `text_bidi_paragraph_level` (`P2/P3`), `text_bidi_resolve_levels` (`W1–W7`, `N1–N2`, `I1–I2`), `text_bidi_line_visual_order` (`L1–L2` over grapheme clusters), and `text_bidi_visual_text`.
  - **Ready to use**, and already returns the exact logical-index permutation `[i64]` per line (`text_bidi_line_visual_order`, line `328`) needed for hit-testing and visual selection rectangles!
- **`src/lib/nogc_sync_mut/text_layout/text_line_break.spl:1-168`**:
  - Implements `text_layout_grapheme_starts` (UAX #29 `GB3`, `GB9`, `GB11`, `GB12/13`) and `text_layout_break_opportunities` (reduced UAX #14 including `LB21` Japanese small kana / prolonged sound mark kinsoku rules and `LB31` CJK ideograph breaks!).
  - **Gap noted in file header (`line 11`)**: `text_layout_grapheme_starts` does not yet group Conjoining Hangul Jamo (`GB6–GB8`: `L* V+ T*`) into a single grapheme cluster.
- **`src/lib/skia/feature/shaper/ot_layout_shaper.spl:160-208` vs `selected_arabic.spl:349-355` & `selected_complex.spl:6-46`**:
  - `ot_layout_shaper.spl` has a complete, accurate `_arabic_joining_type` (`U`, `R`, `D`, `C`, `T`) and `_joining_form` (`0=isol, 1=init, 2=medi, 3=fina`, skipping transparent Harakat marks) for `U+0600..U+06FF` and `U+0750..U+077F`, plus full GSUB/GPOS lookup execution (`resolve_canonical_layout_run`).
  - By contrast, `selected_arabic.spl:349` only admits two hardcoded witness words (`"العربية"` and `"اردو"`), and `selected_complex.spl:6-46` (`selected_arabic_presentation_codepoint`) only maps **9 letters** (`ا ب ة د ر ع ل و ي`) with **zero Lam-Alef ligatures** (`لا لأ لإ لآ`).
  - Neither `studio_font_kit.spl` nor `studio_text_field.spl` calls `text_bidi` or Arabic joining/shaping yet.

---

## 7. Repository Ownership & Frozen-Path Constraints (`release/1.0.0`)

Per [frozen_migrated_sources.sdn](../../../config/check/frozen_migrated_sources.sdn) and [repository_ownership.md](../../03_plan/infra/ecosystem_presentation/repository_ownership.md):

- **Directly Editable in `ormastes/simple` (Phase 1–3 Core Execution Scope)**:
  - `src/lib/nogc_sync_mut/ui/**` (`studio_text_field.spl`, new `studio_text_area.spl`, `studio_font_kit.spl`, `studio_chrome_primitives.spl`, `gui_renderer.spl`, new `ime/**`)
  - `src/lib/nogc_sync_mut/text_layout/**` (`text_bidi.spl`, `text_line_break.spl`)
  - `src/lib/skia/feature/shaper/**` (`selected_complex.spl`, `ot_layout_shaper.spl`)
  - `src/lib/common/ui/**` (`widget_draw_ir.spl`, `widget_hit.spl`, `clipboard_service.spl`)
  - `src/lib/gui/entity/ime.spl`, `src/lib/unit_manifests/render2d/simple.sdn`, `src/lib/source_inventory.lock`
  - `src/runtime/spl_winit/**` (`lib.rs`, `clipboard.rs` cross-platform expansion)
  - `src/app/liquid_showcase/**` (`main.spl`, `wm_desktop_live.spl`, new `textfield_ime_lab.spl`)
  - `src/app/ui_showcase/**` (`showcase_core.spl`, `hosts/host_gui.spl`)
  - `assets/fonts/google-fonts/ofl/**` (bundling OFL TrueType `NotoSansKR` / CJK assets)
  - `test/01_unit/ui/**`, `test/02_integration/ui/**`, `test/03_system/ui/**`
- **Phase-1 Frozen Compatibility Paths (Upstream Destination Repo First)**:
  - `src/app/browser/**` -> [`ormastes/simple-browser`](https://github.com/ormastes/simple-browser) (`Allow-Frozen-Legacy-Update: simple-browser` only on verified backport)
  - `src/app/llm_caret/**` -> [`ormastes/simple-caret-suite`](https://github.com/ormastes/simple-caret-suite) (`Allow-Frozen-Legacy-Update: simple-caret-llm-caret`)
  - `src/app/ide/**`, `src/app/office/**` -> [`ormastes/simple-ide`](https://github.com/ormastes/simple-ide) (`Allow-Frozen-Legacy-Update: simple-ide` / `simple-office`)
  - `src/os/**` -> [`ormastes/simple-os`](https://github.com/ormastes/simple-os) (`Allow-Frozen-Legacy-Update: simple-os`)
