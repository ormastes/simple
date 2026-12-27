# TextField, TextArea & Multilingual IME Parallel Execution Plan (`release/1.0.0`)

**Date:** 2026-12-27  
**Architect / Reviewer:** Gemini Carbon (`pro`)  
**Target Branch:** `release/1.0.0` (Worktree `/Users/yoon/.simple/worktrees/rel100-neon/textfield-ime`, base `f698b8ce8c`)  
**Build Policy:** Strict **`file -> obj`** (`simple_build_runner` / `bin/release/<triple>/simple`, `SIMPLE_FILE_WORKERS=1`; zero phased/shard builds, zero Electron/Tauri)  
**Research Foundations:**
- Local Audit: [textfield_textarea_ime_multilingual.md](../../../01_research/local/textfield_textarea_ime_multilingual.md)
- Domain Specification: [textfield_textarea_ime_multilingual.md](../../../01_research/domain/textfield_textarea_ime_multilingual.md)
- GUI & Icon Rubrics: [gui_guide.md](../../../07_guide/ui/gui_guide.md), [icon_guide.md](../../../07_guide/ui/icon_guide.md)
- Repo-Split Rules: [frozen_migrated_sources.sdn](../../../../config/check/frozen_migrated_sources.sdn), [repository_ownership.md](../../infra/ecosystem_presentation/repository_ownership.md)

---

## 1. Execution Ordering & Strict Priority Mandate

Per user directive (*"first of all fix textfield/area bugs"*), execution is gated into four sequential phases with **disjoint parallel worker lanes** inside each phase:

1. **Phase 1 (IMMEDIATE PRIORITY — Fix TextField & TextArea Core Bugs, Focus, Perf, Drag-Select & Clipboard R/W)**:
   - Repair P0 `liquid_showcase/main.spl:2272` build break and `render2d` manifest/inventory registration.
   - Add cross-platform OS Clipboard **Write + Read** (`macOS NSPasteboard`, `Windows CF_UNICODETEXT`, `Linux X11 SetSelectionOwner + 64 KiB read`) and bulk `rt_winit_event_text_copy` in `spl_winit` + `GuiRenderer`.
   - Upgrade `StudioTextFieldState` and create `StudioTextAreaState` with cached metrics/line layouts, `< 1.5 ms` dirty-rect partial repaint (eliminating per-keystroke full-window `read_pixels()` churn), mouse drag-to-select + auto-scroll + double/triple-click, type-char-deletes-selection-from-start, Backspace/Delete selection, Undo/Redo, and `Cmd/Ctrl+C/X/V/A/Z`.
   - Fix focus acquisition/blur/Tab-handoff across `liquid_showcase/main.spl`, `wm_desktop_live.spl` (upgrading Quick Notes to `StudioTextAreaState` and fixing its UTF-8 1-byte backspace corruption), `studio_chrome_primitives.spl`, `widget_draw_ir.spl` (`"textarea"` emitter), `widget_hit.spl`, and new interactive verification harness `src/app/liquid_showcase/textfield_ime_lab.spl`.
2. **Phase 2 (Multilingual TrueType Fonts & Host/Fallback IME Plumbing)**:
   - Fix P0 `OTTO`/CFF invisible-glyph bug in `studio_font_kit.spl` and `engine.spl` (`sfnt_has_glyf_table` guard, bundled-first TrueType resolution, per-script `StudioMultiScriptFonts` slots, bundled SIL OFL TrueType `NotoSansKR[wght].ttf` + CJK regional coverage, and `U+FE70..U+FEFC` / `U+FF00..U+FFEF` range routing).
   - Export `rt_winit_window_set_ime_allowed`, `rt_winit_window_set_ime_cursor_area`, and `rt_winit_window_set_ime_purpose` in `spl_winit` + `GuiRenderer`; convert `GUI_EVT_IME_PREEDIT` UTF-8 byte cursor offsets to codepoint indices; enforce focus-toggle `set_ime_allowed(focused)` so unfocused shortcuts are never swallowed.
3. **Phase 3 (Korean, Japanese, Chinese & Arabic Input Engines + Suggestion Popup)**:
   - **Korean**: Pure-Simple 2-Bulsik Hangul automaton (`겹모음`, `겹받침`, *dokkaebibul* splitting, Jamo-peel Backspace, UAX #29 `GB6–GB8` clusters) + host OS IME + epoch-guarded **"Korean right composite"** auto-commit on click, drag, blur, arrow keys, Tab, and Enter.
   - **Japanese & Chinese**: Romaji-to-Kana + *bunsetsu* multi-clause underline rendering (`2px` accent active clause / `1px` muted inactive clause) + Pinyin syllable segmenter + Studio Glass `StudioImeCandidatePopup` (`1..9`, `Space`, `-/=`, `PageUp/PageDown`, `Up/Down`, `Enter`, `Esc`, mouse click selection, full-width punctuation).
   - **Arabic**: Full 36-letter + 4-Lam-Alef (`لا/لأ/إ/لآ`) contextual shaping + zero-advance Harakat (`U+064B..U+065F`, `U+0670`) + UAX #9 BiDi logical-to-visual cluster map + right-aligned RTL viewport, Harakat-peel Backspace, visual arrow motion, and multi-rect split BiDi drag-selection highlights.
4. **Phase 4 (Standalone Frozen-Repo Rollout & Carbon 30/30 Visual Verification)**:
   - Upstream PRs to `simple-browser`, `simple-caret-suite`, `simple-ide`, and `simple-os` adopting the qualified SDK `StudioTextFieldState` / `StudioTextAreaState` contracts, followed by Carbon (`pro`) 30/30 screenshot + telemetry sign-off.

---

## 2. Phase 1 Detailed Design — Fix TextField & TextArea Core Bugs First

### 2.1 Build & Manifest Fixes (Lane `P1-A` / Integrator `L0`)
- **`src/app/liquid_showcase/main.spl:2272`**: Remove duplicate trailing `st.search_field` argument so `_render_showcase_scene` receives 24 arguments matching lines `942-969` and `2501`.
- **`src/lib/unit_manifests/render2d/simple.sdn` & `src/lib/source_inventory.lock`**: Register `nogc_sync_mut/ui/studio_text_field.spl`, `nogc_sync_mut/ui/studio_text_area.spl`, `nogc_sync_mut/ui/studio_text_buffer.spl`, and `nogc_sync_mut/ui/studio_chrome_primitives.spl`.

### 2.2 Native OS Clipboard Read/Write & Bulk Event Text ABI (Lane `P1-B`)
- **`src/runtime/spl_winit/src/lib.rs` & `src/runtime/spl_winit/src/clipboard.rs`**:
  1. Remove `#[cfg(target_os = "linux")]` restriction on `mod clipboard;` and raise text transfer cap from `4096` bytes to `65536` bytes (`64 KiB`).
  2. Implement `rt_winit_clipboard_write_utf8(win: i64, ptr: *const u8, len: i64) -> i64` and `rt_winit_clipboard_read_utf8(win: i64, dst: *mut u8, cap: i64) -> i64` across all host platforms:
     - **macOS (`target_os = "macos"`)**: Use `objc2_app_kit::NSPasteboard::generalPasteboard()` + `NSPasteboardTypeString` (`clearContents` + `setString_forType` for write; `stringForType` UTF-8 copy for synchronous non-blocking read).
     - **Windows (`target_os = "windows"`)**: Use the live `WindowSlot` Win32 `HWND` (`RawWindowHandle::Win32`) with `OpenClipboard(hwnd)` + `EmptyClipboard` + `GlobalAlloc(GMEM_MOVEABLE)` + UTF-16LE `SetClipboardData(CF_UNICODETEXT)` / `GetClipboardData(CF_UNICODETEXT)` + `CloseClipboard()` (works in pure GUI windows with no console attached).
     - **Linux / BSD (`X11`)**: Keep bounded non-blocking `TimedStream` X11 reader (`rt_winit_clipboard_v1` preserved for backwards compatibility, cap raised to `64 KiB`) and add bounded X11 `CLIPBOARD` selection owner worker (`set_selection_owner` answering `TARGETS`, `UTF8_STRING`, ` text/plain;charset=utf-8`, `STRING`).
  3. Export `rt_winit_event_text_copy(ev: i64, dst: *mut u8, cap: i64) -> i64` so `GuiRenderer.poll_event()` copies `GUI_EVT_TEXT_INPUT` and `GUI_EVT_IME_PREEDIT` strings in **1 FFI call** instead of up to `4,099` per-byte calls.
- **`src/lib/nogc_sync_mut/ui/gui_renderer.spl`**:
  - Add `clipboard_set_text(content: text) -> bool` and `clipboard_get_text() -> text` (falling back seamlessly to an attached `ClipboardService` ring on headless/SimpleOS).
  - Switch `poll_event()` to use `fp_text_copy` when resolved, keeping `fp_text_byte` as legacy provider fallback.

### 2.3 Shared Editing Core, Drag Selection & `StudioTextAreaState` (Lane `P1-C`)
- **`src/lib/nogc_sync_mut/ui/studio_text_buffer.spl` (New)**:
  - `StudioTextBuffer`: UTF-8 `text`, monotonic `revision: i64`, cached `cp_to_byte: [i64]` offset array (eliminating `O(N)` `_stf_cp_len` and `_stf_cp_to_byte` rescans!), cached `line_start_cps: [i64]` line index, UAX #29 grapheme cluster boundary stepper, and coalesced 64-entry Undo/Redo ring (`Cmd/Ctrl+Z`, `Cmd/Ctrl+Shift+Z`, `Ctrl+Y`).
- **`src/lib/nogc_sync_mut/ui/studio_text_field.spl` (Upgraded)**:
  - Retain 100% backwards-compatible `StudioTextFieldState.create(...)` and `studio_draw_text_field_fast(...)` signatures while adding:
    - Cached line layout (`cached_rev`, `cached_size_px`, `cached_advs_px: [i64]`, `cached_raster: SfntRasterBitmap`) so caret blinks, arrow keys, and drag selection perform **zero SFNT outline rasterization and zero advance recomputation**.
    - Full mouse drag selection state machine:
      - `on_pointer_down(rel_x_px, shift_down, now_ms, fonts, size_px)`: `1` click = position caret (or extend if `shift_down`) + `is_dragging = true`; `2` clicks (`<= 400 ms`, `|dx| <= 4 px`) = select word; `3` clicks = select all.
      - `on_pointer_drag(rel_x_px, viewport_w, fonts, size_px)`: updates `cursor_cp` while keeping `sel_anchor_cp` pinned, and **auto-scrolls `scroll_x_px`** proportionally when `rel_x_px < 0` or `rel_x_px > viewport_w`.
      - `on_pointer_up()`: clears `is_dragging = false`.
    - Unified `handle_key_event(canon, mods, clip_get, clip_set, viewport_w, fonts, size_px) -> StudioTextEditOutcome` supporting:
      - Typing any text while `has_selection()` -> **deletes selected region `[s0, s1)` and inserts at `s0`** (`cursor_cp = s0 + ins_len`).
      - `Backspace` / `Delete` while `has_selection()` -> deletes `[s0, s1)` and collapses caret to `s0`.
      - Cross-platform primary accelerator (`(mods & (2 | 8)) != 0` — both `Ctrl` and macOS `Cmd`!): `C` -> Copy `selected_text()` to OS clipboard (disabled when `is_password`), `X` -> Copy + delete selection, `V` -> Paste from OS clipboard (stripping `\r`/`\n` to spaces in single-line `TextField`) replacing active selection, `A` -> `select_all()`, `Z` -> Undo / Redo, `Left`/`Right` with `Alt`/`Ctrl` -> word jump.
- **`src/lib/nogc_sync_mut/ui/studio_text_area.spl` (New)**:
  - `StudioTextAreaState` + `studio_draw_text_area_fast`:
    - Multi-line editing (`Enter` inserts `\n`, `Tab` inserts configurable `2`/`4` spaces or yields focus when `tab_focus_mode == true`), soft word-wrap (via `text_layout_break_opportunities`) or horizontal scroll mode.
    - Per-line layout cache (`[StudioCachedLine]`): typing on line `k` re-measures and re-rasterizes **only line `k`**.
    - Vertical + horizontal scroll offsets (`scroll_y_px`, `scroll_x_px`) with smooth Studio thin glass/satin scrollbar thumb, mouse-wheel scrolling, and **2D mouse drag selection across multiple lines** (with top/bottom viewport edge auto-scroll!).
    - `Up` / `Down` / `PageUp` / `PageDown` caret navigation preserving `preferred_x_px` across short/empty lines.
    - Multi-line selection highlight (leading partial row + full middle rows + trailing partial row) and multi-line `Cmd/Ctrl+C/X/V/A/Z`.

### 2.4 Focus Handoff, Dirty-Rect Perf & App Wiring (Lanes `P1-D` & `P1-E`)
- **`src/app/liquid_showcase/main.spl` (`P1-D`)**:
  - Eliminate duplicate `search_focused` / `search_text` desync (`search_field.focused` and `search_field.text` become single source of truth); fix the `2px` click offset (`+32` exact `inner_x`); wire `GUI_EVT_MOUSE_MOVED` drag selection when `search_field.is_dragging` (even when pointer drags outside the `224x34` box!) and `GUI_EVT_MOUSE_BUTTON(pressed=false)` `on_pointer_up()`; blur cleanly on CSD menubar clicks and `Tab` focus cycling.
  - **Dirty-Rect Fast Path (`field_only_dirty`)**: When `search_field` cursor, selection, or text changes, restore ONLY the `224x34` search rect (plus the token card rect on Tab 3 when `text` changed) from `theme_base_px`, redraw `studio_draw_text_field_fast`, and present ONLY that dirty rect via `g.stage_blit_argb_u32` + `g.present_staged` — **zero full-window `eng.read_pixels()`** (`< 1.2 ms` per keystroke/drag frame!).
- **`src/app/liquid_showcase/wm_desktop_live.spl` & `textfield_ime_lab.spl` (`P1-D`)**:
  - Wire drag selection + `Cmd/Ctrl+C/X/V/A/Z` + clean focus handoff into `browser_field` (remove artificial 96-byte cap) and `term_field`; upgrade Window 9 (**Quick Notes**) from UTF-8-corrupting raw `notes_bodies[ni].slice(0, n - 1)` to a real multi-line **`StudioTextAreaState`**!
  - Add `src/app/liquid_showcase/textfield_ime_lab.spl`: dedicated Pure-Simple interactive Studio Window hosting side-by-side `StudioTextFieldState` (Search, URL, Password) and `StudioTextAreaState` (Multi-line Multilingual Editor) across all 4 themes (`liquid_dark`, `liquid_light`, `aqua_light`, `aqua_dark`) with `--headless`, `--capture=`, `--self-test`, and live telemetry HUD (`frame_us`, `clipboard_ok`, `ime_mode`, `bidi_dir`).
- **`src/lib/common/ui/widget_draw_ir.spl`, `widget_hit.spl`, `studio_chrome_primitives.spl` & `src/app/ui_showcase/**` (`P1-E`)**:
  - Add `"textarea"` to `_widget_is_interactive_kind` and `_emit_widget` in `widget_draw_ir.spl` (multi-line wrapped rows, selection highlight rects, scrolled viewport clip, focused `2px` accent border & caret).
  - Fix `widget_hit.spl` `widget_dispatch_key` to replace active `[selection_start, selection_end)` on character input, `backspace`, and `delete`, and add text drag-selection tracking to `widget_dispatch_pointer_down` / `move` / `up`.
  - Fix `showcase_core.spl` to focus `input`/`textfield`/`textarea` on **`pointer_down`** so drag-out selection retains focus.
  - Fix `studio_chrome_primitives.spl` (`studio_draw_address_field`, `studio_draw_find_bar`) to accept optional cursor/selection/preedit slice parameters instead of hardcoding the caret at the right end of the string.

---

## 3. Phase 2 Detailed Design — Multilingual Fonts & Host/Fallback IME Pipeline

### 3.1 TrueType (`glyf`) Font Resolution & Korean/Japanese/Chinese/Arabic Asset Audit (Lane `P2-A`)
- **`assets/fonts/google-fonts/ofl/`**:
  - Bundle SIL OFL TrueType (`glyf=True`) **`notosanskr/NotoSansKR[wght].ttf`** (or static `NotoSansKR-Regular.ttf`) so all 11,172 Hangul Syllables (`U+AC00..U+D7A3`) and Conjoining Jamo (`U+1100..U+11FF`, `U+A960..U+A97F`, `U+D7B0..U+D7FF`) render deterministically on macOS, Linux, Windows, and SimpleOS without host OS fonts.
  - Verify Kana/Kanji/Hanzi coverage with bundled `NotoSansSC[wght].ttf` + optional regional `NotoSansJP[wght].ttf` / `NotoSansTC[wght].ttf` (all verified `glyf=True`).
- **`src/lib/nogc_sync_mut/ui/studio_font_kit.spl` & `src/lib/gc_async_mut/gpu/engine2d/engine.spl`**:
  1. Add `sfnt_has_glyf_table(font_path: text) -> bool` validator; **reject `OTTO`/CFF-only `.ttc`/`.otf` files** (fixing the P0 invisible-text bug caused by `/System/Library/Fonts/AppleSDGothicNeo.ttc` on macOS and `/usr/share/fonts/opentype/noto/NotoSansCJK-Regular.ttc` on Linux!).
  2. Prefer **bundled SIL OFL TrueType fonts first** (consistent with `studio_resolve_fonts()` and [gui_guide.md](../../../07_guide/ui/gui_guide.md) §3), using verified `glyf=True` system fonts (`/System/Library/Fonts/Supplemental/AppleGothic.ttf`, `C:/Windows/Fonts/malgun.ttf`, `C:/Windows/Fonts/msgothic.ttc#0`) only as secondary fallbacks.
  3. Expand `StudioMultiScriptFonts` with dedicated `hangul`, `cjk_jp`, `cjk_sc`, `cjk_tc` fields (keeping `cjk_hangul` populated for existing callers) and update `studio_select_font_for_codepoint` to cover:
     - Hangul Syllables + Jamo + Extended-A/B (`U+AC00..U+D7FF`, `U+1100..U+11FF`, `U+3130..U+318F`, `U+A960..U+A97F`) -> `fonts.hangul`
     - Hiragana + Katakana + Katakana Phonetic Extensions (`U+3040..U+30FF`, `U+31F0..U+31FF`, `U+FF65..U+FF9F`) -> `fonts.cjk_jp`
     - CJK Unified Ideographs + Punctuation + Fullwidth Forms (`U+3000..U+303F`, `U+3400..U+9FFF`, `U+F900..U+FAFF`, `U+FF00..U+FF64`, `U+FFE0..U+FFEF`) -> active locale CJK face (`cjk_sc` / `cjk_tc` / `cjk_jp`)
     - Arabic + Supplement + Extended + **Presentation Forms-A & B** (`U+0600..U+06FF`, `U+0750..U+08FF`, `U+FB50..U+FDFF`, `U+FE70..U+FEFF`) -> `fonts.arabic` (fixing shaped `U+FE70..U+FEFC` falling back to `Nunito`!).

### 3.2 Host OS IME Control & Preedit Event Plumbing (Lane `P2-B`)
- **`src/runtime/spl_winit/src/lib.rs`**:
  - Change window creation (`lib.rs:703`) from unconditional `set_ime_allowed(true)` to `set_ime_allowed(false)` until a text input focuses (or controlled dynamically via SFFI).
  - Export:
    - `rt_winit_window_set_ime_allowed(win: i64, allowed: i64) -> i64`
    - `rt_winit_window_set_ime_cursor_area(win: i64, xy_packed: i64, wh_packed: i64) -> i64` (using `PhysicalPosition::new(x, y)` and `PhysicalSize::new(w, h)`)
    - `rt_winit_window_set_ime_purpose(win: i64, purpose: i64) -> i64` (`0 = Normal`, `1 = Password`, `2 = Terminal`)
  - Handle `WindowEvent::Ime(Ime::Enabled)` so focus/session epoch resets cleanly.
- **`src/lib/nogc_sync_mut/ui/gui_renderer.spl`**:
  - Expose `me set_ime_allowed(allowed: bool) -> bool`, `me set_ime_cursor_area(x: i64, y: i64, w: i64, h: i64) -> bool`, and `me set_ime_purpose(purpose: i64) -> bool`.
  - Add helper `gui_ime_preedit_cp_range(preedit: text, byte_start: i64, byte_end: i64) -> (i64, i64)` converting `winit` UTF-8 byte offsets into exact Unicode codepoint offsets.

---

## 4. Phase 3 Detailed Design — Language-Specific Logic & Suggestion UI

### 4.1 Korean Hangul Automaton & "Right Composite" Guarantee (Lane `P3-A`)
- **`src/lib/nogc_sync_mut/ui/ime/hangul_2bulsik.spl` (New)**:
  - Complete 7-state Pure-Simple 2-Bulsik automaton (`S0..S6`), 7 compound vowels (`겹모음`), 11 compound finals (`겹받침`), *dokkaebibul* (`도깨비불`) single & compound jongseong-to-choseong splitting (`각+ㅏ -> 가+가`, `닭+ㅏ -> 달+가`), Jamo-by-Jamo Backspace peel-back (`닭 -> 달 -> 다 -> ㄷ -> empty`), post-commit full-syllable Backspace, and NFD->NFC Conjoining Jamo normalization + `GB6–GB8` grapheme cluster extension in `text_line_break.spl`.
  - Implement `StudioTextFieldState.flush_ime_preedit()` + `ime_commit_epoch: i64` right-edge commit guard:
    - Invoked automatically **before** `on_pointer_down`, `blur()`, `move_left/right/up/down/home/end`, `Tab`, and `Enter` submit so an active trailing Hangul syllable (`"한" + [글]`) commits at the exact caret and is never dropped, duplicated, or displaced.

### 4.2 Japanese Kana-Kanji & Chinese Pinyin Engines + Suggestion Popup (Lane `P3-B`)
- **`src/lib/nogc_sync_mut/ui/ime/japanese_kana_kanji.spl` & `chinese_pinyin.spl` (New)**:
  - Pure-Simple Romaji-to-Hiragana/Katakana mapper (`っ`, `ん`, 拗音 `きゃ..ぴょ`, `F6/F7` conversion) + greedy/bigram *bunsetsu* multi-clause segmenter (`Shift+Left/Right` boundary resize, `Space` candidate cycle, `Esc` two-stage revert).
  - Pure-Simple Pinyin syllable segmenter (`'` disambiguation, initial abbreviations `nh -> 你好`, optional fuzzy pairs, full-width CJK punctuation mapper) backed by an embedded compact SDN lexicon (`assets/ime/cjk_core_lexicon.sdn`).
- **`src/lib/nogc_sync_mut/ui/ime/candidate_popup.spl` (New)**:
  - `StudioImeCandidatePopup`: Studio Glass (`liquid_*` / `aqua_*`) floating candidate bar/list (`5–9` numbered candidates/page, `1..9` direct commit, `Space` commit active, `-/=` & `PageUp/PageDown` paging, `Up/Down` highlight, mouse click candidate selection without focus loss, viewport edge flip).
  - Automatic mode coordination: when Host OS IME is active (`GUI_EVT_IME_PREEDIT` received), `set_ime_cursor_area` positions the OS popup and inline clause underlines render inside `StudioTextField`/`StudioTextArea`; when in Pure-Simple built-in mode (toggled via `Ctrl+Space` / language pill, or default on SimpleOS/headless), the built-in engines + `StudioImeCandidatePopup` drive composition directly.

### 4.3 Arabic UAX #9 BiDi, Full Contextual Shaping & RTL Editing (Lane `P3-C`)
- **`src/lib/nogc_sync_mut/ui/ime/arabic_bidi_shaper.spl` & `src/lib/skia/feature/shaper/selected_complex.spl`**:
  - Expand `selected_arabic_presentation_codepoint` to cover **all 36 Arabic/Persian/Urdu letters** across `Isolated`, `Initial`, `Medial`, `Final` (`U+FE70..U+FEFC` + `U+FB50..U+FDFE`) **plus all 4 mandatory Lam-Alef ligatures** (`لا لأ لإ لآ` -> `U+FEF5..U+FEFC`), using `_arabic_joining_type` / `_joining_form` (skipping transparent Harakat `U+064B..U+065F`, `U+0670` and honoring `ZWJ` / `ZWNJ`).
  - Bridge `text_bidi.spl` (`text_bidi_resolve_levels`, `text_bidi_line_visual_order`) into `StudioLineLayoutCache`:
    - `AutoFirstStrong` / `ExplicitRtl` right-aligns text inside `StudioTextField` and `StudioTextArea` (`inner_x + inner_w - total_w`).
    - Maintains bidirectional `visual_clusters: [StudioVisualCluster]` (`logical_start`, `logical_end`, `x0_px`, `x1_px`, `is_rtl`) for exact RTL mouse hit-testing, visual `ArrowLeft`/`ArrowRight` caret movement, Harakat-first `Backspace` vs whole-cluster `Delete`, and **multi-rectangle split BiDi drag-selection highlights** across mixed Arabic + English + number runs.

---

## 5. Parallel Disjoint File Ownership Table

Workers in the same phase have **100% disjoint file sets** and never touch `doc/08_tracking/**`, `config/build/carbon_lib_packs.sdn`, `*.xxh3_*.csm`, or frozen paths (`config/check/frozen_migrated_sources.sdn`). Single Integrator **`L0`** merges lanes, updates manifests/packs, runs strict `file -> obj` gates, and lands reviewed PRs.

| Lane | Phase | Exclusive Owned Paths (Disjoint) | Deliverables |
|------|-------|----------------------------------|--------------|
| **`L0` (Integrator & Carbon Checker)** | All | `src/lib/unit_manifests/render2d/simple.sdn`, `src/lib/source_inventory.lock`, `doc/06_spec/image/**`, `doc/06_spec/03_system/**` | Merge `P1`->`P2`->`P3`, pack/inventory sync, strict `file -> obj` check/test gates, Carbon 30/30 PNG inspection, PR landing |
| **`P1-B` (Native SFFI Clipboard & IME ABI)** | 1 & 2 | `src/runtime/spl_winit/src/lib.rs`, `src/runtime/spl_winit/src/clipboard.rs`, `src/runtime/spl_winit/src/clipboard/**`, `src/lib/nogc_sync_mut/ui/gui_renderer.spl` | macOS `NSPasteboard` + Win32 `CF_UNICODETEXT` + X11 `64 KiB` clipboard **read & write**; bulk `rt_winit_event_text_copy`; `set_ime_allowed` / `set_ime_cursor_area` / `set_ime_purpose` |
| **`P1-C` (TextField & TextArea Core)** | 1 | `src/lib/nogc_sync_mut/ui/studio_text_buffer.spl`, `src/lib/nogc_sync_mut/ui/studio_text_field.spl`, `src/lib/nogc_sync_mut/ui/studio_text_area.spl` | Cached CP/line offsets & SFNT bitmap cache, mouse drag selection + auto-scroll + double/triple-click, type-to-replace, `Cmd/Ctrl+C/X/V/A/Z`, multi-line `StudioTextAreaState` |
| **`P1-D` (Showcase, Host WM & Lab App)** | 1 | `src/app/liquid_showcase/main.spl`, `src/app/liquid_showcase/wm_desktop_live.spl`, `src/app/liquid_showcase/textfield_ime_lab.spl` | Fix line `2272` build bug; `< 1.5 ms` dirty-rect `stage_blit_rect` typing/drag repaint; focus sync; upgrade Quick Notes to `StudioTextAreaState`; interactive `textfield_ime_lab.spl` |
| **`P1-E` (Widget Draw-IR, Hit & Chrome Primitives)** | 1 | `src/lib/common/ui/widget_draw_ir.spl`, `src/lib/common/ui/widget_hit.spl`, `src/lib/nogc_sync_mut/ui/studio_chrome_primitives.spl`, `src/app/ui_showcase/showcase_core.spl`, `src/app/ui_showcase/hosts/host_gui.spl` | Add `"textarea"` Draw-IR emitter; fix `widget_dispatch_key` selection replacement & pointer drag selection; focus on `pointer_down`; cursor-accurate `studio_draw_address_field`/`find_bar` |
| **`P2-A` (Multilingual Font Kit & SFNT `glyf` Guard)** | 2 | `src/lib/nogc_sync_mut/ui/studio_font_kit.spl`, `src/lib/gc_async_mut/gpu/engine2d/engine.spl`, `assets/fonts/google-fonts/ofl/notosanskr/**` | Bundle OFL TrueType `NotoSansKR`; add `sfnt_has_glyf_table` rejecting `OTTO`/CFF faces; split KR/JP/SC/TC/AR font slots; route `U+FE70..U+FEFC` & `U+FF00..U+FFEF` |
| **`P3-A` (Korean 2-Bulsik & Right-Edge Commit)** | 3 | `src/lib/nogc_sync_mut/ui/ime/hangul_2bulsik.spl`, `src/lib/nogc_sync_mut/text_layout/text_line_break.spl`, `src/lib/gui/entity/ime.spl` | 2-Bulsik automaton (`겹모음`, `겹받침`, *dokkaebibul*, Jamo-peel Backspace), `GB6–GB8` Hangul clusters, right-edge/click/blur/arrow atomic commit guard |
| **`P3-B` (Japanese/Chinese IME & Candidate Popup)** | 3 | `src/lib/nogc_sync_mut/ui/ime/japanese_kana_kanji.spl`, `src/lib/nogc_sync_mut/ui/ime/chinese_pinyin.spl`, `src/lib/nogc_sync_mut/ui/ime/candidate_popup.spl`, `assets/ime/cjk_core_lexicon.sdn` | Romaji->Kana + *bunsetsu* clause underline model, Pinyin segmenter + full-width punctuation, Studio Glass `StudioImeCandidatePopup` (`1..9`, paging, mouse select) |
| **`P3-C` (Arabic BiDi, Shaping & RTL Selection)** | 3 | `src/lib/nogc_sync_mut/ui/ime/arabic_bidi_shaper.spl`, `src/lib/skia/feature/shaper/selected_complex.spl` | 36-letter + 4-Lam-Alef shaping, zero-advance Harakat + Harakat-peel Backspace, UAX #9 logical<->visual cluster mapping, RTL right alignment & multi-rect split drag selection |

---

## 6. Test Specifications & Acceptance Criteria

### 6.1 Required Automated Specs (`test/`)
*(Note: Zero `.spl` files under `doc/06_spec/`; `find doc/06_spec -name '*_spec.spl' | wc -l` MUST equal `0`; built-in SPipe matchers only; zero `pass_todo` or dummy assertions.)*

1. **`test/01_unit/ui/studio_text_field_drag_clipboard_spec.spl`**:
   - Verifies mouse-down + mouse-drag left-to-right and right-to-left region selection, drag-past-edge auto-scroll, double-click word select, triple-click select-all, typing `"X"` replaces selected region starting at `min(anchor, cursor)`, `Backspace`/`Delete` deletes selected region, `Cmd` (`MOD_META=8`) and `Ctrl` (`MOD_CTRL=2`) Copy/Cut/Paste/SelectAll/Undo/Redo, and password-field copy refusal.
2. **`test/01_unit/ui/studio_text_area_spec.spl`**:
   - Verifies multi-line `\n` insertion/joining, soft word-wrap line table invalidation (`O(1)` untouched-line cache hits), 2D multi-line mouse drag selection, `Up`/`Down` `preferred_x_px` column retention across empty lines, and multi-byte UTF-8 (Hangul/Kana/Hanzi/Arabic) Backspace integrity (regression test for `wm_desktop_live.spl:1380`).
3. **`test/01_unit/ui/ime_hangul_2bulsik_spec.spl`**:
   - Verifies `S = 0xAC00 + (L*21 + V)*28 + T`, all 7 `겹모음`, all 11 `겹받침`, single & compound *dokkaebibul* (`"한"+"ㅏ" -> "하"+"나"`, `"닭"+"ㅏ" -> "달"+"가"`), composing Jamo-peel Backspace vs post-commit whole-syllable Backspace, and **"Korean right composite"** atomic commit on click, drag-start, blur, `ArrowLeft`/`Right`, `Tab`, and `Enter` with zero dropped or duplicated syllables.
4. **`test/01_unit/ui/ime_cjk_candidates_spec.spl`**:
   - Verifies Japanese Romaji->Hiragana (`っ`, `ん`, `きゃ`), *bunsetsu* multi-clause cursor range `(cp_start, cp_end)` & `Shift+Left/Right` clause resize, Chinese Pinyin syllable segmentation (`ni'hao`, `xi'an`, `nh` initials), candidate paging (`-/=`, `PageUp/PageDown`), `1..9`/`Space`/mouse selection, full-width punctuation, and `Escape` selection-before-composition restoration.
5. **`test/01_unit/ui/arabic_bidi_shaping_spec.spl`**:
   - Verifies all 36 Arabic letters' 4 contextual forms, all 4 Lam-Alef ligatures (`لا لأ لإ لآ` isolated & final) + Backspace un-ligaturing (`لا -> ل`), Harakat transparency (`"بِسم"` joins across kasra + `0px` mark advance + Harakat-only Backspace), UAX #9 mixed `"السعر 125 USD"` visual ordering, RTL hit-testing, and multi-segment split selection rectangles.
6. **`test/03_system/ui/textfield_textarea_multilingual_ime_spec.spl`** (+ generated manual `doc/06_spec/03_system/app/ui/feature/textfield_textarea_multilingual_ime_spec.md`):
   - End-to-end Pure-Simple `Engine2D` + `spl_winit` verification rendering Latin, Korean (`한글 입력 테스트`), Japanese (`日本語の文章変換` + candidate popup), Chinese (`中文拼音输入法` + candidate bar), and Arabic (`اللغة العربية 123 Simple` + split BiDi selection) across `liquid_dark`, `liquid_light`, `aqua_light`, and `aqua_dark` with non-zero glyph pixel ink verification (zero `OTTO`/CFF blank renders, zero tofu boxes).

### 6.2 Quantitative NFR & Carbon 30/30 Gate Targets
- **Build Cleanliness**: `bin/release/<triple>/simple check` passes with `0` errors on `src/lib/nogc_sync_mut/ui/**`, `src/app/liquid_showcase/main.spl`, `wm_desktop_live.spl`, and `textfield_ime_lab.spl` under strict `file -> obj` (`SIMPLE_FILE_WORKERS=1`).
- **Latency & Memory**:
  - Incremental keystroke / caret move / drag-selection frame in `liquid_showcase` & `textfield_ime_lab`: **`< 1.5 ms`** (`<= 4.0 ms` [gui_guide.md](../../../07_guide/ui/gui_guide.md) §4 budget), `0` full-window `read_pixels()` calls per keystroke.
  - Full `1180x760` 4-theme composite: **`< 16.0 ms`** (`>= 60 FPS`).
- **Carbon (`Model: "pro"`) Visual Sign-Off**:
  - Direct `read_file` inspection of rendered PNG captures across `liquid_dark`, `liquid_light`, `aqua_light`, `aqua_dark` scoring **`>= 9.0/10` and `>= macOS` on all `20 + 10 = 30` criteria** ([gui_guide.md](../../../07_guide/ui/gui_guide.md) §7–8, [icon_guide.md](../../../07_guide/ui/icon_guide.md) §7), `>= 7.0:1` WCAG AAA text contrast in content wells and candidate popups, and `0` patent/trade-dress violations.

---

## 7. Downstream Repo-Split Landing Order (Phase 4)

To honor [frozen_migrated_sources.sdn](../../../../config/check/frozen_migrated_sources.sdn) without blocking Phase 1–3 SDK & Showcase delivery:

1. **PR 1 (`ormastes/simple`, branch `work/textfield-textarea-core-fixes`)**: Land Phase 1 (`P1-B`..`P1-E`) + unit specs; merge via exact-head Carbon review.
2. **PR 2 (`ormastes/simple`, branch `work/multilingual-fonts-ime-shaping`)**: Land Phase 2 + Phase 3 (`P2-A`, `P2-B`, `P3-A`..`P3-C`) + Carbon-verified 4-theme captures + system specs.
3. **Standalone Product PRs (Separate Checkouts Against Qualified SDK)**:
   - `ormastes/simple-browser`: Adopt `StudioTextFieldState` in `interactive_shell.spl` Omnibox & Find Bar, forward `GUI_EVT_IME_PREEDIT` & `MouseUp`/`MouseMove` drag in `gui_window.spl`.
   - `ormastes/simple-caret-suite`: Adopt `StudioTextAreaState` (`Shift+Enter` newline, `Enter` send, drag-select, `Cmd/Ctrl+C/X/V`, IME preedit, `present_argb_u32`) in `cs_gui_native_host.spl` & `cs_gui.spl`.
   - `ormastes/simple-ide`: Forward `GUI_EVT_IME_PREEDIT`, `GUI_EVT_MOUSE_MOVED` drag, and `set_ime_cursor_area` in `ide/gui_native_host.spl` & `office/gui_native_host.spl`.
   - `ormastes/simple-os`: Upgrade `src/os/compositor/fb_backend.spl` `_render_textarea` to multi-line wrapped + selection + caret + built-in Pure-Simple IME rendering.
   - *(Optional `release/1.0.0` compatibility backport to `ormastes/simple` only after upstream merge, carrying the matching `Allow-Frozen-Legacy-Update` trailer and upstream PR URL.)*
