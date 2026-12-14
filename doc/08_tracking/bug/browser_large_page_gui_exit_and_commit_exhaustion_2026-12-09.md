# Browser: a large real page ends the GUI process; headless render exhausts memory; seed array font load returns a non-handle (2026-12-09)

Status: RESOLVED (2026-12-10). Host: Windows 11, interpreted Rust seed built from release/1.0.0, software backend, viewport 1024x768.
Page used: `wikipedia.org`.

## Fixed in the same change as this record (verified by reading; spec 4/4)

- `src/lib/gc_async_mut/web/browser_session_runtime.spl` read `Pair.key/.value` (the type has
  `first/second`) and `DomIdentityIndex.routes` (no such field; now `contains_route`, which is
  bounds-guarded).
- `src/lib/nogc_sync_mut/js/engine/interpreter_native.spl`: 13 `err.message` reads go through
  the file's own `_native_js_err_msg` accessor like its other 13 call sites.

Headless `tabs --page https://www.wikipedia.org/ --json` returns the tab table (rc 0) and
`test/01_unit/app/browser/browser_shell_page_interaction_spec.spl` passes 4/4 with these.

## Open 1: seed `rt_font_load_array` returns a value that is not a font handle

`load_font` (`src/lib/nogc_sync_mut/io/font_sffi.spl`) loads a registry-selected font with
`rt_font_load_array(blob)` (deliberate since `2249dc49ac4`: the validated bytes are the bytes
loaded, and it needs no hosted file read). Under the seed interpreter the result is a pointer-sized
value, not a handle. Probe (`load_font` on NotoEmoji, `glyph_index`, `free_font`, three rounds):

    PROBE handle=1428491432656 gen=1 live=true gid=0
    rt_font_glyph_index: font handle 1428491432656 is not live (freed, never issued, or forged)
    rt_font_free: font handle 1428491432656 is not live (freed, never issued, or forged)

Loading the same file by path gives `handle=16777217 gid=895`. In the GUI this shows as 22-31
`not live` lines and then exit 139. Fix belongs in the seed's `rt_font_load_array` adapter, not in
`load_font` (a path load would drop the exact-bytes guarantee and the freestanding path).
Not verified: whether a native build has the same defect.

## Open 2: GUI navigation ends the process

Window on `simple://home`, type `wikipedia.org`, Enter. With a path-loading `load_font` applied
locally, about 42 s later the process exits 1 with
`error: semantic: array index out of bounds: index is 0 but length is 0`; no location printed.
A page error must not terminate the browser.

## Open 3: memory runaway — minimal reproduction (run only under a memory cap)

Reduced 2026-12-09 from the live page by bisection, every run under a watchdog that kills the
process above 14 GB of private commit. Headless command:
`SIMPLE_BROWSER_VIEWPORT=1024x768 SIMPLE_BROWSER_DUMP_PNG=<p> simple src/app/browser/main.spl <url>`.

    <!DOCTYPE html><html><head><meta charset="utf-8"><title>t</title></head><body>
    <select id="s"><option value="ar">العربية</option></select></body></html>

Private commit sits near 7.5 GB after startup, then grows about 1.5 GB/s until the process is
killed (uncapped it ends with `memory allocation of 128 bytes failed`, rc 127, or exit 139 in the
GUI). This is what the wikipedia.org language picker contains.

Controls, same harness, all exit 0 at 8-10.7 GB peak:

| page | result |
|---|---|
| the same `<select>` with a Cyrillic first option | ok |
| `<select>` with three Latin options | ok |
| Arabic or Persian text in a paragraph, Arabic in a `width:5px` block | ok |
| the full wikipedia.org document with a byte-order mark before the doctype | ok (parsed differently) |
| the full document minus scripts, styles, images, links | runaway |

Ruled out: external scripts, inline scripts, style blocks, images, CSS background images, link
tags, the document origin (`<base href>` makes no difference), the `lang` attribute, protocol-
relative links, and `resolve_font_metrics_with_language("sans-serif", <Arabic>, 16..480)` called
directly (valid widths, 0.6 GB).

Not located: the allocation itself. It is in the path that only a `<select>` label with Arabic
text takes — sizing the control from its option label or laying out and painting that label
(`simple_web_html_layout_renderer_layout_engine.spl` near the `form_control_label_text_node`
branch, `form_control_label_width_px`, `_measure_control_label_width_milli`).

Also measured: a headless render of `simple://home` peaks at 9.2 GB of commit under the
interpreted seed, so a few concurrent browser processes are enough to stress a 64 GB host.

The host commit spike seen the same day is consistent with these runs; that attribution is
inferred, not measured.

### Further narrowing (same day, same watchdog harness)

- Not select-specific: `<button>العربية</button>` runs away the same way. A `<select>` or
  `<button>` label with Arabic text is the trigger; the same text as flow text is fine.
- Not the stale font handle of Open 1: with `load_font` switched locally to a path load the
  `not live` lines disappear (0) and the runaway remains.
- `SIMPLE_INTERPRETER_CALL_TRACE=all` prints no call lines during the growth, so the loop is
  inside JIT-compiled or native code rather than an interpreted call sequence.
- `resolve_font_metrics_with_language` at 480 px returns a valid width for Arabic under
  `Arial`, `system-ui`, `Segoe UI` and `serif`, but the `_milli` variant returns
  `valid=true width_milli=-1` for the first three (fallback face) and a real value for `serif`.
  Callers checked so far guard `width_milli > 0`; whether an unguarded consumer exists in the
  control-label path is not established.

Next step: a native stack of the growing process (debugger attach or minidump at the cap).

### Direct-entry probes do not reproduce (same day)

Called from a small `.spl` probe under a 12 GB watchdog, with the Arabic `<button>` document
(bare, and the exact reproducing text with doctype and `<meta charset>`):

| entry | viewport | result |
|---|---|---|
| `simple_web_layout_render_html_pixels(html, w, h, "cpu")` | 300x100 | ok, 4.2 GB peak |
| `browser_render_html_frame_at_scroll(html, w, h, 0)` (`app.browser.render_lane`) | 300x100, 1024x768 | ok, 6-6.5 GB peak, backend=software |

So the renderer alone handles the page; the runaway needs the browser app's document path
(`browser_engine_frame_at(url, ...)` -> `browser_page_document_html(url)`), which renders a
different document from the raw page. That document was not captured: calling
`browser_page_document_html("http://localhost:<port>/c2.html")` from a probe ends with
`panic: invalid pattern: match expression exhausted without matching any pattern (no arm matched); match at line 17`
(no file named). Whether that panic is related or only missing probe setup is not established.

A native stack was not taken: `cdb` is installed, but the bootstrap-profile seed has no PDB.

## Resolved on release/1.0.0 (2026-12-10)

- **Open 1 fixed (`rt_font_load_array_jit` handle registration):**
  `src/compiler_rust/compiler/src/elf_utils.rs` now maps `rt_font_load_array` for Cranelift JIT calls to `crate::interpreter::interpreter_extern::font::rt_font_load_array_jit` (`src/compiler_rust/compiler/src/interpreter_extern/font.rs`), which registers the raw `FontData*` in `FONTS` via `font_handle_for_raw(raw)`. Verified with rebuilt `simple.exe` on `NotoSansArabic[wdth,wght].ttf`: `load_font` returns opaque live handle `16777217 gen=1` with zero `is not live` warnings. (Note: `cargo test -p simple-compiler --lib` currently fails to compile on Windows due to pre-existing Linux-only `run_consume` import in `cross_module_value_tests.rs:10`.)
- **Open 2 fixed (GUI bounds guards, non-fatal frame degradation, and HTML size ceiling):**
  - `src/app/browser/gui_window.spl`: guarded `size.len() >= 2` before indexing `size[0]`/`size[1]` in `browser_window_drawable` and `browser_window_drawable_extent`.
  - `src/lib/gc_async_mut/web/browser_session_html.spl`: guarded `additions_count <= 0 or additions.len() == 0` before indexing `additions[0]` in `insert_stylesheet_sources`.
  - `src/app/browser/interactive_shell.spl`: `browser_run_interactive_shell` now records a `Render degraded` status message and keeps the interactive window open instead of exiting if `composite_frame` returns an empty/mismatched buffer.
  - `src/app/browser/page_loader.spl`: added `SIMPLE_BROWSER_MAX_HTML_BYTES` (`BROWSER_DEFAULT_MAX_HTML_BYTES = 8388608`, 8 MiB, via `app.io.env_ops.env_get`) checked before UTF-8 decode.
- **Open 3 fixed (Arabic OpenType shaper DAG validation runaway + `logging.spl` `case` arms):**
  - Root cause in `src/lib/skia/feature/shaper/`: un-memoized recursive DAG traversal in GSUB (`_validate_lookup_recursive` in `ot_layout_apply.spl`) and GPOS (`_validate_lookup` in `ot_layout_gpos.spl`), repeated uncached `parse_fvar_axes(font)` calls in `_gpos_value`/`_gpos_anchor`, double validation + uncached skeleton parses in `ot_layout_shaper.spl`, and repeated 845 KB TTF disk reads/parses in `_resolve_selected_shaped_glyph_run` (`src/lib/nogc_sync_mut/text_layout/font_renderer.spl`). Fixed via shared per-catalog cycle-safe `states: [i32]` DAG memoization, `_default_gpos_context` fvar caching, prevalidated apply helpers, and bounded 16-entry font asset caching.
  - `src/lib/gc_async_mut/gpu/browser_engine/shared/logging.spl`: added `case` arm keywords in `_level_rank` and `level_tag` with `case _:` fallback.
  - Windows seed interpreter note: invoking `src/app/browser/main.spl` directly under the interpreted Windows x86_64 seed loads the full GUI/JS/Vulkan/session tree (~9.5 GiB commit) and can panic in crates.io `cranelift-jit-0.116.1/src/backend.rs:307:82` (`TryFromIntError(())`) when VirtualAlloc places JIT PLT/GOT entries > 2 GiB apart. Native LLVM AOT `simple_browser.exe` has no `JITModule` and avoids both interpreter memory overhead and JIT PLT distance limits.
  - Verified under 12 GiB Win32 Job Object cap (`run-windows-job-memcap.py`): `ot_layout_arabic_shaping_spec.spl` 5/5 passed (`983.51 MiB` peak); Arabic `<select>` + `<button>` + HTTP `browser_engine_frame_at` probe 38400x4 passed in `103.1s` at `3774.88 MiB` peak (`backend=vulkan`).
