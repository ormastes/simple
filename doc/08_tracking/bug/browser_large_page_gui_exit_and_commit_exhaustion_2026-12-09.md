# Browser: a large real page ends the GUI process; headless render exhausts memory; seed array font load returns a non-handle (2026-12-09)

Status: OPEN. Host: Windows 11, interpreted Rust seed built from release/1.0.0, software backend, viewport 1024x768.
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

## Open 3: memory exhaustion (run only under a memory cap)

- `SIMPLE_BROWSER_VIEWPORT=1024x768 SIMPLE_BROWSER_DUMP_PNG=<p> simple src/app/browser/main.spl https://www.wikipedia.org/`
  ends with `memory allocation of 128 bytes failed` (rc 127); the host had about 69 GB of commit
  free before and after.
- `--open https://www.wikipedia.org/` (URL given at start) exits 139 during startup, twice; during
  the first, other processes on the host failed with paging-file errors.

Inferred, not measured: these runs are the source of the 82.7 GB host commit spike seen the same
day. Next step: rerun under a job-object memory limit and find the allocation that grows in the
first-paint path.
