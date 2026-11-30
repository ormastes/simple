# Bug: compare app `--suite events` aborts under JIT in `BrowserSession.open_html` (2026-11-30)

Status: open. Found in lane `work/gpu-w5-chrome-20261130` on base
`origin/release/1.0.0` a6264450956.

## Symptom

```
<seed> run src/app/html_layout_compare/main.spl -- --suite events --compare-backends software --out-dir <dir>
invalid pattern: match expression exhausted without matching any pattern (no arm matched); match at line 32
rc=134 (abort, core dumped)
```

- The seed is `/home/yoon/.cache/cargo-target-gpu-w4/release/simple` (63259176
  bytes, built 2026-11-30 22:41 with `--features vulkan,cuda`).
- The run is aborted inside `session.open_html(...)` in
  `compare_run_event_suite`, before any frame is rendered. Temporary prints
  placed around each call located it there.
- `--suite animation` passes in the same binary and tree. Its 12 frames take
  9-75 ms each.

## Cause, as far as it is known

- PR #13136 typed the JS eval error in
  `web_multi_script_engine.spl` (`val js_err: JsError = e`). That removed the
  HIR lowering drop `struct 'ANY' field 'message'`, so `main.spl` now
  JIT-compiles instead of falling back whole to the interpreter.
- Before #13136 the whole module was interpreted: `[jit-fallback] ... whole
  module dropped to the interpreter`. The events suite then passed, at about
  0.6-2 s per 1x frame.
- Now the events path runs JIT with a `hybrid-interp-splice` demotion. A
  `match` at line 32 reaches a value that none of its arms name.
- The site is not identified by the abort text. One candidate is
  `_log_level_rank` in `src/lib/nogc_sync_mut/js/engine/js_error.spl`.
- The likely trigger is that two `LogLevel` enums are compiled together:
  - `browser_session.spl` builds its `JsLogger` from
    `std.common.js.engine.js_error`.
  - `nogc_sync_mut/js/engine/runtime.spl` uses `std.js.engine.js_error`.
  - The seed already warns that `JsLogger`/`JsError` "has 2 co-compiled
    definitions".
- Importing `JsError` from `std.js...` or `std.common...` instead does not fix
  it; both were tried.
- In a standalone probe on the same JIT binary, `BrowserSession` returned an
  80-character document with no `page_button`. The session path is wrong under
  JIT even when it does not abort.

## Experiment: aligned import paths move the failure (2026-12-01)

- Change tried: in `browser_session.spl:72` (`JsLogger`) and
  `browser_session_runtime.spl:71` (`JsError`), import from
  `std.js.engine.js_error`, the path `runtime.spl:7` uses, instead of
  `std.common.js.engine.js_error`.
- Result: the abort is gone, so the mixed import paths are part of the
  trigger.
- The next failure is the one the standalone probe showed:
  - `FAIL event ev01: no page_button found, click was not dispatched`.
  - `ev01_before` and `ev01_after_click` render in about 2 ms with no
    difference between them. The session document is effectively empty under
    JIT.
- Reverted, because it is not a fix on its own. Fixing events under JIT needs
  both:
  1. One `js_error` module identity for session and runtime.
  2. The `BrowserSession.open_html` / `render_html_document` path producing
     the real document under JIT.

## Not done (deliberately)

- Reverting #13136 would re-drop `main.spl` to the interpreter. The dpr4
  frames would then become unusable: the interpreted spec wrote no frame in
  10 minutes.
- No catch-all arm was added. It would hide the cross-module enum mismatch.

## Acceptance

- `--suite events --compare-backends software,vulkan,cuda --device-scale 4`
  reaches `VERDICT: PASS` under JIT, with no `jit-fallback` line.
- The JIT path meets the 12 ev01 rows already in
  `examples/browser/html_layout_compare/chrome_event_animation_near12_baseline.Linux-aarch64.dpr4.txt`.
  They were measured offline from interpreter-fallback frames: near12 is
  99.87 before, 99.85 after the click and 99.92 when scrolled, and every lane
  is 0 px from software.
- `test/03_system/app/simple_web/feature/chrome_event_animation_gpu_compare_spec.spl`
  is green.
