# Bug: compare app `--suite events` aborts under JIT in `BrowserSession.open_html` (2026-11-30)

Status: fixed 2026-12-01 in the same lane (root cause below). Found in lane `work/gpu-w5-chrome-20261130` on base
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

## Regression check

- **Base `975634e372d` (parent of the #13136 merge).** `run main.spl`
  failed before reaching the events path, with `SPL-PAT-001` at
  `JsInterpreter.collect_garbage`.
- **#13136 merge `a6264450956`.** The run aborts as shown above.
- **Verdict.** #13136 did not break a working JIT path. It made the events
  path compile under JIT for the first time, and that exposed the two
  faults below.

## Root cause

There are two independent faults, and both are JIT-only.

1. **The abort.** `browser_session.spl` built its `JsLogger` from
   `std.common.js.engine.js_error`. `JsRuntime` (`nogc_sync_mut`) takes the
   `JsLogger` of `std.js.engine.js_error`, which resolves to
   `nogc_sync_mut`.
   - The two modules each define their own `LogLevel`.
   - `_log_level_rank` (nogc `js_error.spl:32`) received the common
     `LogLevel` and no arm matched.
   - Fix: the session imports `JsLogger` from
     `std.nogc_sync_mut.js.engine.js_error`.
   - `browser_session_runtime.spl` imports `JsError` from the same module,
     because that is the type `JsRuntime` returns.
2. **The empty document.** Runtime initialization matched
   `Ok(JsValue.String(value))` on `runtime.eval(..)`.
   - The seed JIT misses that nested pattern while several `JsValue` enums
     are co-compiled.
   - `open_html` then returned "browser runtime initialization returned
     invalid result" and the page stayed `about:blank`.
   - Seed bug, with a 6-line repro:
     `doc/08_tracking/bug/seed_jit_nested_enum_pattern_miss_2026-12-01.md`.
   - Workaround (`# ponytail:`): bind `Ok(init_value)`, then match the
     payload.

The earlier guess that importing `JsError` through `std.js` would fix it
was wrong. It was the logger, plus the separate pattern miss.

## Test

- `test/03_system/app/simple_web/feature/browser_session_jit_click_spec.spl`
  runs the events suite on the software lane in a JIT child.
- Red on the unfixed tree: `match expression exhausted ... match at line
  32`, child exit `-1`.
- Green after the fix: `ev01_after_click ... changed=26141` and
  `VERDICT: PASS`.
