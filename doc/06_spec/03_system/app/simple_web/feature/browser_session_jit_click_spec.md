# BrowserSession Scripted Page & Click Mutation Under JIT

> Verifies that `BrowserSession` opens a scripted HTML document and dispatches a `click` DOM mutation when running JIT-compiled via a child `simple run` process.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

## At a Glance

| Field | Value |
|---|---|
| Category | Testing |
| Status | Active |
| Requirements | REQ-WEB-008 |
| Coverage | `src/lib/gc_async_mut/web/browser_session.spl`, `src/lib/gc_async_mut/web/browser_session_runtime.spl` |
| Source | `test/03_system/app/simple_web/feature/browser_session_jit_click_spec.spl` |
| Source SHA-256 | `edff666a437ea487a032f24e52ffa18d9d84a3635213dc497a2f729abb8c16ad` |
| Updated | 2026-12-01 |

## Purpose and Mechanism

Because `simple test` executes spec files under the interpreter, an in-process spec check cannot detect JIT-only faults in `BrowserSession` (`JsLogger`/`LogLevel` module mismatch in `browser_session.spl` and nested `Ok(JsValue.String(..))` pattern miss in `browser_session_runtime.spl`). This spec resolves the compiler binary via `std.spec.engine_probe.simple_binary` and spawns `html_layout_compare` in a clean child `simple run` process (with `SIMPLE_EXECUTION_MODE`, `SIMPLE_RUNTIME_MODE`, and `SIMPLE_MCDC_MODE` unset) so the `events` suite runs JIT-compiled on the software lane.

## Scenarios

### BrowserSession under JIT

1. **Opens a scripted page and a click mutates the document:**
   - Spawns `simple run src/app/html_layout_compare/main.spl -- --suite events --compare-backends software --out-dir build/browser_session_jit_click`.
   - Asserts `stderr` does not contain `"match expression exhausted"`, `stdout` does not contain `"no page_button found"` or `"click did not change the frame"`, `stdout` contains `"VERDICT: PASS"`, and exit code equals `0`.
