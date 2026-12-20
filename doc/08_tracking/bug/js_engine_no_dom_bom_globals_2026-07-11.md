---
id: js_engine_no_dom_bom_globals_2026-07-11
status: wait-verify
severity: high
discovered: 2026-07-11
discovered_by: famous-page JS conformance probe (tools/pixel_compare/probe_js_char.spl)
related: src/lib/nogc_sync_mut/js/engine/runtime.spl
related: src/lib/nogc_sync_mut/js/engine/interpreter.spl
related: src/lib/gc_async_mut/gpu/browser_engine/script/script_runner.spl
---

# JS engine binds no DOM/BOM globals — famous-page DOM JS silently no-ops

**Status:** wait-verify (2026-12-08 ARM64 audit; previously 2026-11-27 W2-3; see Updates below). The engine is pure Simple
(`src/lib/nogc_sync_mut/js/engine/**`, NOT Rust seed), and it ALREADY has host
DOM/BOM identifier hooks: `window`/`self`/`document`/`location`/`navigator`/
`chrome`/`sessionStorage`/`localStorage` resolve at
`src/lib/nogc_sync_mut/js/engine/interpreter_eval.spl:39-54` whenever the
corresponding `host_*_id >= 0`, and `document.title`/`cookie`/`body`/`location`
plus `body.innerHTML`/`textContent` member reads are handled in
`src/lib/nogc_sync_mut/js/engine/interpreter_eval_member.spl` (host_document_id
branch). The actual gap is the WIRING: the `run_page_scripts` lane
(`src/lib/gc_async_mut/gpu/browser_engine/script/script_runner.spl`) creates
`js_runtime_with_default_logger` per script and never populates the host ids
from the parsed `BeDomNode` tree, so every `host_*_id` stays -1 and the
identifiers fall through to "undefined". Fix belongs in the script_runner /
ScriptHost bridge, not in engine core. (`typeof document` etc. now at least
route through the same identifier path after the 2026-08-10 typeof fix, so
wiring the host ids will make both evaluation and feature detection work.)

## Summary

When a page's `<script>` bodies are evaluated on `JsRuntime` (via
`run_page_scripts` → `JsRuntime.eval` → `_eval_browser_host_fast_path` +
`js_parse_program_subset` + interpreter), the browser global surface is
completely absent. `document`, `window`, `navigator`, and `localStorage` are
all `undefined`, so every DOM/BOM operation a real page performs returns
`undefined` **without throwing**. The `_eval_browser_host_fast_path` table is
100% Node builtins (`require('fs')`, `Buffer`, `process`, …); there is no DOM
wiring, and the interpreter's global environment defines none of the browser
globals.

Consequence: famous-page JS such as `document.getElementById('x').innerHTML = …`
never reaches the Simple DOM API (`browser_engine/script/dom_api.spl`); it is a
silent no-op. The DOM API layer is only reachable through the
`type="text/simple"` script lane, not the JS lane.

## Minimal repros (each is a full `JsRuntime.eval` source string)

```
typeof document        // => "undefined"   (expected "object")
typeof window          // => "undefined"   (expected "object")
typeof navigator       // => "undefined"   (expected "object")
typeof localStorage    // => "undefined"   (expected "object")
document.getElementById('foo')   // => undefined (no throw, no lookup)
window.location.href             // => undefined
navigator.userAgent              // => undefined
localStorage.setItem('k','v'); localStorage.getItem('k')  // => undefined
```

Reproduce: `bin/simple run tools/pixel_compare/probe_js_char.spl` and
`tools/pixel_compare/probe_js_lane.spl`.

## Expected

A browser `JsRuntime` should expose at minimum `document` (with
`getElementById`/`querySelector`/`querySelectorAll`/`createElement`),
`window`/`window.location`, `navigator.userAgent`, and `localStorage`, bridged
to the existing `browser_engine/script/*` API and the parsed `BeDomNode` tree
the `ScriptHost` already holds.

## 2026-08-09 re-verification (worktree agent)

Re-ran `tools/pixel_compare/probe_js_char.spl` fresh in an isolated worktree
(no `bin/simple` deployed there; used the main repo's seed binary). Confirmed
still reproducing exactly as described:

```
[WARN] [page-scripts] ReferenceError: document is not defined
[0] undefined   ... [7] undefined   (DOM/BOM-dependent probes)
[8] 8.0                              (non-DOM arithmetic, works)
[9] 2,4,6                            (non-DOM array ops, works)
```

`document` is still unresolved in the JS interpreter's global environment;
non-DOM builtins are unaffected. This is genuine engine-core work (new global
object surface + bridging to `browser_engine/script/dom_api.spl`), not a
scoped bugfix — **confirmed ARCHITECTURAL-OPEN**, left as filed.

## Notes

Google's inline scripts in `google_live.html` (11 script bodies) all `eval`
without error precisely because they never depend on a populated DOM — they
return `undefined` and move on. No parser hang was observed on that corpus.

## Update 2026-11-06 — minimal BOM subset bound in run_page_scripts

`run_page_scripts` (`script/script_runner.spl`, `_bind_minimal_bom_globals`)
now binds `window`/`self`/`globalThis`, `navigator` (userAgent/language/
platform) and `location` (about:blank) before evaluating page scripts.
RED 4/5 -> GREEN 5/5: `test/01_unit/browser_engine/script/page_scripts_bom_globals_spec.spl`.
`BrowserSession` already binds the full surface. STILL OPEN for this lane:
`document` (getElementById/querySelector/createElement), `localStorage`, and
DOM-tree bridging; those need the ScriptHost/BeDomNode bridge.

## Update 2026-11-27 (Windows host, W2-3)

- `src/lib/gc_async_mut/gpu/browser_engine/script/script_runner.spl` (`_bind_bom_and_dom`, `run_page_scripts`, `run_page_scripts_with_dom`) now projects `BeDomNode` subtrees and binds `window`/`self`/`globalThis`/`document`/`location`/`navigator`/`localStorage`/`sessionStorage`, including `getElementById`, `querySelector`, and `createElement`.
- Fixed the remaining engine item in `.sdn` row 1 (`typeof` on eagerly-installed builtin globals like `console`, `Math.max`, `JSON.stringify`): `JsRuntime.new_browser` and `JsRuntime.create` in `src/lib/nogc_sync_mut/js/engine/runtime.spl` now call `interpreter.setup_globals()`.
- Verified on Windows seed (`--mode=interpreter`):
  - `test/01_unit/lib/js/function_scope_chain_and_global_constructors_spec.spl`: 4/4 PASS (includes `typeof console`/`console.log`/`Math`/`Math.max`/`JSON`/`JSON.stringify` + `Math.max(1, 5, 3) == 5.0` on both `new_browser` and `create`).
  - `test/01_unit/lib/js/js_native_confinement_spec.spl`: 6/6 PASS; `es2015_parser_prevention_spec.spl`: 3/3 PASS; `interpreter_object_single_owner_spec.spl`: 1/1 PASS; `promise_constructor_spec.spl`: 6/6 PASS.
  - `run_page_scripts` probe verified all 15 `typeof` DOM/BOM/builtin checks (`console`..`document.createElement`) and `localStorage.setItem`/`getItem`.
- Pending fast self-hosted `bin/simple` verification of the full multi-tag `page_scripts_bom_globals_spec.spl` suite (exceeds timeout under Windows seed interpreter).

## Verification 2026-12-08 (ARM64 Linux, goal-a2-v4)

- `test/01_unit/lib/js/function_scope_chain_and_global_constructors_spec.spl`: `4/4` PASS (`RC=0`)
- `test/01_unit/lib/js/js_native_confinement_spec.spl`: `6/6` PASS (`RC=0`)
- `test/01_unit/lib/nogc_sync_mut/js/engine/es2015_parser_prevention_spec.spl`: `4/4` PASS (`RC=0`)
- `test/01_unit/lib/nogc_sync_mut/js/engine/interpreter_object_single_owner_spec.spl`: `1/1` PASS (`RC=0`)
- `test/01_unit/lib/nogc_sync_mut/js/engine/promise_constructor_spec.spl`: `6/6` PASS (`RC=0`)
- `test/01_unit/browser_engine/script/page_scripts_bom_globals_spec.spl`: timed out (`>59s`, `RC=124`) under `bin/local/simple` seed interpreter; remains `wait-verify` pending fast self-hosted `bin/simple` verification.
