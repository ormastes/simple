# Native showcase DOM tab bridge gap

Status: FIXED (2026-11-29 — generic JS DOM bridge [role="tab"]/[role="tabpanel"] selectors, Array.prototype.slice, setAttribute/removeAttribute/focus/blur, document.activeElement, tabIndex, hidden reflection, and JS braceless if/else-if/else parser fix verified green on macOS arm64)

## Evidence

- `examples/06_io/ui/web_render_file_gui.spl` previously consumed only close
  events. It now opens the full fixture through
  `HostedWebContentSession.create_document`, dispatches ordered native pointer,
  key and committed-text events through the production hosted session, and
  submits changed BrowserSession documents on the strict renderer path.
- `src/lib/gc_async_mut/web/browser_session.spl`, `install_dom_bridge` around
  line 1812, generates `__simple_dom_matches` supporting ID, class and tag-name
  selectors only. The fixture's `[role="tab"]` and `[role="tabpanel"]` queries
  therefore return empty arrays.
- The bridge installer does not install element `setAttribute`,
  `removeAttribute`, or `focus` methods. `_bind_dom_node`, `_refresh_dom_node`
  and `_apply_dom_element` reflect id/class/value/style, but do not reflect
  `tabIndex` or `hidden`. The existing fixture uses these standard DOM APIs.

## Required repair and evidence

Generic JavaScript parity still requires these DOM surfaces in the
BrowserSession-owned bridge. The native showcase explicitly uses
`src/os/hosted/web_showcase_native_tabs.spl`: actual semantic target IDs feed
`WebShowcaseState`, then one bounded attribute batch updates aria-selected,
tabindex and hidden through BrowserSession. This preserves document generation,
unrelated DOM/form state and the shared rendering path. It does not claim that
the missing JavaScript APIs are implemented.

`test/02_integration/rendering/web_showcase_native_tabs_spec.spl` exercises the
actual complete fixture through production layout hit testing and hosted DOM
dispatch. It requires all seven panel selections, distinct focus/selection,
Home/End and Enter/Space activation. Execution remains pending the admitted
self-hosted test runtime; source inspection does not establish a PASS.

Native presented pixels, physical cursor-to-framebuffer scaling and frame
completion timestamps still require the separate 4K device/presentation check.
The runner reports successful presentation submission without claiming scanout.

## Related input correctness fix

`winit_wait_input_into` now accepts the caller's previous cursor coordinates.
Native button events contain no coordinates; resetting to zero between wait
batches could direct a click at the page origin when movement arrived in the
preceding batch. Existing callers retain the previous default behavior; the
showcase explicitly carries cursor state between waits.

## 2026-11-13 triage (UI batch B, Linux aarch64, release/1.0.0 @ 35144b7f5e93): LIVE, not closed

Source re-read: `install_dom_bridge` (`browser_session.spl:1814`) still
generates `__simple_dom_matches` for `#id`, `.class` and tag-name selectors
only. `browser_session.spl` contains no `setAttribute`, `removeAttribute`,
`focus`, `tabIndex` or `hidden` bridge surface. The generic JavaScript DOM gap
is unchanged.

Execution attempt for the native adapter evidence: `simple test
test/02_integration/rendering/web_showcase_native_tabs_spec.spl` on the Rust
seed, 16G cgroup cap, `timeout 900`. It produced no `SPEC FILE VERDICT` line
and was killed at 900 s (rc=124). No pass or fail is claimed from it; the
"executable interactive completion remains pending" line above still stands.

Not fixed in this lane. The repair needs attribute storage and reflection
added across the JS-engine host-DOM snapshot arrays and the BrowserSession
bridge (attribute selectors, `setAttribute`/`removeAttribute`, `focus`,
`tabIndex`/`hidden` reflection), which is feature work in the JS-engine and
browser-session lane, and its acceptance spec does not reach a verdict within
this host's run cap on the seed interpreter. Row stays open. Grant: a
self-hosted native test runtime, or a longer run budget for that spec.


---

## Lane disposition 2026-11-13 (p3-misc-b)

open for generic JS DOM parity per in-file status; owner: web/native bridge lane.


---
## 2026-11-13 triage — lane live-p3-l6 (Windows host, seed bin/simple.exe, base f790f7f266e)

Concur with the UI-batch-B disposition: `install_dom_bridge` still generates
`__simple_dom_matches` for `#id`/`.class`/tag selectors only, and no
setAttribute/removeAttribute/focus/tabIndex/hidden bridge surface exists in
`browser_session.spl`. The repair is cross-cutting JS-engine/browser-session
feature work whose acceptance spec does not reach a verdict within this host's
run cap on the seed interpreter. No in-lane change.

---

## 2026-11-29 Resolution & macOS arm64 Verification

### Changes Implemented (`src/lib/gc_async_mut/web/browser_session.spl`)

- **Snapshot & reflection fields on `BrowserRuntimeState`**:
  - Added `dom_hidden_snapshots: [bool]` and `dom_tab_index_snapshots: [i64]` across `BrowserRuntimeState` definition, `BrowserRuntimeState.create`, `_bind_dom_node`, `_refresh_dom_node`, `install_document_state`, `adopt_host_body_bridge`, `clone`, `_apply_dom_element`, and `sync_dom`.
  - Added `_browser_dom_default_tab_index(node)` (`tabindex` attribute if present, else `0` for `button`/`input`/`select`/`textarea`/`a`, else `-1`) and included `"hidden"` in `_browser_dom_is_special_attr` alongside `checked`/`disabled`/`selected`.
- **Bidirectional `hidden` & `tabIndex` reflection**:
  - `_bind_dom_node`, `_refresh_dom_node`, and `adopt_host_body_bridge` initialize host `"hidden"` (`JsValue.Boolean`) and `"tabIndex"` (`JsValue.Number`).
  - `_apply_dom_element` and `sync_dom` detect `hidden` and `tabIndex` mutations, update `BeDomNode` and `attr_id` before `_browser_dom_sync_attrs_to_node` runs (preventing stale `"hidden"` re-addition or `"tabindex"` overwrite), and honor `removeAttribute('tabindex')` via `__simple_tabindex_removed`.
  - Updated JS `document.createElement`, `__simple_dom_install`, `getAttribute`, `hasAttribute`, `setAttribute`, `removeAttribute`, and `__simple_serialize_node` for `hidden` and `tabIndex`/`tabindex`.
- **`focus()` / `blur()` / `document.activeElement` & `Array.prototype.slice`**:
  - Initialized `document.activeElement = document.body || null` on document installation; updated `el.focus()` to clear `data-focused` from the previous `document.activeElement` (and any `[data-focused="true"]` element) before setting `document.activeElement = this` and `data-focused="true"`, and added `el.blur()`.
  - Installed `Array.prototype.slice` (`__simple_array_slice`) when `Array` is undefined in the JS runtime (`setup_globals()` does not define `Array`, and `_get_obj_id` returns `-1` for `JsValue.Function`), so `Array.prototype.slice.call(document.querySelectorAll('[role="tab"]'))` and `('[role="tabpanel"]')` work in `examples/06_io/ui/browser_common_elements_showcase.html`.

- `src/lib/nogc_sync_mut/js/engine/parser.spl` (`js_parse_program_subset`):
  - Rejoins top-level `;`-separated chunks starting with the keyword `else` onto the preceding `if` statement so braceless `if (...) ...; else if (...) ...; else return;` chains (used in `browser_common_elements_showcase.html` keydown handling) keep their `else if` / `else` branches attached instead of executing `else return` unconditionally.

### Unit Specs Added

- `test/01_unit/web/browser_session_dom_tab_bridge_spec.spl`:
  - Verifies `[role="tab"]` / `[role="tabpanel"]` selectors, `Array.prototype.slice.call(document.querySelectorAll(...))`, `tabIndex` defaults and reflection, `hidden` property & attribute reflection, `setAttribute`/`removeAttribute`, `focus()`/`blur()`/`document.activeElement`, and showcase-style tab interactions across `click`, `ArrowRight`, `Enter`, `End`, `Space`, `Home`, and `ArrowLeft`.
- `test/01_unit/web/js_parser_braceless_if_else_chain_spec.spl`:
  - Verifies braceless `if (...) ...; else if (...) ...; else ...;` key-routing chains keep all branches attached in `BrowserSession.eval_script`.

### Verification Status (2026-11-29)

- `sh scripts/audit/direct-env-runtime-guard.shs --working`: `STATUS: PASS direct-env-runtime-guard`.
- macOS arm64 SSpec overlay verification (`2026-11-29`):
  - `test/01_unit/web/browser_session_dom_tab_bridge_spec.spl`: `2 examples, 0 failures` (`outcome=OK`).
  - `test/01_unit/web/js_parser_braceless_if_else_chain_spec.spl`: `1 example, 0 failures` (`outcome=OK`).
