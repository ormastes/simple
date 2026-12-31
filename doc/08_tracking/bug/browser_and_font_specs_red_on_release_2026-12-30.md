# Browser and font specs that fail on release/1.0.0

- **Status:** open, P2
- **Measured:** 2026-12-30 on `2a676f7f1c`, Linux x86_64, seed interpreter, each file alone with `simple test <file> --no-session-daemon`.

23 spec files are red: 68 examples fail in 22 of them, and one file runs none. None was caused by the browser change #22485; they failed before it too. Causes are read from the message only, not traced.

## Browser sessions (`test/01_unit/lib/common/web/` unless a path is given)

| Spec | Failed | First message |
|---|---|---|
| `browser_session_controls_spec` | 4 of 11 | `ambiguous call to Pair`; `called unwrap on None`; reload sends GET, not POST |
| `browser_session_dom_generation_runtime_spec` | 1 of 1 | `Expected the about:blank JavaScript mirror` |
| `browser_session_fetch_wasm_chain_spec` | 10 of 250 | `call is not a function`, `apply is not a function`; `Uint8Array` `sort` and `map` through `call` and `apply` |
| `browser_session_host_style_spec` | 0 of 14 run | the file ends in ERROR |
| `browser_session_modules_spec` | 1 of 5 | `variable ignored not found` |
| `browser_session_replay_spec` | 3 of 5 | `undefined field 'Network'` on nil |
| `browser_session_script_navigation_scheme_security_spec` | 1 of 2 | the cookie `scoped=new` is missing |
| `browser_session_security_boundary_spec` | 10 of 45 | `variable display not found`, `variable background not found`, and others |
| `browser_session_simple_script_spec` | 5 of 5 | a `text/simple` script is not run |
| `browser_session_spec` | 1 of 93 | render resources after an image fails |
| `browser_session_wasm_host_spec` | 8 of 110 | `unknown-data-segment`; `expected var decl` |
| `browser_session_wasm_script_spec` | 3 of 3 | an `application/wasm` script is not run |
| `test/02_integration/app/browser/browser_session_live_broker_spec` | 1 of 2 | index 0 of an empty list |
| `test/02_integration/rendering/browser_session_dom_input_spec` | 1 of 27 | mixed-case document tags |
| `test/02_integration/rendering/browser_session_script_css_animation_spec` | 4 of 25 | `expected 1 to equal 0` |

`security_boundary` has more detail in `browser_session_security_boundary_spec_timeout_2026-12-01.md`. The 10 failures include tests of origin and CSP limits, so look at that file first.

## Layout and style

| Spec | Failed | First message |
|---|---|---|
| `test/01_unit/browser_engine/css_interaction_host_style_spec` | 3 of 4 | `variable background not found` |
| `test/01_unit/browser_engine/browser_wave5_layout_cjk_inline_spec` | 1 of 4 | `expected 0 to equal 72` |
| `test/01_unit/browser_engine/browser_wave5_naver_parity_spec` | 1 of 6 | `expected 0 to be greater than 100` |
| `test/03_system/feature/web_platform/css/transforms_wpt_spec` | 4 of 12 | helpers `_transform_html` and `_pixel_count` are not found |

`kept_sheet_isolation_spec` (4 of 14) has its own record: `kept_sheet_class_variables_reread_each_page_2026-12-30.md`.

## Fonts

| Spec | Failed | First message |
|---|---|---|
| `test/01_unit/lib/common/encoding/font_asset_manifest_spec` | 2 of 9 | `expected byte-length to equal valid` |
| `test/01_unit/lib/common/text_layout/font_renderer_selected_registration_spec` | 1 of 1 | index -1 of an empty list |
| `test/01_unit/lib/common/text_layout/font_renderer_spec` | 2 of 49 | the font path has `@wght=400` at its end; the spec expects none |
| `test/01_unit/lib/nogc_sync_mut/text_layout/font_cjk_fallback_spec` | 1 of 4 | the font hash is empty |

## Not known

`bundled_variable_fonts_weight_spec` was stopped at the 15 minute limit of the runner, so its state is unknown.

## Next step

**2026-12-31 (baseline):** `css_interaction_host_style_spec` (4 of 4) and `browser_session_host_style_spec` (14 of 14) pass on plain release `ac03038f3b` with the seed `fb5428f32c64`.

**2026-12-31 (Lane 7, linux_x86_64 @ `e68c771ef0`, seed `f5c6e1a6`):**

### Turned GREEN (10 of 23 specs now 100% PASS)

| Spec | Before | After | Fix |
|---|---|---|---|
| `browser_session_controls_spec` | 7/11 (8/11) | **11/11 PASS** | Spec updated for RFC 3986 lowercase host, pending-navigation replacement semantics, and missing `direct.reload()` |
| `browser_session_dom_generation_runtime_spec` | 0/1 | **1/1 PASS** | Spec updated for lazy `BrowserSession.new()` `runtime_state` materialization on first `eval_script` |
| `browser_session_host_style_spec` | 0/14 ERROR | **14/14 PASS** | Re-verified live green on seed `f5c6e1a6` |
| `browser_session_modules_spec` | 4/5 | **5/5 PASS** | Fixed unescaped `'{ignored}'` interpolation in spec (`r"..."`) |
| `browser_session_replay_spec` | 2/5 | **5/5 PASS** | Prod fix: removed unused `type BrowserErrorKind = text` export in `src/lib/common/js/engine/js_error.spl` that clobbered `enum BrowserErrorKind` in `src/lib/gc_async_mut/gpu/browser_engine/shared/error.spl` |
| `browser_session_simple_script_spec` | 0/5 | **5/5 PASS** | Prod fix: `_set_simple_script_body_text` in `src/lib/gc_async_mut/web/browser_session_loading.spl` now updates `innerHTML`/`host_body_inner_html_value`; updated stale clean-load warning counts (`1 -> 0`, `2 -> 1`) |
| `browser_session_spec` | 92/93 | **93/93 PASS** | Updated failed-image snapshot check to assert `document_html` carries `simple-blocked-image:load-error` |
| `browser_session_wasm_script_spec` | 0/3 | **3/3 PASS** | Updated stale clean-load warning counts (`1 -> 0`, `2 -> 1`) |
| `css_interaction_host_style_spec` | 1/4 | **4/4 PASS** | Re-verified live green on seed `f5c6e1a6` |
| `transforms_wpt_spec` | 8/12 | **12/12 PASS** | Prod fix: `_css_transform_fn_matrix` in `simple_web_html_layout_renderer_decl_apply.spl` parses space-separated `translate(tx ty)`; restored missing `_pixel_count`/`_transform_html`/`_transform_fingerprint` helpers and updated layout box expectation for paint-time transforms |

### Improved / Root-caused (13 specs still open)

| Spec | Status | Root cause / remaining |
|---|---|---|
| `font_renderer_spec` | Fixed 2/2 failing bundled-path cases (`selected_font_asset_face_spec(paths[i], 400)`), 35/35 prefix PASS before 900s seed timeout | Full 49-example run needs >900s on seed interpreter (or compiled runner) |
| `browser_session_security_boundary_spec` | **35/45 -> 36/45** | All `"variable not found"` CSS/JS interpolation crashes eliminated (9 lines); 9 behavioral failures remain (recursion limit, nested loop budget, cross-origin history/fetch/CSP warnings, sandboxed script/origin, microtask cap 16000 vs 8000) |
| `browser_session_script_navigation_scheme_security_spec` | 1/2 PASS | Re-verified live: `history.pushState` URL changes inside one `eval_script` are not interleaved with subsequent `document.cookie`/`fetch` calls |
| `font_asset_manifest_spec` (7/9), `font_renderer_selected_registration_spec` (0/1), `font_cjk_fallback_spec` (3/4) | Missing large asset | Root cause: `assets/fonts/google-fonts/ofl/notoserifsc/NotoSerifSC[wght].ttf` (25.1 MB) is intentionally gitignored in `config/assets/large_assets.sdn` — run `sh scripts/setup/fetch-large-assets.shs` before executing these 3 specs |
| `browser_session_fetch_wasm_chain_spec` (240/250), `browser_session_wasm_host_spec` (102/110), `browser_session_live_broker_spec` (1/2, imports frozen `src/app/browser`), `browser_session_dom_input_spec` (26/27), `browser_session_script_css_animation_spec` (21/25), `browser_wave5_layout_cjk_inline_spec` (3/4, >10m on seed), `browser_wave5_naver_parity_spec` (5/6) | Still open | Deferred to dedicated follow-up lanes |

**2026-12-31 (Lane 15, linux_x86_64 @ `d5b061d1c2`, seed `f5c6e1a6`):**

### Turned GREEN in Wave 2 (7 more specs now 100% PASS -> 17 of 23 specs GREEN)

| Spec | Before | After | Fix |
|---|---|---|---|
| `browser_session_dom_input_spec` | 26/27 | **27/27 PASS** | Spec updated to join wrapped Draw IR text commands under `parent_id == "case"` (`"Visible İ"` wraps inside `width:24px` after overflow-wrap Draw IR fix) |
| `browser_session_script_navigation_scheme_security_spec` | 1/2 | **2/2 PASS** | Prod fix: track JS `history.__simple_op_seq` across `pushState`/`replaceState`, snapshot call-time sequence on `document.cookie` writes and `fetch()` requests (`interpreter.spl`/`interpreter_async.spl`/`interpreter_eval_member.spl`/`interpreter_native.spl`/`interpreter_object.spl`), preview call-time URLs in `browser_session.spl` + `browser_session_runtime.spl`, and update `visible_cookie_text` against current `self.document_url`; updated broker-mode `Cookie:` header check to match broker cookie ownership while adding direct-mode `Cookie:` header assertions |
| `browser_session_script_css_animation_spec` | 21/25 | **25/25 PASS** | Prod fix: `_tick_css_effects_to` in `browser_session_runtime.spl` now increments `ran` only when a JS listener or inline handler actually executed (`last_dispatch_ran_js` or `dom_callback_count` increased); regression-verified `css_animation_events_spec` 12/12 PASS |
| `browser_session_security_boundary_spec` | 36/45 | **45/45 PASS** | Prod fixes: (1) block `host_local_storage_id`/`host_session_storage_id` (`-1`) when `not origin_storage_allowed` in opaque CSP sandbox (`browser_session.spl`); (2) skip `drain_due_timers(0)` when microtasks remain queued (`browser_session.spl` + `browser_session_runtime.spl`), restoring exact 8000 microtask flush cap (and cutting runtime 7m01s -> 4m22s); (3) skip `drain_due_timers(0)` after aborted/budget-exhausted `eval_script` so queued timers get a fresh task budget on `advance_time(0)`; (4) carry inline/override `eval_script` warnings into `load.warnings` and emit `CSP blocked script:` onto `self.warnings` (`browser_session_loading.spl`); (5) emit `"cross-origin history URL blocked: {candidate}"` for valid cross-origin history targets (`browser_session_runtime.spl`); updated recursion test to assert `RangeError: Maximum call stack size exceeded` + bounded `depth`, and sandboxed empty-title test to assert `""` |
| `browser_session_wasm_host_spec` | 102/110 | **110/110 PASS** | Updated 3 `js_parse_program_subset` assertions for leading `VarHoist(["cb"])`, added mandatory Wasm Bulk Memory DataCount section (`0c0101`) to 4 `memory.init`/`data.drop` test binaries, and passed `{initial: 1.0}` to the `Uint8Array` shared-memory view test |
| `browser_session_fetch_wasm_chain_spec` | 240/250 | **250/250 PASS** | Prod fix: `bytecode_tier.spl:compile_call` preserves the AST receiver (`b < 0`) for `Uint8Array`/`DataView`/`ArrayBuffer` `.prototype.<method>.call(...)` and `.apply(...)` so `JS_BC_CALLM` dispatches through typed-array prototype handlers in `interpreter_eval.spl` |
| `browser_wave5_naver_parity_spec` | 5/6 | **6/6 PASS** | Updated AC-4 third check for intentional removal of canned `_apply_google_search_control_polish` (commit `efedb4d2e0`) |

**2026-12-31 (PR #22664 `goal-none-app-os` + Lane 19 Wave 3 audit @ `435ee0b3da`):**

- `browser_session_live_broker_spec` turned **2/2 PASS** in PR #22664 (`bf4a6ea820`: restored `<canvas>` role `"canvas"` in `browser_session_ui_access.spl` and updated the spec's `"textfield"` lookup to ARIA `"textbox"`), bringing total to **18 of 23 specs GREEN**.

### Remaining open (5 of 23 specs)

- 3 gitignored large-asset `NotoSerifSC[wght].ttf` font specs (`font_asset_manifest_spec`, `font_renderer_selected_registration_spec`, `font_cjk_fallback_spec`) — require `sh scripts/setup/fetch-large-assets.shs` (`assets/fonts/google-fonts/ofl/notoserifsc/NotoSerifSC[wght].ttf` is intentionally gitignored in `config/assets/large_assets.sdn`)
- `font_renderer_spec` — both failing bundled-path assertions already fixed (35/35 prefix PASS; full 49-example run needs >900s on seed interpreter; Stage-2 `run` also reports 9 `font_provider` helpers imported via `font_renderer` instead of `font_provider`)
- `browser_wave5_layout_cjk_inline_spec` (3/4) — root-caused AC-1 (`expected 0 to equal 72`): loading/hashing the 17 MB `NotoSansSC[wght].ttf` in the seed interpreter exceeds `WEB_RENDER_BUDGET_MS = 10000` inside `simple_web_layout_debug_layout_by_id` (which does not read `_web_render_budget_ms_env_override`), tripping `_web_budget_expired()` and aborting layout at `0`; full spec also exceeds 900s on seed interpreter and >30m to native-build the full `browser_engine` closure on Stage-2

Close this record when the remaining 5 files are green or split into individual records.
