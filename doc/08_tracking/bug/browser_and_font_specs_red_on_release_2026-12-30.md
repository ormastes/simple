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

**2026-12-31:** `css_interaction_host_style_spec` (4 of 4) and `browser_session_host_style_spec` (14 of 14) pass on plain release `ac03038f3b` with the seed `fb5428f32c64`. A run of the other "not found" files with a seed that has #22499 is due.

Take the "variable not found" group first (`css_interaction_host_style`, `security_boundary`, probably `host_style`): one cause may explain several files. Close this record when each file is green or has its own record.
