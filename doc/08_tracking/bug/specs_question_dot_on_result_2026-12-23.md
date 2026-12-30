# Specs use `f()?.g` on a function that returns a `Result`

**Status:** CLOSED (P3) — 2026-12-26 sq-O4-apps-crypto-wm-lib: replaced all 18 `f()?.g` sites across all 8 files in commit `3ab15e0d510c0a805b1bd6d321eb34cb1c37accc`.
**Date:** 2026-12-23

`?.` is safe navigation: on an `Err` the whole expression is an empty value and the error is dropped. In product code this
is `question_dot_drops_result_err_2026-12-23`. In a spec the comparison with a value then fails without the error text; a
comparison that accepts an empty value would pass.

A text search in `test/` and `examples/`, with the return type of each callee read (nothing was run):

| file | lines | callee |
|---|---|---|
| `test/01_unit/app/spipe_knowledge_provider/provider_request_control_spec.spl` | 87, 89, 93, 115 | `cancel` |
| `test/01_unit/app/ui/ui_access_store_spec.spl` | 119 | `list_events` |
| `test/01_unit/compiler/mir/loop_view_builder_capture_v1_spec.spl` | 21, 24 | `reserve_text`, `begin` |
| `test/01_unit/os/hosted/hosted_browser_renderer_policy_spec.spl` | 500, 516 | `load_bookmarks` |
| `test/02_integration/lib/database/pure_sql_query_debug_v1_spec.spl` | 93 | `query` |
| `test/02_integration/os/hosted/browser_profile_store_spec.spl` | 334, 417, 418, 433, 469, 470 | `load_bookmarks`, `load_hsts` |
| `test/diagnostic/package_registry_dependency_probe.spl` | 74 | `decode_package_release_artifacts` |
| `test/helpers/smux_binding_authority_fixture_v3.spl` | 60 | `file_read_regular_no_follow_bounded` |

The places inside `expect` compare with a definite value, so an `Err` is red today, without its text. The places in
`loop_view_builder_capture_v1_spec`, the probe and the helper go on with the empty value. Not in the list: callees that
return an optional value (`active_buffer`, `lookup`, `get_selected_window_id`, the debug sessions), and specs that test
the operator itself.

## Next

Bind first: `val rows = store.list_events("", 10).unwrap()` and then `rows.len()`. When the type checker refuses `?.` on a
`Result` (the "Next" of the product row), these places have to be changed first.
