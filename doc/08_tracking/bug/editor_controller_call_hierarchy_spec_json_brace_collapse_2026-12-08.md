# editor_controller_spec call-hierarchy scenarios fed malformed JSON by `}}` literal collapse (2026-12-08)

- **Status:** CLOSED (P2) — 2026-12-16: triple-quoted call-hierarchy fixtures in `editor_controller_spec.spl` + `editor_call_hierarchy_collapse_state_not_preserved_2026_12_12` fixed (#16500); `test/03_system/gui/editor_controller_spec.spl` 94/94 PASS and `test/01_unit/compiler/lexer_brace_json_concat_prevention_spec.spl` 4/4 PASS on deployed canonical seed `380c1296513`.
- **Class:** (c) seed lexer limitation, not an editor product defect
- **Area:** string-literal lexing (W-STR-BRACE-001), seed `src/compiler_rust/parser/src/lexer/`

## Failing scenarios (left RED on purpose)

`test/03_system/gui/editor_controller_spec.spl`, release/1.0.0 at `58c9fa324a6`, seed
`src/compiler_rust/target/bootstrap/simple run`:

| it | line | assertion | got |
|----|------|-----------|-----|
| hydrates async LSP call hierarchy roots into the result panel | 2808 | `rows[0].command_payload.contains("\"selectionRange\"")` | `false` (payload is `""`) |
| hydrates async LSP call hierarchy incoming and outgoing calls into result panels | 2837 | `rows[0].expanded == false` after the roots response | `true` |

## Cause

The fixtures are double-quoted literals ending `...\"character\":9}}}]`. In a
double-quoted literal `}}` is the escape for one `}`, so the item object loses
its closing brace and the JSON is unbalanced. Measured with a probe calling the
real `lsp_result_panel_from_response("call-hierarchy", ...)`: `rows=1`,
`payload=` (empty) — `_lsp_json_balanced_object_at`
(`src/lib/editor/view/lsp_result_panel.spl:576`) never reaches depth 0, so
`_lsp_call_hierarchy_rows_from_json` (`:386`) stores an empty `command_payload`.
A literal copy of the same parser fed `[{"name":"target","range":{"start":1}}]`
written as a literal showed the same single `}` close. The second scenario
uses the same root fixture shape (not separately bisected).

The product parser is correct on well-formed JSON; the defect is that the
language silently rewrites the fixture.

## Unblock condition

Either (a) the lexer fix for
`doc/08_tracking/bug/string_literal_nested_json_drops_closing_brace_silently_2026-11-12.md`
lands in the seed (`{...}}` keeps both closers, or W-STR-BRACE-001 becomes an
error), after which both scenarios should pass unchanged; or (b) an owner
decides the `}}` escape is final, in which case the fixtures are rewritten with
an explicit `close = "}"` concatenation per nesting level (the pattern
`lexer_brace_json_concat_prevention_spec.spl` pins). Not done here because the
assertions are correct and changing fixtures to dodge a lexer bug is the
footgun that bug record asks to remove.
