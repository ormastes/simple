# Controls of the HTML renderer were not reachable with the keyboard

- Status: changed, verification pending
- Severity: high (accessibility; a user without a mouse could not use them)
- Component: `src/app/ui.render/html_widgets.spl`, `src/app/ui.electron/preload.js`
- Found: 2026-12-22, by the theme gallery comparison, in all four themes

## Fault

Only native elements (`button`, `input`, `textarea`, `select`) and the tabs could
get the focus. Checkbox, switch, radio, segmented control, selection pill,
utility rail, list, tree, table headers, menu bar, context menu and the results
of the command palette were `div`, `span` or `li` with a `data-action` and no
role, state or `tabindex`. A disabled checkbox, switch or radio looked disabled
and still acted on a click.

The gallery page of the comparison had added `tabindex` itself, which hid it.

## Repro

`node test/01_unit/app/ui.electron/electron_page_keyboard_test.js` with the
renderer mirror and the preload script of `b090eeee87aa7`: every test fails.

## Change

- The renderer writes role, state and `tabindex` (`html_control_attrs`,
  `html_item_attrs`). A group has one Tab stop, the chosen item or else the first
  enabled one. Disabled controls get `aria-disabled` and no action.
- `handleControlKey` in `preload.js` has the keys of the WAI-ARIA patterns. An
  operation ends in `click()`, so the program gets the action of a mouse click.
- The program hears `blur` when the focus is on something that is no focusable
  widget of its own. Before, its last widget kept its focus ring and got the keys.
- Actions that changed nothing in the program: `select_<id>` of a single radio
  button, `sort_col_N` when the table had no focus, and the gallery's switch
  (`toggle_notify` for the id `notify_switch`).

## Prevention

- `electron_page_keyboard_test.js`: each element with an action or an interactive
  role is focusable or in a group with one Tab stop, and Tab reaches each.
- `electron_app_run_test.js`: the same controls in the real program, keyboard
  only, and a click on every control whose action the program handles.

## Open

- Web, Tauri and VS Code hosts:
  `ui_hosts_without_keyboard_operation_2026_12_22.md`.
- The text of a search bar, a table filter and a command palette does not reach
  the program: their `input` has no id, and the preload script sends only
  fields with one.
- With more than one table on a page, `sort_col_N` still does not say which.
- The renderer has no slider.
- The information of a tooltip shows on hover only.
