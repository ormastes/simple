# Web, Tauri and VS Code hosts: controls take the focus but not the keys

- Status: open
- Severity: high (accessibility)
- Component: `src/app/ui.web/html.spl`, `tools/tauri-shell`, `src/app/ui.vscode`
- Found: 2026-12-22, by reading the code; not run

These hosts use the HTML of `src/app/ui.render/html_widgets.spl`, which has roles,
states and `tabindex` now, but each has its own page script. The keys are in
`handleControlKey` of `src/app/ui.electron/preload.js` only.

1. Space, Enter and the arrow keys do nothing on a checkbox, switch, radio, tab,
   list item, tree item or menu item. The items of a group that are no Tab stop
   (`tabindex="-1"`) can be reached with the mouse only.
2. Focus loss on a render: each of the three replaces the whole page content,
   `document.getElementById('app').innerHTML = ...` (`html.spl` about line 197,
   `ui.vscode/backend.spl` line 107, `tools/tauri-shell/index.html` lines 199 and
   256). The focused control is a new element afterwards and the focus is on the
   page. `restoreFocus()` of the web page sets `data-focused` only, it does not call
   `focus()`. The keys alone do not help there; it needs the patching render of
   `bridge_envelopes.js`, or at least the focus put back.

3. The web page calls `preventDefault()` for Tab outside of a text field, so Tab
   does not move the browser's focus from the page or from a button at all; it
   goes to the program, which moves a focus mark of its own.

Suggested: one shared script for the keys and the patching render, loaded by all
hosts, instead of a copy in each.
