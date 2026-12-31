# The text of an element is lost when a script changes its children

Status: open (the main case is repaired, two related ones are left)
Found: 2026-12-31, while `insertAdjacentHTML` was added.

An element that comes from the page has only its child elements in `childNodes`. Its own text is
missing there. `appendChild`, `insertBefore`, `removeChild` and the methods built on them write the
new content of the element from `childNodes`, so the text disappeared from the document:

    <h1>Title</h1>   h1.appendChild(document.createElement('i'))   gave   <h1><i></i></h1>

## Repaired

Before the first change, `__simple_own_nodes` in `src/lib/gc_async_mut/web/browser_session.spl`
builds the missing text nodes from the markup of the element. Child elements keep their identity.
It costs one step for each direct child. Specs:
`test/01_unit/lib/common/web/dom_child_change_keeps_text_{repro,prevention}_spec.spl`.

## Left

1. Reading: `childNodes.length`, `firstChild`, `lastChild`, `nextSibling` of an element that no script
   has changed still skip its text. `insertBefore(x, h1.firstChild)` therefore appends when the
   element holds text only, because `firstChild` is null.
2. `el.innerHTML = 'x<b>y</b>'` (or `el.textContent = 'x'` on an element that has children) and then
   `el.appendChild(...)` in the same script: `children` still holds the old elements at that point.
   With `innerHTML` the new content is lost, with `textContent` the old text comes back.

Both need text nodes that are bound when the document is bound, in `_bind_dom_node_rec`,
`_adopt_js_element_node` and `__simple_link_tree`. That adds objects for each text of a page, so the
time to open a large page has to be measured with it
(`browser_session_open_html_showcase_slow_2026-12-23`).
