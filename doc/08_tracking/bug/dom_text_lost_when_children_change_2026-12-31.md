# The text of an element is lost when a script changes its children

Status: closed (2026-12-31; all three cases repaired and verified)
Found: 2026-12-31, while `insertAdjacentHTML` was added.

An element that comes from the page has only its child elements in `childNodes`. Its own text is
missing there. `appendChild`, `insertBefore`, `removeChild` and the methods built on them write the
new content of the element from `childNodes`, so the text disappeared from the document:

    <h1>Title</h1>   h1.appendChild(document.createElement('i'))   gave   <h1><i></i></h1>

## Repaired

1. Before a child mutation, `__simple_own_nodes` in `src/lib/gc_async_mut/web/browser_session.spl`
   reconciles direct `innerHTML`, `textContent`, and `innerText` writes against per-element
   snapshots (`__simple_last_ih`, `__simple_last_tc`, `__simple_last_it`) and rebuilds `childNodes`
   / `children` cleanly, detaching replaced children and syncing newly parsed ones.
2. `_bind_dom_node_rec` binds `#text` child nodes directly using shared `__simple_text_proto`
   (6 own properties per text node) and populates `childNodes`, `firstChild`, `lastChild`,
   `previousSibling`, and `nextSibling` on initial bind without waiting for a mutation.
3. `__simple_link_tree` refreshes text nodes into `childNodes` across script boundaries while
   preserving element object identity.

Specs:
- Reproducer: `test/01_unit/lib/common/web/dom_child_change_keeps_text_repro_spec.spl` (4/4 PASS)
- Prevention: `test/01_unit/lib/common/web/dom_child_change_keeps_text_prevention_spec.spl` (12/12 PASS)

Note: general showcase page-load latency remains tracked separately under
`browser_session_open_html_showcase_slow_2026-12-23`.
