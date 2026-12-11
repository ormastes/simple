# UI access session snapshot has no root, so the compact tree renders nothing

- **Found:** 2026-12-11, while adding the WP-05 surface adapter
  (`src/lib/common/ui/access_surface_adapter.spl`).
- **Status:** open.
- **Severity:** medium — every consumer that walks a session snapshot as a tree
  gets an empty view.

## Defect

`ui_access_session_describe` (`src/lib/common/ui/access_session.spl:185`) builds
the snapshot surface with `root_canonical_id: ""`, and every node it emits has
`child_ids: []`. The snapshot is a flat node list with no root.
`ui_access_render_compact_tree` starts from the surface root, so for any
session snapshot it returns zero lines.

## Workaround in place

The WP-05 TUI adapter renders the snapshot's flat actionable list directly
instead of calling `ui_access_render_compact_tree`. This is a workaround, not a
fix: the semantic textual interface (plan goal 2) and any other tree consumer
still see an empty tree.

## Fix needed (design decision)

Decide what the root of a session view is — e.g. a synthetic per-view root node
whose children are the view's attached nodes, or the document node — then emit
that root's canonical id and real `child_ids` from `ui_access_session_describe`.

## Specs to add with the fix

- Reproducing: a two-node session snapshot renders both nodes through
  `ui_access_render_compact_tree`.
- Generalization: every snapshot from `ui_access_session_describe` has a
  non-empty `root_canonical_id` that resolves to a node, and every node is
  reachable from it.
