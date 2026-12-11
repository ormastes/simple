# UI access session snapshot has no root, so the compact tree renders nothing

- **Found:** 2026-12-11, while adding the WP-05 surface adapter
  (`src/lib/common/ui/access_surface_adapter.spl`).
- **Status:** fixed 2026-12-11 (see "Fix" below).
- **Severity:** medium — every consumer that walks a session snapshot as a tree
  gets an empty view.

## Defect

`ui_access_session_describe` (`src/lib/common/ui/access_session.spl:185`) builds
the snapshot surface with `root_canonical_id: ""`, and every node it emits has
`child_ids: []`. The snapshot is a flat node list with no root.
`ui_access_render_compact_tree` starts from the surface root, so for any
session snapshot it returns zero lines.

## Workaround (no longer needed)

Before this fix the WP-05 TUI adapter (`access_surface_adapter.spl`, PR #16014)
rendered the snapshot's flat actionable list directly instead of calling
`ui_access_render_compact_tree`. It still does; that is now a presentation
choice, not a workaround — the compact tree renders session snapshots.

## Fix

`ui_access_session_describe` now emits a synthetic root as `nodes[0]`:
canonical id `ui_access_canonical_id(session_id, "root")` (the `<surface>#root`
convention the browser, TRACE32 and win-text producers already use), kind
`document`, `text_value` = the session's `document_id`, no actions, and
`child_ids` listing every session node in order. The surface's
`root_canonical_id` names it. Session nodes are unchanged apart from moving
one index down.

The root is not a session node. `ui_access_session_execute` refuses any
command whose target resolves to the root's canonical id (`root` or
`<session>#root`) with the new typed error
`UiAccessSessionErrorKind.ReservedNode`, so a session node can never collide
with it and the root cannot be created, written or recycled.

Sessions stay flat below the root: nested session nodes do not exist, so
there is nothing deeper to link.

## Follow-up for the WP-05 adapter

The TUI adapter's flat actionable list still works unchanged (it selects
nodes with a non-empty `action_names`, which excludes the root). It can now
call `ui_access_render_compact_tree` instead; that switch is not part of this
fix.

## Specs

- `test/01_unit/lib/common/ui/access_session_root_spec.spl` — reproducing
  (two-node session renders root + both nodes through
  `ui_access_render_compact_tree`), generalization (0..4 nodes, both views:
  non-empty root id that resolves, every node reachable from it) and the
  root-refuses-commands case.
- `test/01_unit/lib/common/ui/access_session_spec.spl` — seven index
  expectations moved from `nodes[0]` to `nodes[1]` (they asserted the old flat
  shape).
