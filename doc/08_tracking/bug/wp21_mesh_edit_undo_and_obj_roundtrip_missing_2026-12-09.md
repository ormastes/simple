# WP-21: mesh owner has no undoable vertex edit and no mesh file format (2026-12-09)

**Status:** fixed (thin slice), follow-ups open below
**Owner module:** `src/lib/nogc_async_mut/engine/component/mesh.spl`
(`std.nogc_sync_mut` / `std.gc_async_mut` `engine/component/mesh.spl` are re-export facades)
**Fix modules:** `src/lib/nogc_async_mut/engine/mesh_authoring/mesh_edit.spl`,
`src/lib/nogc_async_mut/engine/mesh_authoring/mesh_obj.spl`
**Specs (green):** `test/01_unit/lib/engine/geometry_authoring_gaps_spec.spl` (reproducer,
`@tag:in-development` removed, oracles unchanged; only the import path and
`.unwrap()` for the Result API changed),
`test/01_unit/lib/engine/mesh_authoring/mesh_edit_obj_spec.spl` (generalization, 8 scenarios)

## Defect (as found)

1. No authoring edit on `MeshData`: no vertex translate / face edit and no undo
   record. `src/lib/common/command/history.spl` (`CommandHistory`, used by the
   scene editor `src/lib/nogc_async_mut/editor/app.spl:29`) stores only text labels.
   Was: `geometry_authoring_gaps_spec.spl:47` — `function capture_vertex_edit not found`.
2. No mesh export/import: no OBJ/STL/PLY/glTF reader or writer over `MeshData`.
   Was: `geometry_authoring_gaps_spec.spl:62` — `function translate_vertices not found`.

## Fix

- `mesh_edit.spl`: reversible commands move-vertex / delete-face / add-face
  (`mesh_edit_move_vertex`, `mesh_edit_delete_face`, `mesh_edit_add_face`,
  `mesh_edit_apply`, `mesh_edit_invert`). Undo/redo reuses `CommandHistory`
  (no second undo system): each command is encoded into its history label
  with exact before/after data (shortest round-trip decimals), and
  `MeshEditSession.undo/redo` decode and apply the inverse. Validation is
  fail closed: index range, repeated-vertex and zero-area faces, a stale
  "before" state, and a post-apply `mesh_validate` (no dangling index).
  Also `capture_vertex_edit` / `translate_vertices` / `undo_vertex_edit`
  (snapshot restore, never `position - delta`).
- `mesh_obj.spl`: `obj_parse` / `obj_format` over an `ObjDocument` that keeps
  n-gons (so canonical input round-trips byte-identically); `v`/`vt`/`vn`/`f`
  with `v`, `v/vt`, `v//vn`, `v/vt/vn` corners and negative (relative)
  indices; `o` name kept as UTF-8 text; malformed lines are errors with the
  1-based line number. `obj_document_to_mesh` fan-triangulates. Writer emits
  shortest round-trip decimals without a trailing `.0` and refuses non-finite
  values. `mesh_save_obj` writes through `file_atomic_write`.

## Still open

- **EditorApp is not wired.** `EditorApp.undo()` (`src/lib/nogc_async_mut/editor/app.spl:185`)
  calls `command_history.undo()` and pattern-matches the return as an Option
  (`if val Some(snapshot) = ...`), but `CommandHistory.undo()` returns `text`
  (`src/lib/common/command/history.spl:28`); `EditorApp.new_scene` calls
  `command_history.clear()`, which does not exist. The scene editor does not route
  `mesh.*` labels to `MeshEditSession`. Unblock: fix the `EditorApp`/`CommandHistory`
  API mismatch, then dispatch `mesh.*` labels to `mesh_edit_decode` + apply.
- **OBJ corner dedupe is O(faces x unique corners).** `obj_document_to_mesh` uses
  linear search in the non-aligned path because a probe of `Dict<text, i64>.get`
  under the seed interpreter returned a corrupted value
  (`Option::Some(4194248286977)` for a stored 3). Unblock: a working text-keyed
  map in the interpreter, then replace the scan.
- Not supported (rejected with a line-numbered error, never skipped): `l`, `p`,
  curves/surfaces, rational `v` weights, 3D `vt`, line continuations. `g`, `s`,
  `usemtl`, `mtllib` are accepted and dropped. Vertex colors are not written.
