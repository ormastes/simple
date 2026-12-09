# WP-21: mesh owner has no undoable vertex edit and no mesh file format (2026-12-09)

**Status:** open
**Owner module:** `src/lib/nogc_async_mut/engine/component/mesh.spl`
(`std.nogc_sync_mut` / `std.gc_async_mut` `engine/component/mesh.spl` are re-export facades)
**Spec (red, `@tag:in-development`):** `test/01_unit/lib/engine/geometry_authoring_gaps_spec.spl`

## Defect

1. No authoring edit on `MeshData`. There is no vertex translate / face
   extrude, and no undo record. `src/lib/common/command/history.spl`
   (`CommandHistory`, used by the scene editor `src/lib/nogc_async_mut/editor/app.spl:29`)
   stores only text labels (`push_command(label: text)`, `undo() -> text`), so
   it cannot restore vertex data.
   Spec: `geometry_authoring_gaps_spec.spl:47` — `function capture_vertex_edit not found`.
2. No mesh export/import. A repo-wide search for OBJ (`v`/`f`/`o` records),
   STL, PLY or glTF writers/readers over `MeshData` finds none.
   Spec: `geometry_authoring_gaps_spec.spl:62` — `function translate_vertices not found`
   (fails before reaching `mesh_to_obj` / `mesh_from_obj`).

## Unblock condition

Add to the mesh owner (no second implementation):

- `capture_vertex_edit(mesh, ids) -> VertexEdit` (snapshot of the touched positions),
  `translate_vertices(mesh, ids, delta) -> MeshData` (non-mutating, recomputes AABB),
  `undo_vertex_edit(mesh, edit) -> MeshData` (restores the snapshot bit-for-bit;
  `position - delta` is not exact and must not be used).
- `mesh_to_obj(mesh, object_name) -> text` emitting round-trip (shortest exact)
  f64 decimals and 1-based `f` records, and `mesh_from_obj(text)` returning the
  object name (UTF-8 preserved, no byte/code-point index mixing) and a `MeshData`.
  Saves must go through `file_atomic_write*`.

Then remove `# @tag:in-development` from the spec; it must pass unchanged.
