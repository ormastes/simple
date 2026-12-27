# A5 typed metadata transport status

Source candidate date: 2026-10-21. Updated 2026-12-27 (Lane P0-A).

The hand-written HIR codec support (`src/compiler/20.hir/hir_codec_support.spl`)
now implements a bounded canonical tag-`0` wire format for
`RepresentationDeclarationV1` (including `SymbolComponents`, `declaration_id`,
`local_symbol_id`, `declaration_span`, `attribute_span`, `owned_intervals`,
`source_digest`, optional `RepresentationManifestV1`, `metadata_errors`,
`region_capabilities`, and `requires_manifest`), and HIR codec versions advance
to `spl-hircodec-v32-representation-declarations-...` /
`spl-hircodec-canonical-v22-representation-declarations-...`.
`RepresentationAdmissionV1` remains invocation/policy-specific and is never
serialized as raw authority; callers re-bind decoded declarations with the
current invocation context via `representation_bind_hir_v1`.

Each `Span.file` is encoded via `w.put_text(span.file)` on its own line so
`hir_cache_snapshot_root_rebind_v1` rebases `declaration_span.file`,
`attribute_span.file`, and `owned_intervals[i].file` on snapshot-root moves.
The generated HIR codec (`src/compiler/20.hir/generated/hir_codec.spl`) and its
`codec_opaque_types()` contract are unchanged; flat-AST pool snapshots
(`flat_pools_dump_all()`) continue to refuse source-authored representation
metadata.

Remaining follow-up work: flat-AST pool transport (if desired), archive
ownership transport, and paired baseline/candidate wall-time and peak-RSS
qualification on annotated vs ordinary sources.
