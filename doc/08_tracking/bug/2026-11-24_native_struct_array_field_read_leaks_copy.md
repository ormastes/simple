# Native: reading an array field off a struct copies the array and never frees it

- Id: native_struct_array_field_read_leaks_copy_2026-11-24
- Status: open on the native lane (`native-build`); fixed on the seed JIT lane 2026-12-01 (S2, see the last section)
- Found: 2026-11-24, duplicate-check RSS work (work/dupchk-mem)
- Layer: native codegen / runtime (seed `native-build`, `SIMPLE_NATIVE_BUILD_RUST=1`)

## Repro

```simple
struct V:
    ids: [i64]

fn f_field(v: V, n: i64) -> i64:
    var acc = 0
    var i = 0
    while i < n:
        val a = v.ids          # 20-element array
        acc = acc + a[i % 20]
        i = i + 1
    acc
```

5,000,000 iterations: **1,094 MB peak RSS, 3.8 s**. The same loop indexing a
`[f64]` parameter directly: **5 MB, 0.5 s**. About 220 bytes leak per field
read, so the array is copied on every read and the copy is never released.

## Impact

Duplicate-check cosine scoring read `vector.ids`, `vector.weights`, and so on
per scored pair through a `FeatureVec`. Over 900k pairs this added more than
2 GB of native peak RSS. The workaround in `similarity.spl`
(`interned_cosine_matches`) keeps the corpus in flat arrays that are indexed
only from locals.

## Expected

A field read should borrow the array or share it through a refcount. If it
does copy, the copy must be freed when the local goes out of scope.

## 2026-12-01: also the seed JIT (`bin/simple run`), and it hits fonts

Same defect on the default JIT lane (seed `8bbad247f3b46666`, cranelift JIT),
with the field read bound to a local of a struct PARAMETER and then passed as
a call argument:

```simple
class Holder:
    bytes: [u8]
fn rd(b: [u8], i: i64) -> i64: b[i] as i64
fn via_local(h: Holder) -> i64:
    val b = h.bytes      # rt_array_copy; the copy escapes into rd(), never freed
    rd(b, 5)
fn via_field(h: Holder) -> i64:
    rd(h.bytes, 5)       # no copy
```

2 MB array, 24 calls: `via_local` +1,368 KB/call under the JIT, 3 KB/call
interpreted; `via_field` 3 KB/call on both. Mechanism: `lowering_stmt.rs`
emits `rt_array_copy` for a PLACE-bound array `Let` (value semantics), and the
S1 block-end release (`array_move.rs`) disqualifies any local used as a call
argument, so the copy is never freed (design
`doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md`, stage S2).

Impact: the font table parsers did `val blob = font.blob`, so every font load
retained the whole face (1.7 MB NotoSansMono) once per parser:
`parse_fvar_axes` +1,468 KB/call, `validate_default_glyf_font` +1,318,
`load_selected_font_file` +4,247. That was most of the ~26 MB/frame growth of
one-shot CPU GUI frames
(`gui_content_software_window_rss_growth_26mb_per_frame_2026-11-30.md`).
Library workaround (pass `font.blob` as an argument) in `sfnt.spl`
`parse_fvar_axes` and `sfnt_cmap.spl` `parse_cmap_format4/12`, pinned by
`test/05_perf/text/sfnt_parse_rss_spec.spl` (red 1.4 MB/call -> green, JIT).
The same shape remains in about 20 other library sites
(`skia/feature/glyph/ot_parser_*.spl`, `scv/parser_*.spl`, zstd, jit_runner);
the real fix is S2 in the seed, not more call-site rewrites.

## 2026-12-01: seed JIT fixed (S2); native lane still open

Branch `work/seed-jit-s2-20261201`. The copy is still made (value semantics
are unchanged) and is now released, on the JIT lane only:

- A local passed as a call argument stays releasable when every co-compiled
  definition of the callee only borrows that parameter (scalar index read or
  store, `len`, or passing it on to another borrowing parameter). The callee
  summary is `BorrowSummary` in
  `src/compiler_rust/compiler/src/mir/lower/array_move.rs`.
- `return`, `break` and `continue` after the declaration release the local on
  that edge.

Measured on aarch64 Linux, base seed sha256 `b3286811f4c32916` against the
fixed build `eeef8af92b54ff69`, both `--features vulkan,cuda`:

| probe | base | fixed |
|---|---|---|
| repro above, 2 MB array, 24 calls, `via_local` | +1,573 KB/call | 0 KB/call (noise) |
| `sfnt_parse_rss_spec`, parsers folded back to `val blob = font.blob` | 3,856 KB/call | 0 to 11 KB/call |

The library workaround is removed: `parse_fvar_axes` and
`parse_cmap_format4/12` bind `val blob = font.blob` again. A seed built before
this fix leaks on that source, so the seed must be redeployed with it.

Not covered, by design of the proof (each still leaks its copy): a callee
that is a method, generic, extern or reached through a function value; a
callee that stores, returns or captures the parameter; float, `u64`, text and
nested-array elements; a struct that dies while holding the array (design
stage S5). The native lane (`SIMPLE_NATIVE_BUILD_RUST=1`) has no release at
all, so the original repro at the top of this file is unchanged there.

Specs: `test/01_unit/compiler_core/interpreter/jit_block_array_release_s2_spec.spl`
(22 examples: 12 failed on the base seed, 22 pass), Rust pins in
`mir/lower/tests/array_release_tests.rs`.

## SimpleOS x86_64 freestanding occurrence (2026-12-21)

Same trap on the bare-metal lane, where it costs boot heap rather than RSS:
`val blob = font.blob` in `parse_fvar_axes` (`src/lib/common/encoding/sfnt.spl`)
lowered to `rt_array_copy` of the whole font file — 24 copies of 277K-981K
bytes per desktop boot (8 variable fonts x 3 calls), measured with a
return-address probe in `rt_array_copy`. Passing `font.blob` directly as a call
argument does not copy, so the fix there reads through the field. The same
shape still copies the 1M-pixel glyph atlas in
`Engine2D._draw_font_batch_staged` (`atlas = ...atlas_live.pixels`) and once in
`FontRenderer._stage_text_active`. Each site is a perf trap until binding a
read-only place no longer copies.

## 2026-12-21 — FontRenderBatch carries the FontAtlasPixels holder

`FontRenderBatch.atlas_pixels: [u32]` is replaced by `atlas: FontAtlasPixels`
(the holder class moved from `font_renderer.spl` to `font_types.spl`;
`write_glyph_rows` now takes its gray table, row stride and probe flag as
arguments). Every `FontRenderBatch(...)` literal in `FontRenderer` passes
`self.atlas_live` and `Engine2D._draw_font_batch_staged` /
`FontRenderer.staged_batch()` pass the holder instead of reading
`atlas_live.pixels`, removing the 12 per-boot atlas copies (~100 MB) seen in the
SimpleOS x86_64 desktop boot under native codegen. Count-only reads use
`batch.atlas.pixel_count()`. Consumers that index pixels read `batch.atlas.pixels`
at the point of use. The underlying codegen defect (a nested array field read
copies) is unchanged. Prevention spec:
`test/01_unit/lib/nogc_sync_mut/text_layout/font_render_batch_atlas_reference_spec.spl`.
Native SimpleOS boot re-measurement: not yet run.

- See also (2026-12-23): on rc.78 pure-Simple native code binding an inner array element copies and leaks the same way: bug `native_array_element_bind_copies_and_leaks_2026-12-23`.
