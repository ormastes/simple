# Native: reading an array field off a struct copies the array and never frees it

- Id: native_struct_array_field_read_leaks_copy_2026-11-24
- Status: open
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
