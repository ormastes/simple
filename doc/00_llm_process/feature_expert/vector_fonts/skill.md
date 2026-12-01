# Vector Fonts Feature Expert

## Role

Own feature-specific process knowledge for the vector-font rendering
pipeline: sfnt/TrueType outline decode -> rasterization -> glyph caching ->
compositing into DrawIR/Engine2D pixel buffers, across both the hosted
(interpreter/JIT) and SimpleOS freestanding native-build lanes (cranelift,
`x86_64-unknown-none`, `--entry-closure --mode dynload`). The freestanding
lane has repeatedly exposed silent-miscompile landmine classes that do NOT
reproduce hosted — this entry keeps the avoidance recipes in one place
instead of rediscovering them per glyph bug.

## Pipeline Links

- [verify skill](../../../../.claude/skills/verify/SKILL.md)
- [impl skill](../../../../.claude/skills/impl.md)

## Feature Links

- Outline decode: [src/lib/common/encoding/sfnt_glyf.spl](../../../../src/lib/common/encoding/sfnt_glyf.spl)
  (`sfnt_rasterize_codepoint_parts`, `sfnt_rasterize_glyph_index_parts`,
  `sfnt_blob_glyph_exists` — flat cross-module tuple-returning API).
- Rasterizer: [src/lib/nogc_sync_mut/sffi/spl_fonts.spl](../../../../src/lib/nogc_sync_mut/sffi/spl_fonts.spl)
  (`FontRasterizer._rasterize_selected_outline`, `.rasterize_glyph_index`) —
  consumes the sfnt tuple API, caches by `font_cache_identity`. Note: 3
  near-duplicate copies exist across sync tiers (`nogc_sync_mut/sffi`,
  `nogc_sync_mut/ffi`, `nogc_async_mut/sffi`) — the SimpleOS desktop kernel
  path is `nogc_sync_mut/sffi/spl_fonts.spl`.
- Config/policy: [src/lib/nogc_sync_mut/text_layout/font_types.spl](../../../../src/lib/nogc_sync_mut/text_layout/font_types.spl)
  (`FontExecutionPolicy`, `font_render_config_valid`, `font_execution_plan`,
  `draw_text_configured`).
- Renderer: [src/lib/nogc_sync_mut/text_layout/font_renderer.spl](../../../../src/lib/nogc_sync_mut/text_layout/font_renderer.spl)
  — convergence stage between the rasterizer and Engine2D/DrawIR below.
- Engine2D/DrawIR convergence: bitmap fallback path
  [src/lib/gc_async_mut/gpu/engine2d/glyph.spl](../../../../src/lib/gc_async_mut/gpu/engine2d/glyph.spl)
  (`render_text_to_buffer`, file-local `_e2d_char_from_code`); execution-
  target selection
  [src/lib/gc_async_mut/gpu/engine2d/engine.spl](../../../../src/lib/gc_async_mut/gpu/engine2d/engine.spl)
  (`engine2d_default_font_config_for`).
- Baremetal chrome consumer: `_px_draw_text` in
  [src/lib/common/ui/window_scene_draw_ir.spl](../../../../src/lib/common/ui/window_scene_draw_ir.spl)
  — the pixel-buffer text blitter every SimpleOS WM chrome route funnels
  through.
- Related: [backend](../../layer_expert/backend/skill.md) layer expert
  (codegen root causes) and [wm_gui_window_drawing](../wm_gui_window_drawing/skill.md)
  feature expert (Aqua theme + chrome consumer of this pipeline).

## Native-Lane Landmine Classes (2026-07-19 rasterizer campaign)

Eight boring-construct recipes, backed by 6 filed bug docs (recipes 2-4
share one doc), all specific to `--target x86_64-unknown-none
--entry-closure --mode dynload` (cranelift); none reproduce under the
hosted interpreter/JIT. Prefer the boring form over a clever one in any
code that must run on this lane:

1. **Tuple spill clobbered across an intervening call** —
   [native_tuple_spill_clobber_across_call_2026-07-19.md](../../../../doc/08_tracking/bug/native_tuple_spill_clobber_across_call_2026-07-19.md).
   A stack-spilled tuple's element read, taken after a call happens in
   between, can silently return bytes from the callee's own tuple
   construction (wild pointer — e.g. reading a cache-identity string as a
   metrics array). Recipe: snapshot every `parts.N` into a local
   immediately after producing the tuple, before ANY further call — see
   `_rasterize_selected_outline` / `rasterize_glyph_index`.
2. **`char_code_at` returns a tag-shifted value** —
   [native_char_code_at_tag_shift_2026-07-19.md](../../../../doc/08_tracking/bug/native_char_code_at_tag_shift_2026-07-19.md).
   The same boxed value reads as `v`, `v>>3`, or `v&7` depending on read
   site — a cancel-and-"work"-by-coincidence trap; don't compensate at
   call sites. Recipe: call `.bytes()` once and index the byte array
   instead of calling `char_code_at` per character — see the
   `text_bytes = text_value.bytes()` pattern in `_px_draw_text` and in
   `render_text_to_buffer` (glyph.spl).
3. **Byte-to-char mapping needs its own file-local copy** — same doc as
   above. Don't call a shared/cross-module `char_from_code`-style helper;
   keep a small file-local byte-to-text mapper next to each consumer —
   see `_e2d_char_from_code`, a private `fn` in the same file as
   `render_text_to_buffer` (glyph.spl), not an imported utility.
4. **`u8` compares/bit-tests are unreliable — hoist to `i64`** — suspected
   `u8 !=` miscompile, tracked inside the char_code_at doc above. Recipe:
   widen to `i64` before comparing/bit-testing a byte, rather than
   testing the `u8` directly — see the `i64 bit-test + byte accessor`
   comment at the top of `_px_draw_text` (window_scene_draw_ir.spl:259).
5. **String interpolation silently emits verbatim source for a nested
   if/else hole** —
   [native_string_interp_nested_if_verbatim_2026-07-19.md](../../../../doc/08_tracking/bug/native_string_interp_nested_if_verbatim_2026-07-19.md).
   No diagnostic; `{if cond: 1 else: 0}` prints its own source text.
   Recipe: hoist to `val x = if cond: 1 else: 0` and interpolate `{x}` —
   never an inline conditional inside `{}` on this lane.
6. **Enum `==` reads false for every variant** —
   [native_enum_eq_always_false_freestanding_2026-07-19.md](../../../../doc/08_tracking/bug/native_enum_eq_always_false_freestanding_2026-07-19.md).
   `config.execution_policy == FontExecutionPolicy.Suggested` is false even
   against a freshly constructed `Suggested` value — silently no-ops the
   whole vector-text pipeline (zero exceptions, zero pixels; hardest class
   to notice). Recipe: route around the comparison entirely — pin a known-
   good branch (`execution_target: "cpu"`) instead of trusting the enum
   compare. **Status: this specific pin in `engine2d_default_font_config_for`
   (engine.spl) is IN FLIGHT, not yet landed** — do not cite it as shipped
   until confirmed on origin.
7. **Value-position `Option` match extracts the nil sentinel** —
   [sfnt_fvar_option_match_nil_baremetal_2026-08-04.md](../../../../doc/08_tracking/bug/sfnt_fvar_option_match_nil_baremetal_2026-08-04.md).
   `val table = match find_table(...): Some(v): v / None: return []`
   compiles (disassembly-proven) to two discriminant checks whose
   fall-through default loads the nil sentinel `0x3` into `table`; the
   first field read then trips the nil guard (`field access on nil
   receiver`, fault RIP in `parse_fvar_axes`). Statement-form matches on
   the same `Option<OtTable>` values work. Recipe: never bind an Option
   payload through a value-position match on this lane — use a flat scalar
   scan with a found-flag + typed locals (see `parse_fvar_axes` in
   sfnt.spl), keep `Option` out of `val` extraction, compare against
   `None` with a statement match, and prefer indexed `while` over
   `for x in structs`.
8. **A 3-or-more-operand `text` `+` chain silently drops its operands** —
   [freestanding_text_concat_chain_drops_operands_2026-08-05.md](../../../../doc/08_tracking/bug/freestanding_text_concat_chain_drops_operands_2026-08-05.md).
   Guest-measured with `name` len 11 and `prop_val` len 3: `a + ":"` →
   len 12 (correct); `a + ":" + b` → len **-1**; `a + ":" + b + "\n"` →
   len **1** (only the trailing literal survives); `"{a}:{b}\n"` → len 16
   (correct). Root cause: ANY+ANY `+` routes to the freestanding
   `rt_any_add` stub, which did raw pointer arithmetic on tagged heap
   strings — FIXED 2026-08-05 in `examples/09_embedded/simple_os/arch/
   {x86_64,arm64}/boot/baremetal_stubs.c` (heap-tag check → `rt_string_concat`).
   Recipe: use string interpolation for any 3+ piece join; a single
   two-operand `+` is safe; treat `.len() == -1` on a concat result as the
   stale-stub signature. Blast radius when it fired: all 45 CSS custom
   properties collapsed to bare newlines, every `var(...)` resolved empty,
   a two-layer `background` lost its base layer, and the material-
   provenance gate failed three layers from the cause. Sibling hazard:
   `index_of` on a `substring(...)` slice returns a bogus `0` instead of
   `-1` (the untagged-slice trap `find_from`'s docstring warns about) —
   use `find_from(s, needle, 0)`.

Shares a signature with the general BoxInt `<<3` tag-shift family
(2026-07-04 seed ANY-channel enum-handle mangling) — same "tagged value
read at the wrong shift" shape, different call sites.

## Cross-Instance Glyph-Raster Cache (T12, render-perf replan, 2026-08-07)

- `FontRenderer.get_glyph` now has a module-level cross-instance pixel
  cache (`_glyph_raster_keys`/`_glyph_raster_values`, ring-buffer capped at
  `GLYPH_RASTER_CACHE_LIMIT`), in addition to the pre-existing per-instance
  `self.cache`. Serves the `browser_default_for_family`-style production
  shape where a fresh `FontRenderer` is built per text node.
- History: a same-shaped cache was attempted 2026-08-06, blocked by
  `doc/08_tracking/bug/glyph_raster_cache_text_array_index_corrupt_zero_hit_rate_2026-08-06.md`
  ("`[text]`-array element read is corrupt under native/JIT"), and dropped
  before ever being committed (`c1e232a9a1e` only landed shaped-run-cache
  instrumentation — there is no glyph-raster diff to revert-restore). T11
  (2026-08-07) re-investigated and found that framing FALSE for the general
  case; the real, narrower, still-open interpreter-only defect is: a free
  function whose entire body is only `_arr.push(v)` can silently lose the
  write when called from an `it` block under `bin/simple test`. It does
  NOT reproduce when the mutation is inline inside the function/method
  that owns the array.
- **Landing constraint**: the push and ring-buffer overwrite for this
  cache live directly inside `get_glyph`'s own body — never delegated to a
  separate free-function push helper — specifically to stay clear of that
  boundary. If you refactor this into a helper function, re-run the
  hit-rate spec (`test/01_unit/lib/common/text_layout/glyph_raster_cache_spec.spl`)
  under `bin/simple test`, not just `bin/simple run` — the JIT lane does
  not exercise the interpreter-only defect class at all.
- Verified nonzero hit rate under both engines: `bin/simple run` (JIT, ad
  hoc driver) and the interpreter test lane (spec above, 4/4 green,
  sabotage-verified — forcing the lookup loop to `if false:` flips 3 of 4
  cases red).
- **Key trap (fixed 2026-11-15):** the key is `"{raster_identity};cp;fs"`, and
  a renderer with no rasterizer used to send identity "" for EVERY fallback
  tier, so the vector-tier `'A'` (7 px) was served to a bitmap-tier renderer
  (8x16). With no rasterizer the identity is now `fallback=ttf:<h>|vector|bitmap|none`.
  Row: `font_renderer_spec` "keeps vector and bitmap fallback tiers apart".

## Gotchas

- Registered-only (handle-free) shaping needs `shaper_with_registered_ot_font`
  with the pinned digest. Plain `shaper_with_ot_font` never yields a valid run:
  canonical layout is gated on a live handle or that registered binding
  (f119f8b7120 dropped the binding; restored 2026-11-15).
- Fallback-layout quads carry UTF-8 BYTE offsets (since 2026-11-15; they
  used to count codepoints). `font_batch_apply_advances` accepts both.
- A fix that works hosted (interpreter/JIT) says nothing about the
  freestanding native lane — all 8 recipes above are freestanding-only.
  Re-probe via serial / gated `_probe_debug()` output after any change to
  this pipeline that must run on SimpleOS baremetal.
- Two miscompiled reads can cancel and look correct — verify a fix by
  disassembly or a fresh probe value, not by "the number looks right now."
- Per repo rule: a boring/compact construct that silently fails on this
  lane must be fixed or filed, not silently worked around without a doc.

## Interpreter-Lane Cost Map (2026-11-13)

Measured with `SIMPLE_INTERP_SAMPLE=1` on
`test/05_perf/gui/bench_ui_draw_ir_pipeline_render.spl` (640x480, 12 px text).

- `sfnt_cmap_glyph_id` re-parses and re-validates the whole format-12 subtable
  on every call: ~21 ms each. Any `SFNT_GLYPH_SELECTOR_CODEPOINT` call to
  `sfnt_measure_glyph_into` / `sfnt_render_glyph_into` / `has_glyph` pays it.
  Once a measure pass has resolved the id (`meta[6]`), later passes take
  `SFNT_GLYPH_SELECTOR_INDEX`; re-point `meta[15]`/`meta[16]` first, the render
  pass checks them against its own selector.
- `_stage_text_active` reads the face ascender once per staged run. It is
  memoized in `_fallback_ascent_keys` / `_fallback_ascent_values`, keyed like
  the glyph-raster cache and pushed inline in the method body for the same
  reason. `_glyph_raster_cache_reset_for_test` clears it too.
- Cold `_glyf_edge_coverage` is ~80 ms per 12 px glyph and is still open:
  `doc/08_tracking/bug/engine2d_interp_cold_glyph_and_image_scale_cost_2026-11-13.md`.
- For a whole-array fold on this lane, `for x in xs` with one cast per element
  is ~4.8x faster than an indexed `while` with `.to_i64()`. `[u32].sum()`
  returns 0 on the interpreter, and `i64 + u32` without a cast gives a wrong
  sum there.

- Selected-asset validation on the interpreter lane hashes with
  `rt_tls13_sha256` through `_font_interp_digest_hex`
  (`std.common.encoding.font_registry`). The pure-Simple `sha256_bytes` route ran
  at ~22 KB/s: 77 s for the 1.7 MB NotoSansMono, now 11 ms. It is kept only as
  the fallback when the accelerator returns no 32-byte digest.
  `doc/08_tracking/bug/font_registry_interp_digest_22kbps_2026-11-15.md`.

## Staged-Run Cache (2026-11-30)

`FontRenderer.stage_text_with_advances_configured` keeps each run it staged
(`staged_runs`, slot index `staged_run_index`) and publishes the kept quads
when the same run comes back. A warm web frame reuses its document and layout,
so all of its runs come back unchanged: `html.html` at 3840x2160 has 79 runs
and spent 1.36 s of a 5.3 s warm frame (interpreter lane, both backends)
measuring, laying out, staging and pen-phasing them again.

- Key (`_staged_run_key`): rasterizer identity and generation, active render
  config identity (family, size, weight, ...), `lcd_text`, color, the four
  milli parameters, content. Advances are kept in the entry and compared.
  Position is NOT in the key: quads are run-relative, so equal runs at
  different places share one entry.
- The quads point into the atlas of the entry's `owner` (its park key).
  `_reset_font_atlas` drops only the wiped owner's entries (and the new
  owner's); a park keeps them, a park evicted past `FONT_ATLAS_PARK_MAX`
  drops its owner's, `set_lcd_text` drops all. A hit still does
  `_stage_text_active`'s owner switch first and misses unless the entry's
  owner is then the active atlas. (Until 2026-11-30 every reset dropped
  every entry, so past 11 faces nothing survived a frame.)
- A hit goes through `_stage_batch` with the atlas as it is now and no dirty
  rect, which is what staging the run again would publish.
- Never kept: tile plans, invalid / overflowed / refused payloads, a renderer
  without a live rasterizer, a run whose coverage alone exceeds the cap.
- Bounded at `FONT_STAGED_RUN_CACHE_LIMIT` (4096) runs and
  `FONT_STAGED_RUN_CACHE_COVERAGE` (64 MiB of RGBA quad coverage, w*h*4).
  The second cap was named `_BYTES` until 2026-12-01; it bounds the SCREEN
  AREA the kept runs draw (a cell drawn by 96 runs counts 96 times), NOT
  their heap (quads, advances, key text). Renamed rather than switched to a
  quad-count cap: the smaller change. Past either cap, `_evict_staged_runs`
  drops the oldest half BY COUNT (`n / 2`, at least one; the threshold is
  bisected over the distinct LRU clock values in `staged_run_used`, no
  sort). The old age-range midpoint freed one run when one ancient run sat
  among recent ones (AC-12). A key kept again with other advances is
  replaced in its slot (AC-13), and `_retain_staged_runs` returns before
  rebuilding when no run matches (every glyph-tile reset hits that):
  1000 kept runs, x50, seed f5e6d28e: no-match retain 326 -> 117 ms,
  replace 445 -> 90 ms; staging 8192 runs past the limit unchanged
  (27.3 s vs 25.9-28.8 s). It was dropped whole at 1024: a renderer cycling 1500
  runs did 73,955 glyph lookups over 5 warm frames; after, 0 — that win is
  the 4096 limit (no eviction fires at 1500); LRU is what keeps hot runs
  past the limit (AC-8). Cycling more than 4096 runs is unmeasured.
- The first warm frame still misses the runs staged before the cold frame's
  last atlas wipe (10 of 79 on `html.html`); from the second on it is 79/79.
- Specs: `test/01_unit/lib/nogc_sync_mut/text_layout/staged_run_cache_spec.spl`,
  `test/01_unit/lib/gc_async_mut/gpu/browser_engine/web_text_restage_invalidation_spec.spl`.
  Removing the wipe in `_reset_font_atlas` fails AC-5; dropping color and pen
  origin from the key fails AC-4; a whole-cache drop fails AC-8, no coverage
  cap AC-9, a reset that drops parked owners' runs AC-11, age-range eviction
  AC-12, a rebuild on replace AC-13.
- Black LCD text has red fringe pixels: a "no red ink" assertion on a black
  run is wrong (14 px on one 16 px word).

### Vulkan quad overlap grid (`backend_vulkan_font.spl`)

- `_vulkan_font_earlier_overlaps` feeds both `vulkan_font_partition_quads`
  and `vulkan_font_chain_ids` from a uniform grid (glyph-sized cells, grown
  to at most ~4n+64 cells). A quad touching more than 16 cells is not filed:
  it tests every earlier quad directly and later quads test it from a `big`
  list. Before 2026-12-01 such quads walked every cell they touched: 500
  stacked 600 px quads took 15,375-17,967 ms (~10x the all-pairs oracle's
  1,596 ms), now 955-1,669 ms. A quad of up to 16 cells still walks up to 16
  cell lists, so this bounds the walk per quad, not the total below n^2/2; the 2000-quad text page
  is unchanged (5 reps, alternated: 1,068-1,098 ms vs 1,050-1,299 ms).
- The chained LCD composite computes the overlap list once and feeds both
  `_vulkan_font_partition_from_overlaps` and `_vulkan_font_chain_ids_from_overlaps`
  (CPU proxy, 2000-quad page, 6 alternated reps: 1,563 -> 949 ms).
- Spec: `test/01_unit/lib/gc_async_mut/gpu/engine2d/backend_vulkan_font_quad_partition_spec.spl`
  (all-pairs oracle equality incl. page-spanning quads among glyphs,
  2000-quad and 500-stacked-quad time bounds).

## Update Rule

After any rasterizer, font-config, or Engine2D-text-path change —
especially anything touching the freestanding native-build lane — refresh
this skill with new landmine classes, recipe corrections, and landed/
in-flight status.

Template: `.spipe/spipe/doc/00_llm_process/template/feature_skill.md`
