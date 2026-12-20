# @manual: primary

> Purpose: Qualify the 4-tier Simple web tile renderer (Bare CPU, SIMD Added, GPU Used with readback, GPU Offloaded retained/zero-readback) and Carbon DOD tile-culling optimizations against Chromium 4K targets.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# @manual: primary

Purpose: Qualify the 4-tier Simple web tile renderer (Bare CPU, SIMD Added, GPU Used with readback, GPU Offloaded retained/zero-readback) and Carbon DOD tile-culling optimizations against Chromium 4K targets.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/05_perf/qualification/web_render_4tier_chrome_spec.spl` |
| Updated | 2026-12-07 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: Qualify the 4-tier Simple web tile renderer (Bare CPU, SIMD Added, GPU Used with readback, GPU Offloaded retained/zero-readback) and Carbon DOD tile-culling optimizations against Chromium 4K targets.
Audience: Browser engine, Engine2D, and release performance qualification engineers.
## Operator workflow
Run this spec in interpreter mode with `SIMPLE_LIB=src bin/simple test test/05_perf/qualification/web_render_4tier_chrome_spec.spl --mode=interpreter` and verify that all tile-culling, retained-plan reuse, zero-readback residency, and cross-lane pixel-checksum parity scenarios pass.
## Compatibility and limitations
Exercises pure-Simple tile culling, DrawIR fixture extraction, and Engine2D tiled/retained execution in interpreter mode; native ARM64 NEON and NVIDIA GB10 CUDA latency/RSS measurements are recorded separately in `doc/09_report/perf/web_render_4tier_vs_chrome_2026-12-07.md`.
# @manual: primary
REQ-PERF-Q5C-WEB-RENDER-4TIER
doc/03_plan/ui/rendering/web_renderer_4tier_chrome_carbon_plan_2026-12-07.md
doc/09_report/perf/web_render_4tier_vs_chrome_2026-12-07.md

## Scenarios

### web_render_4tier_chrome — Carbon DOD tile culling and 4-tier qualification

#### Carbon DOD tile core optimizations

#### finishes full, trimmed, and empty TileOp buffers without over-copying

- Verify tile_op_buffer_finish zero-copy full buffer, prefix trim, and empty paths
   - Expected: same.len() equals `2`
   - Expected: same[0].node equals `1`
   - Expected: same[1].node equals `2`
   - Expected: trimmed.len() equals `1`
   - Expected: trimmed[0].node equals `1`
   - Expected: empty.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify tile_op_buffer_finish zero-copy full buffer, prefix trim, and empty paths")
val empty_op = _tile_op_box(-1, 0, 0, 0, 0, false)
var full_buf: [TileOp] = [empty_op; 2]
full_buf[0] = _tile_op_box(1, 0, 0, 64, 64, true)
full_buf[1] = _tile_op_box(2, 64, 0, 64, 64, false)

val same = tile_op_buffer_finish(full_buf, 2)
expect(same.len()).to_equal(2)
expect(same[0].node).to_equal(1)
expect(same[1].node).to_equal(2)

val trimmed = tile_op_buffer_finish(full_buf, 1)
expect(trimmed.len()).to_equal(1)
expect(trimmed[0].node).to_equal(1)
expect(trimmed[0].opaque).to_be(true)

val empty = tile_op_buffer_finish(full_buf, 0)
expect(empty.len()).to_equal(0)
```

</details>

#### bins multi-tile ops in one coverage pass and skips degenerate inputs

- Verify single-pass CSR tile_bin_ops and bit-shift tile_cover_range
   - Expected: empty_bins.items.len() equals `0`
   - Expected: zero_op_bins.starts.len() equals `tile_count(grid) + 1`
   - Expected: zero_op_bins.items.len() equals `0`
   - Expected: tx0 equals `0`
   - Expected: ty0 equals `0`
   - Expected: tx1 equals `1`
   - Expected: ty1 equals `1`
   - Expected: bins.items.len() equals `5`
   - Expected: bins.starts[1] - bins.starts[0] equals `2`
   - Expected: bins.starts[2] - bins.starts[1] equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify single-pass CSR tile_bin_ops and bit-shift tile_cover_range")
val degenerate_grid = tile_grid_make(0, 0, 0, 1024)
val empty_bins = tile_bin_ops([_tile_op_box(0, 0, 0, 32, 32, true)], degenerate_grid)
expect(empty_bins.items.len()).to_equal(0)

val grid = tile_grid_make(0, 0, 1024, 1024)
val zero_op_bins = tile_bin_ops([], grid)
expect(zero_op_bins.starts.len()).to_equal(tile_count(grid) + 1)
expect(zero_op_bins.items.len()).to_equal(0)

val (tx0, ty0, tx1, ty1) = tile_cover_range(grid, 240, 240, 32, 32)
expect(tx0).to_equal(0)
expect(ty0).to_equal(0)
expect(tx1).to_equal(1)
expect(ty1).to_equal(1)

val ops = [
    _tile_op_box(0, 240, 240, 32, 32, false),
    _tile_op_box(1, -64, -64, 128, 128, true)
]
val bins = tile_bin_ops(ops, grid)
# Op 0 spans tiles 0, 1, 4, 5; Op 1 touches tile 0 only.
expect(bins.items.len()).to_equal(5)
expect(bins.starts[1] - bins.starts[0]).to_equal(2)
expect(bins.starts[2] - bins.starts[1]).to_equal(1)
```

</details>

#### selects the latest full-tile opaque occluder via backward scan

- Verify backward tile_occluder_slot and tile_survivors pruning
   - Expected: tile_occluder_slot(ops, bins, grid, 0) equals `bins.starts[0] + 2`
   - Expected: tile_occluder_slot(ops, bins, grid, 1) equals `-1`
   - Expected: surv[0] is false
   - Expected: surv[1] is false
   - Expected: surv[2] is true
   - Expected: surv[3] is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify backward tile_occluder_slot and tile_survivors pruning")
val grid = tile_grid_make(0, 0, 512, 512)
val ops = [
    _tile_op_box(0, 0, 0, 64, 64, true),
    _tile_op_box(1, 0, 0, 256, 256, true),
    _tile_op_box(2, 0, 0, 256, 256, true),
    _tile_op_box(3, 16, 16, 32, 32, false)
]
val bins = tile_bin_ops(ops, grid)
expect(tile_occluder_slot(ops, bins, grid, 0)).to_equal(bins.starts[0] + 2)
expect(tile_occluder_slot(ops, bins, grid, 1)).to_equal(-1)

val live = tile_live_set(grid, 0, 0, 512, 512, 0)
val surv = tile_survivors(ops, bins, grid, live)
expect(surv[0]).to_equal(false)
expect(surv[1]).to_equal(false)
expect(surv[2]).to_equal(true)
expect(surv[3]).to_equal(true)
```

</details>

#### GPU lane pre-culling, retained plan reuse, and zero-readback residency

#### pre-culls occluded plain fills while preserving exact counts and pixels

- Verify opaque-tile pre-culling parity across software and GPU lanes
   - Expected: cpu.ops_occluded equals `2`
   - Expected: cpu.ops_rendered equals `2`
   - Expected: gpu.ops_occluded equals `cpu.ops_occluded`
   - Expected: gpu.ops_rendered equals `cpu.ops_rendered`
   - Expected: gpu.tile_pixel_checksums equals `cpu.tile_pixel_checksums`
   - Expected: cpu.pixels[32 * 256 + 32] equals `0xFFFACC15u32`
   - Expected: cpu.pixels[4 * 256 + 4] equals `0xFF2563EBu32`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify opaque-tile pre-culling parity across software and GPU lanes")
val commands = [
    draw_ir_rect("under_a", 0, 0, 128, 128, 0xFFDC2626u32),
    draw_ir_rect("under_b", 16, 16, 64, 64, 0xFF16A34Au32),
    draw_ir_rect("barrier", 0, 0, 256, 256, 0xFF2563EBu32),
    draw_ir_rect("top", 32, 32, 32, 32, 0xFFFACC15u32)
]
val cpu = tile_lane_render_commands(
    commands, 256, 256, 256, 256, 0, CLEAR_DARK, "software")
val gpu = tile_lane_render_commands(
    commands, 256, 256, 256, 256, 0, CLEAR_DARK, tile_gpu_backend_name())
expect(cpu.ops_occluded).to_equal(2)
expect(cpu.ops_rendered).to_equal(2)
expect(gpu.ops_occluded).to_equal(cpu.ops_occluded)
expect(gpu.ops_rendered).to_equal(cpu.ops_rendered)
expect(gpu.tile_pixel_checksums).to_equal(cpu.tile_pixel_checksums)
expect(cpu.pixels[32 * 256 + 32]).to_equal(0xFFFACC15u32)
expect(cpu.pixels[4 * 256 + 4]).to_equal(0xFF2563EBu32)
```

</details>

#### reuses TileLanePlan across paint-only mutations and rejects stale geometry

- Verify retained TileLanePlan geometry match and stale-plan fail-closed rejection
   - Expected: tile_lane_plan_matches_commands(plan, frame_b) is true
   - Expected: tile_lane_plan_matches_commands(plan, moved) is false
   - Expected: r1.render.pixels[40 * 256 + 40] equals `0xFFDC2626u32`
   - Expected: r2.render.pixels[40 * 256 + 40] equals `0xFF2563EBu32`
   - Expected: r2.render.ops_rendered equals `r1.render.ops_rendered`
   - Expected: stale.render.unsupported_kinds equals `stale-tile-lane-plan`
   - Expected: stale.render.ops_rendered equals `0`
   - Expected: stale.render.pixels.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify retained TileLanePlan geometry match and stale-plan fail-closed rejection")
val frame_a = [
    draw_ir_rect("bg", 0, 0, 256, 256, 0xFF111827u32),
    draw_ir_rect("card", 32, 32, 64, 64, 0xFFDC2626u32)
]
val frame_b = [
    draw_ir_rect("bg", 0, 0, 256, 256, 0xFF111827u32),
    draw_ir_rect("card", 32, 32, 64, 64, 0xFF2563EBu32)
]
val moved = [
    draw_ir_rect("bg", 0, 0, 256, 256, 0xFF111827u32),
    draw_ir_rect("card", 96, 32, 64, 64, 0xFF2563EBu32)
]
val plan = tile_lane_plan(frame_a, 256, 256, 256, 256, 0)
expect(tile_lane_plan_matches_commands(plan, frame_b)).to_equal(true)
expect(tile_lane_plan_matches_commands(plan, moved)).to_equal(false)

var engine = Engine2D.create_with_backend(256, 256, "software")
val r1 = tile_lane_render_plan_into(engine, frame_a, plan, CLEAR_DARK, "software")
engine = r1.engine
val r2 = tile_lane_render_plan_into(engine, frame_b, plan, CLEAR_DARK, "software")
engine = r2.engine
expect(r1.render.pixels[40 * 256 + 40]).to_equal(0xFFDC2626u32)
expect(r2.render.pixels[40 * 256 + 40]).to_equal(0xFF2563EBu32)
expect(r2.render.ops_rendered).to_equal(r1.render.ops_rendered)

val stale = tile_lane_render_plan_into(engine, moved, plan, CLEAR_DARK, "software")
expect(stale.render.unsupported_kinds).to_equal("stale-tile-lane-plan")
expect(stale.render.ops_rendered).to_equal(0)
expect(stale.render.pixels.len()).to_equal(0)
stale.engine.shutdown()
```

</details>

#### keeps Tier 4 retained frames readback-free until explicit pixel verification

- Verify Tier 4 zero-readback damage render and explicit checksum readback
   - Expected: retained.render.readback_source equals `not_requested`
   - Expected: retained.render.pixels.len() equals `0`
   - Expected: verified.render.readback_source != "not_requested" is true
   - Expected: verified.render.pixels.len() equals `256`
   - Expected: verified.render.pixels[5 * 16 + 5] equals `0xFF22C55Eu32`
   - Expected: verified.render.pixels[0] equals `CLEAR_DARK`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify Tier 4 zero-readback damage render and explicit checksum readback")
var engine = Engine2D.create_with_backend(16, 16, "software")
engine.clear(CLEAR_DARK)
engine.present()
val update = [draw_ir_rect("patch", 0, 0, 16, 16, 0xFF22C55Eu32)]
val retained = tile_lane_render_retained_damage_into(
    engine, update, [4, 4, 8, 8], "software", false)
engine = retained.engine
expect(retained.render.readback_source).to_equal("not_requested")
expect(retained.render.pixels.len()).to_equal(0)

val verified = tile_lane_render_retained_damage_into(
    engine, update, [4, 4, 8, 8], "software", true)
expect(verified.render.readback_source != "not_requested").to_equal(true)
expect(verified.render.pixels.len()).to_equal(256)
expect(verified.render.pixels[5 * 16 + 5]).to_equal(0xFF22C55Eu32)
expect(verified.render.pixels[0]).to_equal(CLEAR_DARK)
verified.engine.shutdown()
```

</details>

#### clamps tile_lane_pixel_checksums cleanly across ragged and off-fb tiles

- Verify clamped tile_lane_pixel_checksums and ordered-replay glass routing
   - Expected: sums.len() equals `2`
   - Expected: sums[0] != TILE_FNV_OFFSET_BASIS is true
   - Expected: sums[1] equals `TILE_FNV_OFFSET_BASIS`
   - Expected: ordered.ordered_replay is true
   - Expected: ordered.pixels.len() equals `4096`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify clamped tile_lane_pixel_checksums and ordered-replay glass routing")
val grid = tile_lane_grid(TILE_PX * 2, TILE_PX)
var fb: [u32] = [0xFF010203u32; 64]
val sums = tile_lane_pixel_checksums(fb, 8, 8, grid)
expect(sums.len()).to_equal(2)
expect(sums[0] != TILE_FNV_OFFSET_BASIS).to_equal(true)
expect(sums[1]).to_equal(TILE_FNV_OFFSET_BASIS)

val glass_cmds = [
    draw_ir_rect("base", 0, 0, 64, 64, 0xFF1E293Bu32),
    draw_ir_box_with_style(
        "backdrop", 8, 8, 32, 32, 0x80FFFFFFu32,
        draw_ir_no_rect(), draw_ir_no_rect(), draw_ir_no_rect(),
        draw_ir_no_rect(),
        [
            draw_ir_style_prop("wm-material-request", "window-surface-glass"),
            draw_ir_style_prop("backdrop-filter-capability", "engine2d-cpu-composited-material-v1")
        ])
]
val ordered = tile_lane_render_commands(
    glass_cmds, 64, 64, 64, 64, 0, CLEAR_DARK, "software")
expect(ordered.ordered_replay).to_equal(true)
expect(ordered.pixels.len()).to_equal(4096)
```

</details>

#### Chrome comparison fixtures and 4K tile-grid readiness

#### provides all four HTML fixtures and culls offscreen scroll_heavy tiles at 4K

- Verify all four Chrome fixtures and real 4K DrawIR tile binning
   - Expected: file_exists(path) is true
   - Expected: ir.render_degraded is false
   - Expected: live_tiles equals `165`
   - Expected: skipped_tiles equals `45`


<details>
<summary>Executable SSpec</summary>

Runnable source: 46 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify all four Chrome fixtures and real 4K DrawIR tile binning")
val base = "test/05_perf/web_render_chrome/fixtures/"
val names = ["static_page", "scroll_heavy", "layout_stress", "paint_heavy"]
var i = 0
while i < names.len():
    val path = base + names[i] + ".html"
    expect(file_exists(path)).to_equal(true)
    val html = file_read(path)
    expect(html.len()).to_be_greater_than(500)
    i = i + 1

val scroll_html = file_read(base + "scroll_heavy.html")
val ir = simple_web_layout_render_html_draw_ir_result(scroll_html, VIEW_4K_W, VIEW_4K_H)
expect(ir.render_degraded).to_equal(false)
expect(ir.composition.batches.len()).to_be_greater_than(0)
val cmds = ir.composition.batches[0].commands
expect(cmds.len()).to_be_greater_than(100)

# Determine document extent from emitted DrawIR commands and verify offscreen culling.
var max_y = VIEW_4K_H
var ci = 0
var ops: [TileOp] = []
while ci < cmds.len():
    val c = cmds[ci]
    if c.y + c.height > max_y:
        max_y = c.y + c.height
    ops.push(tile_op(0, ci.to_i32(), c.x, c.y, c.width, c.height, false, false, 0, -1))
    ci = ci + 1
expect(max_y).to_be_greater_than(VIEW_4K_H)
val grid = tile_grid_make(0, 0, VIEW_4K_W, max_y)
val live = tile_live_set(grid, 0, 0, VIEW_4K_W, VIEW_4K_H, TILE_MARGIN_PX)
val bins = tile_bin_ops(ops, grid)
expect(bins.items.len()).to_be_greater_than(0)
var live_tiles = 0
var skipped_tiles = 0
var t = 0
while t < tile_count(grid):
    if live[t]:
        live_tiles = live_tiles + 1
    else:
        skipped_tiles = skipped_tiles + 1
    t = t + 1
# 3840x2160 = 15 cols; 2160 + 512 margin = 2672px -> 11 live rows (165 live tiles).
# scroll_heavy doc_h = 3521px -> 14 total rows (210 total tiles), leaving 45 skipped.
expect(live_tiles).to_equal(165)
expect(skipped_tiles).to_equal(45)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
