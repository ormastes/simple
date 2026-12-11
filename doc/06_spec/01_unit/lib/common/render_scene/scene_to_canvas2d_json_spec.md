# Scene To Canvas2d Json Specification

> Tests covering render_scene_to_canvas2d_ops.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Scene To Canvas2d Json Specification

## Scenarios

### render_scene_to_canvas2d_ops

#### serializes basic scene commands for the hosted canvas shell

**Manual warnings:**
- invalid manual visibility metadata: # @manual scenario evidence (expected show, folded, detail, or skip)


- serializes basic scene commands for the hosted canvas shell


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("serializes basic scene commands for the hosted canvas shell")
val scene = render_scene(
    [
        scene_fill_rect(4, 6, 20, 12, 0xFFFF0000),
        scene_text(10, 24, "Hello", 0xFF112233, 14),
        scene_clip_push(0, 0, 40, 30),
        scene_clip_pop()
    ],
    80,
    60
)

val json = render_scene_to_canvas2d_ops(scene)
expect(json).to_contain("\"op\":\"fillRect\"")
expect(json).to_contain("\"color\":4294901760")
expect(json).to_contain("\"text\":\"Hello\"")
expect(json).to_contain("\"op\":\"pushClip\"")
expect(json).to_contain("\"op\":\"popClip\"")
```

</details>

#### preserves complete multilingual text and the existing JSON escapes

- encode Korean, supplementary and combining scalars with all five escapes
   - Expected: render_scene_to_canvas2d_ops(scene) equals `expected`
   - Expected: label equals `한글😀é\t"\\\n\r`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("encode Korean, supplementary and combining scalars with all five escapes")
val label = "한글😀é\t\"\\\n\r"
val scene = render_scene([scene_text(10, 24, label, 0, 14)], 80, 60)
val expected = "{\"width\":80,\"height\":60,\"devicePixelRatio\":1,\"ops\":[{\"op\":\"fillText\",\"x\":10,\"y\":24,\"fontSize\":14,\"text\":\"한글😀é\\t\\\"\\\\\\n\\r\",\"color\":0}]}"
expect(render_scene_to_canvas2d_ops(scene)).to_equal(expected)
expect(label).to_equal("한글😀é\t\"\\\n\r")
```

</details>

#### serializes long escaped and unescaped UTF-8 runs without truncation

- compare the entire scene JSON for repeated multilingual runs
   - Expected: render_scene_to_canvas2d_ops(scene) equals `expected`
   - Expected: render_scene_to_canvas2d_ops(plain_scene) equals `plain_expected`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("compare the entire scene JSON for repeated multilingual runs")
val label = "한😀\\\"".repeat(256)
val escaped = "한😀\\\\\\\"".repeat(256)
val scene = render_scene([scene_text(1, 2, label, 0, 12)], 32, 24)
val expected = "{\"width\":32,\"height\":24,\"devicePixelRatio\":1,\"ops\":[{\"op\":\"fillText\",\"x\":1,\"y\":2,\"fontSize\":12,\"text\":\"" + escaped + "\",\"color\":0}]}"
expect(render_scene_to_canvas2d_ops(scene)).to_equal(expected)
val plain = "안녕😀".repeat(128)
val plain_scene = render_scene([scene_text(1, 2, plain, 0, 12)], 32, 24)
val plain_expected = "{\"width\":32,\"height\":24,\"devicePixelRatio\":1,\"ops\":[{\"op\":\"fillText\",\"x\":1,\"y\":2,\"fontSize\":12,\"text\":\"" + plain + "\",\"color\":0}]}"
expect(render_scene_to_canvas2d_ops(plain_scene)).to_equal(plain_expected)
```

</details>

#### applies offsets when translating scene output

- applies offsets when translating scene output


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("applies offsets when translating scene output")
val scene = render_scene([scene_fill_rect(2, 3, 8, 9, 0xFF00FF00)], 32, 24)
val json = render_scene_to_canvas2d_ops_with_offset(scene, 10, 20)

expect(json).to_contain("\"x\":12")
expect(json).to_contain("\"y\":23")
```

</details>

#### serializes primitive placement and high-dpi scale for mobile canvas shells

- serializes primitive placement and high-dpi scale for mobile canvas shells


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("serializes primitive placement and high-dpi scale for mobile canvas shells")
val scene = render_scene(
    [
        scene_stroke_rect(1, 2, 10, 11, 0xFF010203, 2),
        scene_line(3, 4, 13, 14, 0xFF102030, 1),
        scene_circle_filled(5, 6, 7, 0xFFABCDEF),
        scene_rounded_rect(8, 9, 20, 21, 0xFF445566, 4),
        scene_gradient_rect(10, 12, 30, 40, 0xFF000000, 0xFFFFFFFF)
    ],
    100,
    50
)

val json = render_scene_to_canvas2d_ops_with_offset_and_scale(scene, 1, 2, 2)
expect(json).to_contain("\"width\":200")
expect(json).to_contain("\"height\":100")
expect(json).to_contain("\"devicePixelRatio\":2")
expect(json).to_contain("\"op\":\"strokeRect\"")
expect(json).to_contain("\"strokeWidth\":4")
expect(json).to_contain("\"op\":\"line\"")
expect(json).to_contain("\"x2\":28")
expect(json).to_contain("\"op\":\"circle\"")
expect(json).to_contain("\"filled\":true")
expect(json).to_contain("\"op\":\"roundRect\"")
expect(json).to_contain("\"radius\":8")
expect(json).to_contain("\"op\":\"linearGradientRect\"")
expect(json).to_contain("\"color1\":4278190080,\"color2\":4294967295")
```

</details>

#### serializes image bounds and escapes text content

- serializes image bounds and escapes text content


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("serializes image bounds and escapes text content")
val scene = render_scene(
    [
        scene_text(1, 2, "Hello \"Canvas\"\nWorld", 0xFF222222, 16),
        scene_image(4, 5, 20, 10, [0xFF000000, 0xFFFFFFFF], 2, 1)
    ],
    64,
    32
)

val json = render_scene_to_canvas2d_ops(scene)
expect(json).to_contain("Hello \\\"Canvas\\\"\\nWorld")
expect(json).to_contain("\"op\":\"drawImage\"")
expect(json).to_contain("\"pixelWidth\":2")
expect(json).to_contain("\"pixelHeight\":1")
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/common/render_scene/scene_to_canvas2d_json_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering render_scene_to_canvas2d_ops.
- render_scene_to_canvas2d_ops

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 6 |
| Active scenarios | 6 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
