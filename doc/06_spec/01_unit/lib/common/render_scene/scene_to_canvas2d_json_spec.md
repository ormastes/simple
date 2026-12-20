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

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-UNIT`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `bff9e615bb4a34ab91c0bf5b81efc2ef3d35294e212de0f4d337035f0729c8a2`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `bff9e615bb4a34ab91c0bf5b81efc2ef3d35294e212de0f4d337035f0729c8a2`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `bff9e615bb4a34ab91c0bf5b81efc2ef3d35294e212de0f4d337035f0729c8a2`
Analyzer: `1`; rules: `ssdoc-rules/1`
Raw score: **79/100**; effective score: **49/100**; blockers: **1**.

SSpec documentization score: 49/100
source: 01_unit/lib/common/render_scene/scene_to_canvas2d_json_spec.spl
mirror: doc/06_spec/01_unit/lib/common/render_scene/scene_to_canvas2d_json_spec.md (current)
findings: 7 blockers: 1
  narrative=80 structure=100 oracle=50
  traceability=100 evidence=70 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
  raw=79; blocker cap makes effective=49
01_unit/lib/common/render_scene/scene_to_canvas2d_json_spec.spl:1:1: warning SSDOC-NAR-001 [narrative] (-20): missing authored purpose and audience
  why: Readers need scope, audience, and intent before executable detail.
  improve: Add authored purpose, scope, and audience facts.
01_unit/lib/common/render_scene/scene_to_canvas2d_json_spec.spl:1:1: blocker SSDOC-ORA-002 [oracle] (-50): scenario compares only locally constructed arithmetic or literals
  why: Source presence or self-created arithmetic does not demonstrate production behavior.
  improve: Observe runtime behavior or a stable generated artifact instead.
01_unit/lib/common/render_scene/scene_to_canvas2d_json_spec.spl:20:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'serializes basic scene commands for the hosted canvas shell' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/common/render_scene/scene_to_canvas2d_json_spec.spl:41:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'preserves complete multilingual text and the existing JSON escapes' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/common/render_scene/scene_to_canvas2d_json_spec.spl:50:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'serializes long escaped and unescaped UTF-8 runs without truncation' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/lib/common/render_scene/scene_to_canvas2d_json_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/lib/common/render_scene/scene_to_canvas2d_json_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: purpose, audience, scope, assumptions/preconditions, primary workflow, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
