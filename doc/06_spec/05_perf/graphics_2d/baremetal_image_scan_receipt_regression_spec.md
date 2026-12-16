# baremetal_image_scan_receipt_regression_spec

> Regression guard ensuring `BaremetalBackend` resets and preserves exact `last_image_source_pixels` and `last_image_examined_pixels` receipts across offscreen, partial-clip, and full-viewport image draws.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# baremetal_image_scan_receipt_regression_spec

Regression guard ensuring `BaremetalBackend` resets and preserves exact `last_image_source_pixels` and `last_image_examined_pixels` receipts across offscreen, partial-clip, and full-viewport image draws.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/05_perf/graphics_2d/baremetal_image_scan_receipt_regression_spec.spl` |
| Updated | 2026-12-16 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Regression guard ensuring `BaremetalBackend` resets and preserves exact `last_image_source_pixels` and `last_image_examined_pixels` receipts across offscreen, partial-clip, and full-viewport image draws.

## Operator workflow
Executes successive clipped and unclipped `draw_image` calls on an `8x8` framebuffer and asserts both source and examined counters after each call.

## Scenarios

### BaremetalBackend image scan work receipt regression guard

#### reports zero examined pixels when image is completely offscreen

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var backend = BaremetalBackend.create(FramebufferDriver.from_buffer(8, 8))
backend.clear(rgb(1, 2, 3))
val src = [rgb(99, 88, 77); 16]
backend.draw_image(100, 100, 4, 4, src)
expect(backend.last_image_source_pixels).to_equal(16)
expect(backend.last_image_examined_pixels).to_equal(0)
```

</details>

#### tracks partial clip intersection accurately across successive draws

<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var backend = BaremetalBackend.create(FramebufferDriver.from_buffer(8, 8))
backend.clear(rgb(5, 6, 7))
val img = [rgb(42, 43, 44); 36]
backend.draw_image(-2, -2, 6, 6, img)
expect(backend.last_image_source_pixels).to_equal(36)
expect(backend.last_image_examined_pixels).to_equal(16)
val tiny = [rgb(10, 20, 30); 4]
backend.draw_image(0, 0, 2, 2, tiny)
expect(backend.last_image_source_pixels).to_equal(4)
expect(backend.last_image_examined_pixels).to_equal(4)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
